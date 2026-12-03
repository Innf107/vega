use std::{hint::cold_path, mem};

use crate::{
    gc::{
        block::{BlockList, BlockPointer},
        block_allocator,
    },
    heap::HeapObject,
    thread::ThreadState,
};

/* Note [Remembered set representation]
----------------------------------------
We track remembered sets in regular heap blocks.
This is useful for a few reasons
1) we don't need a separate memory allocator for the remembered set
2) insertion is extremely fast (bump pointer allocation + overflow check)
3) any time there are at most 510 live mutable heap objects that have been modified
   by this thread since the last GC, we will only use up a single static block
4) we can free the entire remembered set after each collection by just freeing the block list
   and grabbing a new block from the block allocator (both very fast)

To avoid unnecessary contention between threads, each thread keeps its own remembered set.
This means that the full remembered set is really the union of each thread's remembered set,
but that is okay since we will have to look at every thread during a GC anyway.

What is nice about this property is that it also does not matter *which* thread claims an object for its remembered set.
We do need them to synchronize with a CAS, but we don't need a loop around it since as soon as any thread has
added an object to its remembered set, other threads can stop caring about it.
*/

// SAFETY: object must point to a valid heap object and must bit be null
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vega_add_to_remembered_set(
    thread_state: &mut ThreadState,
    object: *mut HeapObject,
) {
    let header = unsafe { &*HeapObject::header_pointer(object) };
    let already_remembered = unsafe { header.try_set_remembered() };
    // another thread already set the remembered set so we don't need to do anything
    if already_remembered {
        return;
    }

    unsafe {
        (*thread_state.remembered_set_pointer) = object;
        // This deliberately uses `add` and not byte_add since we're just storing pointers here
        thread_state.remembered_set_pointer = thread_state.remembered_set_pointer.add(1);

        if thread_state.remembered_set_pointer >= thread_state.remembered_set_limit {
            cold_path();
            // we filled the entire block and need a new one

            let filled_block = BlockPointer::from_heap_object_pointer(
                thread_state
                    .remembered_set_pointer
                    // This sub(1) is important since we entirely filled our block (that's why we need a new one)
                    // and so the pointer now technically points just barely into the next one
                    .sub(1)
                    .cast::<HeapObject>(),
            );
            thread_state.remembered_set_blocks.append(filled_block);

            let new_block = block_allocator::allocate_block();
            thread_state.remembered_set_pointer = new_block
                .first_heap_object_pointer()
                .cast::<*mut HeapObject>();
            thread_state.remembered_set_limit =
                new_block.allocation_limit().cast::<*mut HeapObject>();
        }
    }
}

pub fn for_remembered_set(
    thread_state: &mut ThreadState,
    mut action: impl FnMut(*mut *mut HeapObject),
) {
    let current_block = unsafe {
        BlockPointer::from_heap_object_pointer(
            thread_state.remembered_set_pointer.cast::<HeapObject>(),
        )
    };
    let mut current_pointer = current_block
        .first_heap_object_pointer()
        .cast::<*mut HeapObject>();
    while current_pointer < thread_state.remembered_set_pointer {
        action(current_pointer);
        current_pointer = unsafe { current_pointer.add(1) }
    }

    thread_state.remembered_set_blocks.for_blocks(|block| {
        // We only saved individual pointers so we know that we entirely filled the block without any slop
        // and we can advance it until we hit its limit
        let limit = block.allocation_limit().cast::<*mut HeapObject>();
        let mut pointer = block.first_heap_object_pointer().cast::<*mut HeapObject>();

        while pointer < limit {
            action(pointer);
            pointer = unsafe { pointer.add(1) };
        }
    });
}

pub fn free_remembered_set(thread_state: &mut ThreadState) {
    unsafe {
        let old_blocks = mem::replace(&mut thread_state.remembered_set_blocks, BlockList::new());
        block_allocator::free_block_list(old_blocks);
        let current_block = BlockPointer::from_heap_object_pointer(
            thread_state.remembered_set_pointer.cast::<HeapObject>(),
        );
        // We can re-use the current block by just resetting its allocation pointer to the start.
        // It's okay if we leave old pointers later in the block since we use the location of the pointer
        // as the last object to check anyway
        // (unlike heap objects which might leave slop after the last object and need an explicit dummy header)
        thread_state.remembered_set_pointer = current_block.first_heap_object_pointer().cast::<*mut HeapObject>();
        debug_assert_eq!(thread_state.remembered_set_limit, current_block.allocation_limit().cast::<*mut HeapObject>());
    }
}
