use std::{ptr::null_mut, sync::Mutex};

use crate::{
    allocation::AllocationState,
    gc::{block::BlockList, block_allocator, roots::ShadowStackFrame},
    heap::HeapObject,
    owning_list::OwningList,
};

// This is aligned to a cache line. We only ever have one per thread anyway
#[repr(C, align(64))]
pub struct ThreadState {
    pub shadow_stack_pointer: *mut ShadowStackFrame,
    pub allocation_pointer: *mut HeapObject,
    pub allocation_limit: *mut HeapObject,

    // See Note [Remembered set representation] in crate::gc::remembered_set
    pub remembered_set_pointer: *mut *mut HeapObject,
    pub remembered_set_limit: *mut *mut HeapObject,
    pub remembered_set_blocks: BlockList,
}

unsafe impl Send for OwningList<ThreadState> {}

impl AllocationState for ThreadState {
    fn allocation_pointer(&mut self) -> &mut *mut HeapObject {
        &mut self.allocation_pointer
    }

    fn allocation_limit(&mut self) -> &mut *mut HeapObject {
        &mut self.allocation_limit
    }
}

static THREADS: Mutex<OwningList<ThreadState>> = Mutex::new(OwningList::new());

// Create the state for a new thread and register it with the runtime.
// Completed threads should properly be disposed of again using
// vega_destroy_thread
#[allow(static_mut_refs)]
#[unsafe(no_mangle)]
pub extern "C" fn vega_create_thread_state() -> *mut ThreadState {
    let allocation_block = block_allocator::allocate_block();
    let remembered_set_block = block_allocator::allocate_block();

    let thread_state = ThreadState {
        // the initial shadow stack pointer is null so that the GC knows to stop once it is hit
        shadow_stack_pointer: null_mut(),
        allocation_pointer: allocation_block.first_heap_object_pointer(),
        allocation_limit: allocation_block.allocation_limit(),

        remembered_set_pointer: remembered_set_block
            .first_heap_object_pointer()
            .cast::<*mut HeapObject>(),
        remembered_set_limit: remembered_set_block
            .allocation_limit()
            .cast::<*mut HeapObject>(),
        remembered_set_blocks: BlockList::new(),
    };

    {
        let mut thread_list = THREADS.lock().unwrap();
        thread_list.append(thread_state)
    }
}

// Destroy a previously created thread and unregister it from the runtime.
#[unsafe(no_mangle)]
pub extern "C" fn vega_destroy_thread(thread: *mut ThreadState) {
    let mut thread_list = THREADS.lock().unwrap();
    unsafe { thread_list.delete_by_pointer(thread) };
}

