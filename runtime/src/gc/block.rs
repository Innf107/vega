use std::{debug_assert_matches, num::NonZeroUsize, ptr::NonNull};

use crate::heap::{Header, HeapObject};
use std::fmt::Debug;

pub const BLOCK_SIZE: usize = 4096;
const BLOCK_DESCRIPTOR_MASK: usize = !(BLOCK_SIZE - 1);

pub const MAX_REGULAR_BLOCK_ALLOCATION_SIZE: usize = BLOCK_SIZE - size_of::<BlockDescriptor>();

pub enum BlockSize {
    Regular,
    Large(NonZeroUsize),
}

pub struct BlockDescriptor {
    pub next: Option<BlockPointer>,
    pub previous: Option<BlockPointer>,
    pub size: BlockSize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BlockPointer {
    pub(super) contents: NonNull<u8>,
}
impl BlockPointer {
    pub fn descriptor(&self) -> *mut BlockDescriptor {
        // The descriptor is stored immediately at the start of the block
        self.contents.cast::<BlockDescriptor>().as_ptr()
    }
    /// SAFETY: the pointer must point to a valid dynamically allocated heap object.
    /// In particular, passing a statically allocated heap object (like a static array), a pointer to the null object
    /// or a null pointer is *not* valid.
    pub unsafe fn from_heap_object_pointer(heap_object: *mut HeapObject) -> Self {
        // Blocks are always aligned to BLOCK_SIZE, so we can mask off the last few bits
        // to get a pointer to the start of the block
        let content_ptr =
            heap_object.map_addr(|address| address & BLOCK_DESCRIPTOR_MASK) as *mut u8;
        let contents = unsafe { NonNull::new_unchecked(content_ptr) };
        BlockPointer { contents }
    }

    /// Return a pointer to the space for the first heap object.
    /// There is *NOT* necessarily a valid heap object there.
    ///
    /// In particular, if this block has just been allocated, the
    /// "object" this points to is just going to be uninitialized memory.
    pub fn first_heap_object_pointer(self) -> *mut HeapObject {
        // BlockDescriptor is at least 8 byte aligned, so this will give us
        // an 8 byte aligned pointer (which is what we need for a heap object)
        unsafe {
            self.contents
                .byte_add(size_of::<BlockDescriptor>())
                .as_ptr() as *mut HeapObject
        }
    }

    // Iterate over the heap objects in this block pointer.
    // This will only work correctly if the block is either completely filled
    // (such that there wouldn't be any space left for another header)
    // or ends in a Descriptor::end_of_block_header()
    pub unsafe fn iter_heap_objects(self) -> HeapObjectIterator {
        HeapObjectIterator {
            current: self.first_heap_object_pointer(),
            limit: self.allocation_limit(),
        }
    }

    pub fn allocation_limit(self) -> *mut HeapObject {
        unsafe { self.contents.byte_add(BLOCK_SIZE).as_ptr() as *mut HeapObject }
    }

    pub const SIZE_FOR_ALLOCATION: usize = BLOCK_SIZE - size_of::<BlockDescriptor>();

    // Remove a block descriptor from its current list
    pub fn unlink(self) {
        unsafe {
            let next = (*self.descriptor()).next;
            let previous = (*self.descriptor()).previous;
            match next {
                None => {}
                Some(next_pointer) => (*next_pointer.descriptor()).previous = previous,
            }
            match previous {
                None => {}
                Some(previous_pointer) => (*previous_pointer.descriptor()).next = next,
            }

            (*self.descriptor()).next = None;
            (*self.descriptor()).previous = None;
        }
        debug_assert!(self.is_unlinked());
    }
    pub fn is_unlinked(self) -> bool {
        let descriptor = unsafe { &*self.descriptor() };
        descriptor.previous.is_none() && descriptor.next.is_none()
    }
}
impl Debug for BlockPointer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.contents.fmt(f)
    }
}

pub struct HeapObjectIterator {
    current: *mut HeapObject,
    limit: *mut HeapObject,
}
impl Iterator for HeapObjectIterator {
    type Item = *mut HeapObject;

    fn next(&mut self) -> Option<Self::Item> {
        unsafe {
            if self.limit.byte_offset_from(self.current) < (size_of::<Header>() as isize) {
                None
            } else if HeapObject::header(self.current).is_end_of_block_header() {
                None
            } else {
                let heap_object: *mut HeapObject = self.current;
                self.current = self.current.byte_add(HeapObject::total_stride(heap_object));
                Some(heap_object)
            }
        }
    }
}

pub struct NonEmptyBlockList {
    first: BlockPointer,
    last: BlockPointer,
    length_in_blocks: usize,
}
impl NonEmptyBlockList {
    pub fn append(&mut self, block: BlockPointer) {
        let descriptor = block.descriptor();
        unsafe {
            debug_assert_matches!((*descriptor).next, None);
            debug_assert_matches!((*descriptor).previous, None);

            let previous = self.last;
            debug_assert_matches!((*previous.descriptor()).next, None);

            (*descriptor).previous = Some(previous);

            (*previous.descriptor()).next = Some(block);

            self.last = block;
        }
        self.length_in_blocks += 1;
    }
    pub fn for_blocks(&self, mut action: impl FnMut(BlockPointer)) {
        let mut pointer = self.first;
        loop {
            action(pointer);
            match unsafe { (*pointer.descriptor()).next } {
                None => return,
                Some(next) => pointer = next,
            }
        }
    }
}

pub struct BlockList {
    contents: Option<NonEmptyBlockList>,
}
impl BlockList {
    pub const fn new() -> Self {
        BlockList { contents: None }
    }

    pub fn append(&mut self, block: BlockPointer) {
        debug_assert!(block.is_unlinked());
        match self.contents {
            Some(ref mut non_empty_block_list) => non_empty_block_list.append(block),
            None => {
                self.contents = Some(NonEmptyBlockList {
                    first: block,
                    last: block,
                    length_in_blocks: 1,
                })
            }
        }
    }
    pub fn pop_back(&mut self) -> Option<BlockPointer> {
        match self.contents {
            None => None,
            Some(ref mut non_empty_block_list) => {
                let last_block = non_empty_block_list.last;
                debug_assert_matches!(unsafe { (*last_block.descriptor()).next }, None);
                match unsafe { (*last_block.descriptor()).previous } {
                    None => {
                        // This is the only block in the list
                        debug_assert_eq!(non_empty_block_list.first, non_empty_block_list.last);

                        self.contents = None;
                        debug_assert!(last_block.is_unlinked());
                        Some(last_block)
                    }
                    Some(previous) => {
                        unsafe {
                            debug_assert_eq!((*previous.descriptor()).next, Some(last_block));

                            (*previous.descriptor()).next = None;
                            (*last_block.descriptor()).previous = None;

                            non_empty_block_list.last = previous;
                        }
                        non_empty_block_list.length_in_blocks -= 1;

                        debug_assert!(last_block.is_unlinked());
                        Some(last_block)
                    }
                }
            }
        }
    }

    pub fn concat(&mut self, mut other: BlockList) {
        match &mut other.contents {
            None => {}
            Some(other_contents) => match &mut self.contents {
                None => *self = other,
                Some(self_contents) => unsafe {
                    (*self_contents.last.descriptor()).next = Some(other_contents.first);
                    (*other_contents.first.descriptor()).previous = Some(self_contents.last);

                    self_contents.last = other_contents.last;
                    self_contents.length_in_blocks += other_contents.length_in_blocks;
                },
            },
        }
    }

    pub fn size_in_blocks(&self) -> usize {
        match &self.contents {
            None => 0,
            Some(non_empty) => non_empty.length_in_blocks,
        }
    }

    pub fn for_blocks(&self, action: impl FnMut(BlockPointer)) {
        match &self.contents {
            None => {}
            Some(non_empty) => non_empty.for_blocks(action),
        }
    }

    // Remove a block from this block list.
    // The block needs to be part of this block list, but that invariant is not checked.
    pub unsafe fn unlink_block(&mut self, block: BlockPointer) {
        match &mut self.contents {
            None => panic!("Trying to remove block from empty block list"),
            Some(non_empty) => unsafe {
                if non_empty.first == block {
                    debug_assert_matches!((*block.descriptor()).previous, None);
                    match (*block.descriptor()).next {
                        // we removed the only block
                        None => self.contents = None,
                        Some(new_first) => {
                            non_empty.first = new_first;
                        }
                    }
                } else if non_empty.last == block {
                    debug_assert_matches!((*block.descriptor()).next, None);
                    match (*block.descriptor()).previous {
                        // we removed the only block
                        None => self.contents = None,
                        Some(new_last) => {
                            non_empty.last = new_last;
                        }
                    }
                }
                block.unlink();
            },
        }
    }
}
