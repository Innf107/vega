use std::{
    hint::cold_path,
    sync::atomic::{AtomicPtr, Ordering},
};

#[repr(C)]
pub struct TaggedPointer<T, const ALIGNMENT: usize, const UNUSED_UPPER_BITS: u8> {
    pointer: *const T,
}
// We need to write this out manually since rust's derived Clone implementation only
// works if T also implements Clone
impl<T, const ALIGNMENT: usize, const UNUSED_UPPER_BITS: u8> Clone
    for TaggedPointer<T, ALIGNMENT, UNUSED_UPPER_BITS>
{
    fn clone(&self) -> Self {
        Self {
            pointer: self.pointer,
        }
    }
}
impl<T, const ALIGNMENT: usize, const UNUSED_UPPER_BITS: u8> Copy
    for TaggedPointer<T, ALIGNMENT, UNUSED_UPPER_BITS>
{
}

impl<T, const ALIGNMENT: usize, const UNUSED_UPPER_BITS: u8>
    TaggedPointer<T, ALIGNMENT, UNUSED_UPPER_BITS>
{
    // We cannot make new const since `pointer.addr` isn't const, even though we only use that in a debug_assert.
    // This function skips that debug_assert so that it can be used in a const context
    pub const fn new_without_assertion(pointer: *const T) -> Self {
        debug_assert!(ALIGNMENT.is_power_of_two());
        Self { pointer }
    }

    pub fn new(pointer: *const T) -> Self {
        debug_assert!(ALIGNMENT.is_power_of_two());
        debug_assert!(pointer.addr().is_multiple_of(ALIGNMENT));
        Self { pointer }
    }

    #[inline]
    pub fn pointer(self) -> *const T {
        let lower_mask = !((1 << ALIGNMENT.ilog2()) - 1);
        let upper_mask = !0 >> UNUSED_UPPER_BITS;
        self.pointer
            .map_addr(|address| address & lower_mask & upper_mask)
    }
    #[inline]
    pub fn get_tag<const INDEX: i8>(self) -> bool {
        let effective_index = Self::effective_index::<INDEX>();

        self.pointer.addr() & (1 << effective_index) != 0
    }

    #[inline]
    pub fn set_tag<const INDEX: i8>(self, value: bool) -> Self {
        let effective_index = Self::effective_index::<INDEX>();

        let result = TaggedPointer {
            pointer: self.pointer.map_addr(|address| {
                if value {
                    address | (1 << effective_index)
                } else {
                    address & !(1 << effective_index)
                }
            }),
        };
        debug_assert_eq!(result.get_tag::<INDEX>(), value);
        result
    }
    // Try to set the given tag atomically.
    // Returns true on success and false if the tag was already set (e.g. by a concurrent thread)
    //
    // SAFETY: This must not race any calls to `set_tag`
    #[inline]
    pub unsafe fn try_set_tag_atomically<const INDEX: i8>(&self) -> bool {
        let effective_index = Self::effective_index::<INDEX>();

        let pointer_to_underlying = (&self.pointer) as *const *const T as *mut *mut T;
        let atomic = unsafe { AtomicPtr::from_ptr(pointer_to_underlying) };

        let old_pointer = atomic.fetch_or(1 << effective_index, Ordering::SeqCst);

        // We only actually did anything if the old pointer did not have its bit alrady set.
        old_pointer.addr() & (1 << effective_index) == 0
    }

    const fn effective_index<const INDEX: i8>() -> u8 {
        debug_assert!(INDEX <= i8::MAX);
        debug_assert!(if INDEX >= 0 {
            (1 << INDEX) < ALIGNMENT
        } else {
            (-INDEX as u8) < UNUSED_UPPER_BITS
        });
        if INDEX > 0 {
            INDEX as u8
        } else {
            (size_of::<usize>() - INDEX as usize) as u8
        }
    }
}
