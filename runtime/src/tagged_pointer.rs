use std::{hint::cold_path, sync::atomic::{AtomicPtr, Ordering}};

#[repr(C)]
pub struct TaggedPointer<T, const ALIGNMENT: usize> {
    pointer: *const T,
}
// We need to write this out manually since rust's derived Clone implementation only
// works if T also implements Clone
impl<T, const ALIGNMENT: usize> Clone for TaggedPointer<T, ALIGNMENT> {
    fn clone(&self) -> Self {
        Self {
            pointer: self.pointer,
        }
    }
}
impl<T, const ALIGNMENT: usize> Copy for TaggedPointer<T, ALIGNMENT> {}

impl<T, const ALIGNMENT: usize> TaggedPointer<T, ALIGNMENT> {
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

    pub fn pointer(self) -> *const T {
        self.pointer
            .map_addr(|address| address & !((1 << ALIGNMENT.ilog2()) - 1))
    }
    pub fn get_tag<const INDEX: u8>(self) -> bool {
        debug_assert!((1 << INDEX) < ALIGNMENT);

        self.pointer.addr() & (1 << INDEX) != 0
    }
    pub fn set_tag<const INDEX: u8>(self, value: bool) -> Self {
        let result = TaggedPointer {
            pointer: self.pointer.map_addr(|address| {
                if value {
                    address | (1 << INDEX)
                } else {
                    address & !(1 << INDEX)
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
    pub unsafe fn try_set_tag_atomically<const INDEX: u8>(&self) -> bool {
        let pointer_to_underlying = (&self.pointer) as *const *const T as *mut *mut T;
        let atomic = unsafe { AtomicPtr::from_ptr(pointer_to_underlying) };

        let current_value = atomic.load(Ordering::SeqCst);
        // We need to return early if the thread is already set since otherwise we would
        // try to override it with the same value it already was, which would make
        // the CAS succeed and spuriously return true even though we didn't actively set
        // the bit
        if current_value.addr() & (1 << INDEX) != 0 {
            return false;
        }

        let new_value = current_value.map_addr(|address| address | (1 << INDEX));

        loop {
            match atomic.compare_exchange(
                current_value,
                new_value,
                Ordering::SeqCst,
                Ordering::SeqCst,
            ) {
                // we succeeded
                Ok(_) => return true,
                Err(changed_value) => {
                    if (changed_value.addr() & (1 << INDEX)) != 0 {
                        // another thread won the race but it also set the tag we wanted to set
                        return false;
                    } else {
                        cold_path();
                        // another thread changed something else but did not set our bit so we need to try again
                    }
                }
            }
        }
    }
}
