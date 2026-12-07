// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! This macro generates implementations of the `KaniIntoIter` trait for various common types that are used in `for` loops.
//! We use this trait to overwrite the Rust IntoIter trait to reduce call stacks and avoid complicated loop invariant specifications,
//! while maintaining the semantics of the loop.
use crate::{KaniIntoIter, KaniIter, KaniPtrIter};

impl<T: Clone> KaniIntoIter for Vec<T> {
    type Iter = KaniPtrIter<T>;
    fn kani_into_iter(self) -> Self::Iter {
        let s = self.iter();
        KaniPtrIter::new(s.as_slice().as_ptr(), s.len())
    }
}

pub struct KaniVecIter<T> {
    ptr: *const T,
    len: usize,
    _owner: std::vec::IntoIter<T>,
}

impl<T> KaniVecIter<T> {
    pub fn new(iter: std::vec::IntoIter<T>) -> Self {
        let slice = iter.as_slice();
        KaniVecIter { ptr: slice.as_ptr(), len: slice.len(), _owner: iter }
    }
}

impl<T: Clone> KaniIter for KaniVecIter<T> {
    type Item = T;
    fn nth(&self, i: usize) -> Self::Item {
        // SAFETY: `for`-loop contracts only call `nth` with `i < self.len`, and `_owner` keeps
        // the backing allocation alive for the lifetime of `self`.
        unsafe { (&*self.ptr.wrapping_add(i)).clone() }
    }
    fn first(&self) -> Self::Item {
        // SAFETY: `for`-loop contracts only call `first` when `self.len > 0`, and `_owner` keeps
        // the backing allocation alive for the lifetime of `self`.
        unsafe { (&*self.ptr).clone() }
    }
    fn assumption(&self) -> bool {
        // SAFETY: `_owner` is a live `std::vec::IntoIter<T>`, so `self.ptr` points to
        // `self.len` initialized elements of `T`.
        unsafe { crate::mem::is_allocated(self.ptr as *const (), self.len * size_of::<T>()) }
    }
    fn len(&self) -> usize {
        self.len
    }
}

impl<T: Clone> KaniIntoIter for std::vec::IntoIter<T> {
    type Iter = KaniVecIter<T>;
    fn kani_into_iter(self) -> Self::Iter {
        KaniVecIter::new(self)
    }
}
