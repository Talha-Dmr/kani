// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// kani-flags: -Z loop-contracts -Z mem-predicates

//! Check `for`-loop contracts over `core::iter::Once`, `vec::IntoIter`, and heterogeneous `Chain`.
#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]

#[kani::proof]
fn for_loop_once() {
    let val: u8 = kani::any();
    let mut sum: u32 = 0;
    #[kani::loop_invariant(sum <= kani::index as u32 * u8::MAX as u32)]
    for x in core::iter::once(val) {
        sum += x as u32;
    }
    assert!(sum <= u8::MAX as u32);
}

#[kani::proof]
fn for_loop_once_exhausted() {
    let mut it = core::iter::once(42u8);
    assert_eq!(it.next(), Some(42));
    let mut count: usize = 0;
    #[kani::loop_invariant(count == kani::index)]
    for _x in it {
        count += 1;
    }
    assert_eq!(count, 0);
}

#[kani::proof]
fn for_loop_vec_into_iter() {
    let a: [u8; 4] = kani::any();
    let v: Vec<u8> = a.to_vec();
    let mut sum: u32 = 0;
    #[kani::loop_invariant(sum <= kani::index as u32 * u8::MAX as u32)]
    #[kani::loop_modifies(&sum)]
    for x in v.into_iter() {
        sum += x as u32;
    }
    assert!(sum <= 4 * u8::MAX as u32);
}

#[kani::proof]
fn for_loop_heterogeneous_chain() {
    let a: [u8; 4] = kani::any();
    let tail: u8 = kani::any();
    let v: Vec<u8> = a.to_vec();
    let mut sum: u32 = 0;
    #[kani::loop_invariant(sum <= kani::index as u32 * u8::MAX as u32)]
    #[kani::loop_modifies(&sum)]
    for x in v.into_iter().chain(core::iter::once(tail)) {
        sum += x as u32;
    }
    assert!(sum <= 5 * u8::MAX as u32);
}

#[kani::proof]
fn for_loop_vec_into_iter_empty() {
    let v: Vec<u32> = Vec::new();
    let mut count: usize = 0;
    #[kani::loop_invariant(count == kani::index)]
    #[kani::loop_modifies(&count)]
    for _x in v.into_iter() {
        count += 1;
    }
    assert_eq!(count, 0);
}

#[kani::proof]
fn for_loop_heterogeneous_chain_range_once() {
    let tail: u32 = kani::any_where(|&x| x <= 5);
    let mut sum: u32 = 0;
    #[kani::loop_invariant(sum <= kani::index as u32 * 5)]
    for x in (0u32..4).chain(core::iter::once(tail)) {
        sum += x;
    }
    assert!(sum <= 25);
}
