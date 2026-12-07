// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 8

//! Check that loop-only locals whose mutable address is taken inside a loop
//! body (such as temporary iterators from `.iter().next()` or `.chars().next()`,
//! or a loop-body local passed as `&mut` to a helper) are added to an explicit
//! `#[kani::loop_modifies]` clause without triggering `Check that *ptr is
//! assignable` or `dereference failure: dead object`.

#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]

#[inline(never)]
fn bump(x: &mut usize) {
    *x += 1;
}

#[kani::proof]
fn slice_iter_temp_in_while() {
    let a: [u8; 4] = kani::any();
    let mut i: usize = 0;
    let mut sum: u32 = 0;
    #[kani::loop_invariant(i <= 4 && sum <= i as u32 * 255)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 4 {
        if let Some(&b) = a[i..].iter().next() {
            sum += b as u32;
        }
        i += 1;
    }
    assert!(i == 4 && sum <= 1020);
}

#[kani::proof]
fn str_chars_temp_in_while() {
    let s = "abcd";
    let mut i: usize = 0;
    let mut count: usize = 0;
    #[kani::loop_invariant(i <= 4 && count <= i)]
    #[kani::loop_modifies(&i, &count)]
    while i < 4 {
        let ch = unsafe { s.get_unchecked(i..4).chars().next().unwrap_unchecked() };
        if ch == 'a' {
            count += 1;
        }
        i += ch.len_utf8();
    }
    assert!(i == 4 && count <= 4);
}

#[kani::proof]
fn local_mut_borrow_in_while() {
    let mut i: usize = 0;
    let mut sum: usize = 0;
    #[kani::loop_invariant(i <= 4 && sum <= i * 5)]
    #[kani::loop_modifies(&i, &sum)]
    while i < 4 {
        let mut tmp = i;
        bump(&mut tmp);
        sum += tmp;
        i += 1;
    }
    assert!(i == 4 && sum <= 20);
}
