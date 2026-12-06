//! Reproduce the published 11-leaf Rule 110 polynomial on its two Boolean
//! encodings, separating its finite-algebra action from native S reduction.
use lemora_pure_s::{app, Order, Term};

fn s() -> Term {
    Term::S
}

fn f() -> Term {
    app(s(), s())
}

fn t() -> Term {
    app(s(), app(app(s(), s()), s()))
}

fn rule110_term(x: Term, y: Term, z: Term) -> Term {
    let yz = app(y.clone(), z.clone());
    let zy = app(z.clone(), y.clone());
    let tail = app(app(s(), zy), s());
    let middle = app(app(s(), yz), tail);
    let first = app(app(s(), app(y, x)), middle);
    app(s(), first)
}

fn dnand(a: u8, b: u8) -> u8 {
    match (a, b) {
        (0, 3) => 2,
        (0, _) => 1,
        (2, 0 | 1) => 1,
        _ => 3,
    }
}

fn eval_dnand(term: &Term) -> u8 {
    match term {
        Term::S => 0,
        Term::App(l, r) => dnand(eval_dnand(l), eval_dnand(r)),
    }
}

fn rule110(l: bool, c: bool, r: bool) -> bool {
    match (l, c, r) {
        (true, true, true) | (true, false, false) | (false, false, false) => false,
        _ => true,
    }
}

fn main() {
    for l in [false, true] {
        for c in [false, true] {
            for r in [false, true] {
                let x = if l { t() } else { f() };
                let y = if c { t() } else { f() };
                let z = if r { t() } else { f() };
                let out = rule110_term(x, y, z);
                let expected = if rule110(l, c, r) { 2 } else { 1 };
                assert_eq!(eval_dnand(&out), expected, "input {l}{c}{r}");
                assert!(out.redexes(Order::LeftOuter).is_empty(), "input {l}{c}{r}");
                assert_eq!(out.step(Order::LeftOuter, 100_000).unwrap(), None);
                println!(
                    "{l}{c}{r} -> {} ; evalDNAND=d{expected} ; LO contractions=0 ; leaves={}",
                    u8::from(rule110(l, c, r)),
                    out.leaves().unwrap()
                );
            }
        }
    }
}
