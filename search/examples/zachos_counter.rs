use lemora_pure_s::{app, zachos_seed, Order, Side, Term};
use std::env;

fn tower(n: usize) -> Term {
    let b = app(Term::S, Term::S);
    let a = app(app(Term::S, b.clone()), b.clone());
    (0..n).fold(a, |t, _| app(b.clone(), t))
}

fn tower_index(t: &Term) -> Option<usize> {
    if *t == tower(0) {
        return Some(0);
    }
    if let Term::App(l, r) = t {
        if **l == app(Term::S, Term::S) {
            return tower_index(r).and_then(|n| n.checked_add(1));
        }
    }
    None
}

fn configuration(t: &Term) -> Option<(Vec<usize>, usize, usize)> {
    let mut current = t;
    let mut frames = Vec::new();
    loop {
        if let Term::App(l, body) = current {
            if let Term::App(s, r) = l.as_ref() {
                if **s == Term::S {
                    if let Some(frame_index) = tower_index(r) {
                        frames.push(frame_index);
                        current = body;
                        continue;
                    }
                }
            }
            if let (Some(left), Some(right)) = (tower_index(l), tower_index(body)) {
                return Some((frames, left, right));
            }
        }
        return None;
    }
}

fn main() {
    let steps = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(12usize);
    let cap = 1_000_000usize;
    let mut t = zachos_seed();
    println!("step\tleaves\tredexes\taddress\tframes\tactive_pair");
    for step in 0..=steps {
        let leaves = t.leaves().expect("finite term leaf count");
        let redexes = t.redexes(Order::LeftOuter);
        let address = redexes
            .first()
            .map(|path| path.iter().map(|s| match s { Side::L => 'L', Side::R => 'R' }).collect::<String>())
            .unwrap_or_else(|| "-".to_owned());
        let (frames, left, right) = configuration(&t).expect("known tower configuration");
        println!("{step}\t{leaves}\t{}\t{address}\t{frames:?}\t({left},{right})", redexes.len());
        if step == steps {
            break;
        }
        assert_eq!(redexes.len(), 1, "tower orbit must have a unique redex");
        t = t.contract(&redexes[0], cap).expect("trace remains under leaf cap");
    }
}
