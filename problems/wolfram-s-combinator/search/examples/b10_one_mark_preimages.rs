use lemora_pure_s::symbolic::HeadShieldProtection;

fn main() {
    let cap = 20_000;
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let initial = shield
        .materialize(1, 300)
        .expect("materialize fixed G algebra")
        .expect("initial materialization fits cap")
        .quotient()
        .expect("minimize initial algebra");

    let mut current = initial;
    println!(
        "G0_states={} G0_hole_states={:?}",
        current.algebra.accept.len(), current.hole_states
    );

    for stage in 1..=4 {
        let crossings = current
            .backward_crossings()
            .expect("exact contextual relation");
        match current.preimage(true, cap).expect("exact preimage") {
            None => {
                println!("G{stage}_closure=cap:{cap} previous_crossings={crossings}");
                break;
            }
            Some(raw) => {
                let raw_states = raw.algebra.accept.len();
                let raw_accepting = raw.algebra.accept.iter().filter(|&&x| x).count();
                let minimized = raw.quotient().expect("minimize exact preimage");
                println!(
                    "G{stage}_raw_states={raw_states} G{stage}_raw_accepting={raw_accepting} G{stage}_minimum_states={} G{stage}_backward_crossings={} G{stage}_hole_states={:?}",
                    minimized.algebra.accept.len(),
                    minimized.backward_crossings().expect("exact contextual relation"),
                    minimized.hole_states
                );
                current = minimized;
            }
        }
    }
}
