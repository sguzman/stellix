use lemora_pure_s::symbolic::{
    f3_recurrence_algebra, node, HeadShieldProtection, SymbolicAlgebra, Template,
};
use lemora_pure_s::Automaton;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;
use std::sync::Arc;

const SUMMARY_CAP: usize = 100_000;

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Head {
    S0,
    S1(usize),
    S2(usize, usize),
    Other,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Summary {
    state: usize,
    head: Head,
    one_step_targets: Vec<u64>,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum StageHead<S> {
    S0,
    S1(Arc<S>),
    S2(Arc<S>, Arc<S>),
    Other,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct StageSummary<S> {
    current: Arc<S>,
    head: StageHead<S>,
    successors: Vec<Arc<S>>,
}

fn same_arc_values<T: Eq>(left: &[Arc<T>], right: &[T]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.as_ref() == b)
}

/// Lift one exact lower-stage application operation through a successor
/// signature. This implements child contractions and the possible root
/// contraction for every fixed level.
fn combine_stage<S>(
    mut lower_app: impl FnMut(&S, &S) -> S,
    l: &StageSummary<S>,
    r: &StageSummary<S>,
) -> StageSummary<S>
where
    S: Clone + Eq + Hash + Ord,
{
    let current = Arc::new(lower_app(&l.current, &r.current));
    let head = match &l.head {
        StageHead::S0 => StageHead::S1(r.current.clone()),
        StageHead::S1(x) => StageHead::S2(x.clone(), r.current.clone()),
        StageHead::S2(_, _) | StageHead::Other => StageHead::Other,
    };

    let mut successors = HashSet::new();
    for lnext in &l.successors {
        successors.insert(Arc::new(lower_app(lnext, &r.current)));
    }
    for rnext in &r.successors {
        successors.insert(Arc::new(lower_app(&l.current, rnext)));
    }
    if let StageHead::S2(x, y) = &l.head {
        let xz = lower_app(x, &r.current);
        let yz = lower_app(y, &r.current);
        successors.insert(Arc::new(lower_app(&xz, &yz)));
    }
    let mut successors: Vec<_> = successors.into_iter().collect();
    successors.sort_unstable();
    StageSummary {
        current,
        head,
        successors,
    }
}

type Level2Head = StageHead<Summary>;
type Level2Summary = StageSummary<Summary>;
type Level3Head = StageHead<Level2Summary>;
type Level3Summary = StageSummary<Level2Summary>;
type Level4Head = StageHead<Level3Summary>;
type Level4Summary = StageSummary<Level3Summary>;
type Level5Head = StageHead<Level4Summary>;
type Level5Summary = StageSummary<Level4Summary>;
type Level6Head = StageHead<Level5Summary>;
type Level6Summary = StageSummary<Level5Summary>;

fn combine_level2(a: &SymbolicAlgebra, l: &Level2Summary, r: &Level2Summary) -> Level2Summary {
    combine_stage(|x, y| combine(a, x, y), l, r)
}

fn level2_summary(a: &SymbolicAlgebra, t: &Template) -> Level2Summary {
    match t {
        Template::S => Level2Summary {
            current: Arc::new(summarize(a, t)),
            head: Level2Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level2Summary {
            current: Arc::new(summarize(a, t)),
            head: Level2Head::Other,
            successors: Vec::new(),
        },
        Template::App(l, r) => {
            combine_level2(a, &level2_summary(a, l), &level2_summary(a, r))
        }
    }
}

fn combine_level3(a: &SymbolicAlgebra, l: &Level3Summary, r: &Level3Summary) -> Level3Summary {
    combine_stage(|x, y| combine_level2(a, x, y), l, r)
}

fn level3_summary(a: &SymbolicAlgebra, t: &Template) -> Level3Summary {
    match t {
        Template::S => Level3Summary {
            current: Arc::new(level2_summary(a, t)),
            head: Level3Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level3Summary {
            current: Arc::new(level2_summary(a, t)),
            head: Level3Head::Other,
            successors: Vec::new(),
        },
        Template::App(l, r) => combine_level3(a, &level3_summary(a, l), &level3_summary(a, r)),
    }
}

fn direct_level3_head(a: &SymbolicAlgebra, t: &Template) -> Level3Head {
    match t {
        Template::S => Level3Head::S0,
        Template::Hole(_) => Level3Head::Other,
        Template::App(l, r) => match l.as_ref() {
            Template::S => Level3Head::S1(Arc::new(level2_summary(a, r))),
            Template::App(ll, x) if **ll == Template::S => {
                Level3Head::S2(
                    Arc::new(level2_summary(a, x)),
                    Arc::new(level2_summary(a, r)),
                )
            }
            _ => Level3Head::Other,
        },
    }
}

fn probe_level3_contexts(a: &SymbolicAlgebra, seed: &Template, max_extra_s_leaves: usize) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(
        contexts.len(),
        4707,
        "unexpected bounded-context enumeration"
    );
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);

    let mut classes = HashSet::new();
    let mut max_successors = 0usize;
    for context in &contexts {
        let term = plug(context, seed);
        let summary = level3_summary(a, &term);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(
                is_one_step(&term, next),
                "successor enumerator emitted a non-step"
            );
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| level2_summary(a, next))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        assert_eq!(summary.current.as_ref(), &level2_summary(a, &term));
        assert_eq!(summary.head, direct_level3_head(a, &term));
        assert!(same_arc_values(&summary.successors, &successor_profile));
        max_successors = max_successors.max(successor_profile.len());
        classes.insert(summary);
    }
    println!(
        "level3_context_probe_contexts={} extra_s_leaves_max={} level3_classes={} max_successors={} direct_step_checks=passed",
        contexts.len(),
        max_extra_s_leaves,
        classes.len(),
        max_successors
    );
}

fn combine_level4(a: &SymbolicAlgebra, l: &Level4Summary, r: &Level4Summary) -> Level4Summary {
    combine_stage(|x, y| combine_level3(a, x, y), l, r)
}

fn level4_summary(a: &SymbolicAlgebra, t: &Template) -> Level4Summary {
    match t {
        Template::S => Level4Summary {
            current: Arc::new(level3_summary(a, t)),
            head: Level4Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level4Summary {
            current: Arc::new(level3_summary(a, t)),
            head: Level4Head::Other,
            successors: Vec::new(),
        },
        Template::App(l, r) => combine_level4(a, &level4_summary(a, l), &level4_summary(a, r)),
    }
}

fn direct_level4_head(a: &SymbolicAlgebra, t: &Template) -> Level4Head {
    match t {
        Template::S => Level4Head::S0,
        Template::Hole(_) => Level4Head::Other,
        Template::App(l, r) => match l.as_ref() {
            Template::S => Level4Head::S1(Arc::new(level3_summary(a, r))),
            Template::App(ll, x) if **ll == Template::S => {
                Level4Head::S2(
                    Arc::new(level3_summary(a, x)),
                    Arc::new(level3_summary(a, r)),
                )
            }
            _ => Level4Head::Other,
        },
    }
}

fn probe_level4_contexts(a: &SymbolicAlgebra, seed: &Template, max_extra_s_leaves: usize) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(
        contexts.len(),
        4707,
        "unexpected bounded-context enumeration"
    );
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);

    let mut classes = HashSet::new();
    let mut max_successors = 0usize;
    for context in &contexts {
        let term = plug(context, seed);
        let summary = level4_summary(a, &term);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(
                is_one_step(&term, next),
                "successor enumerator emitted a non-step"
            );
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| level3_summary(a, next))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        assert_eq!(summary.current.as_ref(), &level3_summary(a, &term));
        assert_eq!(summary.head, direct_level4_head(a, &term));
        assert!(same_arc_values(&summary.successors, &successor_profile));
        max_successors = max_successors.max(successor_profile.len());
        classes.insert(summary);
    }
    println!(
        "level4_context_probe_contexts={} extra_s_leaves_max={} level4_classes={} max_successors={} successor_signatures=matched",
        contexts.len(),
        max_extra_s_leaves,
        classes.len(),
        max_successors
    );
}

fn combine_level5(a: &SymbolicAlgebra, l: &Level5Summary, r: &Level5Summary) -> Level5Summary {
    combine_stage(|x, y| combine_level4(a, x, y), l, r)
}

fn level5_summary(a: &SymbolicAlgebra, t: &Template) -> Level5Summary {
    match t {
        Template::S => Level5Summary {
            current: Arc::new(level4_summary(a, t)),
            head: Level5Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level5Summary {
            current: Arc::new(level4_summary(a, t)),
            head: Level5Head::Other,
            successors: Vec::new(),
        },
        Template::App(l, r) => combine_level5(a, &level5_summary(a, l), &level5_summary(a, r)),
    }
}

fn g4_accepts(a: &SymbolicAlgebra, summary: &Level2Summary) -> bool {
    pure_g3_accepts(a, &summary.current)
        || summary
            .successors
            .iter()
            .any(|next| pure_g3_accepts(a, next))
}

fn g5_accepts(a: &SymbolicAlgebra, summary: &Level3Summary) -> bool {
    g4_accepts(a, &summary.current) || summary.successors.iter().any(|next| g4_accepts(a, next))
}

fn g6_accepts(a: &SymbolicAlgebra, summary: &Level4Summary) -> bool {
    g5_accepts(a, &summary.current) || summary.successors.iter().any(|next| g5_accepts(a, next))
}

fn g7_accepts(a: &SymbolicAlgebra, summary: &Level5Summary) -> bool {
    g6_accepts(a, &summary.current) || summary.successors.iter().any(|next| g6_accepts(a, next))
}

fn combine_level6(a: &SymbolicAlgebra, l: &Level6Summary, r: &Level6Summary) -> Level6Summary {
    combine_stage(|x, y| combine_level5(a, x, y), l, r)
}

fn level6_summary(a: &SymbolicAlgebra, t: &Template) -> Level6Summary {
    match t {
        Template::S => Level6Summary {
            current: Arc::new(level5_summary(a, t)),
            head: Level6Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level6Summary {
            current: Arc::new(level5_summary(a, t)),
            head: Level6Head::Other,
            successors: Vec::new(),
        },
        Template::App(l, r) => combine_level6(a, &level6_summary(a, l), &level6_summary(a, r)),
    }
}

fn g8_accepts(a: &SymbolicAlgebra, summary: &Level6Summary) -> bool {
    g7_accepts(a, &summary.current)
        || summary.successors.iter().any(|next| g7_accepts(a, next))
}

macro_rules! define_signature_level {
    (
        $head:ident, $summary:ident, $combine:ident, $summarize:ident,
        $direct_head:ident, $accepts:ident, $lower:ty,
        $lower_combine:path, $lower_summarize:path, $lower_accepts:path
    ) => {
        type $head = StageHead<$lower>;
        type $summary = StageSummary<$lower>;

        fn $combine(
            a: &SymbolicAlgebra,
            left: &$summary,
            right: &$summary,
        ) -> $summary {
            combine_stage(|x, y| $lower_combine(a, x, y), left, right)
        }

        fn $summarize(a: &SymbolicAlgebra, term: &Template) -> $summary {
            match term {
                Template::S => $summary {
                    current: Arc::new($lower_summarize(a, term)),
                    head: StageHead::S0,
                    successors: Vec::new(),
                },
                Template::Hole(_) => $summary {
                    current: Arc::new($lower_summarize(a, term)),
                    head: StageHead::Other,
                    successors: Vec::new(),
                },
                Template::App(left, right) => $combine(
                    a,
                    &$summarize(a, left),
                    &$summarize(a, right),
                ),
            }
        }

        fn $direct_head(a: &SymbolicAlgebra, term: &Template) -> $head {
            match term {
                Template::S => StageHead::S0,
                Template::Hole(_) => StageHead::Other,
                Template::App(left, right) => match left.as_ref() {
                    Template::S => StageHead::S1(Arc::new($lower_summarize(a, right))),
                    Template::App(ll, x) if **ll == Template::S => StageHead::S2(
                        Arc::new($lower_summarize(a, x)),
                        Arc::new($lower_summarize(a, right)),
                    ),
                    _ => StageHead::Other,
                },
            }
        }

        fn $accepts(a: &SymbolicAlgebra, summary: &$summary) -> bool {
            $lower_accepts(a, &summary.current)
                || summary
                    .successors
                    .iter()
                    .any(|next| $lower_accepts(a, next))
        }
    };
}

define_signature_level!(
    Level7Head,
    Level7Summary,
    combine_level7,
    level7_summary,
    direct_level7_head,
    g9_accepts,
    Level6Summary,
    combine_level6,
    level6_summary,
    g8_accepts
);
define_signature_level!(
    Level8Head,
    Level8Summary,
    combine_level8,
    level8_summary,
    direct_level8_head,
    g10_accepts,
    Level7Summary,
    combine_level7,
    level7_summary,
    g9_accepts
);
define_signature_level!(
    Level9Head,
    Level9Summary,
    combine_level9,
    level9_summary,
    direct_level9_head,
    g11_accepts,
    Level8Summary,
    combine_level8,
    level8_summary,
    g10_accepts
);
define_signature_level!(
    Level10Head,
    Level10Summary,
    combine_level10,
    level10_summary,
    direct_level10_head,
    g12_accepts,
    Level9Summary,
    combine_level9,
    level9_summary,
    g11_accepts
);
define_signature_level!(
    Level11Head,
    Level11Summary,
    combine_level11,
    level11_summary,
    direct_level11_head,
    g13_accepts,
    Level10Summary,
    combine_level10,
    level10_summary,
    g12_accepts
);
define_signature_level!(
    Level12Head,
    Level12Summary,
    combine_level12,
    level12_summary,
    direct_level12_head,
    g14_accepts,
    Level11Summary,
    combine_level11,
    level11_summary,
    g13_accepts
);
define_signature_level!(
    Level13Head,
    Level13Summary,
    combine_level13,
    level13_summary,
    direct_level13_head,
    g15_accepts,
    Level12Summary,
    combine_level12,
    level12_summary,
    g14_accepts
);
define_signature_level!(
    Level14Head,
    Level14Summary,
    combine_level14,
    level14_summary,
    direct_level14_head,
    g16_accepts,
    Level13Summary,
    combine_level13,
    level13_summary,
    g15_accepts
);
define_signature_level!(
    Level15Head,
    Level15Summary,
    combine_level15,
    level15_summary,
    direct_level15_head,
    g17_accepts,
    Level14Summary,
    combine_level14,
    level14_summary,
    g16_accepts
);

const COMPACT_STAGE_COUNT: usize = 14;
const COMPACT_SIGNATURE_CAP: usize = 100_000;
const COMPACT_APPLICATION_CAP: usize = 250_000;
const COMPACT_SUCCESSOR_CAP: usize = 500_000;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum CompactHead {
    S0,
    S1(usize),
    S2(usize, usize),
    Other,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct CompactStage {
    current: usize,
    head: CompactHead,
    successors: Vec<usize>,
}

struct CompactSignatureEngine {
    base: Vec<Summary>,
    base_ids: HashMap<Summary, usize>,
    stages: Vec<Vec<CompactStage>>,
    stage_ids: Vec<HashMap<CompactStage, usize>>,
    applications: Vec<HashMap<(usize, usize), usize>>,
    acceptance: Vec<HashMap<usize, bool>>,
    signature_count: usize,
    application_count: usize,
    successor_count: usize,
}

impl CompactSignatureEngine {
    fn new() -> Self {
        Self {
            base: Vec::new(),
            base_ids: HashMap::new(),
            stages: (0..COMPACT_STAGE_COUNT).map(|_| Vec::new()).collect(),
            stage_ids: (0..COMPACT_STAGE_COUNT)
                .map(|_| HashMap::new())
                .collect(),
            applications: (0..=COMPACT_STAGE_COUNT)
                .map(|_| HashMap::new())
                .collect(),
            acceptance: (0..=COMPACT_STAGE_COUNT)
                .map(|_| HashMap::new())
                .collect(),
            signature_count: 0,
            application_count: 0,
            successor_count: 0,
        }
    }

    fn intern_base(&mut self, summary: Summary) -> Result<usize, &'static str> {
        if let Some(&id) = self.base_ids.get(&summary) {
            return Ok(id);
        }
        if self.signature_count >= COMPACT_SIGNATURE_CAP {
            return Err("signature_cap");
        }
        let id = self.base.len();
        self.base.push(summary.clone());
        self.base_ids.insert(summary, id);
        self.signature_count += 1;
        Ok(id)
    }

    fn intern_stage(
        &mut self,
        stage: usize,
        signature: CompactStage,
    ) -> Result<usize, &'static str> {
        if let Some(&id) = self.stage_ids[stage].get(&signature) {
            return Ok(id);
        }
        if self.signature_count >= COMPACT_SIGNATURE_CAP {
            return Err("signature_cap");
        }
        if self.successor_count + signature.successors.len() > COMPACT_SUCCESSOR_CAP {
            return Err("successor_cap");
        }
        let id = self.stages[stage].len();
        self.successor_count += signature.successors.len();
        self.stages[stage].push(signature.clone());
        self.stage_ids[stage].insert(signature, id);
        self.signature_count += 1;
        Ok(id)
    }

    fn apply_base(
        &mut self,
        a: &SymbolicAlgebra,
        left: usize,
        right: usize,
    ) -> Result<usize, &'static str> {
        if let Some(&id) = self.applications[0].get(&(left, right)) {
            return Ok(id);
        }
        if self.application_count >= COMPACT_APPLICATION_CAP {
            return Err("application_cap");
        }
        let result = combine(a, &self.base[left], &self.base[right]);
        let id = self.intern_base(result)?;
        self.applications[0].insert((left, right), id);
        self.application_count += 1;
        Ok(id)
    }

    fn apply_lower(
        &mut self,
        stage: usize,
        a: &SymbolicAlgebra,
        left: usize,
        right: usize,
    ) -> Result<usize, &'static str> {
        if stage == 0 {
            self.apply_base(a, left, right)
        } else {
            self.apply_stage(stage - 1, a, left, right)
        }
    }

    fn apply_stage(
        &mut self,
        stage: usize,
        a: &SymbolicAlgebra,
        left: usize,
        right: usize,
    ) -> Result<usize, &'static str> {
        let application_index = stage + 1;
        if let Some(&id) = self.applications[application_index].get(&(left, right)) {
            return Ok(id);
        }
        if self.application_count >= COMPACT_APPLICATION_CAP {
            return Err("application_cap");
        }
        let l = self.stages[stage][left].clone();
        let r = self.stages[stage][right].clone();
        let current = self.apply_lower(stage, a, l.current, r.current)?;
        let head = match l.head {
            CompactHead::S0 => CompactHead::S1(r.current),
            CompactHead::S1(x) => CompactHead::S2(x, r.current),
            CompactHead::S2(_, _) | CompactHead::Other => CompactHead::Other,
        };
        let mut successors = Vec::new();
        for next in l.successors {
            successors.push(self.apply_lower(stage, a, next, r.current)?);
        }
        for next in r.successors {
            successors.push(self.apply_lower(stage, a, l.current, next)?);
        }
        if let CompactHead::S2(x, y) = l.head {
            let xz = self.apply_lower(stage, a, x, r.current)?;
            let yz = self.apply_lower(stage, a, y, r.current)?;
            successors.push(self.apply_lower(stage, a, xz, yz)?);
        }
        successors.sort_unstable();
        successors.dedup();
        let id = self.intern_stage(
            stage,
            CompactStage {
                current,
                head,
                successors,
            },
        )?;
        self.applications[application_index].insert((left, right), id);
        self.application_count += 1;
        Ok(id)
    }

    fn accepts(
        &mut self,
        a: &SymbolicAlgebra,
        level: usize,
        id: usize,
    ) -> bool {
        if let Some(&accepted) = self.acceptance[level].get(&id) {
            return accepted;
        }
        let accepted = if level == 0 {
            pure_g3_accepts(a, &self.base[id])
        } else {
            let signature = self.stages[level - 1][id].clone();
            self.accepts(a, level - 1, signature.current)
                || signature
                    .successors
                    .into_iter()
                    .any(|next| self.accepts(a, level - 1, next))
        };
        self.acceptance[level].insert(id, accepted);
        accepted
    }
}

fn compact_signature_vector(
    a: &SymbolicAlgebra,
    term: &Template,
    engine: &mut CompactSignatureEngine,
    term_cache: &mut HashMap<Template, Vec<usize>>,
) -> Result<Vec<usize>, &'static str> {
    if let Some(ids) = term_cache.get(term) {
        return Ok(ids.clone());
    }
    let ids = match term {
        Template::S | Template::Hole(_) => {
            let mut ids = vec![engine.intern_base(summarize(a, term))?];
            let head = if matches!(term, Template::S) {
                CompactHead::S0
            } else {
                CompactHead::Other
            };
            for stage in 0..COMPACT_STAGE_COUNT {
                let id = engine.intern_stage(
                    stage,
                    CompactStage {
                        current: ids[stage],
                        head: head.clone(),
                        successors: Vec::new(),
                    },
                )?;
                ids.push(id);
            }
            ids
        }
        Template::App(left, right) => {
            let left = compact_signature_vector(a, left, engine, term_cache)?;
            let right = compact_signature_vector(a, right, engine, term_cache)?;
            let mut ids = Vec::with_capacity(COMPACT_STAGE_COUNT + 1);
            ids.push(engine.apply_base(a, left[0], right[0])?);
            for stage in 0..COMPACT_STAGE_COUNT {
                ids.push(engine.apply_stage(stage, a, left[stage + 1], right[stage + 1])?);
            }
            ids
        }
    };
    term_cache.insert(term.clone(), ids.clone());
    Ok(ids)
}

fn compact_direct_head(
    a: &SymbolicAlgebra,
    term: &Template,
    engine: &mut CompactSignatureEngine,
    term_cache: &mut HashMap<Template, Vec<usize>>,
) -> Result<CompactHead, &'static str> {
    match term {
        Template::S => Ok(CompactHead::S0),
        Template::Hole(_) => Ok(CompactHead::Other),
        Template::App(left, right) => match left.as_ref() {
            Template::S => Ok(CompactHead::S1(compact_signature_vector(
                a, right, engine, term_cache,
            )?[COMPACT_STAGE_COUNT - 1])),
            Template::App(ll, x) if **ll == Template::S => Ok(CompactHead::S2(
                compact_signature_vector(a, x, engine, term_cache)?
                    [COMPACT_STAGE_COUNT - 1],
                compact_signature_vector(a, right, engine, term_cache)?
                    [COMPACT_STAGE_COUNT - 1],
            )),
            _ => Ok(CompactHead::Other),
        },
    }
}

fn probe_level15_compact(
    a: &SymbolicAlgebra,
    seed: &Template,
    max_extra_s_leaves: usize,
    context_limit: usize,
) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(contexts.len(), 4707, "unexpected bounded-context enumeration");
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);
    assert!(context_limit > 0 && context_limit <= contexts.len());

    let mut engine = CompactSignatureEngine::new();
    let mut term_cache = HashMap::new();
    let mut max_successors = 0usize;
    let mut stage_counts = [0usize; 15];
    let progress_interval = (context_limit / 8).max(1);
    for (index, context) in contexts.iter().take(context_limit).enumerate() {
        let term = plug(context, seed);
        let ids = match compact_signature_vector(a, &term, &mut engine, &mut term_cache) {
            Ok(ids) => ids,
            Err(reason) => {
                println!(
                    "level15_compact_probe=unknown reason={reason} processed={} context_limit={} signatures={} applications={} successors={}",
                    index,
                    context_limit,
                    engine.signature_count,
                    engine.application_count,
                    engine.successor_count,
                );
                return;
            }
        };
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(is_one_step(&term, next), "successor enumerator emitted a non-step");
        }
        let mut successor_profile = Vec::with_capacity(direct_successors.len());
        for next in &direct_successors {
            match compact_signature_vector(a, next, &mut engine, &mut term_cache) {
                Ok(next_ids) => successor_profile.push(next_ids[COMPACT_STAGE_COUNT - 1]),
                Err(reason) => {
                    println!(
                        "level15_compact_probe=unknown reason={reason} processed={} context_limit={} signatures={} applications={} successors={}",
                        index,
                        context_limit,
                        engine.signature_count,
                        engine.application_count,
                        engine.successor_count,
                    );
                    return;
                }
            }
        }
        successor_profile.sort_unstable();
        successor_profile.dedup();
        let top = engine.stages[COMPACT_STAGE_COUNT - 1][ids[COMPACT_STAGE_COUNT]].clone();
        assert_eq!(top.current, ids[COMPACT_STAGE_COUNT - 1]);
        assert_eq!(top.head, compact_direct_head(a, &term, &mut engine, &mut term_cache).unwrap());
        assert_eq!(top.successors, successor_profile);
        max_successors = max_successors.max(successor_profile.len());
        let accepts: [bool; 15] = std::array::from_fn(|level| engine.accepts(a, level, ids[level]));
        assert!(accepts.windows(2).all(|pair| !pair[0] || pair[1]));
        for (count, accepted) in stage_counts.iter_mut().zip(accepts) {
            *count += usize::from(accepted);
        }
        if (index + 1) % progress_interval == 0 {
            eprintln!("level15_compact_probe_progress={}/{}", index + 1, context_limit);
        }
        if (index + 1) % 64 == 0 {
            term_cache.clear();
        }
    }
    println!(
        "level15_compact_probe_contexts={} enumerated_contexts={} extra_s_leaves_max={} level15_classes={} max_successors={} G3_to_G17={:?} signatures={} applications={} successor_entries={} successor_signatures=matched",
        context_limit,
        contexts.len(),
        max_extra_s_leaves,
        engine.stages[COMPACT_STAGE_COUNT - 1].len(),
        max_successors,
        stage_counts,
        engine.signature_count,
        engine.application_count,
        engine.successor_count,
    );
}

fn level14_summary_cached(
    a: &SymbolicAlgebra,
    term: &Template,
    cache: &mut HashMap<Template, Level14Summary>,
) -> Level14Summary {
    if let Some(summary) = cache.get(term) {
        return summary.clone();
    }
    let summary = match term {
        Template::S => Level14Summary {
            current: Arc::new(level13_summary(a, term)),
            head: Level14Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level14Summary {
            current: Arc::new(level13_summary(a, term)),
            head: Level14Head::Other,
            successors: Vec::new(),
        },
        Template::App(left, right) => combine_level14(
            a,
            &level14_summary_cached(a, left, cache),
            &level14_summary_cached(a, right, cache),
        ),
    };
    cache.insert(term.clone(), summary.clone());
    summary
}

fn level15_summary_cached(
    a: &SymbolicAlgebra,
    term: &Template,
    cache: &mut HashMap<Template, Level15Summary>,
    lower_cache: &mut HashMap<Template, Level14Summary>,
) -> Level15Summary {
    if let Some(summary) = cache.get(term) {
        return summary.clone();
    }
    let summary = match term {
        Template::S => Level15Summary {
            current: Arc::new(level14_summary_cached(a, term, lower_cache)),
            head: Level15Head::S0,
            successors: Vec::new(),
        },
        Template::Hole(_) => Level15Summary {
            current: Arc::new(level14_summary_cached(a, term, lower_cache)),
            head: Level15Head::Other,
            successors: Vec::new(),
        },
        Template::App(left, right) => combine_level15(
            a,
            &level15_summary_cached(a, left, cache, lower_cache),
            &level15_summary_cached(a, right, cache, lower_cache),
        ),
    };
    cache.insert(term.clone(), summary.clone());
    summary
}

fn direct_level15_head_cached(
    a: &SymbolicAlgebra,
    term: &Template,
    lower_cache: &mut HashMap<Template, Level14Summary>,
) -> Level15Head {
    match term {
        Template::S => Level15Head::S0,
        Template::Hole(_) => Level15Head::Other,
        Template::App(left, right) => match left.as_ref() {
            Template::S => Level15Head::S1(Arc::new(level14_summary_cached(
                a,
                right,
                lower_cache,
            ))),
            Template::App(ll, x) if **ll == Template::S => Level15Head::S2(
                Arc::new(level14_summary_cached(a, x, lower_cache)),
                Arc::new(level14_summary_cached(a, right, lower_cache)),
            ),
            _ => Level15Head::Other,
        },
    }
}

fn probe_level15_contexts(
    a: &SymbolicAlgebra,
    seed: &Template,
    max_extra_s_leaves: usize,
    context_limit: usize,
) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(
        contexts.len(),
        4707,
        "unexpected bounded-context enumeration"
    );
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);
    assert!(context_limit > 0 && context_limit <= contexts.len());

    let mut max_successors = 0usize;
    let mut stage_counts = [0usize; 15];
    let mut level14_cache = HashMap::new();
    let mut level15_cache = HashMap::new();
    let progress_interval = (context_limit / 8).max(1);
    for (index, context) in contexts.iter().take(context_limit).enumerate() {
        let term = plug(context, seed);
        let summary = level15_summary_cached(a, &term, &mut level15_cache, &mut level14_cache);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(
                is_one_step(&term, next),
                "successor enumerator emitted a non-step"
            );
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| level14_summary_cached(a, next, &mut level14_cache))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        assert_eq!(
            summary.current.as_ref(),
            &level14_summary_cached(a, &term, &mut level14_cache)
        );
        assert_eq!(
            summary.head,
            direct_level15_head_cached(a, &term, &mut level14_cache)
        );
        assert!(same_arc_values(&summary.successors, &successor_profile));
        max_successors = max_successors.max(successor_profile.len());

        let s14 = &summary.current;
        let s13 = &s14.current;
        let s12 = &s13.current;
        let s11 = &s12.current;
        let s10 = &s11.current;
        let s9 = &s10.current;
        let s8 = &s9.current;
        let s7 = &s8.current;
        let s6 = &s7.current;
        let s5 = &s6.current;
        let s4 = &s5.current;
        let s3 = &s4.current;
        let s2 = &s3.current;
        let s1 = &s2.current;
        let accepts = [
            pure_g3_accepts(a, s1),
            g4_accepts(a, s2),
            g5_accepts(a, s3),
            g6_accepts(a, s4),
            g7_accepts(a, s5),
            g8_accepts(a, s6),
            g9_accepts(a, s7),
            g10_accepts(a, s8),
            g11_accepts(a, s9),
            g12_accepts(a, s10),
            g13_accepts(a, s11),
            g14_accepts(a, s12),
            g15_accepts(a, s13),
            g16_accepts(a, s14),
            g17_accepts(a, &summary),
        ];
        assert!(accepts.windows(2).all(|pair| !pair[0] || pair[1]));
        for (count, accepted) in stage_counts.iter_mut().zip(accepts) {
            *count += usize::from(accepted);
        }
        if (index + 1) % progress_interval == 0 {
            eprintln!("level15_context_probe_progress={}/{}", index + 1, context_limit);
        }
        if (index + 1) % 64 == 0 {
            level14_cache.clear();
            level15_cache.clear();
        }
    }
    println!(
        "level15_context_probe_contexts={} enumerated_contexts={} extra_s_leaves_max={} signature_classes=not_counted max_successors={} G3_to_G17={:?} successor_signatures=matched",
        context_limit,
        contexts.len(),
        max_extra_s_leaves,
        max_successors,
        stage_counts,
    );
}

fn direct_level6_head(a: &SymbolicAlgebra, t: &Template) -> Level6Head {
    match t {
        Template::S => Level6Head::S0,
        Template::Hole(_) => Level6Head::Other,
        Template::App(l, r) => match l.as_ref() {
            Template::S => Level6Head::S1(Arc::new(level5_summary(a, r))),
            Template::App(ll, x) if **ll == Template::S => {
                Level6Head::S2(
                    Arc::new(level5_summary(a, x)),
                    Arc::new(level5_summary(a, r)),
                )
            }
            _ => Level6Head::Other,
        },
    }
}

fn probe_level6_contexts(a: &SymbolicAlgebra, seed: &Template, max_extra_s_leaves: usize) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(
        contexts.len(),
        4707,
        "unexpected bounded-context enumeration"
    );
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);

    let mut classes = HashSet::new();
    let mut max_successors = 0usize;
    let mut stage_counts = [0usize; 6];
    for context in &contexts {
        let term = plug(context, seed);
        let summary = level6_summary(a, &term);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(
                is_one_step(&term, next),
                "successor enumerator emitted a non-step"
            );
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| level5_summary(a, next))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        assert_eq!(summary.current.as_ref(), &level5_summary(a, &term));
        assert_eq!(summary.head, direct_level6_head(a, &term));
        assert!(same_arc_values(&summary.successors, &successor_profile));
        max_successors = max_successors.max(successor_profile.len());
        let accepts = [
            pure_g3_accepts(a, &summary.current.current.current.current.current),
            g4_accepts(a, &summary.current.current.current.current),
            g5_accepts(a, &summary.current.current.current),
            g6_accepts(a, &summary.current.current),
            g7_accepts(a, &summary.current),
            g8_accepts(a, &summary),
        ];
        assert!(accepts.windows(2).all(|pair| !pair[0] || pair[1]));
        for (count, accepted) in stage_counts.iter_mut().zip(accepts) {
            *count += usize::from(accepted);
        }
        classes.insert(summary);
    }
    println!(
        "level6_context_probe_contexts={} extra_s_leaves_max={} level6_classes={} max_successors={} G3={} G4={} G5={} G6={} G7={} G8={} successor_signatures=matched",
        contexts.len(),
        max_extra_s_leaves,
        classes.len(),
        max_successors,
        stage_counts[0],
        stage_counts[1],
        stage_counts[2],
        stage_counts[3],
        stage_counts[4],
        stage_counts[5],
    );
}

fn direct_level5_head(a: &SymbolicAlgebra, t: &Template) -> Level5Head {
    match t {
        Template::S => Level5Head::S0,
        Template::Hole(_) => Level5Head::Other,
        Template::App(l, r) => match l.as_ref() {
            Template::S => Level5Head::S1(Arc::new(level4_summary(a, r))),
            Template::App(ll, x) if **ll == Template::S => {
                Level5Head::S2(
                    Arc::new(level4_summary(a, x)),
                    Arc::new(level4_summary(a, r)),
                )
            }
            _ => Level5Head::Other,
        },
    }
}

fn probe_level5_contexts(a: &SymbolicAlgebra, seed: &Template, max_extra_s_leaves: usize) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(
        contexts.len(),
        4707,
        "unexpected bounded-context enumeration"
    );
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);

    let mut classes = HashSet::new();
    let mut max_successors = 0usize;
    let mut g3_count = 0usize;
    let mut g4_count = 0usize;
    let mut g5_count = 0usize;
    let mut g6_count = 0usize;
    let mut g7_count = 0usize;
    for context in &contexts {
        let term = plug(context, seed);
        let summary = level5_summary(a, &term);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(
                is_one_step(&term, next),
                "successor enumerator emitted a non-step"
            );
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| level4_summary(a, next))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        assert_eq!(summary.current.as_ref(), &level4_summary(a, &term));
        assert_eq!(summary.head, direct_level5_head(a, &term));
        assert!(same_arc_values(&summary.successors, &successor_profile));
        max_successors = max_successors.max(successor_profile.len());
        let accepts = [
            pure_g3_accepts(a, &summary.current.current.current.current),
            g4_accepts(a, &summary.current.current.current),
            g5_accepts(a, &summary.current.current),
            g6_accepts(a, &summary.current),
            g7_accepts(a, &summary),
        ];
        assert!(accepts.windows(2).all(|pair| !pair[0] || pair[1]));
        g3_count += usize::from(accepts[0]);
        g4_count += usize::from(accepts[1]);
        g5_count += usize::from(accepts[2]);
        g6_count += usize::from(accepts[3]);
        g7_count += usize::from(accepts[4]);
        classes.insert(summary);
    }
    println!(
        "level5_context_probe_contexts={} extra_s_leaves_max={} level5_classes={} max_successors={} G3={} G4={} G5={} G6={} G7={} successor_signatures=matched",
        contexts.len(),
        max_extra_s_leaves,
        classes.len(),
        max_successors,
        g3_count,
        g4_count,
        g5_count,
        g6_count,
        g7_count,
    );
}

#[derive(Clone, Copy, Debug)]
enum PureRepresentative {
    Leaf,
    App(usize, usize),
}

fn pure_summary_states_capped(
    a: &SymbolicAlgebra,
    cap: usize,
) -> Result<(Vec<Summary>, Vec<PureRepresentative>), (Vec<Summary>, Vec<PureRepresentative>)> {
    let initial = summarize(a, &Template::S);
    let mut states = vec![initial.clone()];
    let mut representatives = vec![PureRepresentative::Leaf];
    let mut seen = HashSet::from([initial.clone()]);
    let mut queue = VecDeque::from([0usize]);
    while let Some(next_index) = queue.pop_front() {
        let next_state = states[next_index].clone();
        let previous_count = states.len();
        for index in 0..previous_count {
            let previous = states[index].clone();
            for (candidate, representative) in [
                (
                    combine(a, &next_state, &previous),
                    PureRepresentative::App(next_index, index),
                ),
                (
                    combine(a, &previous, &next_state),
                    PureRepresentative::App(index, next_index),
                ),
            ] {
                if !seen.contains(&candidate) {
                    if states.len() >= cap {
                        return Err((states, representatives));
                    }
                    seen.insert(candidate.clone());
                    states.push(candidate.clone());
                    representatives.push(representative);
                    queue.push_back(states.len() - 1);
                }
            }
        }
    }
    Ok((states, representatives))
}

fn minimized_pure_g3(
    a: &SymbolicAlgebra,
    states: Vec<Summary>,
) -> Result<SymbolicAlgebra, String> {
    let ids: HashMap<_, _> = states
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, state)| (state, index))
        .collect();
    let Some(delta) = states
        .iter()
        .map(|left| {
            states
                .iter()
                .map(|right| ids.get(&combine(a, left, right)).copied())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Err("summary_transition_missing_from_closure".to_string());
    };
    let accept = states
        .iter()
        .map(|state| pure_g3_accepts(a, state))
        .collect();
    let leaf = ids[&states[0]];
    let raw = SymbolicAlgebra {
        algebra: Automaton { leaf, delta, accept },
        hole_states: Vec::new(),
    };
    raw.quotient()
        .map_err(|error| format!("summary_quotient_error={error:?}"))
}

fn pure_g3_accepts(a: &SymbolicAlgebra, summary: &Summary) -> bool {
    a.algebra.accept[summary.state]
        || target_states(&summary.one_step_targets, a.algebra.accept.len())
            .into_iter()
            .any(|q| a.algebra.accept[q])
}

fn pure_context_profile_lower_bound(a: &SymbolicAlgebra, states: &[Summary], context_cap: usize) -> usize {
    let contexts = states.len().min(context_cap);
    let profile_bits = 1 + 2 * contexts;
    let mut profiles = Vec::with_capacity(states.len());
    for state in states {
        let mut profile = vec![0u64; profile_bits.div_ceil(64)];
        if pure_g3_accepts(a, state) {
            profile[0] |= 1;
        }
        profiles.push(profile);
    }
    for context_index in 0..contexts {
        let context = &states[context_index];
        for (state_index, state) in states.iter().enumerate() {
            if pure_g3_accepts(a, &combine(a, state, context)) {
                let bit = 1 + 2 * context_index;
                profiles[state_index][bit / 64] |= 1u64 << (bit % 64);
            }
            if pure_g3_accepts(a, &combine(a, context, state)) {
                let bit = 2 + 2 * context_index;
                profiles[state_index][bit / 64] |= 1u64 << (bit % 64);
            }
        }
        let distinct: HashSet<_> = profiles.iter().collect();
        if distinct.len() == states.len() {
            return distinct.len();
        }
    }
    profiles.iter().collect::<HashSet<_>>().len()
}

fn pure_representatives_valid(representatives: &[PureRepresentative]) -> bool {
    representatives.iter().enumerate().all(|(index, representative)| {
        match representative {
            PureRepresentative::Leaf => index == 0,
            PureRepresentative::App(left, right) => *left < index && *right < index,
        }
    })
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum QuotientHead {
    S0,
    S1(usize),
    S2(usize, usize),
    Other,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct QuotientStageSummary {
    current: usize,
    head: QuotientHead,
    successors: Vec<usize>,
}

fn combine_quotient_stage(
    a: &Automaton,
    left: &QuotientStageSummary,
    right: &QuotientStageSummary,
) -> QuotientStageSummary {
    let current = a.delta[left.current][right.current];
    let head = match left.head {
        QuotientHead::S0 => QuotientHead::S1(right.current),
        QuotientHead::S1(x) => QuotientHead::S2(x, right.current),
        QuotientHead::S2(_, _) | QuotientHead::Other => QuotientHead::Other,
    };
    let mut successors = HashSet::new();
    for &next in &left.successors {
        successors.insert(a.delta[next][right.current]);
    }
    for &next in &right.successors {
        successors.insert(a.delta[left.current][next]);
    }
    if let QuotientHead::S2(x, y) = left.head {
        let xz = a.delta[x][right.current];
        let yz = a.delta[y][right.current];
        successors.insert(a.delta[xz][yz]);
    }
    let mut successors: Vec<_> = successors.into_iter().collect();
    successors.sort_unstable();
    QuotientStageSummary {
        current,
        head,
        successors,
    }
}

fn pure_quotient_stage_closure(
    a: &Automaton,
    state_cap: usize,
    successor_cap: usize,
    total_successor_cap: usize,
) -> Result<Vec<QuotientStageSummary>, String> {
    let initial = QuotientStageSummary {
        current: a.leaf,
        head: QuotientHead::S0,
        successors: Vec::new(),
    };
    let mut states = vec![initial.clone()];
    let mut seen = HashSet::from([initial.clone()]);
    let mut queue = VecDeque::from([initial]);
    let mut total_successors = 0;
    while let Some(next_state) = queue.pop_front() {
        let previous_count = states.len();
        for index in 0..previous_count {
            let previous = states[index].clone();
            for candidate in [
                combine_quotient_stage(a, &next_state, &previous),
                combine_quotient_stage(a, &previous, &next_state),
            ] {
                if candidate.successors.len() > successor_cap {
                    return Err(format!(
                        "successor cap: states={} total_successors={} candidate_successors={}",
                        states.len(), total_successors, candidate.successors.len()
                    ));
                }
                if !seen.contains(&candidate) {
                    if states.len() >= state_cap {
                        return Err(format!(
                            "state cap: states={} total_successors={total_successors}",
                            states.len()
                        ));
                    }
                    if total_successors + candidate.successors.len() > total_successor_cap {
                        return Err(format!(
                            "total-successor cap: states={} total_successors={} candidate_successors={}",
                            states.len(), total_successors, candidate.successors.len()
                        ));
                    }
                    total_successors += candidate.successors.len();
                    seen.insert(candidate.clone());
                    states.push(candidate.clone());
                    queue.push_back(candidate);
                }
            }
        }
    }
    Ok(states)
}

fn pure_g4_quotient_probe(a: &SymbolicAlgebra) {
    let (states, representatives) = match pure_summary_states_capped(a, 2_048) {
        Ok((states, representatives)) => (states, representatives),
        Err((states, representatives)) => {
            let context_profiles = pure_context_profile_lower_bound(a, &states, 256);
            let accepting = states.iter().filter(|state| pure_g3_accepts(a, state)).count();
            println!(
                "pure_stage_quotient=unknown phase=g3_pure_summary reason=summary_state_cap known_states={} raw_state_lower_bound={} g3_accepting_states={accepting} one_step_context_basis=256 distinguishable_profiles={context_profiles} representative_dag_valid={}",
                states.len(), states.len() + 1,
                pure_representatives_valid(&representatives)
            );
            return;
        }
    };
    let raw_g3_states = states.len();
    assert!(pure_representatives_valid(&representatives));
    let g3 = match minimized_pure_g3(a, states) {
        Ok(g3) => g3,
        Err(reason) => {
            println!("pure_stage_quotient=unknown phase=g3_pure_minimization reason={reason}");
            return;
        }
    };
    let stage_states = match pure_quotient_stage_closure(&g3.algebra, 2_048, 256, 32_768) {
        Ok(states) => states,
        Err(reason) => {
            println!(
                "pure_stage_quotient=unknown phase=g4_pure_summary g3_raw_states={raw_g3_states} g3_minimized_states={} reason={reason}",
                g3.algebra.accept.len()
            );
            return;
        }
    };
    let ids: HashMap<_, _> = stage_states
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, state)| (state, index))
        .collect();
    let delta = stage_states
        .iter()
        .map(|left| {
            stage_states
                .iter()
                .map(|right| ids.get(&combine_quotient_stage(&g3.algebra, left, right)).copied())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>();
    let Some(delta) = delta else {
        println!("pure_stage_quotient=invalid reason=closure_missing_transition");
        return;
    };
    let accept = stage_states
        .iter()
        .map(|state| {
            g3.algebra.accept[state.current]
                || state.successors.iter().any(|&q| g3.algebra.accept[q])
        })
        .collect();
    let initial = QuotientStageSummary {
        current: g3.algebra.leaf,
        head: QuotientHead::S0,
        successors: Vec::new(),
    };
    let raw_g4 = SymbolicAlgebra {
        algebra: Automaton {
            leaf: ids[&initial],
            delta,
            accept,
        },
        hole_states: Vec::new(),
    };
    let minimized_g4 = match raw_g4.quotient() {
        Ok(automaton) => automaton,
        Err(error) => {
            println!("pure_stage_quotient=invalid reason=quotient_{error:?}");
            return;
        }
    };
    println!(
        "pure_stage_quotient=complete g3_pure_summary_states={raw_g3_states} g3_minimized_states={} g4_pure_summary_states={} g4_minimized_states={}",
        g3.algebra.accept.len(),
        stage_states.len(),
        minimized_g4.algebra.accept.len()
    );
}

fn level2_component_counts(states: &[Level2Summary]) -> (usize, usize, usize, usize) {
    let current: HashSet<_> = states.iter().map(|state| &state.current).collect();
    let heads: HashSet<_> = states.iter().map(|state| &state.head).collect();
    let successor_sets: HashSet<_> = states.iter().map(|state| &state.successors).collect();
    let max_successors = states
        .iter()
        .map(|state| state.successors.len())
        .max()
        .unwrap_or(0);
    (current.len(), heads.len(), successor_sets.len(), max_successors)
}

fn probe_level2_pure_and_seed_context_closure(
    a: &SymbolicAlgebra,
    state_cap: usize,
    successor_cap: usize,
    total_successor_cap: usize,
) {
    let initial = level2_summary(a, &Template::S);
    let mut pure = vec![initial.clone()];
    let mut pure_seen = HashSet::from([initial.clone()]);
    let mut pure_queue = VecDeque::from([initial]);
    let mut context = Vec::new();
    let mut total_successors = 0;

    while let Some(next_state) = pure_queue.pop_front() {
        let previous_count = pure.len();
        for index in 0..previous_count {
            let previous = pure[index].clone();
            let candidates = [
                combine_level2(a, &next_state, &previous),
                combine_level2(a, &previous, &next_state),
            ];
            for candidate in candidates {
                if candidate.successors.len() > successor_cap {
                    println!(
                        "level2_seed_context_closure=unknown phase=pure reason=successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} successor_cap={successor_cap}",
                        pure.len(), context.len(),
                        total_successors,
                        candidate.successors.len()
                    );
                    return;
                }
                if !pure_seen.contains(&candidate) {
                    if pure.len() >= state_cap {
                        let (current_classes, head_classes, successor_profiles, max_successors) =
                            level2_component_counts(&pure);
                        println!(
                            "level2_seed_context_closure=unknown phase=pure reason=state_cap pure_states={} context_states={} total_successor_entries={} current_classes={current_classes} head_classes={head_classes} successor_profiles={successor_profiles} max_successors={max_successors} state_cap={state_cap}",
                            pure.len(), context.len(), total_successors
                        );
                        return;
                    }
                    if total_successors + candidate.successors.len() > total_successor_cap {
                        println!(
                            "level2_seed_context_closure=unknown phase=pure reason=total_successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} total_successor_cap={total_successor_cap}",
                            pure.len(), context.len(),
                            total_successors,
                            candidate.successors.len()
                        );
                        return;
                    }
                    total_successors += candidate.successors.len();
                    pure_seen.insert(candidate.clone());
                    pure.push(candidate.clone());
                    pure_queue.push_back(candidate);
                }
            }
        }
    }

    // Every one-hole context is built from the seed by repeatedly applying
    // either a pure left operand or a pure right operand.
    let seed = node(Template::S, node(Template::S, f3_seed()));
    let initial_context = level2_summary(a, &seed);
    let mut context_seen = HashSet::from([initial_context.clone()]);
    let mut context_queue = VecDeque::from([initial_context.clone()]);
    context.push(initial_context.clone());
    if initial_context.successors.len() > successor_cap {
        println!(
            "level2_seed_context_closure=unknown phase=context reason=successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} successor_cap={successor_cap}",
            pure.len(), context.len(), total_successors, initial_context.successors.len()
        );
        return;
    }
    if total_successors + initial_context.successors.len() > total_successor_cap {
        println!(
            "level2_seed_context_closure=unknown phase=context reason=total_successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} total_successor_cap={total_successor_cap}",
            pure.len(), context.len(), total_successors, initial_context.successors.len()
        );
        return;
    }
    total_successors += initial_context.successors.len();

    while let Some(context_state) = context_queue.pop_front() {
        for pure_state in &pure {
            let candidates = [
                combine_level2(a, &context_state, pure_state),
                combine_level2(a, pure_state, &context_state),
            ];
            for candidate in candidates {
                if candidate.successors.len() > successor_cap {
                    println!(
                        "level2_seed_context_closure=unknown phase=context reason=successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} successor_cap={successor_cap}",
                        pure.len(), context.len(), total_successors, candidate.successors.len()
                    );
                    return;
                }
                if !context_seen.contains(&candidate) {
                    if context.len() >= state_cap {
                        println!(
                            "level2_seed_context_closure=unknown phase=context reason=state_cap pure_states={} context_states={} total_successor_entries={} state_cap={state_cap}",
                            pure.len(), context.len(), total_successors
                        );
                        return;
                    }
                    if total_successors + candidate.successors.len() > total_successor_cap {
                        println!(
                            "level2_seed_context_closure=unknown phase=context reason=total_successor_cap pure_states={} context_states={} total_successor_entries={} candidate_successors={} total_successor_cap={total_successor_cap}",
                            pure.len(), context.len(), total_successors, candidate.successors.len()
                        );
                        return;
                    }
                    total_successors += candidate.successors.len();
                    context_seen.insert(candidate.clone());
                    context.push(candidate.clone());
                    context_queue.push_back(candidate);
                }
            }
        }
    }
    println!(
        "level2_seed_context_closure=complete pure_states={} context_states={} total_successor_entries={} state_cap={state_cap} successor_cap={successor_cap} total_successor_cap={total_successor_cap}",
        pure.len(), context.len(),
        total_successors
    );
}

fn direct_level2_head(a: &SymbolicAlgebra, t: &Template) -> Level2Head {
    match t {
        Template::S => Level2Head::S0,
        Template::Hole(_) => Level2Head::Other,
        Template::App(l, r) => match l.as_ref() {
            Template::S => Level2Head::S1(Arc::new(summarize(a, r))),
            Template::App(ll, x) if **ll == Template::S =>
                Level2Head::S2(Arc::new(summarize(a, x)), Arc::new(summarize(a, r))),
            _ => Level2Head::Other,
        },
    }
}

fn empty_targets(states: usize) -> Vec<u64> {
    vec![0; states.div_ceil(64)]
}

fn insert_target(targets: &mut [u64], state: usize) {
    targets[state / 64] |= 1u64 << (state % 64);
}

fn target_states(targets: &[u64], states: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for (word_index, &word) in targets.iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            let state = word_index * 64 + bit;
            if state < states {
                out.push(state);
            }
            bits &= bits - 1;
        }
    }
    out
}

fn pure_terms(leaves: usize) -> Vec<Template> {
    if leaves == 1 { return vec![Template::S]; }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in pure_terms(left_leaves) {
            for right in pure_terms(leaves - left_leaves) {
                out.push(node(left.clone(), right));
            }
        }
    }
    out
}

fn bounded_contexts(extra_s_leaves: usize) -> Vec<Template> {
    if extra_s_leaves == 0 { return vec![Template::Hole(0)]; }
    let mut out = Vec::new();
    for marked_s_leaves in 0..extra_s_leaves {
        let pure_s_leaves = extra_s_leaves - marked_s_leaves;
        for marked in bounded_contexts(marked_s_leaves) {
            for pure in pure_terms(pure_s_leaves) {
                out.push(node(marked.clone(), pure.clone()));
                out.push(node(pure, marked.clone()));
            }
        }
    }
    out
}

fn plug(context: &Template, value: &Template) -> Template {
    match context {
        Template::S => Template::S,
        Template::Hole(_) => value.clone(),
        Template::App(left, right) => node(plug(left, value), plug(right, value)),
    }
}

fn summarize(a: &SymbolicAlgebra, t: &Template) -> Summary {
    let n = a.algebra.accept.len();
    match t {
        Template::S => Summary {
            state: a.algebra.leaf,
            head: Head::S0,
            one_step_targets: empty_targets(n),
        },
        Template::Hole(i) => Summary {
            state: a.hole_states[*i],
            head: Head::Other,
            one_step_targets: empty_targets(n),
        },
        Template::App(l, r) => {
            let left = summarize(a, l);
            let right = summarize(a, r);
            combine(a, &left, &right)
        }
    }
}

/// Exact summary of a term: its G2 state, its root S-spine descriptor, and
/// every G2 state obtained by one contextual contraction anywhere in it.
fn combine(a: &SymbolicAlgebra, l: &Summary, r: &Summary) -> Summary {
    let d = &a.algebra.delta;
    let n = a.algebra.accept.len();
    let state = d[l.state][r.state];
    let mut one_step_targets = empty_targets(n);
    for q in target_states(&l.one_step_targets, n) {
        insert_target(&mut one_step_targets, d[q][r.state]);
    }
    for q in target_states(&r.one_step_targets, n) {
        insert_target(&mut one_step_targets, d[l.state][q]);
    }

    let head = match l.head {
        Head::S0 => Head::S1(r.state),
        Head::S1(x) => Head::S2(x, r.state),
        Head::S2(x, y) => {
            let xz = d[x][r.state];
            let yz = d[y][r.state];
            insert_target(&mut one_step_targets, d[xz][yz]);
            Head::Other
        }
        Head::Other => Head::Other,
    };
    Summary { state, head, one_step_targets }
}

fn f3_seed() -> Template {
    let s = Template::S;
    let h = Template::Hole(0);
    let a = node(node(s.clone(), s.clone()), s.clone());
    let p = node(node(s.clone(), a), s.clone());
    let d = node(node(s.clone(), p), node(s.clone(), h));
    node(node(node(s.clone(), node(s.clone(), s.clone())), s), d)
}

fn f3_stage_product(
    g: &SymbolicAlgebra,
    f: &SymbolicAlgebra,
) -> (SymbolicAlgebra, Vec<(usize, usize)>) {
    let mut states = vec![
        (g.algebra.leaf, f.algebra.leaf),
        (g.hole_states[0], f.hole_states[0]),
    ];
    let mut ids: HashMap<_, _> = states.iter().copied().enumerate().map(|(i, q)| (q, i)).collect();
    loop {
        let before = states.len();
        let snapshot = states.clone();
        for &(gl, fl) in &snapshot {
            for &(gr, fr) in &snapshot {
                let q = (g.algebra.delta[gl][gr], f.algebra.delta[fl][fr]);
                if !ids.contains_key(&q) {
                    let id = states.len();
                    ids.insert(q, id);
                    states.push(q);
                }
            }
        }
        if states.len() == before { break; }
    }
    let delta = states
        .iter()
        .map(|&(gl, fl)| {
            states
                .iter()
                .map(|&(gr, fr)| ids[&(g.algebra.delta[gl][gr], f.algebra.delta[fl][fr])])
                .collect()
        })
        .collect();
    let accept = states
        .iter()
        .map(|&(gq, fq)| f.algebra.accept[fq] && !g.algebra.accept[gq])
        .collect();
    let leaf = ids[&(g.algebra.leaf, f.algebra.leaf)];
    let hole = ids[&(g.hole_states[0], f.hole_states[0])];
    (
        SymbolicAlgebra { algebra: Automaton { leaf, delta, accept }, hole_states: vec![hole] },
        states,
    )
}

fn root_contract(t: &Template) -> Option<Template> {
    let Template::App(left, z) = t else { return None };
    let Template::App(left, y) = left.as_ref() else { return None };
    let Template::App(s, x) = left.as_ref() else { return None };
    if **s != Template::S { return None; }
    Some(node(
        node(x.as_ref().clone(), z.as_ref().clone()),
        node(y.as_ref().clone(), z.as_ref().clone()),
    ))
}

fn is_one_step(source: &Template, target: &Template) -> bool {
    if root_contract(source).as_ref() == Some(target) { return true; }
    match (source, target) {
        (Template::App(sl, sr), Template::App(tl, tr)) =>
            (sr == tr && is_one_step(sl, tl)) ||
            (sl == tl && is_one_step(sr, tr)),
        _ => false,
    }
}

fn successors(t: &Template) -> Vec<Template> {
    let mut out = Vec::new();
    if let Some(root) = root_contract(t) { out.push(root); }
    if let Template::App(l, r) = t {
        out.extend(successors(l).into_iter().map(|u| node(u, r.as_ref().clone())));
        out.extend(successors(r).into_iter().map(|u| node(l.as_ref().clone(), u)));
    }
    out
}

fn direct_targets(a: &SymbolicAlgebra, t: &Template) -> Vec<usize> {
    let mut out: Vec<_> = successors(t)
        .iter()
        .map(|u| a.eval(u).expect("one-step reduct evaluates"))
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn probe_successor_summary_collisions(
    a: &SymbolicAlgebra,
    seed: &Template,
    max_extra_s_leaves: usize,
) {
    let contexts: Vec<_> = (0..=max_extra_s_leaves)
        .flat_map(bounded_contexts)
        .collect();
    assert_eq!(contexts.len(), 4707, "unexpected bounded-context enumeration");
    assert_eq!(contexts.iter().collect::<HashSet<_>>().len(), 4707);

    let mut profiles: HashMap<Summary, (Vec<Summary>, Template)> = HashMap::new();
    let mut level2_classes = HashSet::new();
    let mut conflict_observations = 0usize;
    let mut conflicting_base_summaries = std::collections::HashSet::new();
    for context in &contexts {
        let term = plug(context, seed);
        let summary = summarize(a, &term);
        let direct_successors = successors(&term);
        for next in &direct_successors {
            assert!(is_one_step(&term, next), "successor enumerator emitted a non-step");
        }
        let mut successor_profile: Vec<_> = direct_successors
            .iter()
            .map(|next| summarize(a, next))
            .collect();
        successor_profile.sort_unstable();
        successor_profile.dedup();
        let enriched = level2_summary(a, &term);
        assert_eq!(enriched.current.as_ref(), &summary);
        assert_eq!(enriched.head, direct_level2_head(a, &term));
        assert!(same_arc_values(&enriched.successors, &successor_profile));
        level2_classes.insert(enriched);
        if let Some((previous, previous_term)) = profiles.get(&summary) {
            if previous != &successor_profile {
                conflict_observations += 1;
                conflicting_base_summaries.insert(summary.clone());
                if conflict_observations == 1 {
                    println!(
                        "first_successor_profile_collision term_a={previous_term:?} term_b={term:?}"
                    );
                    println!(
                        "first_successor_profile_collision profiles_a={previous:?} profiles_b={successor_profile:?}"
                    );
                }
            }
        } else {
            profiles.insert(summary, (successor_profile, term));
        }
    }
    println!(
        "successor_profile_probe_contexts={} extra_s_leaves_max={} base_summary_classes={} level2_summary_classes={} conflicting_base_classes={} conflict_observations={conflict_observations}",
        contexts.len(),
        max_extra_s_leaves,
        profiles.len(),
        level2_classes.len(),
        conflicting_base_summaries.len()
    );
}

fn pure_summaries(a: &SymbolicAlgebra) -> HashMap<Summary, Template> {
    let seed = Template::S;
    let initial = summarize(a, &seed);
    let mut terms = HashMap::from([(initial, seed)]);
    loop {
        let before = terms.len();
        let snapshot: Vec<_> = terms
            .iter()
            .map(|(summary, term)| (summary.clone(), term.clone()))
            .collect();
        for (ls, lt) in &snapshot {
            for (rs, rt) in &snapshot {
                let summary = combine(a, ls, rs);
                terms.entry(summary).or_insert_with(|| node(lt.clone(), rt.clone()));
            }
        }
        if terms.len() == before { return terms; }
        assert!(terms.len() <= SUMMARY_CAP, "pure summary cap exceeded");
    }
}

fn context_summaries(
    a: &SymbolicAlgebra,
    seed: Template,
    pure: &HashMap<Summary, Template>,
) -> HashMap<Summary, Template> {
    let initial = summarize(a, &seed);
    let mut terms = HashMap::from([(initial.clone(), seed)]);
    let mut queue = VecDeque::from([initial]);
    let pure_terms: Vec<_> = pure
        .iter()
        .map(|(summary, term)| (summary.clone(), term.clone()))
        .collect();

    while let Some(context_summary) = queue.pop_front() {
        let context_term = terms[&context_summary].clone();
        for (pure_summary, pure_term) in &pure_terms {
            for (summary, term) in [
                (
                    combine(a, &context_summary, pure_summary),
                    node(context_term.clone(), pure_term.clone()),
                ),
                (
                    combine(a, pure_summary, &context_summary),
                    node(pure_term.clone(), context_term.clone()),
                ),
            ] {
                if !terms.contains_key(&summary) {
                    assert!(terms.len() < SUMMARY_CAP, "context summary cap exceeded");
                    terms.insert(summary.clone(), term);
                    queue.push_back(summary);
                }
            }
        }
    }
    terms
}

fn main() {
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let g0 = shield
        .materialize(1, 300).expect("materialize G0").expect("G0 fits cap")
        .quotient().expect("minimize G0");
    let g1 = g0.preimage(true, 20_000).expect("compute G1").expect("G1 fits cap")
        .quotient().expect("minimize G1");
    let g2 = g1.preimage(true, 20_000).expect("compute G2").expect("G2 fits cap")
        .quotient().expect("minimize G2");
    assert_eq!(g2.algebra.accept.len(), 166);
    if std::env::args().any(|arg| arg == "--level15-context-pilot") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level15_compact(&g2, &seed, 7, 32);
        return;
    }
    if std::env::args().any(|arg| arg == "--level15-context-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level15_compact(&g2, &seed, 7, 4707);
        return;
    }
    if std::env::args().any(|arg| arg == "--pure-g4-quotient-probe") {
        pure_g4_quotient_probe(&g2);
        return;
    }
    if std::env::args().any(|arg| arg == "--level2-pure-closure-probe") {
        probe_level2_pure_and_seed_context_closure(&g2, 768, 256, 32_768);
        return;
    }
    if std::env::args().any(|arg| arg == "--level3-context-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level3_contexts(&g2, &seed, 7);
        return;
    }
    if std::env::args().any(|arg| arg == "--level4-context-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level4_contexts(&g2, &seed, 7);
        return;
    }
    if std::env::args().any(|arg| arg == "--level5-context-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level5_contexts(&g2, &seed, 7);
        return;
    }
    if std::env::args().any(|arg| arg == "--level6-context-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_level6_contexts(&g2, &seed, 7);
        return;
    }
    if std::env::args().any(|arg| arg == "--successor-profile-probe") {
        let seed = node(Template::S, node(Template::S, f3_seed()));
        probe_successor_summary_collisions(&g2, &seed, 7);
        return;
    }

    let f3 = f3_recurrence_algebra(1, 100)
        .expect("compute F3 recurrence algebra")
        .expect("F3 algebra fits cap")
        .quotient()
        .expect("minimize F3 recurrence algebra");
    let (f3g2, f3g2_states) = f3_stage_product(&g2, &f3);
    assert_eq!(f3g2.algebra.accept.len(), 227);
    assert_eq!(f3g2.is_protection_invariant(), Ok(true));
    let pure_product = pure_summaries(&f3g2);
    println!(
        "F3xG2_states={} invariant=true pure_product_summaries={}",
        f3g2.algebra.accept.len(),
        pure_product.len()
    );
    let pure = pure_summaries(&g2);
    println!("G2_states={} pure_summaries={}", g2.algebra.accept.len(), pure.len());

    let n0 = f3_seed();
    let n1 = node(Template::S, n0);
    let n2 = node(Template::S, n1.clone());
    let n3 = node(Template::S, n2.clone());
    let g2_n1 = summarize(&g2, &n1);
    let g2_n2 = summarize(&g2, &n2);
    assert_eq!(g2_n1, g2_n2, "G2 wrapper summary is fixed from n=1");
    let wrapped_g2_n1 = combine(&g2, &summarize(&g2, &Template::S), &g2_n1);
    assert_eq!(
        g2_n1, wrapped_g2_n1,
        "G2 unary-wrapper summary is a fixed point from n=1"
    );
    let product_n2 = summarize(&f3g2, &n2);
    let product_n3 = summarize(&f3g2, &n3);
    assert_eq!(product_n2, product_n3, "F3xG2 wrapper summary is fixed from n=2");
    let wrapped_product_n2 = combine(
        &f3g2,
        &summarize(&f3g2, &Template::S),
        &product_n2,
    );
    assert_eq!(
        product_n2, wrapped_product_n2,
        "F3xG2 unary-wrapper summary is a fixed point from n=2"
    );

    // Context closure is a deterministic operation on the seed Summary. The
    // wrapper fixed points therefore establish the same G2 closure for every
    // n >= 1 and the product closure for every n >= 2. Compute each once.
    let contexts = context_summaries(&g2, n2.clone(), &pure);
    let mut one_step_witnesses = Vec::new();
    for (summary, term) in &contexts {
        let computed = target_states(&summary.one_step_targets, g2.algebra.accept.len());
        let direct = direct_targets(&g2, term);
        assert_eq!(computed, direct, "summary disagrees with direct successors");
        let accepted: Vec<_> = computed
            .into_iter()
            .filter(|&q| g2.algebra.accept[q])
            .collect();
        if !accepted.is_empty() {
            one_step_witnesses.push((term.clone(), accepted));
        }
    }
    println!(
        "G2_unary_fixed_from_n1=true context_summaries_n_ge_2={} one_step_G2_witnesses={}",
        contexts.len(),
        one_step_witnesses.len()
    );

    let product_contexts = context_summaries(&f3g2, n2, &pure_product);
    let mut outside_classes = 0;
    let mut outside_states = std::collections::HashSet::new();
    for (summary, term) in &product_contexts {
        let computed = target_states(&summary.one_step_targets, f3g2.algebra.accept.len());
        let direct = direct_targets(&f3g2, term);
        assert_eq!(computed, direct, "product summary disagrees with direct reducts");
        let outside: Vec<_> = computed
            .into_iter()
            .filter(|&q| !f3g2.algebra.accept[q])
            .collect();
        if !outside.is_empty() {
            outside_classes += 1;
            outside_states.extend(outside.into_iter().map(|q| f3g2_states[q]));
        }
    }
    println!(
        "F3xG2_unary_fixed_from_n2=true product_context_summaries_n_ge_2={} reducts_outside_F3xG2={} outside_components={:?}",
        product_contexts.len(),
        outside_classes,
        outside_states
    );
}
