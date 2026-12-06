# Literature watch — 2026-12-03

## B06 depth-raising result scope check — 2026-12-05

Checked the primary literature before describing the new B06 iteration result.
Infinite reductions in pure S are established well before this project:
Waldmann's *The Combinator S* discusses explicit infinite reductions while
proving decidability of normalizability, and *Dance of the Starlings* records
classical infinite S reductions. Therefore the fixed-term arbitrarily-long
prefix theorem in B06 is not presented as a discovery of nontermination or
evidence for universality. Its narrower content is the explicit Lean-checked
depth-raising frame schema and its exact contraction count; novelty of that
schema has not been established. These normalizability results do not by
themselves characterize this particular selected LO orbit or provide its
archive-update invariant.

Sources: [Waldmann, *The Combinator S*](https://core.ac.uk/download/pdf/82822105.pdf), [Barendregt, Endrullis, Klop, and Waldmann, *Dance of the Starlings*](https://www.cs.ru.nl/~henk/BEKW.pdf).

## Public-source spot-check — 2026-12-05

Rechecked the Nov. 26/28 Forage409 announcement, its public Lean repository,
and the cstrawberry explanatory article. Forage409 reports 202 Lean modules,
a controlled Turing-machine simulation and a program-free cyclic-tag
simulation under explicit controllers. It also advertises a four-state
finite algebra in which an 11-leaf Rule 110 polynomial evolves in zero native
reduction steps; this is an algebraic representation claim, not evidence of
an intrinsic S-reduction orbit implementing Rule 110. The cstrawberry article
describes the selected-controller model and reports a very large universal
seed whose full instance has not been materialized. These are author-reported
claims from related public projects, not independent confirmation of one
another, independent replay, or challenge adjudication. They reinforce the
need to state the scheduler and observer in any universality claim; they do
not establish closure of B06's fixed strict-LO orbit.

Sources: [Forage409 announcement and author exchange](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 public repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry explanatory article](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Morning primary-source check — 2026-12-05

Re-read the primary sources most relevant to the active B06 framing. Vatan's
March 22, 2026 arXiv revision states in Theorem 4.2 that no S-only combinator
uniformly reduces `Σ x` to `x`; the introduction explains the resulting
non-definability of K (since S-only definability of K would also define I).
This excludes ordinary combinator-definability of erasure/identity, not an
operational encoding with retained history and a separate fixed reader.
Waldmann's 2000 paper proves no ground cycles/loops and decidable
normalizability, with a regular language of normalizing S-terms. Those results
constrain ordinary S reduction but do not decide the exact B06 selected
readbacks or the event/readout question. No new independent universality
construction or scope adjudication surfaced in this focused check; the recent
controlled-universality claims remain as recorded below and in A00.

Sources: [Vatan, *On Universality of the S Combinator*, revised 2026-03-22](https://arxiv.org/abs/2210.12893), [Waldmann, *The Combinator S*](https://doi.org/10.1006/inco.2000.2874).

## Supplemental spot check — 2026-12-05

A focused primary-source search during the step-268 readback work surfaced no
new independent S-only universality result. The opened Vatan revision is dated
March 22, 2026 and states its non-definability result for a combinator that
reduces `Σ x` to `x`; Wolfram's 2021 overview frames ongoing computation as a
possible route. Neither source addresses this fixed B06 strict-LO trace with
retained history. The previous distinction between extensional
combinator-definability, selected-controller simulation, and our route-specific
orbit question remains unchanged.

Sources: [Vatan, revised 2026-03-22](https://arxiv.org/abs/2210.12893),
[Wolfram, *Combinators: A Centennial View*](https://arxiv.org/abs/2103.12811).

## A00/A01 resume gate — 2026-12-05

Reopened the official challenge page and the existing primary-source reports.
The official page still invites a proof or disproof and says submissions remain
open until a satisfactory solution; it does not announce an adjudication. The
Forage409 author report and cstrawberry project article continue to claim
universality under specified external controllers/selected paths, alongside
separate broader-reduction results. Their exact proof suites were not rebuilt
in this check. The two repository heads match the pins in
`A00_PRIOR_ART_RECONCILIATION.md`; no independent new construction surfaced in
this focused check. This does not alter the local A01 strict-LO theorem or
upgrade either external claim from author-reported status.

## cstrawberry article refresh — 2026-12-05

Today's focused search surfaced a recently crawled, expanded article by
cstrawberry, “S Combinator and the Predictive Universe.” It explicitly claims
an all-program pure-S construction under a fixed finite root-restarted
controller, with fixed readers and answers detectable during continued
rewriting. The text describes a finite-state instruction table plus an
address that can grow while navigating the current tree; each finite-tree
selection terminates, while continuing computation uses successive trees.
It also reports a 1,239-module/319-declaration verification package. The
current article gives a concrete cost warning: one small two-step queue
example expands from 171 to 339,285 nodes and takes 1,324,894 elementary
controller actions with root restarts; the full padded universal seed is
claimed to require at least $2^{57,207}$ literal bits and has not been
materialized. These are reported resource costs of the selected-controller
construction, not evidence about B06's fixed LO route. The author's own article identifies the related pure-S companion paper and
repository. This is a detailed public author claim and a major prior-art lead,
but this refresh did not fetch and independently replay that theorem package,
check the submitted artifact against the latest Lean source, or find a
challenge adjudication. Treat its scope as selected contextual reduction with
a fixed selector/reader, not as a proof about the predetermined strict-LO
orbit studied by B06. The official challenge description explicitly allows a
weaker “some path” interpretation, so the distinction alone does not dispose
of its relevance to the challenge; B04's recorded sponsor-scope review still
applies.

The Forage409 November 26/28 author report and cstrawberry September
submission were already tracked, so this is not a new independent work
identity. No change was found in the B06 result from this source check. Next
research work is to formalize the actual B06 step-56-to-58 tag dispatch and
its full retained suffix; compare broader claims against the published
controller model before making a novelty or prize-scope statement.

Sources: [cstrawberry article](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [public Predictive Universe repository](https://github.com/cstrawberry/predictive-universe), [official challenge statement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/), [Forage409 report](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682).

## cstrawberry primary artifact scope audit — 2026-12-05

Followed the article into its linked public repository and read the raw
`pure_s_universality/README.md`, `TRUSTED_DEFINITIONS.md`,
`RootResetHeadline.lean`, and `RootResetChallenge.lean`. The formal syntax is
closed pure-S terms and its `Step` is contextual closure of the native S
contraction. The headline proposition bundles (i) a fixed root-reset
computation contract, including fresh root initialization, controller
termination, and one native mutation per successful selector invocation;
(ii) source-machine-to-S encoding and decoder/chronology claims; and (iii) a
fixed regular-tree halting language agreeing with a read-only marker observer.
The controller is an explicit external scheduler that chooses an S redex; the
result therefore targets selected-path/operational universality. It does not
state that the predetermined strict-LO orbit is universal, which remains
distinct from B06.

This advances the source audit beyond the article summary, but not the
verification level: the repository's branch URL is mutable, I did not obtain
an immutable current commit or run its 1,239-module suite and packaged
checkers, and no challenge adjudication was found. Accordingly record this as
a detailed formal author claim and a high-priority prior-art/scope lead, not
as independent verification or acceptance. A separate Forage409 public
project makes overlapping controlled-universality claims; the two project
identities are not independent confirmation of one another. Do not let this
claim erase the local question: exact strict-LO B06 closure remains a useful
separate experiment, but it cannot alone establish the broader challenge.

Sources: [raw repository README](https://raw.githubusercontent.com/cstrawberry/predictive-universe/main/docs/paper/related/pure_s_universality/README.md), [headline Lean declaration](https://raw.githubusercontent.com/cstrawberry/predictive-universe/main/docs/paper/related/pure_s_universality/formalization/PureSFormal/RootResetHeadline.lean), [root-reset contract](https://raw.githubusercontent.com/cstrawberry/predictive-universe/main/docs/paper/related/pure_s_universality/formalization/PureSFormal/RootResetChallenge.lean), [trusted-definition index](https://raw.githubusercontent.com/cstrawberry/predictive-universe/main/docs/paper/related/pure_s_universality/TRUSTED_DEFINITIONS.md).

## B06 seventh-dispatch refresh — 2026-12-05

The focused public check revisited cstrawberry's construction overview. It
continues to describe a root-restarted finite controller selecting a path and
explicitly distinguishes that model from an unrestricted reduction result;
the page also reports a very large, not yet materialized universal seed. This
is the same author-reported line of work already tracked above, not a new
independent construction or committee adjudication. No source evidence found
in this check changes B06's question: whether our particular retained-history
LO routes admit an inductive orbit grammar and fixed readout. The seventh
route-specific readbacks below are unrelated to that controller architecture.

Source checked: [cstrawberry construction overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Public research refresh — 2026-12-05

Search on Dec. 5 found no new independent S-combinator universality result
beyond the Forage409 v2 announcement (Nov. 26/28) and cstrawberry's detailed
reply already recorded below. The authors report substantial Lean work on
selected-controller universality, program-free cyclic-tag simulation, and
separate intrinsic algebraic/tree-language results. Those statements remain
author-reported; this refresh did not independently fetch and replay either
repository or establish acceptance by the challenge committee. The claims
reinforce the portfolio's separation of selected-path/controller results
from intrinsic fixed-strategy or unrestricted-reduction universality, but do
not overlap the specific B06 question of orbit-specific closure for our
retained-history tower-pair route.

Sources checked: [Forage409 v2 public discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 Lean repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), and [Wolfram's challenge statement](https://prizeproblems.org/problems/004/).

## Follow-on public research spot-check — 2026-12-04

Rechecked the active Forage409/cstrawberry discussion and the public
Forage409 repository while working on B06 history closure. The thread's
November 28 reply attributes the protected-frame/generator-opening approach
in Forage409's selected-path sections to cstrawberry Appendix C.4, and points
to exact checkpoint readback plus an unrestricted set-valued result with
shortcuts. These are useful proof-audit leads, but the thread and repository
are author-controlled sources; I did not independently replay their Lean or
verify challenge acceptance. This is not a newly independent construction
from those already tracked here. The current B06 question remains distinct:
whether native LO evolution from our retained-history endpoint re-enters a
configuration grammar with a decoder, without a tree-walking selector.

The focused search found no new independent work beyond that discussion.
The bounded B06 follow-on trace recorded in the campaign ledger does not
change the status of these external claims or resolve the intrinsic question.

Sources: [Forage409 discussion and reply](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry construction overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## B06 stable-observer milestone and public research refresh — 2026-12-04

A fresh public search surfaced the November 26/28 Forage409 v2 announcement
and the detailed reply by cstrawberry. Forage409 reports a 202-module Lean
4.33.1 development and an 82-page monograph, claiming selected-path Turing
simulation under a fixed stateless root-restarted finite-state controller.
The same post describes a separate program-free cyclic-tag construction
under a two-pass contextual tree transducer; the authors explicitly distinguish
that stronger controller from the single-pass tree walker. cstrawberry's
reply says its selected-path construction was submitted on September 14 and
describes a distinct unrestricted set-valued history theorem. The public
discussion is evidence that these approaches are active; it is not an
independent replay or confirmation of prize acceptance. GitHub rendered the
Forage409 repository as public with the v2 monograph and module inventory,
but the retrieved page did not expose a verifiable commit SHA; API commit
endpoints were inaccessible to this browser check.

The new B06 stable observer is narrower than those claimed constructions: a
three-state readout is experimentally stable on a fixed `F0` continuation
through 32 resumed LO contractions for positive levels through 128 and five
suffix shapes, but its labels vary with suffix and it does not generalize to
other continuation frames in the tested sample. Lean verifies the boundary
values and first positive LO step, not the 32-step invariant. This does not
improve the external universality status or settle the distinction between
selected-path, fixed-strategy, and unrestricted models. Next compare any
future B06 macro invariant against the data-bearing duplication and observer
requirements raised in that discussion.

Sources: [Forage409 v2 post and author exchange](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry's construction overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Vatan's revised paper](https://arxiv.org/abs/2210.12893).

## Regular-observer checkpoint refresh — 2026-12-04

The B06 local result now exhausts the 32 deterministic two-state bottom-up
observers on one closed endpoint pair and synthesizes a three-state observer
that isolates one branch within a bounded 109-redex cone. The current Forage409
v2 discussion makes a related but distinct author-reported claim: Appendix
F.1 gives an obstruction to exact fixed-regular-language halting detection
along every maximal reduction for its specified outer-clock architecture.
That does not settle B06's local branch observer: our result is for a finite
cone and a different encoding, and says nothing about machine halting or all
maximal reductions. The Forage report remains unindependently replayed here.

Sources: [Forage409 v2 discussion and author reply](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 source repository](https://github.com/Forage409/pure-s-combinator-universality-lean4).

## Focused refresh for the closed B06 fork result — 2026-12-04

A fresh search reopened the November 26 Forage409 announcement and its
November 28 v2 update, including the exchange with Alexander/cstrawberry. The
author describes fixed root-restarted finite tree-walking control for one
construction and a stronger two-pass contextual tree transducer for the
program-free CTS construction. The reply acknowledges that cstrawberry's
selected-path theorem and unrestricted set-valued theorem are distinct
results, and separates leaf-splitting updates from data-bearing duplication
inside native S contractions. The post reports the same v2 package (202 Lean
modules, 82-page monograph) already tracked here; no new source identity or
independent verification was established in this search. These claims remain
author-reported and do not adjudicate intrinsic fixed-strategy or unrestricted
universality.

Our new B06 result is narrower: from one explicitly closed level-zero term,
two different unrestricted contextual contractions in retained history each
have a verified 16-step strict-LO continuation to distinct closed outputs.
This is compatible with both published controller-based constructions and
does not establish an event detector, a valid simulation, or a false positive
under any fixed regular observer. It is a concrete closed witness that the
selected continuations of this B06 term depend on which legal history redex
was contracted first.

Sources: [Forage409 v2 announcement and exchange](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 source repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry project](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Checkpoint refresh — 2026-12-04

Rechecked the public Forage409/cstrawberry discussion and the official
challenge page at this B06 milestone. The November 26/28 Forage409 post still
claims fixed-controller selected-path Turing-machine simulation and a
program-free CTS construction, and reports a 202-module Lean development.
The discussion explicitly distinguishes its single-pass root-restarted
tree-walker construction from its two-pass contextual tree-transducer CTS
construction; cstrawberry separately describes selected-path and unrestricted
set-valued theorems. These scopes are materially different from B06's fixed
leftmost-outermost traces. The claims remain author-reported and were not
independently rebuilt in this check. `git ls-remote` confirms the Forage409
main pin remains `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`; the official
challenge page still says submissions are accepted until a satisfactory
solution is achieved and announces no adjudication. No changed source identity
or new independent construction was found. This does not settle U1 or U2.

Sources: [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry explanation](https://cinematicstrawberry.com/00110000/articles/scombinator.html), and [official challenge page](https://www.combinatorprize.org/).

## Fresh public search — 2026-12-03

A fresh search surfaced the November 26 Wolfram Community announcement and
its v2 update from the already tracked Forage409 project. I found no separate
new author or independent construction in this pass. The post adds a claimed
four-state finite S-algebra in which an 11-leaf polynomial represents Rule 110,
alongside the already tracked fixed-selector CTS construction. The post says
the polynomial evolves inside Spine-1 normal forms in zero S-reduction steps.
That is a finite-algebra interpretation result; it does not by itself provide
a native reduction simulation or a controller-free universal S term. The
claimed program-free CTS route still uses its selector/tree-transducer to
choose redexes, so its relevance to intrinsic or unrestricted S universality
remains exactly the controller-boundary question recorded below.

This gives us a useful comparison target for the finite-state-gate track:
separate (i) an S-compatible finite algebra, (ii) a term interpreted as a
gate in that algebra, and (iii) a reduction-level macro with a fixed
operational decoder. Only (iii), with the required execution and readout
quantifiers, would directly advance a native reduction simulation. The
announcement is an author claim and has not been independently replayed in
this pass.

Sources: [November 26 announcement and v2 update](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [source repository](https://github.com/Forage409/pure-s-combinator-universality-lean4).

## Newly surfaced repository — Aky-lab compact controller (2026-12-03)

A focused search surfaced the public
[`Aky-lab/s-combinator-universality`](https://github.com/Aky-lab/s-combinator-universality)
repository. A depth-one, blob-filtered inspection pinned the retrieved `main`
head to `0debee81a7604a98968bd104beec38fafab16a5d`. At this pin, its README
claims a Turing-machine-to-pure-S construction with a fixed
root-resetting controller, native S contractions, a first-preorder structural
reader, and halting/event equivalence. It reports a compact 38-phase cyclic
tag route, a 67-module fresh Lean kernel replay, and small recorded examples.
The README says the generic S protocol was reused from cinematicstrawberry
with attribution, while this project supplies a more compact route and
explicit encoder/event/output composition. I inspected the pinned README,
`docs/formal-turing-universality.md`, `docs/controller-audit.md`, and
`formal/SOnlyTuringUniversality.lean`. The stated theorem is fixed root-reset
controller event universality: `halting_iff_event` quantifies over finite-
alphabet integer-tape Turing machines and inputs; each trajectory step is a
native S contraction, and the selector resets at the root with `Unit`
inter-invocation state and a stated linear-in-tree-size invocation bound.
This is U3 in the portfolio, not unrestricted/multiway S universality. The
reported 67-module fresh replay and proof quality have not been independently
checked by Lemora. Treat it as a source-pinned selected-path construction
claim and audit lead, not an independently verified result or public
adjudication.

Potential relevance to B06: the theorem's split between the encoded S
trajectory, fixed selector, and regular event reader is a useful comparator
when specifying our observation model. The repository also reports a
current-tree structural output reader. That architecture still includes an
external controller and does not settle the sponsor's caveat about auxiliary
computation or unrestricted intrinsic S reduction. Next compare its
source/event reader obligations against B06's five-spine zero endpoint; do not
reuse code or assert overlap without a theorem-level comparison.

## Checkpoint refresh — 2026-12-03

A fresh search of the public S-combinator challenge and the two active
construction threads found no third independent construction and no public
challenge adjudication. It also surfaced a newly indexed cstrawberry overview
article, which presents the same fixed root-restarted controller result in a
broader Predictive Universe context. The article describes the controller's
per-step finite tree walk and fixed detector, but explicitly says its full
universal seed has not been materialized in an end-to-end execution; it
reports a lower bound of `2^57,207` literal seed bits for its padded encoding.
Those are the authors' statements, not an independent proof audit. This is
not a third construction; the result and controller-boundary question are
already recorded below. It does not change B06's intrinsic research target.

Sources checked: [cstrawberry overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html),
[Forage409 v2 thread](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682),
and [official challenge page](https://www.combinatorprize.org/).

## Milestone recheck — 2026-12-03

At the B06 two-frame milestone, I rechecked the challenge page, Forage409's
public repository page, and the cstrawberry overview. No new independent
construction or public adjudication appeared. The challenge page still says
submissions are accepted until a satisfactory solution is achieved. The
cstrawberry overview repeats the fixed-controller claim and its own reported
large, unmaterialized compiler seed; this remains the same prior-art item, not
a separate construction. GitHub's rendered repository page showed the main
branch and 11 commits but did not expose a latest commit hash/date in the
retrieved view, so this check does not establish that the pinned source head
is unchanged. The sponsor's scope question and B06's intrinsic target are
unchanged.

Sources rechecked: [official challenge](https://www.combinatorprize.org/),
[Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4),
and the [cstrawberry overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Focused follow-up — public comparison of the two CTS constructions

A follow-up search and source read of the Wolfram Community discussion found
a detailed November 28 reply by Alexander/cinematicstrawberry to Wen's v2
announcement. The reply reports that its own selected-path CTS construction
was submitted on 2026-09-14, distinguishes that result from its separate
unrestricted-reduction history theorem, and compares the two controller
models. It states that Forage409's two-pass tree transducer is stronger than
the single-head tree walker used in the other construction. It also describes
Forage409's simulation as a term-aware controller that scans encoded records,
computes a write action, and selects the redex address; the discussion says
its unrestricted-reduction shortcut results do not contradict the selected
path theorem. These are author statements in a public discussion, not
independent verification or evidence of challenge acceptance.

For B06, the useful point is architectural: the reply identifies
data-bearing subterm duplication in native S contractions as distinct from
leaf-splitting storage updates, and gives a live-cell macro as an example.
This supports auditing B06's `S X (V X) tail` copy interface for retained
history and arbitrary-reduction behavior. It does not provide the missing
structural decoder, a closed B06 configuration grammar, or an unrestricted
simulation. No code or prose was reused.

Source: [Wen's v2 post and the November 28 discussion/reply](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), especially paragraphs 37–89. Search results also surfaced the v2 Zenodo record, DOI 10.5281/zenodo.24614476. Forage409 and cstrawberry claims remain unadjudicated in the public material checked here.

## Follow-up check — 2026-12-03

A focused web search of the challenge, the Forage409 report, and the
cstrawberry project found no third independent construction or public
adjudication beyond the two candidates already recorded below. The current
cstrawberry project overview now gives useful implementation limits to track:
its described compiler has not been materialized end-to-end, its particular
encoding is reported to require at least `2^57207` seed bits, and its claimed
result is explicitly for a fixed root-restarted controller and detector. These
are the authors' reported bounds and scope, not independently checked here.
The official challenge page still invites submissions and states that a
solution must be a technical research paper; that page does not settle the
status of any private submission. This refresh therefore adds no new
universality result and does not change the owner-review checkpoint.

Sources rechecked: the [official challenge page](https://www.combinatorprize.org/),
the [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682),
and the [cstrawberry project overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## New public version and claim

On 2026-11-26, Guanquan Wen announced a pure-S research package and Lean
formalization in the Wolfram Community. The 2026-11-28 update reports v2 with
202 Lean 4.33.1 modules, an 82-page monograph, and a program-free cyclic-tag
system simulator. The stated construction uses a fixed root-restarted finite
tree-walking selector / two-pass tree transducer; the post describes native S
contractions implementing queue consumption, dispatch, and append operations.
The post also reports a 10-leaf seed and a polynomial-size Turing-machine
construction. Lemora has now compiled the complete program-free CTS Lean
module and its imports from the public pinned repository head; exact evidence
and limits are in `FORAGE409_V2_LOCAL_REPLAY.md`.

The source-level audit corrects an attribution made in the initial watch:
`L_i(X) -> S X (v_i X)` is described by Alexander/cinematicstrawberry for
their separate construction, not by Forage409's v2 program-free CTS code.
Forage409 instead stores phase records, queue bits, and appendant templates in
version-coded trees. Its `pfSelect` scans and decodes those records, computes a
`PFDecision`, selects a record address, and performs a native S opening or
write. This source has now been replayed with Lean 4.33.1; the precise theorem
and controller boundary are documented in the replay note.

The result is a credible universality candidate for the sponsor's weaker
selected-path notion: a fixed, term-aware selector drives a sequence of
sound S contractions and the checked theorem gives exact CTS halting
equivalence. The official announcement also warns that auxiliary computation
must not itself supply universality. Forage409's own trivial-rule separation
result shows that this broad selector model also supports computation when
the rewrite rule is unary leaf splitting. This leaves a genuine sponsor-scope
question; local proof replay does not establish committee acceptance.

Alexander/cinematicstrawberry's reply in the same thread says their distinct
fixed-controller construction was submitted to the challenge on 2026-09-14.
No public adjudication or acceptance was found in this check. The challenge
website still invites submissions; that does not establish whether a private
submission is pending.

## Effect on our work

1. Keep the result in the prior-art ledger as a source-pinned, locally
   kernel-checked candidate; do not characterize it as accepted or rejected.
2. Preserve the distinction among a chosen reduction path, a fixed computable
   evaluator, an externally universal controller, and unrestricted/multiway
   S reduction. Audit exact quantifiers and detector assumptions before using
   any claim to narrow the conjecture.
3. The exact comparison is complete: B04's strict-LO queue suffix screens do
   not test the published data-aware selector or its version-record encoding.
   The scope question now requires owner review under the repository's
   breakthrough checkpoint.
4. Do not copy code or prose. Any future reuse requires source-level review,
   attribution, and independent verification.

## Sources checked

- Wen, “Pure S combinator challenge: constructive Lean 4 proofs, open
  questions, and Catalan phase transitions,” original post and v2 update,
  2026-11-26/28:
  https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682
- Public source repository (current mutable `main`; the prior exact audit pin
  is recorded in `A00_PRIOR_ART_RECONCILIATION.md`):
  https://github.com/Forage409/pure-s-combinator-universality-lean4
- Zenodo v2 record, DOI 10.5281/zenodo.24614476:
  https://doi.org/10.5281/zenodo.24614476
- Alexander/cinematicstrawberry's reply is in the same community thread; its
  source repository and earlier exact pin are documented in
  `CONTROLLER_AUDIT.md`.
- Official challenge statement and guidelines:
  https://www.combinatorprize.org/
- Sponsor's challenge announcement, including the discussion of evaluation
  order and selected paths:
  https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/

## Recheck trigger

Check the public thread, repository release/head, and challenge page at the next
relevant milestone or before any novelty/eligibility assessment. Avoid
repeating broad searches between milestones unless a source or claim changes.

## Recheck — 2026-12-03

Focused web search and source reread found no new independent intrinsic-S
construction beyond the v2 Forage409 announcement and Alexander's fixed
root-restarted controller claim already compared above. The v2 post still
states controlled TM/CTS simulation and separately notes that its selector
model is universal even for unary leaf splitting; this reinforces the existing
controller-scope caveat rather than closing the unrestricted-reduction
question. The official challenge page currently says submissions are accepted
until a satisfactory solution is achieved; this does not report adjudication
of private submissions. Next recheck the repository/Zenodo release and the
challenge page at the next substantive milestone.

Sources opened on this check: [official challenge page](https://www.combinatorprize.org/),
[Forage409 v2 announcement](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682),
and [Alexander's public account](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Focused milestone recheck — 2026-12-04

Queries for new December pure-S universality work surfaced no third
construction or public challenge adjudication. The Forage409 community page
still displays the November 28 v2 update: the program-free CTS and TM claims
remain explicitly based on a fixed root-restarted tree controller, alongside
the separate finite-algebra Rule 110 claim. The cstrawberry overview page now
reports a larger verification package (1,239 modules and 319 public
declarations) and exact event/halting correspondence, but still frames the
construction around a fixed root-restarted controller and detector. This
appears to be an expanded presentation of the already tracked selected-path
construction, not a new intrinsic/no-controller result. These are public
author claims; this pass did not fetch a fresh exact source pin or independently
replay them. It does not change B06's intrinsic target or resolve the
challenge's controller-scope question.

The Forage409 public page lists 202 Lean modules and its 82-page monograph,
matching the November v2 announcement. The rendered repository page did not
expose a current commit hash, so no source-head freshness claim is made.

Sources opened: [Forage409 v2 announcement and public repository](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Forage409 repository page](https://github.com/Forage409/pure-s-combinator-universality-lean4).

## Focused repository recheck — 2026-12-04 B06 ancestry milestone

Rechecked the primary public repository pages while recording the B06 ancestry
result. Forage409's repository still describes the finite-S-algebra and
controller/CTS work already tracked; cstrawberry's repository still points to
the Pure-S companion paper and optional Lean/PDF verification setup. The
repository pages exposed no fresh commit hash or activity details in this
check, and this was not an independent replay. No distinct intrinsic-S
construction or public challenge adjudication surfaced, so this does not
change the scope caveat or B06 direction.

Sources: [Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry repository](https://github.com/cstrawberry/predictive-universe).

## Follow-up during arbitrary-control formalization — 2026-12-04

A fresh query again surfaced the Forage409 November 26/28 community post,
including the expanded v2 claims already recorded above; it did not surface a
third construction. The thread itself reports fixed-controller universality
and distinguishes that model from unrestricted reduction. The official
challenge page currently continues to invite submissions until a satisfactory
solution is achieved. These pages do not establish that the advertised Lean
suite has been independently replayed or that the committee accepted a
solution. No change to B06's intrinsic, fixed-strategy research target follows.

Sources: [Forage409 community post and v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [official challenge guidelines](https://www.combinatorprize.org/).

## Focused monitor during zero-boundary checkpoint — 2026-12-04

A fresh web search again surfaced the Forage409 v2 community post and the
cstrawberry project account, but no third construction or independent
intrinsic fixed-LO result. Forage409's described TM/CTS constructions still
use a fixed root-restarted selector; its finite-algebra Rule 110 claim is an
evaluation result rather than an LO transition simulation. The cstrawberry
account likewise describes selected-controller and separate multiway
results. These author descriptions remain unaudited here and do not settle
the challenge's intended model. The official challenge page currently says
submissions remain open until a satisfactory solution is achieved; it does
not announce adjudication. This does not change B06's intrinsic strict-LO
research target.

Sources checked: [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry project account](https://cinematicstrawberry.com/00110000/articles/scombinator.html), and [official challenge page](https://www.combinatorprize.org/).
# Focused recheck — 2026-12-04

A focused public-source check revisited the official challenge page and
Forage409's v2 public discussion while the B06 re-entry scan was underway. No
new independently replayed intrinsic-S construction or public adjudication
was found. The official page continues to describe an open challenge; the
Forage409 thread remains a claimed fixed-controller construction with the
scope distinctions already recorded above. This does not affect the B06
candidate formulas, which remain local selected-LO experiments.

Sources: [official pure-S challenge](https://www.combinatorprize.org/) and
[Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682).

## Check after the exact B06 re-entry checkpoint — 2026-12-04

The current community thread still has the November 26 announcement and
November 28 v2 update; the expanded thread reiterates the fixed-controller
CTS/TM claim and its distinction from unrestricted reduction. No later
independent construction or sponsor adjudication appeared in this focused
search. The official challenge page still says submissions are accepted
until a satisfactory solution is achieved. This is prior-art/scope context,
not evidence for the new B06 selected-LO observations.

Sources: [Forage409 community thread](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [official challenge guidelines](https://www.combinatorprize.org/).

## Source-identity recheck — 2026-12-04

This continuation re-ran `git ls-remote` for the two competing repositories.
Forage409 remains at `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`, and
cstrawberry remains at `47edfaa400209dee85837e032dec0620915004e5`; neither
source identity changed. A focused web search again surfaced the Forage409
v2 thread and the cstrawberry fixed-controller account, with no independently
verified intrinsic-S construction or sponsor decision. These claims remain
potential solutions under externally selected computation models and are not
independently replayed by Lemora. A01's existing all-index selector theorem
is separate and fixed-strategy; no new A01 claim is inferred from these pages.

## Check during B06 iterated-cycle checkpoint — 2026-12-04

The official challenge page was opened again and still says submissions are
accepted until a satisfactory solution is achieved. The Forage409 repository
page remains a public formalization/monograph claim; this check did not replay
its proofs or find an adjudication. The cstrawberry GitHub path was not
accessible through this browser check. No external result changes the
intrinsic strict-LO target or the scope of the B06 cycle theorem.

Sources: [official challenge guidelines](https://www.combinatorprize.org/),
[Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4).

## A00/A01 resume recheck — 2026-12-04

A new focused search again surfaced the Forage409 v2 announcement and the
official challenge page, but no independent fixed-reduction construction or
new adjudication. The v2 post continues to claim TM and cyclic-tag simulation
under a fixed root-restarted selector, alongside distinct finite-algebra and
unrestricted-reduction results. This overlaps the broad challenge objective
but does not establish A01's strict-LO selector or the active B06 queue path;
neither competing Lean suite was rebuilt in this check. The repository heads
remain at the pins recorded in `A00_PRIOR_ART_RECONCILIATION.md`. Continue
local B06 recurrence formalization; revisit competitor sources only if their
source identity or theorem scope changes.

Sources: [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [official challenge page](https://www.combinatorprize.org/).

## Focused check during B06 retained-history experiment — 2026-12-04

The focused search surfaced the already tracked Forage409 v2 announcement and
the cstrawberry fixed-controller article. The former continues to claim
selected-controller TM/CTS simulation and separate finite-algebra results;
the latter describes a fixed-controller construction. Neither source offers
an independently checked intrinsic fixed-reduction construction in this
search, and no sponsor adjudication appeared. I did not replay either proof
suite. This check does not affect the B06 bounded alternate-history result.

Sources: [Forage409 v2 announcement](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry article](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Focused monitor during fifth B06 re-entry checkpoint — 2026-12-05

The current search/open pass again surfaced Wen's November 26 announcement and
November 28 v2 update in the Forage409 community thread. The v2 is described as
202 Lean modules and claims selected-controller TM/CTS simulation; the thread
also contains cstrawberry's November 28 reply describing a separate
fixed-root-restarted-controller construction and contrasting its encoder
cost. A current companion article restates the latter claim but is not a new
formal result. These remain author-reported, externally controlled models;
this pass did not rebuild either project or find a later independent intrinsic
fixed-reduction construction or sponsor adjudication. No change to the B06
intrinsic strict-LO objective follows.

Sources: [Forage409 v2 thread](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry article](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

## Focused source check during B06 step-140 checkpoint — 2026-12-05

Rechecked the official challenge, the latest public Forage409 v2 discussion,
and the two pinned repository heads. `git ls-remote` still reports Forage409
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry
`47edfaa400209dee85837e032dec0620915004e5`. The v2 discussion states 202
Lean modules and an 82-page monograph and summarizes controlled TM/CTS
constructions plus separate finite-algebra results. The thread includes
cstrawberry's author report that their fixed-root-reset construction was
submitted on 2026-09-14. The sponsor's own page still says submissions remain
open until a satisfactory solution; no adjudication appeared in these
primary pages. I did not rebuild either competitor project. This reinforces
the distinction between controlled selected-path claims and the intrinsic
fixed-LO B06 route; it supplies no new B06 transition rule.

Sources: [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [official challenge guidelines](https://www.combinatorprize.org/), [Vatan 2026 revised paper](https://arxiv.org/abs/2210.12893).

## Focused source check during B06 step-186/210 cell-ladder work — 2026-12-05

The current cstrawberry article makes the selected-path construction more
explicit: one fixed finite root-restarted tree walker chooses a legal S-redex
on each invocation, while its navigation address can grow with the tree. Its
authors report that the accompanying paper and verification record formalize
the compiler, controller, readers, and halting correspondence. The Forage409
v2 thread independently describes a separate construction, reports its
submission to the Wolfram challenge, and discusses overlap in protected
frames and cell-opening techniques. These are author reports; neither suite
was independently rebuilt here. The official challenge page still says
submissions are open until a satisfactory solution, with no adjudication
listed.

This clarifies the scope boundary for B06: the current work fixes deterministic
leftmost-outermost reduction and proves local exact readbacks, rather than
designing a selector for each computation. The generic six-step cell ladder
reaches its seed at step 210; a 24-step Lean composition reaches 234, and a
new uniform eight-step theorem reaches 242. Rust matches the exact step-242
raw term and decoded tuple; widened-parser prints at intermediate steps remain
diagnostic. These are local readback results, not a new universality
construction or a general orbit invariant. Continue testing for a closed
strict-LO family; do not replicate the externally controlled tree-walking
architecture without a specific mathematical gap to address.

Sources: [cstrawberry companion article](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Forage409 v2 discussion and author replies](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [official challenge guidelines](https://www.combinatorprize.org/).

## Focused search during B06 canonical ladder-map checkpoint — 2026-12-05

A fresh search for pure-S universality results surfaced the same two projects
already tracked above: the Forage409 v2 author report and the cstrawberry
companion article. Their public descriptions still concern controlled
constructions with fixed selection/readout mechanisms. No distinct
independent result or new B06-relevant transition rule appeared, and neither
source changes the scope of the locally proved ladder maps. This is a
literature search result, not an independent replay or challenge adjudication.

Sources: [Forage409 v2 discussion](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry companion article](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Vatan revised paper](https://arxiv.org/abs/2210.12893).

## Literature refresh during B06 nested-state continuation — 2026-12-06

A fresh search surfaced the same cstrawberry/Predictive Universe construction,
not a new independent result. Its current explanatory page describes a fixed
root-restarted controller, fixed readers, a 912-phase cyclic-tag intermediate,
and reports a 1,239-module/319-declaration Lean package. The article also says
the full padded seed has at least `2^57,207` bits and has not been materialized
in an end-to-end run. These remain author-reported selected-controller claims;
the page does not supply an intrinsic fixed-LO simulation. The Lemora source
and scope audit at the pinned revision remain the prior evidence; this web
refresh is not an independent replay, novelty determination, or sponsor
adjudication. Vatan's March 2026 revision remains a separate
combinatory-definability result (`K` is not definable by S alone), which does
not itself settle operational universality under the controller model.

Sources: [cstrawberry construction overview](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Vatan revised paper](https://arxiv.org/abs/2210.12893), [official challenge announcement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/).
