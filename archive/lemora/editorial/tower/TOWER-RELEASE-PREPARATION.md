# Tower-family release preparation

Authorized December 2, 2026; baseline 423f72506616a8fc3cff4de99e2c99d69003ce14. Original notes a01-tower-selector.tex, a02-framed-selector.tex and b02-tower-iterator.tex remain unchanged. Dedicated branch only.

| Claim | Existing Lean declaration |
|---|---|
| Symbolic selector | selector_zero_trace, selector_positive_trace |
| Arbitrary head-path substitution | selector_zero_trace_substitutes, selector_positive_trace_substitutes |
| Normal-register adapter | selector_zero_adapter_framed_lo_trace, selector_positive_adapter_framed_lo_trace |
| Injective syntax | framed_adapter_config_injective |
| Iterator | tower_positive_iterator_lo, tower_zero_iterator_lo |
| Equal-arity dispatch | tower_positive_s_dispatch_residual_lo, tower_zero_s_dispatch_residual_lo, tower_s_dispatch_two_args, tower_s_dispatch_marker_counts |
| Continuation push | tower_positive_s_control_push_lo, tower_zero_s_control_push_lo |
| Specific normalizing orbit | tower_ss_lo_iterates, towerSSIteratedOutput_no_redex |

Read exact signatures and source definitions; HeadSteps and LOSteps are unindexed closures. Explicit derivations, not separately formalized lengths. Historical local evidence from A01_SELECTOR_EVIDENCE.md, A02_CALLING_CONVENTION.md, STATE.md; no fresh kernel or Rust replay. The precise normalizing orbit definition and adapter formulas were compared against the pinned Lean definitions and agree. Waldmann Example 1 directly matches the tower definitions and credits Zachos; dissertation metadata verified indirectly, original text inaccessible. Broader literature comparison pending. Portable commands unexecuted. Previous PDF passed compilation/rendering and was durably preserved; attribution revision requires a matching rebuild. Contributor/rights clearance pending. No supersession or final publication yet.

## Source consistency checkpoint

Compared the pinned Lean adapterU/Z/W/V, zeroAdapterConfig, positiveAdapterConfig, towerSSZeroResidual, towerSSIteratedOutput and both pushed-residual definitions against the draft. Direct leaf accounting: U=3, Z=9, W=14, V=10+2k; C0=1+23+37=61, Cpositive=1+V+3+V=24+4k. The two/one additional adapter contractions follow the six/three original paths. Fresh independent JavaScript tree evaluator (strict root-left-right priority) checked 45 paths: 18 adapter paths (nine repeated zero controls and nine positive levels), nine normalizing orbits n=0..8, 18 dispatch paths (nine repeated zero controls and nine positive levels); also verified leaf counts, marker counts and normality of the orbit endpoints. These are finite corroboration, not fresh Lean or Rust execution.

## Attribution correction

Explicitly match B=T, A=X_0, T_n=X_n in Waldmann (2000), Example 1. Cite the 1978 Zachos dissertation indirectly, without claiming its text was inspected. Inherited tower family and basic transitions distinguished from specific calling-convention paths. No new mathematics or priority claim. Headquarters audit: https://github.com/sguzman/math-papers/blob/e97b9061dbb1bbff9d0666c3bcbd94274ec88b90/intake/assessments/lemora-tower-attribution.md .
