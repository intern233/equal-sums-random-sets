# Formalization Status and Verification Record

## Overview

The Lean 4 formalization in `EqualSumsRandomSets` covers **101 modules** (**59,947 lines** of source code, **35,226,890 bytes**, **9,631 audited declarations**) in Lean `4.33.1` with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

- **Strict compilation**: `lake --wfail build EqualSumsRandomSets` succeeds with exit code `0`, 0 errors, and 0 warnings.
- **Forbidden-token lexical scan**: 0 hits across all 101 source files (comment- and string-stripped) for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, and `extern`.
- **Kernel completion gate (`tools/FinalAudit.lean`)**:
  - Negative control passed: `main_hooleyDelta_lower_conditional` is rejected when checked against the unproved unconditional `MainHooleyDeltaLowerUnconditional`.
  - All 23 headline closed theorem types (including literal `FGKConjecture1` / `main_not_FGK_conjecture1`) verified with exact kernel expression identity (preserving universe polymorphism on finite-field polynomial theorems) and `!isUnsafe`.
  - 100% module-ownership axiom audit over all 101 modules and 9,631 declarations (including `private` declarations): strictly `[propext, Classical.choice, Quot.sound]`.

## Module Architecture

| Layer | Modules | Key results |
| --- | --- | --- |
| Model, $\eta$, limit existence | `RandomModel`, `FGKConstant`, `LimitExistence`, `LogBounds`, `ProductLaw`, `FinEntropyTools` | `fgkMeasure`, `beta`, `existsUnique_fgkRho`, `fgkEta_lt`, `beta_antitone`, `beta_supermultiplicative`, `zeta_limit_exists` |
| Clipped-bin counterexample & complete-bin repair | `ClippedBinCounterexample`, `FlagDefs`, `CompleteBinSetup`, `CompleteBinTools`, `CompleteBinConfigs`, `CompleteBinCondMoment`, `CompleteBinMoment`, `StrictEntropyGap`, `StrictEntropySummation`, `LatticeCoords`, `LatticeWindows`, `LatticeAmplification` | `exists_clipped_bin_scale`, `clipped_bin_conditional_prob_eq_half`, `complete_bin_moment_estimate`, `strict_entropy_moment_bound`, `many_distinct_nondegenerate_classes`, `strict_entropy_implies_le_beta` |
| Renewal-path & renewal-forest lower bounds | `SubflagElimination`, `RenewalPathCore`, `RenewalPathFlag`, `RenewalPathCerts`, `RenewalForestCore`, `RenewalForestLaw`, `RenewalForestRecurrence`, `RenewalForestFlag`, `RenewalForestCerts` | `strictEntropyCondition_of_interval_budget`, `fourState_beta_lower_bound`, `fourState_exponent_separation`, `rp1417_beta_lower_bound`, `forest17_beta_lower_bound`, `forest28_beta_lower_bound`, `forest28_exponent_gt` |
| Depth-6 entropy caps & $193/500$ transfer contraction | `BinaryScalarProductsCore`, `BinaryScalarProducts`, `BooleanAffineForms`, `UpperCertCore`, `UpperCertTables`, `UpperCertHighRank`, `UpperCertLowRank/*` (40 modules incl. 32 verified $d=4$ orbit chunks), `UpperCertShapes/*` (2 modules), `UpperCertTransfer/*` (12 modules), `PrefixTreeCore`, `PrefixTreeBounds` | `binaryScalarProduct_le`, `universal_coord_fifteen_cap`, `highrank_fifteen_cap_of_d4`, `universal_fifteen_cap_proved`, `active_shape_depth6_budget`, `F_seg_step_contraction`, `F_seg_inv_rpow_sum_le`, `prefixTree_pointwise_budget` |
| Empirical pivot lemma & global upper bound | `PrimeEstimates`, `EmpiricalPivotCore`, `EmpiricalPivotBridge`, `EmpiricalPivotLemma` | `mertens_first`, `roughCount_le_selberg`, `smoothCount_le_exp`, `uniform_int_smooth_domination`, `pivot_entropy_exp_tail`, `model_concentration_exp_tail`, `beta_le_pow_neg`, `zeta_exists_and_disproves_FGK_conjecture1`, `fgk_conjecture1_disproved_fourState` |
| Typical-object transfers & root entrypoint | `TypicalIntegers`, `TypicalPerms`, `TypicalPolys`, `TypicalObjects`, `EqualSumsRandomSets` | All 12 unconditional bounds on `hooleyDelta`, `permCycleDelta`, `polyDivisorDelta`; conditional `hooleyDelta_lower_of_FGKTheorem3`; 23 closed top-level theorems |

## Scope and Faithfulness Disclosures

1. **Unconditional vs. conditional statements**: Every theorem in the paper except Corollary 1.6 is proved unconditionally from Mathlib. Corollary 1.6 (`main_hooleyDelta_lower_conditional`) explicitly carries `FGKTheorem3Hyp` (corresponding to `[FGK23, Theorem 3]`) as a hypothesis; `tools/FinalAudit.lean` enforces via a negative control that this conditional theorem cannot masquerade as unconditional `MainHooleyDeltaLowerUnconditional`.
2. **Self-contained analytic and combinatorial proofs**: All prime/sieve estimates (`PrimeEstimates.lean`), permutation cycle formulas (`TypicalPerms.lean`), and finite-field irreducible polynomial counts (`TypicalPolys.lean`) are proved internally from Mathlib without postulating external results from `[For25]` or `[AT94]`.
3. **Kernel-checked certificates without `native_decide`**: All finite rational certificates (logarithm/entropy inequalities, renewal recurrences, $d\le 4$ cube orbit bounds, high-rank simplex checks, depth-6 active-shape tables, and the $16{,}384$-state transfer contraction) are verified purely by the Lean kernel (`decide` and proof terms) with zero use of `native_decide` or external binaries.
