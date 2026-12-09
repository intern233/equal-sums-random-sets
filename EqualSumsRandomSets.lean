import EqualSumsRandomSets.ClippedBinCounterexample
import EqualSumsRandomSets.LatticeAmplification
import EqualSumsRandomSets.RenewalPathCerts
import EqualSumsRandomSets.RenewalForestCerts
import EqualSumsRandomSets.EmpiricalPivotLemma
import EqualSumsRandomSets.TypicalObjects

/-!
# Equal Sums in Random Sets and Disproof of FGK Conjecture 1

Root library entry point transitively importing all 100 project submodules and exposing
closed named proposition aliases and top-level theorems for every headline result in the paper:

- Disproof of Ford–Green–Koukoulopoulos (*Invent. Math.* 232 (2023), Conjecture 1),
  existence of the limit `ζ = lim_{k → ∞} log k / log(1 / β_k)`, and strict bounds
  `0.3554943 < ζ ≤ 193 / 500 = 0.386` with `η < ζ` (`main_disproof_FGK_conjecture1`,
  `main_fourState_disproof`);
- Unconditional global upper bound `β_k ≤ k^(-500/193)` for all `k ≥ 2`
  (`main_beta_upper_bound`);
- Clipped-bin counterexample to FGK (5.24) (`main_clipped_bin_counterexample`) and
  complete-bin strict-entropy theorem repairing FGK Theorem 7 (`main_complete_bin_strict_entropy`);
- Explicit exponential lower bounds and rational exponent separations for the 4-state renewal path
  and the `(28, 23)` renewal forest (`main_fourState_beta_lower_bound`,
  `main_fourState_exponent_separation`, `main_forest28_beta_lower_bound`,
  `main_forest28_exponent_separation`);
- Unconditional exponential tail, tightness, small fractional moment, and `𝔼[log Δ]` upper bounds
  for typical integers `Δ(n)`, uniform permutations `Δ_cyc(π)`, and monic finite-field polynomials
  `Δ_q(f)` (uniformly over all finite fields `Fq`), plus the explicitly conditional lower bound
  for `Δ(n)` under `FGKTheorem3Hyp`.
-/

namespace EqualSumsRandomSets

open Filter Topology

/-! ### 1. Disproof of FGK Conjecture 1, limit existence, and bounds on `ζ` and `β_k` -/

/-- Closed statement of the main disproof of FGK Conjecture 1, limit existence of `ζ`,
and the bounds `0.3554943 < ζ ≤ 193 / 500` with `fgkEta < ζ`. -/
def MainDisproofFGKConjecture1 : Prop :=
  ∃ ζ : ℝ, Tendsto zetaRatio atTop (nhds ζ) ∧
    (3554943 : ℝ) / 10 ^ 7 < ζ ∧ ζ ≤ 193 / 500 ∧ fgkEta < ζ

theorem main_disproof_FGK_conjecture1 : MainDisproofFGKConjecture1 :=
  zeta_exists_and_disproves_FGK_conjecture1

/-- Exact literal statement of Ford–Green–Koukoulopoulos (*Invent. Math.* 232 (2023),
Conjecture 1, p. 1032): `ζ_- = η ∧ ζ_+ = η`. -/
def FGKConjecture1 : Prop :=
  zetaLower = fgkEta ∧ zetaUpper = fgkEta

/-- Closed statement of the literal negation of FGK Conjecture 1. -/
def MainNotFGKConjecture1 : Prop := ¬ FGKConjecture1

theorem main_not_FGK_conjecture1 : MainNotFGKConjecture1 := by
  intro ⟨hlo, _⟩
  obtain ⟨ζ, hlim, _, _, hη⟩ := zeta_exists_and_disproves_FGK_conjecture1
  have hliminf : zetaLower = ζ := hlim.liminf_eq
  linarith

/-- Closed statement that `fgkEta < zetaRatio k` eventually (via the 4-state path). -/
def MainFourStateDisproof : Prop :=
  ∀ᶠ k : ℕ in atTop, fgkEta < zetaRatio k

theorem main_fourState_disproof : MainFourStateDisproof :=
  fgk_conjecture1_disproved_fourState

/-- Closed statement of the global unconditional upper bound `β_k ≤ k^(-500/193)` for `k ≥ 2`. -/
def MainBetaUpperBound : Prop :=
  ∀ k : ℕ, 2 ≤ k → beta k ≤ (k : ℝ) ^ (-(500 / 193 : ℝ))

theorem main_beta_upper_bound : MainBetaUpperBound :=
  beta_le_pow_neg

/-! ### 2. Clipped-bin counterexample to FGK (5.24) and complete-bin repair -/

/-- Closed statement of the clipped-bin counterexample to FGK (5.24):
for every `α ∈ (0, 1)` and `q ∈ ℕ` there exists a scale `D > exp(q/(1-α))` with
`D exp(-q) - D^α = 4`, and on any four consecutive integers `{u, u+1, u+2, u+3}` (`u ≥ 2`),
conditioned on selecting 3 elements, the arithmetic-progression collision probability is `1/2`. -/
def MainClippedBinCounterexample : Prop :=
  (∀ α : ℝ, 0 < α → α < 1 → ∀ q : ℕ,
    ∃ D : ℝ, Real.exp ((q : ℝ) / (1 - α)) < D ∧ D * Real.exp (-(q : ℝ)) - D ^ α = 4) ∧
  (∀ u : ℕ, 2 ≤ u →
    let B : Finset ℕ := {u, u + 1, u + 2, u + 3}
    let E3 : Set (ℕ → Bool) := {ω | (B.filter (fun a => ω a = true)).card = 3}
    let Ecoll : Set (ℕ → Bool) :=
      {ω | (B.filter (fun a => ω a = true)) = {u + 1, u + 2, u + 3} ∨
           (B.filter (fun a => ω a = true)) = {u, u + 1, u + 2}}
    (fgkMeasure (Ecoll ∩ E3)).toReal / (fgkMeasure E3).toReal = 1 / 2)

theorem main_clipped_bin_counterexample : MainClippedBinCounterexample :=
  ⟨fun _ hα0 hα1 q => exists_clipped_bin_scale hα0 hα1 q,
   fun _ hu => clipped_bin_conditional_prob_eq_half hu⟩

/-- Closed statement of the complete-bin strict-entropy theorem (repaired FGK Theorem 7). -/
def MainCompleteBinStrictEntropy : Prop :=
  ∀ {k r d : ℕ} [NeZero r] {S : FlagSystem k r},
    StrictEntropyCondition S → IntegralAdaptedBasis S d → S.c (Fin.last r) ≤ beta k

theorem main_complete_bin_strict_entropy : MainCompleteBinStrictEntropy :=
  fun hS B => strict_entropy_implies_le_beta hS B

/-! ### 3. Explicit 4-state renewal path and `(28, 23)` renewal forest lower bounds -/

/-- Closed exponential lower bound on `β_{k_n}` from the 4-state renewal path. -/
def MainFourStateBetaLowerBound : Prop :=
  ∀ n ≥ 1,
    (1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) * (57 / 100 : ℝ) ^ (n - 1) ≤
      beta (rpPathCard 3 4 n (by omega) (by omega))

theorem main_fourState_beta_lower_bound : MainFourStateBetaLowerBound :=
  fourState_beta_lower_bound

/-- Closed rational exponent separation `fgkEta < 0.3534 < 0.3548 < log(1.22074) / log(100/57)`. -/
def MainFourStateExponentSeparation : Prop :=
  fgkEta < (3534 : ℝ) / 10000 ∧
    (3548 : ℝ) / 10000 < Real.log ((122074 : ℝ) / 100000) / Real.log (1 / ((57 : ℝ) / 100))

theorem main_fourState_exponent_separation : MainFourStateExponentSeparation :=
  fourState_exponent_separation

/-- Closed exponential lower bound on `β_{K_T}` from the `(28, 23)` renewal forest. -/
def MainForest28BetaLowerBound : Prop :=
  ∀ T ≥ 1,
    (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) * ((926149646268 : ℝ) / 10 ^ 12) ^ (T - 1) ≤
      beta (forestLeafCard 28 23 T (by omega) (by omega))

theorem main_forest28_beta_lower_bound : MainForest28BetaLowerBound :=
  forest28_beta_lower_bound

/-- Closed rational exponent separation for the `(28, 23)` renewal forest: `0.3554943 < log λ₀ / log(1/τ)`. -/
def MainForest28ExponentSeparation : Prop :=
  (3554943 : ℝ) / 10 ^ 7 <
    Real.log ((10276486495415 : ℝ) / 10 ^ 13) /
      Real.log (1 / ((926149646268 : ℝ) / 10 ^ 12))

theorem main_forest28_exponent_separation : MainForest28ExponentSeparation :=
  forest28_exponent_gt

/-! ### 4. Typical integers: Hooley's `Δ(n)` -/

/-- Closed exponential tail bound for Hooley's `Δ(n)` on `1 ≤ n ≤ X`. -/
def MainHooleyDeltaExpTail : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ (X : ℕ), 3 ≤ X → ∀ (t : ℝ), 0 ≤ t →
    (((Finset.Icc 1 X).filter fun n =>
      Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) <
        (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤ C * Real.exp (-c * t)

theorem main_hooleyDelta_exp_tail : MainHooleyDeltaExpTail :=
  hooleyDelta_exp_tail

/-- Closed tightness statement for `Δ(n) / (1 + log log X)^(193/500)`. -/
def MainHooleyDeltaTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ), 3 ≤ X →
    (((Finset.Icc 1 X).filter fun n =>
      K * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤ ε

theorem main_hooleyDelta_tight : MainHooleyDeltaTight :=
  hooleyDelta_tight

/-- Closed small fractional moment bound for `Δ(n) / (1 + log log X)^(193/500)`. -/
def MainHooleyDeltaSmallMoments : Prop :=
  ∃ θ₀ > 0, ∃ C_θ > 0, ∀ (X : ℕ), 3 ≤ X → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    (∑ n ∈ Finset.Icc 1 X,
      ((hooleyDelta n : ℝ) / (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500)) ^ θ) / (X : ℝ) ≤ C_θ

theorem main_hooleyDelta_small_moments : MainHooleyDeltaSmallMoments :=
  hooleyDelta_small_moments

/-- Closed logarithmic expectation bound for `log Δ(n)`. -/
def MainHooleyDeltaLogExpectation : Prop :=
  ∃ C_log > 0, ∀ (X : ℕ), 3 ≤ X →
    (∑ n ∈ Finset.Icc 1 X, Real.log (hooleyDelta n : ℝ)) / (X : ℝ) ≤
      ((193 : ℝ) / 500) * Real.log (1 + Real.log (Real.log (X : ℝ))) + C_log

theorem main_hooleyDelta_log_expectation : MainHooleyDeltaLogExpectation :=
  hooleyDelta_log_expectation

/-- Unconditional lower bound statement for Hooley's `Δ(n)` (NOT proved unconditionally here;
retained as the target of `MainHooleyDeltaLowerConditional` and as a negative control in
`tools/FinalAudit.lean`). -/
def MainHooleyDeltaLowerUnconditional : Prop :=
  Tendsto (fun X : ℕ =>
    (((Finset.Icc 1 X).filter fun n =>
      (Real.log (Real.log (X : ℝ))) ^ ((3554943 : ℝ) / 10 ^ 7) ≤ (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ))
    atTop (nhds 1)

/-- Explicitly conditional lower bound for Hooley's `Δ(n)` assuming `FGKTheorem3Hyp`. -/
def MainHooleyDeltaLowerConditional : Prop :=
  FGKTheorem3Hyp → MainHooleyDeltaLowerUnconditional

theorem main_hooleyDelta_lower_conditional : MainHooleyDeltaLowerConditional :=
  hooleyDelta_lower_of_FGKTheorem3

/-! ### 5. Uniform permutations: `Δ_cyc(π)` -/

/-- Closed exponential tail bound for `Δ_cyc(π)` on `S_N`. -/
def MainPermCycleDeltaExpTail : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 ≤ t →
    (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
      Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
        (permCycleDelta N π : ℝ)).card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
      C * Real.exp (-c * t)

theorem main_permCycleDelta_exp_tail : MainPermCycleDeltaExpTail :=
  permCycleDelta_exp_tail

/-- Closed tightness statement for `Δ_cyc(π) / (1 + log N)^(193/500)`. -/
def MainPermCycleDeltaTight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 2 ≤ N →
    (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
      K * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)).card : ℝ) /
      ((Nat.factorial N : ℕ) : ℝ) ≤ ε

theorem main_permCycleDelta_tight : MainPermCycleDeltaTight :=
  permCycleDelta_tight

/-- Closed small fractional moment bound for `Δ_cyc(π) / (1 + log N)^(193/500)`. -/
def MainPermCycleDeltaSmallMoments : Prop :=
  ∃ θ₀ > 0, ∃ C_θ > 0, ∀ (N : ℕ), 2 ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    (∑ π : Equiv.Perm (Fin N),
      ((permCycleDelta N π : ℝ) / (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500)) ^ θ) /
      ((Nat.factorial N : ℕ) : ℝ) ≤ C_θ

theorem main_permCycleDelta_small_moments : MainPermCycleDeltaSmallMoments :=
  permCycleDelta_small_moments

/-- Closed logarithmic expectation bound for `log Δ_cyc(π)`. -/
def MainPermCycleDeltaLogExpectation : Prop :=
  ∃ C_log > 0, ∀ (N : ℕ), 2 ≤ N →
    (∑ π : Equiv.Perm (Fin N), Real.log (permCycleDelta N π : ℝ)) / ((Nat.factorial N : ℕ) : ℝ) ≤
      ((193 : ℝ) / 500) * Real.log (1 + Real.log (N : ℝ)) + C_log

theorem main_permCycleDelta_log_expectation : MainPermCycleDeltaLogExpectation :=
  permCycleDelta_log_expectation

/-! ### 6. Monic finite-field polynomials: `Δ_q(f)` (uniform in `q ≥ 2`) -/

/-- Closed exponential tail bound for `Δ_q(f)` on monic degree-`N` polynomials over any finite field. -/
def MainPolyDivisorDeltaExpTail.{v} : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ (Fq : Type v) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 ≤ t →
    (((monicPolys Fq N).filter fun f =>
      Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
        (polyDivisorDelta Fq f : ℝ)).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤
      C * Real.exp (-c * t)

theorem main_polyDivisorDelta_exp_tail.{v} : MainPolyDivisorDeltaExpTail.{v} :=
  polyDivisorDelta_exp_tail.{v}

/-- Closed tightness statement for `Δ_q(f) / (1 + log N)^(193/500)` uniformly over all finite fields. -/
def MainPolyDivisorDeltaTight.{v} : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (Fq : Type v) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
    (((monicPolys Fq N).filter fun f =>
      K * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)).card : ℝ) /
      ((Fintype.card Fq : ℝ) ^ N) ≤ ε

theorem main_polyDivisorDelta_tight.{v} : MainPolyDivisorDeltaTight.{v} :=
  polyDivisorDelta_tight.{v}

/-- Closed small fractional moment bound for `Δ_q(f) / (1 + log N)^(193/500)` uniformly over all finite fields. -/
def MainPolyDivisorDeltaSmallMoments.{v} : Prop :=
  ∃ θ₀ > 0, ∃ C_θ > 0,
    ∀ (Fq : Type v) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    (∑ f ∈ monicPolys Fq N,
      ((polyDivisorDelta Fq f : ℝ) / (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500)) ^ θ) /
      ((Fintype.card Fq : ℝ) ^ N) ≤ C_θ

theorem main_polyDivisorDelta_small_moments.{v} : MainPolyDivisorDeltaSmallMoments.{v} :=
  polyDivisorDelta_small_moments.{v}

/-- Closed logarithmic expectation bound for `log Δ_q(f)` uniformly over all finite fields. -/
def MainPolyDivisorDeltaLogExpectation.{v} : Prop :=
  ∃ C_log > 0,
    ∀ (Fq : Type v) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
    (∑ f ∈ monicPolys Fq N, Real.log (polyDivisorDelta Fq f : ℝ)) / ((Fintype.card Fq : ℝ) ^ N) ≤
      ((193 : ℝ) / 500) * Real.log (1 + Real.log (N : ℝ)) + C_log

theorem main_polyDivisorDelta_log_expectation.{v} : MainPolyDivisorDeltaLogExpectation.{v} :=
  polyDivisorDelta_log_expectation.{v}

end EqualSumsRandomSets
