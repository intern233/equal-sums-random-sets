import EqualSumsRandomSets.EmpiricalPivotLemma
import EqualSumsRandomSets.RenewalForestCerts

/-!
# Typical Integers: Hooley's `Δ(n)` Exponential Tail, Tightness, Moments, and Conditional Lower Bound

1. **Universal tail-to-moments/tightness/log-expectation bridge** (`tight_of_exp_tail`,
   `moment_le_of_exp_tail`, `log_expectation_le_of_exp_tail`) reusable across all three
   typical-object families (`hooleyDelta`, `permCycleDelta`, `polyDivisorDelta`).
2. **Stochastic monotonicity** (`unitIntervalConcentration_mono`, `bernoulliWeight_mono_prob`)
   used for both permutations and finite-field polynomials.
3. **Hooley's divisor concentration function `hooleyDelta n`**:
   * `hooleyDelta_exp_tail`: `ℙ_{n ∈ [1, X]}(Δ(n) > e^t (1 + log log X)^(193/500)) ≤ C e^{-c t}`,
   * `hooleyDelta_tight`, `hooleyDelta_small_moments`, `hooleyDelta_log_expectation`.
4. **Conditional divisor lower bound**: parameterized explicitly by `FGKTheorem3Hyp`
   (never an axiom!), yielding `hooleyDelta_lower_of_FGKTheorem3` at exponent `3554943 / 10^7`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators Classical
open Finset Nat

/-! ## 1. Universal Tail-to-Tightness, Fractional-Moment, and Log-Expectation Bridge -/

/-- Tightness from a uniform exponential tail on a finite probability space. -/
theorem tight_of_exp_tail {α : Type*} {Ω : Finset α} {Z : α → ℕ} {L C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 ≤ t →
      ((Ω.filter fun ω => Real.exp t * L < (Z ω : ℝ)).card : ℝ) / (Ω.card : ℝ) ≤
        C * Real.exp (-c * t)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ((Ω.filter fun ω => K * L < (Z ω : ℝ)).card : ℝ) / (Ω.card : ℝ) ≤ ε := by
  intro ε hε
  let t : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨Real.exp t, Real.exp_pos t, ?_⟩
  have ht0 : 0 ≤ t := le_max_left _ _
  have h1 := htail t ht0
  have ht_ge : Real.log (C / ε) / c ≤ t := le_max_right _ _
  have hct : Real.log (C / ε) ≤ c * t := by
    have := (div_le_iff₀ hc).mp ht_ge; linarith
  have h2 : C * Real.exp (-c * t) ≤ ε := by
    calc C * Real.exp (-c * t)
        ≤ C * Real.exp (-Real.log (C / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      _ = C * (C / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
      _ = ε := by field_simp
  exact h1.trans h2

/-- Small fractional moments from a uniform exponential tail on a finite probability space. -/
theorem moment_le_of_exp_tail {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    {Z : α → ℕ} {L C c θ : ℝ}
    (hL : 0 < L) (hC : 0 < C) (_hc : 0 < c) (hθ0 : 0 < θ) (hθ : θ ≤ c / 2)
    (htail : ∀ t : ℝ, 0 ≤ t →
      ((Ω.filter fun ω => Real.exp t * L < (Z ω : ℝ)).card : ℝ) / (Ω.card : ℝ) ≤
        C * Real.exp (-c * t)) :
    (∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ θ) / (Ω.card : ℝ) ≤
      1 + C * Real.exp θ / (1 - Real.exp (-(c / 2))) := by
  have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  -- Partition `Ω` into `A0 := {Z ≤ L}` and shells `Am m := {e^m L < Z ≤ e^{m+1} L}`.
  let M : ℕ := Ω.sup (fun ω => ⌈Real.log ((Z ω : ℝ) / L)⌉₊)
  let A0 := Ω.filter (fun ω => (Z ω : ℝ) ≤ L)
  let Am : ℕ → Finset α := fun m =>
    Ω.filter (fun ω => Real.exp (m : ℝ) * L < (Z ω : ℝ) ∧ (Z ω : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) * L)
  have hcov : Ω ⊆ A0 ∪ (Finset.range M).biUnion Am := by
    intro ω hω
    by_cases hle : (Z ω : ℝ) ≤ L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hle⟩)
    · push Not at hle
      have hratio_gt1 : 1 < (Z ω : ℝ) / L := (one_lt_div hL).mpr hle
      have hlog_pos : 0 < Real.log ((Z ω : ℝ) / L) := Real.log_pos hratio_gt1
      let k := ⌈Real.log ((Z ω : ℝ) / L)⌉₊
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        intro hk0; have := Nat.le_ceil (Real.log ((Z ω : ℝ) / L))
        dsimp only [k] at hk0; rw [hk0, Nat.cast_zero] at this; linarith)
      have hk_leM : k ≤ M := Finset.le_sup (f := fun ω => ⌈Real.log ((Z ω : ℝ) / L)⌉₊) hω
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩)
      refine Finset.mem_filter.mpr ⟨hω, ?_, ?_⟩
      · have hlt : ((k - 1 : ℕ) : ℝ) < Real.log ((Z ω : ℝ) / L) := by
          have := (Nat.lt_ceil (a := Real.log ((Z ω : ℝ) / L)) (n := k - 1)).mp (by omega)
          exact this
        have h1 : Real.exp ((k - 1 : ℕ) : ℝ) < (Z ω : ℝ) / L := by
          calc Real.exp ((k - 1 : ℕ) : ℝ) < Real.exp (Real.log ((Z ω : ℝ) / L)) := Real.exp_lt_exp.mpr hlt
            _ = (Z ω : ℝ) / L := Real.exp_log (by linarith)
        exact (lt_div_iff₀ hL).mp h1
      · have hsucc : k - 1 + 1 = k := by omega
        rw [hsucc]
        have hle_k : Real.log ((Z ω : ℝ) / L) ≤ (k : ℝ) := Nat.le_ceil _
        have h1 : (Z ω : ℝ) / L ≤ Real.exp (k : ℝ) := by
          calc (Z ω : ℝ) / L = Real.exp (Real.log ((Z ω : ℝ) / L)) := (Real.exp_log (by linarith)).symm
            _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hle_k
        exact (div_le_iff₀ hL).mp h1
  have hnn : ∀ ω : α, 0 ≤ ((Z ω : ℝ) / L) ^ θ := fun ω => Real.rpow_nonneg (by positivity) _
  have hsum_A0 : ∑ ω ∈ A0, ((Z ω : ℝ) / L) ^ θ ≤ (Ω.card : ℝ) := by
    calc ∑ ω ∈ A0, ((Z ω : ℝ) / L) ^ θ
        ≤ ∑ _ω ∈ A0, (1 : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle1 : (Z ω : ℝ) / L ≤ 1 := (div_le_one hL).mpr (Finset.mem_filter.mp hω).2
          exact Real.rpow_le_one (by positivity) hle1 hθ0.le
      _ = (A0.card : ℝ) := by simp
      _ ≤ (Ω.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_Am : ∀ m : ℕ, ∑ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ ≤
      (Ω.card : ℝ) * C * Real.exp θ * (Real.exp (-(c / 2))) ^ m := by
    intro m
    have hcard_m : ((Am m).card : ℝ) ≤ (Ω.card : ℝ) * (C * Real.exp (-c * (m : ℝ))) := by
      have hsub : Am m ⊆ Ω.filter (fun ω => Real.exp (m : ℝ) * L < (Z ω : ℝ)) :=
        fun ω hω => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1⟩
      have h1 : ((Am m).card : ℝ) / (Ω.card : ℝ) ≤ C * Real.exp (-c * (m : ℝ)) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hΩpos.le).trans
          (htail (m : ℝ) (Nat.cast_nonneg m))
      have := (div_le_iff₀ hΩpos).mp h1; linarith
    have hpt : ∀ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ ≤ Real.exp (θ * ((m : ℝ) + 1)) := by
      intro ω hω
      have hhi : (Z ω : ℝ) / L ≤ Real.exp ((m : ℝ) + 1) := by
        have := (Finset.mem_filter.mp hω).2.2
        rw [Nat.cast_add, Nat.cast_one] at this
        exact (div_le_iff₀ hL).mpr this
      calc ((Z ω : ℝ) / L) ^ θ
          ≤ (Real.exp ((m : ℝ) + 1)) ^ θ := Real.rpow_le_rpow (by positivity) hhi hθ0.le
        _ = Real.exp (((m : ℝ) + 1) * θ) := (Real.exp_mul _ _).symm
        _ = Real.exp (θ * ((m : ℝ) + 1)) := by ring_nf
    calc ∑ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ
        ≤ ∑ _ω ∈ Am m, Real.exp (θ * ((m : ℝ) + 1)) := Finset.sum_le_sum hpt
      _ = ((Am m).card : ℝ) * Real.exp (θ * ((m : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Ω.card : ℝ) * (C * Real.exp (-c * (m : ℝ)))) * Real.exp (θ * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_m (Real.exp_pos _).le
      _ = (Ω.card : ℝ) * C * Real.exp θ * Real.exp ((θ - c) * (m : ℝ)) := by
          rw [show θ * ((m : ℝ) + 1) = θ + θ * (m : ℝ) by ring, Real.exp_add]
          rw [show (θ - c) * (m : ℝ) = -c * (m : ℝ) + θ * (m : ℝ) by ring, Real.exp_add]
          ring
      _ ≤ (Ω.card : ℝ) * C * Real.exp θ * Real.exp (-(c / 2) * (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ = (Ω.card : ℝ) * C * Real.exp θ * (Real.exp (-(c / 2))) ^ m := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hbi_le : ∑ ω ∈ (Finset.range M).biUnion Am, ((Z ω : ℝ) / L) ^ θ ≤
      ∑ m ∈ Finset.range M, ∑ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ := by
    clear hcov hsum_A0 hsum_Am
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert (by simp)]
      have hu : ∑ ω ∈ Am k ∪ (Finset.range k).biUnion Am, ((Z ω : ℝ) / L) ^ θ ≤
          (∑ ω ∈ Am k, ((Z ω : ℝ) / L) ^ θ) +
          ∑ ω ∈ (Finset.range k).biUnion Am, ((Z ω : ℝ) / L) ^ θ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := Am k ∩ (Finset.range k).biUnion Am) (fun ω _ => hnn ω)]
      linarith
  have hgeom : ∑ m ∈ Finset.range M, (Real.exp (-(c / 2))) ^ m ≤ 1 / (1 - Real.exp (-(c / 2))) := by
    have hr_lt1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1r_pos : 0 < 1 - Real.exp (-(c / 2)) := by linarith
    rw [geom_sum_eq (ne_of_lt hr_lt1), le_div_iff₀ h1r_pos]
    have heq : (Real.exp (-(c / 2)) ^ M - 1) / (Real.exp (-(c / 2)) - 1) * (1 - Real.exp (-(c / 2))) =
        1 - Real.exp (-(c / 2)) ^ M := by
      have hne : Real.exp (-(c / 2)) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; linarith [pow_nonneg (Real.exp_pos (-(c / 2))).le M]
  have htot : ∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ θ ≤
      (Ω.card : ℝ) * (1 + C * Real.exp θ / (1 - Real.exp (-(c / 2)))) := by
    have h1 : ∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ θ ≤
        (∑ ω ∈ A0, ((Z ω : ℝ) / L) ^ θ) + ∑ ω ∈ (Finset.range M).biUnion Am, ((Z ω : ℝ) / L) ^ θ := by
      calc ∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ θ
          ≤ ∑ ω ∈ A0 ∪ (Finset.range M).biUnion Am, ((Z ω : ℝ) / L) ^ θ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hnn ω
        _ ≤ _ := by
            rw [← Finset.sum_union_inter]
            linarith [Finset.sum_nonneg (s := A0 ∩ (Finset.range M).biUnion Am) (fun ω _ => hnn ω)]
    have h2 : ∑ m ∈ Finset.range M, ∑ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ ≤
        (Ω.card : ℝ) * C * Real.exp θ * (1 / (1 - Real.exp (-(c / 2)))) := by
      calc ∑ m ∈ Finset.range M, ∑ ω ∈ Am m, ((Z ω : ℝ) / L) ^ θ
          ≤ ∑ m ∈ Finset.range M, ((Ω.card : ℝ) * C * Real.exp θ * (Real.exp (-(c / 2))) ^ m) :=
            Finset.sum_le_sum fun m _ => hsum_Am m
        _ = (Ω.card : ℝ) * C * Real.exp θ * ∑ m ∈ Finset.range M, (Real.exp (-(c / 2))) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ (Ω.card : ℝ) * C * Real.exp θ * (1 / (1 - Real.exp (-(c / 2)))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
    have h3 : (Ω.card : ℝ) + (Ω.card : ℝ) * C * Real.exp θ * (1 / (1 - Real.exp (-(c / 2)))) =
        (Ω.card : ℝ) * (1 + C * Real.exp θ / (1 - Real.exp (-(c / 2)))) := by ring
    linarith
  exact (div_le_iff₀ hΩpos).mpr (by linarith)

/-- Log-expectation upper bound from a uniform exponential tail on a finite probability space. -/
theorem log_expectation_le_of_exp_tail {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    {Z : α → ℕ} {L C c : ℝ}
    (hZ1 : ∀ ω ∈ Ω, 1 ≤ Z ω) (hL : 0 < L) (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 ≤ t →
      ((Ω.filter fun ω => Real.exp t * L < (Z ω : ℝ)).card : ℝ) / (Ω.card : ℝ) ≤
        C * Real.exp (-c * t)) :
    (∑ ω ∈ Ω, Real.log (Z ω : ℝ)) / (Ω.card : ℝ) ≤
      Real.log L + (2 / c) * (1 + C * Real.exp (c / 2) / (1 - Real.exp (-(c / 2)))) := by
  have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have hθ0 : 0 < c / 2 := by linarith
  have hmom := moment_le_of_exp_tail hΩ hL hC hc hθ0 le_rfl htail
  have hlog_pt : ∀ ω ∈ Ω, Real.log (Z ω : ℝ) - Real.log L ≤ (2 / c) * ((Z ω : ℝ) / L) ^ (c / 2) := by
    intro ω hω
    have hZpos : (0 : ℝ) < (Z ω : ℝ) := by exact_mod_cast (by have := hZ1 ω hω; omega : 0 < Z ω)
    have hratio : 0 < (Z ω : ℝ) / L := div_pos hZpos hL
    rw [← Real.log_div hZpos.ne' hL.ne']
    have h1 : (c / 2) * Real.log ((Z ω : ℝ) / L) ≤ ((Z ω : ℝ) / L) ^ (c / 2) := by
      have := Real.add_one_le_exp ((c / 2) * Real.log ((Z ω : ℝ) / L))
      rw [mul_comm, ← Real.rpow_def_of_pos hratio] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c)
    have hlhs : (2 / c) * ((c / 2) * Real.log ((Z ω : ℝ) / L)) = Real.log ((Z ω : ℝ) / L) := by
      field_simp
    linarith
  have hsum : (∑ ω ∈ Ω, Real.log (Z ω : ℝ)) - (Ω.card : ℝ) * Real.log L ≤
      (2 / c) * ∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ (c / 2) := by
    calc (∑ ω ∈ Ω, Real.log (Z ω : ℝ)) - (Ω.card : ℝ) * Real.log L
        = ∑ ω ∈ Ω, (Real.log (Z ω : ℝ) - Real.log L) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Ω, ((2 / c) * ((Z ω : ℝ) / L) ^ (c / 2)) := Finset.sum_le_sum hlog_pt
      _ = (2 / c) * ∑ ω ∈ Ω, ((Z ω : ℝ) / L) ^ (c / 2) := (Finset.mul_sum _ _ _).symm
  have hdiv := div_le_div_of_nonneg_right hsum hΩpos.le
  rw [sub_div, mul_div_cancel_left₀ _ hΩpos.ne', mul_div_assoc] at hdiv
  have h2 := mul_le_mul_of_nonneg_left hmom (by positivity : (0 : ℝ) ≤ 2 / c)
  linarith

/-! ## 2. Monotonicity of `unitIntervalConcentration` and `bernoulliWeight` -/

/-- `unitIntervalConcentration M S` is monotone increasing in the atom subset `S`. -/
lemma unitIntervalConcentration_mono (M : AtomModel) {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    unitIntervalConcentration M S₁ ≤ unitIntervalConcentration M S₂ := by
  unfold unitIntervalConcentration
  refine Finset.sup_mono ?_
  intro Y hY
  have ⟨hYp, hYn⟩ := Finset.mem_filter.mp hY
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hYp).trans (Finset.powerset_mono.mpr h)), hYn⟩

/-- Stochastic dominance of independent Bernoulli product weights:
if `0 ≤ p a ≤ q a ≤ 1` for all `a ∈ U` and `P` is upward-closed (`S₁ ⊆ S₂ → P S₁ → P S₂`),
then `ℙ_p(P) ≤ ℙ_q(P)`. -/
theorem bernoulliWeight_mono_prob {p q : ℕ → ℝ} {U : Finset ℕ}
    (hp0 : ∀ a ∈ U, 0 ≤ p a) (hpq : ∀ a ∈ U, p a ≤ q a) (hq1 : ∀ a ∈ U, q a ≤ 1)
    {P : Finset ℕ → Prop} [DecidablePred P]
    (hmono : ∀ S₁ S₂, S₁ ⊆ S₂ → P S₁ → P S₂) :
    ∑ S ∈ U.powerset.filter P, bernoulliWeight p U S ≤
      ∑ S ∈ U.powerset.filter P, bernoulliWeight q U S := by
  induction U using Finset.induction_on generalizing P with
  | empty => simp [bernoulliWeight]
  | insert a U ha ih =>
    have hp0' : ∀ x ∈ U, 0 ≤ p x := fun x hx => hp0 x (Finset.mem_insert_of_mem hx)
    have hpq' : ∀ x ∈ U, p x ≤ q x := fun x hx => hpq x (Finset.mem_insert_of_mem hx)
    have hq1' : ∀ x ∈ U, q x ≤ 1 := fun x hx => hq1 x (Finset.mem_insert_of_mem hx)
    have hpa0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a U)
    have hpaq : p a ≤ q a := hpq a (Finset.mem_insert_self a U)
    have hqa1 : q a ≤ 1 := hq1 a (Finset.mem_insert_self a U)
    have hsplit : ∀ (r : ℕ → ℝ),
        ∑ S ∈ (insert a U).powerset.filter P, bernoulliWeight r (insert a U) S =
        (1 - r a) * (∑ S ∈ U.powerset.filter P, bernoulliWeight r U S) +
        r a * (∑ S ∈ U.powerset.filter (fun S => P (insert a S)), bernoulliWeight r U S) := by
      intro r
      rw [Finset.powerset_insert, Finset.filter_union]
      have hdisj : Disjoint (U.powerset.filter P) ((U.powerset.image (insert a)).filter P) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
        exact ha (hSU (Finset.mem_insert_self a T))
      rw [Finset.sum_union hdisj]
      have hleft : ∑ S ∈ U.powerset.filter P, bernoulliWeight r (insert a U) S =
          (1 - r a) * ∑ S ∈ U.powerset.filter P, bernoulliWeight r U S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 h)
        unfold bernoulliWeight
        rw [Finset.prod_insert ha, if_neg haS]
      have hright : ∑ S ∈ (U.powerset.image (insert a)).filter P, bernoulliWeight r (insert a U) S =
          r a * ∑ S ∈ U.powerset.filter (fun S => P (insert a S)), bernoulliWeight r U S := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.erase a) ?_ ?_ ?_ ?_
        · intro S hS
          have ⟨hSim, hPS⟩ := Finset.mem_filter.mp hS
          obtain ⟨T, hTp, rfl⟩ := Finset.mem_image.mp hSim
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hTp h)
          rw [Finset.erase_insert haT]
          exact Finset.mem_filter.mpr ⟨hTp, hPS⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1
          obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1
          have ha1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          rw [Finset.erase_insert ha1, Finset.erase_insert ha2] at heq
          rw [heq]
        · intro T hT
          have ⟨hTp, hPT⟩ := Finset.mem_filter.mp hT
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hTp h)
          exact ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T, hTp, rfl⟩, hPT⟩,
            Finset.erase_insert haT⟩
        · intro S hS
          obtain ⟨T, hTp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hTp h)
          rw [Finset.erase_insert haT]
          unfold bernoulliWeight
          rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a T)]
          congr 1
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          simp [Finset.mem_insert, hxa]
      rw [hleft, hright]
    rw [hsplit p, hsplit q]
    have hIH1 := ih hp0' hpq' hq1' hmono
    have hmono_ins : ∀ S₁ S₂, S₁ ⊆ S₂ → P (insert a S₁) → P (insert a S₂) :=
      fun S₁ S₂ hsub h1 => hmono _ _ (Finset.insert_subset_insert a hsub) h1
    have hIH2 := ih hp0' hpq' hq1' hmono_ins
    have hsub_P : U.powerset.filter P ⊆ U.powerset.filter (fun S => P (insert a S)) :=
      fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
        hmono S (insert a S) (Finset.subset_insert a S) (Finset.mem_filter.mp hS).2⟩
    have hbw_nn : ∀ S, 0 ≤ bernoulliWeight q U S := fun S =>
      Finset.prod_nonneg fun x hx => by
        split_ifs
        · linarith [hp0' x hx, hpq' x hx]
        · linarith [hq1' x hx]
    have hA_le_B : ∑ S ∈ U.powerset.filter P, bernoulliWeight q U S ≤
        ∑ S ∈ U.powerset.filter (fun S => P (insert a S)), bernoulliWeight q U S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun S _ _ => hbw_nn S
    nlinarith

/-! ## 3. Hooley's Divisor Concentration Function `hooleyDelta` -/

/-- Hooley's divisor concentration function `Δ(n) = max_{d₀ | n} #{d | n : d₀ ≤ d ≤ e · d₀}`
(equivalently `sup_{u ∈ ℝ} #{d | n : u < log d ≤ u + 1}`). -/
noncomputable def hooleyDelta (n : ℕ) : ℕ :=
  n.divisors.sup fun d₀ =>
    (n.divisors.filter fun d : ℕ => d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (d₀ : ℝ)).card

lemma hooleyDelta_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hooleyDelta n := by
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hge := Finset.le_sup (f := fun d₀ =>
    (n.divisors.filter fun d : ℕ => d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (d₀ : ℝ)).card) h1mem
  have h1in : 1 ∈ n.divisors.filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (1 : ℝ)) := by
    refine Finset.mem_filter.mpr ⟨h1mem, le_rfl, ?_⟩
    simp only [Nat.cast_one, mul_one]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcard1 : 1 ≤ (n.divisors.filter fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (1 : ℝ)).card :=
    Finset.card_pos.mpr ⟨1, h1in⟩
  rw [Nat.cast_one] at hge; exact hcard1.trans hge

/-- Every unit-length logarithmic interval `(u, u + 1]` contains at most `hooleyDelta n` divisors of `n`. -/
lemma card_divisors_log_interval_le_hooleyDelta {n : ℕ} (u : ℝ) :
    (n.divisors.filter fun d : ℕ => u < Real.log (d : ℝ) ∧ Real.log (d : ℝ) ≤ u + 1).card ≤
      hooleyDelta n := by
  set D := n.divisors.filter fun d : ℕ => u < Real.log (d : ℝ) ∧ Real.log (d : ℝ) ≤ u + 1
  by_cases hne : D.Nonempty
  · let d₀ := D.min' hne
    have hd₀_D : d₀ ∈ D := Finset.min'_mem D hne
    have hd₀_div : d₀ ∈ n.divisors := (Finset.mem_filter.mp hd₀_D).1
    have hd₀_u : u < Real.log (d₀ : ℝ) := (Finset.mem_filter.mp hd₀_D).2.1
    have hsub : D ⊆ n.divisors.filter (fun d : ℕ => d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (d₀ : ℝ)) := by
      intro d hd
      have ⟨hd_div, _, hd_hi⟩ := Finset.mem_filter.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd_div
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd₀_div
      refine Finset.mem_filter.mpr ⟨hd_div, Finset.min'_le D d hd, ?_⟩
      have hlog_le : Real.log (d : ℝ) ≤ 1 + Real.log (d₀ : ℝ) := by linarith
      calc (d : ℝ) = Real.exp (Real.log (d : ℝ)) := (Real.exp_log hd_pos).symm
        _ ≤ Real.exp (1 + Real.log (d₀ : ℝ)) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp 1 * (d₀ : ℝ) := by rw [Real.exp_add, Real.exp_log hd₀_pos]
    exact (Finset.card_le_card hsub).trans
      (Finset.le_sup (f := fun d₀ =>
        (n.divisors.filter fun d : ℕ => d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (d₀ : ℝ)).card) hd₀_div)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Elementary fourth-root divisor bound: `d(n) ≤ 4^16 * n^(1/4)` for all `n ≥ 1`. -/
private lemma card_divisors_le_rpow_quarter {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ (4 : ℝ) ^ 16 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ≤ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ e := by
    intro e
    have h4 : (e + 1) ^ 4 ≤ 256 * 2 ^ e := by
      induction e with
      | zero => norm_num
      | succ k ih =>
        by_cases hk : k ≤ 4
        · interval_cases k <;> norm_num
        · have hk5 : 5 ≤ k := by omega
          have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
            have hsq : 25 ≤ k ^ 2 := by nlinarith
            have hq : 25 * k ^ 2 ≤ k ^ 4 := by nlinarith
            nlinarith
          calc (k + 1 + 1) ^ 4 = (k + 2) ^ 4 := by ring
            _ ≤ 2 * (k + 1) ^ 4 := hstep
            _ ≤ 2 * (256 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
            _ = 256 * 2 ^ (k + 1) := by ring
    have h4R : ((e + 1 : ℕ) : ℝ) ^ 4 ≤ (4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ e) ^ 4 := by
      have hpow : (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ e) ^ 4 = (2 : ℝ) ^ e := by
        rw [← pow_mul, mul_comm e 4, pow_mul]
        have h24 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h24]
      rw [mul_pow, hpow]
      have : ((e + 1 : ℕ) : ℝ) ^ 4 ≤ 256 * (2 : ℝ) ^ e := by exact_mod_cast h4
      linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
    by_contra hlt; push Not at hlt
    have ha0 : (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by positivity
    have hb0 : 0 ≤ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ e := by positivity
    have hsq : (4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ e) ^ 2 < ((e + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2 : ∀ (p e : ℕ), 16 ≤ p → ((e + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ e := by
    intro p e hp
    have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [← h16]
      exact Real.rpow_le_rpow (by norm_num) hp16 (by norm_num)
    have he2 : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he2
      _ ≤ ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
  rw [Nat.card_divisors (by omega : n ≠ 0), Nat.cast_prod]
  have hfact : (n : ℝ) ^ ((1 : ℝ) / 4) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)]
    simp only [Finsupp.prod, Nat.support_factorization]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  rw [hfact]
  have hsplit : ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ n.primeFactors, ((if p < 16 then (4 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ (n.factorization p)) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
    split_ifs with hlt
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h2p : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
      calc ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ 4 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (n.factorization p) := h1 (n.factorization p)
        _ ≤ 4 * ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2p _) (by norm_num)
    · rw [one_mul]; exact h2 p (n.factorization p) (by omega)
  rw [Finset.prod_mul_distrib] at hsplit
  have h4prod : ∏ p ∈ n.primeFactors, (if p < 16 then (4 : ℝ) else 1) ≤ (4 : ℝ) ^ 16 := by
    rw [← Finset.prod_filter]
    have hsub : n.primeFactors.filter (· < 16) ⊆ Finset.range 16 :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    calc ∏ _p ∈ n.primeFactors.filter (· < 16), (4 : ℝ)
        = (4 : ℝ) ^ (n.primeFactors.filter (· < 16)).card := by rw [Finset.prod_const]
      _ ≤ (4 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsub).trans (by simp))
  exact hsplit.trans (mul_le_mul_of_nonneg_right h4prod (Finset.prod_nonneg fun _ _ => by positivity))

/-- Deterministic factorization bound for Hooley's `Δ(n)`:
splitting `n = (∏_{p ∈ S} p) * n_rem` where `S = (smoothPart y n).primeFactors.filter (3 ≤ ·)`,
we have `hooleyDelta n ≤ n_rem.divisors.card * unitIntervalConcentration primeAtomModel S`. -/
lemma hooleyDelta_le_mul_concentration {n y : ℕ} (hn : 1 ≤ n) :
    let m := smoothPart y n
    let S := m.primeFactors.filter (3 ≤ ·)
    let n_rem := n / (∏ p ∈ S, p)
    hooleyDelta n ≤ n_rem.divisors.card * unitIntervalConcentration primeAtomModel S := by
  intro m S n_rem
  have hrad_dvd : (∏ p ∈ S, p) ∣ n := by
    have h1 : (∏ p ∈ S, p) ∣ m := by
      have hm_ne : m ≠ 0 := (smoothPart_pos y n).ne'
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_ne]
      refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hp_pos : 1 ≤ m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      exact dvd_pow_self p (by omega)
    exact h1.trans (smoothPart_dvd y n)
  have hrad_mul : (∏ p ∈ S, p) * n_rem = n := Nat.mul_div_cancel' hrad_dvd
  have hnrem_pos : 1 ≤ n_rem :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hrad_dvd)
      (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  unfold hooleyDelta
  refine Finset.sup_le fun d₀ hd₀ => ?_
  set D := n.divisors.filter (fun d : ℕ => d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp 1 * (d₀ : ℝ))
  let Aof : ℕ → Finset ℕ := fun d => S.filter (· ∣ d)
  let qof : ℕ → ℕ := fun d => d / (∏ p ∈ Aof d, p)
  have hprod_dvd_d : ∀ d ∈ D, (∏ p ∈ Aof d, p) ∣ d := by
    intro d _
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ d) → (∏ p ∈ T, p) ∣ d := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert r U hr ih =>
        rw [Finset.prod_insert hr]
        have hr_p := (hT r (Finset.mem_insert_self r U)).1
        have hr_d := (hT r (Finset.mem_insert_self r U)).2
        have hU_d := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
        have hcop : r.Coprime (∏ x ∈ U, x) := Nat.Coprime.prod_right fun x hx =>
          (Nat.coprime_primes hr_p (hT x (Finset.mem_insert_of_mem hx)).1).mpr (fun h => hr (h ▸ hx))
        exact hcop.mul_dvd_of_dvd_of_dvd hr_d hU_d
    exact hgen (Aof d) fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
       (Finset.mem_filter.mp hp).2⟩
  have hq_mem : ∀ d ∈ D, qof d ∈ n_rem.divisors := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hmul_d : (∏ p ∈ Aof d, p) * qof d = d := Nat.mul_div_cancel' (hprod_dvd_d d hd)
    have hq_pos : 0 < qof d := by
      by_contra h0; have : qof d = 0 := by omega
      rw [this, mul_zero] at hmul_d; omega
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    rw [← Nat.factorization_le_iff_dvd hq_pos.ne' (by omega)]
    intro p
    by_cases hp : p.Prime
    · have hfac_n : n.factorization p = (∏ r ∈ S, r).factorization p + n_rem.factorization p := by
        conv_lhs => rw [← hrad_mul]
        rw [Nat.factorization_mul (Finset.prod_pos fun r hr =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne' (by omega)]
        rfl
      have hfac_d : d.factorization p = (∏ r ∈ Aof d, r).factorization p + (qof d).factorization p := by
        conv_lhs => rw [← hmul_d]
        rw [Nat.factorization_mul (Finset.prod_pos fun r hr =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).pos).ne' hq_pos.ne']
        rfl
      have hfac_prod : ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime) →
          (∏ r ∈ T, r).factorization p = if p ∈ T then 1 else 0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert r T hr ih =>
          rw [Finset.prod_insert hr, Nat.factorization_mul (hT r (Finset.mem_insert_self r T)).ne_zero
            (Finset.prod_pos fun x hx => (hT x (Finset.mem_insert_of_mem hx)).pos).ne']
          simp only [Finsupp.add_apply, ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
          have hrp : r.Prime := hT r (Finset.mem_insert_self r T)
          by_cases hpr : p = r
          · subst hpr; rw [if_neg hr, if_pos (Finset.mem_insert_self _ _), hrp.factorization_self]
          · have hndvd : ¬ p ∣ r := by rw [Nat.prime_dvd_prime_iff_eq hp hrp]; exact hpr
            have h0 : r.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
            rw [h0, zero_add]
            by_cases hpT : p ∈ T <;> simp [hpr, hpT]
      have hSprime : ∀ r ∈ S, r.Prime := fun r hr =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hAprime : ∀ r ∈ Aof d, r.Prime := fun r hr => hSprime r (Finset.mem_filter.mp hr).1
      rw [hfac_prod S hSprime] at hfac_n
      rw [hfac_prod (Aof d) hAprime] at hfac_d
      have hd_le_n : d.factorization p ≤ n.factorization p :=
        (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd p
      by_cases hpS : p ∈ S
      · by_cases hpd : p ∣ d
        · have hpA : p ∈ Aof d := Finset.mem_filter.mpr ⟨hpS, hpd⟩
          rw [if_pos hpS] at hfac_n; rw [if_pos hpA] at hfac_d; omega
        · have hd0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
          have hpA : p ∉ Aof d := fun h => hpd (Finset.mem_filter.mp h).2
          rw [if_neg hpA] at hfac_d; omega
      · have hpA : p ∉ Aof d := fun h => hpS (Finset.mem_filter.mp h).1
        rw [if_neg hpS] at hfac_n; rw [if_neg hpA] at hfac_d; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  -- Fiberwise sum over `q ∈ n_rem.divisors`
  rw [Finset.card_eq_sum_card_fiberwise (f := qof) (t := n_rem.divisors) hq_mem]
  calc ∑ q ∈ n_rem.divisors, (D.filter fun d => qof d = q).card
      ≤ ∑ _q ∈ n_rem.divisors, unitIntervalConcentration primeAtomModel S := by
        refine Finset.sum_le_sum fun q hq => ?_
        set Fq := D.filter (fun d => qof d = q)
        have hinj : Set.InjOn Aof ↑Fq := by
          intro d₁ hd₁ d₂ hd₂ heq
          have ⟨h1D, h1q⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)
          have ⟨h2D, h2q⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)
          have hm1 : (∏ p ∈ Aof d₁, p) * q = d₁ := h1q ▸ Nat.mul_div_cancel' (hprod_dvd_d d₁ h1D)
          have hm2 : (∏ p ∈ Aof d₂, p) * q = d₂ := h2q ▸ Nat.mul_div_cancel' (hprod_dvd_d d₂ h2D)
          rw [← hm1, ← hm2, heq]
        rw [← Finset.card_image_of_injOn hinj]
        unfold unitIntervalConcentration
        refine Finset.le_sup (f := Finset.card) ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro A hA
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hA
          exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        · intro A₁ hA₁ A₂ hA₂
          obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hA₁
          obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hA₂
          have ⟨h1D, h1q⟩ := Finset.mem_filter.mp hd₁
          have ⟨h2D, h2q⟩ := Finset.mem_filter.mp hd₂
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hq
          have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd₀
          have hsum_log : ∀ d ∈ D, qof d = q →
              (∑ p ∈ Aof d, primeAtomModel.weight p) = Real.log (d : ℝ) - Real.log (q : ℝ) := by
            intro d hdD hdq
            have hmul : (∏ p ∈ Aof d, p) * q = d := hdq ▸ Nat.mul_div_cancel' (hprod_dvd_d d hdD)
            have hprod_pos : (0 : ℝ) < ((∏ p ∈ Aof d, p : ℕ) : ℝ) := by
              exact_mod_cast Finset.prod_pos fun p hp =>
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).pos
            have h1 : Real.log (d : ℝ) = Real.log ((∏ p ∈ Aof d, p : ℕ) : ℝ) + Real.log (q : ℝ) := by
              conv_lhs => rw [← hmul]
              rw [Nat.cast_mul, Real.log_mul hprod_pos.ne' hq_pos.ne']
            have h2 : Real.log ((∏ p ∈ Aof d, p : ℕ) : ℝ) = ∑ p ∈ Aof d, Real.log (p : ℝ) := by
              rw [Nat.cast_prod, Real.log_prod fun p hp =>
                Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).ne_zero]
            dsimp only [primeAtomModel]; linarith
          rw [hsum_log d₁ h1D h1q, hsum_log d₂ h2D h2q, sub_sub_sub_cancel_right]
          have hlog_bounds : ∀ d ∈ D, Real.log (d₀ : ℝ) ≤ Real.log (d : ℝ) ∧
              Real.log (d : ℝ) ≤ Real.log (d₀ : ℝ) + 1 := by
            intro d hdD
            have ⟨hd_div, hlo, hhi⟩ := Finset.mem_filter.mp hdD
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd_div
            refine ⟨Real.log_le_log hd₀_pos (by exact_mod_cast hlo), ?_⟩
            calc Real.log (d : ℝ) ≤ Real.log (Real.exp 1 * (d₀ : ℝ)) := Real.log_le_log hd_pos hhi
              _ = Real.log (d₀ : ℝ) + 1 := by rw [Real.log_mul (Real.exp_pos 1).ne' hd₀_pos.ne', Real.log_exp]; ring
          have hb1 := hlog_bounds d₁ h1D
          have hb2 := hlog_bounds d₂ h2D
          rw [abs_le]; constructor <;> linarith
    _ = n_rem.divisors.card * unitIntervalConcentration primeAtomModel S := by
        rw [Finset.sum_const, smul_eq_mul]

/-! ## 4. Finite Geometric Euler Product Bounds for Smooth Integers -/

/-- Elementary finite geometric weighted sum: for `0 ≤ x < 1`, `(1 - x)^2 * ∑_{e < E} (e + 1) x^e ≤ 1`. -/
private lemma one_sub_sq_mul_sum_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (E : ℕ) :
    (1 - x) ^ 2 * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ 1 := by
  have hexact : ∀ n : ℕ, (1 - x) * ∑ e ∈ Finset.range n, ((e + 1 : ℕ) : ℝ) * x ^ e =
      (∑ e ∈ Finset.range n, x ^ e) - (n : ℝ) * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ihm]
      push_cast; rw [pow_succ]; ring
  have h1 : (1 - x) * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤
      ∑ e ∈ Finset.range E, x ^ e := by
    rw [hexact E]
    have hnn : 0 ≤ (E : ℝ) * x ^ E := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)
    linarith
  have h2 : (1 - x) * ∑ e ∈ Finset.range E, x ^ e ≤ 1 := by
    rw [geom_sum_eq (ne_of_lt hx1)]
    have heq : (1 - x) * ((x ^ E - 1) / (x - 1)) = 1 - x ^ E := by
      have hne : x - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; linarith [pow_nonneg hx0 E]
  calc (1 - x) ^ 2 * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e
      = (1 - x) * ((1 - x) * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e) := by ring
    _ ≤ (1 - x) * ∑ e ∈ Finset.range E, x ^ e := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 1 := h2

/-- Finite Euler product bound on the first moment of `d(m / rad_odd(m))` under the geometric
distribution `1/m * ∏_{p ≤ y} (1 - 1/p)` over `y`-smooth integers `m ∈ [1, X]`. -/
private lemma sum_smooth_excess_div_le (X y : ℕ) (hy : 2 ≤ y) :
    let SmoothSet := (Finset.Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)
    ∑ m ∈ SmoothSet,
        (((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) *
          ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) ≤
      2 * Real.exp 2 := by
  intro SmoothSet
  let E : ℕ := Nat.log 2 X + 2
  let g : ℕ → ℕ → ℝ := fun p e =>
    (if p = 2 then ((e + 1 : ℕ) : ℝ) else ((max 1 e : ℕ) : ℝ)) * ((1 : ℝ) / (p : ℝ)) ^ e
  have hm_prod : ∀ m ∈ SmoothSet,
      (((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) * ((1 : ℝ) / (m : ℝ))) =
        ∏ p ∈ primesLE y, g p (m.factorization p) := by
    intro m hm
    have ⟨hmI, hsm⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    set S := m.primeFactors.filter (3 ≤ ·)
    have hrad_dvd : (∏ p ∈ S, p) ∣ m := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)]
      refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hp_pos : 1 ≤ m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      exact dvd_pow_self p (by omega)
    have hrad_mul : (∏ p ∈ S, p) * (m / ∏ p ∈ S, p) = m := Nat.mul_div_cancel' hrad_dvd
    have hm_ex_pos : 1 ≤ m / ∏ p ∈ S, p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hrad_dvd)
        (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
    have hsub_py : m.primeFactors ⊆ primesLE y := fun p hp => by
      have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact mem_primesLE.mpr ⟨hsm p hpp hpd, hpp⟩
    have hm_ex_fac : ∀ p ∈ primesLE y,
        (m / ∏ r ∈ S, r).factorization p + 1 =
          if p = 2 then m.factorization p + 1 else max 1 (m.factorization p) := by
      intro p hp
      have hpp : p.Prime := (mem_primesLE.mp hp).2
      have hfac_m : m.factorization p = (∏ r ∈ S, r).factorization p + (m / ∏ r ∈ S, r).factorization p := by
        conv_lhs => rw [← hrad_mul]
        rw [Nat.factorization_mul (Finset.prod_pos fun r hr =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos).ne' (by omega)]
        rfl
      have hfac_rad : (∏ r ∈ S, r).factorization p = if p ∈ S then 1 else 0 := by
        have hgen : ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime) → (∏ r ∈ T, r).factorization p = if p ∈ T then 1 else 0 := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert r U hr ih =>
            have hrp : r.Prime := hT r (Finset.mem_insert_self r U)
            rw [Finset.prod_insert hr, Nat.factorization_mul hrp.ne_zero
              (Finset.prod_pos fun x hx => (hT x (Finset.mem_insert_of_mem hx)).pos).ne']
            simp only [Finsupp.add_apply, ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
            by_cases hpr : p = r
            · subst hpr; rw [hrp.factorization_self, if_neg hr, if_pos (Finset.mem_insert_self _ _)]
            · have hndvd : ¬ p ∣ r := by rw [Nat.prime_dvd_prime_iff_eq hpp hrp]; exact hpr
              rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
              by_cases hpU : p ∈ U <;> simp [hpr, hpU]
        exact hgen S fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      rw [hfac_rad] at hfac_m
      by_cases hp2 : p = 2
      · have hpnotS : p ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
        rw [if_neg hpnotS] at hfac_m; rw [if_pos hp2]; omega
      · rw [if_neg hp2]
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        by_cases hpm : p ∈ m.primeFactors
        · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpm, hp3⟩
          have hpos : 1 ≤ m.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpm))
          rw [if_pos hpS] at hfac_m; omega
        · have hpnotS : p ∉ S := fun h => hpm (Finset.mem_filter.mp h).1
          have hz : m.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpm)
          rw [if_neg hpnotS] at hfac_m; omega
    have hdiv_eq : ((m / ∏ r ∈ S, r).divisors.card : ℝ) =
        ∏ p ∈ primesLE y, (if p = 2 then ((m.factorization p + 1 : ℕ) : ℝ)
          else ((max 1 (m.factorization p) : ℕ) : ℝ)) := by
      have hsub_ex : (m / ∏ r ∈ S, r).primeFactors ⊆ primesLE y := fun p hp => by
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact mem_primesLE.mpr ⟨hsm p hpp (hpd.trans (Nat.div_dvd_of_dvd hrad_dvd)), hpp⟩
      have hnat : (m / ∏ r ∈ S, r).divisors.card =
          ∏ p ∈ primesLE y, ((m / ∏ r ∈ S, r).factorization p + 1) := by
        rw [Nat.card_divisors (by omega)]
        exact Finset.prod_subset hsub_ex fun p _ hpnot => by
          have hz : (m / ∏ r ∈ S, r).factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
          simp [hz]
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have h := hm_ex_fac p hp
      split_ifs at h ⊢ <;> exact_mod_cast h
    have hinv_eq : ((1 : ℝ) / (m : ℝ)) = ∏ p ∈ primesLE y, ((1 : ℝ) / (p : ℝ)) ^ (m.factorization p) := by
      have hm_eq : m = ∏ p ∈ primesLE y, p ^ (m.factorization p) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)]
        simp only [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_subset hsub_py fun p _ hpnot => by
          have hz : m.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
          simp [hz]
      conv_lhs => rw [hm_eq]
      simp only [Nat.cast_prod, Nat.cast_pow, one_div, Finset.prod_inv_distrib, inv_pow]
    rw [hdiv_eq, hinv_eq, ← Finset.prod_mul_distrib]
  -- Map `SmoothSet` injectively into `primesLE y → Fin E` via `m ↦ (fun p => ⟨m.factorization p, ...⟩)`.
  have hfac_lt : ∀ m ∈ SmoothSet, ∀ p : primesLE y, m.factorization p.1 < E := by
    intro m hm p
    have ⟨hmI, _⟩ := Finset.mem_filter.mp hm
    have hmX : m ≤ X := (Finset.mem_Icc.mp hmI).2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hp2 : 2 ≤ p.1 := (mem_primesLE.mp p.2).2.two_le
    have hpow : 2 ^ (m.factorization p.1) ≤ X := by
      calc 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) := Nat.pow_le_pow_left hp2 _
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
        _ ≤ X := hmX
    have hlt : m.factorization p.1 < Nat.log 2 X + 1 :=
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow)
    omega
  let enc : ↥SmoothSet → (↥(primesLE y) → Fin E) := fun m p => ⟨m.1.factorization p.1, hfac_lt m.1 m.2 p⟩
  have henc_inj : Function.Injective enc := by
    intro m₁ m₂ heq
    apply Subtype.ext
    have h1 := (Finset.mem_filter.mp m₁.2)
    have h2 := (Finset.mem_filter.mp m₂.2)
    have hm1 : 1 ≤ m₁.1 := (Finset.mem_Icc.mp h1.1).1
    have hm2 : 1 ≤ m₂.1 := (Finset.mem_Icc.mp h2.1).1
    apply Nat.factorization_inj (by omega : m₁.1 ≠ 0) (by omega : m₂.1 ≠ 0)
    ext p
    by_cases hp : p ∈ primesLE y
    · exact congrArg Fin.val (congrFun heq ⟨p, hp⟩)
    · have hz1 : m₁.1.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ m₁.1.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact hp (mem_primesLE.mpr ⟨h1.2 p hpp hpd, hpp⟩)
      have hz2 : m₂.1.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ m₂.1.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact hp (mem_primesLE.mpr ⟨h2.2 p hpp hpd, hpp⟩)
      rw [hz1, hz2]
  have hsum_le_box :
      ∑ m ∈ SmoothSet,
        (((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) *
          ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) ≤
      ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e) := by
    rw [← Finset.sum_attach SmoothSet]
    have hrew : ∑ m ∈ SmoothSet.attach,
        (((m.1 / ∏ p ∈ m.1.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) *
          ((1 : ℝ) / (m.1 : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) =
        ∑ f ∈ SmoothSet.attach.image enc,
          ∏ p : primesLE y, (1 - (1 : ℝ) / (p.1 : ℝ)) * g p.1 (f p).1 := by
      rw [Finset.sum_image (fun x _ y _ h => henc_inj h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hm_prod m.1 m.2, mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (primesLE y)]
    rw [hrew]
    have hbox_eq : ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e) =
        ∑ f : (↥(primesLE y) → Fin E),
          ∏ p : primesLE y, (1 - (1 : ℝ) / (p.1 : ℝ)) * g p.1 (f p).1 := by
      rw [← Finset.prod_coe_sort (primesLE y)]
      have h1 : ∀ p : primesLE y,
          (1 - (1 : ℝ) / (p.1 : ℝ)) * ∑ e ∈ Finset.range E, g p.1 e =
            ∑ e : Fin E, (1 - (1 : ℝ) / (p.1 : ℝ)) * g p.1 e.1 := by
        intro p; rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      simp_rw [h1]
      exact Fintype.prod_sum (fun (p : ↥(primesLE y)) (e : Fin E) => (1 - (1 : ℝ) / (p.1 : ℝ)) * g p.1 e.1)
    rw [hbox_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => ?_
    refine Finset.prod_nonneg fun p _ => mul_nonneg ?_ ?_
    · have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (mem_primesLE.mp p.2).2.two_le
      have : (1 : ℝ) / (p.1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    · dsimp only [g]; split_ifs <;> positivity
  -- Bound each prime factor in the product!
  have hfac_bound : ∀ p ∈ primesLE y,
      (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e ≤
        if p = 2 then (2 : ℝ) else Real.exp (2 * ((1 : ℝ) / (p : ℝ)) ^ 2) := by
    intro p hp
    have hpp : p.Prime := (mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    set x : ℝ := (1 : ℝ) / (p : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx_le_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hx1 : x < 1 := by linarith
    have hgeom := one_sub_sq_mul_sum_succ_mul_pow_le hx0 hx1 E
    by_cases hp_eq2 : p = 2
    · rw [if_pos hp_eq2]
      have hx2 : x = 1 / 2 := by simp [x, hp_eq2]
      have hg2 : ∑ e ∈ Finset.range E, g p e = ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e :=
        Finset.sum_congr rfl fun e _ => by simp [g, hp_eq2, x]
      rw [hg2]
      have h1 : (1 - x) ^ 2 * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ 1 := hgeom
      rw [hx2] at h1 ⊢; linarith
    · rw [if_neg hp_eq2]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have : 3 ≤ p := by have := hpp.two_le; omega
        exact_mod_cast this
      have hx_le_third : x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
      have hsum_le : ∑ e ∈ Finset.range E, g p e ≤ 1 + x + 2 * x ^ 2 / (1 - x) ^ 2 := by
        have hg_eq : ∑ e ∈ Finset.range E, g p e =
            ∑ e ∈ Finset.range E, ((max 1 e : ℕ) : ℝ) * x ^ e :=
          Finset.sum_congr rfl fun e _ => by simp [g, hp_eq2, x]
        rw [hg_eq]
        -- Since `E = Nat.log 2 X + 2 ≥ 2`, split off `e = 0` and `e = 1`!
        have hE2 : 2 ≤ E := by omega
        have hsplit2 : ∑ e ∈ Finset.range E, ((max 1 e : ℕ) : ℝ) * x ^ e =
            1 + x + ∑ j ∈ Finset.range (E - 2), ((j + 2 : ℕ) : ℝ) * x ^ (j + 2) := by
          have hEeq : E = (E - 2) + 2 := by omega
          conv_lhs => rw [hEeq]
          rw [add_comm (E - 2) 2, Finset.sum_range_add]
          simp [Finset.sum_range_succ]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1le : (1 : ℝ) ≤ 2 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
          rw [max_eq_right h1le, add_comm 2 j]; ring
        rw [hsplit2]
        have htail_le : ∑ j ∈ Finset.range (E - 2), ((j + 2 : ℕ) : ℝ) * x ^ (j + 2) ≤
            2 * x ^ 2 / (1 - x) ^ 2 := by
          have hterm : ∀ j ∈ Finset.range (E - 2),
              ((j + 2 : ℕ) : ℝ) * x ^ (j + 2) ≤ 2 * x ^ 2 * (((j + 1 : ℕ) : ℝ) * x ^ j) := by
            intro j _
            rw [pow_add]
            have : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith [mul_nonneg (sq_nonneg x) (pow_nonneg hx0 j)]
          have h1 := (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])
          have h2 := one_sub_sq_mul_sum_succ_mul_pow_le hx0 hx1 (E - 2)
          have h3 : ∑ j ∈ Finset.range (E - 2), ((j + 1 : ℕ) : ℝ) * x ^ j ≤ 1 / (1 - x) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - x))]; linarith
          calc ∑ j ∈ Finset.range (E - 2), ((j + 2 : ℕ) : ℝ) * x ^ (j + 2)
              ≤ 2 * x ^ 2 * ∑ j ∈ Finset.range (E - 2), ((j + 1 : ℕ) : ℝ) * x ^ j := h1
            _ ≤ 2 * x ^ 2 * (1 / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 2 * x ^ 2 / (1 - x) ^ 2 := by ring
        linarith
      have hmul : (1 - x) * ∑ e ∈ Finset.range E, g p e ≤ 1 + 2 * x ^ 2 := by
        calc (1 - x) * ∑ e ∈ Finset.range E, g p e
            ≤ (1 - x) * (1 + x + 2 * x ^ 2 / (1 - x) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by linarith)
          _ = 1 - x ^ 2 + 2 * x ^ 2 / (1 - x) := by
              have hne : 1 - x ≠ 0 := by linarith
              field_simp; ring
          _ ≤ 1 + 2 * x ^ 2 := by
              have hdiv : 2 * x ^ 2 / (1 - x) ≤ 3 * x ^ 2 := by
                rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
                have h3x : 3 * x ≤ 1 := by linarith
                have h3x3 : 3 * x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
                linarith
              linarith
      exact hmul.trans (by linarith [Real.add_one_le_exp (2 * x ^ 2)])
  have hprod_le : ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e) ≤
      2 * Real.exp 2 := by
    have hnn_fac : ∀ p ∈ primesLE y, 0 ≤ (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun e _ => by dsimp only [g]; split_ifs <;> positivity)
    calc ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.range E, g p e)
        ≤ ∏ p ∈ primesLE y, (if p = 2 then (2 : ℝ) else Real.exp (2 * ((1 : ℝ) / (p : ℝ)) ^ 2)) :=
          Finset.prod_le_prod hnn_fac hfac_bound
      _ ≤ 2 * Real.exp 2 := by
          have h2mem : 2 ∈ primesLE y := mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
          rw [← Finset.mul_prod_erase _ _ h2mem, if_pos rfl]
          have herase : ∏ p ∈ (primesLE y).erase 2,
                (if p = 2 then (2 : ℝ) else Real.exp (2 * ((1 : ℝ) / (p : ℝ)) ^ 2)) =
              Real.exp (2 * ∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / (p : ℝ)) ^ 2) := by
            rw [Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [if_neg (Finset.ne_of_mem_erase hp)]
          rw [herase]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hsub_ioc : (primesLE y).erase 2 ⊆ Finset.Ioc 1 y := by
            intro p hp
            have hp_le := (mem_primesLE.mp (Finset.mem_of_mem_erase hp)).1
            have hp2 := (mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2.two_le
            exact Finset.mem_Ioc.mpr ⟨by omega, hp_le⟩
          have hsum_sq : ∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
            calc ∑ p ∈ (primesLE y).erase 2, ((1 : ℝ) / (p : ℝ)) ^ 2
                ≤ ∑ n ∈ Finset.Ioc 1 y, ((1 : ℝ) / (n : ℝ)) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun _ _ _ => by positivity
              _ ≤ 1 := by
                  have htele : ∀ n ∈ Finset.Ioc 1 y,
                      ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
                    intro n hn
                    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
                    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                    rw [hnm1, div_sub_div _ _ (by linarith) (by linarith)]
                    have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
                    rw [hnum, one_div, sq, ← mul_inv, one_div]
                    exact inv_anti₀ (by nlinarith) (by nlinarith)
                  calc ∑ n ∈ Finset.Ioc 1 y, ((1 : ℝ) / (n : ℝ)) ^ 2
                      ≤ ∑ n ∈ Finset.Ioc 1 y, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
                        Finset.sum_le_sum htele
                    _ = 1 - (1 : ℝ) / (y : ℝ) := by
                        have htel : ∀ M : ℕ, 1 ≤ M →
                            ∑ n ∈ Finset.Ioc 1 M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) = 1 - (1 : ℝ) / (M : ℝ) := by
                          intro M hM
                          induction M, hM using Nat.le_induction with
                          | base => simp
                          | succ k hk ih =>
                            rw [show Finset.Ioc 1 (k + 1) = insert (k + 1) (Finset.Ioc 1 k) by
                              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
                            rw [Finset.sum_insert (by simp), ih]
                            simp only [Nat.add_sub_cancel]; ring
                        exact htel y (by omega)
                    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (y : ℝ) by positivity]
          linarith
  exact hsum_le_box.trans hprod_le

/-- Exact finite-box domination of the odd prime support `m.primeFactors.filter (3 ≤ ·)`
of a `y`-smooth integer `m ∈ [1, X]` under the geometric measure by `bernoulliWeight primeAtomModel.prob`. -/
private lemma sum_smooth_support_le_bernoulli (X y : ℕ) (hy : 2 ≤ y)
    (Q : Finset ℕ → Prop) [DecidablePred Q] :
    let SmoothSet := (Finset.Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)
    let U_y := (primesLE y).filter (3 ≤ ·)
    ∑ m ∈ SmoothSet.filter (fun m => Q (m.primeFactors.filter (3 ≤ ·))),
        ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ∑ S ∈ U_y.powerset.filter Q, bernoulliWeight primeAtomModel.prob U_y S := by
  intro SmoothSet U_y
  let E : ℕ := Nat.log 2 X + 2
  have hmap : ∀ m ∈ SmoothSet.filter (fun m => Q (m.primeFactors.filter (3 ≤ ·))),
      m.primeFactors.filter (3 ≤ ·) ∈ U_y.powerset.filter Q := by
    intro m hm
    have ⟨hmS, hQ⟩ := Finset.mem_filter.mp hm
    have hsm := (Finset.mem_filter.mp hmS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, hQ⟩
    have ⟨hpm, hp3⟩ := Finset.mem_filter.mp hp
    have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpm
    exact Finset.mem_filter.mpr ⟨mem_primesLE.mpr ⟨hsm p hpp hpd, hpp⟩, hp3⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSUy : S ⊆ U_y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  set Fib := (SmoothSet.filter (fun m => Q (m.primeFactors.filter (3 ≤ ·)))).filter
    (fun m => m.primeFactors.filter (3 ≤ ·) = S)
  -- For each `p ∈ primesLE y`, let `allowed p ⊆ range E` be `{0}` if `p ∈ U_y \ S`, `{1..E-1}` if `p ∈ S`, `range E` if `p = 2`.
  let allowed : ℕ → Finset ℕ := fun p =>
    if p = 2 then Finset.range E
    else if p ∈ S then (Finset.range E).filter (1 ≤ ·)
    else {0}
  have hfac_mem : ∀ m ∈ Fib, ∀ p : primesLE y, m.factorization p.1 ∈ allowed p.1 := by
    intro m hm p
    have ⟨hmQ, hSup⟩ := Finset.mem_filter.mp hm
    have hmS := (Finset.mem_filter.mp hmQ).1
    have ⟨hmI, _⟩ := Finset.mem_filter.mp hmS
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hmX : m ≤ X := (Finset.mem_Icc.mp hmI).2
    have hpp : p.1.Prime := (mem_primesLE.mp p.2).2
    have hltE : m.factorization p.1 < E := by
      have hpow : 2 ^ (m.factorization p.1) ≤ X :=
        (Nat.pow_le_pow_left hpp.two_le _).trans ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)).trans hmX)
      have := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow); omega
    dsimp only [allowed]
    by_cases hp2 : p.1 = 2
    · rw [if_pos hp2]; exact Finset.mem_range.mpr hltE
    · rw [if_neg hp2]
      have hp3 : 3 ≤ p.1 := by have := hpp.two_le; omega
      by_cases hpS : p.1 ∈ S
      · rw [if_pos hpS]
        have hpm : p.1 ∈ m.primeFactors := by
          rw [← hSup] at hpS; exact (Finset.mem_filter.mp hpS).1
        have hpos : 1 ≤ m.factorization p.1 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpm))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltE, hpos⟩
      · rw [if_neg hpS, Finset.mem_singleton]
        by_contra hne
        have hpm : p.1 ∈ m.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        exact hpS (hSup ▸ Finset.mem_filter.mpr ⟨hpm, hp3⟩)
  let enc : ↥Fib → (p : ↥(primesLE y)) → ↥(allowed p.1) := fun m p => ⟨m.1.factorization p.1, hfac_mem m.1 m.2 p⟩
  have henc_inj : Function.Injective enc := by
    intro m₁ m₂ heq
    apply Subtype.ext
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m₁.2).1).1
    have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m₂.2).1).1
    have hm1 : 1 ≤ m₁.1 := (Finset.mem_Icc.mp h1.1).1
    have hm2 : 1 ≤ m₂.1 := (Finset.mem_Icc.mp h2.1).1
    apply Nat.factorization_inj (by omega : m₁.1 ≠ 0) (by omega : m₂.1 ≠ 0)
    ext p
    by_cases hp : p ∈ primesLE y
    · exact congrArg Subtype.val (congrFun heq ⟨p, hp⟩)
    · have hz1 : m₁.1.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ m₁.1.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact hp (mem_primesLE.mpr ⟨h1.2 p hpp hpd, hpp⟩)
      have hz2 : m₂.1.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ m₂.1.primeFactors := by
          simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
        exact hp (mem_primesLE.mpr ⟨h2.2 p hpp hpd, hpp⟩)
      rw [hz1, hz2]
  have hsum_le_prod :
      ∑ m ∈ Fib, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ allowed p, ((1 : ℝ) / (p : ℝ)) ^ e) := by
    rw [← Finset.sum_attach Fib]
    have hrew : ∑ m ∈ Fib.attach, ((1 : ℝ) / (m.1 : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) =
        ∑ f ∈ Fib.attach.image enc,
          ∏ p : primesLE y, (1 - (1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).1 := by
      rw [Finset.sum_image (fun x _ y _ h => henc_inj h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmS := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m.2).1).1
      have hm1 : 1 ≤ m.1 := (Finset.mem_Icc.mp hmS.1).1
      have hsub_py : m.1.primeFactors ⊆ primesLE y := fun p hp => by
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact mem_primesLE.mpr ⟨hmS.2 p hpp hpd, hpp⟩
      have hinv : ((1 : ℝ) / (m.1 : ℝ)) =
          ∏ p ∈ primesLE y, ((1 : ℝ) / (p : ℝ)) ^ (m.1.factorization p) := by
        have hm_eq : m.1 = ∏ p ∈ primesLE y, p ^ (m.1.factorization p) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : m.1 ≠ 0)]
          simp only [Finsupp.prod, Nat.support_factorization]
          exact Finset.prod_subset hsub_py fun p _ hpnot => by
            have hz : m.1.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
            simp [hz]
        conv_lhs => rw [hm_eq]
        simp only [Nat.cast_prod, Nat.cast_pow, one_div, Finset.prod_inv_distrib, inv_pow]
      rw [hinv, mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (primesLE y)]
    rw [hrew]
    have hbox : ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ allowed p, ((1 : ℝ) / (p : ℝ)) ^ e) =
        ∑ f : ((p : ↥(primesLE y)) → ↥(allowed p.1)),
          ∏ p : primesLE y, (1 - (1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).1 := by
      rw [← Finset.prod_coe_sort (primesLE y)]
      have h1 : ∀ p : primesLE y,
          (1 - (1 : ℝ) / (p.1 : ℝ)) * ∑ e ∈ allowed p.1, ((1 : ℝ) / (p.1 : ℝ)) ^ e =
            ∑ e : ↥(allowed p.1), (1 - (1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 := by
        intro p; rw [Finset.mul_sum, ← Finset.sum_coe_sort (allowed p.1)]
      simp_rw [h1]
      exact Fintype.prod_sum (fun (p : ↥(primesLE y)) (e : ↥(allowed p.1)) => (1 - (1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.1 : ℝ)) ^ e.1)
    rw [hbox]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => ?_
    refine Finset.prod_nonneg fun p _ => mul_nonneg ?_ (by positivity)
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (mem_primesLE.mp p.2).2.two_le
    have : (1 : ℝ) / (p.1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  -- Bound each prime factor `p ∈ primesLE y`: `p = 2` gives `≤ 1`, `p ∈ S` gives `≤ 1/p`, `p ∈ U_y \ S` gives `1 - 1/p`.
  have h2mem : 2 ∈ primesLE y := mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
  have hUy_eq : (primesLE y).erase 2 = U_y := by
    ext p; simp only [U_y, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp⟩; exact ⟨hp, by have := (mem_primesLE.mp hp).2.two_le; omega⟩
    · rintro ⟨hp, hp3⟩; exact ⟨by omega, hp⟩
  have hgeom1 : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x < 1 → (1 - x) * ∑ e ∈ Finset.range n, x ^ e ≤ 1 := by
    intro x n hx0 hx1
    rw [geom_sum_eq (ne_of_lt hx1)]
    have heq : (1 - x) * ((x ^ n - 1) / (x - 1)) = 1 - x ^ n := by
      have hne : x - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; linarith [pow_nonneg hx0 n]
  calc ∑ m ∈ Fib, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))
      ≤ ∏ p ∈ primesLE y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ allowed p, ((1 : ℝ) / (p : ℝ)) ^ e) := hsum_le_prod
    _ = ((1 - (1 : ℝ) / (2 : ℝ)) * ∑ e ∈ Finset.range E, ((1 : ℝ) / (2 : ℝ)) ^ e) *
        ∏ p ∈ U_y, ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ allowed p, ((1 : ℝ) / (p : ℝ)) ^ e) := by
        rw [← Finset.mul_prod_erase _ _ h2mem, hUy_eq]; simp [allowed]
    _ ≤ 1 * bernoulliWeight primeAtomModel.prob U_y S := by
        refine mul_le_mul (hgeom1 (1 / 2) E (by norm_num) (by norm_num)) ?_ ?_ (by norm_num)
        · unfold bernoulliWeight
          refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)
          · have ⟨hpLE, hp3⟩ := Finset.mem_filter.mp hp
            have hpp : p.Prime := (mem_primesLE.mp hpLE).2
            have hp_ne2 : p ≠ 2 := by omega
            have hprob_p : primeAtomModel.prob p = (1 : ℝ) / (p : ℝ) := by
              simp [primeAtomModel, hpp, hp3]
            rw [hprob_p]
            dsimp only [allowed]
            rw [if_neg hp_ne2]
            by_cases hpS : p ∈ S
            · rw [if_pos hpS, if_pos hpS]
              have hfilt : (Finset.range E).filter (1 ≤ ·) = (Finset.range (E - 1)).image (· + 1) := by
                ext e; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
                constructor
                · rintro ⟨heE, he1⟩; exact ⟨e - 1, by omega, by omega⟩
                · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
              rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega)]
              have hpull : ∑ j ∈ Finset.range (E - 1), ((1 : ℝ) / (p : ℝ)) ^ (j + 1) =
                  ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range (E - 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [_root_.pow_succ']
              rw [hpull, ← mul_assoc, mul_comm (1 - (1 : ℝ) / (p : ℝ)) ((1 : ℝ) / (p : ℝ)), mul_assoc]
              have hx1 : (1 : ℝ) / (p : ℝ) < 1 := by
                have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
                rw [div_lt_one (by linarith)]; linarith
              calc ((1 : ℝ) / (p : ℝ)) * ((1 - (1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range (E - 1), ((1 : ℝ) / (p : ℝ)) ^ j)
                  ≤ ((1 : ℝ) / (p : ℝ)) * 1 :=
                    mul_le_mul_of_nonneg_left (hgeom1 _ _ (by positivity) hx1) (by positivity)
                _ = (1 : ℝ) / (p : ℝ) := mul_one _
            · rw [if_neg hpS, if_neg hpS]; simp
        · refine Finset.prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = bernoulliWeight primeAtomModel.prob U_y S := one_mul _

/-! ## 5. Main Theorems for Typical Integers `hooleyDelta` -/

private lemma primesLE_odd_subset_primeAtomSet {X y B : ℕ} (hyX : y ≤ X)
    (hB : Real.log (Real.log (X : ℝ)) ≤ (B : ℝ)) :
    (primesLE y).filter (3 ≤ ·) ⊆ primeAtomModel.atomSet (Nat.sqrt B + 2) := by
  intro p hp
  have ⟨hpLE, hp3⟩ := Finset.mem_filter.mp hp
  have ⟨hpy, hpp⟩ := mem_primesLE.mp hpLE
  have hpX : p ≤ X := hpy.trans hyX
  have hJ_gt : (B : ℝ) < ((Nat.sqrt B + 2 : ℕ) : ℝ) ^ 2 := by
    have := Nat.lt_succ_sqrt B
    have h1 : B < (Nat.sqrt B + 2) ^ 2 := by nlinarith
    exact_mod_cast h1
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
    have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact h3.trans_le (Real.log_le_log (by norm_num) h3p)
  have hllp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos hlogp_gt1
  have hllp_lt : Real.log (Real.log (p : ℝ)) < ((Nat.sqrt B + 2 : ℕ) : ℝ) ^ 2 := by
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpX)
    have hll_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log (by linarith) hlogp_le
    linarith
  let J := Nat.sqrt B + 2
  let r := Real.sqrt (Real.log (Real.log (p : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hllp_pos
  have hr_sq : r ^ 2 = Real.log (Real.log (p : ℝ)) := Real.sq_sqrt hllp_pos.le
  have hr_lt_J : r < (J : ℝ) := by
    by_contra hge; push Not at hge
    have : (J : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
    linarith
  let m := Nat.floor r
  have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr_pos.le
  have hm_lt : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have hex : ∃ j < J, (j : ℝ) ^ 2 < Real.log (Real.log (p : ℝ)) ∧
      Real.log (Real.log (p : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
    by_cases heq : (m : ℝ) = r
    · have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero] at heq; linarith
      refine ⟨m - 1, ?_, ?_, ?_⟩
      · have hmJ : m < J := by exact_mod_cast (heq.symm ▸ hr_lt_J : (m : ℝ) < (J : ℝ))
        omega
      · have h1 : ((m - 1 : ℕ) : ℝ) < r := by rw [Nat.cast_sub hm1, Nat.cast_one, heq]; linarith
        have : ((m - 1 : ℕ) : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
        linarith
      · have hsucc : m - 1 + 1 = m := by omega
        rw [hsucc, heq, hr_sq]
    · have hm_lt_r : (m : ℝ) < r := lt_of_le_of_ne hm_le heq
      refine ⟨m, by exact_mod_cast (hm_lt_r.trans hr_lt_J), ?_, ?_⟩
      · have : (m : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      · have : r ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        linarith
  obtain ⟨j, hjJ, hlo, hhi⟩ := hex
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩
  exact (primeAtomModel.shellAtoms_spec j p).mpr ⟨by simp [primeAtomModel, hpp, hp3]; positivity, hlo, hhi⟩

set_option maxHeartbeats 400000 in
/-- **Main Upper-Tail Theorem for Hooley's `Δ(n)`**:
Uniformly for all `X ≥ 3` and `t ≥ 0`,
`ℙ_{n ∈ [1, X]}(Δ(n) > e^t * (1 + log log X)^(193/500)) ≤ C * exp(-c * t)`. -/
theorem hooleyDelta_exp_tail :
    ∃ C > 0, ∃ c > 0, ∀ (X : ℕ), 3 ≤ X → ∀ (t : ℝ), 0 ≤ t →
      (((Finset.Icc 1 X).filter fun n =>
        Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) <
          (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤ C * Real.exp (-c * t) := by
  obtain ⟨C_sel, hCsel, C_tail, hCtail, hdom⟩ := uniform_int_smooth_domination
  obtain ⟨C_Δ, hCΔ, c_Δ, hcΔ, hconc⟩ := model_concentration_exp_tail primeAtomModel
  let c0 : ℝ := min (min (1 / 64 : ℝ) (c_Δ / 4)) (1 / 8 : ℝ)
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  let T0 : ℝ := 256
  let C_raw : ℝ := C_tail * Real.exp (1 / 4) + C_sel * (2 * Real.exp 2) * Real.exp 1 + C_sel * C_Δ * Real.exp (c_Δ)
  let C0 : ℝ := max (Real.exp (c0 * T0)) C_raw + 1
  refine ⟨C0, by positivity, c0, hc0, fun X hX t ht => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact this.trans_le (Real.log_le_log (by norm_num) h3)
  have hllX_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_gt1.le
  -- Small `t < T0` is trivial since `LHS ≤ 1 ≤ C0 * exp(-c0 * t)`!
  by_cases ht_small : t < T0
  · have hle1 : (((Finset.Icc 1 X).filter fun n =>
        Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) <
          (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤ 1 := by
      rw [div_le_one hXpos]
      have hcard := Finset.card_le_card (Finset.filter_subset (fun n => Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)) (Finset.Icc 1 X))
      rw [Nat.card_Icc] at hcard
      have : X + 1 - 1 = X := by omega
      rw [this] at hcard; exact_mod_cast hcard
    have h1le : 1 ≤ C0 * Real.exp (-c0 * t) := by
      have hexp : Real.exp (c0 * t) ≤ C0 := by
        calc Real.exp (c0 * t) ≤ Real.exp (c0 * T0) := Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ max (Real.exp (c0 * T0)) C_raw := le_max_left _ _
          _ ≤ C0 := by dsimp only [C0]; linarith
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact hexp
    exact hle1.trans h1le
  · push Not at ht_small
    -- Regime 1: `Real.log X ≤ 2 * t` ⇒ trivial fourth-root divisor bound makes bad set EMPTY!
    by_cases hX_small : Real.log (X : ℝ) ≤ 2 * t
    · have hemp : ((Finset.Icc 1 X).filter fun n =>
          Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) <
            (hooleyDelta n : ℝ)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hnI).2
        have hΔ_le_d : hooleyDelta n ≤ n.divisors.card := by
          unfold hooleyDelta
          exact Finset.sup_le fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        have hd_le := card_divisors_le_rpow_quarter hn1
        have h4_16 : (4 : ℝ) ^ 16 ≤ Real.exp (t / 2) := by
          have hlog4 : Real.log 4 ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) ^ 16 = Real.exp (16 * Real.log 4) := by
                rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by dsimp only [T0] at ht_small; linarith)
        have hnrpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.exp (t / 2) := by
          calc (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnX) (by norm_num)
            _ = Real.exp ((1 / 4 : ℝ) * Real.log (X : ℝ)) := by
                rw [Real.rpow_def_of_pos hXpos, mul_comm]
            _ ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
        have hΔ_le_exp : (hooleyDelta n : ℝ) ≤ Real.exp t := by
          calc (hooleyDelta n : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hΔ_le_d
            _ ≤ (4 : ℝ) ^ 16 * (n : ℝ) ^ ((1 : ℝ) / 4) := hd_le
            _ ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
                mul_le_mul h4_16 hnrpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
            _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
        have h1le_rpow : (1 : ℝ) ≤ (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [Real.exp_pos t]
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · -- Regime 2: `2 * t < Real.log X` and `256 ≤ t`.
      push Not at hX_small
      let u : ℝ := t / 8
      have hu_ge32 : (32 : ℝ) ≤ u := by dsimp only [u, T0] at *; linarith
      have hlogX_div_u : 16 < Real.log (X : ℝ) / u := by
        rw [lt_div_iff₀ (by linarith)]; dsimp only [u]; linarith
      let y : ℕ := ⌊Real.exp (Real.log (X : ℝ) / u)⌋₊
      have hy_ge2 : 2 ≤ y := by
        apply Nat.le_floor; push_cast
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact this.trans (Real.exp_le_exp.mpr (by linarith))
      have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
      have hy_le_exp : (y : ℝ) ≤ Real.exp (Real.log (X : ℝ) / u) := Nat.floor_le (Real.exp_pos _).le
      have hy_gt_half : Real.exp (Real.log (X : ℝ) / u) / 2 ≤ (y : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.exp (Real.log (X : ℝ) / u))
        have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
        linarith
      have hy2_le_X : y ^ 2 ≤ X := by
        have h1 : (y : ℝ) ^ 2 ≤ (X : ℝ) := by
          calc (y : ℝ) ^ 2 ≤ (Real.exp (Real.log (X : ℝ) / u)) ^ 2 :=
                pow_le_pow_left₀ hy_pos.le hy_le_exp 2
            _ = Real.exp (2 * (Real.log (X : ℝ) / u)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
            _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by
                rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
            _ = (X : ℝ) := Real.exp_log hXpos
        exact_mod_cast h1
      have hyX : y ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) y).trans hy2_le_X
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlogy_le : Real.log (y : ℝ) ≤ Real.log (X : ℝ) / u := by
        calc Real.log (y : ℝ) ≤ Real.log (Real.exp (Real.log (X : ℝ) / u)) :=
              Real.log_le_log hy_pos hy_le_exp
          _ = Real.log (X : ℝ) / u := Real.log_exp _
      have hlogy_ge : Real.log (X : ℝ) / u - 1 ≤ Real.log (y : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 := Real.log_le_log (by positivity) hy_gt_half
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
        linarith
      have hratio_ge : u ≤ Real.log (X : ℝ) / Real.log (y : ℝ) := by
        rw [le_div_iff₀ hlogy_pos]
        have := (le_div_iff₀ (by linarith : 0 < u)).mp hlogy_le; linarith
      have hratio_le : Real.log (X : ℝ) / Real.log (y : ℝ) ≤ 2 * u := by
        rw [div_le_iff₀ hlogy_pos]
        have hhalf : Real.log (X : ℝ) / (2 * u) ≤ Real.log (y : ℝ) := by
          have : Real.log (X : ℝ) / u ≥ 16 := hlogX_div_u.le
          have : Real.log (X : ℝ) / (2 * u) = (Real.log (X : ℝ) / u) / 2 := by ring
          linarith
        have := (div_le_iff₀ (by linarith : 0 < 2 * u)).mp hhalf; linarith
      -- Obtain the 3 parts of `uniform_int_smooth_domination`!
      obtain ⟨hdom1, hdom2, hdom3⟩ := hdom X y hy_ge2 hy2_le_X
      -- Set `B = ⌈log log X⌉₊ + 1` so `1 + B ≤ 3 * (1 + log log X)`.
      let B : ℕ := ⌈Real.log (Real.log (X : ℝ))⌉₊ + 1
      have hB1 : 1 ≤ B := by omega
      have hB_ge : Real.log (Real.log (X : ℝ)) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith [Nat.le_ceil (Real.log (Real.log (X : ℝ)))]
      have h1B_le : (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) ≤ Real.exp 1 * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) := by
        have h1B : 1 + (B : ℝ) ≤ 3 * (1 + Real.log (Real.log (X : ℝ))) := by
          dsimp only [B]; push_cast
          have hlt := Nat.ceil_lt_add_one hllX_nn
          linarith
        have h3pow : (3 : ℝ) ^ ((193 : ℝ) / 500) ≤ Real.exp 1 := by
          calc (3 : ℝ) ^ ((193 : ℝ) / 500) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ 2 := by
                calc (3 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
                  _ = 2 := by
                      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)
            ≤ (3 * (1 + Real.log (Real.log (X : ℝ)))) ^ ((193 : ℝ) / 500) :=
              Real.rpow_le_rpow (by positivity) h1B (by norm_num)
          _ = (3 : ℝ) ^ ((193 : ℝ) / 500) * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ Real.exp 1 * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) :=
              mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg (by linarith) _)
      -- Define the 3 bad sets in `Icc 1 X`:
      let Bad1 := (Finset.Icc 1 X).filter (fun n => roughPart y n ≤ y ^ 2)
      let Bad2 := (Finset.Icc 1 X).filter (fun n => y ^ 2 < roughPart y n ∧
        Real.exp (t / 4 - 1) < (((smoothPart y n) / ∏ p ∈ (smoothPart y n).primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ))
      let Bad3 := (Finset.Icc 1 X).filter (fun n => y ^ 2 < roughPart y n ∧
        Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
          (unitIntervalConcentration primeAtomModel ((smoothPart y n).primeFactors.filter (3 ≤ ·)) : ℝ))
      -- Show the target bad set is covered by `Bad1 ∪ Bad2 ∪ Bad3`!
      have hcov : ((Finset.Icc 1 X).filter fun n =>
            Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)) ⊆
          Bad1 ∪ (Bad2 ∪ Bad3) := by
        intro n hn
        have ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        by_cases h1 : roughPart y n ≤ y ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h1⟩)
        · push Not at h1
          by_cases h2 : Real.exp (t / 4 - 1) <
              (((smoothPart y n) / ∏ p ∈ (smoothPart y n).primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, h1, h2⟩))
          · push Not at h2
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, h1, ?_⟩))
            by_contra h3; push Not at h3
            -- Combine deterministic factorization bound with `h2`, `h3`, and rough divisor bound `≤ exp(t/4)`!
            have hdet := hooleyDelta_le_mul_concentration (y := y) hn1
            set m := smoothPart y n
            set r := roughPart y n
            set S := m.primeFactors.filter (3 ≤ ·)
            have hmul_mr : m * r = n := smoothPart_mul_roughPart y n
            have hrad_dvd_m : (∏ p ∈ S, p) ∣ m := by
              have hm_ne : m ≠ 0 := (smoothPart_pos y n).ne'
              conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_ne]
              refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
              refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
              have hp_pos : 1 ≤ m.factorization p :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
              exact dvd_pow_self p (by omega)
            have hnrem_eq : n / (∏ p ∈ S, p) = (m / ∏ p ∈ S, p) * r := by
              rw [← hmul_mr, Nat.mul_div_right_comm hrad_dvd_m]
            have hdiv_mul : (n / ∏ p ∈ S, p).divisors.card ≤ (m / ∏ p ∈ S, p).divisors.card * r.divisors.card := by
              rw [hnrem_eq]
              have hsub_mul : ((m / ∏ p ∈ S, p) * r).divisors ⊆
                  Finset.image₂ (· * ·) (m / ∏ p ∈ S, p).divisors r.divisors := by
                intro d hd
                have ⟨hdvd, hne0⟩ := Nat.mem_divisors.mp hd
                obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
                exact Finset.mem_image₂.mpr ⟨a, Nat.mem_divisors.mpr ⟨ha, left_ne_zero_of_mul hne0⟩,
                  b, Nat.mem_divisors.mpr ⟨hb, right_ne_zero_of_mul hne0⟩, rfl⟩
              exact (Finset.card_le_card hsub_mul).trans (Finset.card_image₂_le _ _ _)
            have hr_pos : 1 ≤ r := by omega
            have hr_div_le : (r.divisors.card : ℝ) ≤ Real.exp (t / 4) := by
              have hdiv2 : r.divisors.card ≤ 2 ^ (∑ p ∈ r.primeFactors, r.factorization p) := by
                rw [Nat.card_divisors (by omega)]
                rw [← Finset.prod_pow_eq_pow_sum]
                exact Finset.prod_le_prod' fun p _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
              have hr_sub : r.primeFactors ⊆ n.primeFactors.filter (y < ·) := by
                intro p hp
                have ⟨hpp, hpr, _⟩ := Nat.mem_primeFactors.mp hp
                have hpn : p ∣ n := hmul_mr ▸ hpr.trans (dvd_mul_left _ _)
                have hpy : y < p := by
                  by_contra hle; push Not at hle
                  exact roughPart_is_rough hn1 p hpp hle hpr
                exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩, hpy⟩
              have hr_fac_le : ∀ p ∈ r.primeFactors, r.factorization p ≤ n.factorization p := by
                intro p _
                exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr
                  (hmul_mr ▸ dvd_mul_left r m) p
              have hsum_ro : (∑ p ∈ r.primeFactors, r.factorization p) ≤
                  ∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p :=
                (Finset.sum_le_sum hr_fac_le).trans (Finset.sum_le_sum_of_subset hr_sub)
              have hro_le : ((∑ p ∈ r.primeFactors, r.factorization p : ℕ) : ℝ) ≤ 2 * u :=
                (by exact_mod_cast hsum_ro : _ ≤ ((∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p : ℕ) : ℝ)).trans
                  ((hdom3 n hnI).trans hratio_le)
              have hlog2 : Real.log 2 ≤ 3 / 4 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 4
                simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              calc (r.divisors.card : ℝ)
                  ≤ (2 : ℝ) ^ (∑ p ∈ r.primeFactors, r.factorization p) := by exact_mod_cast hdiv2
                _ = Real.exp (((∑ p ∈ r.primeFactors, r.factorization p : ℕ) : ℝ) * Real.log 2) := by
                    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
                _ ≤ Real.exp (2 * u * (3 / 4)) := Real.exp_le_exp.mpr (by
                    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
                _ ≤ Real.exp (t / 4) := Real.exp_le_exp.mpr (by dsimp only [u]; linarith)
            have hΔ_final : (hooleyDelta n : ℝ) ≤
                Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) := by
              have hdetR : (hooleyDelta n : ℝ) ≤
                  ((m / ∏ p ∈ S, p).divisors.card : ℝ) * (r.divisors.card : ℝ) *
                    (unitIntervalConcentration primeAtomModel S : ℝ) := by
                have h1 : hooleyDelta n ≤
                    (m / ∏ p ∈ S, p).divisors.card * r.divisors.card * unitIntervalConcentration primeAtomModel S :=
                  hdet.trans (Nat.mul_le_mul_right _ hdiv_mul)
                exact_mod_cast h1
              calc (hooleyDelta n : ℝ)
                  ≤ ((m / ∏ p ∈ S, p).divisors.card : ℝ) * (r.divisors.card : ℝ) *
                      (unitIntervalConcentration primeAtomModel S : ℝ) := hdetR
                _ ≤ (Real.exp (t / 4 - 1) * Real.exp (t / 4)) *
                      (Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)) :=
                    mul_le_mul (mul_le_mul h2 hr_div_le (by positivity) (Real.exp_pos _).le) h3
                      (by positivity) (by positivity)
                _ = Real.exp (t - 2) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by
                    rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add]; ring_nf
                _ ≤ Real.exp (t - 2) * (Real.exp 1 * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500)) :=
                    mul_le_mul_of_nonneg_left h1B_le (Real.exp_pos _).le
                _ = Real.exp (t - 1) * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) := by
                    rw [← mul_assoc, ← Real.exp_add]; ring_nf
                _ ≤ Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
                      (Real.rpow_nonneg (by linarith) _)
            linarith
      -- Bound each of `Bad1`, `Bad2`, `Bad3`!
      have hBad1 : (Bad1.card : ℝ) / (X : ℝ) ≤ C_tail * Real.exp (1 / 4) * Real.exp (-c0 * t) := by
        calc (Bad1.card : ℝ) / (X : ℝ)
            ≤ C_tail * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := hdom2
          _ ≤ C_tail * Real.exp (-(1 / 8 : ℝ) * (u - 2)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCtail.le
          _ = C_tail * Real.exp (1 / 4) * Real.exp (-(1 / 64 : ℝ) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [u]; ring
          _ ≤ C_tail * Real.exp (1 / 4) * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ 1 / 64 := le_trans (min_le_left _ _) (min_le_left _ _)
              nlinarith
      let SmoothSet := (Finset.Icc 1 X).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)
      -- Helper: any `n ∈ Icc 1 X` with `y^2 < roughPart y n` has `smoothPart y n ∈ SmoothSet` and `≤ X / y^2`.
      have hsm_le_div : ∀ n ∈ Finset.Icc 1 X, y ^ 2 < roughPart y n →
          smoothPart y n ∈ SmoothSet ∧ smoothPart y n ≤ X / y ^ 2 := by
        intro n hn hgt
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
        have hmul : smoothPart y n * roughPart y n = n := smoothPart_mul_roughPart y n
        have hm_pos : 1 ≤ smoothPart y n := smoothPart_pos y n
        have hm_mul_le : smoothPart y n * y ^ 2 ≤ X := by nlinarith
        have hm_le_div : smoothPart y n ≤ X / y ^ 2 :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < y ^ 2)).mpr hm_mul_le
        have hm_le_X : smoothPart y n ≤ X := hm_le_div.trans (Nat.div_le_self X _)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_X⟩, smoothPart_is_smooth y n⟩, hm_le_div⟩
      have hBad2 : (Bad2.card : ℝ) / (X : ℝ) ≤
          C_sel * (2 * Real.exp 2) * Real.exp 1 * Real.exp (-c0 * t) := by
        let GoodM2 := SmoothSet.filter (fun m =>
          Real.exp (t / 4 - 1) < ((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ))
        have hmap2 : ∀ n ∈ Bad2, smoothPart y n ∈ GoodM2 := fun n hn => by
          have ⟨hnI, hgt, hex⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨(hsm_le_div n hnI hgt).1, hex⟩
        have hcard2 : (Bad2.card : ℝ) / (X : ℝ) ≤
            C_sel * ∑ m ∈ GoodM2, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.card_eq_sum_card_fiberwise hmap2, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          by_cases hdiv : m ≤ X / y ^ 2
          · have hsub : Bad2.filter (fun n => smoothPart y n = m) ⊆
                (Finset.Icc 1 X).filter (fun n => smoothPart y n = m) :=
              fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1,
                (Finset.mem_filter.mp hn).2⟩
            have hmS := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
            have h1 := hdom1 m (Finset.mem_Icc.mp hmS.1).1 hdiv hmS.2
            have hle_c : ((Bad2.filter fun n => smoothPart y n = m).card : ℝ) ≤
                (((Finset.Icc 1 X).filter fun n => smoothPart y n = m).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have h2 := div_le_div_of_nonneg_right hle_c hXpos.le
            linarith [mul_assoc C_sel ((1 : ℝ) / (m : ℝ)) (∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)))]
          · have hemp : Bad2.filter (fun n => smoothPart y n = m) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro n hn
              have ⟨hnB, hmeq⟩ := Finset.mem_filter.mp hn
              have ⟨hnI, hgt, _⟩ := Finset.mem_filter.mp hnB
              exact hdiv (hmeq ▸ (hsm_le_div n hnI hgt).2)
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
            refine mul_nonneg hCsel.le (mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_))
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith
        -- Markov via `sum_smooth_excess_div_le`!
        have hmarkov : ∑ m ∈ GoodM2, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) ≤
            Real.exp (-(t / 4 - 1)) * (2 * Real.exp 2) := by
          have h1 : Real.exp (t / 4 - 1) *
                ∑ m ∈ GoodM2, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) ≤
              ∑ m ∈ SmoothSet,
                (((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) *
                  ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) := by
            rw [Finset.mul_sum]
            calc ∑ m ∈ GoodM2, Real.exp (t / 4 - 1) * (((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)))
                ≤ ∑ m ∈ GoodM2, (((m / ∏ p ∈ m.primeFactors.filter (3 ≤ ·), p).divisors.card : ℝ) *
                    ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  have hgt := (Finset.mem_filter.mp hm).2
                  have hprod_nn : 0 ≤ ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
                    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_)
                    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
                    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                    linarith
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hgt.le hprod_nn
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => by
                  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_)
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
                  have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                  linarith
          have h2 := h1.trans (sum_smooth_excess_div_le X y hy_ge2)
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
          linarith
        calc (Bad2.card : ℝ) / (X : ℝ)
            ≤ C_sel * (Real.exp (-(t / 4 - 1)) * (2 * Real.exp 2)) :=
              hcard2.trans (mul_le_mul_of_nonneg_left hmarkov hCsel.le)
          _ = C_sel * (2 * Real.exp 2) * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * t) := by
              rw [show -(t / 4 - 1) = 1 + -(1 / 4 : ℝ) * t by ring, Real.exp_add]; ring
          _ ≤ C_sel * (2 * Real.exp 2) * Real.exp 1 * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ 1 / 4 := le_trans (min_le_right _ _) (by norm_num)
              nlinarith
      have hBad3 : (Bad3.card : ℝ) / (X : ℝ) ≤
          C_sel * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
        let Q3 : Finset ℕ → Prop := fun S =>
          Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
            (unitIntervalConcentration primeAtomModel S : ℝ)
        let GoodM3 := SmoothSet.filter (fun m => Q3 (m.primeFactors.filter (3 ≤ ·)))
        have hmap3 : ∀ n ∈ Bad3, smoothPart y n ∈ GoodM3 := fun n hn => by
          have ⟨hnI, hgt, hQ⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨(hsm_le_div n hnI hgt).1, hQ⟩
        have hcard3 : (Bad3.card : ℝ) / (X : ℝ) ≤
            C_sel * ∑ m ∈ GoodM3, ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.card_eq_sum_card_fiberwise hmap3, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          by_cases hdiv : m ≤ X / y ^ 2
          · have hsub : Bad3.filter (fun n => smoothPart y n = m) ⊆
                (Finset.Icc 1 X).filter (fun n => smoothPart y n = m) :=
              fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1,
                (Finset.mem_filter.mp hn).2⟩
            have hmS := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
            have h1 := hdom1 m (Finset.mem_Icc.mp hmS.1).1 hdiv hmS.2
            have hle_c : ((Bad3.filter fun n => smoothPart y n = m).card : ℝ) ≤
                (((Finset.Icc 1 X).filter fun n => smoothPart y n = m).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have h2 := div_le_div_of_nonneg_right hle_c hXpos.le
            linarith [mul_assoc C_sel ((1 : ℝ) / (m : ℝ)) (∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)))]
          · have hemp : Bad3.filter (fun n => smoothPart y n = m) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro n hn
              have ⟨hnB, hmeq⟩ := Finset.mem_filter.mp hn
              have ⟨hnI, hgt, _⟩ := Finset.mem_filter.mp hnB
              exact hdiv (hmeq ▸ (hsm_le_div n hnI hgt).2)
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
            refine mul_nonneg hCsel.le (mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_))
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith
        let U_y := (primesLE y).filter (3 ≤ ·)
        let U_B := primeAtomModel.atomSet (Nat.sqrt B + 2)
        have hUy_sub : U_y ⊆ U_B := primesLE_odd_subset_primeAtomSet hyX hB_ge
        have hbern_le : ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight primeAtomModel.prob U_y S ≤
            C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) := by
          rw [← sum_bernoulliWeight_inter primeAtomModel.prob hUy_sub Q3]
          have hsub_Q : U_B.powerset.filter (fun S => Q3 (S ∩ U_y)) ⊆ U_B.powerset.filter Q3 := by
            intro S hS
            have ⟨hSp, hQ⟩ := Finset.mem_filter.mp hS
            refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
            have hmono : (unitIntervalConcentration primeAtomModel (S ∩ U_y) : ℝ) ≤
                (unitIntervalConcentration primeAtomModel S : ℝ) := by
              exact_mod_cast unitIntervalConcentration_mono primeAtomModel Finset.inter_subset_left
            exact lt_of_lt_of_le hQ hmono
          calc ∑ S ∈ U_B.powerset.filter (fun S => Q3 (S ∩ U_y)), bernoulliWeight primeAtomModel.prob U_B S
              ≤ ∑ S ∈ U_B.powerset.filter Q3, bernoulliWeight primeAtomModel.prob U_B S :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun S _ _ =>
                  bernoulliWeight_nonneg primeAtomModel.prob_nonneg
                    (fun a => (primeAtomModel.prob_lt_one a).le) U_B S
            _ ≤ C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) :=
                hconc B hB1 (t / 2 - 1) (by dsimp only [T0] at ht_small; linarith)
        calc (Bad3.card : ℝ) / (X : ℝ)
            ≤ C_sel * (C_Δ * Real.exp (-c_Δ * (t / 2 - 1))) :=
              hcard3.trans (mul_le_mul_of_nonneg_left
                ((sum_smooth_support_le_bernoulli X y hy_ge2 Q3).trans hbern_le) hCsel.le)
          _ = C_sel * C_Δ * Real.exp c_Δ * Real.exp (-(c_Δ / 2) * t) := by
              rw [show -c_Δ * (t / 2 - 1) = c_Δ + -(c_Δ / 2) * t by ring, Real.exp_add]; ring
          _ ≤ C_sel * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ c_Δ / 2 := le_trans (min_le_left _ _) (by linarith [min_le_right (1 / 64 : ℝ) (c_Δ / 4)])
              nlinarith
      -- Sum `Bad1 + Bad2 + Bad3`!
      have hcard_union :
          (((Finset.Icc 1 X).filter fun n =>
            Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card : ℝ) ≤
          (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
        have h1 : ((Finset.Icc 1 X).filter fun n =>
            Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card ≤
            Bad1.card + (Bad2.card + Bad3.card) :=
          (Finset.card_le_card hcov).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have h1R : (((Finset.Icc 1 X).filter fun n =>
            Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card : ℝ) ≤
            (Bad1.card : ℝ) + ((Bad2.card : ℝ) + (Bad3.card : ℝ)) := by exact_mod_cast h1
        linarith
      have hdiv_u :
          (((Finset.Icc 1 X).filter fun n =>
            Real.exp t * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤
          (Bad1.card : ℝ) / (X : ℝ) + (Bad2.card : ℝ) / (X : ℝ) + (Bad3.card : ℝ) / (X : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right hcard_union hXpos.le
      have hC_le : C_raw ≤ C0 := by dsimp only [C0]; linarith [le_max_right (Real.exp (c0 * T0)) C_raw]
      have hsum3 : (Bad1.card : ℝ) / (X : ℝ) + (Bad2.card : ℝ) / (X : ℝ) + (Bad3.card : ℝ) / (X : ℝ) ≤
          C_raw * Real.exp (-c0 * t) := by
        dsimp only [C_raw]; linarith
      exact hdiv_u.trans (hsum3.trans (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le))

/-- **Tightness of `Δ(n) / (1 + log log X)^(193/500)`** for uniform `n ∈ [1, X]`. -/
theorem hooleyDelta_tight :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ), 3 ≤ X →
      (((Finset.Icc 1 X).filter fun n =>
        K * (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) < (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ) ≤ ε := by
  obtain ⟨C, hC, c, hc, htail⟩ := hooleyDelta_exp_tail
  intro ε hε
  let t : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨Real.exp t, Real.exp_pos t, fun X hX => ?_⟩
  have h1 := htail X hX t (le_max_left _ _)
  have hct : Real.log (C / ε) ≤ c * t := by
    have := (div_le_iff₀ hc).mp (le_max_right (0 : ℝ) (Real.log (C / ε) / c)); linarith
  have h2 : C * Real.exp (-c * t) ≤ ε := by
    calc C * Real.exp (-c * t)
        ≤ C * Real.exp (-Real.log (C / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      _ = C * (C / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
      _ = ε := by field_simp
  exact h1.trans h2

/-- **Small Fractional Moments of `Δ(n)`**:
There exist `θ₀ > 0` and `C_θ > 0` such that uniformly for all `X ≥ 3` and `0 < θ ≤ θ₀`,
`𝔼_{n ∈ [1, X]}[(Δ(n) / (1 + log log X)^(193/500))^θ] ≤ C_θ`. -/
theorem hooleyDelta_small_moments :
    ∃ θ₀ > 0, ∃ C_θ > 0, ∀ (X : ℕ), 3 ≤ X → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      (∑ n ∈ Finset.Icc 1 X,
        ((hooleyDelta n : ℝ) / (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500)) ^ θ) / (X : ℝ) ≤ C_θ := by
  obtain ⟨C, hC, c, hc, htail⟩ := hooleyDelta_exp_tail
  let θ₀ : ℝ := c / 2
  let C_θ : ℝ := 1 + C * Real.exp θ₀ / (1 - Real.exp (-θ₀))
  have h1e_pos : 0 < 1 - Real.exp (-θ₀) := by
    have : Real.exp (-θ₀) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [θ₀]; linarith)
    linarith
  refine ⟨θ₀, by dsimp only [θ₀]; linarith, C_θ, by dsimp only [C_θ]; positivity, fun X hX θ hθ0 hθ => ?_⟩
  have hXne : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : X + 1 - 1 = X)
  have hL_pos : 0 < (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) := by
    have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
      have : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
      exact this.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_gt1.le
    exact Real.rpow_pos_of_pos (by linarith) _
  have h1 := moment_le_of_exp_tail hXne hL_pos hC hc hθ0 hθ (fun t ht => by
    rw [hcard]; exact htail X hX t ht)
  rw [hcard] at h1
  have h2 : 1 + C * Real.exp θ / (1 - Real.exp (-(c / 2))) ≤ C_θ := by
    dsimp only [C_θ, θ₀]
    have hexp : Real.exp θ ≤ Real.exp (c / 2) := Real.exp_le_exp.mpr hθ
    have hdiv : C * Real.exp θ / (1 - Real.exp (-(c / 2))) ≤
        C * Real.exp (c / 2) / (1 - Real.exp (-(c / 2))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) h1e_pos.le
    linarith
  exact h1.trans h2

/-- **Log-Expectation Upper Bound for `Δ(n)`**:
Uniformly for all `X ≥ 3`,
`(1 / X) ∑_{n=1}^X log Δ(n) ≤ (193/500) * log(1 + log log X) + C_log`. -/
theorem hooleyDelta_log_expectation :
    ∃ C_log > 0, ∀ (X : ℕ), 3 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, Real.log (hooleyDelta n : ℝ)) / (X : ℝ) ≤
        ((193 : ℝ) / 500) * Real.log (1 + Real.log (Real.log (X : ℝ))) + C_log := by
  obtain ⟨C, hC, c, hc, htail⟩ := hooleyDelta_exp_tail
  let C_log : ℝ := (2 / c) * (1 + C * Real.exp (c / 2) / (1 - Real.exp (-(c / 2))))
  have h1e_pos : 0 < 1 - Real.exp (-(c / 2)) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨C_log, by dsimp only [C_log]; positivity, fun X hX => ?_⟩
  have hXne : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : X + 1 - 1 = X)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact this.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_gt1.le
  have hL_pos : 0 < (1 + Real.log (Real.log (X : ℝ))) ^ ((193 : ℝ) / 500) :=
    Real.rpow_pos_of_pos (by linarith) _
  have h1 := log_expectation_le_of_exp_tail hXne
    (fun n hn => hooleyDelta_pos (Finset.mem_Icc.mp hn).1) hL_pos hC hc
    (fun t ht => by rw [hcard]; exact htail X hX t ht)
  rw [hcard, Real.log_rpow (by linarith)] at h1
  linarith

/-! ## 6. Conditional Divisor Lower-Bound Corollary (via FGK Theorem 3) -/

/-- Explicit statement of Ford–Green–Koukoulopoulos (Invent. Math. 232 (2023), Theorem 3):
for every integer `k ≥ 2` and every `ε > 0`, as `X → ∞`, the density of `n ∈ [1, X]` with
`hooleyDelta n ≥ (log log X)^(log k / log(1 / β_k) - ε)` tends to `1`.
Kept strictly as a `Prop` hypothesis (never an `axiom`). -/
def FGKTheorem3Hyp : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter fun n =>
        (Real.log (Real.log (X : ℝ))) ^ (zetaRatio k - ε) ≤ (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 1)

/-- **Conditional Lower Bound for Hooley's `Δ(n)`**:
Assuming `FGKTheorem3Hyp`, for typical integers `n ∈ [1, X]`,
`hooleyDelta n ≥ (log log X)^(3554943 / 10^7)` with density tending to `1`
(strictly exceeding FGK's exponent `η = 0.35332277...`). -/
theorem hooleyDelta_lower_of_FGKTheorem3 (hFGK3 : FGKTheorem3Hyp) :
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter fun n =>
        (Real.log (Real.log (X : ℝ))) ^ ((3554943 : ℝ) / 10 ^ 7) ≤ (hooleyDelta n : ℝ)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨ζ, hζ_lim, hζ_lo, _, _⟩ := zeta_exists_and_disproves_FGK_conjecture1
  let δ : ℝ := (ζ - (3554943 : ℝ) / 10 ^ 7) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (3554943 : ℝ) / 10 ^ 7 + δ < zetaRatio k :=
    hζ_lim.eventually (Ioi_mem_nhds (by dsimp only [δ]; linarith))
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  let k := max k₀ 2
  have hk2 : 2 ≤ k := le_max_right _ _
  have hzk : (3554943 : ℝ) / 10 ^ 7 + δ < zetaRatio k := hk₀ k (le_max_left _ _)
  have hfgk := hFGK3 k hk2 δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfgk tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨27, fun X hX => ?_⟩
    have hll_gt1 : 1 ≤ Real.log (Real.log (X : ℝ)) := by
      have hlogX_ge_e : Real.exp 1 ≤ Real.log (X : ℝ) := by
        have h27 : Real.exp (Real.exp 1) ≤ (27 : ℝ) := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he3
            _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 3
            _ = 27 := by norm_num
        have hX27 : (27 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos _) (h27.trans hX27)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log (X : ℝ)) := Real.log_le_log (Real.exp_pos 1) hlogX_ge_e
    have hsub : (Finset.Icc 1 X).filter (fun n =>
          (Real.log (Real.log (X : ℝ))) ^ (zetaRatio k - δ) ≤ (hooleyDelta n : ℝ)) ⊆
        (Finset.Icc 1 X).filter (fun n =>
          (Real.log (Real.log (X : ℝ))) ^ ((3554943 : ℝ) / 10 ^ 7) ≤ (hooleyDelta n : ℝ)) := by
      intro n hn
      have ⟨hnI, hge⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      have hpow : (Real.log (Real.log (X : ℝ))) ^ ((3554943 : ℝ) / 10 ^ 7) ≤
          (Real.log (Real.log (X : ℝ))) ^ (zetaRatio k - δ) :=
        Real.rpow_le_rpow_of_exponent_le hll_gt1 (by linarith)
      exact hpow.trans hge
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  · refine Filter.eventually_atTop.mpr ⟨1, fun X hX => ?_⟩
    rw [div_le_one (by positivity : (0 : ℝ) < (X : ℝ))]
    have hcard := Finset.card_le_card (Finset.filter_subset (fun n => (Real.log (Real.log (X : ℝ))) ^ ((3554943 : ℝ) / 10 ^ 7) ≤ (hooleyDelta n : ℝ)) (Finset.Icc 1 X))
    rw [Nat.card_Icc] at hcard
    have : X + 1 - 1 = X := by omega
    rw [this] at hcard; exact_mod_cast hcard

end EqualSumsRandomSets
