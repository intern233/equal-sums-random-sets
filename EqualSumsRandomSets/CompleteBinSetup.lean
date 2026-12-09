import EqualSumsRandomSets.CompleteBinTools
import EqualSumsRandomSets.FlagDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complete-Bin Setup, Good Event, and Greedy Pivot Extraction

First half of Section 2 of `04_条件概率修补.pdf`:
- Complete logarithmic bins `logBin D q` and trimmed stage bins `stageBins S h D j`.
- Quantitative size, harmonic-sum, and deletion bounds on complete bins.
- The good event `G(D)` and its `o(1)` complement bound.
- Label-word weights, sum-class PMF `r_A(x)`, and `(1 + ε)`-moment `sumMoment`.
- Difference-spanned flag chains `DiffChain`, `cosetMoment`, and greedy pivot extraction.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## Elementary real inequalities for subadditivity and factorials -/

lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∑ i ∈ s, f i) ^ ε ≤ ∑ i ∈ s, (f i) ^ ε := by
  by_cases hS : ∑ i ∈ s, f i = 0
  · rw [hS, Real.zero_rpow (ne_of_gt hε0)]
    exact Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hf i hi) ε)
  · have hSpos : 0 < ∑ i ∈ s, f i :=
      lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hS)
    have hterm : ∀ i ∈ s, f i / (∑ j ∈ s, f j) ≤ (f i / (∑ j ∈ s, f j)) ^ ε := by
      intro i hi
      have h0 : 0 ≤ f i / ∑ j ∈ s, f j := div_nonneg (hf i hi) (le_of_lt hSpos)
      have h1 : f i / ∑ j ∈ s, f j ≤ 1 := by
        rw [div_le_one hSpos]
        exact Finset.single_le_sum hf hi
      by_cases hfi : f i / ∑ j ∈ s, f j = 0
      · rw [hfi, Real.zero_rpow (ne_of_gt hε0)]
      · have hpos : 0 < f i / ∑ j ∈ s, f j := lt_of_le_of_ne h0 (Ne.symm hfi)
        calc f i / ∑ j ∈ s, f j
            = (f i / ∑ j ∈ s, f j) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (f i / ∑ j ∈ s, f j) ^ ε := Real.rpow_le_rpow_of_exponent_ge hpos h1 hε1
    have hsum1 : (1 : ℝ) ≤ ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ ε := by
      calc (1 : ℝ) = (∑ i ∈ s, f i) / (∑ j ∈ s, f j) := (div_self (ne_of_gt hSpos)).symm
        _ = ∑ i ∈ s, f i / (∑ j ∈ s, f j) := by rw [Finset.sum_div]
        _ ≤ ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ ε := Finset.sum_le_sum hterm
    have hdiv : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ ε =
        (∑ i ∈ s, (f i) ^ ε) / (∑ j ∈ s, f j) ^ ε := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact Real.div_rpow (hf i hi) (le_of_lt hSpos) ε
    rw [hdiv, one_le_div (Real.rpow_pos_of_pos hSpos ε)] at hsum1
    exact hsum1

lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rwa [div_le_iff₀' hfac] at h

/-! ## Complete logarithmic bins and stages -/

lemma flag_c_antitone {k r : ℕ} (S : FlagSystem k r) : Antitone S.c := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + d < r + 1) →
      S.c ⟨x.1 + d, hx⟩ ≤ S.c x := by
    intro d
    induction d with
    | zero => intro x _; exact le_rfl
    | succ d ih =>
      intro x hx
      have hx' : x.1 + d < r + 1 := by omega
      have hj : x.1 + d < r := by omega
      exact le_trans (S.hc_anti ⟨x.1 + d, hj⟩) (ih x hx')
  have hres := aux (b.1 - a.1) a (by omega)
  have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (r + 1)) = b := by
    ext; change a.1 + (b.1 - a.1) = b.1; exact Nat.add_sub_cancel' hab
  rwa [hEq] at hres

lemma flag_V_monotone {k r : ℕ} (S : FlagSystem k r) : Monotone S.V := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + d < r + 1) →
      S.V x ≤ S.V ⟨x.1 + d, hx⟩ := by
    intro d
    induction d with
    | zero => intro x _; exact le_rfl
    | succ d ih =>
      intro x hx
      have hx' : x.1 + d < r + 1 := by omega
      have hj : x.1 + d < r := by omega
      exact le_trans (ih x hx') (le_of_lt (S.hV_mono ⟨x.1 + d, hj⟩))
  have hres := aux (b.1 - a.1) a (by omega)
  have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (r + 1)) = b := by
    ext; change a.1 + (b.1 - a.1) = b.1; exact Nat.add_sub_cancel' hab
  rwa [hEq] at hres

/-- Complete logarithmic bin `J_q = (D e^{-(q+1)}, D e^{-q}] ∩ ℕ`. -/
noncomputable def logBin (D : ℝ) (q : ℕ) : Finset ℕ :=
  Finset.Ioc (Nat.floor (D * Real.exp (-((q + 1 : ℕ) : ℝ))))
    (Nat.floor (D * Real.exp (-(q : ℝ))))

lemma mem_logBin_iff {D : ℝ} (hD : 0 ≤ D) {q a : ℕ} :
    a ∈ logBin D q ↔
      D * Real.exp (-((q + 1 : ℕ) : ℝ)) < (a : ℝ) ∧ (a : ℝ) ≤ D * Real.exp (-(q : ℝ)) := by
  unfold logBin
  rw [Finset.mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]

lemma logBin_eq_filter {D : ℝ} {q : ℕ} (hlo : 1 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ))) :
    logBin D q =
      (Finset.Icc 1 (Nat.floor (D * Real.exp (-(q : ℝ))))).filter
        (fun a : ℕ => D * Real.exp (-((q + 1 : ℕ) : ℝ)) < (a : ℝ) ∧
          (a : ℝ) ≤ D * Real.exp (-(q : ℝ))) := by
  have hDpos : 0 < D := by
    by_contra hle; push Not at hle
    have : D * Real.exp (-((q + 1 : ℕ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt (Real.exp_pos _))
    linarith
  ext a
  rw [mem_logBin_iff (le_of_lt hDpos), Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨?_, Nat.le_floor h2⟩, h1, h2⟩
    have : (1 : ℝ) < (a : ℝ) := lt_of_le_of_lt hlo h1
    exact_mod_cast le_of_lt this
  · exact fun h => h.2

lemma logBin_disjoint {D : ℝ} (hD : 0 ≤ D) {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    Disjoint (logBin D q₁) (logBin D q₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [mem_logBin_iff hD] at ha₁ ha₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq : (q₁ + 1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hlt
    have hexp : Real.exp (-(q₂ : ℝ)) ≤ Real.exp (-((q₁ + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hmul : D * Real.exp (-(q₂ : ℝ)) ≤ D * Real.exp (-((q₁ + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp hD
    linarith
  · have hq : (q₂ + 1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hgt
    have hexp : Real.exp (-(q₁ : ℝ)) ≤ Real.exp (-((q₂ + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hmul : D * Real.exp (-(q₁ : ℝ)) ≤ D * Real.exp (-((q₂ + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp hD
    linarith

lemma logBin_gt_of_lt {D : ℝ} (hD : 0 ≤ D) {q₁ q₂ a₁ a₂ : ℕ}
    (hq : q₁ < q₂) (ha₁ : a₁ ∈ logBin D q₁) (ha₂ : a₂ ∈ logBin D q₂) :
    a₂ < a₁ := by
  rw [mem_logBin_iff hD] at ha₁ ha₂
  have hq' : (q₁ + 1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
  have hexp : Real.exp (-(q₂ : ℝ)) ≤ Real.exp (-((q₁ + 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr; push_cast; linarith
  have hmul : D * Real.exp (-(q₂ : ℝ)) ≤ D * Real.exp (-((q₁ + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp hD
  exact_mod_cast (lt_of_le_of_lt ha₂.2 (lt_of_le_of_lt hmul ha₁.1))

/-- Complete bins contained in trimmed stage `j`: `(D^{c_{j+1}+h}, D^{c_j}]`. -/
noncomputable def stageBins {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) (j : Fin r) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.log D) + 2)).filter (fun q =>
    D ^ (S.c j.succ + h) ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) ∧
    D * Real.exp (-(q : ℝ)) ≤ D ^ (S.c j.castSucc))

lemma mem_stageBins_iff {k r : ℕ} {S : FlagSystem k r} {h D : ℝ}
    (hD : 1 < D) (hh : 0 ≤ h) {j : Fin r} {q : ℕ} :
    q ∈ stageBins S h D j ↔
      D ^ (S.c j.succ + h) ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) ∧
      D * Real.exp (-(q : ℝ)) ≤ D ^ (S.c j.castSucc) := by
  unfold stageBins
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun hq => hq.2
  · intro ⟨hlo, hhi⟩
    refine ⟨?_, hlo, hhi⟩
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have h1 : Real.log (D ^ (S.c j.succ + h)) ≤ Real.log (D * Real.exp (-((q + 1 : ℕ) : ℝ))) :=
      Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlo
    rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at h1
    have hc_nn : 0 ≤ S.c j.succ := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have hq_lt : (q : ℝ) < Real.log D := by
      push_cast at h1
      have : 0 ≤ (S.c j.succ + h) * Real.log D := mul_nonneg (by linarith) (le_of_lt hlogD)
      linarith
    have hfl : (q : ℕ) ≤ Nat.floor (Real.log D) := Nat.le_floor (le_of_lt hq_lt)
    omega

lemma stageBins_disjoint {k r : ℕ} (S : FlagSystem k r) {h D : ℝ}
    (hD : 1 < D) (hh : 0 < h) {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
    Disjoint (stageBins S h D j₁) (stageBins S h D j₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [mem_stageBins_iff hD (le_of_lt hh)] at hq₁ hq₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : S.c j₂.castSucc ≤ S.c j₁.succ := flag_c_antitone S (by show j₁.1 + 1 ≤ j₂.1; omega)
    have hpow : D ^ (S.c j₂.castSucc) < D ^ (S.c j₁.succ + h) :=
      Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
    have hexp : D * Real.exp (-((q + 1 : ℕ) : ℝ)) < D * Real.exp (-(q : ℝ)) := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      apply Real.exp_lt_exp.mpr; push_cast; linarith
    linarith
  · have hc : S.c j₁.castSucc ≤ S.c j₂.succ := flag_c_antitone S (by show j₂.1 + 1 ≤ j₁.1; omega)
    have hpow : D ^ (S.c j₁.castSucc) < D ^ (S.c j₂.succ + h) :=
      Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
    have hexp : D * Real.exp (-((q + 1 : ℕ) : ℝ)) < D * Real.exp (-(q : ℝ)) := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      apply Real.exp_lt_exp.mpr; push_cast; linarith
    linarith

lemma stageBins_lt_of_lt {k r : ℕ} (S : FlagSystem k r) {h D : ℝ}
    (hD : 1 < D) (hh : 0 < h) {j₁ j₂ : Fin r} (hlt : j₁ < j₂)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ stageBins S h D j₁) (hq₂ : q₂ ∈ stageBins S h D j₂) :
    q₁ < q₂ := by
  rw [mem_stageBins_iff hD (le_of_lt hh)] at hq₁ hq₂
  have hc : S.c j₂.castSucc ≤ S.c j₁.succ := flag_c_antitone S (by show j₁.1 + 1 ≤ j₂.1; omega)
  have hpow : D ^ (S.c j₂.castSucc) < D ^ (S.c j₁.succ + h) :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
  have hlt_exp : Real.exp (-(q₂ : ℝ)) < Real.exp (-((q₁ + 1 : ℕ) : ℝ)) := by
    have : D * Real.exp (-(q₂ : ℝ)) < D * Real.exp (-((q₁ + 1 : ℕ) : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have h1 : -(q₂ : ℝ) < -((q₁ + 1 : ℕ) : ℝ) := Real.exp_lt_exp.mp hlt_exp
  push_cast at h1
  have : q₁ + 1 < q₂ := by exact_mod_cast (show (q₁ + 1 : ℝ) < (q₂ : ℝ) by linarith)
  omega

/-- All retained complete bins across all stages. -/
noncomputable def allBins {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) : Finset ℕ :=
  Finset.univ.biUnion (stageBins S h D)

lemma mem_allBins_iff {k r : ℕ} {S : FlagSystem k r} {h D : ℝ} {q : ℕ} :
    q ∈ allBins S h D ↔ ∃ j : Fin r, q ∈ stageBins S h D j := by
  simp [allBins]

lemma card_allBins_le {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) :
    (allBins S h D).card ≤ Nat.floor (Real.log D) + 2 := by
  have hsub : allBins S h D ⊆ Finset.range (Nat.floor (Real.log D) + 2) := by
    intro q hq
    rcases mem_allBins_iff.mp hq with ⟨j, hj⟩
    exact (Finset.mem_filter.mp hj).1
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- All integers inside retained complete bins. -/
noncomputable def retainedDomain {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) : Finset ℕ :=
  (allBins S h D).biUnion (logBin D)

/-- Unique stage index of a bin `q ∈ allBins S h D`. -/
noncomputable def binStage {k r : ℕ} [NeZero r] (S : FlagSystem k r) (h D : ℝ) (q : ℕ) : Fin r :=
  if hq : q ∈ allBins S h D then Classical.choose (mem_allBins_iff.mp hq) else ⟨0, NeZero.pos r⟩

lemma mem_stageBins_binStage {k r : ℕ} [NeZero r] {S : FlagSystem k r} {h D : ℝ}
    {q : ℕ} (hq : q ∈ allBins S h D) :
    q ∈ stageBins S h D (binStage S h D q) := by
  simp only [binStage, dif_pos hq]
  exact Classical.choose_spec (mem_allBins_iff.mp hq)

lemma binStage_eq_of_mem {k r : ℕ} [NeZero r] {S : FlagSystem k r} {h D : ℝ}
    (hD : 1 < D) (hh : 0 < h) {j : Fin r} {q : ℕ} (hq : q ∈ stageBins S h D j) :
    binStage S h D q = j := by
  have hall : q ∈ allBins S h D := mem_allBins_iff.mpr ⟨j, hq⟩
  have h1 := mem_stageBins_binStage hall
  by_contra hne
  exact Finset.disjoint_left.mp (stageBins_disjoint S hD hh hne) h1 hq

lemma binStage_mono {k r : ℕ} [NeZero r] {S : FlagSystem k r} {h D : ℝ}
    (hD : 1 < D) (hh : 0 < h) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ allBins S h D) (hq₂ : q₂ ∈ allBins S h D) (hle : q₁ ≤ q₂) :
    binStage S h D q₁ ≤ binStage S h D q₂ := by
  by_contra hgt
  push Not at hgt
  have h1 := mem_stageBins_binStage hq₁
  have h2 := mem_stageBins_binStage hq₂
  have hlt := stageBins_lt_of_lt S hD hh hgt h2 h1
  omega

/-- Unique stage index of an integer `a ∈ retainedDomain S h D`. -/
noncomputable def elemStage {k r : ℕ} [NeZero r] (S : FlagSystem k r) (h D : ℝ) (a : ℕ) : Fin r :=
  if ha : a ∈ retainedDomain S h D then
    binStage S h D (Classical.choose (Finset.mem_biUnion.mp ha))
  else ⟨0, NeZero.pos r⟩

lemma elemStage_eq_binStage {k r : ℕ} [NeZero r] {S : FlagSystem k r} {h D : ℝ}
    (hD : 1 < D) {q a : ℕ} (hq : q ∈ allBins S h D) (ha : a ∈ logBin D q) :
    elemStage S h D a = binStage S h D q := by
  have hmem : a ∈ retainedDomain S h D := Finset.mem_biUnion.mpr ⟨q, hq, ha⟩
  simp only [elemStage, dif_pos hmem]
  have hspec := Classical.choose_spec (Finset.mem_biUnion.mp hmem)
  have hEq : Classical.choose (Finset.mem_biUnion.mp hmem) = q := by
    by_contra hne
    exact Finset.disjoint_left.mp (logBin_disjoint (by linarith) hne) hspec.2 ha
  rw [hEq]

/-! ## Quantitative size, harmonic, and deletion estimates on complete bins -/

lemma mul_exp_neg_eq (D : ℝ) (q : ℕ) :
    D * Real.exp (-(q : ℝ)) = Real.exp 1 * (D * Real.exp (-((q + 1 : ℕ) : ℝ))) := by
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; push_cast; ring

lemma exp_neg_one_lt : Real.exp (-1) < 2 / 5 := by
  have h1 : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hle : Real.exp 1 - ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / m.factorial ≤
      |(1 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) :=
    le_trans (le_abs_self _) h
  simp [Finset.sum_range_succ, Nat.factorial] at hle
  linarith

lemma logBin_bounds {D : ℝ} {q : ℕ} (hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ))) :
    (∀ a ∈ logBin D q, 8 ≤ a) ∧
    (∀ a ∈ logBin D q, 2 ≤ a) ∧
    (1 / 4 : ℝ) * (D * Real.exp (-(q : ℝ))) ≤ ((logBin D q).card : ℝ) ∧
    (D * Real.exp (-(q : ℝ)) - 1) / (D * Real.exp (-((q + 1 : ℕ) : ℝ)) - 1) ≤ 4 := by
  have hDpos : 0 < D := by
    by_contra hle; push Not at hle
    have : D * Real.exp (-((q + 1 : ℕ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt (Real.exp_pos _))
    linarith
  set L := D * Real.exp (-((q + 1 : ℕ) : ℝ))
  set U := D * Real.exp (-(q : ℝ))
  have hUL : U = Real.exp 1 * L := mul_exp_neg_eq D q
  have hLU : L = Real.exp (-1) * U := by
    rw [hUL, ← mul_assoc, ← Real.exp_add]; norm_num
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    linarith
  have he2 : Real.exp 1 < 3 := exp_one_lt_three
  have hU_ge : 16 ≤ U := by nlinarith
  have ha8 : ∀ a ∈ logBin D q, 8 ≤ a := by
    intro a ha
    rw [mem_logBin_iff (le_of_lt hDpos)] at ha
    exact_mod_cast le_of_lt (lt_of_le_of_lt hlo ha.1)
  have ha2 : ∀ a ∈ logBin D q, 2 ≤ a := fun a ha => le_trans (by norm_num) (ha8 a ha)
  have hcard : (1 / 4 : ℝ) * U ≤ ((logBin D q).card : ℝ) := by
    unfold logBin
    rw [Nat.card_Ioc]
    have hfl_le : Nat.floor L ≤ Nat.floor U := Nat.floor_mono (by nlinarith)
    rw [Nat.cast_sub hfl_le]
    have hU_fl : U - 1 < (Nat.floor U : ℝ) := Nat.sub_one_lt_floor U
    have hL_fl : (Nat.floor L : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hL_bound : L < (2 / 5 : ℝ) * U := by
      rw [hLU]; exact mul_lt_mul_of_pos_right exp_neg_one_lt (by linarith)
    linarith
  have hrat : (U - 1) / (L - 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨ha8, ha2, hcard, hrat⟩

lemma logBin_harmonic_ge {D : ℝ} {q : ℕ} (hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ))) :
    1 - 2 / (D * Real.exp (-((q + 1 : ℕ) : ℝ))) ≤ ∑ a ∈ logBin D q, (a : ℝ)⁻¹ := by
  set L := D * Real.exp (-((q + 1 : ℕ) : ℝ))
  set U := D * Real.exp (-(q : ℝ))
  have hUL : U = Real.exp 1 * L := mul_exp_neg_eq D q
  have hle : L ≤ U := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hge := harmonic_sum_Ioc_ge (A := L) (B := U) (by linarith) hle
  rw [← logBin_eq_filter (by linarith)] at hge
  have hlog : Real.log (U / L) = 1 := by
    rw [hUL, mul_div_cancel_right₀ _ (by linarith), Real.log_exp]
  rw [hlog] at hge
  exact hge

lemma logBin_harmonic_le {D : ℝ} {q : ℕ} (hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ))) :
    ∑ a ∈ logBin D q, (a : ℝ)⁻¹ ≤ 2 := by
  set L := D * Real.exp (-((q + 1 : ℕ) : ℝ))
  set U := D * Real.exp (-(q : ℝ))
  have hUL : U = Real.exp 1 * L := mul_exp_neg_eq D q
  have hle : L ≤ U := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have hupper := harmonic_sum_Ioc_le (A := L) (B := U) (by linarith) hle
  rw [← logBin_eq_filter (by linarith)] at hupper
  have hlog : Real.log (U / L) = 1 := by
    rw [hUL, mul_div_cancel_right₀ _ (by linarith), Real.log_exp]
  rw [hlog] at hupper
  have hinv : 1 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- Explicit deletion ratio on a complete bin `logBin D q` when `2 * h ≤ card`. -/
lemma logBin_deletion_bound {D : ℝ} {q h m : ℕ}
    (hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)))
    (hmh : m ≤ h) (hhgood : 2 * h ≤ (logBin D q).card) :
    (oddsWeight (Nat.floor (D * Real.exp (-((q + 1 : ℕ) : ℝ))) + 1)) ^ m *
      (binZ (logBin D q) (h - m) / binZ (logBin D q) h) ≤
      (36 * (h : ℝ) / (D * Real.exp (-(q : ℝ)))) ^ m := by
  have ⟨_, ha2, hcard, hrat⟩ := logBin_bounds hlo
  set L := D * Real.exp (-((q + 1 : ℕ) : ℝ))
  set U := D * Real.exp (-(q : ℝ))
  set J := logBin D q
  set aMin := Nat.floor L + 1
  set aMax := Nat.floor U
  have hUL : U = Real.exp 1 * L := mul_exp_neg_eq D q
  have hLU_le : L ≤ U := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  have haMin2 : 2 ≤ aMin := by have : 8 ≤ Nat.floor L := Nat.le_floor hlo; omega
  have haMax2 : 2 ≤ aMax := by
    have : 8 ≤ Nat.floor L := Nat.le_floor hlo
    have : Nat.floor L ≤ Nat.floor U := Nat.floor_mono hLU_le
    omega
  have hwmin : ∀ a ∈ J, oddsWeight aMax ≤ oddsWeight a := fun a ha =>
    oddsWeight_anti (ha2 a ha) (Finset.mem_Ioc.mp ha).2
  have hwmax : ∀ a ∈ J, oddsWeight a ≤ oddsWeight aMin := fun a ha =>
    oddsWeight_anti haMin2 (Finset.mem_Ioc.mp ha).1
  have hdel := bin_deletion_ratio ha2 (oddsWeight_pos haMax2) hwmin hwmax hmh hhgood
  refine le_trans hdel ?_
  apply pow_le_pow_left₀
  · have hw1 : 0 < oddsWeight aMin := oddsWeight_pos haMin2
    have hw2 : 0 < oddsWeight aMax := oddsWeight_pos haMax2
    positivity
  · have hratio : oddsWeight aMin / oddsWeight aMax ≤ 4 := by
      unfold oddsWeight
      have hmin_ge : L - 1 ≤ (aMin : ℝ) - 1 := by
        have := Nat.lt_floor_add_one L; push_cast [aMin]; linarith
      have hmax_le : (aMax : ℝ) - 1 ≤ U - 1 := by
        have := Nat.floor_le (a := U) (by linarith); linarith
      rw [inv_div_inv]
      calc ((aMax : ℝ) - 1) / ((aMin : ℝ) - 1)
          ≤ (U - 1) / (L - 1) := div_le_div₀ (by linarith) hmax_le (by linarith) hmin_ge
        _ ≤ 4 := hrat
    have hUpos : 0 < U := by linarith
    have hJpos : (0 : ℝ) < (J.card : ℝ) := by linarith
    calc 2 * (oddsWeight aMin / oddsWeight aMax) * (h : ℝ) / (J.card : ℝ)
        ≤ (2 * 4 * (h : ℝ)) / ((1 / 4 : ℝ) * U) := by
          apply div_le_div₀ (by positivity)
          · have : 0 ≤ (h : ℝ) := Nat.cast_nonneg h; nlinarith
          · positivity
          · exact hcard
      _ = 32 * (h : ℝ) / U := by ring
      _ ≤ 36 * (h : ℝ) / U := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hUpos)
          linarith [Nat.cast_nonneg (α := ℝ) h]

/-! ## The good event `G(D)` and its probability -/

/-- Good event `G(D)`: every retained complete bin has at most half its integers in `A`. -/
def goodEvent {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) : Set (ℕ → Bool) :=
  {ω | ∀ q ∈ allBins S h D, 2 * binCount (logBin D q) ω ≤ (logBin D q).card}

lemma measurableSet_goodEvent {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) :
    MeasurableSet (goodEvent S h D) := by
  have hInter : goodEvent S h D =
      ⋂ q ∈ (allBins S h D : Set ℕ),
        {ω : ℕ → Bool | 2 * binCount (logBin D q) ω ≤ (logBin D q).card} := by
    ext ω; simp [goodEvent]
  rw [hInter]
  refine MeasurableSet.biInter (Finset.countable_toSet _) (fun q _ => ?_)
  let P : (logBin D q → Bool) → Prop :=
    fun f => 2 * (Finset.univ.filter (fun x : logBin D q => f x)).card ≤ (logBin D q).card
  have hpred : {ω : ℕ → Bool | 2 * binCount (logBin D q) ω ≤ (logBin D q).card} =
      {ω | P ((logBin D q).restrict ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, binCount, P, Finset.restrict]
    have hcard_eq : ((logBin D q).filter (fun a => ω a)).card =
        (Finset.univ.filter (fun x : logBin D q => ω x.1)).card := by
      refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
      · intro a ha; simp [(Finset.mem_filter.mp ha).2]
      · intro _ _ _ _ heq; exact congrArg Subtype.val heq
      · intro x hx; exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    rw [hcard_eq]; rfl
  rw [hpred]
  exact measurableSet_restrict_pred (logBin D q) P

lemma fgkMeasure_goodEvent_compl_le {k r : ℕ} (S : FlagSystem k r) {h D : ℝ}
    (hD : 1 < D) (hh : 0 ≤ h) (hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h)) :
    (fgkMeasure (goodEvent S h D)ᶜ).toReal ≤
      16 * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) / D ^ (S.c (Fin.last r) + h) := by
  have hcompl : (goodEvent S h D)ᶜ =
      ⋃ q ∈ (allBins S h D : Set ℕ),
        {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω} := by
    ext ω; simp [goodEvent]
  rw [hcompl]
  have hle_sum : fgkMeasure (⋃ q ∈ (allBins S h D : Set ℕ),
        {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω}) ≤
      ∑ q ∈ allBins S h D,
        fgkMeasure {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω} :=
    measure_biUnion_finset_le _ _
  have htoReal : (fgkMeasure (⋃ q ∈ (allBins S h D : Set ℕ),
        {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω})).toReal ≤
      ∑ q ∈ allBins S h D,
        (fgkMeasure {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω}).toReal := by
    rw [← ENNReal.toReal_sum (fun q _ => measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun q _ => measure_ne_top _ _)) hle_sum
  refine le_trans htoReal ?_
  have hbin_bound : ∀ q ∈ allBins S h D,
      (fgkMeasure {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω}).toReal ≤
        16 / D ^ (S.c (Fin.last r) + h) := by
    intro q hq
    rcases mem_allBins_iff.mp hq with ⟨j, hj⟩
    have hq_spec := (mem_stageBins_iff hD hh).mp hj
    have hc_le : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
    have hpow_le : D ^ (S.c (Fin.last r) + h) ≤ D ^ (S.c j.succ + h) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) (by linarith)
    have hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := le_trans hD_big (le_trans hpow_le hq_spec.1)
    have ⟨_, ha2, hcard, _⟩ := logBin_bounds hlo
    have ha1 : ∀ a ∈ logBin D q, 1 ≤ a := fun a ha => le_trans (by norm_num) (ha2 a ha)
    have hE := fgk_integral_binCount ha1
    have hharm := logBin_harmonic_le hlo
    set Eset : Set (ℕ → Bool) := {ω | (logBin D q).card < 2 * binCount (logBin D q) ω}
    have hEm : MeasurableSet Eset := by
      let P : (logBin D q → Bool) → Prop :=
        fun f => (logBin D q).card < 2 * (Finset.univ.filter (fun x : logBin D q => f x)).card
      have hpred : Eset = {ω | P ((logBin D q).restrict ω)} := by
        ext ω; simp only [Eset, Set.mem_ofPred_eq, binCount, P, Finset.restrict]
        have hceq : ((logBin D q).filter (fun a => ω a)).card =
            (Finset.univ.filter (fun x : logBin D q => ω x.1)).card := by
          refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
          · intro a ha; simp [(Finset.mem_filter.mp ha).2]
          · intro _ _ _ _ heq; exact congrArg Subtype.val heq
          · intro x hx; exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
        rw [hceq]; rfl
      rw [hpred]; exact measurableSet_restrict_pred (logBin D q) P
    have hInt_ind : Integrable (Eset.indicator (fun _ => ((logBin D q).card : ℝ))) fgkMeasure :=
      (integrable_const _).indicator hEm
    have hInt_cnt : Integrable (fun ω => 2 * (binCount (logBin D q) ω : ℝ)) fgkMeasure := by
      have hbdd : ∀ ω, ‖2 * (binCount (logBin D q) ω : ℝ)‖ ≤ 2 * ((logBin D q).card : ℝ) := by
        intro ω; rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact Finset.card_filter_le _ _
      have hm : Measurable (fun ω => 2 * (binCount (logBin D q) ω : ℝ)) := by
        have hEq : (fun ω : ℕ → Bool => 2 * (binCount (logBin D q) ω : ℝ)) =
            (fun f : logBin D q → Bool =>
              2 * ((Finset.univ.filter (fun x : logBin D q => f x)).card : ℝ)) ∘
            (fun ω (x : logBin D q) => ω x.1) := by
          ext ω; simp only [Function.comp_apply, binCount]; congr 2
          refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
          · intro a ha; simp [(Finset.mem_filter.mp ha).2]
          · intro _ _ _ _ heq; exact congrArg Subtype.val heq
          · intro x hx; exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
        rw [hEq]
        exact (measurable_of_finite _).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      exact Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbdd)
    have hle_int : ∫ ω, Eset.indicator (fun _ => ((logBin D q).card : ℝ)) ω ∂fgkMeasure ≤
        ∫ ω, 2 * (binCount (logBin D q) ω : ℝ) ∂fgkMeasure := by
      apply integral_mono hInt_ind hInt_cnt
      intro ω
      by_cases hω : ω ∈ Eset
      · rw [Set.indicator_of_mem hω]
        have hlt : ((logBin D q).card : ℝ) < 2 * (binCount (logBin D q) ω : ℝ) := by
          exact_mod_cast hω
        linarith
      · rw [Set.indicator_of_notMem hω]; positivity
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, Measure.real,
      integral_const_mul, hE] at hle_int
    have hUpos : 0 < D * Real.exp (-(q : ℝ)) := by
      have : D * Real.exp (-((q + 1 : ℕ) : ℝ)) < D * Real.exp (-(q : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ (by linarith)
        apply Real.exp_lt_exp.mpr; push_cast; linarith
      linarith
    have hcard_pos : (0 : ℝ) < ((logBin D q).card : ℝ) := by linarith
    have hprob : (fgkMeasure Eset).toReal ≤ 4 / ((logBin D q).card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]; linarith
    have hcard_lb : (1 / 4 : ℝ) * D ^ (S.c (Fin.last r) + h) ≤ ((logBin D q).card : ℝ) := by
      have h1 : D ^ (S.c (Fin.last r) + h) ≤ D * Real.exp (-(q : ℝ)) := by
        have h2 : D * Real.exp (-((q + 1 : ℕ) : ℝ)) ≤ D * Real.exp (-(q : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.exp_le_exp.mpr; push_cast; linarith
        linarith
      linarith
    calc (fgkMeasure Eset).toReal
        ≤ 4 / ((logBin D q).card : ℝ) := hprob
      _ ≤ 4 / ((1 / 4 : ℝ) * D ^ (S.c (Fin.last r) + h)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcard_lb
      _ = 16 / D ^ (S.c (Fin.last r) + h) := by ring
  calc ∑ q ∈ allBins S h D,
        (fgkMeasure {ω : ℕ → Bool | (logBin D q).card < 2 * binCount (logBin D q) ω}).toReal
      ≤ ∑ _q ∈ allBins S h D, (16 / D ^ (S.c (Fin.last r) + h)) := Finset.sum_le_sum hbin_bound
    _ = ((allBins S h D).card : ℝ) * (16 / D ^ (S.c (Fin.last r) + h)) := by simp
    _ ≤ ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) * (16 / D ^ (S.c (Fin.last r) + h)) := by
        gcongr; exact_mod_cast card_allBins_le S h D
    _ = 16 * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) / D ^ (S.c (Fin.last r) + h) := by ring

/-! ## Sum-class PMF and `(1 + ε)`-moment on a retained realization -/

/-- The retained subset of `ω` inside complete bins. -/
noncomputable def retainedSet {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) (ω : ℕ → Bool) : Finset ℕ :=
  (retainedDomain S h D).filter (fun a => ω a)

/-- Product probability weight of a label assignment `θ : A → (Fin k → Bool)`. -/
noncomputable def wordWeight {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (θ : A → (Fin k → Bool)) : ℝ :=
  ∏ a : A, S.μ (stageFn a.1) (θ a)

lemma wordWeight_nonneg {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (θ : A → (Fin k → Bool)) :
    0 ≤ wordWeight S stageFn A θ :=
  Finset.prod_nonneg (fun _ _ => S.hμ_nonneg _ _)

lemma sum_wordWeight_eq_one {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) :
    ∑ θ : A → (Fin k → Bool), wordWeight S stageFn A θ = 1 := by
  unfold wordWeight
  rw [← Fintype.prod_sum (fun (a : A) (b : Fin k → Bool) => S.μ (stageFn a.1) b)]
  simp [S.hμ_sum]

/-- Weighted sum vector `∑_{a ∈ A} a · θ(a) ∈ ℚ^k`. -/
def wordSum {k : ℕ} (A : Finset ℕ) (θ : A → (Fin k → Bool)) : Fin k → ℚ :=
  ∑ a : A, (a.1 : ℚ) • boolToRat (θ a)

/-- Weighted sum class modulo `⟨1⟩ = diagSubspace k`. -/
noncomputable def wordClass {k : ℕ} (A : Finset ℕ) (θ : A → (Fin k → Bool)) :
    (Fin k → ℚ) ⧸ diagSubspace k :=
  Submodule.Quotient.mk (wordSum A θ)

/-- Law `r_A(x)` of `wordClass A θ` under `wordWeight`. -/
noncomputable def sumClassPMF {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (x : (Fin k → ℚ) ⧸ diagSubspace k) : ℝ :=
  ∑ θ : A → (Fin k → Bool), if wordClass A θ = x then wordWeight S stageFn A θ else 0

lemma sumClassPMF_nonneg {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (x : (Fin k → ℚ) ⧸ diagSubspace k) :
    0 ≤ sumClassPMF S stageFn A x := by
  apply Finset.sum_nonneg; intro θ _
  split_ifs
  · exact wordWeight_nonneg S stageFn A θ
  · exact le_rfl

/-- The `(1 + ε)`-moment `∑_x r_A(x)^{1 + ε}` written directly as a `θ`-sum. -/
noncomputable def sumMoment {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (ε : ℝ) : ℝ :=
  ∑ θ : A → (Fin k → Bool),
    wordWeight S stageFn A θ * (sumClassPMF S stageFn A (wordClass A θ)) ^ ε

lemma sumMoment_nonneg {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (ε : ℝ) :
    0 ≤ sumMoment S stageFn A ε :=
  Finset.sum_nonneg (fun θ _ =>
    mul_nonneg (wordWeight_nonneg S stageFn A θ) (Real.rpow_nonneg (sumClassPMF_nonneg S stageFn A _) _))

lemma sumMoment_eq_sum_rpow {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    sumMoment S stageFn A ε =
      ∑ x ∈ (Finset.univ : Finset (A → (Fin k → Bool))).image (wordClass A),
        (sumClassPMF S stageFn A x) ^ (1 + ε) := by
  unfold sumMoment
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordClass A)
    (t := (Finset.univ : Finset (A → (Fin k → Bool))).image (wordClass A))
    (fun θ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : ∑ θ ∈ Finset.univ.filter (fun θ => wordClass A θ = x),
      wordWeight S stageFn A θ * (sumClassPMF S stageFn A (wordClass A θ)) ^ ε =
      (∑ θ ∈ Finset.univ.filter (fun θ => wordClass A θ = x), wordWeight S stageFn A θ) *
      (sumClassPMF S stageFn A x) ^ ε := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun θ hθ => ?_)
    rw [(Finset.mem_filter.mp hθ).2]
  rw [h1]
  have h2 : ∑ θ ∈ Finset.univ.filter (fun θ => wordClass A θ = x), wordWeight S stageFn A θ =
      sumClassPMF S stageFn A x := by
    unfold sumClassPMF; rw [Finset.sum_filter]
  rw [h2]
  have hnn := sumClassPMF_nonneg S stageFn A x
  by_cases h0 : sumClassPMF S stageFn A x = 0
  · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
  · have hpos : 0 < sumClassPMF S stageFn A x := lt_of_le_of_ne hnn (Ne.symm h0)
    rw [Real.rpow_add hpos, Real.rpow_one]

/-! ## Difference-spanned flag chains and greedy pivot extraction -/

/-- All difference vectors `b' - b ∈ {-1, 0, 1}^k` over `ℚ`. -/
def diffVectors (k : ℕ) : Finset (Fin k → ℚ) :=
  ((Finset.univ : Finset (Fin k → Bool)) ×ˢ (Finset.univ : Finset (Fin k → Bool))).image
    (fun p => boolToRat p.2 - boolToRat p.1)

lemma mem_diffVectors {k : ℕ} (b b' : Fin k → Bool) :
    boolToRat b' - boolToRat b ∈ diffVectors k :=
  Finset.mem_image.mpr ⟨(b, b'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩

/-- The `p`-th moment coset factor `η(ε, j, W) = ∑_{C mod W} μ_j(C)^{1 + ε}`. -/
noncomputable def cosetMoment {k r : ℕ} (S : FlagSystem k r) (ε : ℝ) (j : Fin r)
    (W : Submodule ℚ (Fin k → ℚ)) : ℝ :=
  ∑ C ∈ boolCosets W, (cosetMass (S.μ j) W C) ^ (1 + ε)

lemma cosetMoment_nonneg {k r : ℕ} (S : FlagSystem k r) (ε : ℝ) (j : Fin r)
    (W : Submodule ℚ (Fin k → ℚ)) :
    0 ≤ cosetMoment S ε j W :=
  Finset.sum_nonneg (fun C _ => Real.rpow_nonneg (cosetMass_nonneg (S.hμ_nonneg j) W C) _)

lemma cosetMoment_le_one {k r : ℕ} (S : FlagSystem k r) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin r)
    (W : Submodule ℚ (Fin k → ℚ)) :
    cosetMoment S ε j W ≤ 1 := by
  unfold cosetMoment
  calc ∑ C ∈ boolCosets W, (cosetMass (S.μ j) W C) ^ (1 + ε)
      ≤ ∑ C ∈ boolCosets W, cosetMass (S.μ j) W C := by
        refine Finset.sum_le_sum (fun C _ => ?_)
        have h0 := cosetMass_nonneg (S.hμ_nonneg j) W C
        have h1 := cosetMass_le_one (S.hμ_nonneg j) (S.hμ_sum j) W C
        by_cases hC : cosetMass (S.μ j) W C = 0
        · rw [hC, Real.zero_rpow (by linarith)]
        · have hpos : 0 < cosetMass (S.μ j) W C := lt_of_le_of_ne h0 (Ne.symm hC)
          calc (cosetMass (S.μ j) W C) ^ (1 + ε)
              ≤ (cosetMass (S.μ j) W C) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hpos h1 (by linarith)
            _ = cosetMass (S.μ j) W C := Real.rpow_one _
    _ = 1 := by rw [sum_cosetMass_eq, S.hμ_sum j]

lemma sum_mu_mul_cosetMass_rpow {k r : ℕ} (S : FlagSystem k r) {ε : ℝ} (hε : 0 < ε) (j : Fin r)
    (W : Submodule ℚ (Fin k → ℚ)) :
    ∑ b : Fin k → Bool,
      S.μ j b * (∑ b' : Fin k → Bool,
        if boolToRat b' - boolToRat b ∈ W then S.μ j b' else 0) ^ ε =
      cosetMoment S ε j W := by
  have hinner : ∀ b : Fin k → Bool,
      (∑ b' : Fin k → Bool, if boolToRat b' - boolToRat b ∈ W then S.μ j b' else 0) =
      cosetMass (S.μ j) W (Submodule.Quotient.mk (boolToRat b)) := by
    intro b
    unfold cosetMass
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    have hiff : boolToRat b' - boolToRat b ∈ W ↔
        Submodule.Quotient.mk (p := W) (boolToRat b') = Submodule.Quotient.mk (boolToRat b) := by
      rw [Submodule.Quotient.eq]
    simp only [hiff]
  simp_rw [hinner]
  unfold cosetMoment
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun b : Fin k → Bool => (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W))
    (t := boolCosets W)
    (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  have h1 : ∑ b ∈ Finset.univ.filter (fun b => Submodule.Quotient.mk (p := W) (boolToRat b) = C),
      S.μ j b * (cosetMass (S.μ j) W (Submodule.Quotient.mk (boolToRat b))) ^ ε =
      (∑ b ∈ Finset.univ.filter (fun b => Submodule.Quotient.mk (p := W) (boolToRat b) = C),
        S.μ j b) * (cosetMass (S.μ j) W C) ^ ε := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [(Finset.mem_filter.mp hb).2]
  rw [h1]
  have h2 : ∑ b ∈ Finset.univ.filter (fun b => Submodule.Quotient.mk (p := W) (boolToRat b) = C),
      S.μ j b = cosetMass (S.μ j) W C := by
    unfold cosetMass; rw [Finset.sum_filter]
  rw [h2]
  have hnn := cosetMass_nonneg (S.hμ_nonneg j) W C
  by_cases h0 : cosetMass (S.μ j) W C = 0
  · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
  · have hpos : 0 < cosetMass (S.μ j) W C := lt_of_le_of_ne hnn (Ne.symm h0)
    rw [Real.rpow_add hpos, Real.rpow_one]

/-- A strictly increasing chain of difference-spanned subspaces `W₀ = ⟨1⟩ < W₁ < ... < W_s ≤ V_r`. -/
structure DiffChain {k r : ℕ} (S : FlagSystem k r) (s : ℕ) where
  W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)
  hW0 : W 0 = diagSubspace k
  hW_le_top : W (Fin.last s) ≤ S.V (Fin.last r)
  hW_step : ∀ i : Fin s, ∃ v ∈ diffVectors k,
    v ∉ W i.castSucc ∧ W i.succ = W i.castSucc ⊔ Submodule.span ℚ {v}

lemma DiffChain.mono {k r s : ℕ} {S : FlagSystem k r} (C : DiffChain S s) : Monotone C.W := by
  have aux : ∀ d : ℕ, ∀ x : Fin (s + 1), (hx : x.1 + d < s + 1) →
      C.W x ≤ C.W ⟨x.1 + d, hx⟩ := by
    intro d
    induction d with
    | zero => intro x _; exact le_rfl
    | succ d ih =>
      intro x hx
      have hx' : x.1 + d < s + 1 := by omega
      have hi : x.1 + d < s := by omega
      rcases C.hW_step ⟨x.1 + d, hi⟩ with ⟨v, _, _, hEq⟩
      refine le_trans (ih x hx') ?_
      change C.W (⟨x.1 + d, hi⟩ : Fin s).castSucc ≤ C.W (⟨x.1 + d, hi⟩ : Fin s).succ
      rw [hEq]; exact le_sup_left
  intro a b hab
  have hres := aux (b.1 - a.1) a (by omega)
  have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (s + 1)) = b := by
    ext; change a.1 + (b.1 - a.1) = b.1; exact Nat.add_sub_cancel' hab
  rwa [hEq] at hres

lemma DiffChain.finrank_eq {k r s : ℕ} (hk : 0 < k) {S : FlagSystem k r} (C : DiffChain S s)
    (i : Fin (s + 1)) :
    Module.finrank ℚ (C.W i) = 1 + i.1 := by
  induction i using Fin.induction with
  | zero =>
    rw [C.hW0, finrank_diagSubspace hk]; rfl
  | succ i ih =>
    rcases C.hW_step i with ⟨v, _, hv, hEq⟩
    rw [hEq, Submodule.finrank_sup_span_singleton hv, ih]
    simp [add_assoc]

lemma DiffChain.len_le {k r s : ℕ} (hk : 0 < k) {S : FlagSystem k r} (C : DiffChain S s) :
    s ≤ Module.finrank ℚ (S.V (Fin.last r)) - 1 := by
  have h1 := C.finrank_eq hk (Fin.last s)
  have h2 : Module.finrank ℚ (C.W (Fin.last s)) ≤ Module.finrank ℚ (S.V (Fin.last r)) :=
    Submodule.finrank_mono C.hW_le_top
  simp at h1; omega

/-- Finite enumeration of all `DiffChain S s`. -/
noncomputable def validChainsFinset {k r : ℕ} (S : FlagSystem k r) (s : ℕ) :
    Finset (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) :=
  ((Fintype.piFinset (fun _ : Fin s => diffVectors k)).image
    (fun (vs : Fin s → (Fin k → ℚ)) (i : Fin (s + 1)) =>
      diagSubspace k ⊔ Submodule.span ℚ ((fun j : Fin s => vs j) '' {j : Fin s | j.1 < i.1}))).filter
    (fun W => W 0 = diagSubspace k ∧ W (Fin.last s) ≤ S.V (Fin.last r) ∧
      ∀ i : Fin s, ∃ v ∈ diffVectors k,
        v ∉ W i.castSucc ∧ W i.succ = W i.castSucc ⊔ Submodule.span ℚ {v})

lemma mem_validChainsFinset_iff {k r : ℕ} (S : FlagSystem k r) (s : ℕ)
    (W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) :
    W ∈ validChainsFinset S s ↔
      W 0 = diagSubspace k ∧ W (Fin.last s) ≤ S.V (Fin.last r) ∧
      ∀ i : Fin s, ∃ v ∈ diffVectors k,
        v ∉ W i.castSucc ∧ W i.succ = W i.castSucc ⊔ Submodule.span ℚ {v} := by
  unfold validChainsFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro ⟨hW0, hWtop, hstep⟩
    refine ⟨?_, hW0, hWtop, hstep⟩
    choose vs hvs_mem hvs_nmem hvs_eq using hstep
    rw [Finset.mem_image]
    refine ⟨vs, Fintype.mem_piFinset.mpr hvs_mem, ?_⟩
    funext i
    induction i using Fin.induction with
    | zero => rw [hW0]; simp
    | succ i ih =>
      rw [hvs_eq i, ← ih]
      have hset : {j : Fin s | j.1 < i.succ.1} = insert i {j : Fin s | j.1 < i.castSucc.1} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.val_succ, Fin.val_castSucc]
        constructor
        · intro hlt
          by_cases hEq : j.1 = i.1
          · left; exact Fin.ext hEq
          · right; omega
        · rintro (rfl | hlt) <;> omega
      rw [hset, Set.image_insert_eq, Submodule.span_insert, sup_assoc]
      congr 1; rw [sup_comm]

/-- Greedy pivot extraction from `v : Fin N → (Fin k → ℚ)`. -/
noncomputable def greedyExtractAux {k : ℕ} :
    ∀ {N : ℕ}, (Fin N → (Fin k → ℚ)) →
      Submodule ℚ (Fin k → ℚ) × List (Fin N) × List (Submodule ℚ (Fin k → ℚ))
  | 0, _ => (diagSubspace k, [], [diagSubspace k])
  | N + 1, v =>
    let res := greedyExtractAux (fun i : Fin N => v i.castSucc)
    let U := res.1
    let τs := res.2.1.map Fin.castSucc
    let Ws := res.2.2
    let vn := v (Fin.last N)
    if vn ∈ U then
      (U, τs, Ws)
    else
      let U' := U ⊔ Submodule.span ℚ {vn}
      (U', τs ++ [Fin.last N], Ws ++ [U'])

lemma greedyExtractAux_length {k : ℕ} :
    ∀ {N : ℕ} (v : Fin N → (Fin k → ℚ)),
      (greedyExtractAux v).2.2.length = (greedyExtractAux v).2.1.length + 1 := by
  intro N
  induction N with
  | zero => intro _; simp [greedyExtractAux]
  | succ N ih =>
    intro v
    dsimp only [greedyExtractAux]
    split_ifs <;> simp [ih]

lemma greedyExtractAux_spec {k : ℕ} :
    ∀ {N : ℕ} (v : Fin N → (Fin k → ℚ)),
      let res := greedyExtractAux v
      let U := res.1
      let τs := res.2.1
      let Ws := res.2.2
      Ws.head? = some (diagSubspace k) ∧
      Ws.getLast? = some U ∧
      List.Pairwise (· < ·) τs ∧
      (∀ (i : ℕ) (hi : i < τs.length),
        v (τs[i]) ∉ Ws[i]'(by have := greedyExtractAux_length v; dsimp [Ws, τs, res] at *; omega) ∧
        Ws[i + 1]'(by have := greedyExtractAux_length v; dsimp [Ws, τs, res] at *; omega) =
          Ws[i]'(by have := greedyExtractAux_length v; dsimp [Ws, τs, res] at *; omega) ⊔
            Submodule.span ℚ {v (τs[i])}) ∧
      (∀ t : Fin N,
        let idx := (τs.filter (fun τ => decide (τ < t))).length
        (∀ h : idx < τs.length, τs[idx] ≠ t) →
        v t ∈ Ws[idx]'(by
          have h1 := greedyExtractAux_length v
          have h2 : idx ≤ τs.length := List.length_filter_le _ _
          dsimp [Ws, τs, res] at *; omega)) := by
  intro N
  induction N with
  | zero => intro v; simp [greedyExtractAux]
  | succ N ih =>
    intro v
    set v0 : Fin N → (Fin k → ℚ) := fun i => v i.castSucc
    have hlen0 := greedyExtractAux_length v0
    have h0 := ih v0
    dsimp only at h0
    set res0 := greedyExtractAux v0
    set U0 := res0.1
    set τs0 := res0.2.1
    set Ws0 := res0.2.2
    obtain ⟨hhead0, hlast0, hp0, hstep0, hnonpiv0⟩ := h0
    have hne0 : Ws0 ≠ [] := by intro h; simp [h] at hlen0
    have hU0_last : Ws0[τs0.length]'(by omega) = U0 := by
      have := List.getLast?_eq_some_getLast hne0
      rw [hlast0] at this
      have hEq := Option.some.inj this
      rw [hEq, List.getLast_eq_getElem]
      congr 1; omega
    dsimp only [greedyExtractAux]
    split_ifs with hmem
    · dsimp only
      refine ⟨hhead0, hlast0, ?_, ?_, ?_⟩
      · exact List.pairwise_map.mpr (hp0.imp (fun {a b} hab => Fin.castSucc_lt_castSucc_iff.mpr hab))
      · intro i hi
        have hi0 : i < τs0.length := by simpa [τs0, res0, v0] using hi
        change v ((τs0.map Fin.castSucc)[i]'(by simpa using hi0)) ∉ Ws0[i]'(by omega) ∧
          Ws0[i + 1]'(by omega) = Ws0[i]'(by omega) ⊔
            Submodule.span ℚ {v ((τs0.map Fin.castSucc)[i]'(by simpa using hi0))}
        rw [List.getElem_map]
        exact hstep0 i hi0
      · intro t hnot
        cases t using Fin.lastCases with
        | last =>
          have hfilt : ((τs0.map Fin.castSucc).filter (fun τ => decide (τ < Fin.last N))).length =
              τs0.length := by
            rw [List.filter_map]
            have hall : τs0.filter ((fun τ => decide (τ < Fin.last N)) ∘ Fin.castSucc) = τs0 := by
              apply List.filter_eq_self.mpr; intro x _; simp [Fin.castSucc_lt_last]
            rw [hall, List.length_map]
          change v (Fin.last N) ∈
            Ws0[((τs0.map Fin.castSucc).filter (fun τ => decide (τ < Fin.last N))).length]'(by
              have := List.length_filter_le (fun τ => decide (τ < Fin.last N)) (τs0.map Fin.castSucc)
              rw [List.length_map] at this; omega)
          simp only [hfilt, hU0_last]
          exact hmem
        | cast t0 =>
          have hfilt : ((τs0.map Fin.castSucc).filter (fun τ => decide (τ < t0.castSucc))).length =
              (τs0.filter (fun τ => decide (τ < t0))).length := by
            rw [List.filter_map, List.length_map]
            congr 2
          have hnot0 : ∀ h : (τs0.filter (fun τ => decide (τ < t0))).length < τs0.length,
              τs0[(τs0.filter (fun τ => decide (τ < t0))).length] ≠ t0 := by
            intro h hEq
            have hlt : ((τs0.map Fin.castSucc).filter (fun τ => decide (τ < t0.castSucc))).length <
                (τs0.map Fin.castSucc).length := by rw [hfilt, List.length_map]; exact h
            have h1 := hnot hlt
            apply h1
            change (τs0.map Fin.castSucc)[((τs0.map Fin.castSucc).filter
              (fun τ => decide (τ < t0.castSucc))).length]'hlt = t0.castSucc
            simp only [hfilt, List.getElem_map, hEq]
          change v0 t0 ∈
            Ws0[((τs0.map Fin.castSucc).filter (fun τ => decide (τ < t0.castSucc))).length]'(by
              have := List.length_filter_le (fun τ => decide (τ < t0.castSucc)) (τs0.map Fin.castSucc)
              rw [List.length_map] at this; omega)
          simp only [hfilt]
          exact hnonpiv0 t0 hnot0
    · dsimp only
      set U1 := U0 ⊔ Submodule.span ℚ {v (Fin.last N)}
      set τs1 := τs0.map Fin.castSucc ++ [Fin.last N]
      set Ws1 := Ws0 ++ [U1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (Ws0 ++ [U1]).head? = some (diagSubspace k)
        rw [List.head?_append_of_ne_nil _ hne0]; exact hhead0
      · change (Ws0 ++ [U1]).getLast? = some U1
        simp
      · change List.Pairwise (· < ·) (τs0.map Fin.castSucc ++ [Fin.last N])
        refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · exact List.pairwise_map.mpr
            (hp0.imp (fun {a b} hab => Fin.castSucc_lt_castSucc_iff.mpr hab))
        · intro a ha b hb
          rcases List.mem_map.mp ha with ⟨a0, _, rfl⟩
          rw [List.mem_singleton.mp hb]; exact Fin.castSucc_lt_last a0
      · intro i hi
        have hi' : i < τs0.length + 1 := by simpa [τs0, res0, v0] using hi
        change v (τs1[i]'(by simp [τs1]; omega)) ∉ Ws1[i]'(by simp [Ws1]; omega) ∧
          Ws1[i + 1]'(by simp [Ws1]; omega) = Ws1[i]'(by simp [Ws1]; omega) ⊔
            Submodule.span ℚ {v (τs1[i]'(by simp [τs1]; omega))}
        by_cases hlt : i < τs0.length
        · have h1 : τs1[i]'(by simp [τs1]; omega) = (τs0[i]).castSucc := by
            dsimp only [τs1]
            rw [List.getElem_append_left (by simp; omega), List.getElem_map]
          have h2 : Ws1[i]'(by simp [Ws1]; omega) = Ws0[i]'(by omega) := by
            dsimp only [Ws1]; exact List.getElem_append_left (by omega)
          have h3 : Ws1[i + 1]'(by simp [Ws1]; omega) = Ws0[i + 1]'(by omega) := by
            dsimp only [Ws1]; exact List.getElem_append_left (by omega)
          rw [h1, h2, h3]; exact hstep0 i hlt
        · have hiEq : i = τs0.length := by omega
          subst hiEq
          have h1 : τs1[τs0.length]'(by simp [τs1]) = Fin.last N := by
            dsimp only [τs1]
            rw [List.getElem_append_right (by simp)]
            simp
          have h2 : Ws1[τs0.length]'(by simp [Ws1]; omega) = U0 := by
            dsimp only [Ws1]
            rw [List.getElem_append_left (by omega), hU0_last]
          have h3 : Ws1[τs0.length + 1]'(by simp [Ws1]; omega) = U1 := by
            dsimp only [Ws1]
            rw [List.getElem_append_right (by omega)]
            simp [hlen0]
          rw [h1, h2, h3]; exact ⟨hmem, rfl⟩
      · intro t hnot
        cases t using Fin.lastCases with
        | last =>
          exfalso
          have hfilt : (τs1.filter (fun τ => decide (τ < Fin.last N))).length = τs0.length := by
            simp only [τs1, List.filter_append, List.filter_map, List.length_append, List.length_map]
            have hall : τs0.filter ((fun τ => decide (τ < Fin.last N)) ∘ Fin.castSucc) = τs0 := by
              apply List.filter_eq_self.mpr; intro x _; simp [Fin.castSucc_lt_last]
            simp [hall]
          have hlt : (τs1.filter (fun τ => decide (τ < Fin.last N))).length < τs1.length := by
            rw [hfilt]; simp [τs1]
          have h1 := hnot hlt
          apply h1
          change τs1[(τs1.filter (fun τ => decide (τ < Fin.last N))).length]'hlt = Fin.last N
          simp only [hfilt]
          dsimp only [τs1]
          rw [List.getElem_append_right (by simp)]
          simp
        | cast t0 =>
          have hfilt : (τs1.filter (fun τ => decide (τ < t0.castSucc))).length =
              (τs0.filter (fun τ => decide (τ < t0))).length := by
            simp only [τs1, List.filter_append, List.filter_map, List.length_append, List.length_map]
            have hfalse : ¬(Fin.last N < t0.castSucc) := not_lt.mpr (le_of_lt (Fin.castSucc_lt_last t0))
            simp only [List.filter_cons, decide_eq_false hfalse, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
            congr 2
          have hidx_le : (τs0.filter (fun τ => decide (τ < t0))).length ≤ τs0.length :=
            List.length_filter_le _ _
          have hnot0 : ∀ h : (τs0.filter (fun τ => decide (τ < t0))).length < τs0.length,
              τs0[(τs0.filter (fun τ => decide (τ < t0))).length] ≠ t0 := by
            intro h hEq
            have hlt : (τs1.filter (fun τ => decide (τ < t0.castSucc))).length < τs1.length := by
              rw [hfilt]; simp [τs1]; omega
            have h1 := hnot hlt
            apply h1
            change τs1[(τs1.filter (fun τ => decide (τ < t0.castSucc))).length]'hlt = t0.castSucc
            simp only [hfilt]
            dsimp only [τs1]
            rw [List.getElem_append_left (by rw [List.length_map]; exact h), List.getElem_map, hEq]
          change v0 t0 ∈
            Ws1[(τs1.filter (fun τ => decide (τ < t0.castSucc))).length]'(by
              have := List.length_filter_le (fun τ => decide (τ < t0.castSucc)) τs1
              simp [Ws1, τs1] at *; omega)
          simp only [hfilt]
          have hWget : Ws1[(τs0.filter (fun τ => decide (τ < t0))).length]'(by simp [Ws1]; omega) =
              Ws0[(τs0.filter (fun τ => decide (τ < t0))).length]'(by omega) := by
            dsimp only [Ws1]; exact List.getElem_append_left (by omega)
          rw [hWget]; exact hnonpiv0 t0 hnot0

/-- Linear independence modulo `diagSubspace k` of vectors successively increasing the span. -/
lemma linearIndependent_quotient_of_chain {k s : ℕ}
    {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)}
    (hW0 : W 0 = diagSubspace k)
    {v : Fin s → (Fin k → ℚ)}
    (hstep : ∀ i : Fin s, v i ∉ W i.castSucc ∧
      W i.succ = W i.castSucc ⊔ Submodule.span ℚ {v i}) :
    LinearIndependent ℚ (fun i : Fin s =>
      (Submodule.Quotient.mk (v i) : (Fin k → ℚ) ⧸ diagSubspace k)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmem0 : ∑ i : Fin s, g i • v i ∈ diagSubspace k := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have hq : (Submodule.mkQ (diagSubspace k)) (∑ i : Fin s, g i • v i) = 0 := by
      rw [map_sum]
      simpa [map_smul] using hg
    exact hq
  have hW_le : ∀ (a b : Fin (s + 1)), a ≤ b → W a ≤ W b := by
    intro a b hab
    have aux : ∀ d : ℕ, ∀ x : Fin (s + 1), (hx : x.1 + d < s + 1) → W x ≤ W ⟨x.1 + d, hx⟩ := by
      intro d
      induction d with
      | zero => intro x _; exact le_rfl
      | succ d ih =>
        intro x hx
        have hx' : x.1 + d < s + 1 := by omega
        have hi : x.1 + d < s := by omega
        refine le_trans (ih x hx') ?_
        change W (⟨x.1 + d, hi⟩ : Fin s).castSucc ≤ W (⟨x.1 + d, hi⟩ : Fin s).succ
        rw [(hstep ⟨x.1 + d, hi⟩).2]; exact le_sup_left
    have hres := aux (b.1 - a.1) a (by omega)
    have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (s + 1)) = b := by
      ext; change a.1 + (b.1 - a.1) = b.1; exact Nat.add_sub_cancel' hab
    rwa [hEq] at hres
  have hzero_above : ∀ m : ℕ, ∀ i : Fin s, s - m ≤ i.1 → g i = 0 := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      by_cases hgt : s - m ≤ i.1
      · exact ih i hgt
      · have hiEq : i.1 = s - (m + 1) := by omega
        have hsum_in : ∑ j ∈ Finset.univ.erase i, g j • v j ∈ W i.castSucc := by
          apply Submodule.sum_mem; intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · apply Submodule.smul_mem
            have h1 : v j ∈ W j.succ := by
              rw [(hstep j).2]
              exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
            exact hW_le j.succ i.castSucc (by show j.1 + 1 ≤ i.1; omega) h1
          · rw [ih j (by omega), zero_smul]; exact Submodule.zero_mem _
        have htot_in : ∑ j : Fin s, g j • v j ∈ W i.castSucc := by
          have : diagSubspace k ≤ W i.castSucc := by
            rw [← hW0]; exact hW_le 0 i.castSucc (Fin.zero_le _)
          exact this hmem0
        have hgi_in : g i • v i ∈ W i.castSucc := by
          have hsplit : g i • v i = (∑ j : Fin s, g j • v j) -
              ∑ j ∈ Finset.univ.erase i, g j • v j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; abel
          rw [hsplit]; exact Submodule.sub_mem _ htot_in hsum_in
        by_contra hne0
        have hv_in : v i ∈ W i.castSucc := by
          have := Submodule.smul_mem (W i.castSucc) (g i)⁻¹ hgi_in
          rwa [inv_smul_smul₀ hne0] at this
        exact (hstep i).1 hv_in
  intro i; exact hzero_above s i (by omega)

end EqualSumsRandomSets
