import EqualSumsRandomSets.RenewalPathCore
import EqualSumsRandomSets.LatticeAmplification

/-!
# `(a, b)` Renewal-Path Flag System and Lower Bound on `β_k`

Assembles the `FlagSystem`, `IntegralAdaptedBasis`, and interval-budget verification
for the general `(a, b)` renewal-path flag (Manuscript pp. 2–6), proving the
unconditional lower bound `rp_beta_lower_bound`:
`∀ n ≥ 1, (1 / 16)^(b - 1) * δ * τ^(n - 1) ≤ beta (rpPathCard a b n ha hab)`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Adapted basis and flag subspaces -/

/-- Canonical enumeration of valid length-`n` paths. -/
noncomputable def rpEquiv (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    Fin (rpPathCard a b n ha hab) ≃ ValidRPPath a b n ha hab :=
  (Fintype.equivFin (ValidRPPath a b n ha hab)).symm

/-- Adapted Boolean basis columns: `b - 1` initial-state indicators followed by `n` step labels. -/
noncomputable def rpBasis (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    Fin ((b - 1) + n) → (Fin (rpPathCard a b n ha hab) → Bool) := fun t x =>
  if h : t.1 < b - 1 then decide ((rpEquiv a b n ha hab x).1.1.1 = t.1 + 1)
  else (rpEquiv a b n ha hab x).1.2 ⟨t.1 - (b - 1), by omega⟩

/-- Flag subspaces `V_j = span {1, basis_0, …, basis_{j-1}}`. -/
noncomputable def rpFlagV (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    Fin ((b - 1) + n + 1) → Submodule ℚ (Fin (rpPathCard a b n ha hab) → ℚ) := fun j =>
  Submodule.span ℚ
    (insert (constOne (rpPathCard a b n ha hab))
      ((fun t => boolToRat (rpBasis a b n ha hab t)) '' {t : Fin ((b - 1) + n) | t.1 < j.1}))

lemma rpBasis_eval_zero0 {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (c0 : ℚ) (c : Fin ((b - 1) + n) → ℚ) :
    (c0 • constOne (rpPathCard a b n ha hab) +
      ∑ t : Fin ((b - 1) + n), c t • boolToRat (rpBasis a b n ha hab t))
      ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨0, by omega⟩)) = c0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  have hsum0 : ∑ t : Fin ((b - 1) + n),
      c t * boolToRat (rpBasis a b n ha hab t)
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨0, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hbf : rpBasis a b n ha hab t
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨0, by omega⟩)) = false := by
      unfold rpBasis; split_ifs with ht <;> simp [rpZeroPath]
    simp [boolToRat, hbf]
  rw [hsum0, add_zero]

lemma rpBasis_eval_zeroInit {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (c0 : ℚ) (c : Fin ((b - 1) + n) → ℚ) (t : Fin ((b - 1) + n)) (ht : t.1 < b - 1) :
    (c0 • constOne (rpPathCard a b n ha hab) +
      ∑ u : Fin ((b - 1) + n), c u • boolToRat (rpBasis a b n ha hab u))
      ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) = c0 + c t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single t]
  · have hbt : rpBasis a b n ha hab t
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) = true := by
      simp [rpBasis, ht, rpZeroPath]
    simp [boolToRat, hbt]
  · intro u _ hut
    have hbu : rpBasis a b n ha hab u
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) = false := by
      unfold rpBasis; split_ifs with hu
      · simp only [Equiv.apply_symm_apply, rpZeroPath, decide_eq_false_iff_not]
        intro h; exact hut (Fin.ext (by omega))
      · simp [rpZeroPath]
    simp [boolToRat, hbu]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma rpBasis_eval_stepDiff {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (c0 : ℚ) (c : Fin ((b - 1) + n) → ℚ) (t : Fin ((b - 1) + n)) (ht : ¬ t.1 < b - 1) :
    let i : Fin n := ⟨t.1 - (b - 1), by omega⟩
    (c0 • constOne (rpPathCard a b n ha hab) +
      ∑ u : Fin ((b - 1) + n), c u • boolToRat (rpBasis a b n ha hab u))
      ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i)) -
    (c0 • constOne (rpPathCard a b n ha hab) +
      ∑ u : Fin ((b - 1) + n), c u • boolToRat (rpBasis a b n ha hab u))
      ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1))) =
      c t := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  have hdiff :
      (c0 + ∑ u : Fin ((b - 1) + n), c u * boolToRat (rpBasis a b n ha hab u)
        ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i))) -
      (c0 + ∑ u : Fin ((b - 1) + n), c u * boolToRat (rpBasis a b n ha hab u)
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1)))) =
      ∑ u : Fin ((b - 1) + n), c u *
        (boolToRat (rpBasis a b n ha hab u)
          ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i)) -
         boolToRat (rpBasis a b n ha hab u)
          ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1)))) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hdiff, Finset.sum_eq_single t]
  · have hb1 : rpBasis a b n ha hab t
        ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i)) = true := by
      simp [rpBasis, ht, rpOneStepPath, i]
    have hb0 : rpBasis a b n ha hab t
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1))) = false := by
      simp [rpBasis, ht, rpZeroPath]
    simp [boolToRat, hb1, hb0]
  · intro u _ hut
    have heq_b : rpBasis a b n ha hab u
        ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i)) =
        rpBasis a b n ha hab u
          ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1))) := by
      unfold rpBasis; split_ifs with hu
      · simp [rpOneStepPath, rpZeroPath]
      · simp only [Equiv.apply_symm_apply, rpOneStepPath, rpZeroPath, decide_eq_false_iff_not]
        intro h
        have : u.1 - (b - 1) = i.1 := congrArg Fin.val h
        exact hut (Fin.ext (by dsimp [i] at this; omega))
    simp [boolToRat, heq_b]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma rpBasis_linearIndependent {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    LinearIndependent ℚ
      (Option.elim' (constOne (rpPathCard a b n ha hab))
        (fun t => boolToRat (rpBasis a b n ha hab t))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : g none • constOne (rpPathCard a b n ha hab) +
      ∑ t : Fin ((b - 1) + n), g (some t) • boolToRat (rpBasis a b n ha hab t) = 0 := by
    simpa [Fintype.sum_option] using hg
  have h0 : g none = 0 := by
    have := congrFun hcomb ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨0, by omega⟩))
    rw [rpBasis_eval_zero0] at this; exact this
  intro x
  cases x with
  | none => exact h0
  | some t =>
    by_cases ht : t.1 < b - 1
    · have := congrFun hcomb ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩))
      rw [rpBasis_eval_zeroInit ha hab _ _ t ht, h0, zero_add] at this; exact this
    · let i : Fin n := ⟨t.1 - (b - 1), by omega⟩
      have h1 := congrFun hcomb ((rpEquiv a b n ha hab).symm (rpOneStepPath a b n ha hab i))
      have h2 := congrFun hcomb
        ((rpEquiv a b n ha hab).symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1)))
      have hd := rpBasis_eval_stepDiff ha hab (g none) (fun u => g (some u)) t ht
      change _ - _ = g (some t) at hd
      rw [h1, h2] at hd; simp only [Pi.zero_apply, sub_self] at hd
      exact hd.symm

lemma rpFlagV_zero {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    rpFlagV a b n ha hab 0 = diagSubspace (rpPathCard a b n ha hab) := by
  unfold rpFlagV diagSubspace
  have hemp : {t : Fin ((b - 1) + n) | t.1 < (0 : Fin ((b - 1) + n + 1)).1} = ∅ := by ext t; simp
  rw [hemp, Set.image_empty]; simp

lemma rpFlagV_mono {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (j : Fin ((b - 1) + n)) :
    rpFlagV a b n ha hab j.castSucc < rpFlagV a b n ha hab j.succ := by
  apply lt_of_le_of_ne
  · refine Submodule.span_mono (Set.insert_subset_insert (Set.image_mono ?_))
    intro t ht; exact Nat.lt_succ_of_lt ht
  · intro heq
    have hmem : boolToRat (rpBasis a b n ha hab j) ∈ rpFlagV a b n ha hab j.castSucc := by
      rw [heq]; exact Submodule.subset_span (Or.inr ⟨j, Nat.lt_succ_self j.1, rfl⟩)
    classical
    let SubIdx := {o : Option (Fin ((b - 1) + n)) // match o with | none => True | some t => t.1 < j.1}
    have hspan_eq : rpFlagV a b n ha hab j.castSucc =
        Submodule.span ℚ (Set.range (fun (x : SubIdx) =>
          Option.elim' (constOne (rpPathCard a b n ha hab))
            (fun t => boolToRat (rpBasis a b n ha hab t)) x.1)) := by
      unfold rpFlagV
      congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range,
        Fin.val_castSucc]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨⟨none, trivial⟩, rfl⟩
        · exact ⟨⟨some t, ht⟩, rfl⟩
      · rintro ⟨⟨o, ho⟩, rfl⟩
        cases o with
        | none => exact Or.inl rfl
        | some t => exact Or.inr ⟨t, ho, rfl⟩
    rw [hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨cf, hcf⟩
    let cv : Fin ((b - 1) + n) → ℚ := fun t => if ht : t.1 < j.1 then cf ⟨some t, ht⟩ else 0
    have hcomb : cf ⟨none, trivial⟩ • constOne (rpPathCard a b n ha hab) +
        ∑ t : Fin ((b - 1) + n), cv t • boolToRat (rpBasis a b n ha hab t) =
        boolToRat (rpBasis a b n ha hab j) := by
      rw [← hcf, Finsupp.sum_fintype cf (fun i a_1 => a_1 • Option.elim' (constOne (rpPathCard a b n ha hab)) (fun t => boolToRat (rpBasis a b n ha hab t)) i.1) (fun _ => zero_smul ℚ _)]
      let eSub : SubIdx ≃ Unit ⊕ {t : Fin ((b - 1) + n) // t.1 < j.1} :=
        { toFun := fun ⟨o, ho⟩ => match o, ho with | none, _ => Sum.inl () | some t, ht => Sum.inr ⟨t, ht⟩
          invFun := fun s => match s with | Sum.inl () => ⟨none, trivial⟩ | Sum.inr ⟨t, ht⟩ => ⟨some t, ht⟩
          left_inv := fun ⟨o, _⟩ => by cases o <;> rfl
          right_inv := fun s => by cases s with | inl u => cases u; rfl | inr _ => rfl }
      rw [Fintype.sum_equiv eSub _
        (fun s => cf (eSub.symm s) • Option.elim' (constOne (rpPathCard a b n ha hab))
          (fun t => boolToRat (rpBasis a b n ha hab t)) (eSub.symm s).1)
        (fun x => by simp)]
      conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_unique]
      congr 1
      have hfilt : ∑ t : Fin ((b - 1) + n), cv t • boolToRat (rpBasis a b n ha hab t) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin ((b - 1) + n) => t.1 < j.1),
            cv t • boolToRat (rpBasis a b n ha hab t) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
        have hnt : ¬ t.1 < j.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
        dsimp only [cv]; rw [dif_neg hnt, zero_smul]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (a₂ : {t : Fin ((b - 1) + n) // t.1 < j.1}) _ => a₂.1) ?_ ?_ ?_ ?_
      · intro a₂ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₂.2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro a₂ _; dsimp only [eSub, cv]; rw [dif_pos a₂.2]; rfl
    have hzero : cf ⟨none, trivial⟩ • constOne (rpPathCard a b n ha hab) +
        ∑ t : Fin ((b - 1) + n), (cv t - if t = j then 1 else 0) •
          boolToRat (rpBasis a b n ha hab t) = 0 := by
      have h1 : ∑ t : Fin ((b - 1) + n), (cv t - if t = j then (1 : ℚ) else 0) •
            boolToRat (rpBasis a b n ha hab t) =
          (∑ t : Fin ((b - 1) + n), cv t • boolToRat (rpBasis a b n ha hab t)) -
            boolToRat (rpBasis a b n ha hab j) := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ htj; simp [htj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, ← add_sub_assoc, hcomb, sub_self]
    have hcoef := (Fintype.linearIndependent_iff.mp (rpBasis_linearIndependent ha hab))
      (Option.elim' (cf ⟨none, trivial⟩) (fun t => cv t - if t = j then 1 else 0))
      (by simpa [Fintype.sum_option] using hzero) (some j)
    simp only [Option.elim'_some, ↓reduceIte, cv, lt_irrefl, ↓reduceDIte, zero_sub,
      neg_eq_zero] at hcoef
    exact one_ne_zero hcoef

lemma rpFlagV_bool {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (j : Fin ((b - 1) + n + 1)) :
    rpFlagV a b n ha hab j =
      Submodule.span ℚ (boolToRat '' (boolPoints (rpFlagV a b n ha hab j) :
        Set (Fin (rpPathCard a b n ha hab) → Bool))) := by
  classical
  apply le_antisymm
  · unfold rpFlagV
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · refine Submodule.subset_span ⟨fun _ => true, ?_, by ext x; simp [boolToRat, constOne]⟩
      rw [Finset.mem_coe, boolPoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        have : boolToRat (fun _ : Fin (rpPathCard a b n ha hab) => true) = constOne _ := by
          ext x; simp [boolToRat, constOne]
        rw [this]; exact Submodule.subset_span (Or.inl rfl)⟩
    · refine Submodule.subset_span ⟨rpBasis a b n ha hab t, ?_, rfl⟩
      rw [Finset.mem_coe, boolPoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Submodule.subset_span (Or.inr ⟨t, ht, rfl⟩)⟩
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, boolPoints, Finset.mem_filter] at hv
    exact hv.2

lemma rpFlagV_sep {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (x y : Fin (rpPathCard a b n ha hab)) (hxy : x ≠ y) :
    ∃ v ∈ rpFlagV a b n ha hab (Fin.last ((b - 1) + n)), v x ≠ v y := by
  have hne : (rpEquiv a b n ha hab x).1 ≠ (rpEquiv a b n ha hab y).1 :=
    fun h => hxy ((rpEquiv a b n ha hab).injective (Subtype.ext h))
  by_cases hz : (rpEquiv a b n ha hab x).1.1 ≠ (rpEquiv a b n ha hab y).1.1
  · by_cases hx0 : (rpEquiv a b n ha hab x).1.1.1 = 0
    · let t : Fin ((b - 1) + n) := ⟨(rpEquiv a b n ha hab y).1.1.1 - 1,
        by have := (rpEquiv a b n ha hab y).1.1.2; omega⟩
      refine ⟨boolToRat (rpBasis a b n ha hab t),
        Submodule.subset_span (Or.inr ⟨t, t.2, rfl⟩), ?_⟩
      have ht_lt : t.1 < b - 1 := by have := (rpEquiv a b n ha hab y).1.1.2; dsimp [t]; omega
      have hbx : rpBasis a b n ha hab t x = false := by
        unfold rpBasis; rw [dif_pos ht_lt]; simp [hx0]
      have hby : rpBasis a b n ha hab t y = true := by
        unfold rpBasis; rw [dif_pos ht_lt]
        have hy0 : (rpEquiv a b n ha hab y).1.1.1 ≠ 0 := fun h => hz (Fin.ext (by omega))
        simp only [decide_eq_true_eq, t]; omega
      simp [boolToRat, hbx, hby]
    · let t : Fin ((b - 1) + n) := ⟨(rpEquiv a b n ha hab x).1.1.1 - 1,
        by have := (rpEquiv a b n ha hab x).1.1.2; omega⟩
      refine ⟨boolToRat (rpBasis a b n ha hab t),
        Submodule.subset_span (Or.inr ⟨t, t.2, rfl⟩), ?_⟩
      have ht_lt : t.1 < b - 1 := by have := (rpEquiv a b n ha hab x).1.1.2; dsimp [t]; omega
      have hbx : rpBasis a b n ha hab t x = true := by
        unfold rpBasis; rw [dif_pos ht_lt]; simp only [decide_eq_true_eq, t]; omega
      have hby : rpBasis a b n ha hab t y = false := by
        unfold rpBasis; rw [dif_pos ht_lt]
        simp only [decide_eq_false_iff_not]; intro h; apply hz; exact Fin.ext (by dsimp [t] at h; omega)
      simp [boolToRat, hbx, hby]
  · push Not at hz
    have hxs : (rpEquiv a b n ha hab x).1.2 ≠ (rpEquiv a b n ha hab y).1.2 :=
      fun h => hne (Prod.ext hz h)
    have ⟨i, hi⟩ : ∃ i : Fin n, (rpEquiv a b n ha hab x).1.2 i ≠ (rpEquiv a b n ha hab y).1.2 i := by
      by_contra hall; push Not at hall; exact hxs (funext hall)
    let t : Fin ((b - 1) + n) := ⟨(b - 1) + i.1, by omega⟩
    refine ⟨boolToRat (rpBasis a b n ha hab t),
      Submodule.subset_span (Or.inr ⟨t, t.2, rfl⟩), ?_⟩
    have hnot : ¬ t.1 < b - 1 := by dsimp [t]; omega
    have hbx : rpBasis a b n ha hab t x = (rpEquiv a b n ha hab x).1.2 i := by
      unfold rpBasis; rw [dif_neg hnot]
      exact congrArg (rpEquiv a b n ha hab x).1.2 (Fin.ext (by dsimp [t]; omega))
    have hby : rpBasis a b n ha hab t y = (rpEquiv a b n ha hab y).1.2 i := by
      unfold rpBasis; rw [dif_neg hnot]
      exact congrArg (rpEquiv a b n ha hab y).1.2 (Fin.ext (by dsimp [t]; omega))
    rw [boolToRat, boolToRat, hbx, hby]
    cases h1 : (rpEquiv a b n ha hab x).1.2 i <;> cases h2 : (rpEquiv a b n ha hab y).1.2 i <;> simp_all

lemma rpFlagV_last_span {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (v : Fin (rpPathCard a b n ha hab) → ℚ)
    (hv : v ∈ rpFlagV a b n ha hab (Fin.last ((b - 1) + n))) :
    ∃ (c0 : ℚ) (cv : Fin ((b - 1) + n) → ℚ),
      v = c0 • constOne (rpPathCard a b n ha hab) +
        ∑ t : Fin ((b - 1) + n), cv t • boolToRat (rpBasis a b n ha hab t) := by
  have hVlast : rpFlagV a b n ha hab (Fin.last ((b - 1) + n)) =
      Submodule.span ℚ (Set.range
        (Option.elim' (constOne (rpPathCard a b n ha hab))
          (fun t => boolToRat (rpBasis a b n ha hab t)))) := by
    unfold rpFlagV
    congr 1; ext w
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Fin.val_last, Set.mem_range]
    constructor
    · rintro (rfl | ⟨t, _, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some t, rfl⟩
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t, t.2, rfl⟩
  rw [hVlast, Finsupp.mem_span_range_iff_exists_finsupp] at hv
  rcases hv with ⟨cf, hcf⟩
  refine ⟨cf none, fun t => cf (some t), ?_⟩
  rw [← hcf, Finsupp.sum_fintype cf (fun i a_1 => a_1 • Option.elim' (constOne (rpPathCard a b n ha hab)) (fun t => boolToRat (rpBasis a b n ha hab t)) i) (fun _ => zero_smul ℚ _)]
  exact Fintype.sum_option _

/-! ## 2. Backward emission map and stage laws -/

/-- Integer value emitted along path `x` by backward draw `ω` at step stage `s < n`. -/
noncomputable def rpEmitIntVal {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool)
    (x : Fin (rpPathCard a b n ha hab)) : ℤ :=
  (rpBackState a b s ha hab ω (s + 1) (rpEquiv a b n ha hab x).1.1).minInt +
    ∑ i : Fin (s + 1),
      rpBackCoeff a b s ha hab ω (s - i.1) (by omega) *
        (if (rpEquiv a b n ha hab x).1.2 ⟨i.1, by omega⟩ then (1 : ℤ) else 0)

lemma rpEmitIntVal_partial_mem {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool)
    (x : Fin (rpPathCard a b n ha hab)) :
    ∀ t ≤ s + 1,
      (rpBackState a b s ha hab ω (s + 1 - t)
        (rpPathState a b n ha hab (rpEquiv a b n ha hab x).1.1 (rpEquiv a b n ha hab x).1.2 t)).memInt
        ((rpBackState a b s ha hab ω (s + 1) (rpEquiv a b n ha hab x).1.1).minInt +
          ∑ i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t),
            rpBackCoeff a b s ha hab ω (s - i.1) (by omega) *
              (if (rpEquiv a b n ha hab x).1.2 ⟨i.1, by omega⟩ then (1 : ℤ) else 0)) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hemp : (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < 0) = ∅ := by ext i; simp
    rw [Nat.sub_zero, hemp, Finset.sum_empty, add_zero]
    exact AllowedSet.minInt_memInt _
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hfilt : (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t + 1) =
        insert ⟨t, by omega⟩ ((Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotMem : (⟨t, by omega⟩ : Fin (s + 1)) ∉
        (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t) := by simp
    rw [hfilt, Finset.sum_insert hnotMem]
    set cur := (rpBackState a b s ha hab ω (s + 1) (rpEquiv a b n ha hab x).1.1).minInt +
        ∑ i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t),
          rpBackCoeff a b s ha hab ω (s - i.1) (by omega) *
            (if (rpEquiv a b n ha hab x).1.2 ⟨i.1, by omega⟩ then (1 : ℤ) else 0)
    set st := rpPathState a b n ha hab (rpEquiv a b n ha hab x).1.1 (rpEquiv a b n ha hab x).1.2 t
    set m := s - t
    have hm_eq : s + 1 - t = m + 1 := by omega
    have hm_eq' : s + 1 - (t + 1) = m := by omega
    have hms : m < s + 1 := by omega
    have ht_n : t < n := by omega
    rw [hm_eq] at hprev
    rw [hm_eq']
    simp only [rpPathState, dif_pos ht_n]
    simp only [rpBackState, dif_pos hms] at hprev
    by_cases hst : st.1 + 1 < b
    · have hbf : (rpEquiv a b n ha hab x).1.2 ⟨t, ht_n⟩ = false := by
        cases hbit : (rpEquiv a b n ha hab x).1.2 ⟨t, ht_n⟩ with
        | false => rfl
        | true =>
          have hv := (rpEquiv a b n ha hab x).2 ⟨t, ht_n⟩ hbit
          change st.1 = b - 1 at hv; omega
      rw [dif_pos hst] at hprev
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, rpNextState]
      have hst_eq : (⟨(st.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨st.1 + 1, hst⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hst)
      rw [hst_eq]; exact hprev
    · have hst_eq : st.1 = b - 1 := by omega
      rw [dif_neg hst] at hprev
      have hinv := rpNextAllowed_memInt
        (rpBackState a b s ha hab ω m ⟨0, by omega⟩)
        (rpBackState a b s ha hab ω m ⟨b - a, by omega⟩)
        (ω ⟨m, hms⟩) cur hprev
      cases hbit : (rpEquiv a b n ha hab x).1.2 ⟨t, ht_n⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, rpNextState]
        have h0_eq : (⟨(st.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hst_eq]; have hb1 : b - 1 + 1 = b := by omega
          rw [hb1, Nat.mod_self]
        rw [h0_eq]; exact hinv.1
      | true =>
        simp only [↓reduceIte, mul_one, rpNextState]
        have heq_sum :
            ((rpBackState a b s ha hab ω (s + 1) (rpEquiv a b n ha hab x).1.1).minInt +
              (rpBackCoeff a b s ha hab ω (s - t) (by omega) +
                ∑ i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < t),
                  rpBackCoeff a b s ha hab ω (s - i.1) (by omega) *
                    (if (rpEquiv a b n ha hab x).1.2 ⟨i.1, by omega⟩ then (1 : ℤ) else 0))) =
            cur + rpChooseCoeff (rpBackState a b s ha hab ω m ⟨0, by omega⟩)
              (rpBackState a b s ha hab ω m ⟨b - a, by omega⟩) (ω ⟨m, hms⟩) := by
          dsimp only [rpBackCoeff, m, cur]; ring
        rw [heq_sum]; exact hinv.2

lemma rpEmitIntVal_01 {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool)
    (x : Fin (rpPathCard a b n ha hab)) :
    rpEmitIntVal ha hab s hs ω x = 0 ∨ rpEmitIntVal ha hab s hs ω x = 1 := by
  have h := rpEmitIntVal_partial_mem ha hab s hs ω x (s + 1) le_rfl
  have hall : (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < s + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
  rw [Nat.sub_self, hall] at h
  simpa [rpBackState, AllowedSet.memInt, rpEmitIntVal] using h

/-- Boolean vector emitted at step stage `s < n` by backward draw `ω`. -/
noncomputable def rpEmitBool {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool) :
    Fin (rpPathCard a b n ha hab) → Bool :=
  fun x => decide (rpEmitIntVal ha hab s hs ω x = 1)

lemma rpEmitBool_int {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool)
    (x : Fin (rpPathCard a b n ha hab)) :
    boolToInt (rpEmitBool ha hab s hs ω) x = rpEmitIntVal ha hab s hs ω x := by
  rcases rpEmitIntVal_01 ha hab s hs ω x with h0 | h1
  · simp [boolToInt, rpEmitBool, h0]
  · simp [boolToInt, rpEmitBool, h1]

/-- Exact basis decomposition of `rpEmitBool`. -/
lemma rpEmitBool_decomp {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (s : ℕ) (hs : s < n) (ω : Fin (s + 1) → Fin 3 × Bool) :
    let c0 : ℤ := (rpBackState a b s ha hab ω (s + 1) ⟨0, by omega⟩).minInt
    let cv : Fin ((b - 1) + n) → ℤ := fun t =>
      if ht : t.1 < b - 1 then
        (rpBackState a b s ha hab ω (s + 1) ⟨t.1 + 1, by omega⟩).minInt - c0
      else if hts : t.1 - (b - 1) ≤ s then
        rpBackCoeff a b s ha hab ω (s - (t.1 - (b - 1))) (by omega)
      else 0
    ∀ x : Fin (rpPathCard a b n ha hab),
      boolToInt (rpEmitBool ha hab s hs ω) x =
        c0 + ∑ t : Fin ((b - 1) + n), cv t * boolToInt (rpBasis a b n ha hab t) x := by
  intro c0 cv x
  rw [rpEmitBool_int]
  unfold rpEmitIntVal
  let Iinit : Finset (Fin ((b - 1) + n)) := Finset.univ.filter fun t => t.1 < b - 1
  let Istep : Finset (Fin ((b - 1) + n)) := Finset.univ.filter fun t => ¬ t.1 < b - 1
  have hpart : (∑ t : Fin ((b - 1) + n), cv t * boolToInt (rpBasis a b n ha hab t) x) =
      (∑ t ∈ Iinit, cv t * boolToInt (rpBasis a b n ha hab t) x) +
      (∑ t ∈ Istep, cv t * boolToInt (rpBasis a b n ha hab t) x) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, true_iff]; exact em _
  rw [hpart, ← add_assoc]
  congr 1
  · by_cases hx0 : (rpEquiv a b n ha hab x).1.1.1 = 0
    · have hz0 : (rpEquiv a b n ha hab x).1.1 = ⟨0, by omega⟩ := Fin.ext hx0
      have hsum0 : ∑ t ∈ Iinit, cv t * boolToInt (rpBasis a b n ha hab t) x = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht' : t.1 < b - 1 := (Finset.mem_filter.mp ht).2
        have hbf : rpBasis a b n ha hab t x = false := by unfold rpBasis; rw [dif_pos ht']; simp only [decide_eq_false_iff_not]; omega
        simp [boolToInt, hbf]
      rw [hz0, hsum0, add_zero]
    · let t0 : Fin ((b - 1) + n) := ⟨(rpEquiv a b n ha hab x).1.1.1 - 1,
        by have := (rpEquiv a b n ha hab x).1.1.2; omega⟩
      have ht0_mem : t0 ∈ Iinit := by
        simp only [Iinit, Finset.mem_filter, Finset.mem_univ, true_and, t0]
        have := (rpEquiv a b n ha hab x).1.1.2; omega
      rw [Finset.sum_eq_single t0]
      · have ht0_lt : t0.1 < b - 1 := (Finset.mem_filter.mp ht0_mem).2
        have hbt : rpBasis a b n ha hab t0 x = true := by
          unfold rpBasis; rw [dif_pos ht0_lt]; simp only [decide_eq_true_eq, t0]; omega
        have hz_eq : (⟨t0.1 + 1, by omega⟩ : Fin b) = (rpEquiv a b n ha hab x).1.1 :=
          Fin.ext (by dsimp [t0]; omega)
        simp only [cv, ht0_lt, ↓reduceDIte, boolToInt, hbt, ↓reduceIte, mul_one, hz_eq]
        ring
      · intro t ht hne
        have ht' : t.1 < b - 1 := (Finset.mem_filter.mp ht).2
        have hbf : rpBasis a b n ha hab t x = false := by
          unfold rpBasis; rw [dif_pos ht']; simp only [decide_eq_false_iff_not]
          intro h; apply hne; exact Fin.ext (by dsimp [t0]; omega)
        simp [boolToInt, hbf]
      · intro h; exact absurd ht0_mem h
  · let Istep' : Finset (Fin ((b - 1) + n)) := Istep.filter fun t => t.1 - (b - 1) ≤ s
    have hsub : ∑ t ∈ Istep, cv t * boolToInt (rpBasis a b n ha hab t) x =
        ∑ t ∈ Istep', cv t * boolToInt (rpBasis a b n ha hab t) x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      have h1 : ¬ t.1 < b - 1 := (Finset.mem_filter.mp ht).2
      have h2 : ¬ t.1 - (b - 1) ≤ s := fun h => hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
      dsimp only [cv]; rw [dif_neg h1, dif_neg h2, zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun (i : Fin (s + 1)) _ =>
        (⟨(b - 1) + i.1, by have := i.2; omega⟩ : Fin ((b - 1) + n))) ?_ ?_ ?_ ?_
    · intro i _
      have := i.2
      simp only [Istep', Istep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro t ht
      simp only [Istep', Istep, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨t.1 - (b - 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro i _
      have hi := i.2
      have h1 : ¬ ((b - 1) + i.1 < b - 1) := by omega
      have h2 : (b - 1) + i.1 - (b - 1) ≤ s := by omega
      have h3 : (b - 1) + i.1 - (b - 1) = i.1 := by omega
      have hcv : cv ⟨(b - 1) + i.1, by omega⟩ = rpBackCoeff a b s ha hab ω (s - i.1) (by omega) := by
        dsimp only [cv]; rw [dif_neg h1, dif_pos h2]; simp only [rpBackCoeff, h3]
      have hbas : rpBasis a b n ha hab ⟨(b - 1) + i.1, by omega⟩ x =
          (rpEquiv a b n ha hab x).1.2 ⟨i.1, by omega⟩ := by
        unfold rpBasis; rw [dif_neg h1]
        exact congrArg (rpEquiv a b n ha hab x).1.2 (Fin.ext h3)
      rw [hcv, boolToInt, hbas]

/-- Initial-stage emission map on `Fin 3`: `{0, basis j, !basis j}`. -/
noncomputable def rpInitEmit {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (j : Fin ((b - 1) + n)) (u : Fin 3) : Fin (rpPathCard a b n ha hab) → Bool :=
  if u = 0 then fun _ => false
  else if u = 1 then rpBasis a b n ha hab j
  else fun x => !(rpBasis a b n ha hab j x)

/-- Uniform probability law on `Fin 3`. -/
noncomputable def rpInitLaw : Fin 3 → ℝ := fun _ => 1 / 3

lemma rpInitEmit_mem {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (j : Fin ((b - 1) + n)) (u : Fin 3) :
    boolToRat (rpInitEmit ha hab j u) ∈ rpFlagV a b n ha hab j.succ := by
  fin_cases u
  · change boolToRat (rpInitEmit ha hab j 0) ∈ _
    have : boolToRat (rpInitEmit ha hab j 0) = 0 := by ext x; simp [rpInitEmit, boolToRat]
    rw [this]; exact Submodule.zero_mem _
  · change boolToRat (rpInitEmit ha hab j 1) ∈ _
    have : boolToRat (rpInitEmit ha hab j 1) = boolToRat (rpBasis a b n ha hab j) := by
      ext x; simp [rpInitEmit]
    rw [this]; exact Submodule.subset_span (Or.inr ⟨j, Nat.lt_succ_self j.1, rfl⟩)
  · change boolToRat (rpInitEmit ha hab j 2) ∈ _
    have : boolToRat (rpInitEmit ha hab j 2) =
        constOne (rpPathCard a b n ha hab) - boolToRat (rpBasis a b n ha hab j) := by
      ext x; cases h : rpBasis a b n ha hab j x <;> simp [rpInitEmit, boolToRat, constOne, h]
    rw [this]
    exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.subset_span (Or.inr ⟨j, Nat.lt_succ_self j.1, rfl⟩))

lemma rpEmitBool_memV {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (j : Fin ((b - 1) + n)) (hj : ¬ j.1 < b - 1)
    (ω : Fin (j.1 - (b - 1) + 1) → Fin 3 × Bool) :
    boolToRat (rpEmitBool ha hab (j.1 - (b - 1)) (by have := j.2; omega) ω) ∈ rpFlagV a b n ha hab j.succ := by
  have hjlt := j.2
  have hs_lt : j.1 - (b - 1) < n := by omega
  have hdec := rpEmitBool_decomp ha hab (j.1 - (b - 1)) hs_lt ω
  let c0 : ℤ := (rpBackState a b (j.1 - (b - 1)) ha hab ω (j.1 - (b - 1) + 1) ⟨0, by omega⟩).minInt
  let cv : Fin ((b - 1) + n) → ℤ := fun t =>
    if ht : t.1 < b - 1 then
      (rpBackState a b (j.1 - (b - 1)) ha hab ω (j.1 - (b - 1) + 1) ⟨t.1 + 1, by omega⟩).minInt - c0
    else if hts : t.1 - (b - 1) ≤ j.1 - (b - 1) then
      rpBackCoeff a b (j.1 - (b - 1)) ha hab ω (j.1 - (b - 1) - (t.1 - (b - 1))) (by omega)
    else 0
  have hrat : boolToRat (rpEmitBool ha hab (j.1 - (b - 1)) hs_lt ω) =
      (c0 : ℚ) • constOne (rpPathCard a b n ha hab) +
        ∑ t : Fin ((b - 1) + n), (cv t : ℚ) • boolToRat (rpBasis a b n ha hab t) := by
    ext x
    have hx := hdec x
    have hcast : (boolToInt (rpEmitBool ha hab (j.1 - (b - 1)) hs_lt ω) x : ℚ) =
        boolToRat (rpEmitBool ha hab (j.1 - (b - 1)) hs_lt ω) x := by
      cases rpEmitBool ha hab (j.1 - (b - 1)) hs_lt ω x <;> simp [boolToInt, boolToRat]
    rw [← hcast, hx]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    cases h : rpBasis a b n ha hab t x <;> simp only [boolToInt, boolToRat, h, ite_true, ite_false, Int.cast_one, Int.cast_zero, Bool.false_eq_true] <;> rfl
  rw [hrat]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))) ?_
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases htl : t.1 < j.succ.1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, htl, rfl⟩))
  · have hjs : j.succ.1 = j.1 + 1 := Fin.val_succ j
    have hc0 : cv t = 0 := by
      have h1 : ¬ t.1 < b - 1 := by omega
      have h2 : ¬ t.1 - (b - 1) ≤ j.1 - (b - 1) := by omega
      dsimp only [cv]; rw [dif_neg h1, dif_neg h2]
    rw [hc0, Int.cast_zero, zero_smul]; exact Submodule.zero_mem _

/-! ## 3. Geometric schedule, `FlagSystem`, and `IntegralAdaptedBasis` -/

/-- Geometric schedule for the `(a, b)` renewal-path flag with `r = (b - 1) + n` stages. -/
noncomputable def rpScale (b n : ℕ) (τ δ : ℝ) (m : Fin ((b - 1) + n + 1)) : ℝ :=
  if m.1 ≤ b - 1 then (1 / 16 : ℝ) ^ m.1
  else if m.1 < (b - 1) + n then (1 / 16 : ℝ) ^ (b - 1) * τ ^ (m.1 - (b - 1))
  else (1 / 16 : ℝ) ^ (b - 1) * τ ^ (n - 1) * δ

/-- Partial geometric entropy sum `S_L = ∑_{ℓ < L} (1 - τ) τ^ℓ h_ℓ`. -/
noncomputable def rpPartialSum (a b : ℕ) (p τ : ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range L, (1 - τ) * τ ^ ℓ * rpLagEnt a b p ℓ

lemma rpPartialSum_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {p τ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    rpPartialSum a b p τ L₁ ≤ rpPartialSum a b p τ L₂ := by
  unfold rpPartialSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) fun ℓ _ _ => ?_
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ τ ^ ℓ := pow_nonneg hτ0.le _
  have h3 : 0 ≤ rpLagEnt a b p ℓ := rpLagEnt_nonneg ha hab hp0 hp1 ℓ
  positivity

lemma rpScale_strict {b n : ℕ} {τ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ1 : δ < 1)
    (j : Fin ((b - 1) + n)) :
    rpScale b n τ δ j.succ < rpScale b n τ δ j.castSucc := by
  unfold rpScale
  by_cases h1 : j.1 + 1 ≤ b - 1
  · have h0 : j.1 ≤ b - 1 := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, if_pos h1, if_pos h0, pow_succ]
    have hp : 0 < (1 / 16 : ℝ) ^ j.1 := by positivity
    linarith
  · by_cases h2 : j.1 ≤ b - 1
    · have hj_eq : j.1 = b - 1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, if_neg h1, if_pos h2]
      by_cases hlt : j.1 + 1 < (b - 1) + n
      · rw [if_pos hlt, hj_eq]
        have hsub : b - 1 + 1 - (b - 1) = 1 := by omega
        rw [hsub, pow_one]
        have hp : 0 < (1 / 16 : ℝ) ^ (b - 1) := by positivity
        nlinarith
      · rw [if_neg hlt, hj_eq]
        have hn1 : n = 1 := by omega
        rw [hn1]; simp only [Nat.sub_self, pow_zero, mul_one]
        have hp : 0 < (1 / 16 : ℝ) ^ (b - 1) := by positivity
        nlinarith
    · have h3 : j.1 < (b - 1) + n := j.2
      simp only [Fin.val_succ, Fin.val_castSucc, if_neg h1, if_neg h2, if_pos h3]
      by_cases hlt : j.1 + 1 < (b - 1) + n
      · rw [if_pos hlt]
        have hsub : j.1 + 1 - (b - 1) = (j.1 - (b - 1)) + 1 := by omega
        rw [hsub, pow_succ]
        have hp : 0 < (1 / 16 : ℝ) ^ (b - 1) * τ ^ (j.1 - (b - 1)) := by positivity
        nlinarith
      · rw [if_neg hlt]
        have hsub : j.1 - (b - 1) = n - 1 := by omega
        rw [hsub]
        have hp : 0 < (1 / 16 : ℝ) ^ (b - 1) * τ ^ (n - 1) := by positivity
        nlinarith

lemma rpScale_last {b n : ℕ} (hn : 1 ≤ n) (τ δ : ℝ) :
    rpScale b n τ δ (Fin.last ((b - 1) + n)) = (1 / 16 : ℝ) ^ (b - 1) * τ ^ (n - 1) * δ := by
  unfold rpScale
  rw [Fin.val_last, if_neg (by omega), if_neg (by omega)]

/-- Stage measure `μ j` of the `(a, b)` renewal-path flag. -/
noncomputable def rpMu {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (p : ℝ)
    (j : Fin ((b - 1) + n)) : (Fin (rpPathCard a b n ha hab) → Bool) → ℝ :=
  if hj : j.1 < b - 1 then pushforwardLaw rpInitLaw (rpInitEmit ha hab j)
  else pushforwardLaw (rpProdLaw p (j.1 - (b - 1) + 1)) (rpEmitBool ha hab (j.1 - (b - 1)) (by omega))

/-- Complete `FlagSystem` for the `(a, b)` renewal-path construction at horizon `n ≥ 1`. -/
noncomputable def rpFlagSystem {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    FlagSystem (rpPathCard a b n ha hab) ((b - 1) + n) where
  V := rpFlagV a b n ha hab
  hV0 := rpFlagV_zero ha hab
  hV_mono := rpFlagV_mono ha hab
  hV_bool := rpFlagV_bool ha hab
  hV_sep := rpFlagV_sep ha hab
  c := rpScale b n τ δ
  hc_le_one := by unfold rpScale; simp
  hc_anti := fun j => le_of_lt (rpScale_strict hτ0 hτ1 hδ1 j)
  hc_nonneg := by rw [rpScale_last hn]; positivity
  μ := rpMu ha hab p
  hμ_nonneg := fun j b' => by
    unfold rpMu; split_ifs
    · exact pushforwardLaw_nonneg (fun _ => by unfold rpInitLaw; norm_num) _ _
    · exact pushforwardLaw_nonneg (rpProdLaw_nonneg hp0.le hp1.le _) _ _
  hμ_supp := fun j b' hne => by
    unfold rpMu at hne; split_ifs at hne with hj
    · unfold pushforwardLaw at hne
      rw [← Finset.sum_filter] at hne
      have hne' : (Finset.univ.filter fun u : Fin 3 => rpInitEmit ha hab j u = b').Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hne (by rw [hemp, Finset.sum_empty])
      rcases hne' with ⟨u, hu⟩
      rw [← (Finset.mem_filter.mp hu).2]; exact rpInitEmit_mem ha hab j u
    · unfold pushforwardLaw at hne
      rw [← Finset.sum_filter] at hne
      have hne' : (Finset.univ.filter fun ω =>
          rpEmitBool ha hab (j.1 - (b - 1)) (by omega) ω = b').Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hne (by rw [hemp, Finset.sum_empty])
      rcases hne' with ⟨ω, hω⟩
      rw [← (Finset.mem_filter.mp hω).2]; exact rpEmitBool_memV ha hab j hj ω
  hμ_sum := fun j => by
    unfold rpMu; split_ifs
    · rw [sum_pushforwardLaw]; simp [rpInitLaw]
    · rw [sum_pushforwardLaw, sum_rpProdLaw]

/-- `IntegralAdaptedBasis` for `rpFlagSystem`. -/
noncomputable def rpAdaptedBasis {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IntegralAdaptedBasis (rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1) ((b - 1) + n) where
  basis := rpBasis a b n ha hab
  stage := id
  h_span := fun j => by
    change rpFlagV a b n ha hab j.succ = _
    unfold rpFlagV
    congr 3; ext t; exact Nat.lt_succ_iff
  h_indep := rpBasis_linearIndependent ha hab
  h_int_lattice := fun v hv => by
    rcases rpFlagV_last_span ha hab _ hv with ⟨c0, cv, hcomb⟩
    let e := rpEquiv a b n ha hab
    let c0z : ℤ := v (e.symm (rpZeroPath a b n ha hab ⟨0, by omega⟩))
    let cz : Fin ((b - 1) + n) → ℤ := fun t =>
      if ht : t.1 < b - 1 then
        v (e.symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) - c0z
      else
        v (e.symm (rpOneStepPath a b n ha hab ⟨t.1 - (b - 1), by omega⟩)) -
          v (e.symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) (t.1 - (b - 1)))))
    have hc0_eq : c0 = (c0z : ℚ) := by
      have := congrFun hcomb (e.symm (rpZeroPath a b n ha hab ⟨0, by omega⟩))
      rw [rpBasis_eval_zero0] at this; exact this.symm
    have hcv_eq : ∀ t : Fin ((b - 1) + n), cv t = (cz t : ℚ) := by
      intro t; dsimp only [cz]; split_ifs with ht
      · have := congrFun hcomb (e.symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩))
        rw [rpBasis_eval_zeroInit ha hab _ _ t ht, hc0_eq] at this
        push_cast; linarith
      · let i : Fin n := ⟨t.1 - (b - 1), by omega⟩
        have h1 := congrFun hcomb (e.symm (rpOneStepPath a b n ha hab i))
        have h2 := congrFun hcomb (e.symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1)))
        have hd := rpBasis_eval_stepDiff ha hab c0 cv t ht
        change _ - _ = cv t at hd
        rw [← h1, ← h2] at hd
        push_cast; exact hd.symm
    refine ⟨c0z, cz, fun x => ?_⟩
    have hx := congrFun hcomb x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
      Finset.sum_apply, hc0_eq, hcv_eq] at hx
    have hx' : (v x : ℚ) = ((c0z + ∑ t : Fin ((b - 1) + n), cz t * boolToInt (rpBasis a b n ha hab t) x : ℤ) : ℚ) := by
      rw [hx]; push_cast; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      cases rpBasis a b n ha hab t x <;> simp [boolToInt, boolToRat]
    exact_mod_cast hx'
  h_bool_coords := fun bv hv => by
    rcases rpFlagV_last_span ha hab _ hv with ⟨c0, cv, hcomb⟩
    let e := rpEquiv a b n ha hab
    let v : Fin (rpPathCard a b n ha hab) → ℤ := fun x => boolToInt bv x
    let c0z : ℤ := v (e.symm (rpZeroPath a b n ha hab ⟨0, by omega⟩))
    let cz : Fin ((b - 1) + n) → ℤ := fun t =>
      if ht : t.1 < b - 1 then
        v (e.symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) - c0z
      else
        v (e.symm (rpOneStepPath a b n ha hab ⟨t.1 - (b - 1), by omega⟩)) -
          v (e.symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) (t.1 - (b - 1)))))
    have hv_rat : ∀ x, boolToRat bv x = (v x : ℚ) := fun x => by
      cases bv x <;> simp [v, boolToInt, boolToRat]
    have hc0_eq : c0 = (c0z : ℚ) := by
      have := congrFun hcomb (e.symm (rpZeroPath a b n ha hab ⟨0, by omega⟩))
      rw [rpBasis_eval_zero0, hv_rat] at this; exact this.symm
    have hcv_eq : ∀ t : Fin ((b - 1) + n), cv t = (cz t : ℚ) := by
      intro t; dsimp only [cz]; split_ifs with ht
      · have := congrFun hcomb (e.symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩))
        rw [rpBasis_eval_zeroInit ha hab _ _ t ht, hv_rat, hc0_eq] at this
        push_cast; linarith
      · let i : Fin n := ⟨t.1 - (b - 1), by omega⟩
        have h1 := congrFun hcomb (e.symm (rpOneStepPath a b n ha hab i))
        have h2 := congrFun hcomb (e.symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) i.1)))
        have hd := rpBasis_eval_stepDiff ha hab c0 cv t ht
        change _ - _ = cv t at hd
        rw [← h1, ← h2, hv_rat, hv_rat] at hd
        push_cast; exact hd.symm
    have hv01 : ∀ x, v x = 0 ∨ v x = 1 := fun x => by cases bv x <;> simp [v, boolToInt]
    refine ⟨c0z, cz, fun t => ?_, fun x => ?_⟩
    · dsimp only [cz]; split_ifs with ht
      · rcases hv01 (e.symm (rpZeroPath a b n ha hab ⟨t.1 + 1, by omega⟩)) with h1 | h1 <;>
          rcases hv01 (e.symm (rpZeroPath a b n ha hab ⟨0, by omega⟩)) with h2 | h2 <;>
          dsimp only [c0z] <;> rw [h1, h2] <;> norm_num
      · rcases hv01 (e.symm (rpOneStepPath a b n ha hab ⟨t.1 - (b - 1), by omega⟩)) with h1 | h1 <;>
          rcases hv01 (e.symm (rpZeroPath a b n ha hab (rpStartForStep b (by omega) (t.1 - (b - 1))))) with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
    · have hx := congrFun hcomb x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
        Finset.sum_apply, hc0_eq, hcv_eq, hv_rat] at hx
      have hx' : (v x : ℚ) = ((c0z + ∑ t : Fin ((b - 1) + n), cz t * boolToInt (rpBasis a b n ha hab t) x : ℤ) : ℚ) := by
        rw [hx]; push_cast; congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        cases rpBasis a b n ha hab t x <;> simp [boolToInt, boolToRat]
      exact_mod_cast hx'

lemma rpAdaptedBasis_coords_of_decomp {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (v : Fin (rpPathCard a b n ha hab) → ℤ) (c0 : ℤ) (cv : Fin ((b - 1) + n) → ℤ)
    (hv : ∀ x, v x = c0 + ∑ t : Fin ((b - 1) + n), cv t * boolToInt (rpBasis a b n ha hab t) x) :
    ∀ t : Fin ((b - 1) + n),
      coordsOfIntVec (rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1) v t = cv t := by
  let S := rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
  let B := rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
  have hv_mem : (fun x => (v x : ℚ)) ∈ S.V (Fin.last ((b - 1) + n)) := by
    have hrat : (fun x => (v x : ℚ)) =
        (c0 : ℚ) • constOne (rpPathCard a b n ha hab) +
          ∑ t : Fin ((b - 1) + n), (cv t : ℚ) • boolToRat (rpBasis a b n ha hab t) := by
      ext x; rw [hv x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
        Finset.sum_apply]; push_cast; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_; cases rpBasis a b n ha hab t x <;> simp [boolToInt, boolToRat]
    rw [hrat]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨t, t.2, rfl⟩)))
  obtain ⟨a0', hsp⟩ := coordsOfIntVec_spec B hv_mem
  have hdiff : ((a0' - c0 : ℤ) : ℚ) • constOne (rpPathCard a b n ha hab) +
      ∑ t : Fin ((b - 1) + n), ((coordsOfIntVec B v t - cv t : ℤ) : ℚ) •
        boolToRat (rpBasis a b n ha hab t) = 0 := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
      Finset.sum_apply, Pi.zero_apply]
    have h1 := hsp x
    have h2 := hv x
    have hc : ∀ (d0 : ℤ) (dv : Fin ((b - 1) + n) → ℤ),
        ((d0 + ∑ t : Fin ((b - 1) + n), dv t * boolToInt (rpBasis a b n ha hab t) x : ℤ) : ℚ) =
          (d0 : ℚ) + ∑ t : Fin ((b - 1) + n), (dv t : ℚ) * boolToRat (rpBasis a b n ha hab t) x := by
      intro d0 dv; push_cast; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      cases rpBasis a b n ha hab t x <;> simp [boolToInt, boolToRat]
    have heq : ((a0' : ℚ) +
        ∑ t : Fin ((b - 1) + n), (coordsOfIntVec B v t : ℚ) * boolToRat (rpBasis a b n ha hab t) x) =
        ((c0 : ℚ) + ∑ t : Fin ((b - 1) + n), (cv t : ℚ) * boolToRat (rpBasis a b n ha hab t) x) := by
      have h1' : v x = a0' + ∑ t : Fin ((b - 1) + n), coordsOfIntVec B v t * boolToInt (rpBasis a b n ha hab t) x := h1
      rw [← hc a0' (coordsOfIntVec B v), ← hc c0 cv, ← h1', ← h2]
    push_cast
    have hsub : ∑ t : Fin ((b - 1) + n),
          ((coordsOfIntVec B v t : ℚ) - (cv t : ℚ)) * boolToRat (rpBasis a b n ha hab t) x =
        (∑ t : Fin ((b - 1) + n), (coordsOfIntVec B v t : ℚ) * boolToRat (rpBasis a b n ha hab t) x) -
        (∑ t : Fin ((b - 1) + n), (cv t : ℚ) * boolToRat (rpBasis a b n ha hab t) x) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub]; linarith
  intro t
  have h0 := (Fintype.linearIndependent_iff.mp (rpBasis_linearIndependent ha hab))
    (Option.elim' ((a0' - c0 : ℤ) : ℚ)
      (fun u => ((coordsOfIntVec B v u - cv u : ℤ) : ℚ)))
    (by simpa [Fintype.sum_option] using hdiff) (some t)
  simp only [Option.elim'_some] at h0
  have h0z : coordsOfIntVec B v t - cv t = 0 := by exact_mod_cast h0
  exact sub_eq_zero.mp h0z

/-! ## 4. Entropy lower bound and interval budget verification -/

/-- Per-column entropy lower bound `H j t` for the `(a, b)` renewal-path flag. -/
noncomputable def rpEntLB (a b n : ℕ) (p : ℝ)
    (j t : Fin ((b - 1) + n)) : ℝ :=
  if t.1 < b - 1 then
    if j = t then Real.log 3 else 0
  else if t ≤ j then rpLagEnt a b p (j.1 - t.1) else 0

open Classical in
lemma rp_hEnt {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (W : Subflag (rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1))
    (j : Fin ((b - 1) + n)) :
    ∑ t ∈ Finset.univ.filter (fun t => isRetained (rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1) W j t),
        rpEntLB a b n p j t ≤
      quotientEntropy ((rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1).μ j) (W.W j.succ) := by
  let S := rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
  let B := rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
  have hcoords := rpAdaptedBasis_coords_of_decomp ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
  by_cases hj : j.1 < b - 1
  · refine quotientEntropy_ge_sum_retained B W j
      (Ω := Fin 3) (ν := rpInitLaw) (fun _ => by unfold rpInitLaw; norm_num)
      (rpInitEmit ha hab j) (by change rpMu ha hab p j = _; unfold rpMu; rw [dif_pos hj])
      (fun u _ => rpInitEmit_mem ha hab j u) (rpEntLB a b n p j) ?_
    intro i hij
    by_cases hij_eq : i = j
    · subst hij_eq
      right
      refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_, ?_, ?_⟩
      · intro u₁ u₂ _ _ _ t hti
        have hzero : ∀ u : Fin 3,
            coordsOfIntVec B (fun x => boolToInt (rpInitEmit ha hab i u) x) t = 0 := by
          intro u
          have hdec : ∀ x, boolToInt (rpInitEmit ha hab i u) x =
              (if u = 2 then (1 : ℤ) else 0) +
                ∑ s : Fin ((b - 1) + n),
                  (if s = i then (if u = 0 then 0 else if u = 1 then 1 else -1) else 0) *
                    boolToInt (rpBasis a b n ha hab s) x := by
            intro x
            rw [Finset.sum_eq_single i]
            · fin_cases u <;> cases h : rpBasis a b n ha hab i x <;> simp [rpInitEmit, boolToInt, h]
            · intro s _ hsi; simp [hsi]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hcoords _ _ _ hdec t]
          have hne : t ≠ i := ne_of_gt hti
          simp [hne]
        rw [hzero u₁, hzero u₂]
      · intro z _ Bi A v
        have hi_mem : i ∈ Bi := by simp [Bi, B, rpAdaptedBasis]
        have hcard1 : ∀ (f : Bi → ℝ), ∏ t : Bi, f t = f ⟨i, hi_mem⟩ := by
          intro f
          have hBi : (Finset.univ : Finset Bi) = {⟨i, hi_mem⟩} := by
            ext ⟨t, ht⟩
            simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
            simpa [Bi, B, rpAdaptedBasis] using ht
          rw [hBi, Finset.prod_singleton]
        rw [hcard1]
        unfold rvCondLaw
        congr 2
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((fun (t : Bi) => A t.1 u) = v) ↔ A i u = v ⟨i, hi_mem⟩ := by
          constructor
          · intro h; exact congrFun h ⟨i, hi_mem⟩
          · intro h; funext ⟨t, ht⟩; have hti : t = i := by simpa [Bi, B, rpAdaptedBasis] using ht
            subst hti; exact h
        simp only [hiff]
      · intro t ht
        have hti : t = i := by simpa [B, rpAdaptedBasis] using ht
        subst hti
        have hcoord : ∀ u : Fin 3,
            coordsOfIntVec B (fun x => boolToInt (rpInitEmit ha hab t u) x) t =
              if u = 0 then 0 else if u = 1 then 1 else -1 := by
          intro u
          have hdec : ∀ x, boolToInt (rpInitEmit ha hab t u) x =
              (if u = 2 then (1 : ℤ) else 0) +
                ∑ s : Fin ((b - 1) + n),
                  (if s = t then (if u = 0 then 0 else if u = 1 then 1 else -1) else 0) *
                    boolToInt (rpBasis a b n ha hab s) x := by
            intro x
            rw [Finset.sum_eq_single t]
            · fin_cases u <;> cases h : rpBasis a b n ha hab t x <;> simp [rpInitEmit, boolToInt, h]
            · intro s _ hst; simp [hst]
            · intro h; exact absurd (Finset.mem_univ t) h
          simpa using hcoords _ _ _ hdec t
        simp_rw [hcoord]
        rw [show rpEntLB a b n p t t = Real.log 3 by simp [rpEntLB, hj]]
        unfold rvCondEntropy
        rw [Fintype.sum_unique]
        have hpushU : pushforwardLaw rpInitLaw (fun _ : Fin 3 => ()) () = 1 := by
          unfold pushforwardLaw; simp [rpInitLaw]
        rw [hpushU, one_mul]
        have hset : (Finset.univ : Finset (Finset.Icc (-1 : ℤ) 1)) =
            {⟨-1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
        unfold finEntropy
        rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have hlaw : ∀ (y : Finset.Icc (-1 : ℤ) 1),
            rvCondLaw rpInitLaw (fun u : Fin 3 => clampCoord (if u = 0 then 0 else if u = 1 then 1 else -1))
              (fun _ => ()) () y = 1 / 3 := by
          intro y
          unfold rvCondLaw
          rw [hpushU, if_neg one_ne_zero, div_one, Fin.sum_univ_three]
          have hmem0 : (0 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
          have hmem1 : (1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
          have hmemn : (-1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
          have hy : y = ⟨-1, by decide⟩ ∨ y = ⟨0, by decide⟩ ∨ y = ⟨1, by decide⟩ := by
            have := Finset.mem_univ y; rw [hset] at this; simpa using this
          rcases hy with rfl | rfl | rfl <;>
            simp [clampCoord_eq_iff hmem0, clampCoord_eq_iff hmem1, clampCoord_eq_iff hmemn, rpInitLaw]
        rw [hlaw, hlaw, hlaw]
        have hlog3 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
        simp only [shannonTerm, show ¬ ((1 / 3 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hlog3]
        linarith
    · left
      intro t ht
      have hti : t = i := by simpa [B, rpAdaptedBasis] using ht
      subst hti
      have ht_lt : t.1 < b - 1 := by have : t.1 ≤ j.1 := hij; omega
      simp [rpEntLB, ht_lt, Ne.symm hij_eq]
  · set s := j.1 - (b - 1) with hs_def
    have hs_lt : s < n := by omega
    refine quotientEntropy_ge_sum_retained B W j
      (Ω := Fin (s + 1) → Fin 3 × Bool) (ν := rpProdLaw p (s + 1))
      (rpProdLaw_nonneg hp0.le hp1.le _) (rpEmitBool ha hab s hs_lt)
      (by change rpMu ha hab p j = _; unfold rpMu; rw [dif_neg hj])
      (fun ω _ => rpEmitBool_memV ha hab j hj ω) (rpEntLB a b n p j) ?_
    intro i hij
    by_cases hi : i.1 < b - 1
    · left
      intro t ht
      have hti : t = i := by simpa [B, rpAdaptedBasis] using ht
      subst hti
      have hne : j ≠ t := fun h => hj (h ▸ hi)
      simp [rpEntLB, hi, hne]
    · right
      set ℓ := j.1 - i.1 with hℓ_def
      have hℓ_lt : ℓ < s + 1 := by have : i.1 ≤ j.1 := hij; omega
      let F : (Fin (s + 1) → Fin 3 × Bool) → (Fin ℓ → Fin 3 × Bool) :=
        fun ω m => ω ⟨m.1, by omega⟩
      have hcoord_emit : ∀ (ω : Fin (s + 1) → Fin 3 × Bool) (t : Fin ((b - 1) + n)),
          ¬ t.1 < b - 1 →
          coordsOfIntVec B (fun x => boolToInt (rpEmitBool ha hab s hs_lt ω) x) t =
            if hts : t.1 - (b - 1) ≤ s then
              rpBackCoeff a b s ha hab ω (s - (t.1 - (b - 1))) (by omega)
            else 0 := by
        intro ω t ht
        rw [hcoords _ _ _ (rpEmitBool_decomp ha hab s hs_lt ω) t]
        simp [ht]
      refine ⟨Fin ℓ → Fin 3 × Bool, inferInstance, inferInstance, F, ?_, ?_, ?_⟩
      · intro ω₁ ω₂ _ _ hF t hti
        have ht_ge : ¬ t.1 < b - 1 := by have : i.1 < t.1 := hti; omega
        rw [hcoord_emit ω₁ t ht_ge, hcoord_emit ω₂ t ht_ge]
        split_ifs with hts
        · have hm_lt : s - (t.1 - (b - 1)) < ℓ := by have : i.1 < t.1 := hti; omega
          have hst : rpBackState a b s ha hab ω₁ (s - (t.1 - (b - 1))) =
              rpBackState a b s ha hab ω₂ (s - (t.1 - (b - 1))) :=
            rpBackState_depends_prefix a b s ha hab ω₁ ω₂ _ fun m hm => by
              have := congrFun hF ⟨m.1, by omega⟩
              simpa [F] using this
          have hω : ω₁ ⟨s - (t.1 - (b - 1)), by omega⟩ = ω₂ ⟨s - (t.1 - (b - 1)), by omega⟩ := by
            have := congrFun hF ⟨s - (t.1 - (b - 1)), hm_lt⟩
            simpa [F] using this
          simp [rpBackCoeff, hst, hω]
        · rfl
      · intro z _ Bi A v
        have hi_mem : i ∈ Bi := by simp [Bi, B, rpAdaptedBasis]
        have hcard1 : ∀ (f : Bi → ℝ), ∏ t : Bi, f t = f ⟨i, hi_mem⟩ := by
          intro f
          have hBi : (Finset.univ : Finset Bi) = {⟨i, hi_mem⟩} := by
            ext ⟨t, ht⟩
            simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
            simpa [Bi, B, rpAdaptedBasis] using ht
          rw [hBi, Finset.prod_singleton]
        rw [hcard1]
        unfold rvCondLaw
        congr 2
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : ((fun (t : Bi) => A t.1 ω) = v) ↔ A i ω = v ⟨i, hi_mem⟩ := by
          constructor
          · intro h; exact congrFun h ⟨i, hi_mem⟩
          · intro h; funext ⟨t, ht⟩; have hti : t = i := by simpa [Bi, B, rpAdaptedBasis] using ht
            subst hti; exact h
        simp only [hiff]
      · intro t ht
        have hti : t = i := by simpa [B, rpAdaptedBasis] using ht
        subst hti
        have hts : t.1 - (b - 1) ≤ s := by have : t.1 ≤ j.1 := hij; omega
        have hlag : s - (t.1 - (b - 1)) = ℓ := by omega
        have hcoord_t : ∀ ω : Fin (s + 1) → Fin 3 × Bool,
            clampCoord (coordsOfIntVec B (fun x => boolToInt (rpEmitBool ha hab s hs_lt ω) x) t) =
              clampCoord (rpBackCoeff a b s ha hab ω ℓ hℓ_lt) := by
          intro ω
          rw [hcoord_emit ω t hi, dif_pos hts]
          congr 1; simp only [rpBackCoeff, hlag]
        simp_rw [hcoord_t]
        rw [rpBackCoeff_condEntropy ha hab hℓ_lt hp0 hp1]
        simp [rpEntLB, hi, hij, hℓ_def]

lemma rpScale_init {b n : ℕ} {τ δ : ℝ} (m : Fin ((b - 1) + n + 1)) (hm : m.1 ≤ b - 1) :
    rpScale b n τ δ m = (1 / 16 : ℝ) ^ m.1 := by
  unfold rpScale; rw [if_pos hm]

lemma rpScale_mid {b n : ℕ} {τ δ : ℝ} (m : Fin ((b - 1) + n + 1))
    (hm1 : b - 1 ≤ m.1) (hm2 : m.1 < (b - 1) + n) :
    rpScale b n τ δ m = (1 / 16 : ℝ) ^ (b - 1) * τ ^ (m.1 - (b - 1)) := by
  unfold rpScale
  by_cases h : m.1 ≤ b - 1
  · have heq : m.1 = b - 1 := by omega
    rw [if_pos h, heq, Nat.sub_self, pow_zero, mul_one]
  · rw [if_neg h, if_pos hm2]

lemma rpScale_last_eq {b n : ℕ} {τ δ : ℝ} (hn : 1 ≤ n) (m : Fin ((b - 1) + n + 1))
    (hm : m.1 = (b - 1) + n) :
    rpScale b n τ δ m = (1 / 16 : ℝ) ^ (b - 1) * τ ^ (n - 1) * δ := by
  unfold rpScale; rw [if_neg (by omega), if_neg (by omega)]

lemma rp_hBudget {a b n : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : 1 ≤ n)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog3 : (1 : ℝ) < (15 / 16 : ℝ) * Real.log 3)
    {L0 : ℕ} (hSL0 : 1 < rpPartialSum a b p τ L0)
    (hInt : ∀ L : ℕ, 1 ≤ L → L ≤ L0 → 1 - τ ^ L < rpPartialSum a b p τ L)
    (hTerm : ∀ L : ℕ, 1 ≤ L → L ≤ L0 →
      1 < rpPartialSum a b p τ (L - 1) + (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1))
    (t tMax : Fin ((b - 1) + n)) (htMax : t ≤ tMax) :
    let S := rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1
    (if tMax.1 + 1 = (b - 1) + n then S.c t.castSucc else S.c t.castSucc - S.c tMax.succ) <
      ∑ j ∈ Finset.univ.filter (fun j : Fin ((b - 1) + n) => t ≤ j ∧ j ≤ tMax),
        S.width j * rpEntLB a b n p j t := by
  intro S
  have hc_strict := rpScale_strict (b := b) (n := n) hτ0 hτ1 hδ1
  by_cases ht_init : t.1 < b - 1
  · have ht_mem : t ∈ Finset.univ.filter (fun j : Fin ((b - 1) + n) => t ≤ j ∧ j ≤ tMax) := by
      simp [htMax]
    have hterm_ge : S.width t * rpEntLB a b n p t t ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin ((b - 1) + n) => t ≤ j ∧ j ≤ tMax),
          S.width j * rpEntLB a b n p j t := by
      refine Finset.single_le_sum (f := fun j => S.width j * rpEntLB a b n p j t)
        (fun j _ => ?_) ht_mem
      have hw : 0 ≤ S.width j := by unfold FlagSystem.width; exact sub_nonneg.mpr (le_of_lt (hc_strict j))
      have hH : 0 ≤ rpEntLB a b n p j t := by
        simp only [rpEntLB, ht_init, ↓reduceIte]
        split_ifs
        · exact Real.log_nonneg (by norm_num)
        · exact le_rfl
      exact mul_nonneg hw hH
    have hct : S.c t.castSucc = (1 / 16 : ℝ) ^ t.1 := rpScale_init t.castSucc (by dsimp; omega)
    have hct_pos : 0 < S.c t.castSucc := by rw [hct]; positivity
    have hw_t : S.width t = (15 / 16 : ℝ) * S.c t.castSucc := by
      unfold FlagSystem.width
      rw [hct, show S.c t.succ = (1 / 16 : ℝ) ^ (t.1 + 1) from rpScale_init t.succ (by dsimp; omega),
        pow_succ]
      ring
    have hcost_le : (if tMax.1 + 1 = (b - 1) + n then S.c t.castSucc else S.c t.castSucc - S.c tMax.succ) ≤
        S.c t.castSucc := by
      split_ifs
      · exact le_rfl
      · have hc_nn : 0 ≤ S.c tMax.succ :=
          le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
        linarith
    have hstrict : S.c t.castSucc < S.width t * rpEntLB a b n p t t := by
      rw [hw_t, show rpEntLB a b n p t t = Real.log 3 by simp [rpEntLB, ht_init]]
      calc S.c t.castSucc = 1 * S.c t.castSucc := by ring
        _ < ((15 / 16 : ℝ) * Real.log 3) * S.c t.castSucc :=
            mul_lt_mul_of_pos_right hlog3 hct_pos
        _ = (15 / 16 : ℝ) * S.c t.castSucc * Real.log 3 := by ring
    linarith
  · have htMax_lt : tMax.1 < (b - 1) + n := tMax.2
    have ht_le_tMax : t.1 ≤ tMax.1 := htMax
    set i0 := t.1 - (b - 1)
    set L := tMax.1 - t.1 + 1
    have hL_pos : 1 ≤ L := by omega
    have hscale_pos : 0 < (1 / 16 : ℝ) ^ (b - 1) * τ ^ i0 := by positivity
    have hct : S.c t.castSucc = (1 / 16 : ℝ) ^ (b - 1) * τ ^ i0 :=
      rpScale_mid t.castSucc (by dsimp; omega) (by dsimp; omega)
    have hsum_reindex :
        (∑ j ∈ Finset.univ.filter (fun j : Fin ((b - 1) + n) => t ≤ j ∧ j ≤ tMax),
          S.width j * rpEntLB a b n p j t) =
        ∑ ℓ : Fin L,
          S.width ⟨t.1 + ℓ.1, by have := ℓ.2; omega⟩ * rpLagEnt a b p ℓ.1 := by
      symm
      refine Finset.sum_bij (fun (ℓ : Fin L) _ => (⟨t.1 + ℓ.1, by
          have := ℓ.2; omega⟩ : Fin ((b - 1) + n)))
        ?_ ?_ ?_ ?_
      · intro ℓ _
        have := ℓ.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      · intro ℓ₁ _ ℓ₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
        exact ⟨⟨j.1 - t.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro ℓ _
        have hge : t ≤ (⟨t.1 + ℓ.1, by have := ℓ.2; omega⟩ :
            Fin ((b - 1) + n)) := by show t.1 ≤ t.1 + ℓ.1; omega
        simp [rpEntLB, ht_init, hge]
    have hw_interior : ∀ ℓ : ℕ, (hℓ : t.1 + ℓ + 1 < (b - 1) + n) →
        S.width ⟨t.1 + ℓ, by omega⟩ =
          ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * ((1 - τ) * τ ^ ℓ) := by
      intro ℓ hℓ
      unfold FlagSystem.width
      let idx : Fin ((b - 1) + n) := ⟨t.1 + ℓ, by omega⟩
      have h1 := rpScale_mid (b := b) (n := n) (τ := τ) (δ := δ) idx.castSucc (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      have h2 := rpScale_mid (b := b) (n := n) (τ := τ) (δ := δ) idx.succ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      change rpScale b n τ δ idx.castSucc - rpScale b n τ δ idx.succ = _
      rw [h1, h2]
      have hs1 : idx.castSucc.1 - (b - 1) = i0 + ℓ := by dsimp [idx]; omega
      have hs2 : idx.succ.1 - (b - 1) = i0 + ℓ + 1 := by dsimp [idx]; omega
      rw [hs1, hs2, pow_succ, pow_add]; ring
    rw [hsum_reindex]
    by_cases hlast : tMax.1 + 1 = (b - 1) + n
    · rw [if_pos hlast, hct]
      have hlast_w : S.width ⟨t.1 + (L - 1), by omega⟩ =
          ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * ((1 - δ) * τ ^ (L - 1)) := by
        unfold FlagSystem.width
        let idx : Fin ((b - 1) + n) := ⟨t.1 + (L - 1), by omega⟩
        have h1 := rpScale_mid (b := b) (n := n) (τ := τ) (δ := δ) idx.castSucc (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        have h2 := rpScale_last_eq (b := b) (n := n) (τ := τ) (δ := δ) hn idx.succ (by dsimp [idx]; omega)
        change rpScale b n τ δ idx.castSucc - rpScale b n τ δ idx.succ = _
        rw [h1, h2]
        have hs1 : idx.castSucc.1 - (b - 1) = i0 + (L - 1) := by dsimp [idx]; omega
        have hn1 : n - 1 = i0 + (L - 1) := by omega
        rw [hs1, hn1, pow_add]; ring
      have hsum_term : (∑ ℓ : Fin L, S.width ⟨t.1 + ℓ.1, by have := ℓ.2; omega⟩ * rpLagEnt a b p ℓ.1) =
          ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) *
            (rpPartialSum a b p τ (L - 1) + (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1)) := by
        let lastFin : Fin L := ⟨L - 1, by omega⟩
        have huniv : (Finset.univ : Finset (Fin L)) =
            insert lastFin ((Finset.univ : Finset (Fin L)).filter fun ℓ => ℓ.1 < L - 1) := by
          ext ℓ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, lastFin, true_iff]; have := ℓ.2; omega
        have hnot : lastFin ∉ (Finset.univ : Finset (Fin L)).filter fun ℓ => ℓ.1 < L - 1 := by
          simp [lastFin]
        rw [huniv, Finset.sum_insert hnot]
        have hpref : (∑ ℓ ∈ (Finset.univ : Finset (Fin L)).filter (fun ℓ => ℓ.1 < L - 1),
              S.width ⟨t.1 + ℓ.1, by have := ℓ.2; omega⟩ * rpLagEnt a b p ℓ.1) =
            ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * rpPartialSum a b p τ (L - 1) := by
          unfold rpPartialSum; rw [Finset.mul_sum]
          refine Finset.sum_bij (fun ℓ _ => ℓ.1) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
          · intro ℓ₁ _ ℓ₂ _ h; exact Fin.ext h
          · intro k hk
            have hk' : k < L - 1 := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, by simp [hk'], rfl⟩
          · intro ℓ hℓ
            have hℓ' : ℓ.1 < L - 1 := (Finset.mem_filter.mp hℓ).2
            rw [hw_interior ℓ.1 (by omega)]; ring
        rw [hpref, show S.width ⟨t.1 + lastFin.1, by omega⟩ =
            ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * ((1 - δ) * τ ^ (L - 1)) from hlast_w]
        dsimp only [lastFin]; ring
      rw [hsum_term]
      have hneed : 1 < rpPartialSum a b p τ (L - 1) + (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1) := by
        by_cases hle : L ≤ L0
        · exact hTerm L hL_pos hle
        · have h1 : rpPartialSum a b p τ L0 ≤ rpPartialSum a b p τ (L - 1) :=
            rpPartialSum_mono ha hab hp0 hp1 hτ0 hτ1 (by omega)
          have h2 : 0 ≤ (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1) := by
            have := rpLagEnt_nonneg ha hab hp0 hp1 (L - 1)
            have : 0 ≤ 1 - δ := by linarith
            positivity
          linarith
      calc (1 / 16 : ℝ) ^ (b - 1) * τ ^ i0
          = ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * 1 := by ring
        _ < ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) *
            (rpPartialSum a b p τ (L - 1) + (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1)) :=
            mul_lt_mul_of_pos_left hneed hscale_pos
    · rw [if_neg hlast, hct]
      have hcMax : S.c tMax.succ = ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * τ ^ L := by
        change rpScale b n τ δ tMax.succ = _
        rw [rpScale_mid tMax.succ (by dsimp; omega) (by dsimp; omega)]
        have hsub : tMax.succ.1 - (b - 1) = i0 + L := by dsimp; omega
        rw [hsub, pow_add]; ring
      have hsum_eq : (∑ ℓ : Fin L, S.width ⟨t.1 + ℓ.1, by have := ℓ.2; omega⟩ * rpLagEnt a b p ℓ.1) =
          ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * rpPartialSum a b p τ L := by
        unfold rpPartialSum; rw [Finset.mul_sum]
        refine Finset.sum_bij (fun ℓ _ => ℓ.1) ?_ ?_ ?_ ?_
        · intro ℓ _; exact Finset.mem_range.mpr ℓ.2
        · intro ℓ₁ _ ℓ₂ _ h; exact Fin.ext h
        · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
        · intro ℓ _; have hℓ := ℓ.2; rw [hw_interior ℓ.1 (by omega)]; ring
      rw [hcMax, hsum_eq]
      have hneed : 1 - τ ^ L < rpPartialSum a b p τ L := by
        by_cases hle : L ≤ L0
        · exact hInt L hL_pos hle
        · have h1 : rpPartialSum a b p τ L0 ≤ rpPartialSum a b p τ L :=
            rpPartialSum_mono ha hab hp0 hp1 hτ0 hτ1 (by omega)
          have h2 : 0 < τ ^ L := pow_pos hτ0 L
          linarith
      calc (1 / 16 : ℝ) ^ (b - 1) * τ ^ i0 - (1 / 16 : ℝ) ^ (b - 1) * τ ^ i0 * τ ^ L
          = ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * (1 - τ ^ L) := by ring
        _ < ((1 / 16 : ℝ) ^ (b - 1) * τ ^ i0) * rpPartialSum a b p τ L :=
            mul_lt_mul_of_pos_left hneed hscale_pos

/-- Main unconditional theorem for the `(a, b)` renewal-path flag:
if `(15/16) log 3 > 1` and there is a cutoff `L0` where `S_{L0} > 1` and all
intervals of length `1 ≤ L ≤ L0` satisfy the interior and terminal entropy budgets,
then for every horizon `n ≥ 1`, `beta (rpPathCard a b n) ≥ (1/16)^(b-1) * δ * τ^(n-1)`. -/
theorem rp_beta_lower_bound {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {p τ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog3 : (1 : ℝ) < (15 / 16 : ℝ) * Real.log 3)
    {L0 : ℕ}
    (hSL0 : 1 < rpPartialSum a b p τ L0)
    (hInt : ∀ L : ℕ, 1 ≤ L → L ≤ L0 → 1 - τ ^ L < rpPartialSum a b p τ L)
    (hTerm : ∀ L : ℕ, 1 ≤ L → L ≤ L0 →
      1 < rpPartialSum a b p τ (L - 1) + (1 - δ) * τ ^ (L - 1) * rpLagEnt a b p (L - 1)) :
    ∀ n ≥ 1,
      (1 / 16 : ℝ) ^ (b - 1) * δ * τ ^ (n - 1) ≤ beta (rpPathCard a b n ha hab) := by
  intro n hn
  have : NeZero ((b - 1) + n) := ⟨by omega⟩
  have hstrict : StrictEntropyCondition (rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1) :=
    strictEntropyCondition_of_interval_budget
      (rpScale_strict hτ0 hτ1 hδ1)
      (by change 0 < rpScale b n τ δ (Fin.last _); rw [rpScale_last hn]; positivity)
      (rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1)
      (rpEntLB a b n p)
      (rp_hEnt ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1)
      (fun t tMax htMax => rp_hBudget ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1 hlog3 hSL0 hInt hTerm t tMax htMax)
  have hbeta := strict_entropy_implies_le_beta hstrict (rpAdaptedBasis ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1)
  have hlast : (rpFlagSystem ha hab hn hp0 hp1 hτ0 hτ1 hδ0 hδ1).c (Fin.last ((b - 1) + n)) =
      (1 / 16 : ℝ) ^ (b - 1) * τ ^ (n - 1) * δ := rpScale_last hn τ δ
  rw [hlast] at hbeta
  linarith

end EqualSumsRandomSets
