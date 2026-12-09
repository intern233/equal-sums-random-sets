import EqualSumsRandomSets.RenewalForestRecurrence

/-!
# Readiness-Conditioned Renewal-Forest Flag System and General `β_k` Lower Bound

Assembles the `(n, m)` rooted binary forest flag system (`1 ≤ m < n`, `n < 2 * m`), proves
the strict full-subflag entropy condition via `quotientEntropy_ge_sum_retained` and
`strictEntropyCondition_of_interval_budget`, and transfers to `β_{K_T}` via
`strict_entropy_implies_le_beta`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Nonnegativity of `forestEntA` and `forestEntB`, and partial sums -/

lemma ternaryEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ ternaryEnt p := by
  unfold ternaryEnt shannonTerm
  have h1 : 0 ≤ (if p ≤ 0 then (0 : ℝ) else -p * Real.log p) := by
    split_ifs with h
    · exact le_rfl
    · have hp_pos : 0 < p := lt_of_not_ge h
      have hlog : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp1
      nlinarith
  have hq0 : 0 ≤ (1 - p) / 2 := by linarith
  have hq1 : (1 - p) / 2 ≤ 1 := by linarith
  have h2 : 0 ≤ (if (1 - p) / 2 ≤ 0 then (0 : ℝ) else -((1 - p) / 2) * Real.log ((1 - p) / 2)) := by
    split_ifs with h
    · exact le_rfl
    · have hq_pos : 0 < (1 - p) / 2 := lt_of_not_ge h
      have hlog : Real.log ((1 - p) / 2) ≤ 0 := Real.log_nonpos hq_pos.le hq1
      nlinarith
  linarith

lemma forestLS_sub_twoF_nonneg (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 ≤ forestL n m hm hmn pol h + forestS n m hm hmn pol h - 2 * forestF n m hm hmn pol h := by
  have hp := treeChildAllowed_probs n m hm hmn pol hpol 0 (h + 1) (by omega)
  have hsub : h + 1 - 1 - 0 = h := by omega
  rw [hsub] at hp
  rw [← hp.1, ← hp.2.1, ← hp.2.2, ← treeExpect_const_mul, ← treeExpect_add, ← treeExpect_sub]
  refine treeExpect_nonneg hpol fun ω => ?_
  unfold treeIsReady
  by_cases h1 : (treeChildAllowed n m hm hmn 0 (h + 1) ω).1 = .both <;>
  by_cases h2 : (treeChildAllowed n m hm hmn 0 (h + 1) ω).2 = .both <;>
  (simp [h1, h2]; try norm_num)

lemma forestEntA_nonneg (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 ≤ forestEntA n m hm hmn pol h := by
  unfold forestEntA forestTernA
  have hls := forestLS_sub_twoF_nonneg n m hm hmn pol hpol h
  have hF := (forestF_mem_Icc n m hm hmn pol hpol h).1
  have hFd := forestF_mem_Icc n m hm hmn pol hpol (h + (n - m))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht1 := ternaryEnt_nonneg (hpol.ao_pos h).le (hpol.ao_lt h).le
  have ht2 := ternaryEnt_nonneg (hpol.at_pos h).le (hpol.at_lt h).le
  have htern : 0 ≤ (1 - forestF n m hm hmn pol (h + (n - m))) * ternaryEnt (pol.ao h) +
      forestF n m hm hmn pol (h + (n - m)) * ternaryEnt (pol.at_ h) := by
    have ha := mul_nonneg (by linarith : 0 ≤ 1 - forestF n m hm hmn pol (h + (n - m))) ht1
    have hb := mul_nonneg hFd.1 ht2
    linarith
  exact add_nonneg (mul_nonneg hls hlog2) (mul_nonneg hF htern)

lemma forestEntB_nonneg (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 ≤ forestEntB n m hm hmn pol h := by
  unfold forestEntB forestTernB
  have hls := forestLS_sub_twoF_nonneg n m hm hmn pol hpol h
  have hF := (forestF_mem_Icc n m hm hmn pol hpol h).1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htern : 0 ≤ (if h < n - m then ternaryEnt (pol.bo h) else
      let d := n - m
      let fd := forestF n m hm hmn pol (h - d)
      let t := pol.at_ (h - d)
      let K := t * ternaryEnt (pol.bt1 d h) + (1 - t) * ternaryEnt (pol.bt0 d h)
      (1 - fd) * ternaryEnt (pol.bo h) + fd * K) := by
    split_ifs with hlt
    · exact ternaryEnt_nonneg (hpol.bo_pos h).le (hpol.bo_lt h).le
    · have hge : n - m ≤ h := by omega
      have hFd := forestF_mem_Icc n m hm hmn pol hpol (h - (n - m))
      have ht0 := (hpol.at_pos (h - (n - m))).le
      have ht1 := (hpol.at_lt (h - (n - m))).le
      have hK : 0 ≤ pol.at_ (h - (n - m)) * ternaryEnt (pol.bt1 (n - m) h) +
          (1 - pol.at_ (h - (n - m))) * ternaryEnt (pol.bt0 (n - m) h) :=
        add_nonneg
          (mul_nonneg ht0 (ternaryEnt_nonneg (hpol.bt1_pos h hge).le (hpol.bt1_lt h hge).le))
          (mul_nonneg (by linarith) (ternaryEnt_nonneg (hpol.bt0_pos h hge).le (hpol.bt0_lt h hge).le))
      exact add_nonneg
        (mul_nonneg (by linarith : 0 ≤ 1 - forestF n m hm hmn pol (h - (n - m)))
          (ternaryEnt_nonneg (hpol.bo_pos h).le (hpol.bo_lt h).le))
        (mul_nonneg hFd.1 hK)
  exact add_nonneg (mul_nonneg hls hlog2) (mul_nonneg hF htern)

/-- Partial weighted entropy sum `P_L^A = (1 - τ) ∑_{h < L} τ^h H_h^A`. -/
noncomputable def forestPartialSumA (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (τ : ℝ) (L : ℕ) : ℝ :=
  ∑ h ∈ Finset.range L, (1 - τ) * τ ^ h * forestEntA n m hm hmn pol h

/-- Partial weighted entropy sum `P_L^B = (1 - τ) ∑_{h < L} τ^h H_h^B`. -/
noncomputable def forestPartialSumB (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (τ : ℝ) (L : ℕ) : ℝ :=
  ∑ h ∈ Finset.range L, (1 - τ) * τ ^ h * forestEntB n m hm hmn pol h

lemma forestPartialSumA_mono (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    forestPartialSumA n m hm hmn pol τ L₁ ≤ forestPartialSumA n m hm hmn pol τ L₂ := by
  unfold forestPartialSumA
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) fun h _ _ => ?_
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ τ ^ h := pow_nonneg hτ0 h
  have h3 := forestEntA_nonneg n m hm hmn pol hpol h
  positivity

lemma forestPartialSumB_mono (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    forestPartialSumB n m hm hmn pol τ L₁ ≤ forestPartialSumB n m hm hmn pol τ L₂ := by
  unfold forestPartialSumB
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) fun h _ _ => ?_
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ τ ^ h := pow_nonneg hτ0 h
  have h3 := forestEntB_nonneg n m hm hmn pol hpol h
  positivity

/-! ## 2. Forest-level product space, Boolean emissions, and adapted basis coordinates -/

/-- Default draw used for filling unused coordinates outside a restriction. -/
def defaultForestDraw : ForestDraw := (0, 0, 0, 0, 0, 0, false)

/-- Single-vertex draw weight in the full `T`-forest with cutoff `c`. -/
noncomputable def forestNodeWeight (n m T : ℕ) (pol : GatePolicy) (c : ℕ)
    (v : ForestNode n m T) (d : ForestDraw) : ℝ :=
  treeNodeWeight n m pol c v.2 d

/-- Product PMF on `ForestNode n m T → ForestDraw` with cutoff `c`. -/
noncomputable def forestPMF (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c : ℕ) :
    (ForestNode n m T → ForestDraw) → ℝ :=
  @prodPMF (ForestNode n m T) ForestDraw (fintypeForestNode n m T hm hmn) (forestNodeWeight n m T pol c)

lemma forestPMF_nonneg {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) {pol : GatePolicy}
    (hpol : ValidGatePolicy n m pol) (c : ℕ) (ω : ForestNode n m T → ForestDraw) :
    0 ≤ forestPMF n m T hm hmn pol c ω := by
  let _ := fintypeForestNode n m T hm hmn
  unfold forestPMF
  exact prodPMF_nonneg (fun _ d => forestDrawWeight_nonneg hpol _ d) ω

@[instance_reducible]
def fintypeForestΩ (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fintype (ForestNode n m T → ForestDraw) :=
  letI := fintypeForestNode n m T hm hmn
  Pi.instFintype

lemma sum_forestPMF (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c : ℕ) :
    @Finset.sum (ForestNode n m T → ForestDraw) ℝ _
      (@Finset.univ (ForestNode n m T → ForestDraw) (fintypeForestΩ n m T hm hmn))
      (forestPMF n m T hm hmn pol c) = 1 := by
  let _ := fintypeForestNode n m T hm hmn
  unfold forestPMF
  exact prodPMF_sum_eq_one (w := forestNodeWeight n m T pol c)
    (fun _ => sum_forestDrawWeight n m pol _)

/-- Tree-`r` restriction of a forest draw configuration `ω`. -/
def forestTreeSlice {n m T : ℕ} (ω : ForestNode n m T → ForestDraw) (r : Fin n) :
    TreeNode n m (T - r.1) → ForestDraw :=
  fun v => ω ⟨r, v⟩

/-- Initial base value in `{0, 1}` chosen at the root of tree `r`. -/
def forestRootBase (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (r : Fin n) : ℤ :=
  allowedMin (treeAllowed n m hm hmn c (T - r.1) .root (forestTreeSlice ω r))

/-- Emitted integer vector on `Fin (forestLeafCard n m T hm hmn)` at cutoff `c`. -/
noncomputable def forestEmitInt (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (x : Fin (forestLeafCard n m T hm hmn)) : ℤ :=
  let lx := forestLeafEquiv n m T hm hmn x
  forestRootBase n m T hm hmn c ω lx.1 +
    @Finset.sum (TreeNode n m (T - lx.1.1)) ℤ _
      (@Finset.univ (TreeNode n m (T - lx.1.1)) (fintypeTreeNode n m hm hmn (T - lx.1.1)))
      (fun v => treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω lx.1) v *
        (if treeShortInd v lx.2 then 1 else 0))

lemma forestEmitInt_bool (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (x : Fin (forestLeafCard n m T hm hmn)) :
    forestEmitInt n m T hm hmn c ω x = 0 ∨ forestEmitInt n m T hm hmn c ω x = 1 :=
  treeEmit_bool n m hm hmn c (forestLeafEquiv n m T hm hmn x).2 .root
    (forestTreeSlice ω (forestLeafEquiv n m T hm hmn x).1)
    (forestRootBase n m T hm hmn c ω (forestLeafEquiv n m T hm hmn x).1)
    (allowedMem_allowedMin _)

/-- Emitted Boolean vector at cutoff `c`. -/
noncomputable def forestEmitBool (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) : Fin (forestLeafCard n m T hm hmn) → Bool :=
  fun x => decide (forestEmitInt n m T hm hmn c ω x = 1)

lemma boolToInt_forestEmitBool (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (x : Fin (forestLeafCard n m T hm hmn)) :
    boolToInt (forestEmitBool n m T hm hmn c ω) x = forestEmitInt n m T hm hmn c ω x := by
  rcases forestEmitInt_bool n m T hm hmn c ω x with h0 | h1
  · simp [boolToInt, forestEmitBool, h0]
  · simp [boolToInt, forestEmitBool, h1]

/-- Adapted-basis integer coordinates of `forestEmitBool` at cutoff `c`. -/
noncomputable def forestEmitCoord (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (t : Fin (forestDim n m T hm hmn)) : ℤ :=
  if ht : t.1 < n - 1 then
    forestRootBase n m T hm hmn c ω ⟨t.1 + 1, by omega⟩ -
      forestRootBase n m T hm hmn c ω ⟨0, by omega⟩
  else
    let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
    treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω v.1) v.2

lemma forestEmitInt_decomp (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ)
    (ω : ForestNode n m T → ForestDraw) (x : Fin (forestLeafCard n m T hm hmn)) :
    forestEmitInt n m T hm hmn c ω x =
      forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ +
      ∑ t : Fin (forestDim n m T hm hmn),
        forestEmitCoord n m T hm hmn c ω t *
          boolToInt (forestBasis n m T hm hmn t) x := by
  let lx := forestLeafEquiv n m T hm hmn x
  let eDim : Fin (forestDim n m T hm hmn) ≃ Fin (n - 1) ⊕ ForestNode n m T :=
    { toFun := fun t =>
        if ht : t.1 < n - 1 then Sum.inl ⟨t.1, ht⟩
        else Sum.inr (forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩)
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, by unfold forestDim; omega⟩
        | Sum.inr v =>
            let idx := (forestNodeEquiv n m T hm hmn).symm v
            ⟨(n - 1) + idx.1, by unfold forestDim; have := idx.2; omega⟩
      left_inv := fun t => by
        dsimp only
        split_ifs with ht
        · exact Fin.ext rfl
        · simp only [Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr v =>
          dsimp only
          have hge : ¬ (n - 1) + ((forestNodeEquiv n m T hm hmn).symm v).1 < n - 1 := by omega
          rw [dif_neg hge]
          congr 1
          have hsub : (⟨(n - 1) + ((forestNodeEquiv n m T hm hmn).symm v).1 - (n - 1), by
              have := ((forestNodeEquiv n m T hm hmn).symm v).2; omega⟩ :
              Fin (forestNodeCard n m T hm hmn)) = (forestNodeEquiv n m T hm hmn).symm v :=
            Fin.ext (by dsimp; omega)
          rw [hsub, Equiv.apply_symm_apply] }
  let _ := fintypeForestNode n m T hm hmn
  rw [Fintype.sum_equiv eDim _
    (fun s => forestEmitCoord n m T hm hmn c ω (eDim.symm s) *
      boolToInt (forestBasis n m T hm hmn (eDim.symm s)) x)
    (fun t => by simp)]
  rw [Fintype.sum_sum_type]
  have hPartA :
      forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ +
      ∑ i : Fin (n - 1), forestEmitCoord n m T hm hmn c ω (eDim.symm (Sum.inl i)) *
        boolToInt (forestBasis n m T hm hmn (eDim.symm (Sum.inl i))) x =
      forestRootBase n m T hm hmn c ω lx.1 := by
    have hterm : ∀ i : Fin (n - 1),
        forestEmitCoord n m T hm hmn c ω (eDim.symm (Sum.inl i)) *
          boolToInt (forestBasis n m T hm hmn (eDim.symm (Sum.inl i))) x =
        if lx.1.1 = i.1 + 1 then
          forestRootBase n m T hm hmn c ω ⟨i.1 + 1, by omega⟩ -
            forestRootBase n m T hm hmn c ω ⟨0, by omega⟩
        else 0 := fun i => by
      change forestEmitCoord n m T hm hmn c ω ⟨i.1, by unfold forestDim; omega⟩ *
        boolToInt (forestBasis n m T hm hmn ⟨i.1, by unfold forestDim; omega⟩) x = _
      unfold forestEmitCoord forestBasis boolToInt
      simp only [dif_pos i.2]
      by_cases hEq : lx.1.1 = i.1 + 1 <;> simp [lx, hEq]
    simp_rw [hterm]
    by_cases h0 : lx.1.1 = 0
    · have hlx0 : lx.1 = ⟨0, by omega⟩ := Fin.ext h0
      have hzero : ∀ i : Fin (n - 1),
          (if lx.1.1 = i.1 + 1 then
            forestRootBase n m T hm hmn c ω ⟨i.1 + 1, by omega⟩ -
              forestRootBase n m T hm hmn c ω ⟨0, by omega⟩
           else 0) = 0 := fun i => by rw [if_neg (by omega)]
      simp_rw [hzero, Finset.sum_const_zero, add_zero, hlx0]
    · let i0 : Fin (n - 1) := ⟨lx.1.1 - 1, by have := lx.1.2; omega⟩
      rw [Finset.sum_eq_single i0]
      · have hi0 : lx.1.1 = i0.1 + 1 := by dsimp [i0]; omega
        rw [if_pos hi0]
        have hfin : (⟨i0.1 + 1, by omega⟩ : Fin n) = lx.1 := Fin.ext hi0.symm
        rw [hfin]; ring
      · intro i _ hne
        rw [if_neg (fun heq => hne (Fin.ext (by dsimp [i0]; omega)))]
      · intro h; exact absurd (Finset.mem_univ i0) h
  have hPartB :
      ∑ v : ForestNode n m T, forestEmitCoord n m T hm hmn c ω (eDim.symm (Sum.inr v)) *
        boolToInt (forestBasis n m T hm hmn (eDim.symm (Sum.inr v))) x =
      @Finset.sum (TreeNode n m (T - lx.1.1)) ℤ _
        (@Finset.univ (TreeNode n m (T - lx.1.1)) (fintypeTreeNode n m hm hmn (T - lx.1.1)))
        (fun v => treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω lx.1) v *
          (if treeShortInd v lx.2 then 1 else 0)) := by
    have hterm : ∀ v : ForestNode n m T,
        forestEmitCoord n m T hm hmn c ω (eDim.symm (Sum.inr v)) *
          boolToInt (forestBasis n m T hm hmn (eDim.symm (Sum.inr v))) x =
        treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω v.1) v.2 *
          (if forestShortInd v lx then 1 else 0) := fun v => by
      let idx := (forestNodeEquiv n m T hm hmn).symm v
      change forestEmitCoord n m T hm hmn c ω ⟨(n - 1) + idx.1, by unfold forestDim; have := idx.2; omega⟩ *
        boolToInt (forestBasis n m T hm hmn ⟨(n - 1) + idx.1, by unfold forestDim; have := idx.2; omega⟩) x = _
      unfold forestEmitCoord forestBasis boolToInt
      have hge : ¬ (n - 1) + idx.1 < n - 1 := by omega
      simp only [dif_neg hge]
      have hsub : (⟨(n - 1) + idx.1 - (n - 1), by have := idx.2; omega⟩ :
          Fin (forestNodeCard n m T hm hmn)) = idx := Fin.ext (by dsimp; omega)
      dsimp only [idx] at hsub
      rw [hsub, Equiv.apply_symm_apply]
    simp_rw [hterm]
    let _ := fun (r : Fin n) => fintypeTreeNode n m hm hmn (T - r.1)
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single lx.1]
    · refine Finset.sum_congr rfl fun v _ => by
        unfold forestShortInd; simp
    · intro r _ hne
      refine Finset.sum_eq_zero fun v _ => ?_
      have hf : forestShortInd ⟨r, v⟩ lx = false := by
        unfold forestShortInd; rw [dif_neg hne.symm]
      simp [hf]
    · intro h; exact absurd (Finset.mem_univ lx.1) h
  rw [← add_assoc, hPartA, hPartB]
  rfl

/-- Exact stage-`j` support and coordinate identification for `forestEmitBool`. -/
lemma forestEmitBool_mem_and_coords (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (s : ℕ) (hs : s < T) (ω : ForestNode n m T → ForestDraw) :
    let c := T - 1 - s
    let j : Fin ((n - 1) + T) := ⟨(n - 1) + s, by omega⟩
    boolToRat (forestEmitBool n m T hm hmn c ω) ∈ forestFlagV n m T hm hmn j.succ ∧
    (∀ (S : FlagSystem (forestLeafCard n m T hm hmn) ((n - 1) + T))
      (B : IntegralAdaptedBasis S (forestDim n m T hm hmn))
      (_hS : S.V = forestFlagV n m T hm hmn)
      (_hB : B.basis = forestBasis n m T hm hmn),
      ∀ t : Fin (forestDim n m T hm hmn),
        coordsOfIntVec B (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) t =
          forestEmitCoord n m T hm hmn c ω t) := by
  intro c j
  have hrat : boolToRat (forestEmitBool n m T hm hmn c ω) =
      (forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ : ℚ) • constOne (forestLeafCard n m T hm hmn) +
      ∑ t : Fin (forestDim n m T hm hmn),
        (forestEmitCoord n m T hm hmn c ω t : ℚ) • boolToRat (forestBasis n m T hm hmn t) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
    have hint := forestEmitInt_decomp n m T hm hmn c ω x
    rw [← boolToInt_forestEmitBool n m T hm hmn c ω x] at hint
    have hq : ((boolToInt (forestEmitBool n m T hm hmn c ω) x : ℤ) : ℚ) =
        boolToRat (forestEmitBool n m T hm hmn c ω) x := by
      cases forestEmitBool n m T hm hmn c ω x <;> simp [boolToInt, boolToRat]
    rw [← hq, hint]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    cases forestBasis n m T hm hmn t x <;> simp [boolToInt, boolToRat]
  refine ⟨?_, ?_⟩
  · rw [hrat]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))) ?_
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hst : (forestStage n m T hm hmn t).1 < j.succ.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, hst, rfl⟩))
    · have ht_ge : ¬ t.1 < n - 1 := by
        intro hlt
        have hst_val : (forestStage n m T hm hmn t).1 = t.1 := by unfold forestStage; rw [dif_pos hlt]
        have : j.succ.1 = (n - 1) + s + 1 := rfl
        omega
      have hbud : treeNodeBudget (forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩).2 ≤ c := by
        have hst_val : (forestStage n m T hm hmn t).1 =
            (n - 1) + forestNodeTime (forestNodeEquiv n m T hm hmn
              ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩) := by
          unfold forestStage; rw [dif_neg ht_ge]
        have : j.succ.1 = (n - 1) + s + 1 := rfl
        have htm : forestNodeTime (forestNodeEquiv n m T hm hmn
            ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩) > s := by omega
        unfold forestNodeTime at htm
        have hpos := treeNodeBudget_pos (forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩).2
        omega
      have h0 : forestEmitCoord n m T hm hmn c ω t = 0 := by
        unfold forestEmitCoord; rw [dif_neg ht_ge]
        exact treeNodeCoeff_eq_zero_of_le hm hmn c .root _ _ hbud
      rw [h0, Int.cast_zero, zero_smul]
      exact Submodule.zero_mem _
  · intro S B hS hB t
    have hv_mem : (fun x => ((boolToInt (forestEmitBool n m T hm hmn c ω) x : ℤ) : ℚ)) ∈ S.V (Fin.last _) := by
      have heq : (fun x => ((boolToInt (forestEmitBool n m T hm hmn c ω) x : ℤ) : ℚ)) =
          boolToRat (forestEmitBool n m T hm hmn c ω) := funext fun x => by
        cases forestEmitBool n m T hm hmn c ω x <;> simp [boolToInt, boolToRat]
      rw [heq, hrat, hS]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inr ⟨u, (forestStage n m T hm hmn u).2, rfl⟩)))
    obtain ⟨a0, ha0⟩ := coordsOfIntVec_spec B hv_mem
    have hdiff : (a0 - (forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ : ℚ)) •
        constOne (forestLeafCard n m T hm hmn) +
        ∑ u : Fin (forestDim n m T hm hmn),
          ((coordsOfIntVec B (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) u : ℚ) -
           (forestEmitCoord n m T hm hmn c ω u : ℚ)) • boolToRat (forestBasis n m T hm hmn u) = 0 := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply,
        Pi.zero_apply]
      have hx1 := ha0 x
      have hx2 := forestEmitInt_decomp n m T hm hmn c ω x
      rw [← boolToInt_forestEmitBool n m T hm hmn c ω x] at hx2
      have hqeq : ((a0 + ∑ u : Fin (forestDim n m T hm hmn),
            coordsOfIntVec B (fun y => boolToInt (forestEmitBool n m T hm hmn c ω) y) u *
              boolToInt (forestBasis n m T hm hmn u) x : ℤ) : ℚ) =
          ((forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ + ∑ u : Fin (forestDim n m T hm hmn),
            forestEmitCoord n m T hm hmn c ω u *
              boolToInt (forestBasis n m T hm hmn u) x : ℤ) : ℚ) := by
        exact_mod_cast (by rw [hB] at hx1; exact hx1.symm.trans hx2)
      push_cast at hqeq
      have hbr : ∀ u, ((boolToInt (forestBasis n m T hm hmn u) x : ℤ) : ℚ) =
          boolToRat (forestBasis n m T hm hmn u) x := fun u => by
        cases forestBasis n m T hm hmn u x <;> simp [boolToInt, boolToRat]
      simp_rw [hbr] at hqeq
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hli := (Fintype.linearIndependent_iff.mp (forestBasis_linearIndependent (T := T) hm hmn))
      (Option.elim' (a0 - (forestRootBase n m T hm hmn c ω ⟨0, by omega⟩ : ℚ))
        (fun u => (coordsOfIntVec B (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) u : ℚ) -
          (forestEmitCoord n m T hm hmn c ω u : ℚ)))
      (by
        rw [Fintype.sum_option]
        simpa using hdiff)
      (some t)
    dsimp only [Option.elim'] at hli
    have hqeq : (coordsOfIntVec B (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) t : ℚ) =
        (forestEmitCoord n m T hm hmn c ω t : ℚ) := sub_eq_zero.mp hli
    exact_mod_cast hqeq

/-! ## 3. Initial-block law, scales, FlagSystem, and main lower-bound theorem -/

/-- Initial-block emission for `j.1 < n - 1`: uniform on `{0, f_j, 1 - f_j}`. -/
noncomputable def forestInitEmit (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (j : Fin (n - 1)) (u : Fin 3) : Fin (forestLeafCard n m T hm hmn) → Bool :=
  match u.1 with
  | 0 => fun _ => false
  | 1 => forestBasis n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩
  | _ => fun x => !(forestBasis n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩ x)

/-- Stage-`j` Boolean distribution `μ_j` on `{0, 1}^{K_T}`. -/
noncomputable def forestStagePMF (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (j : Fin ((n - 1) + T)) : (Fin (forestLeafCard n m T hm hmn) → Bool) → ℝ :=
  if hj : j.1 < n - 1 then
    pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ)) (forestInitEmit n m T hm hmn ⟨j.1, hj⟩)
  else
    let c := T - 1 - (j.1 - (n - 1))
    @pushforwardLaw (ForestNode n m T → ForestDraw) _ (fintypeForestΩ n m T hm hmn) _
      (forestPMF n m T hm hmn pol c) (forestEmitBool n m T hm hmn c)

/-- Scale sequence `c_0 > c_1 > ... > c_{(n-1)+T} > 0`. -/
noncomputable def forestScale (n T : ℕ) (τ δ : ℝ) (j : Fin ((n - 1) + T + 1)) : ℝ :=
  if j.1 < n - 1 then (1 / 16 : ℝ) ^ j.1
  else if j.1 < (n - 1) + T then (1 / 16 : ℝ) ^ (n - 1) * τ ^ (j.1 - (n - 1))
  else (1 / 16 : ℝ) ^ (n - 1) * δ * τ ^ (T - 1)

lemma forestScale_zero (n T : ℕ) (hT : 1 ≤ T) (τ δ : ℝ) :
    forestScale n T τ δ 0 = 1 := by
  unfold forestScale
  by_cases h1 : 0 < n - 1
  · simp [h1]
  · have hn1 : n - 1 = 0 := by omega
    have hTpos : 0 < T := by omega
    simp [hn1, hTpos]

lemma forestScale_last (n T : ℕ) (τ δ : ℝ) :
    forestScale n T τ δ (Fin.last ((n - 1) + T)) = (1 / 16 : ℝ) ^ (n - 1) * δ * τ ^ (T - 1) := by
  unfold forestScale; simp

lemma forestScale_strict (n T : ℕ) (hT : 1 ≤ T) {τ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ1 : δ < 1) (j : Fin ((n - 1) + T)) :
    forestScale n T τ δ j.succ < forestScale n T τ δ j.castSucc := by
  unfold forestScale
  by_cases h1 : j.1 + 1 < n - 1
  · have h0 : j.1 < n - 1 := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, if_pos h1, if_pos h0, pow_succ]
    have hp : 0 < (1 / 16 : ℝ) ^ j.1 := by positivity
    linarith
  · by_cases h0 : j.1 < n - 1
    · have hj1 : j.1 + 1 = n - 1 := by omega
      have hlt : j.1 + 1 < (n - 1) + T := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, if_neg h1, if_pos hlt, if_pos h0]
      have hsub : j.1 + 1 - (n - 1) = 0 := by omega
      rw [hsub, pow_zero, mul_one]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h0
    · by_cases h2 : j.1 + 1 < (n - 1) + T
      · have h2' : j.1 < (n - 1) + T := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, if_neg h1, if_pos h2, if_neg h0, if_pos h2']
        have hsub : j.1 + 1 - (n - 1) = (j.1 - (n - 1)) + 1 := by omega
        rw [hsub, pow_succ]
        have hp : 0 < (1 / 16 : ℝ) ^ (n - 1) * τ ^ (j.1 - (n - 1)) := by positivity
        nlinarith
      · have h2' : j.1 < (n - 1) + T := j.2
        have hlast : j.1 - (n - 1) = T - 1 := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, if_neg h1, if_neg h2, if_neg h0, if_pos h2',
          hlast]
        have hp : 0 < (1 / 16 : ℝ) ^ (n - 1) * τ ^ (T - 1) := by positivity
        nlinarith

lemma forestScale_pos (n T : ℕ) {τ δ : ℝ} (hτ0 : 0 < τ) (hδ0 : 0 < δ)
    (j : Fin ((n - 1) + T + 1)) : 0 < forestScale n T τ δ j := by
  unfold forestScale; split_ifs <;> positivity

/-- The complete `(n, m)` readiness-conditioned renewal-forest `FlagSystem`. -/
noncomputable def forestFlagSystem (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hT : 1 ≤ T)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    FlagSystem (forestLeafCard n m T hm hmn) ((n - 1) + T) where
  V := forestFlagV n m T hm hmn
  hV0 := forestFlagV_zero hm hmn
  hV_mono := forestFlagV_mono hm hmn
  hV_bool := forestFlagV_bool hm hmn
  hV_sep := forestFlagV_sep hm hmn
  c := forestScale n T τ δ
  hc_le_one := by rw [forestScale_zero n T hT τ δ]
  hc_anti := fun j => le_of_lt (forestScale_strict n T hT hτ0 hτ1 hδ1 j)
  hc_nonneg := by rw [forestScale_last]; positivity
  μ := forestStagePMF n m T hm hmn pol
  hμ_nonneg := fun j b => by
    unfold forestStagePMF
    split_ifs with hj
    · exact pushforwardLaw_nonneg (fun _ => by norm_num) _ _
    · let _ := fintypeForestΩ n m T hm hmn
      exact pushforwardLaw_nonneg (forestPMF_nonneg hm hmn hpol _) _ _
  hμ_sum := fun j => by
    unfold forestStagePMF
    split_ifs with hj
    · rw [sum_pushforwardLaw]; norm_num
    · let _ := fintypeForestΩ n m T hm hmn
      rw [sum_pushforwardLaw]
      exact sum_forestPMF n m T hm hmn pol _
  hμ_supp := fun j b hb => by
    unfold forestStagePMF at hb
    split_ifs at hb with hj
    · have hex : ∃ u : Fin 3, forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u = b := by
        by_contra hall; push Not at hall
        have h0 : pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ))
            (forestInitEmit n m T hm hmn ⟨j.1, hj⟩) b = 0 := by
          unfold pushforwardLaw; exact Finset.sum_eq_zero fun u _ => by rw [if_neg (hall u)]
        exact hb h0
      rcases hex with ⟨u, rfl⟩
      have hf_mem : boolToRat (forestBasis n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩) ∈
          forestFlagV n m T hm hmn j.succ := by
        refine Submodule.subset_span (Or.inr ⟨⟨j.1, by unfold forestDim; omega⟩, ?_, rfl⟩)
        change (forestStage n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩).1 < j.1 + 1
        unfold forestStage; rw [dif_pos hj]; dsimp only; omega
      have h1_mem : constOne (forestLeafCard n m T hm hmn) ∈ forestFlagV n m T hm hmn j.succ :=
        Submodule.subset_span (Or.inl rfl)
      rcases u with ⟨k, hk⟩
      interval_cases k
      · have hz : boolToRat (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ ⟨0, hk⟩) = 0 := by
          funext x; simp [forestInitEmit, boolToRat]
        rw [hz]; exact Submodule.zero_mem _
      · exact hf_mem
      · have hc : boolToRat (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ ⟨2, hk⟩) =
            constOne (forestLeafCard n m T hm hmn) -
              boolToRat (forestBasis n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩) := by
          funext x; dsimp only [forestInitEmit, constOne, Pi.sub_apply]
          cases hbx : forestBasis n m T hm hmn ⟨j.1, by unfold forestDim; omega⟩ x <;>
            simp [boolToRat, hbx]
        rw [hc]; exact Submodule.sub_mem _ h1_mem hf_mem
    · let _ := fintypeForestΩ n m T hm hmn
      have hex : ∃ ω : ForestNode n m T → ForestDraw,
          forestEmitBool n m T hm hmn (T - 1 - (j.1 - (n - 1))) ω = b := by
        by_contra hall; push Not at hall
        have h0 : pushforwardLaw (forestPMF n m T hm hmn pol (T - 1 - (j.1 - (n - 1))))
            (forestEmitBool n m T hm hmn (T - 1 - (j.1 - (n - 1)))) b = 0 := by
          unfold pushforwardLaw; exact Finset.sum_eq_zero fun ω _ => by rw [if_neg (hall ω)]
        exact hb h0
      rcases hex with ⟨ω, rfl⟩
      have hj_eq : (⟨(n - 1) + (j.1 - (n - 1)), by have := j.2; omega⟩ : Fin ((n - 1) + T)) = j :=
        Fin.ext (by dsimp; omega)
      have hmem := (forestEmitBool_mem_and_coords n m T hm hmn (j.1 - (n - 1))
        (by have := j.2; omega) ω).1
      rwa [hj_eq] at hmem

/-- Adapted integral basis for `forestFlagSystem`. -/
noncomputable def forestAdaptedBasis (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hT : 1 ≤ T)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IntegralAdaptedBasis (forestFlagSystem n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1)
      (forestDim n m T hm hmn) where
  basis := forestBasis n m T hm hmn
  stage := forestStage n m T hm hmn
  h_span := fun j => by
    change forestFlagV n m T hm hmn j.succ = _
    unfold forestFlagV
    congr 3; ext t; exact Nat.lt_succ_iff
  h_indep := forestBasis_linearIndependent hm hmn
  h_int_lattice := fun v hv => by
    rcases forestFlagV_last_span hm hmn _ hv with ⟨c0, cv, hcomb⟩
    let eL := forestLeafEquiv n m T hm hmn
    let c0z : ℤ := v (eL.symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
    let cz : Fin (forestDim n m T hm hmn) → ℤ := fun t =>
      if ht : t.1 < n - 1 then
        v (eL.symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩)) - c0z
      else
        let node := forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        v (eL.symm (forestShortAt n m T hm hmn node)) -
          v (eL.symm (forestLongAt n m T hm hmn node))
    have hc0_eq : c0 = (c0z : ℚ) := by
      have := congrFun hcomb (eL.symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
      rw [forestBasis_eval_root0 hm hmn] at this; exact this.symm
    have hcv_eq : ∀ t : Fin (forestDim n m T hm hmn), cv t = (cz t : ℚ) := by
      intro t; dsimp only [cz]; split_ifs with ht
      · have := congrFun hcomb (eL.symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩))
        rw [forestBasis_eval_rootInit hm hmn _ _ t ht, hc0_eq] at this
        push_cast; linarith
      · let node := forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        have h1 := congrFun hcomb (eL.symm (forestShortAt n m T hm hmn node))
        have h2 := congrFun hcomb (eL.symm (forestLongAt n m T hm hmn node))
        have hd := forestBasis_eval_nodeDiff hm hmn c0 cv t ht
        change (c0 • constOne (forestLeafCard n m T hm hmn) +
              ∑ u, cv u • boolToRat (forestBasis n m T hm hmn u))
            (eL.symm (forestShortAt n m T hm hmn node)) -
          (c0 • constOne (forestLeafCard n m T hm hmn) +
              ∑ u, cv u • boolToRat (forestBasis n m T hm hmn u))
            (eL.symm (forestLongAt n m T hm hmn node)) = cv t at hd
        rw [← h1, ← h2] at hd
        push_cast; exact hd.symm
    refine ⟨c0z, cz, fun x => ?_⟩
    have hx := congrFun hcomb x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
      Finset.sum_apply, hc0_eq, hcv_eq] at hx
    have hx' : (v x : ℚ) = ((c0z + ∑ t : Fin (forestDim n m T hm hmn),
        cz t * boolToInt (forestBasis n m T hm hmn t) x : ℤ) : ℚ) := by
      rw [hx]; push_cast; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      cases forestBasis n m T hm hmn t x <;> simp [boolToInt, boolToRat]
    exact_mod_cast hx'
  h_bool_coords := fun bv hv => by
    rcases forestFlagV_last_span hm hmn _ hv with ⟨c0, cv, hcomb⟩
    let eL := forestLeafEquiv n m T hm hmn
    let v : Fin (forestLeafCard n m T hm hmn) → ℤ := fun x => boolToInt bv x
    let c0z : ℤ := v (eL.symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
    let cz : Fin (forestDim n m T hm hmn) → ℤ := fun t =>
      if ht : t.1 < n - 1 then
        v (eL.symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩)) - c0z
      else
        let node := forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        v (eL.symm (forestShortAt n m T hm hmn node)) -
          v (eL.symm (forestLongAt n m T hm hmn node))
    have hv_rat : ∀ x, boolToRat bv x = (v x : ℚ) := fun x => by
      cases hb : bv x <;> simp [v, boolToInt, boolToRat, hb]
    have hv_01 : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := fun x => by
      cases hb : bv x <;> simp [v, boolToInt, hb]
    have hc0_eq : c0 = (c0z : ℚ) := by
      have := congrFun hcomb (eL.symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
      rw [forestBasis_eval_root0 hm hmn, hv_rat] at this; exact this.symm
    have hcv_eq : ∀ t : Fin (forestDim n m T hm hmn), cv t = (cz t : ℚ) := by
      intro t; dsimp only [cz]; split_ifs with ht
      · have := congrFun hcomb (eL.symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩))
        rw [forestBasis_eval_rootInit hm hmn _ _ t ht, hc0_eq, hv_rat] at this
        push_cast; linarith
      · let node := forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        have h1 := congrFun hcomb (eL.symm (forestShortAt n m T hm hmn node))
        have h2 := congrFun hcomb (eL.symm (forestLongAt n m T hm hmn node))
        have hd := forestBasis_eval_nodeDiff hm hmn c0 cv t ht
        change (c0 • constOne (forestLeafCard n m T hm hmn) +
              ∑ u, cv u • boolToRat (forestBasis n m T hm hmn u))
            (eL.symm (forestShortAt n m T hm hmn node)) -
          (c0 • constOne (forestLeafCard n m T hm hmn) +
              ∑ u, cv u • boolToRat (forestBasis n m T hm hmn u))
            (eL.symm (forestLongAt n m T hm hmn node)) = cv t at hd
        rw [← h1, ← h2, hv_rat, hv_rat] at hd
        push_cast; exact hd.symm
    refine ⟨c0z, cz, fun t => ?_, fun x => ?_⟩
    · dsimp only [cz]; split_ifs
      · have := hv_01 (eL.symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩))
        have := hv_01 (eL.symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
        dsimp only [c0z]; exact abs_le.mpr ⟨by omega, by omega⟩
      · have := hv_01 (eL.symm (forestShortAt n m T hm hmn (forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩)))
        have := hv_01 (eL.symm (forestLongAt n m T hm hmn (forestNodeEquiv n m T hm hmn
          ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩)))
        exact abs_le.mpr ⟨by omega, by omega⟩
    · have hx := congrFun hcomb x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one,
        Finset.sum_apply, hc0_eq, hcv_eq, hv_rat] at hx
      have hx_q : (v x : ℚ) = ((c0z + ∑ t : Fin (forestDim n m T hm hmn),
          cz t * boolToInt (forestBasis n m T hm hmn t) x : ℤ) : ℚ) := by
        rw [hx]; push_cast; congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        cases forestBasis n m T hm hmn t x <;> simp [boolToInt, boolToRat]
      exact_mod_cast hx_q

/-- Per-coordinate conditional entropy lower bound `h_lb j t` for the forest flag. -/
noncomputable def forestEntLB (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (j : Fin ((n - 1) + T)) (t : Fin (forestDim n m T hm hmn)) : ℝ :=
  if ht : t.1 < n - 1 then
    if j.1 = t.1 then Real.log 3 else 0
  else
    let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
    let ti := forestNodeTime v
    if hle : (n - 1) + ti ≤ j.1 then
      roleEntLB n m hm hmn pol (forestNodeRole v) (j.1 - ((n - 1) + ti))
    else 0

/-- Marginalization from `ForestNode n m T` onto a single tree `r : Fin n`. -/
lemma forestPMF_expect_treeSlice (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (c : ℕ) (r : Fin n) (f : (TreeNode n m (T - r.1) → ForestDraw) → ℝ) :
    @Finset.sum (ForestNode n m T → ForestDraw) ℝ _
      (@Finset.univ (ForestNode n m T → ForestDraw)
        (@Pi.instFintype (ForestNode n m T) (fun _ => ForestDraw) _
          (fintypeForestNode n m T hm hmn) _))
      (fun ω => forestPMF n m T hm hmn pol c ω * f (forestTreeSlice ω r)) =
      treeExpect n m hm hmn pol c (T - r.1) f := by
  let _ := fintypeForestNode n m T hm hmn
  let _ := fintypeTreeNode n m hm hmn (T - r.1)
  let P : ForestNode n m T → Prop := fun w => w.1 = r
  let eR : TreeNode n m (T - r.1) ≃ {w : ForestNode n m T // P w} :=
    { toFun := fun v => ⟨⟨r, v⟩, rfl⟩
      invFun := fun ⟨⟨r', v⟩, hr'⟩ => by dsimp only [P] at hr'; subst hr'; exact v
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨r', v⟩, hr'⟩ => by dsimp only [P] at hr'; subst hr'; rfl }
  have hf_eq : ∀ ω : ForestNode n m T → ForestDraw,
      f (forestTreeSlice ω r) = f (fun v => piRestrict P ω (eR v)) := fun _ => rfl
  change ∑ ω : ForestNode n m T → ForestDraw, forestPMF n m T hm hmn pol c ω * _ = _
  simp_rw [hf_eq]
  unfold forestPMF
  rw [prodPMF_expect_of_depends (w := forestNodeWeight n m T pol c)
    (fun _ => sum_forestDrawWeight n m pol _) P (fun p1 => f (fun v => p1 (eR v)))]
  rw [prodPMF_expect_equiv eR (fun w : {w : ForestNode n m T // P w} => forestNodeWeight n m T pol c w.1)
    (fun p1 => f (fun v => p1 (eR v)))]
  unfold treeExpect treePMF
  refine Finset.sum_congr rfl fun ω _ => ?_
  have heq : (fun v => ω (eR.symm (eR v))) = ω := funext fun v => by rw [eR.symm_apply_apply]
  rw [heq]; rfl

open Classical in
/-- Verifies the `hEnt` hypothesis of `strictEntropyCondition_of_interval_budget` for `forestFlagSystem`. -/
theorem forest_hEnt (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hgap : n < 2 * m) (hT : 1 ≤ T)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (W : Subflag (forestFlagSystem n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1))
    (j : Fin ((n - 1) + T)) :
    let S := forestFlagSystem n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
    let B := forestAdaptedBasis n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
    ∑ t ∈ Finset.univ.filter (fun t => isRetained B W j t), forestEntLB n m T hm hmn pol j t ≤
      quotientEntropy (S.μ j) (W.W j.succ) := by
  intro S B
  by_cases hj : j.1 < n - 1
  · have hμ_eq : S.μ j = pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ))
        (forestInitEmit n m T hm hmn ⟨j.1, hj⟩) := by
      change forestStagePMF n m T hm hmn pol j = _
      unfold forestStagePMF; rw [dif_pos hj]
    have hcoords : ∀ (u : Fin 3) (t : Fin (forestDim n m T hm hmn)),
        coordsOfIntVec B (fun x => boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x) t =
          if t.1 = j.1 then fin3ToCoeff u else 0 := by
      intro u t
      let t0 : Fin (forestDim n m T hm hmn) := ⟨j.1, by unfold forestDim; omega⟩
      have hvec : (fun x => ((boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x : ℤ) : ℚ)) =
          (if u.1 = 2 then (1 : ℚ) else 0) • constOne (forestLeafCard n m T hm hmn) +
          (fin3ToCoeff u : ℚ) • boolToRat (forestBasis n m T hm hmn t0) := by
        funext x
        rcases u with ⟨k, hk⟩
        interval_cases k <;> dsimp only [forestInitEmit, fin3ToCoeff, constOne, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        · simp [boolToInt, boolToRat]
        · cases hbx : forestBasis n m T hm hmn t0 x <;> simp [boolToInt, boolToRat, t0, hbx]
        · cases hbx : forestBasis n m T hm hmn t0 x <;> simp [boolToInt, boolToRat, t0, hbx]
      have hv_mem : (fun x => ((boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x : ℤ) : ℚ)) ∈
          S.V (Fin.last _) := by
        rw [hvec]
        change _ ∈ forestFlagV n m T hm hmn (Fin.last _)
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t0, (forestStage n m T hm hmn t0).2, rfl⟩)))
      obtain ⟨a0, ha0⟩ := coordsOfIntVec_spec B hv_mem
      have hdiff : ((a0 : ℚ) - (if u.1 = 2 then (1 : ℚ) else 0)) • constOne (forestLeafCard n m T hm hmn) +
          ∑ s : Fin (forestDim n m T hm hmn),
            ((coordsOfIntVec B (fun x => boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x) s : ℚ) -
             (if s = t0 then (fin3ToCoeff u : ℚ) else 0)) • boolToRat (forestBasis n m T hm hmn s) = 0 := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply,
          Pi.zero_apply]
        have hsing : ∑ s : Fin (forestDim n m T hm hmn),
            (if s = t0 then (fin3ToCoeff u : ℚ) else 0) * boolToRat (forestBasis n m T hm hmn s) x =
            (fin3ToCoeff u : ℚ) * boolToRat (forestBasis n m T hm hmn t0) x := by
          rw [Finset.sum_eq_single t0]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ t0) h
        have hx1 : ((boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x : ℤ) : ℚ) =
            (a0 : ℚ) + ∑ s : Fin (forestDim n m T hm hmn),
              (coordsOfIntVec B (fun y => boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) y) s : ℚ) *
                boolToRat (forestBasis n m T hm hmn s) x := by
          have := congrArg (fun z : ℤ => (z : ℚ)) (ha0 x)
          push_cast at this
          rw [this]; congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1; change ((boolToInt (forestBasis n m T hm hmn s) x : ℤ) : ℚ) = _
          cases forestBasis n m T hm hmn s x <;> simp [boolToInt, boolToRat]
        have hx2 := congrFun hvec x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one] at hx2
        simp_rw [sub_mul, Finset.sum_sub_distrib, hsing]
        linarith
      have hli := (Fintype.linearIndependent_iff.mp (forestBasis_linearIndependent (T := T) hm hmn))
        (Option.elim' (a0 - (if u.1 = 2 then (1 : ℚ) else 0))
          (fun s => (coordsOfIntVec B (fun x => boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x) s : ℚ) -
            (if s = t0 then (fin3ToCoeff u : ℚ) else 0)))
        (by rw [Fintype.sum_option]; simpa using hdiff)
        (some t)
      dsimp only [Option.elim'] at hli
      have hq : (coordsOfIntVec B (fun x => boolToInt (forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u) x) t : ℚ) =
          if t = t0 then (fin3ToCoeff u : ℚ) else 0 := sub_eq_zero.mp hli
      have ht_iff : (t = t0) ↔ (t.1 = j.1) := by
        constructor
        · intro h; exact congrArg Fin.val h
        · intro h; exact Fin.ext h
      by_cases he : t.1 = j.1
      · rw [if_pos he]; rw [if_pos (ht_iff.mpr he)] at hq; exact_mod_cast hq
      · rw [if_neg he]; rw [if_neg (fun h => he (ht_iff.mp h))] at hq; exact_mod_cast hq
    refine quotientEntropy_ge_sum_retained B W j (ν := fun (_ : Fin 3) => (1 / 3 : ℝ))
      (fun _ => by norm_num) (forestInitEmit n m T hm hmn ⟨j.1, hj⟩) hμ_eq
      (fun u _ => S.hμ_supp j _ (by
        rw [hμ_eq]; unfold pushforwardLaw
        have hle := Finset.single_le_sum (f := fun v : Fin 3 =>
            if forestInitEmit n m T hm hmn ⟨j.1, hj⟩ v = forestInitEmit n m T hm hmn ⟨j.1, hj⟩ u
            then (1 / 3 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
        simp only [↓reduceIte] at hle; linarith))
      (forestEntLB n m T hm hmn pol j) ?_
    intro i hij
    by_cases hij_eq : i = j
    · subst hij_eq
      refine Or.inr ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_, ?_, ?_⟩
      · intro u₁ u₂ _ _ _ t ht
        have hne : t.1 ≠ i.1 := by
          intro heq
          have hst : (B.stage t).1 = i.1 := by
            change (forestStage n m T hm hmn t).1 = i.1
            unfold forestStage; rw [dif_pos (by omega)]; exact heq
          exact absurd hst (ne_of_gt (Fin.lt_def.mp ht))
        rw [hcoords u₁ t, hcoords u₂ t, if_neg hne, if_neg hne]
      · intro z _ Bi A v
        let t0 : Fin (forestDim n m T hm hmn) := ⟨i.1, by unfold forestDim; omega⟩
        have hBi : ∀ t : Fin (forestDim n m T hm hmn), t ∈ Bi ↔ t = t0 := fun t => by
          simp only [Bi, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hst
            have hv : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val hst
            unfold forestStage at hv
            by_cases hlt : t.1 < n - 1
            · rw [dif_pos hlt] at hv; exact Fin.ext hv
            · rw [dif_neg hlt] at hv; dsimp only at hv; omega
          · rintro rfl; ext; change (forestStage n m T hm hmn t0).1 = i.1
            unfold forestStage; rw [dif_pos hj]
        have ht0_mem : t0 ∈ Bi := (hBi t0).mpr rfl
        have hBi_univ : (Finset.univ : Finset Bi) = {⟨t0, ht0_mem⟩} := by
          ext ⟨t, ht⟩; simp [(hBi t).mp ht]
        rw [hBi_univ, Finset.prod_singleton]
        unfold rvCondLaw pushforwardLaw
        congr 1; congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((fun (t : Bi) => A t.1 u) = v) ↔ (A t0 u = v ⟨t0, ht0_mem⟩) := by
          constructor
          · intro h; exact congrFun h ⟨t0, ht0_mem⟩
          · intro h; funext ⟨t, ht⟩
            have hteq : t = t0 := (hBi t).mp ht
            subst hteq; exact h
        simp [hiff]
      · intro t ht
        have hteq : t.1 = i.1 := by
          have hv : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
          unfold forestStage at hv
          by_cases hlt : t.1 < n - 1
          · rw [dif_pos hlt] at hv; exact hv
          · rw [dif_neg hlt] at hv; dsimp only at hv; omega
        have hlb : forestEntLB n m T hm hmn pol i t = Real.log 3 := by
          unfold forestEntLB; rw [dif_pos (by omega), if_pos hteq.symm]
        rw [hlb]
        have hcond_eq : rvCondEntropy (fun (_ : Fin 3) => (1 / 3 : ℝ))
            (fun u => clampCoord (coordsOfIntVec B (fun x => boolToInt (forestInitEmit n m T hm hmn ⟨i.1, hj⟩ u) x) t))
            (fun _ => ()) =
            finEntropy (pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ)) (fun u => clampCoord (fin3ToCoeff u))) := by
          unfold rvCondEntropy
          rw [Fintype.sum_unique]
          have hpf1 : pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ)) (fun _ => ()) default = 1 := by
            unfold pushforwardLaw; simp
          rw [hpf1, one_mul]
          congr 1; funext y
          unfold rvCondLaw pushforwardLaw
          rw [show (∑ x : Fin 3, if (() : Unit) = default then (1 / 3 : ℝ) else 0) = 1 by simp,
              if_neg one_ne_zero, div_one]
          refine Finset.sum_congr rfl fun u _ => by simp [hcoords u t, hteq]
        rw [hcond_eq]
        have h3 : finEntropy (pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ)) (fun u => clampCoord (fin3ToCoeff u))) =
            Real.log 3 := by
          have hc01 : clampCoord 0 ≠ clampCoord 1 := by decide
          have hc0m : clampCoord 0 ≠ clampCoord (-1) := by decide
          have hc1m : clampCoord 1 ≠ clampCoord (-1) := by decide
          have htern := finEntropy_three_ternary (p := (1 / 3 : ℝ)) hc01 hc0m hc1m
            (q := pushforwardLaw (fun (_ : Fin 3) => (1 / 3 : ℝ)) (fun u => clampCoord (fin3ToCoeff u)))
            (by unfold pushforwardLaw; rw [Fin.sum_univ_three]; simp [fin3ToCoeff, hc01.symm, hc0m.symm])
            (by unfold pushforwardLaw; rw [Fin.sum_univ_three]; simp [fin3ToCoeff, hc01, hc1m.symm]; norm_num)
            (by unfold pushforwardLaw; rw [Fin.sum_univ_three]; simp [fin3ToCoeff, hc0m, hc1m]; norm_num)
            (fun x hx0 hx1 hxm => by
              unfold pushforwardLaw; rw [Fin.sum_univ_three]
              simp [fin3ToCoeff, hx0.symm, hx1.symm, hxm.symm])
          rw [htern]; unfold ternaryEnt shannonTerm
          have h13 : (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 := by norm_num
          rw [h13, if_neg (by norm_num : ¬ (1 / 3 : ℝ) ≤ 0), one_div, Real.log_inv]; ring
        rw [h3]
    · refine Or.inl fun t ht => ?_
      have hlt : t.1 < n - 1 := by
        by_contra hge
        have hv : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
        unfold forestStage at hv; rw [dif_neg hge] at hv; dsimp only at hv
        have : i.1 < j.1 := Fin.lt_def.mp (lt_of_le_of_ne hij hij_eq); omega
      have hne : j.1 ≠ t.1 := by
        have hv : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
        unfold forestStage at hv; rw [dif_pos hlt] at hv; dsimp only at hv
        intro heq; exact hij_eq (Fin.ext (by omega))
      unfold forestEntLB; rw [dif_pos hlt, if_neg hne]
  · let _ := fintypeForestNode n m T hm hmn
    set s := j.1 - (n - 1) with hs_def
    have hs : s < T := by have := j.2; omega
    set c := T - 1 - s with hc_def
    have hμ_eq : S.μ j = pushforwardLaw (forestPMF n m T hm hmn pol c)
        (forestEmitBool n m T hm hmn c) := by
      change forestStagePMF n m T hm hmn pol j = _
      unfold forestStagePMF; rw [dif_neg hj]
    have hcoords : ∀ (ω : ForestNode n m T → ForestDraw) (t : Fin (forestDim n m T hm hmn)),
        coordsOfIntVec B (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) t =
          forestEmitCoord n m T hm hmn c ω t := fun ω t =>
      (forestEmitBool_mem_and_coords n m T hm hmn s hs ω).2 S B rfl rfl t
    refine quotientEntropy_ge_sum_retained B W j (ν := forestPMF n m T hm hmn pol c)
      (forestPMF_nonneg hm hmn hpol c) (forestEmitBool n m T hm hmn c) hμ_eq
      (fun ω _ => by
        have hj_eq : (⟨(n - 1) + s, by omega⟩ : Fin ((n - 1) + T)) = j := Fin.ext (by dsimp; omega)
        have hm := (forestEmitBool_mem_and_coords n m T hm hmn s hs ω).1
        rwa [hj_eq] at hm)
      (forestEntLB n m T hm hmn pol j) ?_
    intro i hij
    by_cases hi : i.1 < n - 1
    · refine Or.inl fun t ht => ?_
      have hlt : t.1 < n - 1 := by
        by_contra hge
        have hv : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
        unfold forestStage at hv; rw [dif_neg hge] at hv; dsimp only at hv; omega
      unfold forestEntLB; rw [dif_pos hlt, if_neg (by omega)]
    · set ti := i.1 - (n - 1) with hti_def
      have hti_le : ti ≤ s := by have := Fin.le_def.mp hij; omega
      let P : ForestNode n m T → Prop := fun w => ti < forestNodeTime w
      let α := {w : ForestNode n m T // P w} → ForestDraw
      let F : (ForestNode n m T → ForestDraw) → α := piRestrict P
      let extF : α → (ForestNode n m T → ForestDraw) := fun z w =>
        if h : P w then z ⟨w, h⟩ else defaultForestDraw
      have hPairF : ∀ (v : ForestNode n m T) (_hv : ti ≤ forestNodeTime v)
          (ω : ForestNode n m T → ForestDraw),
          treeNodeChildPair n m hm hmn c (forestTreeSlice ω v.1) v.2 =
            treeNodeChildPair n m hm hmn c (forestTreeSlice (extF (F ω)) v.1) v.2 := by
        intro v hv ω
        refine treeNodeChildPair_congr n m hm hmn c v.2 _ _ fun w hw => ?_
        have hPw : P ⟨v.1, w⟩ := by
          dsimp only [P, forestNodeTime] at hv ⊢
          have := treeNodeBudget_le w; have := treeNodeBudget_le v.2; omega
        simp [forestTreeSlice, extF, F, piRestrict, hPw]
      have hCtxF : ∀ (v : ForestNode n m T) (_hv : ti ≤ forestNodeTime v)
          (ω : ForestNode n m T → ForestDraw),
          treeNodeCtx n m hm hmn c .root (forestTreeSlice ω v.1) v.2 =
            treeNodeCtx n m hm hmn c .root (forestTreeSlice (extF (F ω)) v.1) v.2 := by
        intro v hv ω
        refine treeNodeCtx_congr n m hm hmn hgap c .root v.2 _ _ fun w hw => ?_
        have hPw : P ⟨v.1, w⟩ := by
          dsimp only [P, forestNodeTime] at hv ⊢
          have := treeNodeBudget_le w; have := treeNodeBudget_le v.2; omega
        simp [forestTreeSlice, extF, F, piRestrict, hPw]
      refine Or.inr ⟨α, inferInstance, inferInstance, F, ?_, ?_, ?_⟩
      · intro ω₁ ω₂ _ _ hFeq t ht
        rw [hcoords ω₁ t, hcoords ω₂ t]
        have ht_ge : ¬ t.1 < n - 1 := by
          intro hlt
          have hv : (forestStage n m T hm hmn t).1 = t.1 := by unfold forestStage; rw [dif_pos hlt]
          have : i.1 < (forestStage n m T hm hmn t).1 := Fin.lt_def.mp ht
          omega
        unfold forestEmitCoord; rw [dif_neg ht_ge, dif_neg ht_ge]
        let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        have hPv : P v := by
          have hv : (forestStage n m T hm hmn t).1 = (n - 1) + forestNodeTime v := by
            unfold forestStage; rw [dif_neg ht_ge]
          have : i.1 < (forestStage n m T hm hmn t).1 := Fin.lt_def.mp ht
          dsimp only [P]; omega
        have hωv : ω₁ v = ω₂ v := congrFun hFeq ⟨v, hPv⟩
        have hv_ge : ti ≤ forestNodeTime v := Nat.le_of_lt hPv
        change treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω₁ v.1) v.2 =
          treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω₂ v.1) v.2
        unfold treeNodeCoeff
        rw [hPairF v hv_ge ω₁, hPairF v hv_ge ω₂, hCtxF v hv_ge ω₁, hCtxF v hv_ge ω₂, hFeq]
        change (if treeNodeBudget v.2 ≤ c then 0 else chooseNodeCoeff _ _ _ (ω₁ v)) =
          (if treeNodeBudget v.2 ≤ c then 0 else chooseNodeCoeff _ _ _ (ω₂ v))
        rw [hωv]
      · intro z hz Bi A v
        have hBi_ge : ∀ t : Bi, ¬ t.1.1 < n - 1 := fun ⟨t, ht⟩ hlt => by
          have hst : (forestStage n m T hm hmn t).1 = i.1 :=
            congrArg Fin.val (Finset.mem_filter.mp ht).2
          unfold forestStage at hst; rw [dif_pos hlt] at hst; dsimp only at hlt hst; omega
        let emb : Bi → ForestNode n m T := fun t =>
          forestNodeEquiv n m T hm hmn
            ⟨t.1.1 - (n - 1), by have ht2 := t.1.2; have hge := hBi_ge t; unfold forestDim at ht2; omega⟩
        have hemb_inj : Function.Injective emb := fun t1 t2 heq => by
          have h1 := (forestNodeEquiv n m T hm hmn).injective heq
          have h1v := congrArg Fin.val h1
          dsimp only at h1v
          have hg1 := hBi_ge t1; have hg2 := hBi_ge t2
          exact Subtype.ext (Fin.ext (by omega))
        have hemb_time : ∀ t : Bi, forestNodeTime (emb t) = ti := fun t => by
          have hst : (forestStage n m T hm hmn t.1).1 = i.1 :=
            congrArg Fin.val (Finset.mem_filter.mp t.2).2
          unfold forestStage at hst; rw [dif_neg (hBi_ge t)] at hst; dsimp only at hst
          dsimp only [emb]; omega
        have hemb_notP : ∀ t : Bi, ¬ P (emb t) := fun t hP => by
          dsimp only [P] at hP; rw [hemb_time t] at hP; omega
        let g : Bi → α → ForestDraw → Finset.Icc (-1 : ℤ) 1 := fun t z0 d =>
          let u := emb t
          let p := treeNodeChildPair n m hm hmn c (forestTreeSlice (extF z0) u.1) u.2
          let ctx := treeNodeCtx n m hm hmn c .root (forestTreeSlice (extF z0) u.1) u.2
          clampCoord (if treeNodeBudget u.2 ≤ c then 0 else chooseNodeCoeff p.1 p.2 ctx d)
        have hA_eq : ∀ (t : Bi) (ω : ForestNode n m T → ForestDraw),
            A t.1 ω = g t (F ω) (ω (emb t)) := fun t ω => by
          dsimp only [A, g]
          rw [hcoords ω t.1]
          unfold forestEmitCoord; rw [dif_neg (hBi_ge t)]
          change clampCoord (treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω (emb t).1) (emb t).2) = _
          unfold treeNodeCoeff
          rw [hPairF (emb t) (by rw [hemb_time t]) ω, hCtxF (emb t) (by rw [hemb_time t]) ω]
          rfl
        have hA_fun : (fun ω (t : Bi) => A t.1 ω) = fun ω t => g t (F ω) (ω (emb t)) :=
          funext fun ω => funext fun t => hA_eq t ω
        have hA_single : ∀ t : Bi, A t.1 = fun ω => g t (F ω) (ω (emb t)) := fun t =>
          funext fun ω => hA_eq t ω
        rw [hA_fun]
        simp_rw [hA_single]
        exact prodPMF_condIndep_block (w := forestNodeWeight n m T pol c)
          (fun _ => sum_forestDrawWeight n m pol _) P emb hemb_inj hemb_notP g z hz v
      · intro t ht
        have ht_ge : ¬ t.1 < n - 1 := by
          intro hlt
          have hst : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
          unfold forestStage at hst; rw [dif_pos hlt] at hst; dsimp only at hst; omega
        let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
        have hv_time : forestNodeTime v = ti := by
          have hst : (forestStage n m T hm hmn t).1 = i.1 := congrArg Fin.val ht
          unfold forestStage at hst; rw [dif_neg ht_ge] at hst; dsimp only at hst
          dsimp only [v]; omega
        have hv_notP : ¬ P v := by dsimp only [P]; rw [hv_time]; omega
        have hv_bud_gt : c < treeNodeBudget v.2 := by
          have h1 : T - treeNodeBudget v.2 = ti := hv_time
          have h2 := treeNodeBudget_pos v.2
          have h3 := treeNodeBudget_le v.2
          omega
        have hv_lag : treeNodeBudget v.2 - 1 - c = j.1 - ((n - 1) + ti) := by
          have h1 : T - treeNodeBudget v.2 = ti := hv_time
          have h2 := treeNodeBudget_pos v.2
          have h3 := treeNodeBudget_le v.2
          omega
        let g0 : α → ForestDraw → Finset.Icc (-1 : ℤ) 1 := fun z0 d =>
          let p := treeNodeChildPair n m hm hmn c (forestTreeSlice (extF z0) v.1) v.2
          let ctx := treeNodeCtx n m hm hmn c .root (forestTreeSlice (extF z0) v.1) v.2
          clampCoord (chooseNodeCoeff p.1 p.2 ctx d)
        have hX_eq : (fun ω => clampCoord (coordsOfIntVec B
            (fun x => boolToInt (forestEmitBool n m T hm hmn c ω) x) t)) =
            fun ω => g0 (F ω) (ω v) := by
          funext ω
          rw [hcoords ω t]
          unfold forestEmitCoord; rw [dif_neg ht_ge]
          change clampCoord (treeNodeCoeff n m hm hmn c .root (forestTreeSlice ω v.1) v.2) = _
          unfold treeNodeCoeff
          rw [if_neg (not_le.mpr hv_bud_gt), hPairF v (by rw [hv_time]) ω,
              hCtxF v (by rw [hv_time]) ω]
          rfl
        rw [hX_eq]
        unfold forestPMF
        rw [prodPMF_rvCondEntropy_eq (w := forestNodeWeight n m T pol c)
          (fun _ => sum_forestDrawWeight n m pol _) P v hv_notP g0]
        have hlocal : ∀ ω : ForestNode n m T → ForestDraw,
            finEntropy (pushforwardLaw (forestNodeWeight n m T pol c v) (g0 (F ω))) =
              treeNodeLocalEnt n m hm hmn pol c .root v.2 (forestTreeSlice ω v.1) := fun ω => by
          unfold forestNodeWeight treeNodeWeight treeNodeLocalEnt g0
          congr 1; funext y; unfold pushforwardLaw
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hPairF v (by rw [hv_time]) ω, ← hCtxF v (by rw [hv_time]) ω]
        have hsum_eq : ∑ ω, prodPMF (forestNodeWeight n m T pol c) ω *
            finEntropy (pushforwardLaw (forestNodeWeight n m T pol c v) (g0 (F ω))) =
            ∑ ω, forestPMF n m T hm hmn pol c ω *
              treeNodeLocalEnt n m hm hmn pol c .root v.2 (forestTreeSlice ω v.1) :=
          Finset.sum_congr rfl fun ω _ => by rw [hlocal ω]; rfl
        rw [hsum_eq]
        rw [forestPMF_expect_treeSlice n m T hm hmn pol c v.1
          (treeNodeLocalEnt n m hm hmn pol c .root v.2)]
        have hlb : forestEntLB n m T hm hmn pol j t =
            roleEntLB n m hm hmn pol (forestNodeRole v) (treeNodeBudget v.2 - 1 - c) := by
          unfold forestEntLB; rw [dif_neg ht_ge]
          change (if hle : (n - 1) + forestNodeTime v ≤ j.1 then _ else 0) = _
          rw [hv_time, dif_pos (by omega), hv_lag]
        rw [hlb]
        exact treeNodeLocalEnt_expect_ge n m hm hmn pol hpol c v.2 hv_bud_gt

/-- Verifies the `hBudget` hypothesis of `strictEntropyCondition_of_interval_budget`. -/
theorem forest_hBudget (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hT : 1 ≤ T)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog3 : 1 < (15 / 16 : ℝ) * Real.log 3)
    (H0 : ℕ)
    (hOrdA : ∀ h < H0, 1 < forestPartialSumA n m hm hmn pol τ (h + 1) + τ ^ (h + 1))
    (hTermA : ∀ h < H0, 1 < forestPartialSumA n m hm hmn pol τ h +
        (1 - δ) * τ ^ h * forestEntA n m hm hmn pol h)
    (hTailA : 1 < forestPartialSumA n m hm hmn pol τ H0)
    (hOrdB : ∀ h < H0, 1 < forestPartialSumB n m hm hmn pol τ (h + 1) + τ ^ (h + 1))
    (hTermB : ∀ h < H0, 1 < forestPartialSumB n m hm hmn pol τ h +
        (1 - δ) * τ ^ h * forestEntB n m hm hmn pol h)
    (hTailB : 1 < forestPartialSumB n m hm hmn pol τ H0) :
    let S := forestFlagSystem n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
    let B := forestAdaptedBasis n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
    ∀ (t : Fin (forestDim n m T hm hmn)) (u : Fin ((n - 1) + T)),
      B.stage t ≤ u →
        (if u.1 + 1 < (n - 1) + T then S.c (B.stage t).castSucc - S.c u.succ
         else S.c (B.stage t).castSucc) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin ((n - 1) + T) => B.stage t ≤ j ∧ j ≤ u),
          S.width j * forestEntLB n m T hm hmn pol j t := by
  intro S B t u htu
  by_cases ht : t.1 < n - 1
  · let j0 : Fin ((n - 1) + T) := B.stage t
    have hj0_val : j0.1 = t.1 := by
      change (forestStage n m T hm hmn t).1 = t.1; unfold forestStage; rw [dif_pos ht]
    have hj0_mem : j0 ∈ Finset.univ.filter (fun j : Fin ((n - 1) + T) => B.stage t ≤ j ∧ j ≤ u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, htu⟩
    have hnonneg : ∀ j ∈ Finset.univ.filter (fun j : Fin ((n - 1) + T) => B.stage t ≤ j ∧ j ≤ u),
        0 ≤ S.width j * forestEntLB n m T hm hmn pol j t := fun j _ => by
      have hw : 0 ≤ S.width j := sub_nonneg.mpr (S.hc_anti j)
      have he : 0 ≤ forestEntLB n m T hm hmn pol j t := by
        unfold forestEntLB; rw [dif_pos ht]; split_ifs
        · exact Real.log_nonneg (by norm_num)
        · exact le_rfl
      exact mul_nonneg hw he
    have hsum_ge := Finset.single_le_sum hnonneg hj0_mem
    have hEnt0 : forestEntLB n m T hm hmn pol j0 t = Real.log 3 := by
      unfold forestEntLB; rw [dif_pos ht, if_pos hj0_val]
    have hci : S.c j0.castSucc = (1 / 16 : ℝ) ^ t.1 := by
      change forestScale n T τ δ j0.castSucc = _; unfold forestScale
      simp only [Fin.val_castSucc, hj0_val, if_pos ht]
    have hci1 : S.c j0.succ = (1 / 16 : ℝ) ^ (t.1 + 1) := by
      change forestScale n T τ δ j0.succ = _; unfold forestScale
      simp only [Fin.val_succ, hj0_val]
      by_cases h1 : t.1 + 1 < n - 1
      · rw [if_pos h1]
      · have h1eq : t.1 + 1 = n - 1 := by omega
        rw [if_neg h1, if_pos (by omega), h1eq]; simp
    have hw0 : S.width j0 = (15 / 16 : ℝ) * S.c j0.castSucc := by
      unfold FlagSystem.width; rw [hci, hci1, pow_succ]; ring
    have hci_pos : 0 < S.c j0.castSucc := by rw [hci]; positivity
    have hstrict : S.c j0.castSucc < S.width j0 * forestEntLB n m T hm hmn pol j0 t := by
      rw [hw0, hEnt0]
      have := mul_lt_mul_of_pos_right hlog3 hci_pos
      linarith
    have hlhs_le : (if u.1 + 1 < (n - 1) + T then S.c j0.castSucc - S.c u.succ
        else S.c j0.castSucc) ≤ S.c j0.castSucc := by
      split_ifs
      · have hc_pos : 0 ≤ S.c u.succ := le_of_lt (forestScale_pos n T hτ0 hδ0 u.succ)
        linarith
      · exact le_rfl
    exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstrict hsum_ge)
  · let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
    let ti := forestNodeTime v
    have hti_lt : ti < T := forestNodeTime_lt v
    have hi_val : (B.stage t).1 = (n - 1) + ti := by
      change (forestStage n m T hm hmn t).1 = _; unfold forestStage; rw [dif_neg ht]
    have htu_nat : (n - 1) + ti ≤ u.1 := by have := Fin.le_def.mp htu; omega
    have hu_lt_T : u.1 < (n - 1) + T := u.2
    have hci_eq : S.c (B.stage t).castSucc = (1 / 16 : ℝ) ^ (n - 1) * τ ^ ti := by
      change forestScale n T τ δ (B.stage t).castSucc = _
      unfold forestScale; simp only [Fin.val_castSucc]
      rw [hi_val, if_neg (by omega), if_pos (by omega)]
      have hsub : (n - 1) + ti - (n - 1) = ti := by omega
      rw [hsub]
    have hci_pos : 0 < S.c (B.stage t).castSucc := by rw [hci_eq]; positivity
    set L := u.1 - ((n - 1) + ti) + 1 with hL_def
    have hL_pos : 1 ≤ L := by omega
    -- Rewrite cleanly via `Fin L`!
    have hsum_fin :
        ∑ j ∈ Finset.univ.filter (fun j : Fin ((n - 1) + T) => B.stage t ≤ j ∧ j ≤ u),
          S.width j * forestEntLB n m T hm hmn pol j t =
        ∑ h : Fin L,
          S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ *
            roleEntLB n m hm hmn pol (forestNodeRole v) h.1 := by
      refine Finset.sum_bij (fun j hj =>
        ⟨j.1 - ((n - 1) + ti), by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          have h1' : (n - 1) + ti ≤ j.1 := by have := Fin.le_def.mp h1; omega
          have h2' : j.1 ≤ u.1 := Fin.le_def.mp h2
          omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j1 hj1 j2 hj2 heq
        have h1' : (n - 1) + ti ≤ j1.1 := by have := Fin.le_def.mp (Finset.mem_filter.mp hj1).2.1; omega
        have h2' : (n - 1) + ti ≤ j2.1 := by have := Fin.le_def.mp (Finset.mem_filter.mp hj2).2.1; omega
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro h _
        have hlt := h.2
        refine ⟨⟨(n - 1) + ti + h.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega),
          Fin.le_def.mpr (by dsimp; omega)⟩
      · intro j hj
        have h1' : (n - 1) + ti ≤ j.1 := by have := Fin.le_def.mp (Finset.mem_filter.mp hj).2.1; omega
        have hjeq : (⟨(n - 1) + ti + (j.1 - ((n - 1) + ti)), by omega⟩ : Fin ((n - 1) + T)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hjeq]
        congr 1
        unfold forestEntLB; rw [dif_neg ht]
        change (if hle : (n - 1) + ti ≤ j.1 then _ else 0) = _
        rw [dif_pos h1']
    rw [hsum_fin]
    have hw_ord : ∀ (h : ℕ) (hh : (n - 1) + ti + h + 1 < (n - 1) + T),
        S.width ⟨(n - 1) + ti + h, by omega⟩ = S.c (B.stage t).castSucc * ((1 - τ) * τ ^ h) := by
      intro h hh
      unfold FlagSystem.width
      change forestScale n T τ δ ⟨(n - 1) + ti + h, by omega⟩ -
        forestScale n T τ δ ⟨(n - 1) + ti + h + 1, by omega⟩ = _
      unfold forestScale
      simp only [if_neg (by omega : ¬ (n - 1) + ti + h < n - 1),
        if_pos (by omega : (n - 1) + ti + h < (n - 1) + T),
        if_neg (by omega : ¬ (n - 1) + ti + h + 1 < n - 1), if_pos hh]
      have hs1 : (n - 1) + ti + h - (n - 1) = ti + h := by omega
      have hs2 : (n - 1) + ti + h + 1 - (n - 1) = ti + h + 1 := by omega
      rw [hs1, hs2, hci_eq, pow_add, pow_add, pow_succ]; ring
    have hw_term : ∀ (h : ℕ) (hh : (n - 1) + ti + h + 1 = (n - 1) + T),
        S.width ⟨(n - 1) + ti + h, by omega⟩ = S.c (B.stage t).castSucc * ((1 - δ) * τ ^ h) := by
      intro h hh
      unfold FlagSystem.width
      change forestScale n T τ δ ⟨(n - 1) + ti + h, by omega⟩ -
        forestScale n T τ δ ⟨(n - 1) + ti + h + 1, by omega⟩ = _
      unfold forestScale
      simp only [if_neg (by omega : ¬ (n - 1) + ti + h < n - 1),
        if_pos (by omega : (n - 1) + ti + h < (n - 1) + T),
        if_neg (by omega : ¬ (n - 1) + ti + h + 1 < n - 1),
        if_neg (by omega : ¬ (n - 1) + ti + h + 1 < (n - 1) + T)]
      have hs1 : (n - 1) + ti + h - (n - 1) = ti + h := by omega
      have hs2 : T - 1 = ti + h := by omega
      rw [hs1, hs2, hci_eq, pow_add]; ring
    have hRoleCase : ∀ (ent : ℕ → ℝ) (psum : ℕ → ℝ)
        (hpsum_def : ∀ k, psum k = ∑ h ∈ Finset.range k, (1 - τ) * τ ^ h * ent h)
        (hent_eq : ∀ h, roleEntLB n m hm hmn pol (forestNodeRole v) h = ent h)
        (hent_nn : ∀ h, 0 ≤ ent h)
        (hpsum_mono : ∀ {a b}, a ≤ b → psum a ≤ psum b)
        (hOrd : ∀ h < H0, 1 < psum (h + 1) + τ ^ (h + 1))
        (hTerm : ∀ h < H0, 1 < psum h + (1 - δ) * τ ^ h * ent h)
        (hTail : 1 < psum H0),
        (if u.1 + 1 < (n - 1) + T then S.c (B.stage t).castSucc - S.c u.succ
         else S.c (B.stage t).castSucc) <
        ∑ h : Fin L, S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ *
          roleEntLB n m hm hmn pol (forestNodeRole v) h.1 := by
      intro ent psum hpsum_def hent_eq hent_nn hpsum_mono hOrd hTerm hTail
      simp_rw [hent_eq]
      split_ifs with hu_lt
      · have hlhs : S.c (B.stage t).castSucc - S.c u.succ = S.c (B.stage t).castSucc * (1 - τ ^ L) := by
          have hcu : S.c u.succ = S.c (B.stage t).castSucc * τ ^ L := by
            change forestScale n T τ δ u.succ = _
            unfold forestScale
            simp only [Fin.val_succ, if_neg (by omega : ¬ u.1 + 1 < n - 1), if_pos hu_lt]
            have hsub : u.1 + 1 - (n - 1) = ti + L := by omega
            rw [hsub, hci_eq, pow_add]; ring
          rw [hcu]; ring
        have hrhs : ∑ h : Fin L, S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ * ent h.1 =
            S.c (B.stage t).castSucc * psum L := by
          rw [hpsum_def L, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hh := h.2
          rw [hw_ord h.1 (by omega)]; ring
        rw [hlhs, hrhs]
        refine mul_lt_mul_of_pos_left ?_ hci_pos
        by_cases hLH : L ≤ H0
        · have h1 := hOrd (L - 1) (by omega)
          have hL1 : L - 1 + 1 = L := by omega
          rw [hL1] at h1; linarith
        · have h1 : 1 < psum L := lt_of_lt_of_le hTail (hpsum_mono (by omega))
          have h2 : 0 < τ ^ L := pow_pos hτ0 L
          linarith
      · have hu_eq : u.1 + 1 = (n - 1) + T := by omega
        have hrhs : ∑ h : Fin L, S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ * ent h.1 =
            S.c (B.stage t).castSucc * (psum (L - 1) + (1 - δ) * τ ^ (L - 1) * ent (L - 1)) := by
          have hSplitFin :
              ∑ h : Fin L, S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ * ent h.1 =
              (∑ h : Fin (L - 1), S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ * ent h.1) +
              S.width ⟨(n - 1) + ti + (L - 1), by omega⟩ * ent (L - 1) := by
            have hL1 : L - 1 + 1 = L := by omega
            let fFin : ∀ k : ℕ, k < L → ℝ := fun k hk =>
              S.width ⟨(n - 1) + ti + k, by omega⟩ * ent k
            have h1 := Fin.sum_univ_castSucc (n := L - 1)
              (fun h : Fin ((L - 1) + 1) => fFin h.1 (by omega))
            have heqL : ∑ h : Fin L, S.width ⟨(n - 1) + ti + h.1, by have := h.2; omega⟩ * ent h.1 =
                ∑ h : Fin ((L - 1) + 1), fFin h.1 (by omega) :=
              Fintype.sum_equiv (finCongr hL1.symm) _ _ (fun _ => rfl)
            rw [heqL, h1]; rfl
          rw [hSplitFin, hpsum_def (L - 1), mul_add, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          congr 1
          · refine Finset.sum_congr rfl fun h _ => ?_
            have hh := h.2
            rw [hw_ord h.1 (by omega)]; ring
          · rw [hw_term (L - 1) (by omega)]; ring
        rw [hrhs]
        conv_lhs => rw [← mul_one (S.c (B.stage t).castSucc)]
        refine mul_lt_mul_of_pos_left ?_ hci_pos
        by_cases hLH : L - 1 < H0
        · exact hTerm (L - 1) hLH
        · have h1 : 1 < psum (L - 1) := lt_of_lt_of_le hTail (hpsum_mono (by omega))
          have h2 : 0 ≤ (1 - δ) * τ ^ (L - 1) * ent (L - 1) :=
            mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hτ0.le _)) (hent_nn _)
          linarith
    cases hrole : forestNodeRole v
    · rw [← hrole]
      exact hRoleCase (forestEntA n m hm hmn pol) (forestPartialSumA n m hm hmn pol τ)
        (fun _ => rfl) (fun _ => by simp [roleEntLB, hrole])
        (forestEntA_nonneg n m hm hmn pol hpol)
        (fun h => forestPartialSumA_mono n m hm hmn pol hpol hτ0.le hτ1.le h)
        hOrdA hTermA hTailA
    · rw [← hrole]
      exact hRoleCase (forestEntA n m hm hmn pol) (forestPartialSumA n m hm hmn pol τ)
        (fun _ => rfl) (fun _ => by simp [roleEntLB, hrole])
        (forestEntA_nonneg n m hm hmn pol hpol)
        (fun h => forestPartialSumA_mono n m hm hmn pol hpol hτ0.le hτ1.le h)
        hOrdA hTermA hTailA
    · rw [← hrole]
      exact hRoleCase (forestEntB n m hm hmn pol) (forestPartialSumB n m hm hmn pol τ)
        (fun _ => rfl) (fun _ => by simp [roleEntLB, hrole])
        (forestEntB_nonneg n m hm hmn pol hpol)
        (fun h => forestPartialSumB_mono n m hm hmn pol hpol hτ0.le hτ1.le h)
        hOrdB hTermB hTailB

/-- **Main General Forest Lower Bound Theorem**:
Given any `(n, m)` readiness-conditioned sibling-coupled gate policy (`1 ≤ m < n`, `n < 2 * m`)
satisfying the finite `H0`-step ordinary, terminal, and tail budget margins for both roles `A` and `B`,
we obtain the unconditional lower bound `(1/16)^(n-1) * δ * τ^(T-1) ≤ beta (forestLeafCard n m T)`
for every horizon `T ≥ 1`. -/
theorem forest_beta_lower_bound (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hgap : n < 2 * m)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlog3 : 1 < (15 / 16 : ℝ) * Real.log 3)
    (H0 : ℕ)
    (hOrdA : ∀ h < H0, 1 < forestPartialSumA n m hm hmn pol τ (h + 1) + τ ^ (h + 1))
    (hTermA : ∀ h < H0, 1 < forestPartialSumA n m hm hmn pol τ h +
        (1 - δ) * τ ^ h * forestEntA n m hm hmn pol h)
    (hTailA : 1 < forestPartialSumA n m hm hmn pol τ H0)
    (hOrdB : ∀ h < H0, 1 < forestPartialSumB n m hm hmn pol τ (h + 1) + τ ^ (h + 1))
    (hTermB : ∀ h < H0, 1 < forestPartialSumB n m hm hmn pol τ h +
        (1 - δ) * τ ^ h * forestEntB n m hm hmn pol h)
    (hTailB : 1 < forestPartialSumB n m hm hmn pol τ H0)
    (T : ℕ) (hT : 1 ≤ T) :
    (1 / 16 : ℝ) ^ (n - 1) * δ * τ ^ (T - 1) ≤ beta (forestLeafCard n m T hm hmn) := by
  have : NeZero ((n - 1) + T) := ⟨by omega⟩
  let S := forestFlagSystem n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
  let B := forestAdaptedBasis n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1
  have hstrict : StrictEntropyCondition S :=
    strictEntropyCondition_of_interval_budget
      (forestScale_strict n T hT hτ0 hτ1 hδ1)
      (by change 0 < forestScale n T τ δ (Fin.last _); rw [forestScale_last]; positivity)
      B
      (forestEntLB n m T hm hmn pol)
      (forest_hEnt n m T hm hmn hgap hT pol hpol hτ0 hτ1 hδ0 hδ1)
      (fun t tMax ht => by
        have h := forest_hBudget n m T hm hmn hT pol hpol hτ0 hτ1 hδ0 hδ1 hlog3 H0
          hOrdA hTermA hTailA hOrdB hTermB hTailB t tMax ht
        by_cases heq : tMax.1 + 1 = (n - 1) + T
        · rw [if_pos heq]; rw [if_neg (by omega)] at h; exact h
        · rw [if_neg heq]; rw [if_pos (by have := tMax.2; omega)] at h; exact h)
  have hbeta := strict_entropy_implies_le_beta hstrict B
  have hlast : S.c (Fin.last ((n - 1) + T)) = (1 / 16 : ℝ) ^ (n - 1) * δ * τ ^ (T - 1) :=
    forestScale_last n T τ δ
  rwa [hlast] at hbeta

end EqualSumsRandomSets
