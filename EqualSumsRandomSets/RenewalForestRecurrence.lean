import EqualSumsRandomSets.RenewalForestLaw

/-!
# Readiness Recurrences and Exact Conditional Entropies for the Renewal Forest

Proves via the clean expectation operator `treeExpect` on a `u`-tree:
- the exact child-open probabilities `(L_h, S_h, F_h)` satisfy `forestLSF`,
- every active vertex `v` in a `u`-tree has expected local conditional entropy bounded below by
  `forestEntA h` (for `.root` and `.longChild`) or equal to `forestEntB h` (for `.shortChild`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Readiness recurrences `L_h, S_h, F_h` and conditional entropies `H_h^A, H_h^B` -/

/-- Combined readiness triple `(L_h, S_h, F_h)` at lag `h`, matching `ready28_verify.py` verbatim. -/
noncomputable def forestLSF (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) :
    ℕ → ℝ × ℝ × ℝ
  | h =>
    if h < m then (1, 1, 1)
    else if h < n then
      let fS := (forestLSF n m hm hmn pol (h - m)).2.2
      let s := fS * pol.bo (h - m)
      (1, s, s)
    else
      let l := (forestLSF n m hm hmn pol (h - n)).2.2
      let r := (forestLSF n m hm hmn pol (h - m)).2.2
      let ao := pol.ao (h - n)
      let at_ := pol.at_ (h - n)
      let bo := pol.bo (h - m)
      let bt := pol.bt (h - m)
      let e := pol.e (h - m)
      (l * ((1 - r) * ao + r * at_),
       r * ((1 - l) * bo + l * bt),
       l * r * (at_ * bt + e))
termination_by h => h
decreasing_by all_goals omega

noncomputable def forestL (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  (forestLSF n m hm hmn pol h).1

noncomputable def forestS (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  (forestLSF n m hm hmn pol h).2.1

noncomputable def forestF (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  (forestLSF n m hm hmn pol h).2.2

/-- Exact ternary conditional entropy at lag `h` for role `A` (long child). -/
noncomputable def forestTernA (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  let fd := forestF n m hm hmn pol (h + (n - m))
  (1 - fd) * ternaryEnt (pol.ao h) + fd * ternaryEnt (pol.at_ h)

/-- Exact ternary conditional entropy at lag `h` for role `B` (short child). -/
noncomputable def forestTernB (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  if h < n - m then ternaryEnt (pol.bo h)
  else
    let d := n - m
    let fd := forestF n m hm hmn pol (h - d)
    let t := pol.at_ (h - d)
    let K := t * ternaryEnt (pol.bt1 d h) + (1 - t) * ternaryEnt (pol.bt0 d h)
    (1 - fd) * ternaryEnt (pol.bo h) + fd * K

/-- Exact average conditional entropy at lag `h` for role `A` (and lower bound for roots). -/
noncomputable def forestEntA (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  let L := forestL n m hm hmn pol h
  let S := forestS n m hm hmn pol h
  let F := forestF n m hm hmn pol h
  (L + S - 2 * F) * Real.log 2 + F * forestTernA n m hm hmn pol h

/-- Exact average conditional entropy at lag `h` for role `B` (short child). -/
noncomputable def forestEntB (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (h : ℕ) : ℝ :=
  let L := forestL n m hm hmn pol h
  let S := forestS n m hm hmn pol h
  let F := forestF n m hm hmn pol h
  (L + S - 2 * F) * Real.log 2 + F * forestTernB n m hm hmn pol h

/-! ## 2. Clean `treeExpect` operator and Fubini splitting lemmas -/

/-- Single-vertex draw weight in a tree with cutoff `c`. -/
noncomputable def treeNodeWeight (n m : ℕ) (pol : GatePolicy) (c : ℕ) {u : ℕ}
    (v : TreeNode n m u) (d : ForestDraw) : ℝ :=
  forestDrawWeight n m pol (treeNodeBudget v - 1 - c) d

/-- Product PMF on a `u`-tree with cutoff `c`. -/
noncomputable def treePMF (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ) :
    (TreeNode n m u → ForestDraw) → ℝ :=
  @prodPMF (TreeNode n m u) ForestDraw (fintypeTreeNode n m hm hmn u) (treeNodeWeight n m pol c)

/-- Expectation operator under `treePMF` on a `u`-tree (encapsulating `fintypeTreeNode`). -/
noncomputable def treeExpect (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : (TreeNode n m u → ForestDraw) → ℝ) : ℝ :=
  letI := fintypeTreeNode n m hm hmn u
  ∑ ω : TreeNode n m u → ForestDraw, treePMF n m hm hmn pol c u ω * f ω

lemma treeExpect_congr {n m : ℕ} {hm : 1 ≤ m} {hmn : m < n} {pol : GatePolicy} {c u : ℕ}
    {f g : (TreeNode n m u → ForestDraw) → ℝ} (hfg : ∀ ω, f ω = g ω) :
    treeExpect n m hm hmn pol c u f = treeExpect n m hm hmn pol c u g := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn u
  exact Finset.sum_congr rfl fun ω _ => by rw [hfg ω]

lemma treeExpect_const (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ) (a : ℝ) :
    treeExpect n m hm hmn pol c u (fun _ => a) = a := by
  unfold treeExpect treePMF
  let _ := fintypeTreeNode n m hm hmn u
  rw [← Finset.sum_mul, prodPMF_sum_eq_one (w := treeNodeWeight n m pol c)
    (fun _ => sum_forestDrawWeight n m pol _), one_mul]

lemma treeExpect_add (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f g : (TreeNode n m u → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c u (fun ω => f ω + g ω) =
      treeExpect n m hm hmn pol c u f + treeExpect n m hm hmn pol c u g := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn u
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma treeExpect_sub (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f g : (TreeNode n m u → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c u (fun ω => f ω - g ω) =
      treeExpect n m hm hmn pol c u f - treeExpect n m hm hmn pol c u g := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn u
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma treeExpect_mul_const (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : (TreeNode n m u → ForestDraw) → ℝ) (a : ℝ) :
    treeExpect n m hm hmn pol c u (fun ω => f ω * a) = treeExpect n m hm hmn pol c u f * a := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn u
  simp_rw [← mul_assoc, ← Finset.sum_mul]

lemma treeExpect_const_mul (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (a : ℝ) (f : (TreeNode n m u → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c u (fun ω => a * f ω) = a * treeExpect n m hm hmn pol c u f := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn u
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma treeExpect_nonneg {n m : ℕ} {hm : 1 ≤ m} {hmn : m < n} {pol : GatePolicy}
    (hpol : ValidGatePolicy n m pol) {c u : ℕ} {f : (TreeNode n m u → ForestDraw) → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ treeExpect n m hm hmn pol c u f := by
  unfold treeExpect treePMF
  let _ := fintypeTreeNode n m hm hmn u
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg (prodPMF_nonneg (fun _ d => forestDrawWeight_nonneg hpol _ d) ω) (hf ω)

lemma treeExpect_le_one {n m : ℕ} {hm : 1 ≤ m} {hmn : m < n} {pol : GatePolicy}
    (hpol : ValidGatePolicy n m pol) {c u : ℕ} {f : (TreeNode n m u → ForestDraw) → ℝ}
    (hf : ∀ ω, f ω ≤ 1) : treeExpect n m hm hmn pol c u f ≤ 1 := by
  rw [← treeExpect_const n m hm hmn pol c u 1]
  unfold treeExpect treePMF
  let _ := fintypeTreeNode n m hm hmn u
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hf ω) (prodPMF_nonneg (fun _ d => forestDrawWeight_nonneg hpol _ d) ω)

lemma sum_ctxDraw_eq_zero (n m : ℕ) (pol : GatePolicy) (h : ℕ) (ctx : RoleCtx) :
    ∑ d : ForestDraw, forestDrawWeight n m pol h d * (if ctxDraw ctx d = 0 then (1 : ℝ) else 0) =
      ctxGateProb n m pol h ctx := by
  rw [sum_forestDrawWeight_ctxDraw n m pol h ctx (fun x => if x = 0 then (1 : ℝ) else 0),
      Fin.sum_univ_three]
  simp [ternaryWeight]

lemma sum_ctxDraw_ne_zero (n m : ℕ) (pol : GatePolicy) (h : ℕ) (ctx : RoleCtx) :
    ∑ d : ForestDraw, forestDrawWeight n m pol h d * (if ctxDraw ctx d ≠ 0 then (1 : ℝ) else 0) =
      1 - ctxGateProb n m pol h ctx := by
  rw [sum_forestDrawWeight_ctxDraw n m pol h ctx (fun x => if x ≠ 0 then (1 : ℝ) else 0),
      Fin.sum_univ_three]
  simp [ternaryWeight]

/-- Splitting a `(u + 1)`-tree expectation into `(ω .here, ωL, ωS)`. -/
lemma treeExpect_succ (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : ForestDraw → (TreeNode n m (u + 1 - n) → ForestDraw) →
      (TreeNode n m (u + 1 - m) → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c (u + 1)
      (fun ω => f (ω .here) (fun v => ω (.goLong v)) (fun v => ω (.goShort v))) =
      ∑ d : ForestDraw, forestDrawWeight n m pol (u - c) d *
        treeExpect n m hm hmn pol c (u + 1 - n) (fun ωL =>
          treeExpect n m hm hmn pol c (u + 1 - m) (fun ωS => f d ωL ωS)) := by
  unfold treeExpect
  let _ := fintypeTreeNode n m hm hmn (u + 1)
  let _ := fintypeTreeNode n m hm hmn (u + 1 - n)
  let _ := fintypeTreeNode n m hm hmn (u + 1 - m)
  let e : (TreeNode n m (u + 1) → ForestDraw) ≃
      ForestDraw × (TreeNode n m (u + 1 - n) → ForestDraw) ×
        (TreeNode n m (u + 1 - m) → ForestDraw) :=
    { toFun := fun ω => (ω .here, fun v => ω (.goLong v), fun v => ω (.goShort v))
      invFun := fun t v => match v with
        | .here => t.1
        | .goLong vL => t.2.1 vL
        | .goShort vS => t.2.2 vS
      left_inv := fun ω => funext fun v => by cases v <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e _
    (fun t => treePMF n m hm hmn pol c (u + 1) (e.symm t) * f t.1 t.2.1 t.2.2)
    (fun ω => by congr 1; exact congrArg _ (e.left_inv ω).symm)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ωL _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ωS _ => ?_
  have hprod : treePMF n m hm hmn pol c (u + 1) (e.symm (d, ωL, ωS)) =
      forestDrawWeight n m pol (u - c) d *
      treePMF n m hm hmn pol c (u + 1 - n) ωL *
      treePMF n m hm hmn pol c (u + 1 - m) ωS := by
    unfold treePMF prodPMF
    rw [Fintype.prod_equiv (treeNodeSuccEquiv n m u) _
      (fun s => treeNodeWeight n m pol c ((treeNodeSuccEquiv n m u).symm s)
        (e.symm (d, ωL, ωS) ((treeNodeSuccEquiv n m u).symm s)))
      (fun v => by cases v <;> rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type]
    change forestDrawWeight n m pol (u + 1 - 1 - c) d *
        ((∏ a₁, treeNodeWeight n m pol c a₁ (ωL a₁)) *
         (∏ a₂, treeNodeWeight n m pol c a₂ (ωS a₂))) = _
    rw [Nat.add_sub_cancel, mul_assoc]
  rw [hprod]; ring

lemma treeExpect_succ_children (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : (TreeNode n m (u + 1 - n) → ForestDraw) → (TreeNode n m (u + 1 - m) → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c (u + 1)
      (fun ω => f (fun v => ω (.goLong v)) (fun v => ω (.goShort v))) =
      treeExpect n m hm hmn pol c (u + 1 - n) (fun ωL =>
        treeExpect n m hm hmn pol c (u + 1 - m) (fun ωS => f ωL ωS)) := by
  rw [treeExpect_succ n m hm hmn pol c u (fun _ ωL ωS => f ωL ωS),
      ← Finset.sum_mul, sum_forestDrawWeight, one_mul]

lemma treeExpect_succ_goLong (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : (TreeNode n m (u + 1 - n) → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c (u + 1) (fun ω => f (fun v => ω (.goLong v))) =
      treeExpect n m hm hmn pol c (u + 1 - n) f := by
  rw [treeExpect_succ_children n m hm hmn pol c u (fun ωL _ => f ωL)]
  exact treeExpect_congr fun ωL => treeExpect_const _ _ _ _ _ _ _ _

lemma treeExpect_succ_goShort (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : (TreeNode n m (u + 1 - m) → ForestDraw) → ℝ) :
    treeExpect n m hm hmn pol c (u + 1) (fun ω => f (fun v => ω (.goShort v))) =
      treeExpect n m hm hmn pol c (u + 1 - m) f := by
  rw [treeExpect_succ_children n m hm hmn pol c u (fun _ ωS => f ωS), treeExpect_const]

lemma treeExpect_succ_here (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy) (c u : ℕ)
    (f : ForestDraw → ℝ) :
    treeExpect n m hm hmn pol c (u + 1) (fun ω => f (ω .here)) =
      ∑ d : ForestDraw, forestDrawWeight n m pol (u - c) d * f d := by
  rw [treeExpect_succ n m hm hmn pol c u (fun d _ _ => f d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [treeExpect_const]

/-- Boolean readiness predicate at the root of a `u`-tree. -/
def treeIsReady (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c u : ℕ)
    (ω : TreeNode n m u → ForestDraw) : Bool :=
  (treeChildAllowed n m hm hmn c u ω).1 == .both &&
  (treeChildAllowed n m hm hmn c u ω).2 == .both

/-- Root-splitting lemma on a `(k + 1)`-tree: any function of `(treeIsReady, ω .here)`
splits into the independent expectation over `treeIsReady` and the single draw `ω .here`. -/
lemma treeExpect_ready_here (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (c k : ℕ) (G : Bool → ForestDraw → ℝ) :
    let pR := treeExpect n m hm hmn pol c (k + 1)
      (fun ω => if treeIsReady n m hm hmn c (k + 1) ω then (1 : ℝ) else 0)
    treeExpect n m hm hmn pol c (k + 1)
      (fun ω => G (treeIsReady n m hm hmn c (k + 1) ω) (ω .here)) =
      pR * (∑ d : ForestDraw, forestDrawWeight n m pol (k - c) d * G true d) +
      (1 - pR) * (∑ d : ForestDraw, forestDrawWeight n m pol (k - c) d * G false d) := by
  have hpart : ∀ (b : Bool),
      treeExpect n m hm hmn pol c (k + 1)
        (fun ω => (if treeIsReady n m hm hmn c (k + 1) ω = b then (1 : ℝ) else 0) * G b (ω .here)) =
      treeExpect n m hm hmn pol c (k + 1)
        (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = b then (1 : ℝ) else 0) *
      (∑ d : ForestDraw, forestDrawWeight n m pol (k - c) d * G b d) := fun b => by
    unfold treeExpect treePMF
    let _ := fintypeTreeNode n m hm hmn (k + 1)
    rw [prodPMF_expect_indep_disjoint
      (w := treeNodeWeight n m pol c (u := k + 1))
      (fun _ => sum_forestDrawWeight n m pol _)
      (P := fun v : TreeNode n m (k + 1) => v ≠ .here)
      (Q := fun v : TreeNode n m (k + 1) => v = .here)
      (fun _ hp hq => hp hq)
      (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = b then (1 : ℝ) else 0)
      (fun ω => G b (ω .here))
      (fun ω₁ ω₂ heq => by
        unfold treeIsReady
        have hca := treeChildAllowed_congr_lt n m hm hmn c (k + 1) (k + 1) (by omega) ω₁ ω₂
          fun v hv => heq v (by intro hveq; subst hveq; change k + 1 < k + 1 at hv; omega)
        rw [hca])
      (fun ω₁ ω₂ heq => by rw [heq .here rfl])]
    congr 1
    exact treeExpect_succ_here n m hm hmn pol c k (G b)
  have hfalse : treeExpect n m hm hmn pol c (k + 1)
      (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = false then (1 : ℝ) else 0) =
      1 - treeExpect n m hm hmn pol c (k + 1)
        (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = true then (1 : ℝ) else 0) := by
    calc treeExpect n m hm hmn pol c (k + 1)
            (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = false then (1 : ℝ) else 0)
        = treeExpect n m hm hmn pol c (k + 1)
            (fun ω => (1 : ℝ) - (if treeIsReady n m hm hmn c (k + 1) ω = true then (1 : ℝ) else 0)) :=
          treeExpect_congr fun ω => by cases treeIsReady n m hm hmn c (k + 1) ω <;> simp
      _ = treeExpect n m hm hmn pol c (k + 1) (fun _ => (1 : ℝ)) -
          treeExpect n m hm hmn pol c (k + 1)
            (fun ω => if treeIsReady n m hm hmn c (k + 1) ω = true then (1 : ℝ) else 0) :=
          treeExpect_sub _ _ _ _ _ _ _ _ _
      _ = _ := by rw [treeExpect_const]
  have hsplit : treeExpect n m hm hmn pol c (k + 1)
      (fun ω => G (treeIsReady n m hm hmn c (k + 1) ω) (ω .here)) =
      treeExpect n m hm hmn pol c (k + 1)
        (fun ω => (if treeIsReady n m hm hmn c (k + 1) ω = true then (1 : ℝ) else 0) * G true (ω .here)) +
      treeExpect n m hm hmn pol c (k + 1)
        (fun ω => (if treeIsReady n m hm hmn c (k + 1) ω = false then (1 : ℝ) else 0) * G false (ω .here)) := by
    rw [← treeExpect_add]
    exact treeExpect_congr fun ω => by cases treeIsReady n m hm hmn c (k + 1) ω <;> simp
  rw [hsplit, hpart true, hpart false, hfalse]

/-- Two-tree version of `treeExpect_ready_here` for a coupled sibling pair `(kL + 1, kS + 1)`. -/
lemma treeExpect_pair_ready_here (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (c kL kS : ℕ) (F : Bool → ForestDraw → Bool → ForestDraw → ℝ) :
    let pRL := treeExpect n m hm hmn pol c (kL + 1)
      (fun ω => if treeIsReady n m hm hmn c (kL + 1) ω then (1 : ℝ) else 0)
    let pRS := treeExpect n m hm hmn pol c (kS + 1)
      (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω then (1 : ℝ) else 0)
    treeExpect n m hm hmn pol c (kL + 1) (fun ωL =>
      treeExpect n m hm hmn pol c (kS + 1) (fun ωS =>
        F (treeIsReady n m hm hmn c (kL + 1) ωL) (ωL .here)
          (treeIsReady n m hm hmn c (kS + 1) ωS) (ωS .here))) =
      ∑ bL : Bool, ∑ bS : Bool,
        (if bL then pRL else 1 - pRL) * (if bS then pRS else 1 - pRS) *
        ∑ dL : ForestDraw, ∑ dS : ForestDraw,
          forestDrawWeight n m pol (kL - c) dL *
          forestDrawWeight n m pol (kS - c) dS * F bL dL bS dS := by
  have hinner : ∀ ωL : TreeNode n m (kL + 1) → ForestDraw,
      treeExpect n m hm hmn pol c (kS + 1) (fun ωS =>
        F (treeIsReady n m hm hmn c (kL + 1) ωL) (ωL .here)
          (treeIsReady n m hm hmn c (kS + 1) ωS) (ωS .here)) =
      (let pRS := treeExpect n m hm hmn pol c (kS + 1)
         (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω then (1 : ℝ) else 0)
       pRS * (∑ dS, forestDrawWeight n m pol (kS - c) dS *
         F (treeIsReady n m hm hmn c (kL + 1) ωL) (ωL .here) true dS) +
       (1 - pRS) * (∑ dS, forestDrawWeight n m pol (kS - c) dS *
         F (treeIsReady n m hm hmn c (kL + 1) ωL) (ωL .here) false dS)) := fun ωL =>
    treeExpect_ready_here n m hm hmn pol c kS
      (fun bS dS => F (treeIsReady n m hm hmn c (kL + 1) ωL) (ωL .here) bS dS)
  rw [treeExpect_congr hinner]
  rw [treeExpect_ready_here n m hm hmn pol c kL
    (fun bL dL =>
      let pRS := treeExpect n m hm hmn pol c (kS + 1)
        (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω then (1 : ℝ) else 0)
      pRS * (∑ dS, forestDrawWeight n m pol (kS - c) dS * F bL dL true dS) +
      (1 - pRS) * (∑ dS, forestDrawWeight n m pol (kS - c) dS * F bL dL false dS))]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have hexp : ∀ (bL : Bool),
      ∑ dL : ForestDraw, forestDrawWeight n m pol (kL - c) dL *
        ((treeExpect n m hm hmn pol c (kS + 1)
            (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω = true then (1 : ℝ) else 0)) *
          (∑ dS, forestDrawWeight n m pol (kS - c) dS * F bL dL true dS) +
         (1 - treeExpect n m hm hmn pol c (kS + 1)
            (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω = true then (1 : ℝ) else 0)) *
          (∑ dS, forestDrawWeight n m pol (kS - c) dS * F bL dL false dS)) =
      (treeExpect n m hm hmn pol c (kS + 1)
          (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω = true then (1 : ℝ) else 0)) *
        (∑ dL, ∑ dS, forestDrawWeight n m pol (kL - c) dL *
          forestDrawWeight n m pol (kS - c) dS * F bL dL true dS) +
      (1 - treeExpect n m hm hmn pol c (kS + 1)
          (fun ω => if treeIsReady n m hm hmn c (kS + 1) ω = true then (1 : ℝ) else 0)) *
        (∑ dL, ∑ dS, forestDrawWeight n m pol (kL - c) dL *
          forestDrawWeight n m pol (kS - c) dS * F bL dL false dS) := fun bL => by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun dL _ => Finset.sum_congr rfl fun dS _ => by ring
  rw [hexp true, hexp false]; ring

/-! ## 3. Exact child-open probabilities `(L_h, S_h, F_h)` -/

lemma treeRootAllowedFrom_beq_both {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c k : ℕ)
    (hk : c < k + 1) (ctx : RoleCtx) (ω : TreeNode n m (k + 1) → ForestDraw) :
    (treeRootAllowedFrom c (k + 1) (treeChildAllowed n m hm hmn c (k + 1) ω) ctx ω == .both) =
      (treeIsReady n m hm hmn c (k + 1) ω && (ctxDraw ctx (ω .here) == 0)) := by
  dsimp only [treeRootAllowedFrom, treeIsReady]
  rw [if_neg (by omega : ¬ k + 1 ≤ c)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, nextAllowed_eq_both_iff, and_assoc]

/-- Exact child-open probabilities `(L_h, S_h, F_h)` at every active `u`-tree (`c < u`, `h = u - 1 - c`). -/
theorem treeChildAllowed_probs (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) (c : ℕ) :
    ∀ (u : ℕ) (_hcu : c < u),
      let h := u - 1 - c
      treeExpect n m hm hmn pol c u
        (fun ω => if (treeChildAllowed n m hm hmn c u ω).1 = .both then (1 : ℝ) else 0) =
          forestL n m hm hmn pol h ∧
      treeExpect n m hm hmn pol c u
        (fun ω => if (treeChildAllowed n m hm hmn c u ω).2 = .both then (1 : ℝ) else 0) =
          forestS n m hm hmn pol h ∧
      treeExpect n m hm hmn pol c u
        (fun ω => if treeIsReady n m hm hmn c u ω then (1 : ℝ) else 0) =
          forestF n m hm hmn pol h := by
  have htriv : ∀ (k : ℕ) (_ : k ≤ c) p ctx (ωk : TreeNode n m k → ForestDraw),
      treeRootAllowedFrom c k p ctx ωk = .both := by
    intro k hk p ctx ωk; cases k with | zero => rfl | succ k' => simp [treeRootAllowedFrom, hk]
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hcu
    cases u with
    | zero => omega
    | succ u' =>
      have hnotle : ¬ u' + 1 ≤ c := by omega
      set h := u' - c with hh_def
      have hh_eq : u' + 1 - 1 - c = h := by omega
      have hstep_val : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
          treeChildAllowed n m hm hmn c (u' + 1) ω =
            (let ωL := fun v => ω (.goLong v)
             let ωS := fun v => ω (.goShort v)
             let pL := treeChildAllowed n m hm hmn c (u' + 1 - n) ωL
             let pS := treeChildAllowed n m hm hmn c (u' + 1 - m) ωS
             let rL := treeIsReady n m hm hmn c (u' + 1 - n) ωL
             let rS := treeIsReady n m hm hmn c (u' + 1 - m) ωS
             let aL := treeRootAllowedFrom c (u' + 1 - n) pL (.longChild rS) ωL
             let ctxS := if c < u' + 1 - n then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
             let aS := treeRootAllowedFrom c (u' + 1 - m) pS ctxS ωS
             (aL, aS)) := fun ω => by
        conv_lhs => unfold treeChildAllowed
        rw [if_neg hnotle]; rfl
      by_cases hhm : h < m
      · have hLle : u' + 1 - n ≤ c := by omega
        have hSle : u' + 1 - m ≤ c := by omega
        have hpair : ∀ ω, treeChildAllowed n m hm hmn c (u' + 1) ω = (.both, .both) := fun ω => by
          rw [hstep_val]; dsimp only; rw [htriv _ hLle, htriv _ hSle]
        have hLSF : forestLSF n m hm hmn pol h = (1, 1, 1) := by
          unfold forestLSF; rw [if_pos hhm]
        dsimp only [forestL, forestS, forestF]
        rw [hh_eq, hLSF]
        refine ⟨?_, ?_, ?_⟩
        · rw [treeExpect_congr (g := fun _ => (1 : ℝ)) fun ω => by simp [hpair ω]]
          exact treeExpect_const _ _ _ _ _ _ _ _
        · rw [treeExpect_congr (g := fun _ => (1 : ℝ)) fun ω => by simp [hpair ω]]
          exact treeExpect_const _ _ _ _ _ _ _ _
        · rw [treeExpect_congr (g := fun _ => (1 : ℝ)) fun ω => by simp [treeIsReady, hpair ω]]
          exact treeExpect_const _ _ _ _ _ _ _ _
      · by_cases hhn : h < n
        · have hLle : u' + 1 - n ≤ c := by omega
          have hSlt : c < u' + 1 - m := by omega
          have hLSF : forestLSF n m hm hmn pol h =
              (1, forestF n m hm hmn pol (h - m) * pol.bo (h - m),
                  forestF n m hm hmn pol (h - m) * pol.bo (h - m)) := by
            conv_lhs => unfold forestLSF
            rw [if_neg hhm, if_pos hhn]; rfl
          have ihS := (ih (u' + 1 - m) (by omega) hSlt).2.2
          have hSm_eq : u' + 1 - m - 1 - c = h - m := by omega
          rw [hSm_eq] at ihS
          have haL : ∀ ω, (treeChildAllowed n m hm hmn c (u' + 1) ω).1 = .both := fun ω => by
            rw [hstep_val]; exact htriv (u' + 1 - n) hLle _ _ _
          have hprobS : treeExpect n m hm hmn pol c (u' + 1)
              (fun ω => if (treeChildAllowed n m hm hmn c (u' + 1) ω).2 = .both then (1 : ℝ) else 0) =
              forestF n m hm hmn pol (h - m) * pol.bo (h - m) := by
            have hrew : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
                (if (treeChildAllowed n m hm hmn c (u' + 1) ω).2 = .both then (1 : ℝ) else 0) =
                  (if (treeRootAllowedFrom c (u' + 1 - m)
                      (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun v => ω (.goShort v)))
                      .shortSolo (fun v => ω (.goShort v)) == .both) then (1 : ℝ) else 0) := fun ω => by
              simp only [hstep_val, if_neg (not_lt.mpr hLle), beq_iff_eq]
            rw [treeExpect_congr hrew,
                treeExpect_succ_goShort n m hm hmn pol c u' (fun ωS =>
                  if (treeRootAllowedFrom c (u' + 1 - m) (treeChildAllowed n m hm hmn c (u' + 1 - m) ωS)
                      .shortSolo ωS == .both) then (1 : ℝ) else 0)]
            have hS_succ : u' - m + 1 = u' + 1 - m := by omega
            have hS_lag : u' - m - c = h - m := by omega
            revert ihS
            generalize hkS_g : u' + 1 - m = kS_g at hS_succ hSlt ⊢
            subst hS_succ
            intro ihS
            rw [treeExpect_congr (g := fun ωS =>
              if treeIsReady n m hm hmn c (u' - m + 1) ωS && (ctxDraw .shortSolo (ωS .here) == 0)
              then (1 : ℝ) else 0) fun ωS => by
              rw [treeRootAllowedFrom_beq_both hm hmn c (u' - m) hSlt]]
            rw [treeExpect_ready_here n m hm hmn pol c (u' - m)
              (fun b d => if b && (ctxDraw .shortSolo d == 0) then (1 : ℝ) else 0)]
            rw [ihS, hS_lag]
            simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              mul_zero, Finset.sum_const_zero, add_zero, beq_iff_eq]
            rw [sum_ctxDraw_eq_zero]; rfl
          dsimp only [forestL, forestS, forestF]
          rw [hh_eq, hLSF]
          refine ⟨?_, hprobS, ?_⟩
          · rw [treeExpect_congr (g := fun _ => (1 : ℝ)) fun ω => by simp [haL ω]]
            exact treeExpect_const _ _ _ _ _ _ _ _
          · rw [treeExpect_congr (g := fun ω =>
              if (treeChildAllowed n m hm hmn c (u' + 1) ω).2 = .both then (1 : ℝ) else 0)
              fun ω => by simp [treeIsReady, haL ω, beq_iff_eq]]
            exact hprobS
        · have hLlt : c < u' + 1 - n := by omega
          have hSlt : c < u' + 1 - m := by omega
          have ihL := (ih (u' + 1 - n) (by omega) hLlt).2.2
          have ihS := (ih (u' + 1 - m) (by omega) hSlt).2.2
          have hLn_eq : u' + 1 - n - 1 - c = h - n := by omega
          have hSm_eq : u' + 1 - m - 1 - c = h - m := by omega
          rw [hLn_eq] at ihL; rw [hSm_eq] at ihS
          set l := forestF n m hm hmn pol (h - n)
          set r := forestF n m hm hmn pol (h - m)
          set ao := pol.ao (h - n)
          set at_ := pol.at_ (h - n)
          set bo := pol.bo (h - m)
          set bt := pol.bt (h - m)
          set e := pol.e (h - m)
          have hLSF : forestLSF n m hm hmn pol h =
              (l * ((1 - r) * ao + r * at_),
               r * ((1 - l) * bo + l * bt),
               l * r * (at_ * bt + e)) := by
            conv_lhs => unfold forestLSF; rw [if_neg hhm, if_neg hhn]
            rfl
          have hMaster : ∀ (G : Bool → Bool → ℝ),
              treeExpect n m hm hmn pol c (u' + 1)
                (fun ω => G ((treeChildAllowed n m hm hmn c (u' + 1) ω).1 == .both)
                            ((treeChildAllowed n m hm hmn c (u' + 1) ω).2 == .both)) =
              ∑ bL : Bool, ∑ bS : Bool,
                (if bL then l else 1 - l) * (if bS then r else 1 - r) *
                ∑ dL : ForestDraw, ∑ dS : ForestDraw,
                  forestDrawWeight n m pol (h - n) dL *
                  forestDrawWeight n m pol (h - m) dS *
                  G (bL && (ctxDraw (.longChild bS) dL == 0))
                    (bS && (ctxDraw (.shortCoupled bL (bL && (ctxDraw (.longChild bS) dL == 0))) dS == 0)) := by
            intro G
            have hL_succ : u' - n + 1 = u' + 1 - n := by omega
            have hS_succ : u' - m + 1 = u' + 1 - m := by omega
            have hL_lag : u' - n - c = h - n := by omega
            have hS_lag : u' - m - c = h - m := by omega
            let fLS : (TreeNode n m (u' + 1 - n) → ForestDraw) →
                (TreeNode n m (u' + 1 - m) → ForestDraw) → ℝ := fun ωL ωS =>
              let pL := treeChildAllowed n m hm hmn c (u' + 1 - n) ωL
              let pS := treeChildAllowed n m hm hmn c (u' + 1 - m) ωS
              let rL := treeIsReady n m hm hmn c (u' + 1 - n) ωL
              let rS := treeIsReady n m hm hmn c (u' + 1 - m) ωS
              let aL := treeRootAllowedFrom c (u' + 1 - n) pL (.longChild rS) ωL
              let ctxS := if c < u' + 1 - n then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
              let aS := treeRootAllowedFrom c (u' + 1 - m) pS ctxS ωS
              G (aL == .both) (aS == .both)
            rw [treeExpect_congr (g := fun ω => fLS (fun v => ω (.goLong v)) (fun v => ω (.goShort v)))
                  fun ω => by rw [hstep_val]]
            rw [treeExpect_succ_children n m hm hmn pol c u' fLS]
            have hEv := treeExpect_pair_ready_here n m hm hmn pol c (u' - n) (u' - m)
              (fun bL dL bS dS =>
                G (bL && (ctxDraw (.longChild bS) dL == 0))
                  (bS && (ctxDraw (.shortCoupled bL (bL && (ctxDraw (.longChild bS) dL == 0))) dS == 0)))
            rw [hL_lag, hS_lag] at hEv
            dsimp only [fLS]
            revert ihL ihS
            generalize hkL_g : u' + 1 - n = kL_g at hL_succ hLlt ⊢
            generalize hkS_g : u' + 1 - m = kS_g at hS_succ hSlt ⊢
            subst hL_succ; subst hS_succ
            intro ihL ihS
            have hEqIn : ∀ ωL ωS,
                (let pL := treeChildAllowed n m hm hmn c (u' - n + 1) ωL
                 let pS := treeChildAllowed n m hm hmn c (u' - m + 1) ωS
                 let rL := treeIsReady n m hm hmn c (u' - n + 1) ωL
                 let rS := treeIsReady n m hm hmn c (u' - m + 1) ωS
                 let aL := treeRootAllowedFrom c (u' - n + 1) pL (.longChild rS) ωL
                 let ctxS := if c < u' - n + 1 then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
                 let aS := treeRootAllowedFrom c (u' - m + 1) pS ctxS ωS
                 G (aL == .both) (aS == .both)) =
                G (treeIsReady n m hm hmn c (u' - n + 1) ωL &&
                   (ctxDraw (.longChild (treeIsReady n m hm hmn c (u' - m + 1) ωS)) (ωL .here) == 0))
                  (treeIsReady n m hm hmn c (u' - m + 1) ωS &&
                   (ctxDraw (.shortCoupled (treeIsReady n m hm hmn c (u' - n + 1) ωL)
                     (treeIsReady n m hm hmn c (u' - n + 1) ωL &&
                      (ctxDraw (.longChild (treeIsReady n m hm hmn c (u' - m + 1) ωS)) (ωL .here) == 0)))
                     (ωS .here) == 0)) := fun ωL ωS => by
              dsimp only
              rw [if_pos hLlt, treeRootAllowedFrom_beq_both hm hmn c (u' - n) hLlt,
                  treeRootAllowedFrom_beq_both hm hmn c (u' - m) hSlt]
            rw [treeExpect_congr (fun ωL => treeExpect_congr (hEqIn ωL))]
            rw [hEv, ihL, ihS]
          have hd_hm : n - m ≤ h - m := by omega
          have hsub_hm : h - m - (n - m) = h - n := by omega
          have hbt1_eq : effBt1 n m pol (h - m) = bt + e / at_ := by
            unfold effBt1 GatePolicy.bt1; rw [if_pos hd_hm, hsub_hm]
          have hbt0_eq : effBt0 n m pol (h - m) = bt - e / (1 - at_) := by
            unfold effBt0 GatePolicy.bt0; rw [if_pos hd_hm, hsub_hm]
          have hat_ne : at_ ≠ 0 := (hpol.at_pos (h - n)).ne'
          have h1at_ne : 1 - at_ ≠ 0 := by linarith [hpol.at_lt (h - n)]
          dsimp only [forestL, forestS, forestF]
          rw [hh_eq, hLSF]
          refine ⟨?_, ?_, ?_⟩
          · -- `L_h`
            rw [treeExpect_congr (g := fun ω =>
                  if ((treeChildAllowed n m hm hmn c (u' + 1) ω).1 == .both) then (1 : ℝ) else 0)
                  fun ω => by simp [beq_iff_eq]]
            rw [hMaster (fun oL _ => if oL then (1 : ℝ) else 0)]
            simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
              Bool.false_and, mul_zero, Finset.sum_const_zero, add_zero]
            have h1d : ∀ (bS : Bool),
                ∑ dL : ForestDraw, ∑ dS : ForestDraw,
                  forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                    (if (ctxDraw (.longChild bS) dL == 0) = true then (1 : ℝ) else 0) =
                ctxGateProb n m pol (h - n) (.longChild bS) := fun bS => by
              have hstep : ∀ dL : ForestDraw,
                  ∑ dS : ForestDraw,
                    forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                      (if (ctxDraw (.longChild bS) dL == 0) = true then (1 : ℝ) else 0) =
                  forestDrawWeight n m pol (h - n) dL *
                    (if ctxDraw (.longChild bS) dL = 0 then (1 : ℝ) else 0) := fun dL => by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_forestDrawWeight, mul_one,
                  beq_iff_eq]
              simp_rw [hstep]; exact sum_ctxDraw_eq_zero n m pol (h - n) (.longChild bS)
            rw [h1d true, h1d false]; simp only [ctxGateProb]; ring
          · -- `S_h`
            rw [treeExpect_congr (g := fun ω =>
                  if ((treeChildAllowed n m hm hmn c (u' + 1) ω).2 == .both) then (1 : ℝ) else 0)
                  fun ω => by simp [beq_iff_eq]]
            rw [hMaster (fun _ oS => if oS then (1 : ℝ) else 0)]
            simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
              Bool.false_and, mul_zero, Finset.sum_const_zero, add_zero]
            have hS_tt : ∑ dL : ForestDraw, ∑ dS : ForestDraw,
                forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                  (if (ctxDraw (.shortCoupled true (ctxDraw (.longChild true) dL == 0)) dS == 0) = true
                   then (1 : ℝ) else 0) = bt := by
              have hstep : ∀ dL : ForestDraw,
                  ∑ dS : ForestDraw,
                    forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                      (if (ctxDraw (.shortCoupled true (ctxDraw (.longChild true) dL == 0)) dS == 0) = true
                       then (1 : ℝ) else 0) =
                  (forestDrawWeight n m pol (h - n) dL *
                    (if ctxDraw (.longChild true) dL = 0 then (1 : ℝ) else 0)) * effBt1 n m pol (h - m) +
                  (forestDrawWeight n m pol (h - n) dL *
                    (if ctxDraw (.longChild true) dL ≠ 0 then (1 : ℝ) else 0)) * effBt0 n m pol (h - m) :=
                fun dL => by
                  simp_rw [mul_assoc, ← Finset.mul_sum]
                  by_cases hz : ctxDraw (.longChild true) dL = 0
                  · simp only [hz, beq_self_eq_true, ↓reduceIte, beq_iff_eq, ne_eq, not_true_eq_false]
                    rw [sum_ctxDraw_eq_zero]; simp [ctxGateProb]
                  · simp only [hz, beq_false_of_ne hz, ↓reduceIte, beq_iff_eq, ne_eq, not_false_eq_true]
                    rw [sum_ctxDraw_eq_zero]; simp [ctxGateProb]
              simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ctxDraw_eq_zero,
                sum_ctxDraw_ne_zero]
              simp only [ctxGateProb, hbt1_eq, hbt0_eq]
              field_simp [hat_ne, h1at_ne]; ring
            have hS_ft : ∑ dL : ForestDraw, ∑ dS : ForestDraw,
                forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                  (if (ctxDraw (.shortCoupled false false) dS == 0) = true then (1 : ℝ) else 0) = bo := by
              simp_rw [mul_assoc, ← Finset.mul_sum, beq_iff_eq, sum_ctxDraw_eq_zero,
                ← Finset.sum_mul, sum_forestDrawWeight, one_mul]; rfl
            rw [hS_tt, hS_ft]; ring
          · -- `F_h`
            change treeExpect n m hm hmn pol c (u' + 1)
              (fun ω => if ((treeChildAllowed n m hm hmn c (u' + 1) ω).1 == .both) &&
                           ((treeChildAllowed n m hm hmn c (u' + 1) ω).2 == .both) then (1 : ℝ) else 0) = _
            rw [hMaster (fun oL oS => if oL && oS then (1 : ℝ) else 0)]
            simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
              Bool.false_and, Bool.and_false, mul_zero, Finset.sum_const_zero, add_zero]
            have hF_tt : ∑ dL : ForestDraw, ∑ dS : ForestDraw,
                forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                  (if ((ctxDraw (.longChild true) dL == 0) &&
                       (ctxDraw (.shortCoupled true (ctxDraw (.longChild true) dL == 0)) dS == 0)) = true
                   then (1 : ℝ) else 0) = at_ * bt + e := by
              have hstep : ∀ dL : ForestDraw,
                  ∑ dS : ForestDraw,
                    forestDrawWeight n m pol (h - n) dL * forestDrawWeight n m pol (h - m) dS *
                      (if ((ctxDraw (.longChild true) dL == 0) &&
                           (ctxDraw (.shortCoupled true (ctxDraw (.longChild true) dL == 0)) dS == 0)) = true
                       then (1 : ℝ) else 0) =
                  (forestDrawWeight n m pol (h - n) dL *
                    (if ctxDraw (.longChild true) dL = 0 then (1 : ℝ) else 0)) *
                    effBt1 n m pol (h - m) := fun dL => by
                by_cases hz : ctxDraw (.longChild true) dL = 0
                · simp only [hz, beq_self_eq_true, Bool.true_and, ↓reduceIte, mul_one, beq_iff_eq,
                    mul_assoc, ← Finset.mul_sum]
                  congr 1; exact sum_ctxDraw_eq_zero n m pol (h - m) (.shortCoupled true true)
                · simp [hz, beq_false_of_ne hz]
              simp_rw [hstep, ← Finset.sum_mul, sum_ctxDraw_eq_zero]
              simp only [ctxGateProb, hbt1_eq]
              change at_ * (bt + e / at_) = at_ * bt + e
              field_simp [hat_ne]
            rw [hF_tt]

/-! ## 4. Exact expected local conditional entropy at every active tree vertex -/

/-- Local single-vertex draw entropy evaluated at node `v` inside a `u`-tree. -/
noncomputable def treeNodeLocalEnt (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (c : ℕ) {u : ℕ} (ctx : RoleCtx) (v : TreeNode n m u) (ω : TreeNode n m u → ForestDraw) : ℝ :=
  finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget v - 1 - c))
    (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c ω v).1
      (treeNodeChildPair n m hm hmn c ω v).2 (treeNodeCtx n m hm hmn c ctx ω v) d)))

/-- Role-based entropy lower bound at lag `h`. -/
noncomputable def roleEntLB (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (role : NodeRole) (h : ℕ) : ℝ :=
  match role with
  | .root => forestEntA n m hm hmn pol h
  | .longChild => forestEntA n m hm hmn pol h
  | .shortChild => forestEntB n m hm hmn pol h

lemma forestF_mem_Icc (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (pol : GatePolicy)
    (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 ≤ forestF n m hm hmn pol h ∧ forestF n m hm hmn pol h ≤ 1 := by
  have hp := (treeChildAllowed_probs n m hm hmn pol hpol 0 (h + 1) (by omega)).2.2
  have hsub : h + 1 - 1 - 0 = h := by omega
  rw [hsub] at hp; rw [← hp]
  exact ⟨treeExpect_nonneg hpol fun _ => by split_ifs <;> norm_num,
         treeExpect_le_one hpol fun _ => by split_ifs <;> norm_num⟩

lemma treeNodeChildPair_of_isHere {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u), treeNodeIsHere v →
      ∀ ω, treeNodeChildPair n m hm hmn c ω v = treeChildAllowed n m hm hmn c u ω
  | _ + 1, .here, _, _ => rfl
  | _, .goLong _, h, _ => False.elim h
  | _, .goShort _, h, _ => False.elim h

lemma treeNodeCtx_of_isHere {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u), treeNodeIsHere v →
      ∀ c0 ω, treeNodeCtx n m hm hmn c c0 ω v = c0
  | _ + 1, .here, _, _, _ => rfl
  | _, .goLong _, h, _, _ => False.elim h
  | _, .goShort _, h, _, _ => False.elim h

lemma treeNodeCtx_of_not_isHere {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u), ¬ treeNodeIsHere v →
      ∀ c1 c2 ω, treeNodeCtx n m hm hmn c c1 ω v = treeNodeCtx n m hm hmn c c2 ω v
  | _ + 1, .here, h, _, _, _ => False.elim (h trivial)
  | _, .goLong _, _, _, _, _ => rfl
  | _, .goShort _, _, _, _, _ => rfl

lemma treeNodeRole_of_isHere {n m : ℕ} :
    ∀ {u : ℕ} (v : TreeNode n m u), treeNodeIsHere v → ∀ r, treeNodeRole r v = r
  | _ + 1, .here, _, _ => rfl
  | _, .goLong _, h, _ => False.elim h
  | _, .goShort _, h, _ => False.elim h

lemma treeNodeRole_of_not_isHere {n m : ℕ} :
    ∀ {u : ℕ} (v : TreeNode n m u), ¬ treeNodeIsHere v → ∀ r1 r2, treeNodeRole r1 v = treeNodeRole r2 v
  | _ + 1, .here, h, _, _ => False.elim (h trivial)
  | _, .goLong _, _, _, _ => rfl
  | _, .goShort _, _, _, _ => rfl

lemma treeNodeLocalEnt_here_ge (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol) (c u' : ℕ) (hv : c < u' + 1) :
    forestEntA n m hm hmn pol (u' + 1 - 1 - c) ≤
      treeExpect n m hm hmn pol c (u' + 1) (treeNodeLocalEnt n m hm hmn pol c .root .here) := by
  have hprobs := treeChildAllowed_probs n m hm hmn pol hpol c (u' + 1) hv
  set h := u' + 1 - 1 - c
  have h3 : ternaryEnt (3⁻¹ : ℝ) = Real.log 3 := by
    simp only [ternaryEnt, shannonTerm]
    have hpos : ¬ (3⁻¹ : ℝ) ≤ 0 := by norm_num
    have h13 : (1 - (3⁻¹ : ℝ)) / 2 = 3⁻¹ := by norm_num
    rw [h13, if_neg hpos, Real.log_inv]; ring
  have hrew : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
      treeNodeLocalEnt n m hm hmn pol c .root .here ω =
        ((if (treeChildAllowed n m hm hmn c (u' + 1) ω).1 = .both then (1 : ℝ) else 0) +
         (if (treeChildAllowed n m hm hmn c (u' + 1) ω).2 = .both then (1 : ℝ) else 0) -
         2 * (if treeIsReady n m hm hmn c (u' + 1) ω then (1 : ℝ) else 0)) * Real.log 2 +
        (if treeIsReady n m hm hmn c (u' + 1) ω then (1 : ℝ) else 0) * Real.log 3 := fun ω => by
    unfold treeNodeLocalEnt treeNodeChildPair treeNodeCtx
    rw [finEntropy_chooseNodeCoeff]
    unfold treeIsReady
    have hzb : (AllowedSet.zero == AllowedSet.both) = false := rfl
    have hob : (AllowedSet.one == AllowedSet.both) = false := rfl
    have h0 : (1 : ℝ) + 1 - 2 = 0 := by norm_num
    cases h1 : (treeChildAllowed n m hm hmn c (u' + 1) ω).1 <;>
    cases h2 : (treeChildAllowed n m hm hmn c (u' + 1) ω).2 <;>
    simp [h1, h2, ctxGateProb, h3, hzb, hob, h0]
  rw [treeExpect_congr hrew, treeExpect_add, treeExpect_mul_const, treeExpect_mul_const,
      treeExpect_sub, treeExpect_add, treeExpect_const_mul, hprobs.1, hprobs.2.1, hprobs.2.2]
  unfold forestEntA forestTernA
  have hFh := forestF_mem_Icc n m hm hmn pol hpol h
  have hFd := forestF_mem_Icc n m hm hmn pol hpol (h + (n - m))
  have hta := ternaryEnt_le_log_three (hpol.ao_pos h) (hpol.ao_lt h)
  have htb := ternaryEnt_le_log_three (hpol.at_pos h) (hpol.at_lt h)
  have htern : (1 - forestF n m hm hmn pol (h + (n - m))) * ternaryEnt (pol.ao h) +
      forestF n m hm hmn pol (h + (n - m)) * ternaryEnt (pol.at_ h) ≤ Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_left hta (by linarith : 0 ≤ 1 - forestF n m hm hmn pol (h + (n - m)))
    have h2 := mul_le_mul_of_nonneg_left htb hFd.1
    linarith
  have hmF := mul_le_mul_of_nonneg_left htern hFh.1
  linarith

lemma treeNodeLocalEnt_goLong_isHere_eq (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol) (c u' : ℕ) (ctx : RoleCtx)
    (vL : TreeNode n m (u' + 1 - n)) (his : treeNodeIsHere vL) (hv : c < treeNodeBudget vL) :
    treeExpect n m hm hmn pol c (u' + 1) (treeNodeLocalEnt n m hm hmn pol c ctx (.goLong vL)) =
      forestEntA n m hm hmn pol (treeNodeBudget vL - 1 - c) := by
  have hbudL : treeNodeBudget vL = u' + 1 - n := treeNodeBudget_of_isHere vL his
  have hLlt : c < u' + 1 - n := hbudL ▸ hv
  have hSlt : c < u' + 1 - m := by omega
  set h := u' + 1 - n - 1 - c
  have hhd : u' + 1 - m - 1 - c = h + (n - m) := by omega
  have hprobL := treeChildAllowed_probs n m hm hmn pol hpol c (u' + 1 - n) hLlt
  have hprobS := (treeChildAllowed_probs n m hm hmn pol hpol c (u' + 1 - m) hSlt).2.2
  rw [hhd] at hprobS
  let fLS : (TreeNode n m (u' + 1 - n) → ForestDraw) →
      (TreeNode n m (u' + 1 - m) → ForestDraw) → ℝ := fun ωL ωS =>
    ((if (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL).1 = .both then (1 : ℝ) else 0) +
     (if (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL).2 = .both then (1 : ℝ) else 0) -
     2 * (if treeIsReady n m hm hmn c (u' + 1 - n) ωL then (1 : ℝ) else 0)) * Real.log 2 +
    (if treeIsReady n m hm hmn c (u' + 1 - n) ωL then (1 : ℝ) else 0) *
      ((1 - (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0)) * ternaryEnt (pol.ao h) +
       (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0) * ternaryEnt (pol.at_ h))
  have hrew : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
      treeNodeLocalEnt n m hm hmn pol c ctx (.goLong vL) ω =
        fLS (fun w => ω (.goLong w)) (fun w => ω (.goShort w)) := by
    intro ω
    dsimp only [fLS]
    unfold treeNodeLocalEnt
    change finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget vL - 1 - c))
      (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c (fun w => ω (.goLong w)) vL).1
        (treeNodeChildPair n m hm hmn c (fun w => ω (.goLong w)) vL).2
        (treeNodeCtx n m hm hmn c (.longChild (treeIsReady n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))))
          (fun w => ω (.goLong w)) vL) d))) = _
    rw [hbudL, treeNodeChildPair_of_isHere hm hmn c vL his, treeNodeCtx_of_isHere hm hmn c vL his,
        finEntropy_chooseNodeCoeff]
    unfold treeIsReady
    have hzb : (AllowedSet.zero == AllowedSet.both) = false := rfl
    have hob : (AllowedSet.one == AllowedSet.both) = false := rfl
    have h0 : (1 : ℝ) + 1 - 2 = 0 := by norm_num
    cases h1 : (treeChildAllowed n m hm hmn c (u' + 1 - n) (fun w => ω (.goLong w))).1 <;>
    cases h2 : (treeChildAllowed n m hm hmn c (u' + 1 - n) (fun w => ω (.goLong w))).2 <;>
    cases h3 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).1 <;>
    cases h4 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).2 <;>
    simp [ctxGateProb, h, hzb, hob, h0]
  rw [treeExpect_congr hrew, treeExpect_succ_children n m hm hmn pol c u' fLS]
  have hS_exp : treeExpect n m hm hmn pol c (u' + 1 - m) (fun ωS =>
      (1 - (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0)) * ternaryEnt (pol.ao h) +
      (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0) * ternaryEnt (pol.at_ h)) =
      forestTernA n m hm hmn pol h := by
    rw [treeExpect_add, treeExpect_mul_const, treeExpect_mul_const, treeExpect_sub,
        treeExpect_const, hprobS]; rfl
  have hinner : ∀ ωL,
      treeExpect n m hm hmn pol c (u' + 1 - m) (fun ωS => fLS ωL ωS) =
      ((if (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL).1 = .both then (1 : ℝ) else 0) +
       (if (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL).2 = .both then (1 : ℝ) else 0) -
       2 * (if treeIsReady n m hm hmn c (u' + 1 - n) ωL then (1 : ℝ) else 0)) * Real.log 2 +
      (if treeIsReady n m hm hmn c (u' + 1 - n) ωL then (1 : ℝ) else 0) *
        forestTernA n m hm hmn pol h := fun ωL => by
    dsimp only [fLS]
    rw [treeExpect_add, treeExpect_const, treeExpect_const_mul, hS_exp]
  rw [treeExpect_congr hinner, treeExpect_add, treeExpect_mul_const, treeExpect_mul_const,
      treeExpect_sub, treeExpect_add, treeExpect_const_mul, hprobL.1, hprobL.2.1, hprobL.2.2, hbudL]
  rfl

lemma treeNodeLocalEnt_goShort_isHere_eq (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol) (c u' : ℕ) (ctx : RoleCtx)
    (vS : TreeNode n m (u' + 1 - m)) (his : treeNodeIsHere vS) (hv : c < treeNodeBudget vS) :
    treeExpect n m hm hmn pol c (u' + 1) (treeNodeLocalEnt n m hm hmn pol c ctx (.goShort vS)) =
      forestEntB n m hm hmn pol (treeNodeBudget vS - 1 - c) := by
  have hbudS : treeNodeBudget vS = u' + 1 - m := treeNodeBudget_of_isHere vS his
  have hSlt : c < u' + 1 - m := hbudS ▸ hv
  set h := u' + 1 - m - 1 - c
  have hprobS := treeChildAllowed_probs n m hm hmn pol hpol c (u' + 1 - m) hSlt
  rw [hbudS]
  by_cases hhd : h < n - m
  · have hLle : ¬ c < u' + 1 - n := by omega
    let fS : (TreeNode n m (u' + 1 - m) → ForestDraw) → ℝ := fun ωS =>
      ((if (treeChildAllowed n m hm hmn c (u' + 1 - m) ωS).1 = .both then (1 : ℝ) else 0) +
       (if (treeChildAllowed n m hm hmn c (u' + 1 - m) ωS).2 = .both then (1 : ℝ) else 0) -
       2 * (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0)) * Real.log 2 +
      (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0) * ternaryEnt (pol.bo h)
    have hrew : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
        treeNodeLocalEnt n m hm hmn pol c ctx (.goShort vS) ω = fS (fun w => ω (.goShort w)) := by
      intro ω
      dsimp only [fS]
      unfold treeNodeLocalEnt
      change finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget vS - 1 - c))
        (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).1
          (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).2
          (treeNodeCtx n m hm hmn c _ (fun w => ω (.goShort w)) vS) d))) = _
      rw [hbudS, treeNodeChildPair_of_isHere hm hmn c vS his, treeNodeCtx_of_isHere hm hmn c vS his,
          if_neg hLle, finEntropy_chooseNodeCoeff]
      unfold treeIsReady
      by_cases h1 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).1 = .both <;>
      by_cases h2 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).2 = .both <;>
      simp [h1, h2, ctxGateProb]
      ring
    rw [treeExpect_congr hrew, treeExpect_succ_goShort n m hm hmn pol c u' fS]
    dsimp only [fS]
    rw [treeExpect_add, treeExpect_mul_const, treeExpect_mul_const, treeExpect_sub,
        treeExpect_add, treeExpect_const_mul, hprobS.1, hprobS.2.1, hprobS.2.2]
    unfold forestEntB forestTernB; rw [if_pos hhd]
  · have hLlt : c < u' + 1 - n := by omega
    have hL_lag : u' + 1 - n - 1 - c = h - (n - m) := by omega
    have hprobL := (treeChildAllowed_probs n m hm hmn pol hpol c (u' + 1 - n) hLlt).2.2
    rw [hL_lag] at hprobL
    have hTermL : treeExpect n m hm hmn pol c (u' + 1 - n) (fun ωL =>
        let rL := treeIsReady n m hm hmn c (u' + 1 - n) ωL
        let aL := treeRootAllowedFrom c (u' + 1 - n)
          (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL) (.longChild true) ωL
        ternaryEnt (ctxGateProb n m pol h (.shortCoupled rL (aL == .both)))) =
        forestTernB n m hm hmn pol h := by
      unfold forestTernB; rw [if_neg hhd]
      have hL_succ : u' - n + 1 = u' + 1 - n := by omega
      have hL_c : u' - n - c = h - (n - m) := by omega
      have hbt1_eq : effBt1 n m pol h = pol.bt1 (n - m) h := by unfold effBt1; rw [if_pos (by omega)]
      have hbt0_eq : effBt0 n m pol h = pol.bt0 (n - m) h := by unfold effBt0; rw [if_pos (by omega)]
      revert hprobL
      generalize hkL : u' + 1 - n = kL at hL_succ hLlt ⊢
      subst hL_succ
      intro hprobL
      let gL : Bool → ForestDraw → ℝ := fun bL dL =>
        if bL then
          if ctxDraw (.longChild true) dL = 0 then ternaryEnt (pol.bt1 (n - m) h)
          else ternaryEnt (pol.bt0 (n - m) h)
        else ternaryEnt (pol.bo h)
      have hrewL : ∀ ωL : TreeNode n m (u' - n + 1) → ForestDraw,
          (let rL := treeIsReady n m hm hmn c (u' - n + 1) ωL
           let aL := treeRootAllowedFrom c (u' - n + 1)
             (treeChildAllowed n m hm hmn c (u' - n + 1) ωL) (.longChild true) ωL
           ternaryEnt (ctxGateProb n m pol h (.shortCoupled rL (aL == .both)))) =
          gL (treeIsReady n m hm hmn c (u' - n + 1) ωL) (ωL .here) := fun ωL => by
        dsimp only [gL]
        rw [treeRootAllowedFrom_beq_both hm hmn c (u' - n) hLlt]
        cases hr : treeIsReady n m hm hmn c (u' - n + 1) ωL
        · simp [ctxGateProb]
        · by_cases hz : ctxDraw (.longChild true) (ωL .here) = 0
          · simp [hz, ctxGateProb, hbt1_eq]
          · simp [hz, beq_false_of_ne hz, ctxGateProb, hbt0_eq]
      rw [treeExpect_congr hrewL, treeExpect_ready_here n m hm hmn pol c (u' - n) gL,
          hprobL, hL_c]
      dsimp only [gL]
      have hT_true : ∑ d : ForestDraw, forestDrawWeight n m pol (h - (n - m)) d *
          (if ctxDraw (.longChild true) d = 0 then ternaryEnt (pol.bt1 (n - m) h)
           else ternaryEnt (pol.bt0 (n - m) h)) =
          pol.at_ (h - (n - m)) * ternaryEnt (pol.bt1 (n - m) h) +
          (1 - pol.at_ (h - (n - m))) * ternaryEnt (pol.bt0 (n - m) h) := by
        have hsp : ∀ d : ForestDraw,
            forestDrawWeight n m pol (h - (n - m)) d *
              (if ctxDraw (.longChild true) d = 0 then ternaryEnt (pol.bt1 (n - m) h)
               else ternaryEnt (pol.bt0 (n - m) h)) =
            (forestDrawWeight n m pol (h - (n - m)) d *
              (if ctxDraw (.longChild true) d = 0 then (1 : ℝ) else 0)) *
              ternaryEnt (pol.bt1 (n - m) h) +
            (forestDrawWeight n m pol (h - (n - m)) d *
              (if ctxDraw (.longChild true) d ≠ 0 then (1 : ℝ) else 0)) *
              ternaryEnt (pol.bt0 (n - m) h) := fun d => by
          by_cases hz : ctxDraw (.longChild true) d = 0 <;> simp [hz]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ctxDraw_eq_zero,
          sum_ctxDraw_ne_zero]; rfl
      have hT_false : ∑ d : ForestDraw, forestDrawWeight n m pol (h - (n - m)) d *
          ternaryEnt (pol.bo h) = ternaryEnt (pol.bo h) := by
        rw [← Finset.sum_mul, sum_forestDrawWeight, one_mul]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hT_true, hT_false]; ring
    let fLS : (TreeNode n m (u' + 1 - n) → ForestDraw) →
        (TreeNode n m (u' + 1 - m) → ForestDraw) → ℝ := fun ωL ωS =>
      ((if (treeChildAllowed n m hm hmn c (u' + 1 - m) ωS).1 = .both then (1 : ℝ) else 0) +
       (if (treeChildAllowed n m hm hmn c (u' + 1 - m) ωS).2 = .both then (1 : ℝ) else 0) -
       2 * (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0)) * Real.log 2 +
      (if treeIsReady n m hm hmn c (u' + 1 - m) ωS then (1 : ℝ) else 0) *
        ternaryEnt (ctxGateProb n m pol h
          (.shortCoupled (treeIsReady n m hm hmn c (u' + 1 - n) ωL)
            (treeRootAllowedFrom c (u' + 1 - n)
              (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL) (.longChild true) ωL == .both)))
    have hrewS : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
        treeNodeLocalEnt n m hm hmn pol c ctx (.goShort vS) ω =
          fLS (fun w => ω (.goLong w)) (fun w => ω (.goShort w)) := by
      intro ω
      dsimp only [fLS]
      unfold treeNodeLocalEnt
      change finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget vS - 1 - c))
        (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).1
          (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).2
          (treeNodeCtx n m hm hmn c _ (fun w => ω (.goShort w)) vS) d))) = _
      rw [hbudS, treeNodeChildPair_of_isHere hm hmn c vS his, treeNodeCtx_of_isHere hm hmn c vS his,
          if_pos hLlt, finEntropy_chooseNodeCoeff]
      unfold treeIsReady
      by_cases h1 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).1 = .both <;>
      by_cases h2 : (treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω (.goShort w))).2 = .both <;>
      simp [h1, h2]
      ring
    rw [treeExpect_congr hrewS, treeExpect_succ_children n m hm hmn pol c u' fLS]
    have hinner : ∀ ωL,
        treeExpect n m hm hmn pol c (u' + 1 - m) (fun ωS => fLS ωL ωS) =
        (forestL n m hm hmn pol h + forestS n m hm hmn pol h - 2 * forestF n m hm hmn pol h) * Real.log 2 +
        forestF n m hm hmn pol h *
          ternaryEnt (ctxGateProb n m pol h
            (.shortCoupled (treeIsReady n m hm hmn c (u' + 1 - n) ωL)
              (treeRootAllowedFrom c (u' + 1 - n)
                (treeChildAllowed n m hm hmn c (u' + 1 - n) ωL) (.longChild true) ωL == .both))) :=
      fun ωL => by
        dsimp only [fLS]
        rw [treeExpect_add, treeExpect_mul_const, treeExpect_mul_const, treeExpect_sub,
            treeExpect_add, treeExpect_const_mul, hprobS.1, hprobS.2.1, hprobS.2.2]
    rw [treeExpect_congr hinner, treeExpect_add, treeExpect_const, treeExpect_const_mul, hTermL]
    rfl

/-- Exact expected local entropy lower bound for EVERY active node `v` inside a `u`-tree! -/
theorem treeNodeLocalEnt_expect_ge (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (pol : GatePolicy) (hpol : ValidGatePolicy n m pol) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u) (_hv : c < treeNodeBudget v),
      roleEntLB n m hm hmn pol (treeNodeRole .root v) (treeNodeBudget v - 1 - c) ≤
        treeExpect n m hm hmn pol c u (treeNodeLocalEnt n m hm hmn pol c .root v) := by
  have hAux : ∀ {u : ℕ} (v : TreeNode n m u) (hv : c < treeNodeBudget v) (ctx : RoleCtx),
      (treeNodeIsHere v → ctx = .root) →
      roleEntLB n m hm hmn pol (treeNodeRole .root v) (treeNodeBudget v - 1 - c) ≤
        treeExpect n m hm hmn pol c u (treeNodeLocalEnt n m hm hmn pol c ctx v) := by
    intro u v
    induction v with
    | @here u' =>
      intro hv ctx hctx
      have hcr : ctx = .root := hctx trivial
      subst hcr
      exact treeNodeLocalEnt_here_ge n m hm hmn pol hpol c u' hv
    | @goLong u' vL ihL =>
      intro hv ctx _
      by_cases his : treeNodeIsHere vL
      · rw [treeNodeLocalEnt_goLong_isHere_eq n m hm hmn pol hpol c u' ctx vL his hv]
        change roleEntLB n m hm hmn pol (treeNodeRole .longChild vL) _ ≤ _
        rw [treeNodeRole_of_isHere vL his]; rfl
      · have hdep : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
            treeNodeLocalEnt n m hm hmn pol c ctx (.goLong vL) ω =
              treeNodeLocalEnt n m hm hmn pol c .root vL (fun w => ω (.goLong w)) := fun ω => by
          unfold treeNodeLocalEnt
          change finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget vL - 1 - c))
            (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c (fun w => ω (.goLong w)) vL).1
              (treeNodeChildPair n m hm hmn c (fun w => ω (.goLong w)) vL).2
              (treeNodeCtx n m hm hmn c _ (fun w => ω (.goLong w)) vL) d))) = _
          rw [treeNodeCtx_of_not_isHere hm hmn c vL his _ .root]
        rw [treeExpect_congr hdep, treeExpect_succ_goLong]
        change roleEntLB n m hm hmn pol (treeNodeRole .longChild vL) _ ≤ _
        rw [treeNodeRole_of_not_isHere vL his .longChild .root]
        exact ihL hv .root (fun h => False.elim (his h))
    | @goShort u' vS ihS =>
      intro hv ctx _
      by_cases his : treeNodeIsHere vS
      · rw [treeNodeLocalEnt_goShort_isHere_eq n m hm hmn pol hpol c u' ctx vS his hv]
        change roleEntLB n m hm hmn pol (treeNodeRole .shortChild vS) _ ≤ _
        rw [treeNodeRole_of_isHere vS his]; rfl
      · have hdep : ∀ ω : TreeNode n m (u' + 1) → ForestDraw,
            treeNodeLocalEnt n m hm hmn pol c ctx (.goShort vS) ω =
              treeNodeLocalEnt n m hm hmn pol c .root vS (fun w => ω (.goShort w)) := fun ω => by
          unfold treeNodeLocalEnt
          change finEntropy (pushforwardLaw (forestDrawWeight n m pol (treeNodeBudget vS - 1 - c))
            (fun d => clampCoord (chooseNodeCoeff (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).1
              (treeNodeChildPair n m hm hmn c (fun w => ω (.goShort w)) vS).2
              (treeNodeCtx n m hm hmn c _ (fun w => ω (.goShort w)) vS) d))) = _
          rw [treeNodeCtx_of_not_isHere hm hmn c vS his _ .root]
        rw [treeExpect_congr hdep, treeExpect_succ_goShort]
        change roleEntLB n m hm hmn pol (treeNodeRole .shortChild vS) _ ≤ _
        rw [treeNodeRole_of_not_isHere vS his .shortChild .root]
        exact ihS hv .root (fun h => False.elim (his h))
  intro u v hv
  exact hAux v hv .root (fun _ => rfl)

end EqualSumsRandomSets
