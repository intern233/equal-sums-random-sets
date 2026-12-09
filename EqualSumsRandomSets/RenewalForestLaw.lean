import EqualSumsRandomSets.RenewalForestCore
import EqualSumsRandomSets.ProductLaw

/-!
# Readiness-Conditioned Sibling-Coupled Renewal-Forest Law (Core Definitions)

Defines the gate policy, single-vertex product draw `ForestDraw`, allowed-set transition,
bottom-up recursion `treeChildAllowed` / `treeNodeCoeff`, exact Boolean support invariant
(`treeEmit_bool`), and strict-future measurability (`treeNodeCtx_congr`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Gate policy and single-vertex draw distribution -/

/-- Lag-indexed gate parameters for the readiness-conditioned sibling-coupled forest. -/
structure GatePolicy where
  ao : ℕ → ℝ
  at_ : ℕ → ℝ
  bo : ℕ → ℝ
  bt : ℕ → ℝ
  e : ℕ → ℝ

/-- Conditional short-gate pass probability when the long sibling is ready and passes (`c_L = 0`). -/
noncomputable def GatePolicy.bt1 (pol : GatePolicy) (d h : ℕ) : ℝ :=
  pol.bt h + pol.e h / pol.at_ (h - d)

/-- Conditional short-gate pass probability when the long sibling is ready and does not pass. -/
noncomputable def GatePolicy.bt0 (pol : GatePolicy) (d h : ℕ) : ℝ :=
  pol.bt h - pol.e h / (1 - pol.at_ (h - d))

/-- Positivity / validity conditions ensuring every gate probability lies strictly in `(0, 1)`. -/
structure ValidGatePolicy (n m : ℕ) (pol : GatePolicy) : Prop where
  ao_pos : ∀ h, 0 < pol.ao h
  ao_lt : ∀ h, pol.ao h < 1
  at_pos : ∀ h, 0 < pol.at_ h
  at_lt : ∀ h, pol.at_ h < 1
  bo_pos : ∀ h, 0 < pol.bo h
  bo_lt : ∀ h, pol.bo h < 1
  bt_pos : ∀ h, 0 < pol.bt h
  bt_lt : ∀ h, pol.bt h < 1
  bt1_pos : ∀ h, n - m ≤ h → 0 < pol.bt1 (n - m) h
  bt1_lt : ∀ h, n - m ≤ h → pol.bt1 (n - m) h < 1
  bt0_pos : ∀ h, n - m ≤ h → 0 < pol.bt0 (n - m) h
  bt0_lt : ∀ h, n - m ≤ h → pol.bt0 (n - m) h < 1

/-- Independent private draws at a single internal forest vertex:
`(d_root, d_ao, d_at, d_bo, d_bt1, d_bt0, u_half)`. -/
abbrev ForestDraw :=
  Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Bool

/-- Ternary distribution on `Fin 3` giving mass `p` to `0` and `(1 - p) / 2` to `1, 2`. -/
noncomputable def ternaryWeight (p : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then p else (1 - p) / 2

lemma ternaryWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 3) :
    0 ≤ ternaryWeight p x := by
  unfold ternaryWeight; split_ifs <;> linarith

lemma sum_ternaryWeight (p : ℝ) : ∑ x : Fin 3, ternaryWeight p x = 1 := by
  rw [Fin.sum_univ_three]
  simp [ternaryWeight]
  ring

lemma sum_mul_ternaryWeight (c p : ℝ) : ∑ x : Fin 3, c * ternaryWeight p x = c := by
  rw [← Finset.mul_sum, sum_ternaryWeight, mul_one]

lemma sum_ternaryWeight_mul (p c : ℝ) : ∑ x : Fin 3, ternaryWeight p x * c = c := by
  rw [← Finset.sum_mul, sum_ternaryWeight, one_mul]

/-- Effective conditional pass probabilities at lag `h` (using `1/3` for unused slots `h < d`). -/
noncomputable def effBt1 (n m : ℕ) (pol : GatePolicy) (h : ℕ) : ℝ :=
  if n - m ≤ h then pol.bt1 (n - m) h else 1 / 3

noncomputable def effBt0 (n m : ℕ) (pol : GatePolicy) (h : ℕ) : ℝ :=
  if n - m ≤ h then pol.bt0 (n - m) h else 1 / 3

lemma effBt1_bounds {n m : ℕ} {pol : GatePolicy} (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 < effBt1 n m pol h ∧ effBt1 n m pol h < 1 := by
  unfold effBt1
  split_ifs with hd
  · exact ⟨hpol.bt1_pos h hd, hpol.bt1_lt h hd⟩
  · norm_num

lemma effBt0_bounds {n m : ℕ} {pol : GatePolicy} (hpol : ValidGatePolicy n m pol) (h : ℕ) :
    0 < effBt0 n m pol h ∧ effBt0 n m pol h < 1 := by
  unfold effBt0
  split_ifs with hd
  · exact ⟨hpol.bt0_pos h hd, hpol.bt0_lt h hd⟩
  · norm_num

/-- Product weight on `ForestDraw` for an active vertex at lag `h`. -/
noncomputable def forestDrawWeight (n m : ℕ) (pol : GatePolicy) (h : ℕ) (d : ForestDraw) : ℝ :=
  ternaryWeight (1 / 3) d.1 *
  ternaryWeight (pol.ao h) d.2.1 *
  ternaryWeight (pol.at_ h) d.2.2.1 *
  ternaryWeight (pol.bo h) d.2.2.2.1 *
  ternaryWeight (effBt1 n m pol h) d.2.2.2.2.1 *
  ternaryWeight (effBt0 n m pol h) d.2.2.2.2.2.1 *
  (1 / 2)

lemma forestDrawWeight_nonneg {n m : ℕ} {pol : GatePolicy} (hpol : ValidGatePolicy n m pol)
    (h : ℕ) (d : ForestDraw) : 0 ≤ forestDrawWeight n m pol h d := by
  unfold forestDrawWeight
  have h1 := effBt1_bounds hpol h
  have h0 := effBt0_bounds hpol h
  have ha := ternaryWeight_nonneg (p := 1 / 3) (by norm_num) (by norm_num) d.1
  have hb := ternaryWeight_nonneg (hpol.ao_pos h).le (hpol.ao_lt h).le d.2.1
  have hc := ternaryWeight_nonneg (hpol.at_pos h).le (hpol.at_lt h).le d.2.2.1
  have hd := ternaryWeight_nonneg (hpol.bo_pos h).le (hpol.bo_lt h).le d.2.2.2.1
  have he := ternaryWeight_nonneg h1.1.le h1.2.le d.2.2.2.2.1
  have hf := ternaryWeight_nonneg h0.1.le h0.2.le d.2.2.2.2.2.1
  positivity

/-- Sum of `forestDrawWeight` over all `d : ForestDraw` equals `1`. -/
lemma sum_forestDrawWeight (n m : ℕ) (pol : GatePolicy) (h : ℕ) :
    ∑ d : ForestDraw, forestDrawWeight n m pol h d = 1 := by
  unfold forestDrawWeight
  simp only [Fintype.sum_prod_type]
  have hbool : ∀ c : ℝ, ∑ _ : Bool, c * (1 / 2) = c := fun c => by simp; ring
  simp_rw [hbool, sum_mul_ternaryWeight]
  exact sum_ternaryWeight (1 / 3)

lemma sum_forestDrawWeight_prod (n m : ℕ) (pol : GatePolicy) (h : ℕ)
    (f1 f2 f3 f4 f5 f6 : Fin 3 → ℝ) (f7 : Bool → ℝ) :
    ∑ d : ForestDraw, forestDrawWeight n m pol h d *
        (f1 d.1 * f2 d.2.1 * f3 d.2.2.1 * f4 d.2.2.2.1 *
         f5 d.2.2.2.2.1 * f6 d.2.2.2.2.2.1 * f7 d.2.2.2.2.2.2) =
      (∑ x : Fin 3, ternaryWeight (1 / 3) x * f1 x) *
      (∑ x : Fin 3, ternaryWeight (pol.ao h) x * f2 x) *
      (∑ x : Fin 3, ternaryWeight (pol.at_ h) x * f3 x) *
      (∑ x : Fin 3, ternaryWeight (pol.bo h) x * f4 x) *
      (∑ x : Fin 3, ternaryWeight (effBt1 n m pol h) x * f5 x) *
      (∑ x : Fin 3, ternaryWeight (effBt0 n m pol h) x * f6 x) *
      (∑ b : Bool, (1 / 2 : ℝ) * f7 b) := by
  unfold forestDrawWeight
  simp only [Fintype.sum_prod_type]
  have hr : ∀ x1 x2 x3 x4 x5 x6 b,
      ternaryWeight (1 / 3) x1 * ternaryWeight (pol.ao h) x2 * ternaryWeight (pol.at_ h) x3 *
      ternaryWeight (pol.bo h) x4 * ternaryWeight (effBt1 n m pol h) x5 *
      ternaryWeight (effBt0 n m pol h) x6 * (1 / 2) *
      (f1 x1 * f2 x2 * f3 x3 * f4 x4 * f5 x5 * f6 x6 * f7 b) =
      (ternaryWeight (1 / 3) x1 * f1 x1) *
      ((ternaryWeight (pol.ao h) x2 * f2 x2) *
      ((ternaryWeight (pol.at_ h) x3 * f3 x3) *
      ((ternaryWeight (pol.bo h) x4 * f4 x4) *
      ((ternaryWeight (effBt1 n m pol h) x5 * f5 x5) *
      ((ternaryWeight (effBt0 n m pol h) x6 * f6 x6) *
      ((1 / 2 : ℝ) * f7 b)))))) := fun _ _ _ _ _ _ _ => by ring
  simp_rw [hr, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- General marginalization lemma for each coordinate of `ForestDraw`. -/
lemma sum_forestDrawWeight_coord (n m : ℕ) (pol : GatePolicy) (h : ℕ) :
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.1 =
      ∑ x : Fin 3, ternaryWeight (1 / 3) x * f x) ∧
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.1 =
      ∑ x : Fin 3, ternaryWeight (pol.ao h) x * f x) ∧
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.2.1 =
      ∑ x : Fin 3, ternaryWeight (pol.at_ h) x * f x) ∧
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.2.2.1 =
      ∑ x : Fin 3, ternaryWeight (pol.bo h) x * f x) ∧
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.2.2.2.1 =
      ∑ x : Fin 3, ternaryWeight (effBt1 n m pol h) x * f x) ∧
    (∀ f : Fin 3 → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.2.2.2.2.1 =
      ∑ x : Fin 3, ternaryWeight (effBt0 n m pol h) x * f x) ∧
    (∀ f : Bool → ℝ, ∑ d : ForestDraw, forestDrawWeight n m pol h d * f d.2.2.2.2.2.2 =
      ∑ b : Bool, (1 / 2 : ℝ) * f b) := by
  have hb1 : ∑ _ : Bool, (1 / 2 : ℝ) * 1 = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h f (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) f (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) (fun _ => 1) f (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) (fun _ => 1) (fun _ => 1) f
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) f (fun _ => 1) (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) f (fun _ => 1)
    simpa [hb1, sum_ternaryWeight] using h0
  · intro f
    have h0 := sum_forestDrawWeight_prod n m pol h (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) f
    simpa [sum_ternaryWeight] using h0

/-! ## 2. Role context, gate coefficient choice, and allowed-set transition -/

/-- Sibling-readiness context passed from a parent node to an active child vertex. -/
inductive RoleCtx
  | root
  | longChild (sibReady : Bool)
  | shortSolo
  | shortCoupled (sibReady : Bool) (sibZero : Bool)
  deriving DecidableEq, Repr

/-- Select the `Fin 3` ternary draw corresponding to `ctx`. -/
def ctxDraw (ctx : RoleCtx) (d : ForestDraw) : Fin 3 :=
  match ctx with
  | .root => d.1
  | .longChild false => d.2.1
  | .longChild true => d.2.2.1
  | .shortSolo => d.2.2.2.1
  | .shortCoupled false _ => d.2.2.2.1
  | .shortCoupled true true => d.2.2.2.2.1
  | .shortCoupled true false => d.2.2.2.2.2.1

/-- Pass probability `P(ctxDraw ctx d = 0)` under `forestDrawWeight n m pol h`. -/
noncomputable def ctxGateProb (n m : ℕ) (pol : GatePolicy) (h : ℕ) (ctx : RoleCtx) : ℝ :=
  match ctx with
  | .root => 1 / 3
  | .longChild false => pol.ao h
  | .longChild true => pol.at_ h
  | .shortSolo => pol.bo h
  | .shortCoupled false _ => pol.bo h
  | .shortCoupled true true => effBt1 n m pol h
  | .shortCoupled true false => effBt0 n m pol h

lemma sum_forestDrawWeight_ctxDraw (n m : ℕ) (pol : GatePolicy) (h : ℕ) (ctx : RoleCtx)
    (f : Fin 3 → ℝ) :
    ∑ d : ForestDraw, forestDrawWeight n m pol h d * f (ctxDraw ctx d) =
      ∑ x : Fin 3, ternaryWeight (ctxGateProb n m pol h ctx) x * f x := by
  have hc := sum_forestDrawWeight_coord n m pol h
  cases ctx with
  | root => exact hc.1 f
  | longChild b => cases b with
    | false => exact hc.2.1 f
    | true => exact hc.2.2.1 f
  | shortSolo => exact hc.2.2.2.1 f
  | shortCoupled b1 b2 => cases b1 with
    | false => exact hc.2.2.2.1 f
    | true => cases b2 with
      | true => exact hc.2.2.2.2.1 f
      | false => exact hc.2.2.2.2.2.1 f

/-- Convert `Fin 3` to `{-1, 0, 1}` (`0 ↦ 0, 1 ↦ 1, 2 ↦ -1`). -/
def fin3ToCoeff : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Local coefficient `x_v ∈ {-1, 0, 1}` chosen from child allowed sets `(aL, aS)`, context `ctx`,
and private draw `d`. -/
def chooseNodeCoeff (aL aS : AllowedSet) (ctx : RoleCtx) (d : ForestDraw) : ℤ :=
  match aL, aS with
  | .both, .both => fin3ToCoeff (ctxDraw ctx d)
  | .both, .zero => if d.2.2.2.2.2.2 then 0 else -1
  | .both, .one => if d.2.2.2.2.2.2 then 0 else 1
  | .zero, .both => if d.2.2.2.2.2.2 then 0 else 1
  | .one, .both => if d.2.2.2.2.2.2 then 0 else -1
  | .zero, .zero => 0
  | .zero, .one => 1
  | .one, .zero => -1
  | .one, .one => 0

/-- Resulting allowed base set `S_v = S_A ∩ (S_B - x_v)`. -/
def nextAllowed (aL aS : AllowedSet) (x : ℤ) : AllowedSet :=
  match aL, aS with
  | .both, .both => if x = 0 then .both else if x = 1 then .zero else .one
  | .both, .zero => if x = 0 then .zero else .one
  | .both, .one => if x = 0 then .one else .zero
  | .zero, _ => .zero
  | .one, _ => .one

/-- Membership predicate `b ∈ S_v ⊆ {0, 1}`. -/
def allowedMem (s : AllowedSet) (b : ℤ) : Prop :=
  match s with
  | .zero => b = 0
  | .one => b = 1
  | .both => b = 0 ∨ b = 1

/-- Smallest element of a nonempty allowed set `S ⊆ {0, 1}`. -/
def allowedMin (s : AllowedSet) : ℤ :=
  match s with
  | .one => 1
  | _ => 0

lemma allowedMem_allowedMin (s : AllowedSet) : allowedMem s (allowedMin s) := by
  cases s <;> simp [allowedMem, allowedMin]

lemma allowedMem_bool {s : AllowedSet} {b : ℤ} (hb : allowedMem s b) : b = 0 ∨ b = 1 := by
  cases s with
  | zero => exact Or.inl hb
  | one => exact Or.inr hb
  | both => exact hb

lemma chooseNodeCoeff_bounds (aL aS : AllowedSet) (ctx : RoleCtx) (d : ForestDraw) :
    -1 ≤ chooseNodeCoeff aL aS ctx d ∧ chooseNodeCoeff aL aS ctx d ≤ 1 := by
  cases aL <;> cases aS
  · simp [chooseNodeCoeff]
  · simp [chooseNodeCoeff]
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, hu]
  · simp [chooseNodeCoeff]
  · simp [chooseNodeCoeff]
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, hu]
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, hu]
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, hu]
  · unfold chooseNodeCoeff
    rcases ctxDraw ctx d with ⟨k, hk⟩
    interval_cases k <;> simp [fin3ToCoeff]

lemma nextAllowed_eq_both_iff (aL aS : AllowedSet) (ctx : RoleCtx) (d : ForestDraw) :
    nextAllowed aL aS (chooseNodeCoeff aL aS ctx d) = .both ↔
      aL = .both ∧ aS = .both ∧ ctxDraw ctx d = 0 := by
  cases aL <;> cases aS <;> simp [nextAllowed, chooseNodeCoeff]
  · cases d.2.2.2.2.2.2 <;> simp
  · cases d.2.2.2.2.2.2 <;> simp
  · have hx : ∀ x : Fin 3,
        (if fin3ToCoeff x = 0 then AllowedSet.both
         else if fin3ToCoeff x = 1 then AllowedSet.zero else AllowedSet.one) = AllowedSet.both ↔
        x = 0 := by decide
    exact hx (ctxDraw ctx d)

lemma allowedMem_nextAllowed (aL aS : AllowedSet) (ctx : RoleCtx) (d : ForestDraw) {b : ℤ}
    (hb : allowedMem (nextAllowed aL aS (chooseNodeCoeff aL aS ctx d)) b) :
    allowedMem aL b ∧ allowedMem aS (b + chooseNodeCoeff aL aS ctx d) := by
  cases aL <;> cases aS
  · simp only [chooseNodeCoeff, nextAllowed, allowedMem] at hb ⊢; omega
  · simp only [chooseNodeCoeff, nextAllowed, allowedMem] at hb ⊢; omega
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, nextAllowed, allowedMem, hu] at hb ⊢ <;> omega
  · simp only [chooseNodeCoeff, nextAllowed, allowedMem] at hb ⊢; omega
  · simp only [chooseNodeCoeff, nextAllowed, allowedMem] at hb ⊢; omega
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, nextAllowed, allowedMem, hu] at hb ⊢ <;> omega
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, nextAllowed, allowedMem, hu] at hb ⊢ <;> omega
  · cases hu : d.2.2.2.2.2.2 <;> simp [chooseNodeCoeff, nextAllowed, allowedMem, hu] at hb ⊢ <;> omega
  · have hbb : ∀ (x : Fin 3) (b : ℤ),
        allowedMem (nextAllowed .both .both (fin3ToCoeff x)) b →
        allowedMem .both b ∧ allowedMem .both (b + fin3ToCoeff x) := by
      intro x b hb0
      fin_cases x <;> simp [fin3ToCoeff, nextAllowed, allowedMem] at hb0 ⊢ <;> omega
    exact hbb (ctxDraw ctx d) b hb

/-- Exact single-vertex draw entropy of `clampCoord (chooseNodeCoeff aL aS ctx d)` under
`forestDrawWeight n m pol h`. -/
lemma finEntropy_chooseNodeCoeff (n m : ℕ) (pol : GatePolicy) (h : ℕ)
    (aL aS : AllowedSet) (ctx : RoleCtx) :
    finEntropy (pushforwardLaw (forestDrawWeight n m pol h)
      (fun d => clampCoord (chooseNodeCoeff aL aS ctx d))) =
      if aL = .both ∧ aS = .both then
        ternaryEnt (ctxGateProb n m pol h ctx)
      else if (aL = .both ∧ aS ≠ .both) ∨ (aL ≠ .both ∧ aS = .both) then
        Real.log 2
      else 0 := by
  have hc01 : clampCoord 0 ≠ clampCoord 1 := by decide
  have hc0m : clampCoord 0 ≠ clampCoord (-1) := by decide
  have hc1m : clampCoord 1 ≠ clampCoord (-1) := by decide
  have hpush : ∀ (f : ForestDraw → Finset.Icc (-1 : ℤ) 1) (y : Finset.Icc (-1 : ℤ) 1),
      pushforwardLaw (forestDrawWeight n m pol h) f y =
        ∑ d : ForestDraw, forestDrawWeight n m pol h d * (if f d = y then (1 : ℝ) else 0) :=
    fun f y => by
      unfold pushforwardLaw
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  have htwo : ∀ (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hab : a ≠ b),
      finEntropy (pushforwardLaw (forestDrawWeight n m pol h)
        (fun d => clampCoord (if d.2.2.2.2.2.2 then a else b))) = Real.log 2 := by
    intro a b ha hb hab
    have hcab : clampCoord a ≠ clampCoord b := fun heq => by
      have hv := congrArg Subtype.val heq
      simp only [clampCoord, Finset.mem_Icc, ha.1, ha.2, hb.1, hb.2, and_self, ↓reduceDIte] at hv
      exact hab hv
    refine finEntropy_two_uniform hcab ?_ ?_ ?_
    · rw [hpush]
      have hrew : ∀ d : ForestDraw,
          (if clampCoord (if d.2.2.2.2.2.2 then a else b) = clampCoord a then (1 : ℝ) else 0) =
            (if d.2.2.2.2.2.2 = true then (1 : ℝ) else 0) := fun d => by
        cases d.2.2.2.2.2.2 <;> simp [hcab.symm]
      simp_rw [hrew]
      rw [(sum_forestDrawWeight_coord n m pol h).2.2.2.2.2.2 (fun u => if u = true then (1 : ℝ) else 0)]
      simp
    · rw [hpush]
      have hrew : ∀ d : ForestDraw,
          (if clampCoord (if d.2.2.2.2.2.2 then a else b) = clampCoord b then (1 : ℝ) else 0) =
            (if d.2.2.2.2.2.2 = false then (1 : ℝ) else 0) := fun d => by
        cases d.2.2.2.2.2.2 <;> simp [hcab]
      simp_rw [hrew]
      rw [(sum_forestDrawWeight_coord n m pol h).2.2.2.2.2.2 (fun u => if u = false then (1 : ℝ) else 0)]
      simp
    · intro x hxa hxb
      rw [hpush]
      refine Finset.sum_eq_zero fun d _ => ?_
      cases d.2.2.2.2.2.2 <;> simp [hxa.symm, hxb.symm]
  have hconst : ∀ (a : ℤ),
      finEntropy (pushforwardLaw (forestDrawWeight n m pol h) (fun _ => clampCoord a)) = 0 := by
    intro a
    refine finEntropy_point_mass (a := clampCoord a) ?_ ?_
    · unfold pushforwardLaw; simp [sum_forestDrawWeight]
    · intro x hxa; unfold pushforwardLaw; simp [hxa.symm]
  cases aL <;> cases aS
  · simp only [chooseNodeCoeff]; simpa using hconst 0
  · simp only [chooseNodeCoeff]; simpa using hconst 1
  · simp only [chooseNodeCoeff]; simpa using htwo 0 1 (by omega) (by omega) (by decide)
  · simp only [chooseNodeCoeff]; simpa using hconst (-1)
  · simp only [chooseNodeCoeff]; simpa using hconst 0
  · simp only [chooseNodeCoeff]; simpa using htwo 0 (-1) (by omega) (by omega) (by decide)
  · simp only [chooseNodeCoeff]; simpa using htwo 0 (-1) (by omega) (by omega) (by decide)
  · simp only [chooseNodeCoeff]; simpa using htwo 0 1 (by omega) (by omega) (by decide)
  · simp only [chooseNodeCoeff, and_self, ↓reduceIte]
    refine finEntropy_three_ternary hc01 hc0m hc1m ?_ ?_ ?_ ?_
    · rw [hpush]
      have hrew : ∀ d : ForestDraw,
          (if clampCoord (fin3ToCoeff (ctxDraw ctx d)) = clampCoord 0 then (1 : ℝ) else 0) =
            (if ctxDraw ctx d = 0 then (1 : ℝ) else 0) := fun d => by
        rcases hcd : ctxDraw ctx d with ⟨k, hk⟩
        interval_cases k <;> simp [fin3ToCoeff, hc01.symm, hc0m.symm]
      simp_rw [hrew]
      rw [sum_forestDrawWeight_ctxDraw n m pol h ctx (fun x => if x = 0 then (1 : ℝ) else 0),
          Fin.sum_univ_three]
      simp [ternaryWeight]
    · rw [hpush]
      have hrew : ∀ d : ForestDraw,
          (if clampCoord (fin3ToCoeff (ctxDraw ctx d)) = clampCoord 1 then (1 : ℝ) else 0) =
            (if ctxDraw ctx d = 1 then (1 : ℝ) else 0) := fun d => by
        rcases hcd : ctxDraw ctx d with ⟨k, hk⟩
        interval_cases k <;> simp [fin3ToCoeff, hc01, hc1m.symm]
      simp_rw [hrew]
      rw [sum_forestDrawWeight_ctxDraw n m pol h ctx (fun x => if x = 1 then (1 : ℝ) else 0),
          Fin.sum_univ_three]
      simp [ternaryWeight]
    · rw [hpush]
      have hrew : ∀ d : ForestDraw,
          (if clampCoord (fin3ToCoeff (ctxDraw ctx d)) = clampCoord (-1) then (1 : ℝ) else 0) =
            (if ctxDraw ctx d = 2 then (1 : ℝ) else 0) := fun d => by
        rcases hcd : ctxDraw ctx d with ⟨k, hk⟩
        interval_cases k <;> simp [fin3ToCoeff, hc0m, hc1m]
      simp_rw [hrew]
      rw [sum_forestDrawWeight_ctxDraw n m pol h ctx (fun x => if x = 2 then (1 : ℝ) else 0),
          Fin.sum_univ_three]
      simp [ternaryWeight]
    · intro x hx0 hx1 hxm
      rw [hpush]
      refine Finset.sum_eq_zero fun d _ => ?_
      rcases hcd : ctxDraw ctx d with ⟨k, hk⟩
      interval_cases k <;> simp [fin3ToCoeff, hx0.symm, hx1.symm, hxm.symm]

/-! ## 3. Bottom-up tree allowed sets, node coefficients, and Boolean emission -/

/-- Non-recursive root coefficient at a `u`-tree given its child allowed-set pair `p`. -/
def treeRootCoeffFrom {n m : ℕ} (c : ℕ) :
    ∀ (u : ℕ), AllowedSet × AllowedSet → RoleCtx → (TreeNode n m u → ForestDraw) → ℤ
  | 0, _, _, _ => 0
  | u + 1, p, ctx, ω =>
    if u + 1 ≤ c then 0 else chooseNodeCoeff p.1 p.2 ctx (ω .here)

/-- Non-recursive root allowed set at a `u`-tree given its child allowed-set pair `p`. -/
def treeRootAllowedFrom {n m : ℕ} (c : ℕ) :
    ∀ (u : ℕ), AllowedSet × AllowedSet → RoleCtx → (TreeNode n m u → ForestDraw) → AllowedSet
  | 0, _, _, _ => .both
  | u + 1, p, ctx, ω =>
    if u + 1 ≤ c then .both else nextAllowed p.1 p.2 (chooseNodeCoeff p.1 p.2 ctx (ω .here))

/-- Child allowed-set pair `(aL, aS)` at the root of a `u`-tree with cutoff `c`. -/
def treeChildAllowed (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ (u : ℕ), (TreeNode n m u → ForestDraw) → AllowedSet × AllowedSet
  | 0, _ => (.both, .both)
  | u + 1, ω =>
    if u + 1 ≤ c then (.both, .both)
    else
      let ωL : TreeNode n m (u + 1 - n) → ForestDraw := fun v => ω (.goLong v)
      let ωS : TreeNode n m (u + 1 - m) → ForestDraw := fun v => ω (.goShort v)
      let pL := treeChildAllowed n m hm hmn c (u + 1 - n) ωL
      let pS := treeChildAllowed n m hm hmn c (u + 1 - m) ωS
      let rL := (pL.1 == .both) && (pL.2 == .both)
      let rS := (pS.1 == .both) && (pS.2 == .both)
      let aL := treeRootAllowedFrom c (u + 1 - n) pL (.longChild rS) ωL
      let ctxS := if c < u + 1 - n then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
      let aS := treeRootAllowedFrom c (u + 1 - m) pS ctxS ωS
      (aL, aS)
termination_by u _ => u
decreasing_by all_goals omega

/-- Allowed set at the root of a `u`-tree given external context `ctx`. -/
def treeAllowed (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) (u : ℕ) (ctx : RoleCtx)
    (ω : TreeNode n m u → ForestDraw) : AllowedSet :=
  treeRootAllowedFrom c u (treeChildAllowed n m hm hmn c u ω) ctx ω

/-- Child allowed-set pair `(aL, aS)` at any internal node `v` inside a `u`-tree. -/
def treeNodeChildPair (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ}, (TreeNode n m u → ForestDraw) → TreeNode n m u → AllowedSet × AllowedSet
  | u + 1, ω, .here => treeChildAllowed n m hm hmn c (u + 1) ω
  | _, ω, .goLong vL => treeNodeChildPair n m hm hmn c (fun v => ω (.goLong v)) vL
  | _, ω, .goShort vS => treeNodeChildPair n m hm hmn c (fun v => ω (.goShort v)) vS

/-- Effective context `RoleCtx` seen by internal node `v` inside a `u`-tree. -/
def treeNodeCtx (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ}, RoleCtx → (TreeNode n m u → ForestDraw) → TreeNode n m u → RoleCtx
  | _, ctx, _, .here => ctx
  | u + 1, _, ω, .goLong vL =>
    let ωL := fun v => ω (.goLong v)
    let ωS := fun v => ω (.goShort v)
    let pS := treeChildAllowed n m hm hmn c (u + 1 - m) ωS
    let rS := (pS.1 == .both) && (pS.2 == .both)
    treeNodeCtx n m hm hmn c (.longChild rS) ωL vL
  | u + 1, _, ω, .goShort vS =>
    let ωL := fun v => ω (.goLong v)
    let ωS := fun v => ω (.goShort v)
    let pL := treeChildAllowed n m hm hmn c (u + 1 - n) ωL
    let pS := treeChildAllowed n m hm hmn c (u + 1 - m) ωS
    let rL := (pL.1 == .both) && (pL.2 == .both)
    let rS := (pS.1 == .both) && (pS.2 == .both)
    let aL := treeRootAllowedFrom c (u + 1 - n) pL (.longChild rS) ωL
    let ctxS := if c < u + 1 - n then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
    treeNodeCtx n m hm hmn c ctxS ωS vS

/-- Emitted integer coefficient `x_v ∈ {-1, 0, 1}` at internal node `v` inside a `u`-tree. -/
def treeNodeCoeff (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) {u : ℕ}
    (ctx : RoleCtx) (ω : TreeNode n m u → ForestDraw) (v : TreeNode n m u) : ℤ :=
  if treeNodeBudget v ≤ c then 0
  else
    let p := treeNodeChildPair n m hm hmn c ω v
    chooseNodeCoeff p.1 p.2 (treeNodeCtx n m hm hmn c ctx ω v) (ω v)

lemma treeNodeCoeff_eq_zero_of_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) {u : ℕ}
    (ctx : RoleCtx) (ω : TreeNode n m u → ForestDraw) (v : TreeNode n m u)
    (hv : treeNodeBudget v ≤ c) :
    treeNodeCoeff n m hm hmn c ctx ω v = 0 := by
  unfold treeNodeCoeff; rw [if_pos hv]

lemma treeNodeCoeff_bounds {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) {u : ℕ}
    (ctx : RoleCtx) (ω : TreeNode n m u → ForestDraw) (v : TreeNode n m u) :
    -1 ≤ treeNodeCoeff n m hm hmn c ctx ω v ∧ treeNodeCoeff n m hm hmn c ctx ω v ≤ 1 := by
  unfold treeNodeCoeff
  split_ifs
  · omega
  · exact chooseNodeCoeff_bounds _ _ _ _

lemma treeNodeCoeff_here {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (c u : ℕ)
    (ctx : RoleCtx) (ω : TreeNode n m (u + 1) → ForestDraw) :
    treeNodeCoeff n m hm hmn c ctx ω .here =
      treeRootCoeffFrom c (u + 1) (treeChildAllowed n m hm hmn c (u + 1) ω) ctx ω := rfl

/-- Boolean support invariant inside a `u`-tree: adding any `base ∈ treeAllowed c u ctx ω`
to the subtree short-edge sum produces a `{0, 1}`-valued function on all leaves. -/
lemma treeEmit_bool (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ} (x : TreeLeaf n m u) (ctx : RoleCtx) (ω : TreeNode n m u → ForestDraw) (base : ℤ),
      allowedMem (treeAllowed n m hm hmn c u ctx ω) base →
      let val : ℤ := base +
        @Finset.sum (TreeNode n m u) ℤ _
          (@Finset.univ (TreeNode n m u) (fintypeTreeNode n m hm hmn u))
          (fun v => treeNodeCoeff n m hm hmn c ctx ω v * (if treeShortInd v x then 1 else 0))
      val = 0 ∨ val = 1 := by
  intro u x
  induction x with
  | stop =>
    intro ctx ω base hb
    have hemp : (@Finset.univ (TreeNode n m 0) (fintypeTreeNode n m hm hmn 0)) = ∅ := by
      ext v; cases v
    dsimp only; rw [hemp, Finset.sum_empty, add_zero]
    exact allowedMem_bool hb
  | @long u xL ihL =>
    intro ctx ω base hb
    dsimp only
    let _ := fintypeTreeNode n m hm hmn (u + 1)
    let _ := fintypeTreeNode n m hm hmn (u + 1 - n)
    let _ := fintypeTreeNode n m hm hmn (u + 1 - m)
    have hsplit : ∑ v : TreeNode n m (u + 1),
        treeNodeCoeff n m hm hmn c ctx ω v * (if treeShortInd v (.long xL) then 1 else 0) =
        ∑ vL : TreeNode n m (u + 1 - n),
          treeNodeCoeff n m hm hmn c ctx ω (.goLong vL) * (if treeShortInd vL xL then 1 else 0) := by
      rw [Fintype.sum_equiv (treeNodeSuccEquiv n m u) _
        (fun s => treeNodeCoeff n m hm hmn c ctx ω ((treeNodeSuccEquiv n m u).symm s) *
          (if treeShortInd ((treeNodeSuccEquiv n m u).symm s) (.long xL) then 1 else 0))
        (fun v => by simp)]
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      simp [treeNodeSuccEquiv, treeShortInd]
    rw [hsplit]
    by_cases huc : u + 1 ≤ c
    · have hzero : ∑ vL : TreeNode n m (u + 1 - n),
          treeNodeCoeff n m hm hmn c ctx ω (.goLong vL) * (if treeShortInd vL xL then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun vL _ => by
          have hbl : treeNodeBudget (.goLong vL : TreeNode n m (u + 1)) ≤ c :=
            le_trans (treeNodeBudget_le (.goLong vL)) huc
          rw [treeNodeCoeff_eq_zero_of_le hm hmn c ctx ω (.goLong vL) hbl, zero_mul]
      rw [hzero, add_zero]
      exact allowedMem_bool hb
    · let ωL := fun v => ω (.goLong v)
      let ωS := fun v => ω (.goShort v)
      let pS := treeChildAllowed n m hm hmn c (u + 1 - m) ωS
      let rS := (pS.1 == .both) && (pS.2 == .both)
      have hcoeff : ∀ vL : TreeNode n m (u + 1 - n),
          treeNodeCoeff n m hm hmn c ctx ω (.goLong vL) =
            treeNodeCoeff n m hm hmn c (.longChild rS) ωL vL := fun vL => rfl
      simp_rw [hcoeff]
      have hall : allowedMem (treeAllowed n m hm hmn c (u + 1 - n) (.longChild rS) ωL) base := by
        dsimp only [treeAllowed, treeRootAllowedFrom] at hb
        rw [if_neg huc] at hb
        have hmem := (allowedMem_nextAllowed _ _ _ _ hb).1
        unfold treeChildAllowed at hmem
        rw [if_neg huc] at hmem
        exact hmem
      exact ihL (.longChild rS) ωL base hall
  | @short u xS ihS =>
    intro ctx ω base hb
    dsimp only
    let _ := fintypeTreeNode n m hm hmn (u + 1)
    let _ := fintypeTreeNode n m hm hmn (u + 1 - n)
    let _ := fintypeTreeNode n m hm hmn (u + 1 - m)
    have hsplit : ∑ v : TreeNode n m (u + 1),
        treeNodeCoeff n m hm hmn c ctx ω v * (if treeShortInd v (.short xS) then 1 else 0) =
        treeNodeCoeff n m hm hmn c ctx ω .here +
        ∑ vS : TreeNode n m (u + 1 - m),
          treeNodeCoeff n m hm hmn c ctx ω (.goShort vS) * (if treeShortInd vS xS then 1 else 0) := by
      rw [Fintype.sum_equiv (treeNodeSuccEquiv n m u) _
        (fun s => treeNodeCoeff n m hm hmn c ctx ω ((treeNodeSuccEquiv n m u).symm s) *
          (if treeShortInd ((treeNodeSuccEquiv n m u).symm s) (.short xS) then 1 else 0))
        (fun v => by simp)]
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      simp [treeNodeSuccEquiv, treeShortInd]
    rw [hsplit, ← add_assoc]
    by_cases huc : u + 1 ≤ c
    · have hh : treeNodeCoeff n m hm hmn c ctx ω .here = 0 :=
        treeNodeCoeff_eq_zero_of_le hm hmn c ctx ω .here (by change u + 1 ≤ c; exact huc)
      have hzero : ∑ vS : TreeNode n m (u + 1 - m),
          treeNodeCoeff n m hm hmn c ctx ω (.goShort vS) * (if treeShortInd vS xS then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun vS _ => by
          have hbs : treeNodeBudget (.goShort vS : TreeNode n m (u + 1)) ≤ c :=
            le_trans (treeNodeBudget_le (.goShort vS)) huc
          rw [treeNodeCoeff_eq_zero_of_le hm hmn c ctx ω (.goShort vS) hbs, zero_mul]
      rw [hh, hzero, add_zero, add_zero]
      exact allowedMem_bool hb
    · let ωL := fun v => ω (.goLong v)
      let ωS := fun v => ω (.goShort v)
      let pL := treeChildAllowed n m hm hmn c (u + 1 - n) ωL
      let pS := treeChildAllowed n m hm hmn c (u + 1 - m) ωS
      let rL := (pL.1 == .both) && (pL.2 == .both)
      let rS := (pS.1 == .both) && (pS.2 == .both)
      let aL := treeRootAllowedFrom c (u + 1 - n) pL (.longChild rS) ωL
      let ctxS := if c < u + 1 - n then RoleCtx.shortCoupled rL (aL == .both) else RoleCtx.shortSolo
      have hcoeff : ∀ vS : TreeNode n m (u + 1 - m),
          treeNodeCoeff n m hm hmn c ctx ω (.goShort vS) =
            treeNodeCoeff n m hm hmn c ctxS ωS vS := fun vS => rfl
      simp_rw [hcoeff]
      have hall : allowedMem (treeAllowed n m hm hmn c (u + 1 - m) ctxS ωS)
          (base + treeNodeCoeff n m hm hmn c ctx ω .here) := by
        rw [treeNodeCoeff_here]
        dsimp only [treeAllowed, treeRootAllowedFrom] at hb
        rw [if_neg huc] at hb
        have hmem := (allowedMem_nextAllowed _ _ _ _ hb).2
        dsimp only [treeRootCoeffFrom]
        rw [if_neg huc]
        have hsnd : (treeChildAllowed n m hm hmn c (u + 1) ω).2 =
            treeAllowed n m hm hmn c (u + 1 - m) ctxS ωS := by
          conv_lhs => unfold treeChildAllowed
          rw [if_neg huc]
          rfl
        rw [← hsnd]
        exact hmem
      exact ihS ctxS ωS (base + treeNodeCoeff n m hm hmn c ctx ω .here) hall

/-! ## 4. Strict-future measurability (using `n - m < m`, i.e., `n < 2 * m`) -/

/-- `treeChildAllowed` at budget `u` depends only on nodes of budget `≤ u - m < B`. -/
lemma treeChildAllowed_congr_lt (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ (u : ℕ) (B : ℕ) (_huB : u - m < B) (ω₁ ω₂ : TreeNode n m u → ForestDraw),
      (∀ v : TreeNode n m u, treeNodeBudget v < B → ω₁ v = ω₂ v) →
      treeChildAllowed n m hm hmn c u ω₁ = treeChildAllowed n m hm hmn c u ω₂ := by
  intro u B huB ω₁ ω₂ hEq
  cases u with
  | zero => unfold treeChildAllowed; rfl
  | succ u' =>
    unfold treeChildAllowed
    by_cases huc : u' + 1 ≤ c
    · simp only [if_pos huc]
    · simp only [if_neg huc]
      have hfunL : (fun v : TreeNode n m (u' + 1 - n) => ω₁ (.goLong v)) =
          (fun v => ω₂ (.goLong v)) :=
        funext fun v => hEq (.goLong v) (lt_of_le_of_lt (treeNodeBudget_le v) (by omega))
      have hfunS : (fun v : TreeNode n m (u' + 1 - m) => ω₁ (.goShort v)) =
          (fun v => ω₂ (.goShort v)) :=
        funext fun v => hEq (.goShort v) (lt_of_le_of_lt (treeNodeBudget_le v) (by omega))
      rw [hfunL, hfunS]

lemma treeNodeChildPair_congr (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u) (ω₁ ω₂ : TreeNode n m u → ForestDraw),
      (∀ w : TreeNode n m u, treeNodeBudget w < treeNodeBudget v → ω₁ w = ω₂ w) →
      treeNodeChildPair n m hm hmn c ω₁ v = treeNodeChildPair n m hm hmn c ω₂ v
  | u + 1, .here, ω₁, ω₂, hEq =>
      treeChildAllowed_congr_lt n m hm hmn c (u + 1) (u + 1) (by omega) ω₁ ω₂ hEq
  | _, .goLong vL, ω₁, ω₂, hEq =>
      treeNodeChildPair_congr n m hm hmn c vL (fun w => ω₁ (.goLong w)) (fun w => ω₂ (.goLong w))
        fun w hw => hEq (.goLong w) hw
  | _, .goShort vS, ω₁, ω₂, hEq =>
      treeNodeChildPair_congr n m hm hmn c vS (fun w => ω₁ (.goShort w)) (fun w => ω₂ (.goShort w))
        fun w hw => hEq (.goShort w) hw

/-- Predicate testing whether an internal node is the root `.here` of its subtree. -/
def treeNodeIsHere {n m : ℕ} : ∀ {u : ℕ}, TreeNode n m u → Prop
  | _, .here => True
  | _, .goLong _ => False
  | _, .goShort _ => False

lemma treeNodeBudget_of_isHere {n m : ℕ} :
    ∀ {u : ℕ} (v : TreeNode n m u), treeNodeIsHere v → treeNodeBudget v = u
  | _ + 1, .here, _ => rfl
  | _, .goLong _, h => False.elim h
  | _, .goShort _, h => False.elim h

/-- Helper for `treeNodeCtx_congr` avoiding dependent pattern matching on `u + 1 - n`. -/
lemma treeNodeCtx_congr_aux (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hgap : n < 2 * m) (c : ℕ) :
    ∀ {u : ℕ} (v : TreeNode n m u) (ctx₁ ctx₂ : RoleCtx) (ω₁ ω₂ : TreeNode n m u → ForestDraw),
      (treeNodeIsHere v → ctx₁ = ctx₂) →
      (∀ w : TreeNode n m u, treeNodeBudget w < treeNodeBudget v → ω₁ w = ω₂ w) →
      treeNodeCtx n m hm hmn c ctx₁ ω₁ v = treeNodeCtx n m hm hmn c ctx₂ ω₂ v := by
  intro u v
  induction v with
  | here =>
    intro ctx₁ ctx₂ ω₁ ω₂ hctx _
    exact hctx trivial
  | @goLong u' vL ihL =>
    intro ctx₁ ctx₂ ω₁ ω₂ _ hEq
    refine ihL _ _ (fun w => ω₁ (.goLong w)) (fun w => ω₂ (.goLong w)) ?_
      (fun w hw => hEq (.goLong w) hw)
    intro his
    have hbud : treeNodeBudget vL = u' + 1 - n := treeNodeBudget_of_isHere vL his
    have hpos : 1 ≤ u' + 1 - n := hbud ▸ treeNodeBudget_pos vL
    have hpS : treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω₁ (.goShort w)) =
        treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω₂ (.goShort w)) :=
      treeChildAllowed_congr_lt n m hm hmn c (u' + 1 - m) (u' + 1 - n) (by omega) _ _
        fun w hw => hEq (.goShort w) (by change treeNodeBudget w < treeNodeBudget vL; omega)
    rw [hpS]
  | @goShort u' vS ihS =>
    intro ctx₁ ctx₂ ω₁ ω₂ _ hEq
    refine ihS _ _ (fun w => ω₁ (.goShort w)) (fun w => ω₂ (.goShort w)) ?_
      (fun w hw => hEq (.goShort w) hw)
    intro his
    have hbud : treeNodeBudget vS = u' + 1 - m := treeNodeBudget_of_isHere vS his
    have hpos : 1 ≤ u' + 1 - m := hbud ▸ treeNodeBudget_pos vS
    have heqL : (fun w : TreeNode n m (u' + 1 - n) => ω₁ (.goLong w)) =
        (fun w => ω₂ (.goLong w)) :=
      funext fun w => hEq (.goLong w)
        (lt_of_le_of_lt (treeNodeBudget_le w) (by change u' + 1 - n < treeNodeBudget vS; omega))
    have hpS : treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω₁ (.goShort w)) =
        treeChildAllowed n m hm hmn c (u' + 1 - m) (fun w => ω₂ (.goShort w)) :=
      treeChildAllowed_congr_lt n m hm hmn c (u' + 1 - m) (u' + 1 - m) (by omega) _ _
        fun w hw => hEq (.goShort w) (by change treeNodeBudget w < treeNodeBudget vS; omega)
    rw [heqL, hpS]

/-- Key sibling-gap lemma (`n < 2 * m`): `treeNodeCtx v` depends ONLY on draws at vertices of
budget strictly smaller than `treeNodeBudget v` (i.e., strictly later decision times!). -/
lemma treeNodeCtx_congr (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hgap : n < 2 * m) (c : ℕ)
    {u : ℕ} (ctx : RoleCtx) (v : TreeNode n m u) (ω₁ ω₂ : TreeNode n m u → ForestDraw)
    (hEq : ∀ w : TreeNode n m u, treeNodeBudget w < treeNodeBudget v → ω₁ w = ω₂ w) :
    treeNodeCtx n m hm hmn c ctx ω₁ v = treeNodeCtx n m hm hmn c ctx ω₂ v :=
  treeNodeCtx_congr_aux n m hm hmn hgap c v ctx ctx ω₁ ω₂ (fun _ => rfl) hEq

end EqualSumsRandomSets
