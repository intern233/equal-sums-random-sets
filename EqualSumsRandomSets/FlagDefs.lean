import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace EqualSumsRandomSets

open Finset
open scoped BigOperators

/-!
# Boolean-Spanned Flags, Quotient Shannon Entropy, and Adapted Integral Bases

This file formalizes FGK Definitions 3.2–3.6 (Manuscript pp. 1, 8, 12) and the
adapted integral Boolean basis structure used in the complete-bin repair
(`04_条件概率修补.pdf` §4) and the multi-column renewal forest (`forest_lattice.md`).
-/

/-- Coerce a Boolean vector `Fin k → Bool` to `Fin k → ℚ`. -/
def boolToRat {k : ℕ} (b : Fin k → Bool) : Fin k → ℚ :=
  fun i => if b i then 1 else 0

/-- Coerce a Boolean vector `Fin k → Bool` to `Fin k → ℤ`. -/
def boolToInt {k : ℕ} (b : Fin k → Bool) : Fin k → ℤ :=
  fun i => if b i then 1 else 0

lemma boolToRat_eq_intCast {k : ℕ} (b : Fin k → Bool) (i : Fin k) :
    boolToRat b i = ((boolToInt b i : ℤ) : ℚ) := by
  unfold boolToRat boolToInt
  cases b i <;> simp

/-- The all-ones vector `1 ∈ ℚ^k`. -/
def constOne (k : ℕ) : Fin k → ℚ := fun _ => 1

/-- The one-dimensional diagonal subspace `⟨1⟩ ⊆ ℚ^k`. -/
def diagSubspace (k : ℕ) : Submodule ℚ (Fin k → ℚ) :=
  Submodule.span ℚ {constOne k}

lemma finrank_diagSubspace {k : ℕ} (hk : 0 < k) :
    Module.finrank ℚ (diagSubspace k) = 1 := by
  unfold diagSubspace
  apply finrank_span_singleton
  intro h
  have h0 := congrFun h ⟨0, hk⟩
  simp [constOne] at h0

/-- The finite set of Boolean points belonging to a subspace `V ⊆ ℚ^k`. -/
noncomputable def boolPoints {k : ℕ} (V : Submodule ℚ (Fin k → ℚ)) : Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter (fun b : Fin k → Bool => boolToRat b ∈ V)

lemma mem_boolPoints {k : ℕ} {V : Submodule ℚ (Fin k → ℚ)} {b : Fin k → Bool} :
    b ∈ boolPoints V ↔ boolToRat b ∈ V := by
  classical
  simp [boolPoints]

/-- Shannon entropy summand `-p log p` (with convention `0` for `p ≤ 0`). -/
noncomputable def shannonTerm (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.log p

lemma shannonTerm_zero : shannonTerm 0 = 0 := by simp [shannonTerm]

lemma shannonTerm_one : shannonTerm 1 = 0 := by simp [shannonTerm]

lemma shannonTerm_nonneg {p : ℝ} (hp1 : p ≤ 1) : 0 ≤ shannonTerm p := by
  unfold shannonTerm
  split_ifs with hp0
  · exact le_rfl
  · push Not at hp0
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
    nlinarith

/-- Discrete Shannon entropy of a finitely supported distribution `μ : α → ℝ` on a finite type. -/
noncomputable def finEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, shannonTerm (μ a)

/-- Mass assigned by `μ` to a coset `C ∈ ℚ^k / W`. -/
noncomputable def cosetMass {k : ℕ} (μ : (Fin k → Bool) → ℝ) (W : Submodule ℚ (Fin k → ℚ))
    (C : (Fin k → ℚ) ⧸ W) : ℝ := by
  classical
  exact ∑ b : Fin k → Bool,
    if (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) = C then μ b else 0

/-- The finite set of cosets in `ℚ^k / W` hit by Boolean vectors. -/
noncomputable def boolCosets {k : ℕ} (W : Submodule ℚ (Fin k → ℚ)) : Finset ((Fin k → ℚ) ⧸ W) := by
  classical
  exact Finset.univ.image
    (fun b : Fin k → Bool => (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W))

/-- Quotient Shannon entropy `H_μ(W)` of a Boolean-supported law `μ` modulo `W ⊆ ℚ^k`. -/
noncomputable def quotientEntropy {k : ℕ} (μ : (Fin k → Bool) → ℝ)
    (W : Submodule ℚ (Fin k → ℚ)) : ℝ :=
  ∑ C ∈ boolCosets W, shannonTerm (cosetMass μ W C)

lemma cosetMass_nonneg {k : ℕ} {μ : (Fin k → Bool) → ℝ} (hμ : ∀ b, 0 ≤ μ b)
    (W : Submodule ℚ (Fin k → ℚ)) (C : (Fin k → ℚ) ⧸ W) :
    0 ≤ cosetMass μ W C := by
  classical
  unfold cosetMass
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact hμ b
  · exact le_rfl

lemma sum_cosetMass_eq {k : ℕ} (μ : (Fin k → Bool) → ℝ) (W : Submodule ℚ (Fin k → ℚ)) :
    ∑ C ∈ boolCosets W, cosetMass μ W C = ∑ b : Fin k → Bool, μ b := by
  classical
  unfold cosetMass boolCosets
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmem : (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) ∈
      Finset.univ.image (fun x : Fin k → Bool =>
        (Submodule.Quotient.mk (boolToRat x) : (Fin k → ℚ) ⧸ W)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rw [Finset.sum_ite_eq]
  simp [hmem]

lemma cosetMass_le_one {k : ℕ} {μ : (Fin k → Bool) → ℝ} (hμ0 : ∀ b, 0 ≤ μ b)
    (hμ1 : ∑ b, μ b = 1) (W : Submodule ℚ (Fin k → ℚ)) (C : (Fin k → ℚ) ⧸ W) :
    cosetMass μ W C ≤ 1 := by
  classical
  unfold cosetMass
  calc ∑ b : Fin k → Bool,
        (if (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) = C then μ b else 0)
      ≤ ∑ b : Fin k → Bool, μ b := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact le_rfl
        · exact hμ0 b
    _ = 1 := hμ1

lemma quotientEntropy_nonneg {k : ℕ} {μ : (Fin k → Bool) → ℝ} (hμ0 : ∀ b, 0 ≤ μ b)
    (hμ1 : ∑ b, μ b = 1) (W : Submodule ℚ (Fin k → ℚ)) :
    0 ≤ quotientEntropy μ W := by
  unfold quotientEntropy
  exact Finset.sum_nonneg fun C _ => shannonTerm_nonneg (cosetMass_le_one hμ0 hμ1 W C)

lemma quotientEntropy_eq_zero_of_le {k : ℕ} {μ : (Fin k → Bool) → ℝ}
    {V W : Submodule ℚ (Fin k → ℚ)} (hVW : V ≤ W)
    (hsupp : ∀ b, μ b ≠ 0 → boolToRat b ∈ V) (hμ1 : ∑ b, μ b = 1) :
    quotientEntropy μ W = 0 := by
  classical
  unfold quotientEntropy
  refine Finset.sum_eq_zero fun C _ => ?_
  by_cases hC : C = 0
  · subst hC
    have hmass : cosetMass μ W 0 = 1 := by
      rw [← hμ1]
      unfold cosetMass
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : μ b = 0
      · simp [hb]
      · have hmem : boolToRat b ∈ W := hVW (hsupp b hb)
        have hq : (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).mpr hmem
        simp [hq]
    rw [hmass, shannonTerm_one]
  · have hmass : cosetMass μ W C = 0 := by
      unfold cosetMass
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : μ b = 0
      · simp [hb]
      · have hmem : boolToRat b ∈ W := hVW (hsupp b hb)
        have hq : (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).mpr hmem
        simp [hq, Ne.symm hC]
    rw [hmass, shannonTerm_zero]

/-- Data-processing inequality: any discrete statistic `f` factoring through `ℚ^k / W`
has Shannon entropy at most `quotientEntropy μ W`. -/
lemma quotientEntropy_ge_image_entropy {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : (Fin k → Bool) → ℝ} (hμ0 : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1)
    (W : Submodule ℚ (Fin k → ℚ)) (f : (Fin k → Bool) → γ)
    (hfactor : ∀ b₁ b₂, (Submodule.Quotient.mk (boolToRat b₁) : (Fin k → ℚ) ⧸ W) =
      Submodule.Quotient.mk (boolToRat b₂) → f b₁ = f b₂) :
    finEntropy (fun y : γ => ∑ b : Fin k → Bool, if f b = y then μ b else 0) ≤
      quotientEntropy μ W := by
  classical
  have hcoset_nonneg : ∀ C ∈ boolCosets W, 0 ≤ cosetMass μ W C := fun C _ => cosetMass_nonneg hμ0 W C
  let F : ((Fin k → ℚ) ⧸ W) → γ → Prop := fun C y =>
    ∃ b : Fin k → Bool, (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) = C ∧ f b = y
  have hF_uniq : ∀ C y₁ y₂, F C y₁ → F C y₂ → y₁ = y₂ := by
    rintro C y₁ y₂ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact hfactor b₁ b₂ (hb₁.trans hb₂.symm)
  let S : γ → Finset ((Fin k → ℚ) ⧸ W) := fun y => (boolCosets W).filter (fun C => F C y)
  have hdisj : ∀ y₁ y₂ : γ, y₁ ≠ y₂ → Disjoint (S y₁) (S y₂) := by
    intro y₁ y₂ hne
    rw [Finset.disjoint_left]
    intro C h1 h2
    simp only [S, Finset.mem_filter] at h1 h2
    exact hne (hF_uniq C y₁ y₂ h1.2 h2.2)
  have hcover : (Finset.univ : Finset γ).biUnion S = boolCosets W := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨_, hC, _⟩; exact hC
    · intro hC
      rcases Finset.mem_image.mp hC with ⟨b, _, rfl⟩
      exact ⟨f b, hC, b, rfl, rfl⟩
  have hmass_y : ∀ y : γ,
      (∑ b : Fin k → Bool, if f b = y then μ b else 0) = ∑ C ∈ S y, cosetMass μ W C := by
    intro y
    unfold cosetMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hfy : f b = y
    · have hmem : (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) ∈ S y := by
        simp only [S, Finset.mem_filter, boolCosets]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ b), b, rfl, hfy⟩
      rw [Finset.sum_ite_eq]
      simp [hfy, hmem]
    · have hnot : (Submodule.Quotient.mk (boolToRat b) : (Fin k → ℚ) ⧸ W) ∉ S y := by
        simp only [S, Finset.mem_filter]
        rintro ⟨_, b', hb', hfb'⟩
        exact hfy ((hfactor b b' hb'.symm).trans hfb')
      rw [Finset.sum_ite_eq]
      simp [hfy, hnot]
  have hsubadd : ∀ (T : Finset ((Fin k → ℚ) ⧸ W)), (∀ C ∈ T, 0 ≤ cosetMass μ W C) →
      shannonTerm (∑ C ∈ T, cosetMass μ W C) ≤ ∑ C ∈ T, shannonTerm (cosetMass μ W C) := by
    intro T hT
    set M := ∑ C ∈ T, cosetMass μ W C
    by_cases hM : M ≤ 0
    · rw [shannonTerm, if_pos hM]
      exact Finset.sum_nonneg fun C _ => shannonTerm_nonneg (cosetMass_le_one hμ0 hμ1 W C)
    · push Not at hM
      rw [shannonTerm, if_neg (not_le.mpr hM)]
      have hM_eq : -M * Real.log M = ∑ C ∈ T, -(cosetMass μ W C) * Real.log M := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hM_eq]
      refine Finset.sum_le_sum fun C hC => ?_
      have hc0 := hT C hC
      by_cases hc : cosetMass μ W C ≤ 0
      · have hc_eq : cosetMass μ W C = 0 := le_antisymm hc hc0
        rw [hc_eq, shannonTerm_zero]; simp
      · push Not at hc
        rw [shannonTerm, if_neg (not_le.mpr hc)]
        have hcM : cosetMass μ W C ≤ M := Finset.single_le_sum hT hC
        have hlog : Real.log (cosetMass μ W C) ≤ Real.log M := Real.log_le_log hc hcM
        nlinarith
  unfold finEntropy quotientEntropy
  rw [← hcover, Finset.sum_biUnion (fun y₁ _ y₂ _ hne => hdisj y₁ y₂ hne)]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  rw [hmass_y y]
  exact hsubadd (S y) fun C hC => hcoset_nonneg C (Finset.mem_filter.mp hC).1

/-- A Boolean-spanned FGK flag system `(V₀ ⊊ V₁ ⊊ ... ⊊ V_r ⊆ ℚ^k, c₁ ≥ ... ≥ c_{r+1}, μ₁, ..., μ_r)`.
Here `c : Fin (r + 1) → ℝ` indexes `c_1, ..., c_{r+1}` as `c 0, ..., c (Fin.last r)`. -/
structure FlagSystem (k r : ℕ) where
  V : Fin (r + 1) → Submodule ℚ (Fin k → ℚ)
  hV0 : V 0 = diagSubspace k
  hV_mono : ∀ j : Fin r, V j.castSucc < V j.succ
  hV_bool : ∀ j : Fin (r + 1),
    V j = Submodule.span ℚ (boolToRat '' (boolPoints (V j) : Set (Fin k → Bool)))
  hV_sep : ∀ x y : Fin k, x ≠ y → ∃ v ∈ V (Fin.last r), v x ≠ v y
  c : Fin (r + 1) → ℝ
  hc_le_one : c 0 ≤ 1
  hc_anti : ∀ j : Fin r, c j.succ ≤ c j.castSucc
  hc_nonneg : 0 ≤ c (Fin.last r)
  μ : Fin r → (Fin k → Bool) → ℝ
  hμ_nonneg : ∀ j b, 0 ≤ μ j b
  hμ_supp : ∀ j b, μ j b ≠ 0 → boolToRat b ∈ V j.succ
  hμ_sum : ∀ j, ∑ b : Fin k → Bool, μ j b = 1

/-- A rational subflag `W₀ = V₀ ⊆ W₁ ⊆ ... ⊆ W_r` with `W_j ⊆ V_j`. -/
structure Subflag {k r : ℕ} (S : FlagSystem k r) where
  W : Fin (r + 1) → Submodule ℚ (Fin k → ℚ)
  hW0 : W 0 = diagSubspace k
  hW_mono : ∀ j : Fin r, W j.castSucc ≤ W j.succ
  hW_le : ∀ j : Fin (r + 1), W j ≤ S.V j

/-- The full (trivial) subflag `W_j = V_j`. -/
def FlagSystem.topSubflag {k r : ℕ} (S : FlagSystem k r) : Subflag S where
  W := S.V
  hW0 := S.hV0
  hW_mono := fun j => le_of_lt (S.hV_mono j)
  hW_le := fun _ => le_rfl

/-- A subflag is proper if `W_j < V_j` for at least one level `j`. -/
def IsProperSubflag {k r : ℕ} {S : FlagSystem k r} (W : Subflag S) : Prop :=
  ∃ j : Fin (r + 1), W.W j < S.V j

/-- Width `w_j = c_j - c_{j+1}` of stage `j` (for `j : Fin r`, corresponding to `c_{j+1} - c_{j+2}`). -/
noncomputable def FlagSystem.width {k r : ℕ} (S : FlagSystem k r) (j : Fin r) : ℝ :=
  S.c j.castSucc - S.c j.succ

/-- Dimension increment `dim(W_j) - dim(W_{j-1})` at stage `j`. -/
noncomputable def Subflag.dimInc {k r : ℕ} {S : FlagSystem k r} (W : Subflag S) (j : Fin r) : ℕ :=
  Module.finrank ℚ (W.W j.succ) - Module.finrank ℚ (W.W j.castSucc)

/-- Codimension `d_j = dim(V_j) - dim(W_j)` at level `j`. -/
noncomputable def Subflag.codim {k r : ℕ} {S : FlagSystem k r} (W : Subflag S) (j : Fin (r + 1)) : ℕ :=
  Module.finrank ℚ (S.V j) - Module.finrank ℚ (W.W j)

/-- The FGK energy functional `e(W) = ∑ (c_j - c_{j+1}) H_{μ_j}(W_j) + ∑ c_j dim(W_j / W_{j-1})`. -/
noncomputable def flagEnergy {k r : ℕ} (S : FlagSystem k r) (W : Subflag S) : ℝ :=
  ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W.W j.succ) +
  ∑ j : Fin r, S.c j.castSucc * (W.dimInc j : ℝ)

/-- The top energy `e(V) = ∑ c_j dim(V_j / V_{j-1})`. -/
noncomputable def topEnergy {k r : ℕ} (S : FlagSystem k r) : ℝ :=
  ∑ j : Fin r, S.c j.castSucc * ((S.topSubflag.dimInc j : ℕ) : ℝ)

lemma flagEnergy_top {k r : ℕ} (S : FlagSystem k r) :
    flagEnergy S S.topSubflag = topEnergy S := by
  unfold flagEnergy topEnergy
  have hzero : ∀ j : Fin r, quotientEntropy (S.μ j) (S.V j.succ) = 0 := fun j =>
    quotientEntropy_eq_zero_of_le le_rfl (S.hμ_supp j) (S.hμ_sum j)
  simp [FlagSystem.topSubflag, hzero]

/-- General finite Abel summation identity on `Fin n`. -/
lemma abel_summation_fin : ∀ (n : ℕ) (f g : Fin (n + 1) → ℝ), g 0 = 0 →
    ∑ j : Fin n, f j.castSucc * (g j.succ - g j.castSucc) =
      ∑ j : Fin n, (f j.castSucc - f j.succ) * g j.succ + f (Fin.last n) * g (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro f g hg0
    simp [hg0]
  | succ n ih =>
    intro f g hg0
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (fun i => f i.castSucc) (fun i => g i.castSucc) hg0
    have h1 : ∑ i : Fin n, f i.castSucc.castSucc * (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin n, f i.castSucc.castSucc * (g i.succ.castSucc - g i.castSucc.castSucc) := rfl
    have h2 : ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) * g i.castSucc.succ =
        ∑ i : Fin n, (f i.castSucc.castSucc - f i.succ.castSucc) * g i.succ.castSucc := rfl
    rw [h1, h2, hih]
    have hlast : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast_succ]
    ring

/-- Summation by parts for the dimension term (Manuscript pp. 1, 8, 12):
`∑ c_j (dim(V_j/V_{j-1}) - dim(W_j/W_{j-1})) = ∑ w_j d_j + c_{r+1} d_r`. -/
lemma dim_summation_by_parts {k r : ℕ} (S : FlagSystem k r) (W : Subflag S) :
    ∑ j : Fin r, S.c j.castSucc *
        (((S.topSubflag.dimInc j : ℕ) : ℝ) - (W.dimInc j : ℝ)) =
      ∑ j : Fin r, S.width j * (W.codim j.succ : ℝ) +
        S.c (Fin.last r) * (W.codim (Fin.last r) : ℝ) := by
  have hdiff : ∀ j : Fin r,
      (((S.topSubflag.dimInc j : ℕ) : ℝ) - (W.dimInc j : ℝ)) =
        (W.codim j.succ : ℝ) - (W.codim j.castSucc : ℝ) := by
    intro j
    have hV_le : Module.finrank ℚ (S.V j.castSucc) ≤ Module.finrank ℚ (S.V j.succ) :=
      Submodule.finrank_mono (le_of_lt (S.hV_mono j))
    have hW_le : Module.finrank ℚ (W.W j.castSucc) ≤ Module.finrank ℚ (W.W j.succ) :=
      Submodule.finrank_mono (W.hW_mono j)
    have hWV1 : Module.finrank ℚ (W.W j.castSucc) ≤ Module.finrank ℚ (S.V j.castSucc) :=
      Submodule.finrank_mono (W.hW_le j.castSucc)
    have hWV2 : Module.finrank ℚ (W.W j.succ) ≤ Module.finrank ℚ (S.V j.succ) :=
      Submodule.finrank_mono (W.hW_le j.succ)
    unfold Subflag.dimInc Subflag.codim FlagSystem.topSubflag
    simp only
    rw [Nat.cast_sub hV_le, Nat.cast_sub hW_le, Nat.cast_sub hWV2, Nat.cast_sub hWV1]
    ring
  simp_rw [hdiff]
  have hcodim0 : (W.codim 0 : ℝ) = 0 := by
    unfold Subflag.codim
    rw [S.hV0, W.hW0, Nat.sub_self, Nat.cast_zero]
  simpa [FlagSystem.width] using
    abel_summation_fin r S.c (fun i => (W.codim i : ℝ)) hcodim0

/-- Equivalence between `topEnergy S < flagEnergy S W` and the codimension form (Manuscript eq. (1)). -/
lemma topEnergy_lt_flagEnergy_iff {k r : ℕ} (S : FlagSystem k r) (W : Subflag S) :
    topEnergy S < flagEnergy S W ↔
      ∑ j : Fin r, S.width j * (W.codim j.succ : ℝ) +
        S.c (Fin.last r) * (W.codim (Fin.last r) : ℝ) <
      ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W.W j.succ) := by
  have hsbp := dim_summation_by_parts S W
  have hsplit : ∑ j : Fin r, S.c j.castSucc *
      (((S.topSubflag.dimInc j : ℕ) : ℝ) - (W.dimInc j : ℝ)) =
      topEnergy S - ∑ j : Fin r, S.c j.castSucc * (W.dimInc j : ℝ) := by
    unfold topEnergy
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  unfold flagEnergy
  constructor <;> intro h <;> linarith

/-- The strict entropy condition (Manuscript eq. (1) & Repair §3). -/
def StrictEntropyCondition {k r : ℕ} (S : FlagSystem k r) : Prop :=
  (∀ j : Fin r, S.c j.succ < S.c j.castSucc) ∧
  0 < S.c (Fin.last r) ∧
  ∀ W : Subflag S, IsProperSubflag W → topEnergy S < flagEnergy S W

/-- The weak entropy condition (Manuscript p. 12 eq. (1)). -/
def WeakEntropyCondition {k r : ℕ} (S : FlagSystem k r) : Prop :=
  ∀ W : Subflag S, topEnergy S ≤ flagEnergy S W

/-- An adapted integral Boolean basis for `FlagSystem k r` (covering both the 4-state
path flag in `04_条件概率修补.pdf` §4 and all renewal forests in `forest_lattice.md`). -/
structure IntegralAdaptedBasis {k r : ℕ} (S : FlagSystem k r) (d : ℕ) where
  basis : Fin d → (Fin k → Bool)
  stage : Fin d → Fin r
  h_span : ∀ j : Fin r,
    S.V j.succ = Submodule.span ℚ
      (insert (constOne k) ((fun t => boolToRat (basis t)) '' {t : Fin d | stage t ≤ j}))
  h_indep : LinearIndependent ℚ (Option.elim' (constOne k) (fun t => boolToRat (basis t)))
  h_int_lattice : ∀ v : Fin k → ℤ,
    (fun i => (v i : ℚ)) ∈ S.V (Fin.last r) →
    ∃ (a0 : ℤ) (a : Fin d → ℤ), ∀ i : Fin k, v i = a0 + ∑ t : Fin d, a t * boolToInt (basis t) i
  h_bool_coords : ∀ b : Fin k → Bool,
    boolToRat b ∈ S.V (Fin.last r) →
    ∃ (a0 : ℤ) (a : Fin d → ℤ),
      (∀ t : Fin d, |a t| ≤ 1) ∧
      ∀ i : Fin k, boolToInt b i = a0 + ∑ t : Fin d, a t * boolToInt (basis t) i

end EqualSumsRandomSets
