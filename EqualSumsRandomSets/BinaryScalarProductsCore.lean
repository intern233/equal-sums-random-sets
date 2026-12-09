import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finset.Card

/-!
# Binary Scalar Products — Core Lemmas and Kupavskii–Weltge Decomposition

Develops the geometric infrastructure shared by Kupavskii–Weltge (2022) Theorem 1 and
Kupavskii–Tsarev (2024) Theorem 3 in any finite-dimensional real inner product space `E`:
1. `slice_card_le` (KW Lemma 1): subsets of `{0,1}^d ∪ {0,-1}^d` without opposite points
   have size at most `2^(affineDim X)`.
2. `slice_dual_card_le` (KW Lemma 2): general dual version in any finite-dimensional inner
   product space `E`.
3. `maximizePair`: one-step Galois closure yielding simultaneously inclusion-wise maximal
   finite spanning families `(A_max, B_max)` with binary scalar products.
4. `KWSetup`: the lexicographically optimal hyperplane `b_d`, sign-and-translation normalization
   (Claim 1), projection fiber bounds (Claims 2 and 3), `B_0 ⊔ B_1` partition (Claim 4), and
   stronger complementary dimension bounds (Claim 5 and KT's `|A_0|(|B_0|+2) ≤ 2^d`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators RealInnerProductSpace
open Finset

/-! ## 1. Basic definitions -/

/-- Two finite sets of vectors in a real inner product space have binary scalar products. -/
def HasBinaryScalarProducts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : Finset E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1

/-- A finite set contains no nonzero opposite pair `{x, -x}`. -/
def NoOppositePoints {E : Type*} [AddGroup E] (X : Finset E) : Prop :=
  ∀ x ∈ X, x ≠ 0 → -x ∉ X

/-- Affine dimension of a finite point set `X` (`finrank ℝ (vectorSpan ℝ X)`). -/
noncomputable def affineDim {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Finset E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (X : Set E))

lemma affineDim_mono {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {X Y : Finset E} (hXY : X ⊆ Y) : affineDim X ≤ affineDim Y :=
  Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.mpr hXY))

lemma affineDim_le_finrank {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (X : Finset E) : affineDim X ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

lemma affineDim_map_le {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [DecidableEq F] (f : E →ₗ[ℝ] F) (X : Finset E) :
    affineDim (X.image f) ≤ affineDim X := by
  unfold affineDim
  have hcoe : ((X.image f : Finset F) : Set F) = f '' (X : Set E) := Finset.coe_image
  rw [hcoe]
  have hvs : vectorSpan ℝ (f '' (X : Set E)) = Submodule.map f (vectorSpan ℝ (X : Set E)) := by
    simpa [LinearMap.coe_toAffineMap] using
      (AffineMap.map_vectorSpan (s := (X : Set E)) f.toAffineMap).symm
  rw [hvs]
  exact Submodule.finrank_map_le f (vectorSpan ℝ (X : Set E))

lemma affineDim_translate {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (X : Finset E) (t : E) : affineDim (X.image (fun x => x - t)) = affineDim X := by
  unfold affineDim
  have hcoe : ((X.image (fun x => x - t) : Finset E) : Set E) = (fun x => x - t) '' (X : Set E) :=
    Finset.coe_image
  rw [hcoe]
  have hvs : vectorSpan ℝ ((fun x => x - t) '' (X : Set E)) = vectorSpan ℝ (X : Set E) := by
    by_cases hne : X.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hx0)),
          vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hx0)]
      congr 1; ext v
      simp only [Set.mem_image, vsub_eq_sub, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x - t, ⟨x, hx, rfl⟩, by abel⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  rw [hvs]

lemma affineDim_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (X : Finset E) : affineDim (X.image (fun x => -x)) = affineDim X := by
  unfold affineDim
  have hcoe : ((X.image (fun x => -x) : Finset E) : Set E) = (fun x => -x) '' (X : Set E) :=
    Finset.coe_image
  rw [hcoe]
  have hvs : vectorSpan ℝ ((fun x => -x) '' (X : Set E)) = vectorSpan ℝ (X : Set E) := by
    have hlin := (AffineMap.map_vectorSpan (s := (X : Set E)) (-LinearMap.id : E →ₗ[ℝ] E).toAffineMap).symm
    have hmap : Submodule.map (-LinearMap.id : E →ₗ[ℝ] E) (vectorSpan ℝ (X : Set E)) =
        vectorSpan ℝ (X : Set E) := by
      ext v; simp only [Submodule.mem_map, LinearMap.neg_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact Submodule.neg_mem _ hu
      · intro hv; exact ⟨-v, Submodule.neg_mem _ hv, neg_neg v⟩
    simpa [LinearMap.coe_toAffineMap] using hlin.trans hmap
  rw [hvs]

lemma vectorSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Finset E} (h0 : (0 : E) ∈ X) :
    vectorSpan ℝ (X : Set E) = Submodule.span ℝ (X : Set E) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr h0)]
  congr 1; ext v; simp [vsub_eq_sub]

lemma affineDim_eq_finrank_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Finset E} (h0 : (0 : E) ∈ X) :
    affineDim X = Module.finrank ℝ (Submodule.span ℝ (X : Set E)) := by
  unfold affineDim; rw [vectorSpan_eq_span_of_zero_mem h0]

lemma affineDim_insert_gt {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {X : Finset E} {p q : E} (hp : p ∈ X)
    (hq : q - p ∉ vectorSpan ℝ (X : Set E)) :
    affineDim X + 1 ≤ affineDim (insert q X) := by
  unfold affineDim
  have hle : vectorSpan ℝ (X : Set E) ≤ vectorSpan ℝ ((insert q X : Finset E) : Set E) :=
    vectorSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert q X))
  have hmem : q - p ∈ vectorSpan ℝ ((insert q X : Finset E) : Set E) :=
    vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr (Finset.mem_insert_self q X))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp))
  have hlt : vectorSpan ℝ (X : Set E) < vectorSpan ℝ ((insert q X : Finset E) : Set E) :=
    lt_of_le_of_ne hle fun heq => hq (heq ▸ hmem)
  exact Submodule.finrank_lt_finrank_of_lt hlt

lemma finrank_sup_le_add {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p q : Submodule ℝ E) :
    Module.finrank ℝ ↥(p ⊔ q) ≤ Module.finrank ℝ p + Module.finrank ℝ q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq p q; omega

lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton]; simp
  · rw [finrank_span_singleton hv]

lemma starProjection_eq_zero_iff_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (v : E) :
    K.starProjection v = 0 ↔ v ∈ Kᗮ := by
  rw [← Submodule.ker_starProjection K]; rfl

lemma finrank_span_le_affineDim_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (X : Finset E) :
    Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ affineDim X + 1 := by
  by_cases hne : X.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hle : Submodule.span ℝ (X : Set E) ≤
        vectorSpan ℝ (X : Set E) ⊔ Submodule.span ℝ {x0} := by
      rw [Submodule.span_le]
      intro x hx
      have hsub : x - x0 ∈ vectorSpan ℝ (X : Set E) :=
        vsub_mem_vectorSpan ℝ hx (Finset.mem_coe.mpr hx0)
      have hx0_mem : x0 ∈ Submodule.span ℝ ({x0} : Set E) :=
        Submodule.subset_span (Set.mem_singleton x0)
      have heq : x = (x - x0) + x0 := by abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hx0_mem)
    calc Module.finrank ℝ (Submodule.span ℝ (X : Set E))
        ≤ Module.finrank ℝ ↥(vectorSpan ℝ (X : Set E) ⊔ Submodule.span ℝ {x0}) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ ↥(vectorSpan ℝ (X : Set E)) +
            Module.finrank ℝ ↥(Submodule.span ℝ ({x0} : Set E)) :=
          finrank_sup_le_add _ _
      _ ≤ affineDim X + 1 := Nat.add_le_add_left (finrank_span_singleton_le_one x0) _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _

/-! ## 2. Kupavskii–Weltge Lemma 1 (`slice_card_le`) and Lemma 2 (`slice_dual_card_le`) -/

/-- Projection forgetting coordinate `i : Fin (d + 1)`. -/
def forgetCoord {d : ℕ} (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := x (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_fin_succAbove {d : ℕ} (i : Fin (d + 1)) (f : Fin (d + 1) → ℝ) :
    ∑ k : Fin (d + 1), f k = f i + ∑ j : Fin d, f (i.succAbove j) := by
  rw [Fin.sum_univ_succAbove f i]

/-- Kupavskii–Weltge (2022) Lemma 1: any subset `X ⊆ {0, 1}^d ∪ {0, -1}^d` without nonzero
opposite points has cardinality at most `2^(affineDim X)`. -/
theorem slice_card_le : ∀ {d : ℕ} (X : Finset (Fin d → ℝ)),
    (∀ x ∈ X, (∀ i, x i = 0 ∨ x i = 1) ∨ (∀ i, x i = 0 ∨ x i = -1)) →
    NoOppositePoints X →
    X.card ≤ 2 ^ affineDim X := by
  intro d
  induction d with
  | zero =>
    intro X _ _
    have h1 : X.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => funext fun i => i.elim0
    exact h1.trans Nat.one_le_two_pow
  | succ d ih =>
    intro X hX hno
    classical
    by_cases hfull : affineDim X = d + 1
    · rw [hfull]
      let φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → Bool) := fun x i => decide (x i ≠ 0)
      have hinj : Set.InjOn φ (X : Set (Fin (d + 1) → ℝ)) := by
        intro x hx y hy hxy
        have hx' := hX x (Finset.mem_coe.mp hx)
        have hy' := hX y (Finset.mem_coe.mp hy)
        have hsupp : ∀ i, x i = 0 ↔ y i = 0 := fun i => by
          have hi := congrFun hxy i
          dsimp [φ] at hi
          by_cases hxi : x i = 0 <;> by_cases hyi : y i = 0 <;> simp [hxi, hyi] at hi ⊢
        rcases hx' with hx01 | hx0m <;> rcases hy' with hy01 | hy0m
        · ext i; rcases hx01 i with h1 | h1 <;> rcases hy01 i with h2 | h2 <;>
            simp [h1, h2] at hsupp ⊢
          · exfalso; exact (hsupp i).mp h1 |> fun h => by norm_num [h] at h2
          · exfalso; exact (hsupp i).mpr h2 |> fun h => by norm_num [h] at h1
        · have hneg : y = -x := by
            ext i; simp only [Pi.neg_apply]
            rcases hx01 i with h1 | h1 <;> rcases hy0m i with h2 | h2
            · simp [h1, h2]
            · exfalso; exact (hsupp i).mp h1 |> fun h => by norm_num [h] at h2
            · exfalso; exact (hsupp i).mpr h2 |> fun h => by norm_num [h] at h1
            · simp [h1, h2]
          by_cases hx0 : x = 0
          · rw [hneg, hx0, neg_zero]
          · exfalso; exact hno x (Finset.mem_coe.mp hx) hx0 (hneg ▸ Finset.mem_coe.mp hy)
        · have hneg : x = -y := by
            ext i; simp only [Pi.neg_apply]
            rcases hx0m i with h1 | h1 <;> rcases hy01 i with h2 | h2
            · simp [h1, h2]
            · exfalso; exact (hsupp i).mp h1 |> fun h => by norm_num [h] at h2
            · exfalso; exact (hsupp i).mpr h2 |> fun h => by norm_num [h] at h1
            · simp [h1, h2]
          by_cases hy0 : y = 0
          · rw [hneg, hy0, neg_zero]
          · exfalso; exact hno y (Finset.mem_coe.mp hy) hy0 (hneg ▸ Finset.mem_coe.mp hx)
        · ext i; rcases hx0m i with h1 | h1 <;> rcases hy0m i with h2 | h2 <;>
            simp [h1, h2] at hsupp ⊢
          · exfalso; exact (hsupp i).mp h1 |> fun h => by norm_num [h] at h2
          · exfalso; exact (hsupp i).mpr h2 |> fun h => by norm_num [h] at h1
      calc X.card = (X.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (d + 1) → Bool) := Finset.card_le_univ _
        _ = 2 ^ (d + 1) := by simp
    · by_cases hne : X.Nonempty
      · have hdim_lt : affineDim X < d + 1 :=
          lt_of_le_of_ne (by simpa using affineDim_le_finrank X) hfull
        have htop : vectorSpan ℝ (X : Set (Fin (d + 1) → ℝ)) ≠ ⊤ := by
          intro hEq
          have : affineDim X = d + 1 := by
            unfold affineDim; rw [hEq, finrank_top]; simp
          omega
        -- Pick a nonzero vector `c` orthogonal to `vectorSpan ℝ X`
        obtain ⟨f, hf0, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top (vectorSpan ℝ (X : Set (Fin (d + 1) → ℝ))) (lt_top_iff_ne_top.mpr htop)
        let c0 : Fin (d + 1) → ℝ := fun i => f (Pi.single i 1)
        have hf_eval : ∀ v : Fin (d + 1) → ℝ, f v = ∑ i, c0 i * v i := fun v => by
          have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        have hc0_ne : c0 ≠ 0 := by
          intro h0; apply hf0; apply LinearMap.ext; intro v; rw [hf_eval, h0]; simp
        obtain ⟨x0, hx0⟩ := hne
        let δ0 : ℝ := ∑ i, c0 i * x0 i
        have hconst0 : ∀ x ∈ X, ∑ i, c0 i * x i = δ0 := fun x hx => by
          have hmem : x - x0 ∈ vectorSpan ℝ (X : Set (Fin (d + 1) → ℝ)) :=
            vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hx0)
          have hker : f (x - x0) = 0 := hf_ker hmem
          rw [map_sub, hf_eval, hf_eval] at hker
          dsimp only [δ0]; linarith
        -- Normalize `(c0, δ0)` to `(c, δ)` with `δ ∈ {0, 1}`
        let c : Fin (d + 1) → ℝ := if δ0 = 0 then c0 else δ0⁻¹ • c0
        let δ : ℝ := if δ0 = 0 then 0 else 1
        have hc_ne : c ≠ 0 := by
          dsimp only [c]; split_ifs with hδ
          · exact hc0_ne
          · exact smul_ne_zero (inv_ne_zero hδ) hc0_ne
        have hconst : ∀ x ∈ X, ∑ i, c i * x i = δ := fun x hx => by
          dsimp only [c, δ]; split_ifs with hδ
          · rw [hconst0 x hx, hδ]
          · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hconst0 x hx]
            exact inv_mul_cancel₀ hδ
        by_cases hex : ∃ i : Fin (d + 1), c i ≠ 0 ∧ NoOppositePoints (X.image (forgetCoord i))
        · obtain ⟨i, hci, hno_i⟩ := hex
          have hXi : ∀ y ∈ X.image (forgetCoord i),
              (∀ j, y j = 0 ∨ y j = 1) ∨ (∀ j, y j = 0 ∨ y j = -1) := by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            rcases hX x hx with h01 | h0m
            · exact Or.inl fun j => h01 (i.succAbove j)
            · exact Or.inr fun j => h0m (i.succAbove j)
          have hinj : Set.InjOn (forgetCoord i) (X : Set (Fin (d + 1) → ℝ)) := by
            intro x hx y hy hxy
            have h1 := hconst x (Finset.mem_coe.mp hx)
            have h2 := hconst y (Finset.mem_coe.mp hy)
            rw [sum_fin_succAbove i] at h1 h2
            have hrest : ∑ j : Fin d, c (i.succAbove j) * x (i.succAbove j) =
                ∑ j : Fin d, c (i.succAbove j) * y (i.succAbove j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj := congrFun hxy j
              dsimp [forgetCoord] at hj; rw [hj]
            have hxi : x i = y i := mul_left_cancel₀ hci (by linarith)
            ext k
            by_cases hk : k = i
            · rw [hk, hxi]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              exact congrFun hxy j
          calc X.card = (X.image (forgetCoord i)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ 2 ^ affineDim (X.image (forgetCoord i)) := ih _ hXi hno_i
            _ ≤ 2 ^ affineDim X := Nat.pow_le_pow_right (by norm_num) (affineDim_map_le _ X)
        · -- No good coordinate: every nonzero `c i` must be `± 2 δ`!
          push Not at hex
          have hci_eq : ∀ i : Fin (d + 1), c i ≠ 0 → c i = 2 * δ ∨ c i = -(2 * δ) := by
            intro i hci
            have hnot := hex i hci
            unfold NoOppositePoints at hnot
            push Not at hnot
            obtain ⟨y, hy, hy0, hny⟩ := hnot
            obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hy
            obtain ⟨x', hx', hfx'⟩ := Finset.mem_image.mp hny
            have hsum_eq : ∑ j : Fin d, c (i.succAbove j) * x (i.succAbove j) +
                ∑ j : Fin d, c (i.succAbove j) * x' (i.succAbove j) = 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun j _ => ?_
              have h1 : x (i.succAbove j) = y j := congrFun hfx j
              have h2 : x' (i.succAbove j) = -y j := congrFun hfx' j
              rw [h1, h2]; ring
            have hx_ne : x ≠ 0 := by
              intro h0; apply hy0; rw [← hfx, h0]; rfl
            have hxx' : x' ≠ -x := fun heq => hno x hx hx_ne (heq ▸ hx')
            have hxi_ne : x' i ≠ -x i := by
              intro heq; apply hxx'; ext k
              by_cases hk : k = i
              · rw [hk]; simpa using heq
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
                have h1 : x (i.succAbove j) = y j := congrFun hfx j
                have h2 : x' (i.succAbove j) = -y j := congrFun hfx' j
                simp [h1, h2]
            -- Since `y ≠ 0`, `x` and `x'` have opposite signs outside `i`
            obtain ⟨j0, hj0⟩ : ∃ j0, y j0 ≠ 0 := Function.ne_iff.mp hy0
            have hx_j0 : x (i.succAbove j0) = y j0 := congrFun hfx j0
            have hx'_j0 : x' (i.succAbove j0) = -y j0 := congrFun hfx' j0
            have htot : c i * (x i + x' i) = 2 * δ := by
              have h1 := hconst x hx; have h2 := hconst x' hx'
              rw [sum_fin_succAbove i] at h1 h2; linarith
            rcases hX x hx with hx01 | hx0m <;> rcases hX x' hx' with hx'01 | hx'0m
            · exfalso
              rcases hx01 (i.succAbove j0) with h1 | h1 <;>
                rcases hx'01 (i.succAbove j0) with h2 | h2 <;> exact hj0 (by linarith)
            · rcases hx01 i with h1 | h1 <;> rcases hx'0m i with h2 | h2
              · exfalso; exact hxi_ne (by linarith)
              · right; rw [h1, h2] at htot; linarith
              · left; rw [h1, h2] at htot; linarith
              · exfalso; exact hxi_ne (by linarith)
            · rcases hx0m i with h1 | h1 <;> rcases hx'01 i with h2 | h2
              · exfalso; exact hxi_ne (by linarith)
              · left; rw [h1, h2] at htot; linarith
              · right; rw [h1, h2] at htot; linarith
              · exfalso; exact hxi_ne (by linarith)
            · exfalso
              rcases hx0m (i.succAbove j0) with h1 | h1 <;>
                rcases hx'0m (i.succAbove j0) with h2 | h2 <;> exact hj0 (by linarith)
          exfalso
          dsimp only [δ] at hci_eq hconst
          split_ifs at hci_eq hconst with hδ0
          · apply hc_ne; ext i; change c i = 0
            by_cases hci : c i = 0
            · exact hci
            · rcases hci_eq i hci with h1 | h1 <;> linarith
          · -- `δ = 1`: every `c i ∈ {0, 2, -2}` and every `x0 i ∈ {-1, 0, 1}` → `∑ c i * x0 i` is even!
            have hterm_even : ∀ i : Fin (d + 1), ∃ z : ℤ, c i * x0 i = (2 * z : ℤ) := fun i => by
              have hx0_int : ∃ u : ℤ, x0 i = (u : ℝ) := by
                rcases hX x0 hx0 with h01 | h0m
                · rcases h01 i with h | h
                  · exact ⟨0, by simp [h]⟩
                  · exact ⟨1, by simp [h]⟩
                · rcases h0m i with h | h
                  · exact ⟨0, by simp [h]⟩
                  · exact ⟨-1, by simp [h]⟩
              obtain ⟨u, hu⟩ := hx0_int
              by_cases hci : c i = 0
              · exact ⟨0, by simp [hci]⟩
              · rcases hci_eq i hci with h1 | h1
                · exact ⟨u, by rw [h1, hu]; push_cast; ring⟩
                · exact ⟨-u, by rw [h1, hu]; push_cast; ring⟩
            choose z hz using hterm_even
            have hsum_int : ((2 * ∑ i : Fin (d + 1), z i : ℤ) : ℝ) = 1 := by
              rw [← hconst x0 hx0]; push_cast; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi := hz i; push_cast at hi; exact hi.symm
            have h1_int : (2 * ∑ i : Fin (d + 1), z i : ℤ) = 1 := by exact_mod_cast hsum_int
            omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Kupavskii–Weltge (2022) Lemma 2: if `A` spans `E`, `B` has no opposite points, and every
`b ∈ B` takes scalar products in `{0, ε_b}` (`ε_b ∈ {±1}`) with `A`, then `|B| ≤ 2^(affineDim B)`. -/
theorem slice_dual_card_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : Finset E)
    (hA_span : Submodule.span ℝ (A : Set E) = ⊤)
    (hB_no : NoOppositePoints B)
    (hB_sign : ∀ b ∈ B, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε) :
    B.card ≤ 2 ^ affineDim B := by
  classical
  -- Extract a basis of `E` from `A`
  have htop : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (A : Set E) := hA_span.ge
  obtain ⟨s, hsA, hspan_s, hli⟩ := exists_linearIndependent ℝ (A : Set E)
  rw [hA_span] at hspan_s
  let _ : Fintype s := Set.Finite.fintype (A.finite_toSet.subset hsA)
  let d := Fintype.card s
  let e : Fin d ≃ s := (Fintype.equivFin s).symm
  let L : E →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun b i => ⟪(e i : E), b⟫
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext i; simp [inner_smul_right] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have horth : b ∈ (Submodule.span ℝ s)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, b⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro x hx
        have := congrFun hb (e.symm ⟨x, hx⟩)
        simpa [L] using this
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    rw [hspan_s, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact horth
  have hX : ∀ y ∈ B.image L, (∀ i, y i = 0 ∨ y i = 1) ∨ (∀ i, y i = 0 ∨ y i = -1) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ε, hε, hεb⟩ := hB_sign b hb
    rcases hε with rfl | rfl
    · exact Or.inl fun i => hεb (e i : E) (Finset.mem_coe.mp (hsA (e i).2))
    · exact Or.inr fun i => hεb (e i : E) (Finset.mem_coe.mp (hsA (e i).2))
  have hno : NoOppositePoints (B.image L) := by
    intro y hy hy0 hny
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hny
    have hb0 : b ≠ 0 := fun h0 => hy0 (by simp [h0])
    have hbb' : b' = -b := hL_inj (by rw [map_neg]; exact hb'eq)
    exact hB_no b hb hb0 (hbb' ▸ hb')
  calc B.card = (B.image L).card := (Finset.card_image_of_injective B hL_inj).symm
    _ ≤ 2 ^ affineDim (B.image L) := slice_card_le (B.image L) hX hno
    _ ≤ 2 ^ affineDim B := Nat.pow_le_pow_right (by norm_num) (affineDim_map_le L B)

/-- Corollary of `slice_dual_card_le` for subsets of an affine/linear subspace `V`. -/
lemma slice_dual_card_le_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : Finset E)
    (hA_span : Submodule.span ℝ (A : Set E) = ⊤)
    (hB_no : NoOppositePoints B)
    (hB_sign : ∀ b ∈ B, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε)
    {V : Submodule ℝ E} (hBV : ∀ b ∈ B, b ∈ V) :
    B.card ≤ 2 ^ Module.finrank ℝ V := by
  have hle : affineDim B ≤ Module.finrank ℝ V := by
    unfold affineDim
    refine Submodule.finrank_mono ?_
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact V.sub_mem (hBV x (Finset.mem_coe.mp hx)) (hBV y (Finset.mem_coe.mp hy))
  exact le_trans (slice_dual_card_le A B hA_span hB_no hB_sign) (Nat.pow_le_pow_right (by norm_num) hle)

/-! ## 3. Finite Galois closure (simultaneous inclusion-wise maximality) -/

/-- Dual cube of all vectors `x ∈ E` whose inner products with a spanning set `S` lie in `{0, 1}`. -/
lemma exists_binaryDualClosure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (S : Finset E)
    (hS : Submodule.span ℝ (S : Set E) = ⊤) :
    ∃ C : Finset E, ∀ x : E, x ∈ C ↔ ∀ y ∈ S, ⟪y, x⟫ = 0 ∨ ⟪y, x⟫ = 1 := by
  classical
  obtain ⟨s, hsS, hsp0, hli⟩ := exists_linearIndependent ℝ (S : Set E)
  have hsp : Submodule.span ℝ s = ⊤ := hsp0.trans hS
  have hsp_range : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → E)) := by
    simpa [Subtype.range_coe_subtype] using hsp.ge
  let b := Module.Basis.mk hli hsp_range
  let _ : Fintype s := Set.Finite.fintype (S.finite_toSet.subset hsS)
  let L : E →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x i => ⟪(i : E), x⟫
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext i; exact real_inner_smul_right _ _ _ }
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have hsub : x - y ∈ (Submodule.span ℝ s)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, x - y⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro z hz
        have hz' := congrFun hxy ⟨z, hz⟩
        rw [inner_sub_right, sub_eq_zero]; exact hz'
      · simp
      · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
      · intro r u _ hu; rw [inner_smul_left, hu, mul_zero]
    rw [hsp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (s → ℝ) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_pi]
  let toDual : E ≃ₗ[ℝ] (s → ℝ) :=
    LinearEquiv.ofBijective L ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  refine ⟨(Finset.univ.image (fun f : s → Bool => toDual.symm (fun i => if f i then (1 : ℝ) else 0))).filter
    (fun x => ∀ y ∈ S, ⟪y, x⟫ = 0 ∨ ⟪y, x⟫ = 1), fun x => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
  rw [Finset.mem_image]
  refine ⟨fun i : s => decide (⟪(i : E), x⟫ = 1), Finset.mem_univ _, ?_⟩
  apply toDual.injective
  rw [toDual.apply_symm_apply]
  ext i
  change (if decide (⟪(i : E), x⟫ = 1) = true then (1 : ℝ) else 0) = ⟪(i : E), x⟫
  rcases hx (i : E) (Finset.mem_coe.mp (hsS i.2)) with h0 | h1
  · simp [h0]
  · simp [h1]

noncomputable def binaryDualClosure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (S : Finset E)
    (hS : Submodule.span ℝ (S : Set E) = ⊤) : Finset E :=
  (exists_binaryDualClosure S hS).choose

lemma mem_binaryDualClosure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {S : Finset E}
    (hS : Submodule.span ℝ (S : Set E) = ⊤) (x : E) :
    x ∈ binaryDualClosure S hS ↔ ∀ y ∈ S, ⟪y, x⟫ = 0 ∨ ⟪y, x⟫ = 1 :=
  (exists_binaryDualClosure S hS).choose_spec x

/-- One-round Galois closure producing simultaneously inclusion-wise maximal spanning sets
`A_max ⊇ A` and `B_max ⊇ B` with `0 ∈ A_max`, `0 ∈ B_max`, and binary scalar products. -/
lemma exists_maximal_binary_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (A B : Finset E)
    (hA_span : Submodule.span ℝ (A : Set E) = ⊤)
    (hB_span : Submodule.span ℝ (B : Set E) = ⊤)
    (hbin : HasBinaryScalarProducts A B) :
    ∃ A' B' : Finset E,
      A ⊆ A' ∧ B ⊆ B' ∧ (0 : E) ∈ A' ∧ (0 : E) ∈ B' ∧
      Submodule.span ℝ (A' : Set E) = ⊤ ∧ Submodule.span ℝ (B' : Set E) = ⊤ ∧
      HasBinaryScalarProducts A' B' ∧
      (∀ a : E, (∀ b ∈ B', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → a ∈ A') ∧
      (∀ b : E, (∀ a ∈ A', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → b ∈ B') := by
  let A' := binaryDualClosure B hB_span
  have hAA' : A ⊆ A' := fun a ha => by
    rw [mem_binaryDualClosure]; intro b hb; rw [real_inner_comm]; exact hbin a ha b hb
  have hA'_span : Submodule.span ℝ (A' : Set E) = ⊤ :=
    top_unique (hA_span.symm.le.trans (Submodule.span_mono (Finset.coe_subset.mpr hAA')))
  let B' := binaryDualClosure A' hA'_span
  have hBB' : B ⊆ B' := fun b hb => by
    rw [mem_binaryDualClosure]; intro a ha
    rw [mem_binaryDualClosure] at ha; rw [real_inner_comm]; exact ha b hb
  have hB'_span : Submodule.span ℝ (B' : Set E) = ⊤ :=
    top_unique (hB_span.symm.le.trans (Submodule.span_mono (Finset.coe_subset.mpr hBB')))
  refine ⟨A', B', hAA', hBB', ?_, ?_, hA'_span, hB'_span, ?_, ?_, ?_⟩
  · rw [mem_binaryDualClosure]; intro b _; left; exact inner_zero_right _
  · rw [mem_binaryDualClosure]; intro a _; left; exact inner_zero_right _
  · intro a ha b hb; rw [mem_binaryDualClosure] at hb; exact hb a ha
  · intro a ha; rw [mem_binaryDualClosure]; intro b hb; rw [real_inner_comm]; exact ha b (hBB' hb)
  · intro b hb; rw [mem_binaryDualClosure]; exact hb

/-! ## 4. The Kupavskii–Weltge / Kupavskii–Tsarev hyperplane decomposition `KWSetup` -/

/-- The face-dimension score `φ(b) = max(dim {a ∈ A : ⟪a, b⟫ = 0}, dim {a ∈ A : ⟪a, b⟫ ≠ 0})`. -/
noncomputable def kwPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset E) (b : E) : ℕ :=
  max (affineDim (A.filter (fun a => ⟪a, b⟫ = 0))) (affineDim (A.filter (fun a => ⟪a, b⟫ ≠ 0)))

/-- The minor-face cardinality `ψ(b) = min(|{a ∈ A : ⟪a, b⟫ = 0}|, |{a ∈ A : ⟪a, b⟫ ≠ 0}|)`. -/
noncomputable def kwMinorCard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset E) (b : E) : ℕ :=
  min (A.filter (fun a => ⟪a, b⟫ = 0)).card (A.filter (fun a => ⟪a, b⟫ ≠ 0)).card

/-- Packaged Kupavskii–Weltge normalized decomposition of a maximal binary scalar product pair
`(A_orig, B_orig)` in `E` (`finrank E ≥ 1`) with lexicographically optimal hyperplane `bd`. -/
structure KWSetup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] where
  A : Finset E
  B : Finset E
  bd : E
  A0 : Finset E
  A1 : Finset E
  aStar : E
  A1' : Finset E
  hbd_mem : bd ∈ B
  hbd_ne : bd ≠ 0
  h0A0 : (0 : E) ∈ A0
  h0B : (0 : E) ∈ B
  hA_span : Submodule.span ℝ (A : Set E) = ⊤
  hB_span : Submodule.span ℝ (B : Set E) = ⊤
  hA0_def : A0 = A.filter (fun a => ⟪a, bd⟫ = 0)
  hA1_def : A1 = A.filter (fun a => ⟪a, bd⟫ = 1)
  hA_part : A = A0 ∪ A1
  hA_disj : Disjoint A0 A1
  haStar_mem : aStar ∈ A1
  hA1'_def : A1' = A1.image (fun a => a - aStar)
  hA0_ge_A1 : A1.card ≤ A0.card
  hA0_dim_of_eq : A0.card = A1.card → affineDim A0 ≤ affineDim A1
  hA0_bin : ∀ a ∈ A0, ∀ b ∈ B, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1
  hB_sign : ∀ b ∈ B, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε
  hA1'_sign : ∀ b ∈ B, ∃ γ : ℝ, (γ = 1 ∨ γ = -1) ∧ ∀ a ∈ A1', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = γ
  hB_no : NoOppositePoints B
  hpiB_no : NoOppositePoints (B.image ((Submodule.span ℝ ({bd} : Set E))ᗮ.starProjection))
  hB_max_sign : ∀ b : E, (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε) →
      b ∈ B ∨ -b ∈ B
  hA_max : ∀ a : E, (∀ b ∈ B, ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
      ((∀ x ∈ A, ⟪x, b⟫ = 0 ∨ ⟪x, b⟫ = 1) → ⟪a, b⟫ = v) ∧
      ((∀ x ∈ A, ⟪x, b⟫ = 0 ∨ ⟪x, b⟫ = -1) → ⟪a, b⟫ = -v)) → a ∈ A
  hbd_phi : ∀ b ∈ B, b ≠ 0 → kwPhi A b ≤ kwPhi A bd
  hbd_minor : ∀ b ∈ B, b ≠ 0 → kwPhi A b = kwPhi A bd → kwMinorCard A bd ≤ kwMinorCard A b

/-- Claim 1 of Kupavskii–Weltge (2022) from an already-maximal pair `(Am, Bm)`, preserving
exact cardinalities `S.A.card = Am.card` and `S.B.card = Bm.card`. -/
lemma kwSetup_of_maximal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (Am Bm : Finset E)
    (hd : 1 ≤ Module.finrank ℝ E)
    (h0Am : (0 : E) ∈ Am) (h0Bm : (0 : E) ∈ Bm)
    (hAm_sp : Submodule.span ℝ (Am : Set E) = ⊤)
    (hBm_sp : Submodule.span ℝ (Bm : Set E) = ⊤)
    (hbin_m : HasBinaryScalarProducts Am Bm)
    (hAm_max : ∀ a : E, (∀ b ∈ Bm, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → a ∈ Am)
    (hBm_max : ∀ b : E, (∀ a ∈ Am, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → b ∈ Bm) :
    ∃ S : KWSetup E, S.A.card = Am.card ∧ S.B.card = Bm.card := by
  classical
  -- Pick `b0 ∈ Bm \ {0}` maximizing `kwPhi Am b`, tie-breaking by minimizing `kwMinorCard Am b`
  have hBm_ne : (Bm.erase 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Bm : Set E) ⊆ {0} := fun x hx => by
      by_contra hx0
      have : x ∈ Bm.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hbot : Submodule.span ℝ (Bm : Set E) ≤ ⊥ :=
      (Submodule.span_mono hsub).trans (by simp)
    rw [hBm_sp] at hbot
    have : Module.finrank ℝ E = 0 := by
      have h1 : (⊤ : Submodule ℝ E) = ⊥ := le_antisymm hbot bot_le
      have h2 : Module.finrank ℝ (⊤ : Submodule ℝ E) = Module.finrank ℝ (⊥ : Submodule ℝ E) := by rw [h1]
      simpa using h2
    omega
  obtain ⟨b0, hb0_mem, hb0_max⟩ :=
    Finset.exists_max_image (Bm.erase 0) (fun b => kwPhi Am b) hBm_ne
  let bestPhi := (Bm.erase 0).filter (fun b => kwPhi Am b = kwPhi Am b0)
  have hbest_ne : bestPhi.Nonempty := ⟨b0, Finset.mem_filter.mpr ⟨hb0_mem, rfl⟩⟩
  obtain ⟨bd0, hbd0_mem, hbd0_min⟩ :=
    Finset.exists_min_image bestPhi (fun b => kwMinorCard Am b) hbest_ne
  have hbd0_erase : bd0 ∈ Bm.erase 0 := (Finset.mem_filter.mp hbd0_mem).1
  have hbd0_ne : bd0 ≠ 0 := (Finset.mem_erase.mp hbd0_erase).1
  have hbd0_B : bd0 ∈ Bm := (Finset.mem_erase.mp hbd0_erase).2
  have hbd0_phi_eq : kwPhi Am bd0 = kwPhi Am b0 := (Finset.mem_filter.mp hbd0_mem).2
  have hbd0_phi : ∀ b ∈ Bm, b ≠ 0 → kwPhi Am b ≤ kwPhi Am bd0 := fun b hb hb0 => by
    rw [hbd0_phi_eq]; exact hb0_max b (Finset.mem_erase.mpr ⟨hb0, hb⟩)
  have hbd0_minor : ∀ b ∈ Bm, b ≠ 0 → kwPhi Am b = kwPhi Am bd0 →
      kwMinorCard Am bd0 ≤ kwMinorCard Am b := fun b hb hb0 hpeq =>
    hbd0_min b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb0, hb⟩, hpeq.trans hbd0_phi_eq⟩)
  -- `Am` has elements with `⟪a, bd0⟫ = 1` (since `Am` spans `E` and `bd0 ≠ 0`)
  have hex_one : ∃ a ∈ Am, ⟪a, bd0⟫ = 1 := by
    by_contra hno1
    push Not at hno1
    have horth : bd0 ∈ (Submodule.span ℝ (Am : Set E))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, bd0⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro a ha
        rcases hbin_m a (Finset.mem_coe.mp ha) bd0 hbd0_B with h0 | h1
        · exact h0
        · exact absurd h1 (hno1 a (Finset.mem_coe.mp ha))
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    rw [hAm_sp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact hbd0_ne horth
  obtain ⟨a1_init, ha1_init_mem, ha1_init_ip⟩ := hex_one
  -- Step 1: ensure `|A0| ≥ |A1|`, and on a tie put the smaller-dimension face in `A0`
  let swap := (Am.filter (fun a => ⟪a, bd0⟫ = 0)).card < (Am.filter (fun a => ⟪a, bd0⟫ = 1)).card ∨
    ((Am.filter (fun a => ⟪a, bd0⟫ = 0)).card = (Am.filter (fun a => ⟪a, bd0⟫ = 1)).card ∧
      affineDim (Am.filter (fun a => ⟪a, bd0⟫ = 1)) < affineDim (Am.filter (fun a => ⟪a, bd0⟫ = 0)))
  let shift : E := if swap then a1_init else 0
  have hshift_mem : shift ∈ Am := by dsimp only [shift]; split_ifs <;> assumption
  let A : Finset E := Am.image (fun a => a - shift)
  let bd : E := if swap then -bd0 else bd0
  have hbd_ne : bd ≠ 0 := by dsimp only [bd]; split_ifs <;> [exact neg_ne_zero.mpr hbd0_ne; exact hbd0_ne]
  have h0A : (0 : E) ∈ A := Finset.mem_image.mpr ⟨shift, hshift_mem, sub_self shift⟩
  have hA_card : A.card = Am.card :=
    Finset.card_image_of_injective Am (fun x y hxy => sub_left_inj.mp hxy)
  have hA_span : Submodule.span ℝ (A : Set E) = ⊤ := by
    rw [← vectorSpan_eq_span_of_zero_mem h0A]
    have hdim : affineDim A = Module.finrank ℝ E := by
      dsimp only [A]; rw [affineDim_translate, affineDim_eq_finrank_span_of_zero_mem h0Am, hAm_sp, finrank_top]
    exact Submodule.eq_top_of_finrank_eq hdim
  -- Every `b ∈ Bm` takes values in `{0, 1}` or `{0, -1}` on `A`
  have hBm_on_A : ∀ b ∈ Bm, (∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) ∨
      (∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = -1) := fun b hb => by
    rcases hbin_m shift hshift_mem b hb with h0 | h1
    · left; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rw [inner_sub_left, h0, sub_zero]; exact hbin_m x hx b hb
    · right; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rw [inner_sub_left, h1]
      rcases hbin_m x hx b hb with hx0 | hx1
      · right; linarith
      · left; linarith
  -- Check `bd` on `A`: `⟪a, bd⟫ ∈ {0, 1}` for all `a ∈ A`
  have hbd_on_A : ∀ a ∈ A, ⟪a, bd⟫ = 0 ∨ ⟪a, bd⟫ = 1 := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    dsimp only [shift, bd]
    split_ifs with hsw
    · rw [inner_neg_right, inner_sub_left, ha1_init_ip]
      rcases hbin_m x hx bd0 hbd0_B with h0 | h1
      · right; linarith
      · left; linarith
    · rw [sub_zero]; exact hbin_m x hx bd0 hbd0_B
  let A0 := A.filter (fun a => ⟪a, bd⟫ = 0)
  let A1 := A.filter (fun a => ⟪a, bd⟫ = 1)
  have h0A0 : (0 : E) ∈ A0 := Finset.mem_filter.mpr ⟨h0A, inner_zero_left _⟩
  have hA_part : A = A0 ∪ A1 := by
    ext a; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha; rcases hbd_on_A a ha with h | h <;> [exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, h⟩]
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hA_disj : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by linarith
  have hA0_ge_A1_and_dim : A1.card ≤ A0.card ∧ (A0.card = A1.card → affineDim A0 ≤ affineDim A1) := by
    by_cases hsw : swap
    · have hsh : shift = a1_init := if_pos hsw
      have hbd' : bd = -bd0 := if_pos hsw
      have h0set : A0 = (Am.filter (fun a => ⟪a, bd0⟫ = 1)).image (fun a => a - a1_init) := by
        dsimp only [A0, A]; rw [hsh, hbd', Finset.filter_image]
        congr 1; ext x; simp only [Finset.mem_filter, inner_neg_right, inner_sub_left, ha1_init_ip]
        constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
      have h1set : A1 = (Am.filter (fun a => ⟪a, bd0⟫ = 0)).image (fun a => a - a1_init) := by
        dsimp only [A1, A]; rw [hsh, hbd', Finset.filter_image]
        congr 1; ext x; simp only [Finset.mem_filter, inner_neg_right, inner_sub_left, ha1_init_ip]
        constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
      have h0eq : A0.card = (Am.filter (fun a => ⟪a, bd0⟫ = 1)).card := by
        rw [h0set, Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)]
      have h1eq : A1.card = (Am.filter (fun a => ⟪a, bd0⟫ = 0)).card := by
        rw [h1set, Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)]
      rw [h0eq, h1eq, h0set, h1set, affineDim_translate, affineDim_translate]
      rcases hsw with hlt | ⟨heq, hdim⟩
      · exact ⟨hlt.le, fun h => by omega⟩
      · exact ⟨heq.le, fun _ => hdim.le⟩
    · have hsh : shift = 0 := if_neg hsw
      have hbd' : bd = bd0 := if_neg hsw
      have hAeq : A = Am := by dsimp only [A]; rw [hsh]; ext x; simp
      have h0set : A0 = Am.filter (fun a => ⟪a, bd0⟫ = 0) := by dsimp only [A0]; rw [hAeq, hbd']
      have h1set : A1 = Am.filter (fun a => ⟪a, bd0⟫ = 1) := by dsimp only [A1]; rw [hAeq, hbd']
      rw [h0set, h1set]
      dsimp only [swap] at hsw; push Not at hsw
      exact ⟨hsw.1, fun heq => hsw.2 heq⟩
  have hA0_ge_A1 : A1.card ≤ A0.card := hA0_ge_A1_and_dim.1
  have hA0_dim_of_eq : A0.card = A1.card → affineDim A0 ≤ affineDim A1 := hA0_ge_A1_and_dim.2
  -- `A1` is nonempty (since `A` spans `E` and `bd ≠ 0`)
  have hA1_ne : A1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have horth : bd ∈ (Submodule.span ℝ (A : Set E))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, bd⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro a ha
        rcases hbd_on_A a (Finset.mem_coe.mp ha) with h0 | h1
        · exact h0
        · exfalso; have : a ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    rw [hA_span, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact hbd_ne horth
  obtain ⟨aStar, haStar_mem⟩ := hA1_ne
  let A1' : Finset E := A1.image (fun a => a - aStar)
  have h0A1' : (0 : E) ∈ A1' := Finset.mem_image.mpr ⟨aStar, haStar_mem, sub_self aStar⟩
  -- Every `b ∈ Bm` has `⟪a, b⟫ ∈ {0, 1}` or `{0, -1}` on `A1'` too
  have hBm_on_A1' : ∀ b ∈ Bm, (∀ a ∈ A1', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) ∨
      (∀ a ∈ A1', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = -1) := fun b hb => by
    rcases hBm_on_A b hb with h01 | h0m
    · rcases h01 aStar (Finset.mem_filter.mp haStar_mem).1 with hs0 | hs1
      · left; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        rw [inner_sub_left, hs0, sub_zero]; exact h01 x (Finset.mem_filter.mp hx).1
      · right; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        rw [inner_sub_left, hs1]
        rcases h01 x (Finset.mem_filter.mp hx).1 with hx0 | hx1 <;> [right; left] <;> linarith
    · rcases h0m aStar (Finset.mem_filter.mp haStar_mem).1 with hs0 | hsm
      · right; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        rw [inner_sub_left, hs0, sub_zero]; exact h0m x (Finset.mem_filter.mp hx).1
      · left; intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        rw [inner_sub_left, hsm]
        rcases h0m x (Finset.mem_filter.mp hx).1 with hx0 | hxm <;> [right; left] <;> linarith
  -- Step 2 & 3: sign-flip each `b ∈ Bm` so that:
  --  (a) `⟪a, b'⟫ ∈ {0, 1}` for all `a ∈ A0`,
  --  (b) if `⟪a, b'⟫ = 0` for all `a ∈ A0`, then `⟪a, b'⟫ ∈ {0, 1}` for all `a ∈ A1'`,
  --  (c) for `bd0` itself, its image is `bd`!
  let flipSign : E → E := fun b =>
    if b = bd0 then bd
    else if ∃ a ∈ A0, ⟪a, b⟫ = -1 then -b
    else if (∀ a ∈ A0, ⟪a, b⟫ = 0) ∧ (∃ a ∈ A1', ⟪a, b⟫ = -1) then -b
    else b
  have hflip_pm : ∀ b : E, flipSign b = b ∨ flipSign b = -b := fun b => by
    by_cases h1 : b = bd0
    · subst h1; dsimp only [flipSign, bd]; rw [if_pos rfl]; by_cases hsw : swap <;> simp [hsw]
    · dsimp only [flipSign]; rw [if_neg h1]; split_ifs <;> simp
  have hBm_no : NoOppositePoints Bm := by
    intro b hb hb0 hnb
    have horth : b ∈ (Submodule.span ℝ (Am : Set E))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, b⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro a ha
        rcases hbin_m a (Finset.mem_coe.mp ha) b hb with h0 | h1
        · exact h0
        · exfalso
          rcases hbin_m a (Finset.mem_coe.mp ha) (-b) hnb with h0' | h1'
          · rw [inner_neg_right, h1] at h0'; norm_num at h0'
          · rw [inner_neg_right, h1] at h1'; norm_num at h1'
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    rw [hAm_sp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact hb0 horth
  have hflip_inj : Set.InjOn flipSign (Bm : Set E) := by
    intro x hx y hy hxy
    rcases hflip_pm x with hx' | hx' <;> rcases hflip_pm y with hy' | hy'
    · rw [hx', hy'] at hxy; exact hxy
    · rw [hx', hy'] at hxy
      by_cases hy0 : y = 0
      · rw [hxy, hy0, neg_zero]
      · exfalso; exact hBm_no y (Finset.mem_coe.mp hy) hy0 (hxy ▸ Finset.mem_coe.mp hx)
    · rw [hx', hy'] at hxy
      by_cases hx0 : x = 0
      · rw [← hxy, hx0, neg_zero]
      · exfalso; exact hBm_no x (Finset.mem_coe.mp hx) hx0 (hxy.symm ▸ Finset.mem_coe.mp hy)
    · rw [hx', hy'] at hxy; exact neg_inj.mp hxy
  let B : Finset E := Bm.image flipSign
  have hB_card : B.card = Bm.card := Finset.card_image_of_injOn hflip_inj
  have hB_no : NoOppositePoints B := by
    intro b hb hb0 hnb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hnb
    have hx0 : x ≠ 0 := by rintro rfl; rcases hflip_pm 0 with h | h <;> [exact hb0 h; exact hb0 (by simpa using h)]
    rcases hflip_pm x with hfx | hfx <;> rcases hflip_pm y with hfy | hfy
    · rw [hfx, hfy] at hy_eq; exact hBm_no x hx hx0 (hy_eq ▸ hy)
    · rw [hfx, hfy] at hy_eq
      have : y = x := neg_inj.mp hy_eq
      rw [this] at hfy; rw [hfx] at hfy; exact hx0 (by
        have h2 : (2 : ℝ) • x = 0 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.mpr hfy
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
    · rw [hfx, hfy] at hy_eq
      have : y = x := by rw [neg_neg] at hy_eq; exact hy_eq
      rw [this] at hfy; rw [hfx] at hfy; exact hx0 (by
        have h2 : (2 : ℝ) • x = 0 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.mpr hfy.symm
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
    · rw [hfx, hfy] at hy_eq
      have : y = -x := by rw [neg_neg] at hy_eq; exact neg_eq_iff_eq_neg.mp hy_eq
      exact hBm_no x hx hx0 (this ▸ hy)
  have hbd_mem : bd ∈ B := Finset.mem_image.mpr ⟨bd0, hbd0_B, by dsimp [flipSign]; rw [if_pos rfl]⟩
  have h0B : (0 : E) ∈ B := Finset.mem_image.mpr ⟨0, h0Bm, by
    rcases hflip_pm 0 with h | h <;> simpa using h⟩
  have hB_span : Submodule.span ℝ (B : Set E) = ⊤ := by
    have hle : Submodule.span ℝ (Bm : Set E) ≤ Submodule.span ℝ (B : Set E) := by
      rw [Submodule.span_le]
      intro x hx
      have hmem : flipSign x ∈ Submodule.span ℝ (B : Set E) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
      rcases hflip_pm x with h | h
      · exact h ▸ hmem
      · rw [h] at hmem; simpa using Submodule.neg_mem _ hmem
    exact top_unique (hBm_sp.symm.le.trans hle)
  -- Check `hA0_bin`, `hB_sign`, `hA1'_sign`
  have hB_sign : ∀ b ∈ B, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rcases hBm_on_A x hx with h01 | h0m <;> rcases hflip_pm x with hfx | hfx
    · exact ⟨1, Or.inl rfl, fun a ha => by rw [hfx]; exact h01 a ha⟩
    · exact ⟨-1, Or.inr rfl, fun a ha => by
        rw [hfx, inner_neg_right]; rcases h01 a ha with h | h <;> [left; right] <;> linarith⟩
    · exact ⟨-1, Or.inr rfl, fun a ha => by rw [hfx]; exact h0m a ha⟩
    · exact ⟨1, Or.inl rfl, fun a ha => by
        rw [hfx, inner_neg_right]; rcases h0m a ha with h | h <;> [left; right] <;> linarith⟩
  have hA1'_sign : ∀ b ∈ B, ∃ γ : ℝ, (γ = 1 ∨ γ = -1) ∧ ∀ a ∈ A1', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = γ := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rcases hBm_on_A1' x hx with h01 | h0m <;> rcases hflip_pm x with hfx | hfx
    · exact ⟨1, Or.inl rfl, fun a ha => by rw [hfx]; exact h01 a ha⟩
    · exact ⟨-1, Or.inr rfl, fun a ha => by
        rw [hfx, inner_neg_right]; rcases h01 a ha with h | h <;> [left; right] <;> linarith⟩
    · exact ⟨-1, Or.inr rfl, fun a ha => by rw [hfx]; exact h0m a ha⟩
    · exact ⟨1, Or.inl rfl, fun a ha => by
        rw [hfx, inner_neg_right]; rcases h0m a ha with h | h <;> [left; right] <;> linarith⟩
  have hA0_bin : ∀ a ∈ A0, ∀ b ∈ B, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1 := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    dsimp only [flipSign]
    split_ifs with hxbd hneg0 hneg1
    · left; exact (Finset.mem_filter.mp ha).2
    · rw [inner_neg_right]
      rcases hBm_on_A x hx with h01 | h0m
      · exfalso; obtain ⟨a', ha', ha'm⟩ := hneg0
        rcases h01 a' (Finset.mem_filter.mp ha').1 with h | h <;> linarith
      · rcases h0m a (Finset.mem_filter.mp ha).1 with h | h <;> [left; right] <;> linarith
    · left; rw [inner_neg_right, hneg1.1 a ha, neg_zero]
    · rcases hBm_on_A x hx with h01 | h0m
      · exact h01 a (Finset.mem_filter.mp ha).1
      · rcases h0m a (Finset.mem_filter.mp ha).1 with h | h
        · left; exact h
        · exfalso; exact hneg0 ⟨a, ha, h⟩
  have hA1'_bin_of_orth : ∀ b ∈ B, (∀ a ∈ A0, ⟪a, b⟫ = 0) →
      ∀ a ∈ A1', ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1 := by
    intro b hb horth a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    dsimp only [flipSign] at horth ⊢
    split_ifs at horth ⊢ with hxbd hneg0 hneg1
    · left
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      rw [inner_sub_left, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp haStar_mem).2, sub_self]
    · exfalso; obtain ⟨a', ha', ha'm⟩ := hneg0
      have := horth a' ha'; rw [inner_neg_right, ha'm] at this; norm_num at this
    · rw [inner_neg_right]
      rcases hBm_on_A1' x hx with h01 | h0m
      · exfalso; obtain ⟨a', ha', ha'm⟩ := hneg1.2
        rcases h01 a' ha' with h | h <;> linarith
      · rcases h0m a ha with h | h <;> [left; right] <;> linarith
    · rcases hBm_on_A1' x hx with h01 | h0m
      · exact h01 a ha
      · rcases h0m a ha with h | h
        · left; exact h
        · exfalso; exact hneg1 ⟨horth, a, ha, h⟩
  -- Check Claim 1 (iii): `π(B)` has no opposite points!
  let U : Submodule ℝ E := (Submodule.span ℝ ({bd} : Set E))ᗮ
  have hA0_U : ∀ a ∈ A0, a ∈ U := fun a ha => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (Finset.mem_filter.mp ha).2
  have hA1'_U : ∀ a ∈ A1', a ∈ U := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp haStar_mem).2, sub_self]
  have hU_span : Submodule.span ℝ ((A0 ∪ A1' : Finset E) : Set E) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact hA0_U x h
      · exact hA1'_U x h
    · intro u hu
      have hu_span : u ∈ Submodule.span ℝ (A : Set E) := hA_span.symm ▸ Submodule.mem_top
      -- Write `u` as a linear combination of `A0 ∪ A1`, then replace each `y ∈ A1` by `(y - aStar) + aStar`
      have hdecomp : Submodule.span ℝ (A : Set E) ≤
          Submodule.span ℝ ((A0 ∪ A1' : Finset E) : Set E) ⊔ Submodule.span ℝ ({aStar} : Set E) := by
        rw [Submodule.span_le]; intro x hx
        rw [hA_part] at hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx0 | hx1
        · exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hx0)))
        · have h1 : x - aStar ∈ Submodule.span ℝ ((A0 ∪ A1' : Finset E) : Set E) :=
            Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx1)))
          have h2 : aStar ∈ Submodule.span ℝ ({aStar} : Set E) := Submodule.subset_span (Set.mem_singleton _)
          have heq : x = (x - aStar) + aStar := by abel
          rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
      obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp (hdecomp hu_span)
      obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp hz
      rw [← hwz, ← hr_eq] at hu ⊢
      have hwU : w ∈ U := by
        have : Submodule.span ℝ ((A0 ∪ A1' : Finset E) : Set E) ≤ U := by
          rw [Submodule.span_le]; intro x hx
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h <;> [exact hA0_U x h; exact hA1'_U x h]
        exact this hw
      have hip_u : ⟪w + r • aStar, bd⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hu
      have hip_w : ⟪w, bd⟫ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hwU
      rw [inner_add_left, real_inner_smul_left, hip_w, (Finset.mem_filter.mp haStar_mem).2] at hip_u
      have hr0 : r = 0 := by linarith
      rw [hr0, zero_smul, add_zero]; exact hw
  have hpiB_no : NoOppositePoints (B.image U.starProjection) := by
    intro y hy hy0 hny
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hny
    have hip_neg : ∀ a ∈ U, ⟪a, b'⟫ = -⟪a, b⟫ := fun a ha => by
      have ha_fix : U.starProjection a = a := U.starProjection_eq_self_iff.mpr ha
      calc ⟪a, b'⟫ = ⟪U.starProjection a, b'⟫ := by rw [ha_fix]
        _ = ⟪a, U.starProjection b'⟫ := U.inner_starProjection_left_eq_right a b'
        _ = ⟪a, -U.starProjection b⟫ := by rw [hb'eq]
        _ = -⟪a, U.starProjection b⟫ := inner_neg_right _ _
        _ = -⟪U.starProjection a, b⟫ := by rw [U.inner_starProjection_left_eq_right]
        _ = -⟪a, b⟫ := by rw [ha_fix]
    by_cases hex0 : ∃ a ∈ A0, ⟪a, b⟫ ≠ 0
    · obtain ⟨a, ha, ha_ne⟩ := hex0
      have ha1 : ⟪a, b⟫ = 1 := (hA0_bin a ha b hb).resolve_left ha_ne
      have ha' := hip_neg a (hA0_U a ha)
      rcases hA0_bin a ha b' hb' with h | h <;> linarith
    · push Not at hex0
      have hex0' : ∀ a ∈ A0, ⟪a, b'⟫ = 0 := fun a ha => by rw [hip_neg a (hA0_U a ha), hex0 a ha, neg_zero]
      -- Since `U.starProjection b ≠ 0` and `A0 ∪ A1'` spans `U`, some `a ∈ A1'` has `⟪a, b⟫ ≠ 0`
      have hex1 : ∃ a ∈ A1', ⟪a, b⟫ ≠ 0 := by
        by_contra hall0; push Not at hall0
        have horth : U.starProjection b ∈ Uᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [← hU_span] at hu
          refine Submodule.span_induction (p := fun u _ => ⟪u, U.starProjection b⟫ = 0) ?_ ?_ ?_ ?_ hu
          · intro x hx
            rw [← U.inner_starProjection_left_eq_right]
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx0 | hx1
            · rw [U.starProjection_eq_self_iff.mpr (hA0_U x hx0)]; exact hex0 x hx0
            · rw [U.starProjection_eq_self_iff.mpr (hA1'_U x hx1)]; exact hall0 x hx1
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
        have hmemU : U.starProjection b ∈ U := Submodule.starProjection_apply_mem U b
        have h0 : ⟪U.starProjection b, U.starProjection b⟫ = 0 := horth _ hmemU
        exact hy0 (inner_self_eq_zero.mp h0)
      obtain ⟨a, ha, ha_ne⟩ := hex1
      have ha1 : ⟪a, b⟫ = 1 := (hA1'_bin_of_orth b hb hex0 a ha).resolve_left ha_ne
      have ha' := hip_neg a (hA1'_U a ha)
      rcases hA1'_bin_of_orth b' hb' hex0' a ha with h | h <;> linarith
  -- Sign-maximality of `B`
  have hB_max_sign : ∀ b : E, (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε) →
      b ∈ B ∨ -b ∈ B := by
    rintro b ⟨ε, hε, hεb⟩
    have h0_mem : (0 : E) - shift ∈ A := Finset.mem_image_of_mem _ h0Am
    have hmem_pm : b ∈ Bm ∨ -b ∈ Bm := by
      rcases hεb (-shift) (by simpa using h0_mem) with hsh0 | hshe
      · rw [inner_neg_left, neg_eq_zero] at hsh0
        rcases hε with rfl | rfl
        · left; refine hBm_max b fun x hx => ?_
          have := hεb (x - shift) (Finset.mem_image_of_mem _ hx)
          rwa [inner_sub_left, hsh0, sub_zero] at this
        · right; refine hBm_max (-b) fun x hx => ?_
          have := hεb (x - shift) (Finset.mem_image_of_mem _ hx)
          rw [inner_sub_left, hsh0, sub_zero] at this
          rw [inner_neg_right]; rcases this with h | h <;> [left; right] <;> linarith
      · rw [inner_neg_left] at hshe
        rcases hε with rfl | rfl
        · right; refine hBm_max (-b) fun x hx => ?_
          have := hεb (x - shift) (Finset.mem_image_of_mem _ hx)
          rw [inner_sub_left] at this; rw [inner_neg_right]
          rcases this with h | h <;> [right; left] <;> linarith
        · left; refine hBm_max b fun x hx => ?_
          have := hεb (x - shift) (Finset.mem_image_of_mem _ hx)
          rw [inner_sub_left] at this
          rcases this with h | h <;> [right; left] <;> linarith
    rcases hmem_pm with hbBm | hnbBm
    · rcases hflip_pm b with h | h
      · left; exact h ▸ Finset.mem_image_of_mem _ hbBm
      · right; exact h ▸ Finset.mem_image_of_mem _ hbBm
    · rcases hflip_pm (-b) with h | h
      · right; exact h ▸ Finset.mem_image_of_mem _ hnbBm
      · left; rw [neg_neg] at h; exact h ▸ Finset.mem_image_of_mem _ hnbBm
  -- Maximality of `A` wrt `B`
  have hA_max : ∀ a : E, (∀ b ∈ B, ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
      ((∀ x ∈ A, ⟪x, b⟫ = 0 ∨ ⟪x, b⟫ = 1) → ⟪a, b⟫ = v) ∧
      ((∀ x ∈ A, ⟪x, b⟫ = 0 ∨ ⟪x, b⟫ = -1) → ⟪a, b⟫ = -v)) → a ∈ A := by
    intro a ha
    have hmem_Am : a + shift ∈ Am := by
      refine hAm_max (a + shift) fun y hy => ?_
      have hfy_B : flipSign y ∈ B := Finset.mem_image_of_mem _ hy
      obtain ⟨v, hv, hv1, hvm⟩ := ha (flipSign y) hfy_B
      rcases hbin_m shift hshift_mem y hy with hsh0 | hsh1
      · have h01 : ∀ x ∈ A, ⟪x, y⟫ = 0 ∨ ⟪x, y⟫ = 1 := fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          rw [inner_sub_left, hsh0, sub_zero]; exact hbin_m z hz y hy
        rw [inner_add_left, hsh0, add_zero]
        rcases hflip_pm y with hfy | hfy
        · have ha_eq := hv1 (fun x hx => by rw [hfy]; exact h01 x hx)
          rw [hfy] at ha_eq; rw [ha_eq]; exact hv
        · have ha_eq := hvm (fun x hx => by
            rw [hfy, inner_neg_right]; rcases h01 x hx with h | h <;> [left; right] <;> linarith)
          rw [hfy, inner_neg_right] at ha_eq; rw [show ⟪a, y⟫ = v by linarith]; exact hv
      · have h0m : ∀ x ∈ A, ⟪x, y⟫ = 0 ∨ ⟪x, y⟫ = -1 := fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          rw [inner_sub_left, hsh1]
          rcases hbin_m z hz y hy with h | h <;> [right; left] <;> linarith
        rw [inner_add_left, hsh1]
        rcases hflip_pm y with hfy | hfy
        · have ha_eq := hvm (fun x hx => by rw [hfy]; exact h0m x hx)
          rw [hfy] at ha_eq; rw [ha_eq]
          rcases hv with rfl | rfl <;> [right; left] <;> norm_num
        · have ha_eq := hv1 (fun x hx => by
            rw [hfy, inner_neg_right]; rcases h0m x hx with h | h <;> [left; right] <;> linarith)
          rw [hfy, inner_neg_right] at ha_eq; rw [show ⟪a, y⟫ = -v by linarith]
          rcases hv with rfl | rfl <;> [right; left] <;> norm_num
    exact Finset.mem_image.mpr ⟨a + shift, hmem_Am, by abel⟩
  -- Transfer `kwPhi` and `kwMinorCard` optimality from `(Am, Bm, bd0)` to `(A, B, bd)`!
  have hphi_eq : ∀ b ∈ Bm, kwPhi A (flipSign b) = kwPhi Am b ∧
      kwMinorCard A (flipSign b) = kwMinorCard Am b := by
    intro b hb
    have hsign_eq : ∀ (x : E), (⟪x, flipSign b⟫ = 0) ↔ (⟪x, b⟫ = 0) := fun x => by
      rcases hflip_pm b with h | h <;> simp [h]
    have hshift_val := hbin_m shift hshift_mem b hb
    -- Filter partition of `A = Am - shift` by `⟪·, b⟫ = 0` vs `≠ 0` is identical (or swapped) to `Am`
    have h01_Am : ∀ z ∈ Am, (⟪z, b⟫ ≠ 0) ↔ (⟪z, b⟫ = 1) := fun z hz => by
      rcases hbin_m z hz b hb with h0 | h1
      · simp [h0]
      · simp [h1]
    rcases hshift_val with hsh0 | hsh1
    · have hf0 : A.filter (fun x => ⟪x, flipSign b⟫ = 0) =
          (Am.filter (fun z => ⟪z, b⟫ = 0)).image (fun z => z - shift) := by
        ext x; simp only [A, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hx0⟩
          rw [hsign_eq, inner_sub_left, hsh0, sub_zero] at hx0
          exact ⟨z, ⟨hz, hx0⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rw [hsign_eq, inner_sub_left, hsh0, sub_zero]; exact hz0
      have hf1 : A.filter (fun x => ⟪x, flipSign b⟫ ≠ 0) =
          (Am.filter (fun z => ⟪z, b⟫ ≠ 0)).image (fun z => z - shift) := by
        ext x; simp only [A, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hx1⟩
          rw [ne_eq, hsign_eq, inner_sub_left, hsh0, sub_zero] at hx1
          exact ⟨z, ⟨hz, hx1⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rw [ne_eq, hsign_eq, inner_sub_left, hsh0, sub_zero]; exact hz1
      unfold kwPhi kwMinorCard
      rw [hf0, hf1, affineDim_translate, affineDim_translate,
          Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h),
          Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)]
      exact ⟨rfl, rfl⟩
    · have hf0 : A.filter (fun x => ⟪x, flipSign b⟫ = 0) =
          (Am.filter (fun z => ⟪z, b⟫ ≠ 0)).image (fun z => z - shift) := by
        ext x; simp only [A, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hx0⟩
          rw [hsign_eq, inner_sub_left, hsh1, sub_eq_zero] at hx0
          exact ⟨z, ⟨hz, by rw [hx0]; norm_num⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rw [hsign_eq, inner_sub_left, hsh1, (h01_Am z hz).mp hz1, sub_self]
      have hf1 : A.filter (fun x => ⟪x, flipSign b⟫ ≠ 0) =
          (Am.filter (fun z => ⟪z, b⟫ = 0)).image (fun z => z - shift) := by
        ext x; simp only [A, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hx1⟩
          rw [ne_eq, hsign_eq, inner_sub_left, hsh1, sub_eq_zero] at hx1
          exact ⟨z, ⟨hz, (hbin_m z hz b hb).resolve_right hx1⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rw [ne_eq, hsign_eq, inner_sub_left, hsh1, hz0]; norm_num
      unfold kwPhi kwMinorCard
      rw [hf0, hf1, affineDim_translate, affineDim_translate,
          Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h),
          Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h),
          max_comm, min_comm]
      exact ⟨rfl, rfl⟩
  have hflip_bd0 : flipSign bd0 = bd := by dsimp [flipSign]; rw [if_pos rfl]
  refine ⟨⟨A, B, bd, A0, A1, aStar, A1', hbd_mem, hbd_ne, h0A0, h0B, hA_span, hB_span,
    rfl, rfl, hA_part, hA_disj, haStar_mem, rfl, hA0_ge_A1, hA0_dim_of_eq, hA0_bin, hB_sign, hA1'_sign,
    hB_no, hpiB_no, hB_max_sign, hA_max, ?_, ?_⟩, hA_card, hB_card⟩
  · intro b hb hb0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hx0 : x ≠ 0 := by
      rintro rfl; rcases hflip_pm 0 with h | h <;> [exact hb0 h; exact hb0 (by simpa using h)]
    rw [(hphi_eq x hx).1, ← hflip_bd0, (hphi_eq bd0 hbd0_B).1]
    exact hbd0_phi x hx hx0
  · intro b hb hb0 hpeq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hx0 : x ≠ 0 := by
      rintro rfl; rcases hflip_pm 0 with h | h <;> [exact hb0 h; exact hb0 (by simpa using h)]
    rw [(hphi_eq x hx).1, ← hflip_bd0, (hphi_eq bd0 hbd0_B).1] at hpeq
    rw [(hphi_eq x hx).2, ← hflip_bd0, (hphi_eq bd0 hbd0_B).2]
    exact hbd0_minor x hx hx0 hpeq

/-- Claim 1 of Kupavskii–Weltge (2022) from any spanning binary-scalar-product pair. -/
lemma exists_kwSetup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (A0_in B0_in : Finset E)
    (hd : 1 ≤ Module.finrank ℝ E)
    (hA_sp : Submodule.span ℝ (A0_in : Set E) = ⊤)
    (hB_sp : Submodule.span ℝ (B0_in : Set E) = ⊤)
    (hbin : HasBinaryScalarProducts A0_in B0_in) :
    ∃ S : KWSetup E, A0_in.card ≤ S.A.card ∧ B0_in.card ≤ S.B.card := by
  obtain ⟨Am, Bm, hAAm, hBBm, h0Am, h0Bm, hAm_sp, hBm_sp, hbin_m, hAm_max, hBm_max⟩ :=
    exists_maximal_binary_pair A0_in B0_in hA_sp hB_sp hbin
  obtain ⟨S, hA, hB⟩ := kwSetup_of_maximal Am Bm hd h0Am h0Bm hAm_sp hBm_sp hbin_m hAm_max hBm_max
  exact ⟨S, hA ▸ Finset.card_le_card hAAm, hB ▸ Finset.card_le_card hBBm⟩

/-! ## 5. Claims 2, 3, 4, 5 and fundamental inequalities on `KWSetup` -/

namespace KWSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]

/-- Hyperplane `U = (ℝ · bd)ᗮ`. -/
noncomputable def U (S : KWSetup E) : Submodule ℝ E :=
  (Submodule.span ℝ ({S.bd} : Set E))ᗮ

/-- Orthogonal projection `π : E → U ⊆ E`. -/
noncomputable def pi (S : KWSetup E) : E →L[ℝ] E :=
  S.U.starProjection

/-- Subspace `U₀ = span(A₀) ⊆ U`. -/
noncomputable def U0 (S : KWSetup E) : Submodule ℝ E :=
  Submodule.span ℝ (S.A0 : Set E)

/-- Orthogonal projection `τ : E → U₀ ⊆ E`. -/
noncomputable def tau (S : KWSetup E) : E →L[ℝ] E :=
  S.U0.starProjection

lemma A0_sub_A (S : KWSetup E) : S.A0 ⊆ S.A := by rw [S.hA0_def]; exact Finset.filter_subset _ _
lemma A1_sub_A (S : KWSetup E) : S.A1 ⊆ S.A := by rw [S.hA1_def]; exact Finset.filter_subset _ _
lemma A0_ip (S : KWSetup E) {a : E} (ha : a ∈ S.A0) : ⟪a, S.bd⟫ = 0 := by
  rw [S.hA0_def] at ha; exact (Finset.mem_filter.mp ha).2
lemma A1_ip (S : KWSetup E) {a : E} (ha : a ∈ S.A1) : ⟪a, S.bd⟫ = 1 := by
  rw [S.hA1_def] at ha; exact (Finset.mem_filter.mp ha).2
lemma A0_mem_U (S : KWSetup E) {a : E} (ha : a ∈ S.A0) : a ∈ S.U :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (S.A0_ip ha)
lemma A1'_mem_U (S : KWSetup E) {a : E} (ha : a ∈ S.A1') : a ∈ S.U := by
  rw [S.hA1'_def] at ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  rw [U, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      S.A1_ip hy, S.A1_ip S.haStar_mem, sub_self]
lemma U0_le_U (S : KWSetup E) : S.U0 ≤ S.U := by
  rw [U0, Submodule.span_le]; intro a ha; exact S.A0_mem_U (Finset.mem_coe.mp ha)
lemma finrank_U (S : KWSetup E) : Module.finrank ℝ S.U + 1 = Module.finrank ℝ E := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({S.bd} : Set E))
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({S.bd} : Set E)) = 1 :=
    finrank_span_singleton S.hbd_ne
  unfold U; omega
lemma finrank_U0_eq (S : KWSetup E) : Module.finrank ℝ S.U0 = affineDim S.A0 :=
  (affineDim_eq_finrank_span_of_zero_mem S.h0A0).symm
lemma finrank_U0_le (S : KWSetup E) : Module.finrank ℝ S.U0 ≤ Module.finrank ℝ E - 1 := by
  have h1 := Submodule.finrank_mono S.U0_le_U
  have h2 := S.finrank_U; omega
lemma kwPhi_bd (S : KWSetup E) : kwPhi S.A S.bd = max (affineDim S.A0) (affineDim S.A1) := by
  unfold kwPhi; rw [← S.hA0_def]
  have h1 : S.A.filter (fun a => ⟪a, S.bd⟫ ≠ 0) = S.A1 := by
    ext a; rw [S.hA1_def]; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hne⟩
      rw [S.hA_part] at ha
      rcases Finset.mem_union.mp ha with h0 | h1
      · exact absurd (S.A0_ip h0) hne
      · exact ⟨S.A1_sub_A h1, S.A1_ip h1⟩
    · rintro ⟨ha, h1⟩; exact ⟨ha, by linarith⟩
  rw [h1]

lemma pi_eq_iff (S : KWSetup E) (x y : E) :
    S.pi x = S.pi y ↔ ∃ t : ℝ, y = x + t • S.bd := by
  unfold pi U
  have hsub : S.U.starProjection x = S.U.starProjection y ↔ y - x ∈ (S.U)ᗮ := by
    rw [← sub_eq_zero, ← map_sub, starProjection_eq_zero_iff_orth]
    constructor <;> intro h
    · simpa using (S.U)ᗮ.neg_mem h
    · simpa using (S.U)ᗮ.neg_mem h
  change S.U.starProjection x = S.U.starProjection y ↔ _
  rw [hsub]
  have horth : (S.U)ᗮ = Submodule.span ℝ ({S.bd} : Set E) := by
    unfold U; exact Submodule.orthogonal_orthogonal _
  rw [horth, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; abel⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by abel⟩

lemma inner_pi_of_mem_U (S : KWSetup E) {a : E} (ha : a ∈ S.U) (b : E) :
    ⟪a, S.pi b⟫ = ⟪a, b⟫ := by
  unfold pi
  rw [← S.U.inner_starProjection_left_eq_right, S.U.starProjection_eq_self_iff.mpr ha]

lemma inner_tau_pi_of_mem_A0 (S : KWSetup E) {a : E} (ha : a ∈ S.A0) (b : E) :
    ⟪a, S.tau (S.pi b)⟫ = ⟪a, b⟫ := by
  have ha0 : a ∈ S.U0 := Submodule.subset_span (Finset.mem_coe.mpr ha)
  unfold tau
  rw [← S.U0.inner_starProjection_left_eq_right, S.U0.starProjection_eq_self_iff.mpr ha0,
      S.inner_pi_of_mem_U (S.A0_mem_U ha)]

lemma U_span_A0_A1' (S : KWSetup E) :
    Submodule.span ℝ ((S.A0 ∪ S.A1' : Finset E) : Set E) = S.U := by
  apply le_antisymm
  · rw [Submodule.span_le]; intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
    · exact S.A0_mem_U h
    · exact S.A1'_mem_U h
  · intro u hu
    have hdecomp : Submodule.span ℝ (S.A : Set E) ≤
        Submodule.span ℝ ((S.A0 ∪ S.A1' : Finset E) : Set E) ⊔ Submodule.span ℝ ({S.aStar} : Set E) := by
      rw [Submodule.span_le]; intro x hx; rw [S.hA_part] at hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h0 | h1
      · exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ h0)))
      · have hmem1 : x - S.aStar ∈ S.A1' := by rw [S.hA1'_def]; exact Finset.mem_image_of_mem _ h1
        have h1' : x - S.aStar ∈ Submodule.span ℝ ((S.A0 ∪ S.A1' : Finset E) : Set E) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ hmem1))
        have h2' : S.aStar ∈ Submodule.span ℝ ({S.aStar} : Set E) := Submodule.subset_span (Set.mem_singleton _)
        have heq : x = (x - S.aStar) + S.aStar := by abel
        rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left h1') (Submodule.mem_sup_right h2')
    have hu_span : u ∈ Submodule.span ℝ (S.A : Set E) := S.hA_span.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp (hdecomp hu_span)
    obtain ⟨r, hr_eq⟩ := Submodule.mem_span_singleton.mp hz
    rw [← hwz, ← hr_eq] at hu ⊢
    have hwU : w ∈ S.U := by
      have : Submodule.span ℝ ((S.A0 ∪ S.A1' : Finset E) : Set E) ≤ S.U := by
        rw [Submodule.span_le]; intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h <;> [exact S.A0_mem_U h; exact S.A1'_mem_U h]
      exact this hw
    have h1 : ⟪w + r • S.aStar, S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
    have h2 : ⟪w, S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwU
    rw [inner_add_left, real_inner_smul_left, h2, S.A1_ip S.haStar_mem] at h1
    have hr0 : r = 0 := by linarith
    rw [hr0, zero_smul, add_zero]; exact hw

/-- Claim 2 of Kupavskii–Weltge: every fiber of `π` in `B` has cardinality at most `2`. -/
lemma card_pi_fiber_le_two (S : KWSetup E) (y : E) :
    (S.B.filter (fun b => S.pi b = y)).card ≤ 2 := by
  let F := S.B.filter (fun b => S.pi b = y)
  have hno : NoOppositePoints F := fun x hx hx0 hnx =>
    S.hB_no x (Finset.mem_filter.mp hx).1 hx0 (Finset.mem_filter.mp hnx).1
  have hsign : ∀ b ∈ F, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ S.A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = ε :=
    fun b hb => S.hB_sign b (Finset.mem_filter.mp hb).1
  have hdim : affineDim F ≤ 1 := by
    unfold affineDim
    have hle : vectorSpan ℝ (F : Set E) ≤ Submodule.span ℝ ({S.bd} : Set E) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, z, hz, rfl⟩
      have hpx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hpz := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      obtain ⟨t, ht⟩ := (S.pi_eq_iff z x).mp (hpz.trans hpx.symm)
      change x - z ∈ _
      have heq : x - z = t • S.bd := by rw [ht]; abel
      rw [heq]; exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one S.bd)
  calc F.card ≤ 2 ^ affineDim F := slice_dual_card_le S.A F S.hA_span hno hsign
    _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hdim
    _ = 2 := by norm_num

/-- `B_*`: elements of `B` with a unique preimage under `π`. -/
noncomputable def Bstar (S : KWSetup E) : Finset E :=
  S.B.filter (fun b => (S.B.filter (fun b' => S.pi b' = S.pi b)).card = 1)

lemma card_B_eq_two_pi_sub_Bstar (S : KWSetup E) :
    S.B.card + S.Bstar.card = 2 * (S.B.image S.pi).card := by
  have h1 : S.B.card = ∑ y ∈ S.B.image S.pi, (S.B.filter (fun b => S.pi b = y)).card := by
    rw [Finset.card_eq_sum_card_image S.pi S.B]
  have h2 : S.Bstar.card =
      ∑ y ∈ S.B.image S.pi, (if (S.B.filter (fun b => S.pi b = y)).card = 1 then 1 else 0) := by
    rw [Finset.card_eq_sum_card_image S.pi S.Bstar]
    have hsub : S.Bstar.image S.pi ⊆ S.B.image S.pi :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have hc1 : (S.B.filter (fun b' => S.pi b' = S.pi b)).card = 1 := (Finset.mem_filter.mp hb).2
      rw [if_pos hc1]
      have hfeq : S.Bstar.filter (fun b' => S.pi b' = S.pi b) = {b} := by
        ext x; simp only [Bstar, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hxB, _⟩, hxpi⟩
          have hmem : x ∈ S.B.filter (fun b' => S.pi b' = S.pi b) := Finset.mem_filter.mpr ⟨hxB, hxpi⟩
          have hbmem : b ∈ S.B.filter (fun b' => S.pi b' = S.pi b) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, rfl⟩
          exact Finset.card_le_one.mp hc1.le x hmem b hbmem
        · rintro rfl; exact ⟨Finset.mem_filter.mp hb, rfl⟩
      rw [hfeq, Finset.card_singleton]
    · intro y hy hnot
      rw [if_neg]
      intro hc1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
      have hb_mem : b ∈ S.B.filter (fun b' => S.pi b' = y) := hb ▸ Finset.mem_singleton_self b
      have hbB : b ∈ S.B := (Finset.mem_filter.mp hb_mem).1
      have hby : S.pi b = y := (Finset.mem_filter.mp hb_mem).2
      have hb_star : b ∈ S.Bstar := Finset.mem_filter.mpr ⟨hbB, by rw [hby]; exact hc1⟩
      exact hnot (Finset.mem_image.mpr ⟨b, hb_star, hby⟩)
  rw [h1, h2, ← Finset.sum_add_distrib, show 2 * (S.B.image S.pi).card =
      ∑ _y ∈ S.B.image S.pi, 2 by simp [mul_comm]]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hpos : 1 ≤ (S.B.filter (fun b' => S.pi b' = S.pi b)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  have hle2 := S.card_pi_fiber_le_two (S.pi b)
  split_ifs with h <;> omega

/-- Exact Kupavskii–Tsarev identity (eq. (12)) and Kupavskii–Weltge Inequality 0. -/
lemma card_mul_identity (S : KWSetup E) :
    S.A.card * S.B.card + (S.A0.card - S.A1.card) * S.Bstar.card =
      2 * S.A0.card * (S.B.image S.pi).card + S.A1.card * (S.B \ S.Bstar).card := by
  have hA : S.A.card = S.A0.card + S.A1.card := by
    rw [S.hA_part, Finset.card_union_of_disjoint S.hA_disj]
  have hB : S.B.card = S.Bstar.card + (S.B \ S.Bstar).card := by
    have hsub : S.Bstar ⊆ S.B := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
  have h2 := S.card_B_eq_two_pi_sub_Bstar
  have hge := S.hA0_ge_A1
  zify [hge] at *
  nlinarith

lemma card_mul_le_ineq0 (S : KWSetup E) :
    S.A.card * S.B.card ≤ 2 * S.A0.card * (S.B.image S.pi).card + S.A1.card * (S.B \ S.Bstar).card := by
  have := S.card_mul_identity; omega

/-- Per-fiber version of Claim 3 of Kupavskii–Weltge: every fiber of `τ` in `π(B)` has
cardinality at most `2^(d - 1 - dim U₀)`. -/
lemma card_tau_fiber_le (S : KWSetup E) (z : E) :
    ((S.B.image S.pi).filter (fun w => S.tau w = z)).card ≤
      2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0) := by
  by_cases hz : z ∈ (S.B.image S.pi).image S.tau
  swap
  · have hemp : (S.B.image S.pi).filter (fun w => S.tau w = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw heq
      exact hz (Finset.mem_image.mpr ⟨w, hw, heq⟩)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hv
  let F := (S.B.image S.pi).filter (fun w => S.tau w = S.tau (S.pi b0))
  -- Orthogonal complement `W = U ∩ U₀ᗮ` inside `U`
  let W : Submodule ℝ E := S.U ⊓ (S.U0)ᗮ
  have hdimW : Module.finrank ℝ W = Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0 := by
    have hsup : S.U0 ⊔ W = S.U := by
      apply le_antisymm (sup_le S.U0_le_U inf_le_left)
      intro u hu
      have hdecomp : u = S.U0.starProjection u + (u - S.U0.starProjection u) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ u) ⟨S.U.sub_mem hu (S.U0_le_U (Submodule.starProjection_apply_mem _ u)), ?_⟩
      show u - S.U0.starProjection u ∈ (S.U0)ᗮ
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [inner_sub_right, ← S.U0.inner_starProjection_left_eq_right, S.U0.starProjection_eq_self_iff.mpr hx, sub_self]
    have hinf : S.U0 ⊓ W = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hx0, _, hx_orth⟩
      exact inner_self_eq_zero.mp (hx_orth x hx0)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S.U0 W
    rw [hsup, hinf, finrank_bot, add_zero] at hadd
    have hU := S.finrank_U
    omega
  have hF_sub : ∀ w ∈ F, w - S.pi b0 ∈ W := fun w hw => by
    obtain ⟨hw_pi, hw_tau⟩ := Finset.mem_filter.mp hw
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw_pi
    refine ⟨S.U.sub_mem (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _), ?_⟩
    show S.pi b - S.pi b0 ∈ (S.U0)ᗮ
    rw [Submodule.mem_orthogonal]; intro x hx
    rw [inner_sub_right, ← S.U0.starProjection_eq_self_iff.mpr hx,
        S.U0.inner_starProjection_left_eq_right, S.U0.inner_starProjection_left_eq_right]
    change ⟪x, S.tau (S.pi b)⟫ - ⟪x, S.tau (S.pi b0)⟫ = 0
    rw [hw_tau, sub_self]
  let PiSub : Submodule ℝ E := Submodule.span ℝ ({S.pi b0} : Set E) ⊔ W
  have hPi_le_U : PiSub ≤ S.U := sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact Submodule.starProjection_apply_mem _ _) inf_le_left
  have hF_mem_Pi : ∀ w ∈ F, w ∈ PiSub := fun w hw => by
    have heq : w = S.pi b0 + (w - S.pi b0) := by abel
    rw [heq]; exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _)) (hF_sub w hw)
  let σ : E →L[ℝ] E := PiSub.starProjection
  -- Case 1: `σ(A1')` spans `Π` → apply `slice_dual_card_le` in `↥PiSub`!
  by_cases hspanPi : Submodule.span ℝ ((S.A1'.image σ : Finset E) : Set E) = PiSub
  · -- Transport `F` and `S.A1'.image σ` into the inner product space `↥PiSub`
    let F_sub : Finset ↥PiSub := F.attach.image (fun w => ⟨w.1, hF_mem_Pi w.1 w.2⟩)
    let A1_sub : Finset ↥PiSub := (S.A1'.image σ).attach.image
      (fun a => ⟨a.1, by obtain ⟨x, _, hx⟩ := Finset.mem_image.mp a.2; rw [← hx]; exact Submodule.starProjection_apply_mem PiSub x⟩)
    have hA1_sp : Submodule.span ℝ (A1_sub : Set ↥PiSub) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span ℝ ((S.A1'.image σ : Finset E) : Set E) := hspanPi.symm ▸ hx
      refine Submodule.span_induction (p := fun y hy => (hyPi : y ∈ PiSub) → (⟨y, hyPi⟩ : ↥PiSub) ∈ Submodule.span ℝ (A1_sub : Set ↥PiSub))
        ?_ ?_ ?_ ?_ hx' hx
      · intro y hy hyPi
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨y, Finset.mem_coe.mp hy⟩, Finset.mem_attach _ _, rfl⟩))
      · intro _; exact Submodule.zero_mem _
      · intro y z hy hz ihy ihz hyz
        have hyPi : y ∈ PiSub := hspanPi ▸ hy
        have hzPi : z ∈ PiSub := hspanPi ▸ hz
        exact Submodule.add_mem _ (ihy hyPi) (ihz hzPi)
      · intro r y hy ihy hry
        have hyPi : y ∈ PiSub := hspanPi ▸ hy
        exact Submodule.smul_mem _ r (ihy hyPi)
    have hF_no : NoOppositePoints F_sub := by
      intro x hx hx0 hnx
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨w', hw'⟩, _, hw'eq⟩ := Finset.mem_image.mp hnx
      have hw0 : w ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
      have hww' : w' = -w := congrArg Subtype.val hw'eq
      exact S.hpiB_no w (Finset.mem_filter.mp hw).1 hw0 (hww' ▸ (Finset.mem_filter.mp hw').1)
    have hF_sign : ∀ b ∈ F_sub, ∃ γ : ℝ, (γ = 1 ∨ γ = -1) ∧ ∀ a ∈ A1_sub, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = γ := by
      intro b hb
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
      obtain ⟨γ, hγ, hγ1⟩ := S.hA1'_sign b1 hb1
      refine ⟨γ, hγ, fun a ha => ?_⟩
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      change ⟪σ x, S.pi b1⟫ = 0 ∨ ⟪σ x, S.pi b1⟫ = γ
      have h1 : ⟪σ x, S.pi b1⟫ = ⟪x, S.pi b1⟫ := by
        dsimp only [σ]
        rw [PiSub.inner_starProjection_left_eq_right, PiSub.starProjection_eq_self_iff.mpr (hF_mem_Pi _ hw)]
      rw [h1, S.inner_pi_of_mem_U (S.A1'_mem_U hx)]
      exact hγ1 x hx
    have hF_card : F.card = F_sub.card := by
      dsimp only [F_sub]
      have hinj : Function.Injective (fun w : {x // x ∈ F} => (⟨w.1, hF_mem_Pi w.1 w.2⟩ : ↥PiSub)) :=
        fun x y h => Subtype.ext (congrArg (fun p : ↥PiSub => p.1) h)
      rw [Finset.card_image_of_injective F.attach hinj, Finset.card_attach]
    have hdim_F : affineDim F_sub ≤ Module.finrank ℝ W := by
      -- Map `F_sub` via `Subtype.val` into `E`, where `vectorSpan ℝ F ≤ W`
      have hle : affineDim F_sub ≤ affineDim F := by
        have h1 : F = F_sub.image (Subtype.val : ↥PiSub → E) := by
          ext w; simp only [F_sub, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hw; exact ⟨w, hF_mem_Pi w hw, ⟨w, hw, rfl⟩, rfl⟩
          · rintro ⟨w1, _, ⟨w2, hw2, hweq⟩, rfl⟩
            have hw12 : w2 = w1 := congrArg (fun p : ↥PiSub => p.1) hweq
            exact hw12 ▸ hw2
        have hinj : Function.Injective (PiSub.subtype) := Subtype.val_injective
        unfold affineDim
        have hcoe : ((F : Finset E) : Set E) = PiSub.subtype '' (F_sub : Set ↥PiSub) := by
          rw [h1, Finset.coe_image]; rfl
        have hvs : vectorSpan ℝ (PiSub.subtype '' (F_sub : Set ↥PiSub)) =
            Submodule.map PiSub.subtype (vectorSpan ℝ (F_sub : Set ↥PiSub)) := by
          simpa [LinearMap.coe_toAffineMap] using
            (AffineMap.map_vectorSpan (s := (F_sub : Set ↥PiSub)) PiSub.subtype.toAffineMap).symm
        rw [hcoe, hvs]
        exact (Submodule.equivMapOfInjective PiSub.subtype hinj _).finrank_eq.le
      have hFW : affineDim F ≤ Module.finrank ℝ W := by
        unfold affineDim
        refine Submodule.finrank_mono ?_
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨x, hx, y, hy, rfl⟩
        have h1 := hF_sub x (Finset.mem_coe.mp hx)
        have h2 := hF_sub y (Finset.mem_coe.mp hy)
        show x - y ∈ W
        have heq : x - y = (x - S.pi b0) - (y - S.pi b0) := by abel
        rw [heq]; exact W.sub_mem h1 h2
      exact hle.trans hFW
    calc F.card = F_sub.card := hF_card
      _ ≤ 2 ^ affineDim F_sub := slice_dual_card_le A1_sub F_sub hA1_sp hF_no hF_sign
      _ ≤ 2 ^ Module.finrank ℝ W := Nat.pow_le_pow_right (by norm_num) hdim_F
      _ = 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0) := by rw [hdimW]
  · -- Case 2: `σ(A1')` does not span `Π` → if `|F| ≥ 2`, construct `b1, b2` violating `hbd_phi`!
    by_cases hF1 : F.card ≤ 1
    · exact hF1.trans Nat.one_le_two_pow
    · exfalso
      have hF2 : 2 ≤ F.card := by omega
      have hvb0_mem : S.pi b0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb0, rfl⟩
      obtain ⟨v', hv'_mem, hv'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) (S.pi b0)
      obtain ⟨b0', hb0', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv'_mem).1
      -- Show `σ(A0 ∪ A1')` spans `Π`
      have hσ_all : Submodule.span ℝ (((S.A0 ∪ S.A1').image σ : Finset E) : Set E) = PiSub := by
        have hcoe : ((((S.A0 ∪ S.A1').image σ : Finset E) : Set E)) =
            (σ : E →ₗ[ℝ] E) '' ((S.A0 ∪ S.A1' : Finset E) : Set E) := Finset.coe_image
        rw [hcoe, ← Submodule.map_span, S.U_span_A0_A1']
        apply le_antisymm
        · rintro _ ⟨u, _, rfl⟩; exact Submodule.starProjection_apply_mem PiSub u
        · intro x hx; exact ⟨x, hPi_le_U hx, PiSub.starProjection_eq_self_iff.mpr hx⟩
      -- Note `S.pi b0 ∉ W`, otherwise `PiSub = W`, `σ(A0) = {0}`, so `σ(A1')` spans `Π`!
      have hv_notW : S.pi b0 ∉ W := by
        intro hvW
        have hPiW : PiSub = W := sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        apply hspanPi
        rw [← hσ_all]
        apply le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_right)))
        rw [Submodule.span_le]; intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · have h0 : σ a = 0 := by
            dsimp only [σ]; rw [starProjection_eq_zero_iff_orth, hPiW, Submodule.mem_orthogonal]
            intro w hw; rw [real_inner_comm]; exact hw.2 a (Submodule.subset_span (Finset.mem_coe.mpr ha0))
          rw [h0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha1))
      -- Every `a ∈ A0` has `σ a ∈ PiSub ∩ Wᗮ` (1-dimensional!)
      have hσA0_W : ∀ a ∈ S.A0, σ a ∈ Wᗮ := fun a ha => by
        rw [Submodule.mem_orthogonal]; intro w hw
        have hwPi : w ∈ PiSub := Submodule.mem_sup_right hw
        dsimp only [σ]
        rw [real_inner_comm, PiSub.inner_starProjection_left_eq_right,
            PiSub.starProjection_eq_self_iff.mpr hwPi, real_inner_comm]
        rw [real_inner_comm]; exact hw.2 a (Submodule.subset_span (Finset.mem_coe.mpr ha))
      -- And `dim(Π ∩ Wᗮ) = 1`: `PiSub = W ⊕ (Π ∩ Wᗮ)` since `PiSub = span{v} ⊔ W` and `v ∉ W`
      have hdim_line : Module.finrank ℝ ↥(PiSub ⊓ Wᗮ) = 1 := by
        have hW_le_Pi : W ≤ PiSub := le_sup_right
        have hPi_dim : Module.finrank ℝ PiSub = Module.finrank ℝ W + 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ ({S.pi b0} : Set E)) W
          have hinf : Submodule.span ℝ ({S.pi b0} : Set E) ⊓ W = ⊥ := by
            rw [eq_bot_iff]; rintro x ⟨hx1, hxW⟩
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx1
            by_cases hr : r = 0
            · simp [hr]
            · exfalso; exact hv_notW (by simpa [hr] using W.smul_mem r⁻¹ hxW)
          have hv0 : S.pi b0 ≠ 0 := fun h0 => hv_notW (h0 ▸ W.zero_mem)
          rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at h1
          dsimp only [PiSub]; omega
        have hsup_orth : W ⊔ (PiSub ⊓ Wᗮ) = PiSub := by
          apply le_antisymm (sup_le hW_le_Pi inf_le_left)
          intro x hx
          have heq : x = W.starProjection x + (x - W.starProjection x) := by abel
          rw [heq]
          refine Submodule.add_mem_sup (Submodule.starProjection_apply_mem W x)
            ⟨PiSub.sub_mem hx (hW_le_Pi (Submodule.starProjection_apply_mem W x)), ?_⟩
          show x - W.starProjection x ∈ Wᗮ
          rw [Submodule.mem_orthogonal]; intro w hw
          rw [inner_sub_right, ← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hw, sub_self]
        have hinf_orth : W ⊓ (PiSub ⊓ Wᗮ) = ⊥ := by
          rw [eq_bot_iff]; rintro x ⟨hxW, _, hxO⟩; exact inner_self_eq_zero.mp (hxO x hxW)
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (PiSub ⊓ Wᗮ)
        rw [hsup_orth, hinf_orth, finrank_bot, add_zero] at hadd; omega
      -- Every `a ∈ A0` with `σ a ≠ 0` has `⟪σ a, S.pi b0⟫ = 1`, so all nonzero `σ a` are EQUAL!
      let H : Submodule ℝ E := Submodule.span ℝ ((S.A1'.image σ : Finset E) : Set E)
      have hH_lt : H < PiSub := lt_of_le_of_ne
        (by rw [Submodule.span_le]; intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            exact Submodule.starProjection_apply_mem PiSub x) hspanPi
      -- There exists `a0 ∈ S.A0` with `σ a0 ∉ H` (hence `σ a0 ≠ 0`)
      have hex_a0 : ∃ a0 ∈ S.A0, σ a0 ∉ H := by
        by_contra hall; push Not at hall
        apply hspanPi; rw [← hσ_all]
        apply le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_right)))
        rw [Submodule.span_le]; intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · exact hall a ha0
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha1))
      obtain ⟨a0, ha0_mem, hσa0_notH⟩ := hex_a0
      have hσa0_ne : σ a0 ≠ 0 := fun h0 => hσa0_notH (h0 ▸ H.zero_mem)
      have hσa0_line : σ a0 ∈ PiSub ⊓ Wᗮ := ⟨Submodule.starProjection_apply_mem PiSub a0, hσA0_W a0 ha0_mem⟩
      have hline_span : Submodule.span ℝ ({σ a0} : Set E) = PiSub ⊓ Wᗮ :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hσa0_line))
          (by rw [finrank_span_singleton hσa0_ne, hdim_line])
      have hσa0_ip_ne : ⟪σ a0, S.pi b0⟫ ≠ 0 := by
        intro h0
        have horth_Pi : σ a0 ∈ PiSubᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu1
          rw [inner_add_left, real_inner_smul_left, real_inner_comm (σ a0) (S.pi b0), h0, mul_zero, zero_add]
          exact hσA0_W a0 ha0_mem u2 hu2
        exact hσa0_ne (inner_self_eq_zero.mp (horth_Pi (σ a0) (Submodule.starProjection_apply_mem PiSub a0)))
      have hσA0_ip : ∀ a ∈ S.A0, ⟪σ a, S.pi b0⟫ = 0 ∨ ⟪σ a, S.pi b0⟫ = 1 := fun a ha => by
        dsimp only [σ]
        rw [PiSub.inner_starProjection_left_eq_right, PiSub.starProjection_eq_self_iff.mpr (hF_mem_Pi _ hvb0_mem),
            S.inner_pi_of_mem_U (S.A0_mem_U ha)]
        exact S.hA0_bin a ha b0 hb0
      have hσa0_ip1 : ⟪σ a0, S.pi b0⟫ = 1 := (hσA0_ip a0 ha0_mem).resolve_left hσa0_ip_ne
      have hσA0_sub : ∀ a ∈ S.A0, σ a = 0 ∨ σ a = σ a0 := fun a ha => by
        have hmem : σ a ∈ Submodule.span ℝ ({σ a0} : Set E) :=
          hline_span.symm ▸ ⟨Submodule.starProjection_apply_mem PiSub a, hσA0_W a ha⟩
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
        have hip := hσA0_ip a ha
        rw [← hr, inner_smul_left, hσa0_ip1, mul_one] at hip
        rcases hip with rfl | rfl
        · left; rw [← hr, zero_smul]
        · right; rw [← hr, one_smul]
      -- `PiSub = H ⊔ span{σ a0}`, so `H` is a hyperplane in `Π`!
      have hH_sup : H ⊔ Submodule.span ℝ ({σ a0} : Set E) = PiSub := by
        apply le_antisymm (sup_le hH_lt.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.starProjection_apply_mem PiSub a0))))
        intro x hx; rw [← hσ_all] at hx
        refine Submodule.span_induction (p := fun y _ => y ∈ H ⊔ Submodule.span ℝ ({σ a0} : Set E))
          ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun r _ _ => Submodule.smul_mem _ r) hx
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rcases Finset.mem_union.mp ha with ha0 | ha1
        · rcases hσA0_sub a ha0 with h0 | h1
          · rw [h0]; exact Submodule.zero_mem _
          · rw [h1]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        · exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha1)))
      -- Let `c0` be the orthogonal projection of `σ a0` onto `Hᗮ` (inside `Π`), scaled so `⟪σ a0, c⟫ = 1`
      let c0 : E := σ a0 - H.starProjection (σ a0)
      have hc0_mem_Pi : c0 ∈ PiSub := PiSub.sub_mem (Submodule.starProjection_apply_mem PiSub a0)
        (hH_lt.le (Submodule.starProjection_apply_mem H _))
      have hc0_orth_H : c0 ∈ Hᗮ := by
        rw [Submodule.mem_orthogonal]; intro x hx
        dsimp only [c0]; rw [inner_sub_right, ← H.inner_starProjection_left_eq_right,
          H.starProjection_eq_self_iff.mpr hx, sub_self]
      have hc0_ne : c0 ≠ 0 := by
        intro h0; apply hσa0_notH
        have heq : σ a0 = H.starProjection (σ a0) := sub_eq_zero.mp h0
        rw [heq]; exact Submodule.starProjection_apply_mem H _
      have hc0_ip : ⟪σ a0, c0⟫ = ⟪c0, c0⟫ := by
        have h1 : ⟪H.starProjection (σ a0), c0⟫ = 0 := hc0_orth_H _ (Submodule.starProjection_apply_mem H _)
        have heq : σ a0 = c0 + H.starProjection (σ a0) := by dsimp only [c0]; abel
        conv_lhs => rw [heq]
        rw [inner_add_left, h1, add_zero]
      have hc0_ip_ne : ⟪σ a0, c0⟫ ≠ 0 := by rw [hc0_ip]; exact inner_self_ne_zero.mpr hc0_ne
      let c : E := (⟪σ a0, c0⟫)⁻¹ • c0
      have hc_mem_Pi : c ∈ PiSub := PiSub.smul_mem _ hc0_mem_Pi
      have hc_orth_H : c ∈ Hᗮ := Hᗮ.smul_mem _ hc0_orth_H
      have hc_ne : c ≠ 0 := smul_ne_zero (inv_ne_zero hc0_ip_ne) hc0_ne
      have hc_a0 : ⟪σ a0, c⟫ = 1 := by
        dsimp only [c]; rw [inner_smul_right]; exact inv_mul_cancel₀ hc0_ip_ne
      -- Construct `b1 = c - δ1 • bd`!
      let δ1 : ℝ := ⟪S.aStar, c⟫
      let b1 : E := c - δ1 • S.bd
      have hb1_ne : b1 ≠ 0 := by
        intro h0
        have hc_eq : c = δ1 • S.bd := sub_eq_zero.mp h0
        have hU : c ∈ S.U := hPi_le_U hc_mem_Pi
        have hip : ⟪c, S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hU
        rw [hc_eq, inner_smul_left] at hip
        have hδ1 : δ1 = 0 := (mul_eq_zero.mp hip).resolve_right (inner_self_ne_zero.mpr S.hbd_ne)
        rw [hδ1, zero_smul] at hc_eq; exact hc_ne hc_eq
      have hb1_A0 : ∀ a ∈ S.A0, ⟪a, b1⟫ = 0 ∨ ⟪a, b1⟫ = 1 := fun a ha => by
        have hrew : ⟪a, b1⟫ = ⟪a, c⟫ - δ1 * ⟪a, S.bd⟫ := by
          dsimp only [b1]; rw [inner_sub_right, real_inner_smul_right a S.bd δ1]
        rw [hrew, S.A0_ip ha, mul_zero, sub_zero,
            ← PiSub.starProjection_eq_self_iff.mpr hc_mem_Pi, ← PiSub.inner_starProjection_left_eq_right]
        change ⟪σ a, c⟫ = 0 ∨ ⟪σ a, c⟫ = 1
        rcases hσA0_sub a ha with h0 | h1
        · left; rw [h0, inner_zero_left]
        · right; rw [h1, hc_a0]
      have hb1_A1 : ∀ a ∈ S.A1, ⟪a, b1⟫ = 0 := fun a ha => by
        have h1 : a - S.aStar ∈ S.A1' := by rw [S.hA1'_def]; exact Finset.mem_image_of_mem _ ha
        have h2 : σ (a - S.aStar) ∈ H := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h1))
        have h3 : ⟪a - S.aStar, c⟫ = 0 := by
          rw [← PiSub.starProjection_eq_self_iff.mpr hc_mem_Pi, ← PiSub.inner_starProjection_left_eq_right]
          exact hc_orth_H _ h2
        have h4 : ⟪a - S.aStar, b1⟫ = 0 := by
          have hrew : ⟪a - S.aStar, b1⟫ = ⟪a - S.aStar, c⟫ - δ1 * ⟪a - S.aStar, S.bd⟫ := by
            dsimp only [b1]; rw [inner_sub_right, real_inner_smul_right (a - S.aStar) S.bd δ1]
          rw [hrew, h3, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (S.A1'_mem_U h1), mul_zero, sub_zero]
        have h5 : ⟪S.aStar, b1⟫ = 0 := by
          have hrew : ⟪S.aStar, b1⟫ = ⟪S.aStar, c⟫ - δ1 * ⟪S.aStar, S.bd⟫ := by
            dsimp only [b1]; rw [inner_sub_right, real_inner_smul_right S.aStar S.bd δ1]
          rw [hrew, S.A1_ip S.haStar_mem, mul_one]; dsimp only [δ1]; exact sub_self _
        have heq : a = (a - S.aStar) + S.aStar := by abel
        rw [heq, inner_add_left, h4, h5, add_zero]
      have hb1_in_B : b1 ∈ S.B ∨ -b1 ∈ S.B := S.hB_max_sign b1 ⟨1, Or.inl rfl, fun a ha => by
        rw [S.hA_part] at ha; rcases Finset.mem_union.mp ha with h0 | h1
        · exact hb1_A0 a h0
        · left; exact hb1_A1 a h1⟩
      have hphi_b1 : affineDim S.A1 + 1 ≤ kwPhi S.A b1 := by
        have hsub : insert (0 : E) S.A1 ⊆ S.A.filter (fun a => ⟪a, b1⟫ = 0) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Finset.mem_filter.mpr ⟨S.A0_sub_A S.h0A0, inner_zero_left _⟩
          · exact Finset.mem_filter.mpr ⟨S.A1_sub_A hx1, hb1_A1 x hx1⟩
        have h0_not : (0 : E) - S.aStar ∉ vectorSpan ℝ (S.A1 : Set E) := by
          intro hmem
          have horth : vectorSpan ℝ (S.A1 : Set E) ≤ S.U := by
            rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨x, hx, y, hy, rfl⟩
            show x - y ∈ S.U
            rw [U, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
                S.A1_ip (Finset.mem_coe.mp hx), S.A1_ip (Finset.mem_coe.mp hy), sub_self]
          have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (horth hmem)
          rw [zero_sub, inner_neg_left, S.A1_ip S.haStar_mem] at h0; norm_num at h0
        exact (affineDim_insert_gt S.haStar_mem h0_not).trans
          ((affineDim_mono hsub).trans (le_max_left _ _))
      have hphi_b1_le : kwPhi S.A b1 ≤ kwPhi S.A S.bd := by
        rcases hb1_in_B with h | h
        · exact S.hbd_phi b1 h hb1_ne
        · have heq : kwPhi S.A (-b1) = kwPhi S.A b1 := by unfold kwPhi; simp
          rw [← heq]; exact S.hbd_phi (-b1) h (neg_ne_zero.mpr hb1_ne)
      -- Construct `b2 = v'' - ξ c - δ2 • bd` where `v'' ∈ {S.pi b0, S.pi b0'}` avoids `ξ c`
      let ξ : ℝ := ⟪σ a0, S.pi b0⟫
      have hξ' : ⟪σ a0, S.pi b0'⟫ = ξ := by
        have hdiffW : S.pi b0' - S.pi b0 ∈ W := hF_sub (S.pi b0') hv'_mem
        have h0 : ⟪σ a0, S.pi b0' - S.pi b0⟫ = 0 := by
          rw [real_inner_comm]; exact hσA0_W a0 ha0_mem _ hdiffW
        rw [inner_sub_right, sub_eq_zero] at h0; exact h0
      have hex_b'' : ∃ b'' ∈ S.B, S.pi b'' ∈ F ∧ S.pi b'' ≠ ξ • c ∧ ⟪σ a0, S.pi b''⟫ = ξ := by
        by_cases h1 : S.pi b0 ≠ ξ • c
        · exact ⟨b0, hb0, hvb0_mem, h1, rfl⟩
        · push Not at h1
          exact ⟨b0', hb0', hv'_mem, fun h2 => hv'_ne (h2.trans h1.symm), hξ'⟩
      obtain ⟨b'', hb''_B, hb''_F, hv''_ne, hv''_ξ⟩ := hex_b''
      let v'' := S.pi b''
      let w'' := v'' - ξ • c
      have hw''_ne : w'' ≠ 0 := sub_ne_zero.mpr hv''_ne
      have hw''_Pi : w'' ∈ PiSub := PiSub.sub_mem (hF_mem_Pi v'' hb''_F) (PiSub.smul_mem ξ hc_mem_Pi)
      let δ2 : ℝ := ⟪S.aStar, w''⟫
      let b2 : E := w'' - δ2 • S.bd
      have hb2_ne : b2 ≠ 0 := by
        intro h0
        have hw_eq : w'' = δ2 • S.bd := sub_eq_zero.mp h0
        have hip : ⟪w'', S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hPi_le_U hw''_Pi)
        rw [hw_eq, inner_smul_left] at hip
        have hδ2 : δ2 = 0 := (mul_eq_zero.mp hip).resolve_right (inner_self_ne_zero.mpr S.hbd_ne)
        rw [hδ2, zero_smul] at hw_eq; exact hw''_ne hw_eq
      have hb2_A0 : ∀ a ∈ S.A0, ⟪a, b2⟫ = 0 := fun a ha => by
        dsimp only [b2]
        rw [inner_sub_right, inner_smul_right, S.A0_ip ha, mul_zero, sub_zero,
            ← PiSub.starProjection_eq_self_iff.mpr hw''_Pi, ← PiSub.inner_starProjection_left_eq_right]
        change ⟪σ a, v'' - ξ • c⟫ = 0
        rcases hσA0_sub a ha with h0 | h1
        · rw [h0, inner_zero_left]
        · rw [h1, inner_sub_right, inner_smul_right, hv''_ξ, hc_a0, mul_one, sub_self]
      have hb2_aStar : ⟪S.aStar, b2⟫ = 0 := by
        dsimp only [b2, δ2]; rw [inner_sub_right, inner_smul_right, S.A1_ip S.haStar_mem, mul_one, sub_self]
      obtain ⟨γ, hγ, hγ1⟩ := S.hA1'_sign b'' hb''_B
      have hb2_A1 : ∀ a ∈ S.A1, ⟪a, b2⟫ = 0 ∨ ⟪a, b2⟫ = γ := fun a ha => by
        have h1 : a - S.aStar ∈ S.A1' := by rw [S.hA1'_def]; exact Finset.mem_image_of_mem _ ha
        have h2 : σ (a - S.aStar) ∈ H := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h1))
        have h3 : ⟪a - S.aStar, c⟫ = 0 := by
          rw [← PiSub.starProjection_eq_self_iff.mpr hc_mem_Pi, ← PiSub.inner_starProjection_left_eq_right]
          exact hc_orth_H _ h2
        have h4 : ⟪a - S.aStar, S.bd⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (S.A1'_mem_U h1)
        have heq : a = (a - S.aStar) + S.aStar := by abel
        rw [heq, inner_add_left, hb2_aStar, add_zero]
        have hrew : ⟪a - S.aStar, b2⟫ = ⟪a - S.aStar, S.pi b''⟫ - ξ * ⟪a - S.aStar, c⟫ - δ2 * ⟪a - S.aStar, S.bd⟫ := by
          dsimp only [b2, w'', v'']
          rw [inner_sub_right, inner_sub_right,
              real_inner_smul_right (a - S.aStar) c ξ, real_inner_smul_right (a - S.aStar) S.bd δ2]
        rw [hrew, h3, h4, mul_zero, mul_zero, sub_zero, sub_zero, S.inner_pi_of_mem_U (S.A1'_mem_U h1)]
        exact hγ1 (a - S.aStar) h1
      have hb2_in_B : b2 ∈ S.B ∨ -b2 ∈ S.B := S.hB_max_sign b2 ⟨γ, hγ, fun a ha => by
        rw [S.hA_part] at ha; rcases Finset.mem_union.mp ha with h0 | h1
        · left; exact hb2_A0 a h0
        · exact hb2_A1 a h1⟩
      have hphi_b2 : affineDim S.A0 + 1 ≤ kwPhi S.A b2 := by
        have hsub : insert S.aStar S.A0 ⊆ S.A.filter (fun a => ⟪a, b2⟫ = 0) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx0
          · exact Finset.mem_filter.mpr ⟨S.A1_sub_A S.haStar_mem, hb2_aStar⟩
          · exact Finset.mem_filter.mpr ⟨S.A0_sub_A hx0, hb2_A0 x hx0⟩
        have haS_not : S.aStar - 0 ∉ vectorSpan ℝ (S.A0 : Set E) := by
          intro hmem
          have horth : vectorSpan ℝ (S.A0 : Set E) ≤ S.U := by
            rw [vectorSpan_eq_span_of_zero_mem S.h0A0]; exact S.U0_le_U
          have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (horth hmem)
          rw [sub_zero, S.A1_ip S.haStar_mem] at h0; norm_num at h0
        exact (affineDim_insert_gt S.h0A0 haS_not).trans
          ((affineDim_mono hsub).trans (le_max_left _ _))
      have hphi_b2_le : kwPhi S.A b2 ≤ kwPhi S.A S.bd := by
        rcases hb2_in_B with h | h
        · exact S.hbd_phi b2 h hb2_ne
        · have heq : kwPhi S.A (-b2) = kwPhi S.A b2 := by unfold kwPhi; simp
          rw [← heq]; exact S.hbd_phi (-b2) h (neg_ne_zero.mpr hb2_ne)
      rw [S.kwPhi_bd] at hphi_b1_le hphi_b2_le
      omega

/-- Claim 3 of Kupavskii–Weltge: `|π(B)| ≤ 2^(d - 1 - dim U₀) * |τ(π(B))|`. -/
lemma card_piB_le (S : KWSetup E) :
    (S.B.image S.pi).card ≤
      2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0) *
        ((S.B.image S.pi).image S.tau).card := by
  have hsum : (S.B.image S.pi).card =
      ∑ z ∈ (S.B.image S.pi).image S.tau,
        ((S.B.image S.pi).filter (fun v => S.tau v = z)).card :=
    Finset.card_eq_sum_card_image S.tau (S.B.image S.pi)
  rw [hsum, show 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0) *
      ((S.B.image S.pi).image S.tau).card =
      ∑ _z ∈ (S.B.image S.pi).image S.tau, 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ S.U0) by
        simp [mul_comm]]
  exact Finset.sum_le_sum fun z _ => S.card_tau_fiber_le z

/-- Claim 4 of Kupavskii–Weltge: every `b ∈ B \ B_*` is constant on `A₀` or constant on `A₁`. -/
lemma constant_on_A0_or_A1 (S : KWSetup E) {b : E} (hb : b ∈ S.B \ S.Bstar) :
    (∀ a ∈ S.A0, ⟪a, b⟫ = 0) ∨ (∀ a ∈ S.A1, ⟪a, b⟫ = ⟪S.aStar, b⟫) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a0, ha0, ha0_ne⟩, ⟨a1, ha1, ha1_ne⟩⟩ := hnot
  have hbB : b ∈ S.B := (Finset.mem_sdiff.mp hb).1
  have hb_not_star : b ∉ S.Bstar := (Finset.mem_sdiff.mp hb).2
  have hcard_gt1 : 1 < (S.B.filter (fun b' => S.pi b' = S.pi b)).card := by
    have hpos : 1 ≤ (S.B.filter (fun b' => S.pi b' = S.pi b)).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, rfl⟩⟩
    have hne1 : (S.B.filter (fun b' => S.pi b' = S.pi b)).card ≠ 1 := fun h1 =>
      hb_not_star (Finset.mem_filter.mpr ⟨hbB, h1⟩)
    omega
  obtain ⟨b', hb'_mem, hb'_ne⟩ := Finset.exists_mem_ne hcard_gt1 b
  have hb'B : b' ∈ S.B := (Finset.mem_filter.mp hb'_mem).1
  have hpi_eq : S.pi b = S.pi b' := (Finset.mem_filter.mp hb'_mem).2.symm
  obtain ⟨γ, hγ_eq⟩ := (S.pi_eq_iff b b').mp hpi_eq
  have hγ_ne : γ ≠ 0 := fun h0 => hb'_ne (by rw [hγ_eq, h0, zero_smul, add_zero])
  have ha0_1 : ⟪a0, b⟫ = 1 := (S.hA0_bin a0 ha0 b hbB).resolve_left ha0_ne
  have ha0_1' : ⟪a0, b'⟫ = 1 := by
    rw [hγ_eq, inner_add_right, inner_smul_right, S.A0_ip ha0, mul_zero, add_zero, ha0_1]
  -- Since `⟪a0, b⟫ = 1` and `⟪a0, b'⟫ = 1`, both `b` and `b'` have sign `ε = 1` on all of `A`!
  have hb_01 : ∀ a ∈ S.A, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1 := by
    obtain ⟨ε, hε, hεb⟩ := S.hB_sign b hbB
    rcases hε with rfl | rfl
    · exact hεb
    · exfalso; rcases hεb a0 (S.A0_sub_A ha0) with h | h <;> linarith
  have hb'_01 : ∀ a ∈ S.A, ⟪a, b'⟫ = 0 ∨ ⟪a, b'⟫ = 1 := by
    obtain ⟨ε, hε, hεb⟩ := S.hB_sign b' hb'B
    rcases hε with rfl | rfl
    · exact hεb
    · exfalso; rcases hεb a0 (S.A0_sub_A ha0) with h | h <;> linarith
  -- `b` takes BOTH values `0` and `1` on `A1` (at `a1` and `aStar`), so `b' = b + γ bd` takes `{γ, 1 + γ} ⊆ {0, 1}`!
  have hval1 := hb_01 a1 (S.A1_sub_A ha1)
  have hvalS := hb_01 S.aStar (S.A1_sub_A S.haStar_mem)
  have h1' := hb'_01 a1 (S.A1_sub_A ha1)
  have hS' := hb'_01 S.aStar (S.A1_sub_A S.haStar_mem)
  rw [hγ_eq, inner_add_right, inner_smul_right, S.A1_ip ha1, mul_one] at h1'
  rw [hγ_eq, inner_add_right, inner_smul_right, S.A1_ip S.haStar_mem, mul_one] at hS'
  rcases hval1 with h1 | h1 <;> rcases hvalS with hS | hS
  · exact ha1_ne (h1.trans hS.symm)
  · rcases h1' with h1' | h1' <;> rcases hS' with hS' | hS' <;> exact hγ_ne (by linarith)
  · rcases h1' with h1' | h1' <;> rcases hS' with hS' | hS' <;> exact hγ_ne (by linarith)
  · exact ha1_ne (h1.trans hS.symm)

/-- Partition of `B \ B_*` into `B1` (constant on `A1`, containing `0, bd`) and `B0` (disjoint,
constant on `A0` — hence orthogonal to `A0`, and NOT containing `0, bd`). -/
noncomputable def B1 (S : KWSetup E) : Finset E :=
  (S.B \ S.Bstar).filter (fun b => ∀ a ∈ S.A1, ⟪a, b⟫ = ⟪S.aStar, b⟫)

noncomputable def B0 (S : KWSetup E) : Finset E :=
  (S.B \ S.Bstar) \ S.B1

lemma zero_mem_B1 (S : KWSetup E) : (0 : E) ∈ S.B1 := by
  have h0_nstar : (0 : E) ∉ S.Bstar := by
    intro h0s
    have hc1 := (Finset.mem_filter.mp h0s).2
    have h2 : ({0, S.bd} : Finset E) ⊆ S.B.filter (fun b' => S.pi b' = S.pi 0) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxd
      · exact Finset.mem_filter.mpr ⟨S.h0B, rfl⟩
      · rw [Finset.mem_singleton.mp hxd]
        exact Finset.mem_filter.mpr ⟨S.hbd_mem, ((S.pi_eq_iff 0 S.bd).mpr ⟨1, by simp⟩).symm⟩
    have hcard := Finset.card_le_card h2
    rw [Finset.card_pair S.hbd_ne.symm] at hcard; omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨S.h0B, h0_nstar⟩, fun _ _ => by simp⟩

lemma bd_mem_B1 (S : KWSetup E) : S.bd ∈ S.B1 := by
  have hbd_nstar : S.bd ∉ S.Bstar := by
    intro hds
    have hc1 := (Finset.mem_filter.mp hds).2
    have h2 : ({0, S.bd} : Finset E) ⊆ S.B.filter (fun b' => S.pi b' = S.pi S.bd) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxd
      · exact Finset.mem_filter.mpr ⟨S.h0B, (S.pi_eq_iff 0 S.bd).mpr ⟨1, by simp⟩⟩
      · rw [Finset.mem_singleton.mp hxd]; exact Finset.mem_filter.mpr ⟨S.hbd_mem, rfl⟩
    have hcard := Finset.card_le_card h2
    rw [Finset.card_pair S.hbd_ne.symm] at hcard; omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨S.hbd_mem, hbd_nstar⟩,
    fun a ha => by rw [S.A1_ip ha, S.A1_ip S.haStar_mem]⟩

lemma B0_orth_A0 (S : KWSetup E) {b : E} (hb : b ∈ S.B0) :
    ∀ a ∈ S.A0, ⟪a, b⟫ = 0 := by
  have hs := Finset.mem_sdiff.mp hb
  rcases S.constant_on_A0_or_A1 hs.1 with h0 | h1
  · exact h0
  · exact absurd (Finset.mem_filter.mpr ⟨hs.1, h1⟩) hs.2

lemma card_sdiff_Bstar_eq (S : KWSetup E) :
    (S.B \ S.Bstar).card = S.B0.card + S.B1.card := by
  have hsub : S.B1 ⊆ S.B \ S.Bstar := Finset.filter_subset _ _
  unfold B0; rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega

/-- Claim 5 (refined): for any `X ⊆ A` and `Y ⊆ B` such that every `b ∈ Y` is constant on `X`,
`|X| ≤ 2^(affineDim X)`, `|Y| ≤ 2^(finrank span Y)`, and `affineDim X + finrank span Y ≤ finrank E`. -/
lemma card_const_pair_bounds (S : KWSetup E) {X Y : Finset E}
    (hXA : X ⊆ S.A) (hYB : Y ⊆ S.B)
    (hconst : ∀ b ∈ Y, ∀ a1 ∈ X, ∀ a2 ∈ X, ⟪a1, b⟫ = ⟪a2, b⟫) :
    X.card ≤ 2 ^ affineDim X ∧
    Y.card ≤ 2 ^ Module.finrank ℝ (Submodule.span ℝ (Y : Set E)) ∧
    affineDim X + Module.finrank ℝ (Submodule.span ℝ (Y : Set E)) ≤ Module.finrank ℝ E := by
  refine ⟨?_, ?_, ?_⟩
  · -- `|X| ≤ 2^(affineDim X)`: apply `slice_dual_card_le` with roles swapped (`B` spans `E`, `A` has no opposite points?
    -- Wait: `A` could have opposite points? NO: for `a ∈ A`, `⟪a, b⟫ ∈ {0, ε_b}` with `ε_b ∈ {±1}` does NOT immediately say `a` has uniform sign!
    -- Instead, pick a basis `b_1, ..., b_d ∈ B`, replace each `b_i` by `ε_{b_i} • b_i` so `⟪a, b'_i⟫ ∈ {0, 1}` for ALL `a ∈ A`!
    -- Then `a ↦ (⟪a, b'_i⟫)_i` embeds `A` into `{0, 1}^d` (which has NO opposite points!), so `slice_card_le` applies directly!)
    obtain ⟨s, hsB, hsp, hli⟩ := exists_linearIndependent ℝ (S.B : Set E)
    rw [S.hB_span] at hsp
    let _ : Fintype s := Set.Finite.fintype (S.B.finite_toSet.subset hsB)
    let d := Fintype.card s
    let e : Fin d ≃ s := (Fintype.equivFin s).symm
    have hsign : ∀ i : Fin d, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ a ∈ S.A, ⟪a, (e i : E)⟫ = 0 ∨ ⟪a, (e i : E)⟫ = ε :=
      fun i => S.hB_sign (e i : E) (Finset.mem_coe.mp (hsB (e i).2))
    choose eps heps heps_ip using hsign
    let L : E →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun a i => eps i * ⟪a, (e i : E)⟫
        map_add' := fun x y => by ext i; change eps i * ⟪x + y, (e i : E)⟫ = eps i * ⟪x, (e i : E)⟫ + eps i * ⟪y, (e i : E)⟫; rw [inner_add_left, mul_add]
        map_smul' := fun r x => by ext i; change eps i * ⟪r • x, (e i : E)⟫ = r * (eps i * ⟪x, (e i : E)⟫); rw [real_inner_smul_left]; ring }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have horth : a ∈ (Submodule.span ℝ s)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        refine Submodule.span_induction (p := fun u _ => ⟪u, a⟫ = 0) ?_ ?_ ?_ ?_ hu
        · intro b hb
          have h1 := congrFun ha (e.symm ⟨b, hb⟩)
          dsimp [L] at h1
          have hene : eps (e.symm ⟨b, hb⟩) ≠ 0 := by rcases heps (e.symm ⟨b, hb⟩) with h | h <;> norm_num [h]
          have h2 : ⟪a, b⟫ = 0 := by simpa using (mul_eq_zero.mp h1).resolve_left hene
          rw [real_inner_comm]; exact h2
        · simp
        · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
        · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
      rw [hsp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth; exact horth
    have hLX_01' : ∀ y ∈ X.image L, ∀ i, y i = 0 ∨ y i = 1 := fun y hy i => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      dsimp [L]
      rcases heps_ip i a (hXA ha) with h0 | h1
      · left; rw [h0, mul_zero]
      · right; rw [h1]; rcases heps i with h | h <;> norm_num [h]
    have hLX_01 : ∀ y ∈ X.image L, (∀ i, y i = 0 ∨ y i = 1) ∨ (∀ i, y i = 0 ∨ y i = -1) :=
      fun y hy => Or.inl (hLX_01' y hy)
    have hLX_no : NoOppositePoints (X.image L) := by
      intro y hy hy0 hny
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy0
      have hy1 : y i = 1 := (hLX_01' y hy i).resolve_left hi
      rcases hLX_01' (-y) hny i with h | h <;> (simp [hy1] at h; try norm_num at h)
    calc X.card = (X.image L).card := (Finset.card_image_of_injective X hL_inj).symm
      _ ≤ 2 ^ affineDim (X.image L) := slice_card_le (X.image L) hLX_01 hLX_no
      _ ≤ 2 ^ affineDim X := Nat.pow_le_pow_right (by norm_num) (affineDim_map_le L X)
  · exact slice_dual_card_le_subspace S.A Y S.hA_span
      (fun x hx hx0 hnx => S.hB_no x (hYB hx) hx0 (hYB hnx))
      (fun b hb => S.hB_sign b (hYB hb))
      (fun b hb => Submodule.subset_span (Finset.mem_coe.mpr hb))
  · have horth : vectorSpan ℝ (X : Set E) ≤ (Submodule.span ℝ (Y : Set E))ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨a1, ha1, a2, ha2, rfl⟩
      show a1 - a2 ∈ (Submodule.span ℝ (Y : Set E))ᗮ
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, a1 - a2⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro b hb
        rw [real_inner_comm, inner_sub_left, hconst b (Finset.mem_coe.mp hb) a1
          (Finset.mem_coe.mp ha1) a2 (Finset.mem_coe.mp ha2), sub_self]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    have hle := Submodule.finrank_mono horth
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Y : Set E))
    unfold affineDim; omega

/-- Stronger Claim 5 for `A0, B0`: `|A0| * (|B0| + 2) ≤ 2^d` (since `0, bd ∉ B0` are also constant on `A0`). -/
lemma card_A0_mul_B0_add_two (S : KWSetup E) :
    S.A0.card * (S.B0.card + 2) ≤ 2 ^ Module.finrank ℝ E := by
  let Y := S.B0 ∪ {0, S.bd}
  have hdisj : Disjoint S.B0 ({0, S.bd} : Finset E) := by
    rw [Finset.disjoint_right]; intro x hx hx0
    have hnot1 : x ∉ S.B1 := (Finset.mem_sdiff.mp hx0).2
    rcases Finset.mem_insert.mp hx with rfl | hxd
    · exact hnot1 S.zero_mem_B1
    · rw [Finset.mem_singleton.mp hxd] at hnot1; exact hnot1 S.bd_mem_B1
  have hYcard : Y.card = S.B0.card + 2 := by
    dsimp only [Y]; rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair S.hbd_ne.symm]
  have hYB : Y ⊆ S.B := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    · rcases Finset.mem_insert.mp h with rfl | h'
      · exact S.h0B
      · rw [Finset.mem_singleton.mp h']; exact S.hbd_mem
  have hconst : ∀ b ∈ Y, ∀ a1 ∈ S.A0, ∀ a2 ∈ S.A0, ⟪a1, b⟫ = ⟪a2, b⟫ := by
    intro b hb a1 ha1 a2 ha2
    rcases Finset.mem_union.mp hb with h | h
    · rw [S.B0_orth_A0 h a1 ha1, S.B0_orth_A0 h a2 ha2]
    · rcases Finset.mem_insert.mp h with rfl | h'
      · simp
      · rw [Finset.mem_singleton.mp h', S.A0_ip ha1, S.A0_ip ha2]
  obtain ⟨h1, h2, h3⟩ := S.card_const_pair_bounds S.A0_sub_A hYB hconst
  rw [← hYcard]
  calc S.A0.card * Y.card ≤ 2 ^ affineDim S.A0 * 2 ^ Module.finrank ℝ (Submodule.span ℝ (Y : Set E)) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ (affineDim S.A0 + Module.finrank ℝ (Submodule.span ℝ (Y : Set E))) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ Module.finrank ℝ E := Nat.pow_le_pow_right (by norm_num) h3

lemma card_A1_mul_B1 (S : KWSetup E) :
    S.A1.card * S.B1.card ≤ 2 ^ Module.finrank ℝ E := by
  have hB1B : S.B1 ⊆ S.B := fun b hb => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
  have hconst : ∀ b ∈ S.B1, ∀ a1 ∈ S.A1, ∀ a2 ∈ S.A1, ⟪a1, b⟫ = ⟪a2, b⟫ := fun b hb a1 ha1 a2 ha2 => by
    have h := (Finset.mem_filter.mp hb).2; rw [h a1 ha1, h a2 ha2]
  obtain ⟨h1, h2, h3⟩ := S.card_const_pair_bounds S.A1_sub_A hB1B hconst
  calc S.A1.card * S.B1.card ≤ 2 ^ affineDim S.A1 * 2 ^ Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ (affineDim S.A1 + Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E))) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ Module.finrank ℝ E := Nat.pow_le_pow_right (by norm_num) h3

lemma B0_eq_empty_of_dim_U0_eq (S : KWSetup E)
    (hdim : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 1) : S.B0 = ∅ := by
  by_contra hne
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hU0_eq_U : S.U0 = S.U :=
    Submodule.eq_of_le_of_finrank_eq S.U0_le_U (by have := S.finrank_U; omega)
  have hb_orth : b ∈ (S.U)ᗮ := by
    rw [← hU0_eq_U, U0, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, b⟫ = 0) ?_ ?_ ?_ ?_ hu
    · intro a ha; exact S.B0_orth_A0 hb a (Finset.mem_coe.mp ha)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
  have horth : (S.U)ᗮ = Submodule.span ℝ ({S.bd} : Set E) := by unfold U; exact Submodule.orthogonal_orthogonal _
  rw [horth, Submodule.mem_span_singleton] at hb_orth
  obtain ⟨r, rfl⟩ := hb_orth
  have hbB : r • S.bd ∈ S.B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
  have hnot1 : r • S.bd ∉ S.B1 := (Finset.mem_sdiff.mp hb).2
  have hconst_A1 : ∀ a ∈ S.A1, ⟪a, r • S.bd⟫ = ⟪S.aStar, r • S.bd⟫ := fun a ha => by
    rw [inner_smul_right, inner_smul_right, S.A1_ip ha, S.A1_ip S.haStar_mem]
  exact hnot1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hconst_A1⟩)

end KWSetup

end EqualSumsRandomSets
