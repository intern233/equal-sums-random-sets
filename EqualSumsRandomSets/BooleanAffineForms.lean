import EqualSumsRandomSets.BinaryScalarProducts
import EqualSumsRandomSets.FinEntropyTools
import EqualSumsRandomSets.LogBounds

/-!
# Boolean Affine Forms, Hypercube Embedding, and Variational Entropy Bounds

Connects Kupavskii–Weltge (2022) Theorem 1 and Kupavskii–Tsarev (2024) Theorem 3 to the
local Boolean affine-form entropy bounds used in the upper-bound proof (`ζ ≤ 193/500 = 0.386`):

1. `boolToReal` and `boolAffineRank`: embeds finite subsets `X ⊆ (Fin r → Bool)` into
   `EuclideanSpace ℝ (Fin r)` and defines their affine dimension `d = boolAffineRank X`.
2. `canonForm` and `boolAffineForms`: Boolean affine forms on `X` modulo constants (`0 ~ 1`,
   while nonconstant `f` and `!f` remain distinct), with cardinality bounds
   `|boolAffineForms X| ≤ 2 * b - 1` from `slice_dual_card_le`, `binaryScalarProduct_le`,
   and `binaryScalarProduct_stability`.
3. `exists_cube_iso_of_boolAffineRank`: every `X ⊆ (Fin r → Bool)` of affine rank `d`
   embeds affinely isomorphically via `d` coordinate projections onto a full-rank subset
   `X_cube ⊆ (Fin d → Bool)`, preserving all subgroup ranks and affine-form restrictions.
4. `hypercubeSymm`: signed coordinate permutations `B_d` preserve ranks, Boolean affine forms,
   and all subgroup restriction projections.
5. `variational_entropy_le_log_sum`: general Gibbs-variational upper bound on
   `H(p) + ∑_j w_j H((π_j)_* p)` by `log (∑_y ∏_j q_j(π_j y)^{-w_j})`, plus the exact
   full-rank simplex 3-projection formula (`simplex_pair_entropy_bound`).
6. `boolAffineForms_subset_of_adjugate` and `boolAffineRank_lt_of_normal`: exact integer
   determinant/adjugate completeness over `ℝ` for low-rank (`d ≤ 4`) orbit certificates.
-/

namespace EqualSumsRandomSets

open scoped BigOperators RealInnerProductSpace
open Finset

/-! ## 1. Boolean-to-Real Embedding and Affine Rank -/

/-- Embed a Boolean vector `x : Fin r → Bool` as a `{0, 1}`-vector in `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def boolToReal {r : ℕ} (x : Fin r → Bool) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i => if x i then (1 : ℝ) else 0)

@[simp] lemma boolToReal_apply {r : ℕ} (x : Fin r → Bool) (i : Fin r) :
    boolToReal x i = if x i then (1 : ℝ) else 0 := rfl

lemma boolToReal_injective {r : ℕ} : Function.Injective (boolToReal (r := r)) := by
  intro x y h
  funext i
  have hi : boolToReal x i = boolToReal y i := congrArg (fun v => v i) h
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

lemma euclideanSpace_eq_sum_single {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    v = ∑ i : Fin r, (v i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · change v k = (v k • EuclideanSpace.single k (1 : ℝ)).ofLp k
    simp [EuclideanSpace.single]
  · intro i _ hik
    change (v i • EuclideanSpace.single i (1 : ℝ)).ofLp k = 0
    simp [EuclideanSpace.single, hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Affine dimension of a finite subset `X ⊆ (Fin r → Bool)` in `ℝ^r`. -/
noncomputable def boolAffineRank {r : ℕ} (X : Finset (Fin r → Bool)) : ℕ :=
  affineDim (X.image boolToReal)

lemma boolAffineRank_mono {r : ℕ} {X Y : Finset (Fin r → Bool)} (h : X ⊆ Y) :
    boolAffineRank X ≤ boolAffineRank Y :=
  affineDim_mono (Finset.image_subset_image h)

lemma boolAffineRank_le_dim {r : ℕ} (X : Finset (Fin r → Bool)) :
    boolAffineRank X ≤ r := by
  unfold boolAffineRank
  have h := affineDim_le_finrank (X.image boolToReal)
  simpa [finrank_euclideanSpace_fin] using h

lemma boolAffineRank_le_card_sub_one {r : ℕ} {X : Finset (Fin r → Bool)} (hX : X.Nonempty) :
    boolAffineRank X ≤ X.card - 1 := by
  obtain ⟨x0, hx0⟩ := hX
  let Xt : Finset (EuclideanSpace ℝ (Fin r)) :=
    (X.erase x0).image (fun x => boolToReal x - boolToReal x0)
  have hvs : vectorSpan ℝ ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) ≤
      Submodule.span ℝ (Xt : Set (EuclideanSpace ℝ (Fin r))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨a, ha, b, hb, rfl⟩
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hmem : ∀ x ∈ X, boolToReal x - boolToReal x0 ∈ Submodule.span ℝ (Xt : Set (EuclideanSpace ℝ (Fin r))) := fun x hx => by
      by_cases hxeq : x = x0
      · rw [hxeq, sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxeq, hx⟩, rfl⟩))
    show boolToReal xa - boolToReal xb ∈ Submodule.span ℝ (Xt : Set (EuclideanSpace ℝ (Fin r)))
    have heq : boolToReal xa - boolToReal xb =
        (boolToReal xa - boolToReal x0) - (boolToReal xb - boolToReal x0) := by abel
    rw [heq]; exact Submodule.sub_mem _ (hmem xa hxa) (hmem xb hxb)
  have h1 := Submodule.finrank_mono hvs
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Xt : Set (EuclideanSpace ℝ (Fin r)))) ≤ Xt.card := by
    simpa using finrank_span_le_card (R := ℝ) (Xt : Set (EuclideanSpace ℝ (Fin r)))
  have h3 : Xt.card ≤ (X.erase x0).card := Finset.card_image_le
  rw [Finset.card_erase_of_mem hx0] at h3
  unfold boolAffineRank affineDim; omega

lemma card_le_two_pow_boolAffineRank {r : ℕ} (X : Finset (Fin r → Bool)) :
    X.card ≤ 2 ^ boolAffineRank X := by
  let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v i => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL_inj : Function.Injective L := fun x y h => by
    ext i; exact congrFun h i
  let Y : Finset (Fin r → ℝ) := (X.image boolToReal).image L
  have hY_card : Y.card = X.card := by
    dsimp only [Y]
    rw [Finset.card_image_of_injective _ hL_inj, Finset.card_image_of_injective _ boolToReal_injective]
  have hY_01 : ∀ v ∈ Y, (∀ i, v i = 0 ∨ v i = 1) ∨ (∀ i, v i = 0 ∨ v i = -1) := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    left; intro i
    change (if x i then (1 : ℝ) else 0) = 0 ∨ (if x i then (1 : ℝ) else 0) = 1
    cases x i <;> simp
  have hY_no : NoOppositePoints Y := fun v hv hv0 hnv => by
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨w2, hw2, hw2eq⟩ := Finset.mem_image.mp hnv
    obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hw2
    apply hv0; ext i
    have hi := congrFun hw2eq i
    change (if x2 i then (1 : ℝ) else 0) = -(if x1 i then (1 : ℝ) else 0) at hi
    change (if x1 i then (1 : ℝ) else 0) = 0
    cases h1 : x1 i <;> cases h2 : x2 i <;> simp [h1, h2] at hi ⊢
    · linarith
  have hle := slice_card_le Y hY_01 hY_no
  have hdim : affineDim Y ≤ boolAffineRank X := affineDim_map_le L (X.image boolToReal)
  rw [hY_card] at hle
  exact hle.trans (Nat.pow_le_pow_right (by norm_num) hdim)

/-! ## 2. Boolean Affine Forms Modulo Constants -/

/-- A Boolean function `f` is a *Boolean affine form* on `X` if it agrees on `X` with
a real affine functional `x ↦ L (boolToReal x) + c`. -/
def IsBoolAffineForm {r : ℕ} (X : Finset (Fin r → Bool)) (f : (Fin r → Bool) → Bool) : Prop :=
  ∃ (L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ) (c : ℝ),
    ∀ x ∈ X, L (boolToReal x) + c = if f x then (1 : ℝ) else 0

/-- Canonical representative of `f` on `X` modulo constants (`0 ~ 1`, zero outside `X`). -/
def canonForm {r : ℕ} (X : Finset (Fin r → Bool)) (f : (Fin r → Bool) → Bool) :
    (Fin r → Bool) → Bool :=
  fun x => if x ∈ X then (if (∀ y ∈ X, f y = true) then false else f x) else false

lemma canonForm_isBoolAffineForm {r : ℕ} {X : Finset (Fin r → Bool)} {f : (Fin r → Bool) → Bool}
    (hf : IsBoolAffineForm X f) : IsBoolAffineForm X (canonForm X f) := by
  by_cases hall : ∀ y ∈ X, f y = true
  · refine ⟨0, 0, fun x hx => ?_⟩
    unfold canonForm; rw [if_pos hx, if_pos hall]; simp
  · obtain ⟨L, c, hLc⟩ := hf
    refine ⟨L, c, fun x hx => ?_⟩
    unfold canonForm; rw [if_pos hx, if_neg hall]; exact hLc x hx

lemma canonForm_of_subset {r : ℕ} {Y X : Finset (Fin r → Bool)} (hYX : Y ⊆ X)
    (f : (Fin r → Bool) → Bool) :
    canonForm Y (canonForm X f) = canonForm Y f := by
  funext x
  change (if x ∈ Y then (if (∀ y ∈ Y, canonForm X f y = true) then false else canonForm X f x) else false) =
         (if x ∈ Y then (if (∀ y ∈ Y, f y = true) then false else f x) else false)
  by_cases hxY : x ∈ Y
  · rw [if_pos hxY, if_pos hxY]
    by_cases hallX : ∀ y ∈ X, f y = true
    · have hallY : ∀ y ∈ Y, f y = true := fun y hy => hallX y (hYX hy)
      have h1 : ∀ y ∈ Y, canonForm X f y = false := fun y hy => by
        unfold canonForm; rw [if_pos (hYX hy), if_pos hallX]
      rw [if_pos hallY]
      split_ifs
      · rfl
      · exact h1 x hxY
    · have hfx : ∀ y ∈ Y, canonForm X f y = f y := fun y hy => by
        unfold canonForm; rw [if_pos (hYX hy), if_neg hallX]
      by_cases hallY : ∀ y ∈ Y, f y = true
      · have hallY' : ∀ y ∈ Y, canonForm X f y = true := fun y hy => by
          rw [hfx y hy]; exact hallY y hy
        rw [if_pos hallY', if_pos hallY]
      · have hallY' : ¬ ∀ y ∈ Y, canonForm X f y = true := fun h =>
          hallY fun y hy => by rw [← hfx y hy]; exact h y hy
        rw [if_neg hallY', if_neg hallY]; exact hfx x hxY
  · rw [if_neg hxY, if_neg hxY]

/-- Finite set of all canonicalized Boolean affine forms on `X` (identifying `0 ~ 1` on `X`). -/
noncomputable def boolAffineForms {r : ℕ} (X : Finset (Fin r → Bool)) :
    Finset ((Fin r → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ x, x ∉ X → f x = false) ∧ (X.Nonempty → ¬ ∀ y ∈ X, f y = true) ∧ IsBoolAffineForm X f

lemma mem_boolAffineForms {r : ℕ} {X : Finset (Fin r → Bool)} {f : (Fin r → Bool) → Bool} :
    f ∈ boolAffineForms X ↔
      (∀ x, x ∉ X → f x = false) ∧ (X.Nonempty → ¬ ∀ y ∈ X, f y = true) ∧ IsBoolAffineForm X f := by
  classical simp [boolAffineForms]

lemma canonForm_mem_boolAffineForms {r : ℕ} {X : Finset (Fin r → Bool)}
    {f : (Fin r → Bool) → Bool} (hf : IsBoolAffineForm X f) :
    canonForm X f ∈ boolAffineForms X := by
  rw [mem_boolAffineForms]
  refine ⟨fun x hx => by simp [canonForm, hx], fun hne hall => ?_, canonForm_isBoolAffineForm hf⟩
  obtain ⟨y, hy⟩ := hne
  by_cases hfull : ∀ z ∈ X, f z = true
  · have h1 := hall y hy; unfold canonForm at h1; rw [if_pos hy, if_pos hfull] at h1; simp at h1
  · apply hfull; intro z hz; have h1 := hall z hz; unfold canonForm at h1; rw [if_pos hz, if_neg hfull] at h1; exact h1

lemma zero_mem_boolAffineForms {r : ℕ} (X : Finset (Fin r → Bool)) :
    (fun _ : Fin r → Bool => false) ∈ boolAffineForms X := by
  rw [mem_boolAffineForms]
  refine ⟨fun _ _ => rfl, fun ⟨y, hy⟩ h => by simpa using h y hy, ⟨0, 0, fun _ _ => by simp⟩⟩

lemma canonForm_eq_self_of_mem {r : ℕ} {X : Finset (Fin r → Bool)}
    {f : (Fin r → Bool) → Bool} (hf : f ∈ boolAffineForms X) :
    canonForm X f = f := by
  rw [mem_boolAffineForms] at hf
  funext x
  by_cases hx : x ∈ X
  · have hnot : ¬ ∀ y ∈ X, f y = true := hf.2.1 ⟨x, hx⟩
    simp [canonForm, hx, hnot]
  · simp [canonForm, hx, hf.1 x hx]

/-- Cardinality of `boolAffineForms X` via Kupavskii–Weltge (2022) and Kupavskii–Tsarev (2024):
there exists `b ≥ 1` (the number of `0`-anchored Boolean affine forms on `X`) such that
`|boolAffineForms X| = 2 * b - 1`, `b ≤ 2^d`, `|X| * b ≤ (d + 1) * 2^d`, and whenever
`d + 2 ≤ |X|`, either `b ≤ d + 1` or `|X| * b ≤ d * 2^d + 2 * d`. -/
theorem boolAffineForms_card_bounds {r : ℕ} (X : Finset (Fin r → Bool))
    (hX : 2 ≤ X.card) :
    let d := boolAffineRank X
    ∃ b : ℕ, 1 ≤ b ∧
      (boolAffineForms X).card = 2 * b - 1 ∧
      b ≤ 2 ^ d ∧
      X.card * b ≤ (d + 1) * 2 ^ d ∧
      (d + 2 ≤ X.card → b ≤ d + 1 ∨ X.card * b ≤ d * 2 ^ d + 2 * d) := by
  classical
  intro d
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  let tr : (Fin r → Bool) → EuclideanSpace ℝ (Fin r) := fun x => boolToReal x - boolToReal x0
  let At : Finset (EuclideanSpace ℝ (Fin r)) := X.image tr
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (At : Set _)
  have h0At : (0 : EuclideanSpace ℝ (Fin r)) ∈ At :=
    Finset.mem_image.mpr ⟨x0, hx0, sub_self _⟩
  have hdimV : Module.finrank ℝ V = d := by
    have htr : At = (X.image boolToReal).image (fun v => v - boolToReal x0) := by
      ext v; simp [At, tr]
    have h1 : affineDim At = d := by
      rw [htr]; exact affineDim_translate (X.image boolToReal) (boolToReal x0)
    rw [affineDim_eq_finrank_span_of_zero_mem h0At] at h1
    exact h1
  let AV : Finset ↥V := At.attach.image (fun a => ⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩)
  have hAV_card : AV.card = X.card := by
    have htr_inj : Function.Injective tr := fun x y h =>
      boolToReal_injective (sub_left_inj.mp h)
    have hinj : Function.Injective (fun a : {v // v ∈ At} =>
        (⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩ : ↥V)) :=
      fun x y h => Subtype.ext (congrArg (fun p : ↥V => (p : EuclideanSpace ℝ (Fin r))) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
        Finset.card_image_of_injective _ htr_inj]
  have h0AV : (0 : ↥V) ∈ AV :=
    Finset.mem_image.mpr ⟨⟨0, h0At⟩, Finset.mem_attach _ _, rfl⟩
  have hAV_span : Submodule.span ℝ (AV : Set ↥V) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (AV : Set ↥V)) = V := by
      rw [Submodule.map_span]
      have hcoe : V.subtype '' (AV : Set ↥V) = (At : Set _) := by
        ext z; simp only [AV, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists]
        constructor
        · rintro ⟨z', _, ⟨a, ha, haz⟩, rfl⟩
          have : a = z' := congrArg (fun p : ↥V => (p : EuclideanSpace ℝ (Fin r))) haz
          exact this ▸ ha
        · intro hz; exact ⟨z, Submodule.subset_span hz, ⟨z, hz, rfl⟩, rfl⟩
      rw [hcoe]
    have hy' : (y : EuclideanSpace ℝ (Fin r)) ∈ Submodule.map V.subtype (Submodule.span ℝ (AV : Set ↥V)) := by
      rw [hmap]; exact y.2
    obtain ⟨z, hz, hzy⟩ := hy'
    exact (Subtype.ext hzy) ▸ hz
  -- Build the finite set `BV ⊆ ↥V` of all vectors having `{0, 1}` inner products with `AV`.
  obtain ⟨BV, hBV_iff⟩ := exists_binaryDualClosure AV hAV_span
  have h0BV : (0 : ↥V) ∈ BV := (hBV_iff 0).mpr fun a _ => Or.inl (inner_zero_right a)
  have hbin : HasBinaryScalarProducts AV BV := fun a ha b hb => (hBV_iff b).mp hb a ha
  -- Coordinate projections `± e_i` projected to `V` lie in `BV` and span `V`!
  have hBV_span : Submodule.span ℝ (BV : Set ↥V) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    ext i
    let ei : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i (if x0 i then (-1 : ℝ) else 1)
    let bi : ↥V := V.orthogonalProjectionOnto ei
    have hbi_ip : ∀ w : ↥V, ⟪w, bi⟫ = ⟪(w : EuclideanSpace ℝ (Fin r)), ei⟫ := fun w => by
      change ⟪(w : EuclideanSpace ℝ (Fin r)), V.starProjection ei⟫ = _
      rw [real_inner_comm (V.starProjection ei), V.inner_starProjection_left_eq_right,
          V.starProjection_eq_self_iff.mpr w.2, real_inner_comm]
    have hbi_mem : bi ∈ BV := (hBV_iff bi).mpr fun a ha => by
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      rw [hbi_ip]
      have hip' : ⟪tr x, ei⟫ =
          ((if x i then (1 : ℝ) else 0) - (if x0 i then (1 : ℝ) else 0)) *
            (if x0 i then (-1 : ℝ) else 1) := by
        rw [EuclideanSpace.inner_single_right]
        change (if x0 i then (-1 : ℝ) else 1) * ((if x i then (1 : ℝ) else 0) - (if x0 i then (1 : ℝ) else 0)) = _
        ring
      rw [hip']
      cases x i <;> cases x0 i <;> norm_num
    have hv_bi : ⟪v, bi⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hv bi (Submodule.subset_span (Finset.mem_coe.mpr hbi_mem))
    rw [hbi_ip] at hv_bi
    have hipv : ⟪(v : EuclideanSpace ℝ (Fin r)), ei⟫ =
        (v : EuclideanSpace ℝ (Fin r)) i * (if x0 i then (-1 : ℝ) else 1) := by
      simp [ei, EuclideanSpace.inner_single_right, mul_comm]
    rw [hipv] at hv_bi
    cases h0i : x0 i <;> simp [h0i] at hv_bi ⊢ <;> exact hv_bi
  -- Now establish the exact bijection: `boolAffineForms X` splits into `F0` (`f x0 = false`,
  -- bijective with `BV`) and `F1` (`f x0 = true`, bijective with `BV.erase 0`)!
  let F0 := (boolAffineForms X).filter (fun f => f x0 = false)
  let F1 := (boolAffineForms X).filter (fun f => f x0 = true)
  have hF_card : (boolAffineForms X).card = F0.card + F1.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2)]
    congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter]
    cases f x0 <;> simp
  -- Map `BV → F0`: `b ↦ fun x => if x ∈ X then decide (⟪⟨tr x, _⟩, b⟫ = 1) else false`
  let fromB : ↥V → ((Fin r → Bool) → Bool) := fun b x =>
    if hx : x ∈ X then decide (⟪(⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hx))⟩ : ↥V), b⟫ = 1) else false
  have hfromB_mem : ∀ b ∈ BV, fromB b ∈ F0 := fun b hb => by
    have h0val : fromB b x0 = false := by
      simp only [fromB, hx0, ↓reduceDIte, decide_eq_false_iff_not]
      have htr0 : tr x0 = 0 := sub_self _
      change ⟪tr x0, (b : EuclideanSpace ℝ (Fin r))⟫ ≠ 1
      rw [htr0, inner_zero_left]; norm_num
    rw [Finset.mem_filter, mem_boolAffineForms]
    refine ⟨⟨fun x hx => by simp [fromB, hx],
      fun _ hall => by have := hall x0 hx0; simp [h0val] at this, ?_⟩, h0val⟩
    -- Real affine functional `v ↦ ⟪v, (b : E)⟫ - ⟪boolToReal x0, (b : E)⟫`
    refine ⟨innerSL ℝ (b : EuclideanSpace ℝ (Fin r)) |>.toLinearMap,
            -⟪boolToReal x0, (b : EuclideanSpace ℝ (Fin r))⟫, fun x hx => ?_⟩
    change ⟪(b : EuclideanSpace ℝ (Fin r)), boolToReal x⟫ +
      (-⟪boolToReal x0, (b : EuclideanSpace ℝ (Fin r))⟫) = if fromB b x then 1 else 0
    have hdiff : ⟪(b : EuclideanSpace ℝ (Fin r)), boolToReal x⟫ +
        (-⟪boolToReal x0, (b : EuclideanSpace ℝ (Fin r))⟫) =
        ⟪tr x, (b : EuclideanSpace ℝ (Fin r))⟫ := by
      rw [real_inner_comm (boolToReal x) (b : EuclideanSpace ℝ (Fin r))]
      dsimp only [tr]; rw [inner_sub_left]; ring
    rw [hdiff]
    have hxAV : (⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hx))⟩ : ↥V) ∈ AV :=
      Finset.mem_image.mpr ⟨⟨tr x, Finset.mem_image_of_mem _ hx⟩, Finset.mem_attach _ _, rfl⟩
    rcases (hBV_iff b).mp hb _ hxAV with h0 | h1
    · have h0' : ⟪tr x, (b : EuclideanSpace ℝ (Fin r))⟫ = 0 := h0
      simp only [fromB, hx, ↓reduceDIte, h0, h0']
      norm_num
    · have h1' : ⟪tr x, (b : EuclideanSpace ℝ (Fin r))⟫ = 1 := h1
      simp only [fromB, hx, ↓reduceDIte, h1, h1']
      norm_num
  have hfromB_inj : Set.InjOn fromB (BV : Set ↥V) := fun b1 hb1 b2 hb2 heq => by
    have horth : b1 - b2 ∈ (Submodule.span ℝ (AV : Set ↥V))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, b1 - b2⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro a ha
        obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hfx := congrFun heq x
        simp only [fromB, hx, ↓reduceDIte] at hfx
        have h1 := (hBV_iff b1).mp (Finset.mem_coe.mp hb1) _ (Finset.mem_coe.mp ha)
        have h2 := (hBV_iff b2).mp (Finset.mem_coe.mp hb2) _ (Finset.mem_coe.mp ha)
        rw [inner_sub_right, sub_eq_zero]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]
        · exfalso; simp [h1, h2] at hfx
        · exfalso; simp [h1, h2] at hfx
        · rw [h1, h2]
      · simp
      · intro u1 u2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
      · intro s u1 _ h1; rw [inner_smul_left, h1, mul_zero]
    rw [hAV_span, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  have hfromB_surj : ∀ f ∈ F0, ∃ b ∈ BV, fromB b = f := fun f hf => by
    obtain ⟨hf_mem, hfx0⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf_supp, _, L, c, hLc⟩ := mem_boolAffineForms.mp hf_mem
    -- Represent `L|_V` as inner product with `b = proj_V(wL) ∈ V`
    let wL : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1))
    let b : ↥V := V.orthogonalProjectionOnto wL
    have hb_ip : ∀ w : ↥V, ⟪w, b⟫ = L (w : EuclideanSpace ℝ (Fin r)) := fun w => by
      have h1 : ⟪w, b⟫ = ⟪(w : EuclideanSpace ℝ (Fin r)), wL⟫ := by
        change ⟪(w : EuclideanSpace ℝ (Fin r)), V.starProjection wL⟫ = _
        rw [real_inner_comm (V.starProjection wL), V.inner_starProjection_left_eq_right,
            V.starProjection_eq_self_iff.mpr w.2, real_inner_comm]
      rw [h1]
      conv_rhs => rw [euclideanSpace_eq_sum_single (w : EuclideanSpace ℝ (Fin r))]
      rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, wL, mul_comm]
    have hc_eq : L (boolToReal x0) + c = 0 := by simpa [hfx0] using hLc x0 hx0
    have hval : ∀ (x : Fin r → Bool) (hx : x ∈ X), ⟪(⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hx))⟩ : ↥V), b⟫ = if f x then (1 : ℝ) else 0 := fun x hx => by
      rw [hb_ip]; change L (boolToReal x - boolToReal x0) = _
      rw [map_sub]; linarith [hLc x hx, hc_eq]
    have hb_mem : b ∈ BV := (hBV_iff b).mpr fun a ha => by
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      rw [hval x hx]; cases f x <;> simp
    refine ⟨b, hb_mem, ?_⟩
    funext x
    by_cases hx : x ∈ X
    · simp only [fromB, hx, ↓reduceDIte, hval x hx]
      cases f x <;> norm_num
    · simp [fromB, hx, hf_supp x hx]
  have hF0_card : F0.card = BV.card := by
    have heq : F0 = BV.image fromB := by
      ext f; constructor
      · intro hf; obtain ⟨b, hb, rfl⟩ := hfromB_surj f hf; exact Finset.mem_image_of_mem _ hb
      · intro hf; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf; exact hfromB_mem b hb
    rw [heq, Finset.card_image_of_injOn hfromB_inj]
  -- Complement bijection `F1 ↔ F0.erase 0`!
  let flipOnX : ((Fin r → Bool) → Bool) → ((Fin r → Bool) → Bool) := fun f x =>
    if x ∈ X then !(f x) else false
  have hF1_card : F1.card = BV.card - 1 := by
    have hsub : F1.image flipOnX = F0.erase (fun _ => false) := by
      ext g; constructor
      · intro hg
        obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hf_mem, hfx0⟩ := Finset.mem_filter.mp hf1
        obtain ⟨_, hnot_all, L, c, hLc⟩ := mem_boolAffineForms.mp hf_mem
        rw [Finset.mem_erase]
        refine ⟨fun heq => hnot_all ⟨x0, hx0⟩ fun y hy => ?_, ?_⟩
        · have hy0 := congrFun heq y; simp [flipOnX, hy] at hy0; exact hy0
        · rw [Finset.mem_filter, mem_boolAffineForms]
          refine ⟨⟨fun x hx => by simp [flipOnX, hx],
            fun _ hall => by have := hall x0 hx0; simp [flipOnX, hx0, hfx0] at this,
            ⟨-L, 1 - c, fun x hx => ?_⟩⟩, by simp [flipOnX, hx0, hfx0]⟩
          simp only [LinearMap.neg_apply, flipOnX, hx, ↓reduceIte]
          have := hLc x hx; cases hfx : f x <;> simp [hfx] at this ⊢ <;> linarith
      · intro hg
        obtain ⟨hg_ne0, hg0⟩ := Finset.mem_erase.mp hg
        obtain ⟨hg_mem, hgx0⟩ := Finset.mem_filter.mp hg0
        obtain ⟨hg_supp, _, L, c, hLc⟩ := mem_boolAffineForms.mp hg_mem
        refine Finset.mem_image.mpr ⟨flipOnX g, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_boolAffineForms]
          refine ⟨⟨fun x hx => by simp [flipOnX, hx],
            fun _ hall => hg_ne0 (funext fun x => ?_),
            ⟨-L, 1 - c, fun x hx => ?_⟩⟩, by simp [flipOnX, hx0, hgx0]⟩
          · by_cases hx : x ∈ X
            · have := hall x hx; simp [flipOnX, hx] at this; exact this
            · exact hg_supp x hx
          · simp only [LinearMap.neg_apply, flipOnX, hx, ↓reduceIte]
            have := hLc x hx; cases hgx : g x <;> simp [hgx] at this ⊢ <;> linarith
        · funext x; by_cases hx : x ∈ X
          · simp [flipOnX, hx]
          · simp [flipOnX, hx, hg_supp x hx]
    have hflip_inj : Set.InjOn flipOnX (F1 : Set _) := fun f1 hf1 f2 hf2 heq => by
      have hs1 := (mem_boolAffineForms.mp (Finset.mem_filter.mp hf1).1).1
      have hs2 := (mem_boolAffineForms.mp (Finset.mem_filter.mp hf2).1).1
      funext x
      by_cases hx : x ∈ X
      · have := congrFun heq x; simp [flipOnX, hx] at this; exact this
      · rw [hs1 x hx, hs2 x hx]
    have h0F0 : (fun _ : Fin r → Bool => false) ∈ F0 :=
      Finset.mem_filter.mpr ⟨zero_mem_boolAffineForms X, rfl⟩
    rw [← Finset.card_image_of_injOn hflip_inj, hsub, Finset.card_erase_of_mem h0F0, hF0_card]
  have hBV_pos : 1 ≤ BV.card := Finset.card_pos.mpr ⟨0, h0BV⟩
  have hBV_le_pow : BV.card ≤ 2 ^ d := by
    rw [← hdimV]
    refine (slice_dual_card_le AV BV hAV_span ?_ (fun b hb => ⟨1, Or.inl rfl, fun a ha => hbin a ha b hb⟩)).trans
      (Nat.pow_le_pow_right (by norm_num) (affineDim_le_finrank BV))
    intro b hb hb0 hnb
    have h1 : ∀ a ∈ AV, ⟪a, b⟫ = 0 := fun a ha => by
      rcases hbin a ha b hb with h | h <;> rcases hbin a ha (-b) hnb with h' | h'
      · exact h
      · rw [inner_neg_right, h] at h'; norm_num at h'
      · rw [inner_neg_right, h] at h'; norm_num at h'
      · rw [inner_neg_right, h] at h'; norm_num at h'
    have horth : b ∈ (Submodule.span ℝ (AV : Set ↥V))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, b⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro a ha; exact h1 a (Finset.mem_coe.mp ha)
      · simp
      · intro u1 u2 _ _ h1' h2'; rw [inner_add_left, h1', h2', add_zero]
      · intro s u1 _ h1'; rw [inner_smul_left, h1', mul_zero]
    rw [hAV_span, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact hb0 horth
  have hKW : X.card * BV.card ≤ (d + 1) * 2 ^ d := by
    rw [← hAV_card]
    exact binaryScalarProduct_le d hdimV AV BV hAV_span hBV_span hbin
  refine ⟨BV.card, hBV_pos, by omega, hBV_le_pow, hKW, fun hX_ge => ?_⟩
  by_cases hB_le : BV.card ≤ d + 1
  · exact Or.inl hB_le
  · right; rw [← hAV_card]
    exact binaryScalarProduct_stability d hdimV AV BV hAV_span hBV_span hbin (by omega) (by omega)

/-! ## 3. Coordinate-Projection Isomorphism onto `{0, 1}^d` and `B_d` Symmetry -/

/-- Every finite `X ⊆ (Fin r → Bool)` of affine rank `d` projects via `d` coordinates
isomorphically onto a full-rank subset `X_cube ⊆ (Fin d → Bool)`, preserving all subgroup
ranks and inducing a restriction-compatible bijection on `boolAffineForms`. -/
theorem exists_cube_iso_of_boolAffineRank {r : ℕ} (X : Finset (Fin r → Bool))
    (hX : X.Nonempty) :
    let d := boolAffineRank X
    ∃ (idx : Fin d → Fin r),
      let proj : (Fin r → Bool) → (Fin d → Bool) := fun x j => x (idx j)
      Set.InjOn proj (X : Set _) ∧
      boolAffineRank (X.image proj) = d ∧
      (∀ Y ⊆ X, boolAffineRank (Y.image proj) = boolAffineRank Y) ∧
      (∀ g : (Fin d → Bool) → Bool, IsBoolAffineForm (X.image proj) g ↔
        IsBoolAffineForm X (fun x => g (proj x))) ∧
      (∃ e : {g // g ∈ boolAffineForms (X.image proj)} ≃ {f // f ∈ boolAffineForms X},
        ∀ (Y : Finset (Fin r → Bool)), Y ⊆ X →
        ∀ (g : {g // g ∈ boolAffineForms (X.image proj)}) (x : Fin r → Bool),
          x ∈ Y → (canonForm Y (e g).1) x = (canonForm (Y.image proj) g.1) (proj x)) := by
  classical
  intro d
  obtain ⟨x0, hx0⟩ := hX
  let tr : (Fin r → Bool) → EuclideanSpace ℝ (Fin r) := fun x => boolToReal x - boolToReal x0
  let At : Finset (EuclideanSpace ℝ (Fin r)) := X.image tr
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := Submodule.span ℝ (At : Set _)
  have h0At : (0 : EuclideanSpace ℝ (Fin r)) ∈ At := Finset.mem_image.mpr ⟨x0, hx0, sub_self _⟩
  have hdimV : Module.finrank ℝ V = d := by
    have htr : At = (X.image boolToReal).image (fun v => v - boolToReal x0) := by
      ext v; simp [At, tr]
    have h1 : affineDim At = d := by
      rw [htr]; exact affineDim_translate (X.image boolToReal) (boolToReal x0)
    rwa [affineDim_eq_finrank_span_of_zero_mem h0At] at h1
  -- Coordinate functionals `coord i : ↥V →ₗ[ℝ] ℝ` span `Module.Dual ℝ ↥V`!
  let coord : Fin r → (↥V →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun v => (v : EuclideanSpace ℝ (Fin r)) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspan_dual : Submodule.span ℝ (Set.range coord) = ⊤ := by
    -- By dual finrank, show any `v ∈ V` annihilated by all `coord i` is `0`
    have hker : ∀ v : ↥V, (∀ i : Fin r, coord i v = 0) → v = 0 := fun v hv => by
      ext i; exact hv i
    -- Use `Module.Dual`: `span (range coord) = ⊤` since `eval : ↥V →ₗ[ℝ] (Fin r → ℝ)` is injective
    -- Equivalently, construct `b_i ∈ ↥V` via `V.orthogonalProjectionOnto (EuclideanSpace.single i 1)`
    -- and extract a `d`-element basis of `↥V` from `{b_i}`!
    let ev : ↥V →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun v i => coord i v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_inj : Function.Injective ev := fun u v huv =>
      sub_eq_zero.mp (hker (u - v) fun i => sub_eq_zero.mpr (congrFun huv i))
    -- Dual of an injective map between finite-dim spaces is surjective: `f ↦ f ∘ ev`!
    -- Even simpler: work directly with `coordVec i := V.orthogonalProjectionOnto (single i 1)`!
    rw [eq_top_iff]; intro φ _
    let Lφ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ := φ.comp V.orthogonalProjectionOnto.toLinearMap
    let wφ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i => Lφ (EuclideanSpace.single i 1))
    let v0 : ↥V := V.orthogonalProjectionOnto wφ
    have hv0 : ∀ w : ↥V, ⟪v0, w⟫ = φ w := fun w => by
      have h1 : ⟪v0, w⟫ = ⟪wφ, (w : EuclideanSpace ℝ (Fin r))⟫ := by
        change ⟪V.starProjection wφ, (w : EuclideanSpace ℝ (Fin r))⟫ = _
        rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr w.2]
      rw [h1]
      have hLφ_w : Lφ (w : EuclideanSpace ℝ (Fin r)) = φ w := by
        change φ (V.orthogonalProjectionOnto (w : EuclideanSpace ℝ (Fin r))) = φ w
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      rw [← hLφ_w]
      conv_rhs => rw [euclideanSpace_eq_sum_single (w : EuclideanSpace ℝ (Fin r))]
      rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, wφ]
    have hv0_eq : φ = ∑ i : Fin r, ((v0 : EuclideanSpace ℝ (Fin r)) i) • coord i := by
      ext w
      rw [← hv0 w, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      change ⟪(v0 : EuclideanSpace ℝ (Fin r)), (w : EuclideanSpace ℝ (Fin r))⟫ =
        ∑ i : Fin r, (v0 : EuclideanSpace ℝ (Fin r)) i * (w : EuclideanSpace ℝ (Fin r)) i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hv0_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Extract a basis of `Module.Dual ℝ ↥V` from `Set.range coord`!
  obtain ⟨s, hs_sub, hsp_s, hli_s⟩ := exists_linearIndependent ℝ (Set.range coord)
  have hsp_top : Submodule.span ℝ s = ⊤ := hsp_s.trans hspan_dual
  have hs_fin : s.Finite := (Set.finite_range coord).subset hs_sub
  have hs_card : hs_fin.toFinset.card = d := by
    let _ : Fintype s := hs_fin.fintype
    have h1 := finrank_span_eq_card hli_s
    rw [Subtype.range_coe_subtype] at h1
    change Module.finrank ℝ (Submodule.span ℝ s) = Fintype.card s at h1
    rw [hsp_top, finrank_top, Subspace.dual_finrank_eq, hdimV] at h1
    have h2 : Fintype.card s = hs_fin.toFinset.card := (Set.Finite.card_toFinset hs_fin).symm
    omega
  -- Map `Fin d ≃ hs_fin.toFinset` and pick `idx : Fin d → Fin r`
  let eqv : Fin d ≃ hs_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  have hchoose : ∀ j : Fin d, ∃ i : Fin r, coord i = (eqv j).1 := fun j =>
    hs_sub (hs_fin.mem_toFinset.mp (eqv j).2)
  choose idx hidx using hchoose
  let proj : (Fin r → Bool) → (Fin d → Bool) := fun x j => x (idx j)
  -- Define linear map `P : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)`
  let P : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun j => v (idx j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP_bool : ∀ x : Fin r → Bool, P (boolToReal x) = boolToReal (proj x) := fun x => by
    ext j; rfl
  -- Show `P` is injective on `V`!
  have hP_inj_V : ∀ v ∈ V, P v = 0 → v = 0 := fun v hv hPv => by
    have hcoord_s : ∀ φ ∈ s, φ ⟨v, hv⟩ = 0 := fun φ hφ => by
      have hφ' : φ ∈ hs_fin.toFinset := hs_fin.mem_toFinset.mpr hφ
      let j := eqv.symm ⟨φ, hφ'⟩
      have hj : coord (idx j) = φ := by
        rw [hidx j]; simp [j]
      rw [← hj]
      exact congrArg (fun w : EuclideanSpace ℝ (Fin d) => w j) hPv
    have hall_dual : ∀ φ : Module.Dual ℝ ↥V, φ ⟨v, hv⟩ = 0 := fun φ => by
      have hφ_mem : φ ∈ Submodule.span ℝ s := hsp_top ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun ψ _ => ψ ⟨v, hv⟩ = 0) hcoord_s (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h1 => by simp [h1]) hφ_mem
    have hself' := hall_dual (innerSL ℝ (⟨v, hv⟩ : ↥V)).toLinearMap
    have h0 : (⟨v, hv⟩ : ↥V) = 0 := inner_self_eq_zero.mp hself'
    exact congrArg Subtype.val h0
  -- Hence `P|_V : ↥V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)` is a linear equivalence!
  have hPV_inj : Function.Injective (P.comp V.subtype) := fun u w h => by
    have h0 : P ((u - w : ↥V) : EuclideanSpace ℝ (Fin r)) = 0 := by
      change P (u.1 - w.1) = 0; rw [map_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (Subtype.ext (hP_inj_V _ (u - w).2 h0))
  have hfin_eq : Module.finrank ℝ ↥V = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hdimV, finrank_euclideanSpace_fin]
  let eV : ↥V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofBijective (P.comp V.subtype)
      ⟨hPV_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hPV_inj⟩
  -- 1. Injectivity of `proj` on `X`
  have hproj_inj : Set.InjOn proj (X : Set _) := fun x hx y hy hxy => by
    have hxV : tr x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
    have hyV : tr y ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
    have hdiffV : boolToReal x - boolToReal y ∈ V := by
      have heq : boolToReal x - boolToReal y = tr x - tr y := by dsimp only [tr]; abel
      rw [heq]; exact V.sub_mem hxV hyV
    have hP0 : P (boolToReal x - boolToReal y) = 0 := by
      rw [map_sub, hP_bool, hP_bool, hxy, sub_self]
    exact boolToReal_injective (sub_eq_zero.mp (hP_inj_V _ hdiffV hP0))
  -- 2. Subgroup rank preservation
  have hrank_pres : ∀ Y ⊆ X, boolAffineRank (Y.image proj) = boolAffineRank Y := fun Y hYX => by
    have himg : (Y.image proj).image boolToReal = (Y.image boolToReal).image P := by
      ext w; simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨boolToReal x, ⟨x, hx, rfl⟩, hP_bool x⟩
      · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨proj x, ⟨x, hx, rfl⟩, (hP_bool x).symm⟩
    have hvs_le : vectorSpan ℝ ((Y.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) ≤ V := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      show boolToReal xa - boolToReal xb ∈ V
      have heq : boolToReal xa - boolToReal xb = tr xa - tr xb := by dsimp only [tr]; abel
      rw [heq]
      exact V.sub_mem (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hYX hxa))))
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hYX hxb))))
    unfold boolAffineRank affineDim
    rw [himg]
    have hmap : vectorSpan ℝ (((Y.image boolToReal).image P : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
        Submodule.map P (vectorSpan ℝ ((Y.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))) := by
      rw [Finset.coe_image]
      simpa [LinearMap.coe_toAffineMap] using
        (AffineMap.map_vectorSpan (s := ((Y.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))) P.toAffineMap).symm
    rw [hmap]
    let U := vectorSpan ℝ ((Y.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))
    let PU : U →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := P.domRestrict U
    have hPU_inj : Function.Injective PU := fun u w h => by
      have h0 : P (u.1 - w.1) = 0 := by rw [map_sub, sub_eq_zero]; exact h
      exact Subtype.ext (sub_eq_zero.mp (hP_inj_V _ (hvs_le (U.sub_mem u.2 w.2)) h0))
    have hrg : LinearMap.range PU = Submodule.map P U := by
      ext z; simp [PU]
    rw [← hrg]
    exact (LinearEquiv.ofInjective PU hPU_inj).symm.finrank_eq
  -- 3. `IsBoolAffineForm` equivalence
  have haff_iff : ∀ g : (Fin d → Bool) → Bool,
      IsBoolAffineForm (X.image proj) g ↔ IsBoolAffineForm X (fun x => g (proj x)) := fun g => by
    constructor
    · rintro ⟨L, c, hLc⟩
      refine ⟨L.comp P, c, fun x hx => ?_⟩
      simpa [hP_bool x] using hLc (proj x) (Finset.mem_image_of_mem _ hx)
    · rintro ⟨L, c, hLc⟩
      -- Push `L|_V` through `eV.symm` to `EuclideanSpace ℝ (Fin d)`!
      let L' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (L.comp V.subtype).comp eV.symm.toLinearMap
      let c' : ℝ := L (boolToReal x0) + c - L' (boolToReal (proj x0))
      refine ⟨L', c', fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have htx : tr x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      have heV_tx : eV ⟨tr x, htx⟩ = boolToReal (proj x) - boolToReal (proj x0) := by
        change P (boolToReal x - boolToReal x0) = _
        rw [map_sub, hP_bool, hP_bool]
      have hL'_diff : L' (boolToReal (proj x) - boolToReal (proj x0)) = L (tr x) := by
        rw [← heV_tx]; dsimp only [L']
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          Submodule.coe_subtype]
      rw [map_sub] at hL'_diff
      have hLtx : L (tr x) = L (boolToReal x) - L (boolToReal x0) := map_sub L _ _
      linarith [hLc x hx]
  -- 4. Bijection on `boolAffineForms` compatible with all subgroup restrictions!
  let fwd : {g // g ∈ boolAffineForms (X.image proj)} → {f // f ∈ boolAffineForms X} := fun g =>
    ⟨canonForm X (fun x => g.1 (proj x)),
      canonForm_mem_boolAffineForms ((haff_iff g.1).mp (mem_boolAffineForms.mp g.2).2.2)⟩
  have hfwd_on_X : ∀ (g : {g // g ∈ boolAffineForms (X.image proj)}) (x : Fin r → Bool),
      x ∈ X → (fwd g).1 x = g.1 (proj x) := fun g x hx => by
    have hg := mem_boolAffineForms.mp g.2
    have hnot : ¬ ∀ y ∈ X, g.1 (proj y) = true := fun hall =>
      hg.2.1 ⟨proj x0, Finset.mem_image_of_mem _ hx0⟩ fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hall y hy
    simp only [fwd, canonForm, hx, hnot, ↓reduceIte]
  have hfwd_inj : Function.Injective fwd := fun g1 g2 h => by
    have hg1 := mem_boolAffineForms.mp g1.2
    have hg2 := mem_boolAffineForms.mp g2.2
    apply Subtype.ext; funext z
    by_cases hz : z ∈ X.image proj
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have h1 := congrFun (congrArg Subtype.val h) x
      rw [hfwd_on_X g1 x hx, hfwd_on_X g2 x hx] at h1; exact h1
    · rw [hg1.1 z hz, hg2.1 z hz]
  have hfwd_surj : Function.Surjective fwd := fun f => by
    have hf := mem_boolAffineForms.mp f.2
    let g0 : (Fin d → Bool) → Bool := fun z =>
      if h : ∃ x ∈ X, proj x = z then f.1 h.choose else false
    have hg0_proj : ∀ x ∈ X, g0 (proj x) = f.1 x := fun x hx => by
      have hex : ∃ y ∈ X, proj y = proj x := ⟨x, hx, rfl⟩
      simp only [g0, hex, ↓reduceDIte]
      have hchoose := hex.choose_spec
      rw [hproj_inj hchoose.1 hx hchoose.2]
    have hg0_aff : IsBoolAffineForm (X.image proj) g0 :=
      (haff_iff g0).mpr (by
        obtain ⟨L, c, hLc⟩ := hf.2.2
        exact ⟨L, c, fun x hx => by
          change L (boolToReal x) + c = if g0 (proj x) then 1 else 0
          rw [hg0_proj x hx]; exact hLc x hx⟩)
    let gc : {g // g ∈ boolAffineForms (X.image proj)} :=
      ⟨canonForm (X.image proj) g0, canonForm_mem_boolAffineForms hg0_aff⟩
    refine ⟨gc, Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : x ∈ X
    · rw [hfwd_on_X gc x hx]
      have hnot : ¬ ∀ z ∈ X.image proj, g0 z = true := fun hall =>
        hf.2.1 ⟨x0, hx0⟩ fun y hy => by
          rw [← hg0_proj y hy]; exact hall (proj y) (Finset.mem_image_of_mem _ hy)
      simp only [gc, canonForm, Finset.mem_image_of_mem _ hx, hnot, ↓reduceIte, hg0_proj x hx]
    · have hfs := (mem_boolAffineForms.mp (fwd gc).2).1
      rw [hfs x hx, hf.1 x hx]
  refine ⟨idx, hproj_inj, by rw [hrank_pres X Subset.rfl], hrank_pres, haff_iff,
    ⟨Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩, fun Y hYX g x hxY => ?_⟩⟩
  change (canonForm Y (fwd g).1) x = (canonForm (Y.image proj) g.1) (proj x)
  have hxIm : proj x ∈ Y.image proj := Finset.mem_image_of_mem _ hxY
  simp only [canonForm, hxY, hxIm, ↓reduceIte]
  have heq_all : (∀ y ∈ Y, (fwd g).1 y = true) ↔ (∀ z ∈ Y.image proj, g.1 z = true) := by
    constructor
    · intro h z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [← hfwd_on_X g y (hYX hy)]; exact h y hy
    · intro h y hy
      rw [hfwd_on_X g y (hYX hy)]; exact h (proj y) (Finset.mem_image_of_mem _ hy)
  by_cases hA : ∀ y ∈ Y, (fwd g).1 y = true
  · rw [if_pos hA, if_pos (heq_all.mp hA)]
  · rw [if_neg hA, if_neg (mt heq_all.mpr hA), hfwd_on_X g x (hYX hxY)]

/-- Hypercube symmetry in `B_d`: signed coordinate permutation `(σ, flip)` on `Fin d → Bool`. -/
def hypercubeSymm {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun x j := xor (x (σ.symm j)) (flip j)
  invFun y i := xor (y (σ i)) (flip (σ i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

lemma hypercubeSymm_boolAffineRank {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (X : Finset (Fin d → Bool)) :
    boolAffineRank (X.image (hypercubeSymm σ flip)) = boolAffineRank X := by
  -- `boolToReal (hypercubeSymm σ flip x) = L (boolToReal x) + shift`, with `L` invertible!
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun j => if flip j then -v (σ.symm j) else v (σ.symm j))
      map_add' := fun u v => by ext j; by_cases h : flip j <;> (simp [h]; try ring)
      map_smul' := fun r v => by ext j; cases flip j <;> simp }
  let shift : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j => if flip j then (1 : ℝ) else 0)
  have hL_inj : Function.Injective L := fun u v huv => by
    ext i
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w (σ i)) huv
    cases hfl : flip (σ i) <;> simp [L, hfl] at hj ⊢ <;> exact hj
  have haff : ∀ x : Fin d → Bool, boolToReal (hypercubeSymm σ flip x) = L (boolToReal x) + shift := fun x => by
    ext j
    change (if xor (x (σ.symm j)) (flip j) then (1 : ℝ) else 0) =
      (if flip j then -(if x (σ.symm j) then (1 : ℝ) else 0) else (if x (σ.symm j) then 1 else 0)) +
      (if flip j then 1 else 0)
    cases x (σ.symm j) <;> cases flip j <;> norm_num
  have himg : (X.image (hypercubeSymm σ flip)).image boolToReal =
      ((X.image boolToReal).image L).image (fun v => v - (-shift)) := by
    ext w; simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨L (boolToReal x), ⟨boolToReal x, ⟨x, hx, rfl⟩, rfl⟩, by rw [sub_neg_eq_add, haff]⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hypercubeSymm σ flip x, ⟨x, hx, rfl⟩, by rw [haff, sub_neg_eq_add]⟩
  unfold boolAffineRank
  rw [himg, affineDim_translate]
  unfold affineDim
  have hmap : vectorSpan ℝ (((X.image boolToReal).image L : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      Submodule.map L (vectorSpan ℝ ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [Finset.coe_image]
    simpa [LinearMap.coe_toAffineMap] using
      (AffineMap.map_vectorSpan (s := ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) L.toAffineMap).symm
  rw [hmap]
  exact (Submodule.equivMapOfInjective L hL_inj
    (vectorSpan ℝ ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))).finrank_eq.symm

lemma hypercubeSymm_isBoolAffineForm {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (X : Finset (Fin d → Bool)) (g : (Fin d → Bool) → Bool) :
    IsBoolAffineForm (X.image (hypercubeSymm σ flip)) g ↔
      IsBoolAffineForm X (fun x => g (hypercubeSymm σ flip x)) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun j => if flip j then -v (σ.symm j) else v (σ.symm j))
      map_add' := fun u v => by ext j; by_cases h : flip j <;> (simp [h]; try ring)
      map_smul' := fun r v => by ext j; cases flip j <;> simp }
  let Linv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => if flip (σ i) then -v (σ i) else v (σ i))
      map_add' := fun u v => by ext i; by_cases h : flip (σ i) <;> (simp [h]; try ring)
      map_smul' := fun r v => by ext i; cases flip (σ i) <;> simp }
  let shift : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j => if flip j then (1 : ℝ) else 0)
  have haff : ∀ x : Fin d → Bool, boolToReal (hypercubeSymm σ flip x) = L (boolToReal x) + shift := fun x => by
    ext j
    change (if xor (x (σ.symm j)) (flip j) then (1 : ℝ) else 0) =
      (if flip j then -(if x (σ.symm j) then (1 : ℝ) else 0) else (if x (σ.symm j) then 1 else 0)) +
      (if flip j then 1 else 0)
    cases x (σ.symm j) <;> cases flip j <;> norm_num
  have hLinvL : ∀ v, Linv (L v) = v := fun v => by
    ext i; cases hfl : flip (σ i) <;> simp [L, Linv, hfl]
  constructor
  · rintro ⟨M, c, hMc⟩
    refine ⟨M.comp L, M shift + c, fun x hx => ?_⟩
    have h := hMc (hypercubeSymm σ flip x) (Finset.mem_image_of_mem _ hx)
    rw [haff, map_add] at h
    simpa [add_assoc] using h
  · rintro ⟨M, c, hMc⟩
    refine ⟨M.comp Linv, c - M (Linv shift), fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have h := hMc x hx
    simp only [LinearMap.comp_apply, haff, map_add, hLinvL]
    linarith

/-! ## 4. General Gibbs Variational Entropy Inequality -/

/-- Gibbs' inequality on any finite type: `finEntropy p ≤ - ∑ y, p y * Real.log (q y)`
whenever `p` is a probability distribution and `q` is a strictly positive probability distribution. -/
lemma gibbs_ineq {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1) :
    finEntropy p ≤ - ∑ a, p a * Real.log (q a) := by
  have hterm : ∀ a : α, shannonTerm (p a) + p a * Real.log (q a) ≤ q a - p a := fun a => by
    by_cases hpa : p a = 0
    · rw [hpa, shannonTerm, if_pos le_rfl, zero_mul, add_zero, sub_zero]
      exact (hq0 a).le
    · have hpos : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm hpa)
      rw [shannonTerm, if_neg (not_le.mpr hpos)]
      have hratio : 0 < q a / p a := div_pos (hq0 a) hpos
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (hq0 a).ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hdiv : p a * (q a / p a - 1) = q a - p a := by field_simp [hpos.ne']
      linarith
  have hsum : ∑ a : α, (shannonTerm (p a) + p a * Real.log (q a)) ≤ ∑ a : α, (q a - p a) :=
    Finset.sum_le_sum fun a _ => hterm a
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self] at hsum
  unfold finEntropy; linarith

/-- **Variational Entropy-to-Partition-Function Inequality**: for any probability law `p` on `Y`,
projections `π j : Y → Z j`, nonnegative weights `w j ≥ 0`, and strictly positive trial laws
`q j` on `Z j`,
`H(p) + ∑_j w_j H((π_j)_* p) ≤ log (∑_y ∏_j q_j(π_j y)^{-w_j})`. -/
theorem variational_entropy_le_log_sum {Y ι : Type*} [Fintype Y] [Fintype ι]
    {Z : ι → Type*} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]
    (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (π : ∀ j, Y → Z j) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (q : ∀ j, Z j → ℝ) (hq0 : ∀ j z, 0 < q j z) (hq1 : ∀ j, ∑ z, q j z = 1) :
    finEntropy p + ∑ j : ι, w j * finEntropy (pushforwardLaw p (π j)) ≤
      Real.log (∑ y : Y, ∏ j : ι, (q j (π j y)) ^ (-(w j))) := by
  -- 1. Bound each projected entropy via Gibbs' inequality
  have hproj : ∀ j : ι, finEntropy (pushforwardLaw p (π j)) ≤
      - ∑ y : Y, p y * Real.log (q j (π j y)) := fun j => by
    have hg := gibbs_ineq (pushforwardLaw_nonneg hp0 (π j)) (sum_pushforwardLaw p (π j) ▸ hp1)
      (hq0 j) (hq1 j)
    have hpush : ∑ z : Z j, pushforwardLaw p (π j) z * Real.log (q j z) =
        ∑ y : Y, p y * Real.log (q j (π j y)) := by
      unfold pushforwardLaw
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (π j y)]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rwa [hpush] at hg
  -- 2. Combine weights into Boltzmann trial distribution `r y = (∏_j q_j(π_j y)^{-w_j}) / Z_part`
  let φ : Y → ℝ := fun y => ∏ j : ι, (q j (π j y)) ^ (-(w j))
  have hφ_pos : ∀ y : Y, 0 < φ y := fun y =>
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hq0 j (π j y)) _
  have hY_ne : Nonempty Y := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : ∑ y : Y, p y = 0 := Finset.sum_eq_zero fun y _ => (IsEmpty.false y).elim
    linarith
  let Zpart : ℝ := ∑ y : Y, φ y
  have hZ_pos : 0 < Zpart := Finset.sum_pos (fun y _ => hφ_pos y) Finset.univ_nonempty
  let r : Y → ℝ := fun y => φ y / Zpart
  have hr_pos : ∀ y : Y, 0 < r y := fun y => div_pos (hφ_pos y) hZ_pos
  have hr_sum : ∑ y : Y, r y = 1 := by
    simp only [r, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hgibbs_r := gibbs_ineq hp0 hp1 hr_pos hr_sum
  have hlog_r : ∀ y : Y, Real.log (r y) =
      (- ∑ j : ι, w j * Real.log (q j (π j y))) - Real.log Zpart := fun y => by
    rw [show r y = φ y / Zpart from rfl, Real.log_div (hφ_pos y).ne' hZ_pos.ne']
    congr 1
    rw [show φ y = ∏ j : ι, (q j (π j y)) ^ (-(w j)) from rfl,
        Real.log_prod fun j _ => (Real.rpow_pos_of_pos (hq0 j (π j y)) _).ne']
    simp_rw [Real.log_rpow (hq0 _ _), neg_mul, Finset.sum_neg_distrib]
  have hr_expand : - ∑ y : Y, p y * Real.log (r y) =
      Real.log Zpart + ∑ j : ι, w j * (∑ y : Y, p y * Real.log (q j (π j y))) := by
    have h1 : ∑ y : Y, p y * Real.log (r y) =
        (- ∑ y : Y, ∑ j : ι, p y * (w j * Real.log (q j (π j y)))) - Real.log Zpart := by
      simp_rw [hlog_r, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
               mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    have hsw : ∀ j : ι, ∑ y : Y, p y * (w j * Real.log (q j (π j y))) =
        w j * ∑ y : Y, p y * Real.log (q j (π j y)) := fun j => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hsw]; ring
  have hsum_proj : ∑ j : ι, w j * finEntropy (pushforwardLaw p (π j)) ≤
      - ∑ j : ι, w j * (∑ y : Y, p y * Real.log (q j (π j y))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (hproj j) (hw j)
    linarith
  linarith

/-- Two-projection specialization of `variational_entropy_le_log_sum` with unit weights. -/
theorem variational_entropy_two {Y Z1 Z2 : Type*} [Fintype Y] [Fintype Z1] [Fintype Z2]
    [DecidableEq Z1] [DecidableEq Z2]
    (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (π1 : Y → Z1) (π2 : Y → Z2)
    (q1 : Z1 → ℝ) (hq10 : ∀ z, 0 < q1 z) (hq11 : ∑ z, q1 z = 1)
    (q2 : Z2 → ℝ) (hq20 : ∀ z, 0 < q2 z) (hq21 : ∑ z, q2 z = 1) :
    finEntropy p + finEntropy (pushforwardLaw p π1) + finEntropy (pushforwardLaw p π2) ≤
      Real.log (∑ y : Y, 1 / (q1 (π1 y) * q2 (π2 y))) := by
  have h1 : finEntropy (pushforwardLaw p π1) ≤ - ∑ y : Y, p y * Real.log (q1 (π1 y)) := by
    have hg := gibbs_ineq (pushforwardLaw_nonneg hp0 π1) (sum_pushforwardLaw p π1 ▸ hp1) hq10 hq11
    have heq : ∑ z, pushforwardLaw p π1 z * Real.log (q1 z) = ∑ y, p y * Real.log (q1 (π1 y)) := by
      unfold pushforwardLaw; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (π1 y)]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [heq] at hg
  have h2 : finEntropy (pushforwardLaw p π2) ≤ - ∑ y : Y, p y * Real.log (q2 (π2 y)) := by
    have hg := gibbs_ineq (pushforwardLaw_nonneg hp0 π2) (sum_pushforwardLaw p π2 ▸ hp1) hq20 hq21
    have heq : ∑ z, pushforwardLaw p π2 z * Real.log (q2 z) = ∑ y, p y * Real.log (q2 (π2 y)) := by
      unfold pushforwardLaw; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (π2 y)]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [heq] at hg
  let φ : Y → ℝ := fun y => 1 / (q1 (π1 y) * q2 (π2 y))
  have hφ_pos : ∀ y, 0 < φ y := fun y => div_pos one_pos (mul_pos (hq10 _) (hq20 _))
  have hY_ne : Nonempty Y := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : ∑ y : Y, p y = 0 := Finset.sum_eq_zero fun y _ => (IsEmpty.false y).elim
    linarith
  let Zpart : ℝ := ∑ y : Y, φ y
  have hZ_pos : 0 < Zpart := Finset.sum_pos (fun y _ => hφ_pos y) Finset.univ_nonempty
  have hgibbs_r := gibbs_ineq hp0 hp1 (fun y => div_pos (hφ_pos y) hZ_pos)
    (by simp_rw [← Finset.sum_div]; exact div_self hZ_pos.ne')
  have hlog_r : ∀ y, Real.log (φ y / Zpart) =
      -(Real.log (q1 (π1 y)) + Real.log (q2 (π2 y))) - Real.log Zpart := fun y => by
    rw [Real.log_div (hφ_pos y).ne' hZ_pos.ne', show φ y = (q1 (π1 y) * q2 (π2 y))⁻¹ by simp [φ],
        Real.log_inv, Real.log_mul (hq10 _).ne' (hq20 _).ne']
  have hr_eq : - ∑ y : Y, p y * Real.log (φ y / Zpart) =
      Real.log Zpart + ∑ y : Y, p y * Real.log (q1 (π1 y)) + ∑ y : Y, p y * Real.log (q2 (π2 y)) := by
    simp_rw [hlog_r, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
             mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
    ring
  linarith

/-! ## 5. Full-Rank Simplex 3-Projection Entropy Bound -/

private lemma simplex_all_boolAffine {r : ℕ} {X : Finset (Fin r → Bool)}
    (hX_ne : X.Nonempty) (hfull : boolAffineRank X = X.card - 1)
    (f : (Fin r → Bool) → Bool) : IsBoolAffineForm X f := by
  classical
  obtain ⟨x0, hx0⟩ := hX_ne
  let tr : (Fin r → Bool) → EuclideanSpace ℝ (Fin r) := fun x => boolToReal x - boolToReal x0
  let Xt := (X.erase x0).image tr
  let V := Submodule.span ℝ ((X.image tr : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin r)) ∈ X.image tr :=
    Finset.mem_image.mpr ⟨x0, hx0, sub_self _⟩
  have hdimV : Module.finrank ℝ V = X.card - 1 := by
    have htr : X.image tr = (X.image boolToReal).image (fun v => v - boolToReal x0) := by
      ext v; simp [tr]
    have h1 : affineDim (X.image tr) = X.card - 1 := by
      rw [htr, affineDim_translate]; exact hfull
    rwa [affineDim_eq_finrank_span_of_zero_mem h0_mem] at h1
  have htr_inj : Function.Injective tr := fun x y h => boolToReal_injective (sub_left_inj.mp h)
  have hcard_Xtr : (X.image tr).card = Module.finrank ℝ V + 1 := by
    rw [Finset.card_image_of_injective _ htr_inj, hdimV]
    have hpos := Finset.card_pos.mpr ⟨x0, hx0⟩; omega
  let AV : Finset ↥V := (X.image tr).attach.image
    (fun a => ⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩)
  have h0AV : (0 : ↥V) ∈ AV := Finset.mem_image.mpr ⟨⟨0, h0_mem⟩, Finset.mem_attach _ _, rfl⟩
  have hAV_sp : Submodule.span ℝ (AV : Set ↥V) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (AV : Set ↥V)) = V := by
      rw [Submodule.map_span]
      have hcoe : V.subtype '' (AV : Set ↥V) = ((X.image tr : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) := by
        ext z; simp only [AV, Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists]
        constructor
        · rintro ⟨z', _, ⟨a, ha, haz⟩, rfl⟩
          have : a = z' := congrArg (fun p : ↥V => (p : EuclideanSpace ℝ (Fin r))) haz
          exact this ▸ ha
        · rintro ⟨a, ha, rfl⟩
          have hm : tr a ∈ X.image tr := Finset.mem_image_of_mem _ ha
          exact ⟨tr a, Submodule.subset_span (Finset.mem_coe.mpr hm), ⟨tr a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      rw [hcoe]
    have hy' : (y : EuclideanSpace ℝ (Fin r)) ∈ Submodule.map V.subtype (Submodule.span ℝ (AV : Set ↥V)) := by
      rw [hmap]; exact y.2
    obtain ⟨z, hz, hzy⟩ := hy'
    exact (Subtype.ext hzy) ▸ hz
  have hAV_c : AV.card = Module.finrank ℝ ↥V + 1 := by
    have hinj : Function.Injective (fun a : {v // v ∈ X.image tr} =>
        (⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩ : ↥V)) :=
      fun x y h => Subtype.ext (congrArg (fun p : ↥V => (p : EuclideanSpace ℝ (Fin r))) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard_Xtr]
  obtain ⟨hli, hsp⟩ := basis_of_spanning_card_eq_add_one h0AV hAV_sp hAV_c
  have hsp_r : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : ↥((AV.erase 0 : Finset ↥V) : Set ↥V) → ↥V)) := by
    rw [Subtype.range_coe_subtype]; exact hsp.ge
  let bas := Module.Basis.mk hli hsp_r
  let vals : ↥((AV.erase 0 : Finset ↥V) : Set ↥V) → ℝ := fun a =>
    if h : ∃ x ∈ X, tr x = (a.1 : EuclideanSpace ℝ (Fin r)) then
      (if f h.choose then (1 : ℝ) else 0) - (if f x0 then (1 : ℝ) else 0)
    else 0
  let Lv : ↥V →ₗ[ℝ] ℝ := bas.constr ℝ vals
  let L : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ := Lv.comp V.orthogonalProjectionOnto.toLinearMap
  let c : ℝ := (if f x0 then (1 : ℝ) else 0) - L (boolToReal x0)
  refine ⟨L, c, fun x hx => ?_⟩
  have hL_diff : L (boolToReal x) - L (boolToReal x0) =
      Lv ⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩ := by
    rw [← map_sub]
    change Lv (V.orthogonalProjectionOnto (tr x)) = _
    have hmem : tr x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    have heq : V.orthogonalProjectionOnto (tr x) = ⟨tr x, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨tr x, hmem⟩
    rw [heq]
  have hval_x : Lv ⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩ =
      (if f x then (1 : ℝ) else 0) - (if f x0 then (1 : ℝ) else 0) := by
    by_cases hxeq : x = x0
    · subst hxeq
      have htr0 : (⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩ : ↥V) = 0 :=
        Subtype.ext (sub_self _)
      rw [htr0, map_zero, sub_self]
    · let aV : ↥V := ⟨tr x, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩
      have haV_ne0 : aV ≠ 0 := fun h0 => hxeq (htr_inj ((congrArg Subtype.val h0).trans (sub_self _).symm))
      have haV_mem : aV ∈ AV.erase 0 := Finset.mem_erase.mpr
        ⟨haV_ne0, Finset.mem_image.mpr ⟨⟨tr x, Finset.mem_image_of_mem _ hx⟩, Finset.mem_attach _ _, rfl⟩⟩
      let aIdx : ↥((AV.erase 0 : Finset ↥V) : Set ↥V) := ⟨aV, Finset.mem_coe.mpr haV_mem⟩
      have hbas_eq : aV = bas aIdx := by simp [bas, aIdx]
      change Lv aV = _
      rw [hbas_eq]
      change (bas.constr ℝ vals) (bas aIdx) = _
      rw [Module.Basis.constr_basis]
      have hex : ∃ y ∈ X, tr y = (aIdx.1 : EuclideanSpace ℝ (Fin r)) := ⟨x, hx, rfl⟩
      simp only [vals, hex, ↓reduceDIte]
      have hchoose_eq : hex.choose = x := htr_inj hex.choose_spec.2
      rw [hchoose_eq]
  dsimp only [c]; linarith

private lemma simplex_pair_fiber_card {r : ℕ} {X XL XR : Finset (Fin r → Bool)}
    (hpart : X = XL ∪ XR) (hdisj : Disjoint XL XR)
    (hXL_ne : XL.Nonempty) (hXR_ne : XR.Nonempty)
    (hall_aff : ∀ f : (Fin r → Bool) → Bool, IsBoolAffineForm X f)
    (gL : {f // f ∈ boolAffineForms XL}) (gR : {f // f ∈ boolAffineForms XR}) :
    let πL : {f // f ∈ boolAffineForms X} → {f // f ∈ boolAffineForms XL} :=
      fun f => ⟨canonForm XL f.1, canonForm_mem_boolAffineForms
        (by obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
            exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_left XR hx)⟩)⟩
    let πR : {f // f ∈ boolAffineForms X} → {f // f ∈ boolAffineForms XR} :=
      fun f => ⟨canonForm XR f.1, canonForm_mem_boolAffineForms
        (by obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
            exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_right XL hx)⟩)⟩
    let zL : {f // f ∈ boolAffineForms XL} := ⟨fun _ => false, zero_mem_boolAffineForms XL⟩
    let zR : {f // f ∈ boolAffineForms XR} := ⟨fun _ => false, zero_mem_boolAffineForms XR⟩
    (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR).card =
      if gL = zL ∧ gR = zR then 3
      else if gL = zL ∨ gR = zR then 2 else 1 := by
  classical
  intro πL πR zL zR
  have hXL_sub : XL ⊆ X := hpart ▸ Finset.subset_union_left
  have hXR_sub : XR ⊆ X := hpart ▸ Finset.subset_union_right
  have hX_ne : X.Nonempty := hXL_ne.mono hXL_sub
  -- Helper: glue a choice `bL ∈ Bool` (if `gL = zL`, constant value on `XL`) and `bR ∈ Bool`
  -- (if `gR = zR`, constant value on `XR`) into a unique element of `boolAffineForms X`!
  let glue : Bool → Bool → (Fin r → Bool) → Bool := fun cL cR x =>
    if x ∈ XL then (if gL = zL then cL else gL.1 x)
    else if x ∈ XR then (if gR = zR then cR else gR.1 x) else false
  have hglue_mem : ∀ cL cR : Bool,
      ¬ (gL = zL ∧ gR = zR ∧ cL = true ∧ cR = true) →
      glue cL cR ∈ boolAffineForms X := fun cL cR hnot11 => by
    rw [mem_boolAffineForms]
    refine ⟨fun x hx => by
      rw [hpart, Finset.mem_union, not_or] at hx; simp [glue, hx.1, hx.2], fun _ hall => ?_, hall_aff _⟩
    -- Show `glue cL cR` cannot be identically `true` on `X`!
    have hgL_props := mem_boolAffineForms.mp gL.2
    have hgR_props := mem_boolAffineForms.mp gR.2
    have hL_all : ∀ x ∈ XL, (if gL = zL then cL else gL.1 x) = true := fun x hx => by
      have := hall x (hXL_sub hx); simpa [glue, hx] using this
    have hR_all : ∀ x ∈ XR, (if gR = zR then cR else gR.1 x) = true := fun x hx => by
      have hnotL : x ∉ XL := Finset.disjoint_right.mp hdisj hx
      have := hall x (hXR_sub hx); simpa [glue, hnotL, hx] using this
    have hL_eq : gL = zL ∧ cL = true := by
      by_cases h : gL = zL
      · obtain ⟨x, hx⟩ := hXL_ne; exact ⟨h, by simpa [h] using hL_all x hx⟩
      · exfalso; exact hgL_props.2.1 hXL_ne fun x hx => by simpa [h] using hL_all x hx
    have hR_eq : gR = zR ∧ cR = true := by
      by_cases h : gR = zR
      · obtain ⟨x, hx⟩ := hXR_ne; exact ⟨h, by simpa [h] using hR_all x hx⟩
      · exfalso; exact hgR_props.2.1 hXR_ne fun x hx => by simpa [h] using hR_all x hx
    exact hnot11 ⟨hL_eq.1, hR_eq.1, hL_eq.2, hR_eq.2⟩
  have hglue_proj : ∀ cL cR hnot,
      πL ⟨glue cL cR, (hglue_mem cL cR hnot)⟩ = gL ∧
      πR ⟨glue cL cR, (hglue_mem cL cR hnot)⟩ = gR := fun cL cR hnot => by
    have hgL_p := mem_boolAffineForms.mp gL.2
    have hgR_p := mem_boolAffineForms.mp gR.2
    constructor
    · apply Subtype.ext; funext x
      change canonForm XL (glue cL cR) x = gL.1 x
      by_cases hx : x ∈ XL
      · by_cases hz : gL = zL
        · subst hz
          have hgl : ∀ y ∈ XL, glue cL cR y = cL := fun y hy => by simp [glue, hy]
          unfold canonForm; rw [if_pos hx]
          cases cL
          · have hnot : ¬ ∀ y ∈ XL, glue false cR y = true := fun h => by
              have := h x hx; rw [hgl x hx] at this; simp at this
            rw [if_neg hnot, hgl x hx]
          · have hall : ∀ y ∈ XL, glue true cR y = true := hgl
            rw [if_pos hall]
        · have hgl : ∀ y ∈ XL, glue cL cR y = gL.1 y := fun y hy => by simp [glue, hy, hz]
          have hnotall : ¬ ∀ y ∈ XL, glue cL cR y = true := fun hall =>
            hgL_p.2.1 hXL_ne fun y hy => by rw [← hgl y hy]; exact hall y hy
          unfold canonForm; rw [if_pos hx, if_neg hnotall, hgl x hx]
      · unfold canonForm; rw [if_neg hx, hgL_p.1 x hx]
    · apply Subtype.ext; funext x
      change canonForm XR (glue cL cR) x = gR.1 x
      by_cases hx : x ∈ XR
      · by_cases hz : gR = zR
        · subst hz
          have hgl : ∀ y ∈ XR, glue cL cR y = cR := fun y hy => by
            simp [glue, Finset.disjoint_right.mp hdisj hy, hy]
          unfold canonForm; rw [if_pos hx]
          cases cR
          · have hnot : ¬ ∀ y ∈ XR, glue cL false y = true := fun h => by
              have := h x hx; rw [hgl x hx] at this; simp at this
            rw [if_neg hnot, hgl x hx]
          · have hall : ∀ y ∈ XR, glue cL true y = true := hgl
            rw [if_pos hall]
        · have hgl : ∀ y ∈ XR, glue cL cR y = gR.1 y := fun y hy => by
            simp [glue, Finset.disjoint_right.mp hdisj hy, hy, hz]
          have hnotall : ¬ ∀ y ∈ XR, glue cL cR y = true := fun hall =>
            hgR_p.2.1 hXR_ne fun y hy => by rw [← hgl y hy]; exact hall y hy
          unfold canonForm; rw [if_pos hx, if_neg hnotall, hgl x hx]
      · unfold canonForm; rw [if_neg hx, hgR_p.1 x hx]
  -- Also every `f` in the fiber equals `glue cL cR` for the corresponding `(cL, cR)`!
  have hmem_eq_glue : ∀ f : {f // f ∈ boolAffineForms X}, πL f = gL → πR f = gR →
      ∃ (cL cR : Bool) (hnot : ¬ (gL = zL ∧ gR = zR ∧ cL = true ∧ cR = true)),
        (if gL = zL then True else cL = false) ∧ (if gR = zR then True else cR = false) ∧
        f = ⟨glue cL cR, (hglue_mem cL cR hnot)⟩ := fun f hL hR => by
    have hf_p := mem_boolAffineForms.mp f.2
    let cL : Bool := if gL = zL then decide (∀ y ∈ XL, f.1 y = true) else false
    let cR : Bool := if gR = zR then decide (∀ y ∈ XR, f.1 y = true) else false
    have hfL : ∀ x ∈ XL, f.1 x = if gL = zL then cL else gL.1 x := fun x hx => by
      have hfx : canonForm XL f.1 x = gL.1 x := congrFun (congrArg Subtype.val hL) x
      unfold canonForm at hfx; rw [if_pos hx] at hfx
      by_cases h : gL = zL
      · rw [if_pos h]; dsimp only [cL]; rw [if_pos h]
        by_cases hall : ∀ y ∈ XL, f.1 y = true
        · rw [decide_eq_true hall, hall x hx]
        · rw [decide_eq_false hall]; rw [if_neg hall] at hfx; rw [hfx, h]
      · rw [if_neg h]
        have hnotall : ¬ ∀ y ∈ XL, f.1 y = true := fun hall => by
          apply h; apply Subtype.ext; funext y
          have hy : canonForm XL f.1 y = gL.1 y := congrFun (congrArg Subtype.val hL) y
          unfold canonForm at hy
          by_cases hyL : y ∈ XL
          · rw [if_pos hyL, if_pos hall] at hy; exact hy.symm
          · rw [if_neg hyL] at hy; exact hy.symm
        rw [if_neg hnotall] at hfx; exact hfx
    have hfR : ∀ x ∈ XR, f.1 x = if gR = zR then cR else gR.1 x := fun x hx => by
      have hfx : canonForm XR f.1 x = gR.1 x := congrFun (congrArg Subtype.val hR) x
      unfold canonForm at hfx; rw [if_pos hx] at hfx
      by_cases h : gR = zR
      · rw [if_pos h]; dsimp only [cR]; rw [if_pos h]
        by_cases hall : ∀ y ∈ XR, f.1 y = true
        · rw [decide_eq_true hall, hall x hx]
        · rw [decide_eq_false hall]; rw [if_neg hall] at hfx; rw [hfx, h]
      · rw [if_neg h]
        have hnotall : ¬ ∀ y ∈ XR, f.1 y = true := fun hall => by
          apply h; apply Subtype.ext; funext y
          have hy : canonForm XR f.1 y = gR.1 y := congrFun (congrArg Subtype.val hR) y
          unfold canonForm at hy
          by_cases hyR : y ∈ XR
          · rw [if_pos hyR, if_pos hall] at hy; exact hy.symm
          · rw [if_neg hyR] at hy; exact hy.symm
        rw [if_neg hnotall] at hfx; exact hfx
    have hnot11 : ¬ (gL = zL ∧ gR = zR ∧ cL = true ∧ cR = true) := fun ⟨h1, h2, hcL, hcR⟩ =>
      hf_p.2.1 hX_ne fun x hx => by
        rw [hpart] at hx; rcases Finset.mem_union.mp hx with hxL | hxR
        · rw [hfL x hxL, if_pos h1, hcL]
        · rw [hfR x hxR, if_pos h2, hcR]
    refine ⟨cL, cR, hnot11, by dsimp only [cL]; split_ifs ; trivial,
            by dsimp only [cR]; split_ifs ; trivial, Subtype.ext (funext fun x => ?_)⟩
    by_cases hxL : x ∈ XL
    · simp [glue, hxL, hfL x hxL]
    · by_cases hxR : x ∈ XR
      · simp [glue, hxL, hxR, hfR x hxR]
      · have hxX : x ∉ X := by rw [hpart, Finset.mem_union]; tauto
        simp [glue, hxL, hxR, hf_p.1 x hxX]
  -- Now case split on `gL = zL` and `gR = zR` to count the exact elements of the fiber!
  obtain ⟨xL0, hxL0⟩ := hXL_ne
  obtain ⟨xR0, hxR0⟩ := hXR_ne
  have hxR0_notL : xR0 ∉ XL := Finset.disjoint_right.mp hdisj hxR0
  by_cases hL : gL = zL <;> by_cases hR : gR = zR
  · -- `(zL, zR)`: exact 3 elements `glue false false`, `glue true false`, `glue false true`
    rw [if_pos ⟨hL, hR⟩]
    let f00 : {f // f ∈ boolAffineForms X} := ⟨glue false false, (hglue_mem false false (by simp))⟩
    let f10 : {f // f ∈ boolAffineForms X} := ⟨glue true false, (hglue_mem true false (by simp))⟩
    let f01 : {f // f ∈ boolAffineForms X} := ⟨glue false true, (hglue_mem false true (by simp))⟩
    have hset : (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR) = {f00, f10, f01} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hfL, hfR⟩
        obtain ⟨cL, cR, hnot, _, _, rfl⟩ := hmem_eq_glue f hfL hfR
        cases cL <;> cases cR
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact (hnot ⟨hL, hR, rfl, rfl⟩).elim
      · rintro (rfl | rfl | rfl)
        · exact hglue_proj false false (by simp)
        · exact hglue_proj true false (by simp)
        · exact hglue_proj false true (by simp)
    have hne1 : f00 ≠ f10 := fun h => by
      have := congrFun (congrArg Subtype.val h) xL0; simp [f00, f10, glue, hxL0, hL] at this
    have hne2 : f00 ≠ f01 := fun h => by
      have := congrFun (congrArg Subtype.val h) xR0; simp [f00, f01, glue, hxR0_notL, hxR0, hR] at this
    have hne3 : f10 ≠ f01 := fun h => by
      have := congrFun (congrArg Subtype.val h) xL0; simp [f10, f01, glue, hxL0, hL] at this
    rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  · -- `(zL, gR ≠ zR)`: exact 2 elements `glue false false`, `glue true false`
    rw [if_neg (by tauto), if_pos (Or.inl hL)]
    let f00 : {f // f ∈ boolAffineForms X} := ⟨glue false false, (hglue_mem false false (by simp [hR]))⟩
    let f10 : {f // f ∈ boolAffineForms X} := ⟨glue true false, (hglue_mem true false (by simp [hR]))⟩
    have hset : (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR) = {f00, f10} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hfL, hfR⟩
        obtain ⟨cL, cR, _, _, hcR, rfl⟩ := hmem_eq_glue f hfL hfR
        simp only [hR, ↓reduceIte] at hcR; subst hcR
        cases cL
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact hglue_proj false false (by simp)
        · exact hglue_proj true false (by simp)
    have hne1 : f00 ≠ f10 := fun h => by
      have := congrFun (congrArg Subtype.val h) xL0; simp [f00, f10, glue, hxL0, hL] at this
    rw [hset, Finset.card_pair hne1]
  · -- `(gL ≠ zL, zR)`: exact 2 elements `glue false false`, `glue false true`
    rw [if_neg (by tauto), if_pos (Or.inr hR)]
    let f00 : {f // f ∈ boolAffineForms X} := ⟨glue false false, (hglue_mem false false (by simp [hL]))⟩
    let f01 : {f // f ∈ boolAffineForms X} := ⟨glue false true, (hglue_mem false true (by simp [hL]))⟩
    have hset : (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR) = {f00, f01} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hfL, hfR⟩
        obtain ⟨cL, cR, _, hcL, _, rfl⟩ := hmem_eq_glue f hfL hfR
        simp only [hL, ↓reduceIte] at hcL; subst hcL
        cases cR
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact hglue_proj false false (by simp)
        · exact hglue_proj false true (by simp)
    have hne1 : f00 ≠ f01 := fun h => by
      have := congrFun (congrArg Subtype.val h) xR0; simp [f00, f01, glue, hxR0_notL, hxR0, hR] at this
    rw [hset, Finset.card_pair hne1]
  · -- `(gL ≠ zL, gR ≠ zR)`: exact 1 element `glue false false`
    rw [if_neg (by tauto), if_neg (by tauto)]
    let f00 : {f // f ∈ boolAffineForms X} := ⟨glue false false, (hglue_mem false false (by simp [hL]))⟩
    have hset : (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR) = {f00} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hfL, hfR⟩
        obtain ⟨cL, cR, _, hcL, hcR, rfl⟩ := hmem_eq_glue f hfL hfR
        simp only [hL, hR, ↓reduceIte] at hcL hcR; subst hcL; subst hcR; rfl
      · rintro rfl; exact hglue_proj false false (by simp)
    rw [hset, Finset.card_singleton]

/-- **Full-rank simplex 3-projection bound** (used in `highranks.py` for `d = a + b - 1`):
if `X = XL ⊔ XR` (`|XL| = a ≥ 1`, `|XR| = b ≥ 1`) has full affine rank `a + b - 1`, then
for any probability law `p` on `boolAffineForms X` and any `0 < pL, pR < 1` (with `pL = 1`
allowed when `a = 1`, `pR = 1` allowed when `b = 1`),
`H(p) + H((π_L)_* p) + H((π_R)_* p) ≤ log (3/(pL*pR) + 2*nL^2/((1-pL)*pR) + 2*nR^2/(pL*(1-pR)) + nL^2*nR^2/((1-pL)*(1-pR)))`
where `nL = 2^a - 2` and `nR = 2^b - 2`. -/
theorem simplex_pair_entropy_bound {r : ℕ} {X XL XR : Finset (Fin r → Bool)}
    (hpart : X = XL ∪ XR) (hdisj : Disjoint XL XR)
    (ha : 1 ≤ XL.card) (hb : 1 ≤ XR.card)
    (hfull : boolAffineRank X = X.card - 1)
    (p : {f // f ∈ boolAffineForms X} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (pL pR : ℝ) (hpL0 : 0 < pL) (hpR0 : 0 < pR)
    (hpL1 : 2 ^ XL.card - 2 = 0 → pL = 1) (hpL_lt : 0 < 2 ^ XL.card - 2 → pL < 1)
    (hpR1 : 2 ^ XR.card - 2 = 0 → pR = 1) (hpR_lt : 0 < 2 ^ XR.card - 2 → pR < 1) :
    let πL : {f // f ∈ boolAffineForms X} → {f // f ∈ boolAffineForms XL} :=
      fun f => ⟨canonForm XL f.1, canonForm_mem_boolAffineForms
        (by obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
            exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_left XR hx)⟩)⟩
    let πR : {f // f ∈ boolAffineForms X} → {f // f ∈ boolAffineForms XR} :=
      fun f => ⟨canonForm XR f.1, canonForm_mem_boolAffineForms
        (by obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
            exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_right XL hx)⟩)⟩
    let nL : ℝ := ((2 ^ XL.card - 2 : ℕ) : ℝ)
    let nR : ℝ := ((2 ^ XR.card - 2 : ℕ) : ℝ)
    finEntropy p + finEntropy (pushforwardLaw p πL) + finEntropy (pushforwardLaw p πR) ≤
      Real.log (3 / (pL * pR) +
        (if 2 ^ XL.card - 2 = 0 then 0 else 2 * nL ^ 2 / ((1 - pL) * pR)) +
        (if 2 ^ XR.card - 2 = 0 then 0 else 2 * nR ^ 2 / (pL * (1 - pR))) +
        (if 2 ^ XL.card - 2 = 0 ∨ 2 ^ XR.card - 2 = 0 then 0 else nL ^ 2 * nR ^ 2 / ((1 - pL) * (1 - pR)))) := by
  classical
  intro πL πR nL nR
  -- First show `boolAffineForms S` has size `2^|S| - 1` for every nonempty `S ⊆ X` (actually every `f : S → Bool` is affine!).
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by rw [hpart, Finset.card_union_of_disjoint hdisj]; omega)
  have hXL_sub : XL ⊆ X := hpart ▸ Finset.subset_union_left
  have hXR_sub : XR ⊆ X := hpart ▸ Finset.subset_union_right
  have hall_aff : ∀ f : (Fin r → Bool) → Bool, IsBoolAffineForm X f := simplex_all_boolAffine hX_ne hfull
  -- Hence for any nonempty `S ⊆ X`, `boolAffineForms S` is ALL functions `S → Bool` except `const1`!
  have hcard_forms : ∀ (S : Finset (Fin r → Bool)), S.Nonempty → S ⊆ X →
      (boolAffineForms S).card = 2 ^ S.card - 1 := fun S hSne hSX => by
    let emb : ({x // x ∈ S} → Bool) → ((Fin r → Bool) → Bool) := fun g x =>
      if hx : x ∈ S then g ⟨x, hx⟩ else false
    have hemb_inj : Function.Injective emb := fun g1 g2 h => by
      funext ⟨x, hx⟩; have := congrFun h x; simpa [emb, hx] using this
    have himg : boolAffineForms S = (Finset.univ.erase (fun _ : {x // x ∈ S} => true)).image emb := by
      ext f; rw [mem_boolAffineForms, Finset.mem_image]
      constructor
      · rintro ⟨hsupp, hnotall, _⟩
        refine ⟨fun x => f x.1, Finset.mem_erase.mpr ⟨fun heq => hnotall hSne fun y hy =>
          congrFun heq ⟨y, hy⟩, Finset.mem_univ _⟩, ?_⟩
        funext x; by_cases hx : x ∈ S <;> simp [emb, hx, hsupp]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨fun x hx => by simp [emb, hx], fun _ hall => (Finset.mem_erase.mp hg).1 (funext fun ⟨y, hy⟩ => by
          simpa [emb, hy] using hall y hy), ?_⟩
        obtain ⟨L, c, hLc⟩ := hall_aff (emb g)
        exact ⟨L, c, fun x hx => hLc x (hSX hx)⟩
    rw [himg, Finset.card_image_of_injective _ hemb_inj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe]
  have hXL_ne : XL.Nonempty := Finset.card_pos.mp (by omega)
  have hXR_ne : XR.Nonempty := Finset.card_pos.mp (by omega)
  have hcardL : (boolAffineForms XL).card = 2 ^ XL.card - 1 := hcard_forms XL hXL_ne hXL_sub
  have hcardR : (boolAffineForms XR).card = 2 ^ XR.card - 1 := hcard_forms XR hXR_ne hXR_sub
  -- Zero element in `boolAffineForms XL` and `boolAffineForms XR`
  let zL : {f // f ∈ boolAffineForms XL} := ⟨fun _ => false, (zero_mem_boolAffineForms XL)⟩
  let zR : {f // f ∈ boolAffineForms XR} := ⟨fun _ => false, (zero_mem_boolAffineForms XR)⟩
  -- Define trial distributions `qL`, `qR`
  let qL : {f // f ∈ boolAffineForms XL} → ℝ := fun g =>
    if g = zL then pL else (1 - pL) / nL
  let qR : {f // f ∈ boolAffineForms XR} → ℝ := fun g =>
    if g = zR then pR else (1 - pR) / nR
  have hcard_otherL : (Finset.univ.erase zL : Finset {f // f ∈ boolAffineForms XL}).card = 2 ^ XL.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hcardL]; omega
  have hcard_otherR : (Finset.univ.erase zR : Finset {f // f ∈ boolAffineForms XR}).card = 2 ^ XR.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hcardR]; omega
  have hqL_pos : ∀ g, 0 < qL g := fun g => by
    dsimp only [qL]; split_ifs with h
    · exact hpL0
    · have hpos_nL : 0 < 2 ^ XL.card - 2 := by
        rw [← hcard_otherL]; exact Finset.card_pos.mpr ⟨g, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
      exact div_pos (sub_pos.mpr (hpL_lt hpos_nL)) (by dsimp only [nL]; exact_mod_cast hpos_nL)
  have hqR_pos : ∀ g, 0 < qR g := fun g => by
    dsimp only [qR]; split_ifs with h
    · exact hpR0
    · have hpos_nR : 0 < 2 ^ XR.card - 2 := by
        rw [← hcard_otherR]; exact Finset.card_pos.mpr ⟨g, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
      exact div_pos (sub_pos.mpr (hpR_lt hpos_nR)) (by dsimp only [nR]; exact_mod_cast hpos_nR)
  have hqL_sum : ∑ g, qL g = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zL)]
    have hz : qL zL = pL := if_pos rfl
    have hrest : ∑ g ∈ Finset.univ.erase zL, qL g = ∑ _g ∈ Finset.univ.erase zL, ((1 - pL) / nL) :=
      Finset.sum_congr rfl fun g hg => if_neg (Finset.mem_erase.mp hg).1
    rw [hz, hrest, Finset.sum_const, hcard_otherL, nsmul_eq_mul]
    by_cases hn0 : 2 ^ XL.card - 2 = 0
    · rw [hn0, Nat.cast_zero, zero_mul, add_zero, hpL1 hn0]
    · have hn_ne : nL ≠ 0 := by dsimp only [nL]; exact_mod_cast hn0
      change pL + nL * ((1 - pL) / nL) = 1
      field_simp [hn_ne]; ring
  have hqR_sum : ∑ g, qR g = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zR)]
    have hz : qR zR = pR := if_pos rfl
    have hrest : ∑ g ∈ Finset.univ.erase zR, qR g = ∑ _g ∈ Finset.univ.erase zR, ((1 - pR) / nR) :=
      Finset.sum_congr rfl fun g hg => if_neg (Finset.mem_erase.mp hg).1
    rw [hz, hrest, Finset.sum_const, hcard_otherR, nsmul_eq_mul]
    by_cases hn0 : 2 ^ XR.card - 2 = 0
    · rw [hn0, Nat.cast_zero, zero_mul, add_zero, hpR1 hn0]
    · have hn_ne : nR ≠ 0 := by dsimp only [nR]; exact_mod_cast hn0
      change pR + nR * ((1 - pR) / nR) = 1
      field_simp [hn_ne]; ring
  have hvar := variational_entropy_two p hp0 hp1 πL πR qL hqL_pos hqL_sum qR hqR_pos hqR_sum
  refine hvar.trans_eq (congrArg Real.log ?_)
  have hfiber_card := fun gL gR => simplex_pair_fiber_card hpart hdisj hXL_ne hXR_ne hall_aff gL gR
  -- Sum over pairs `(gL, gR)`!
  have hgroup : ∑ f : {f // f ∈ boolAffineForms X}, 1 / (qL (πL f) * qR (πR f)) =
      ∑ gL : {f // f ∈ boolAffineForms XL}, ∑ gR : {f // f ∈ boolAffineForms XR},
        ((Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR).card : ℝ) *
          (1 / (qL gL * qR gR)) := by
    have h1 := Finset.sum_fiberwise (Finset.univ : Finset {f // f ∈ boolAffineForms X})
      (fun f => (πL f, πR f)) (fun f => 1 / (qL (πL f) * qR (πR f)))
    rw [← h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun gL _ => Finset.sum_congr rfl fun gR _ => ?_
    have hfilt : (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => (πL f, πR f) = (gL, gR)) =
        (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR) := by
      ext f; simp [Prod.ext_iff]
    rw [hfilt]
    have hcongr : ∑ f ∈ Finset.univ.filter (fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR),
        1 / (qL (πL f) * qR (πR f)) =
        ∑ _f ∈ Finset.univ.filter (fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR),
        1 / (qL gL * qR gR) :=
      Finset.sum_congr rfl fun f hf => by
        obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hf).2; rw [h1', h2']
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [show ∀ gL gR, (Finset.univ.filter fun f : {f // f ∈ boolAffineForms X} => πL f = gL ∧ πR f = gR).card = if gL = zL ∧ gR = zR then 3 else if gL = zL ∨ gR = zR then 2 else 1 from hfiber_card]
  -- Split outer sum at `zL` and inner sum at `zR`
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zL)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zR)]
  have hterm00 : ((if zL = zL ∧ zR = zR then (3 : ℕ) else if zL = zL ∨ zR = zR then 2 else 1 : ℕ) : ℝ) *
      (1 / (qL zL * qR zR)) = 3 / (pL * pR) := by
    simp [qL, qR]; ring
  have hterm0R : ∑ gR ∈ Finset.univ.erase zR,
      ((if zL = zL ∧ gR = zR then (3 : ℕ) else if zL = zL ∨ gR = zR then 2 else 1 : ℕ) : ℝ) *
        (1 / (qL zL * qR gR)) =
      if 2 ^ XR.card - 2 = 0 then 0 else 2 * nR ^ 2 / (pL * (1 - pR)) := by
    have hcongr : ∑ gR ∈ Finset.univ.erase zR,
        ((if zL = zL ∧ gR = zR then (3 : ℕ) else if zL = zL ∨ gR = zR then 2 else 1 : ℕ) : ℝ) *
          (1 / (qL zL * qR gR)) =
        ∑ _gR ∈ Finset.univ.erase zR, (2 * (1 / (pL * ((1 - pR) / nR)))) :=
      Finset.sum_congr rfl fun gR hgR => by
        have hne := (Finset.mem_erase.mp hgR).1
        simp [hne, qL, qR]
    rw [hcongr, Finset.sum_const, hcard_otherR, nsmul_eq_mul]
    by_cases h0 : 2 ^ XR.card - 2 = 0
    · simp [h0]
    · rw [if_neg h0]; dsimp only [nR]
      have hne : ((2 ^ XR.card - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0
      have h1R : 1 - pR ≠ 0 := sub_ne_zero.mpr (hpR_lt (Nat.pos_of_ne_zero h0)).ne'
      field_simp [hne, hpL0.ne', h1R]
  have htermL : ∑ gL ∈ Finset.univ.erase zL, ∑ gR : {f // f ∈ boolAffineForms XR},
      ((if gL = zL ∧ gR = zR then (3 : ℕ) else if gL = zL ∨ gR = zR then 2 else 1 : ℕ) : ℝ) *
        (1 / (qL gL * qR gR)) =
      (if 2 ^ XL.card - 2 = 0 then 0 else 2 * nL ^ 2 / ((1 - pL) * pR)) +
      (if 2 ^ XL.card - 2 = 0 ∨ 2 ^ XR.card - 2 = 0 then 0 else nL ^ 2 * nR ^ 2 / ((1 - pL) * (1 - pR))) := by
    have hinner : ∀ gL ∈ Finset.univ.erase zL,
        ∑ gR : {f // f ∈ boolAffineForms XR},
          ((if gL = zL ∧ gR = zR then (3 : ℕ) else if gL = zL ∨ gR = zR then 2 else 1 : ℕ) : ℝ) *
            (1 / (qL gL * qR gR)) =
        2 * (1 / (((1 - pL) / nL) * pR)) +
        nR * (1 / (((1 - pL) / nL) * ((1 - pR) / nR))) := fun gL hgL => by
      have hneL := (Finset.mem_erase.mp hgL).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zR)]
      have h0 : ((if gL = zL ∧ zR = zR then (3 : ℕ) else if gL = zL ∨ zR = zR then 2 else 1 : ℕ) : ℝ) *
          (1 / (qL gL * qR zR)) = 2 * (1 / (((1 - pL) / nL) * pR)) := by
        simp [hneL, qL, qR]
      have hrest : ∑ gR ∈ Finset.univ.erase zR,
          ((if gL = zL ∧ gR = zR then (3 : ℕ) else if gL = zL ∨ gR = zR then 2 else 1 : ℕ) : ℝ) *
            (1 / (qL gL * qR gR)) =
          ∑ _gR ∈ Finset.univ.erase zR, (1 / (((1 - pL) / nL) * ((1 - pR) / nR))) :=
        Finset.sum_congr rfl fun gR hgR => by
          have hneR := (Finset.mem_erase.mp hgR).1
          simp [hneL, hneR, qL, qR]
      rw [h0, hrest, Finset.sum_const, hcard_otherR, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard_otherL, nsmul_eq_mul]
    by_cases hL0 : 2 ^ XL.card - 2 = 0
    · simp [hL0]
    · by_cases hR0 : 2 ^ XR.card - 2 = 0
      · simp only [hL0, hR0, or_true, ↓reduceIte, add_zero]
        dsimp only [nL, nR]; simp only [hR0, Nat.cast_zero, zero_mul, add_zero]
        have hneL : ((2 ^ XL.card - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL0
        have h1L : 1 - pL ≠ 0 := sub_ne_zero.mpr (hpL_lt (Nat.pos_of_ne_zero hL0)).ne'
        field_simp [hneL, hpR0.ne', h1L]
      · simp only [hL0, hR0, or_self, ↓reduceIte]
        dsimp only [nL, nR]
        have hneL : ((2 ^ XL.card - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL0
        have hneR : ((2 ^ XR.card - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hR0
        have h1L : 1 - pL ≠ 0 := sub_ne_zero.mpr (hpL_lt (Nat.pos_of_ne_zero hL0)).ne'
        have h1R : 1 - pR ≠ 0 := sub_ne_zero.mpr (hpR_lt (Nat.pos_of_ne_zero hR0)).ne'
        field_simp [hneL, hneR, hpR0.ne', h1L, h1R]
  rw [hterm00, hterm0R, htermL]; ring

/-! ## 6. Exact Integer Adjugate Form-Completeness and Normal-Vector Rank Certificates -/

/-- Exact integer normal-vector certificate for `boolAffineRank X < d`:
if `(c0, c)` has some nonzero `c j ≠ 0` and `c0 + ∑ j, c j * x_j = 0` for all `x ∈ X`,
then `boolAffineRank X < d`. -/
theorem boolAffineRank_lt_of_normal {d : ℕ} (X : Finset (Fin d → Bool))
    (c0 : ℤ) (c : Fin d → ℤ) (hne : ∃ j : Fin d, c j ≠ 0)
    (horth : ∀ x ∈ X, c0 + ∑ j : Fin d, c j * (if x j then 1 else 0) = 0) :
    boolAffineRank X < d := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (c j : ℝ))
  have hw_ne : w ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h0
    have h1 : (c j : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h0
    exact hj (Int.cast_eq_zero.mp h1)
  have hvs_le : vectorSpan ℝ ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ≤
      (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    show boolToReal xa - boolToReal xb ∈ (Submodule.span ℝ ({w} : Set _))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, sub_eq_zero]
    have hip : ∀ x ∈ X, ⟪boolToReal x, w⟫ = -(c0 : ℝ) := fun x hx => by
      have h1 : (c0 : ℝ) + ∑ j : Fin d, (c j : ℝ) * (if x j then (1 : ℝ) else 0) = 0 := by
        have hz := congrArg (Int.cast : ℤ → ℝ) (horth x hx)
        push_cast at hz
        simpa [apply_ite] using hz
      have h2 : ⟪boolToReal x, w⟫ = ∑ j : Fin d, (c j : ℝ) * (if x j then (1 : ℝ) else 0) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, w]
      linarith
    rw [hip xa hxa, hip xb hxb]
  have hle := Submodule.finrank_mono hvs_le
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d))))
  rw [finrank_span_singleton hw_ne, finrank_euclideanSpace_fin] at hadd
  unfold boolAffineRank affineDim; omega

/-- **Exact Integer Adjugate Form-Completeness over `ℝ`**:
if `pts : List (Fin d → Bool)` has a `(d + 1)`-point affine frame `basisIdx : Fin (d + 1) → Fin pts.length`
and an integer coefficient matrix `coeffs : Fin pts.length → Fin (d + 1) → ℤ` with `det ≠ 0`
satisfying `∑_r coeffs i r = det` and `∑_r coeffs i r * pts[basisIdx r]_j = det * pts[i]_j`,
then EVERY real affine functional `L + c` satisfies the exact identity
`det * (L(pts[i]) + c) = ∑_r coeffs i r * (L(pts[basisIdx r]) + c)`.
Consequently, every Boolean affine form on `pts.toFinset` is uniquely determined by its
`(d + 1)` values on `basisIdx` and has `∑_{r : ink r} coeffs i r ∈ {0, det}` for all `i`. -/
theorem affine_eval_of_adjugate {d : ℕ} (pts : List (Fin d → Bool))
    (basisIdx : Fin (d + 1) → Fin pts.length)
    (det : ℤ) (coeffs : Fin pts.length → Fin (d + 1) → ℤ)
    (hsum1 : ∀ i : Fin pts.length, ∑ r : Fin (d + 1), coeffs i r = det)
    (hsumJ : ∀ (i : Fin pts.length) (j : Fin d),
      ∑ r : Fin (d + 1), coeffs i r * (if pts[basisIdx r] j then 1 else 0) =
        det * (if pts[i] j then 1 else 0))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ) (i : Fin pts.length) :
    (det : ℝ) * (L (boolToReal pts[i]) + c) =
      ∑ r : Fin (d + 1), (coeffs i r : ℝ) * (L (boolToReal pts[basisIdx r]) + c) := by
  have hexp : ∀ x : Fin d → Bool,
      L (boolToReal x) = ∑ j : Fin d, (if x j then (1 : ℝ) else 0) * L (EuclideanSpace.single j 1) := fun x => by
    have hvec : boolToReal x = ∑ j : Fin d, (if x j then (1 : ℝ) else 0) • EuclideanSpace.single j 1 :=
      euclideanSpace_eq_sum_single (boolToReal x)
    rw [hvec, map_sum]; simp_rw [map_smul, smul_eq_mul]
  have h1R : ∑ r : Fin (d + 1), (coeffs i r : ℝ) = (det : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (hsum1 i); simpa using this
  have hJR : ∀ j : Fin d, ∑ r : Fin (d + 1), (coeffs i r : ℝ) * (if pts[basisIdx r] j then (1 : ℝ) else 0) =
      (det : ℝ) * (if pts[i] j then (1 : ℝ) else 0) := fun j => by
    have := congrArg (Int.cast : ℤ → ℝ) (hsumJ i j)
    push_cast at this; simpa [apply_ite] using this
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1R]
  congr 1
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (det : ℝ) * ((if pts[i] j then (1 : ℝ) else 0) * L (EuclideanSpace.single j 1))
      = ((det : ℝ) * (if pts[i] j then (1 : ℝ) else 0)) * L (EuclideanSpace.single j 1) := by ring
    _ = (∑ r : Fin (d + 1), (coeffs i r : ℝ) * (if pts[basisIdx r] j then (1 : ℝ) else 0)) *
          L (EuclideanSpace.single j 1) := by rw [hJR j]
    _ = ∑ r : Fin (d + 1), (coeffs i r : ℝ) * ((if pts[basisIdx r] j then (1 : ℝ) else 0) *
          L (EuclideanSpace.single j 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring

/-- Corollary: under the exact integer adjugate hypothesis (`det ≠ 0`), every Boolean affine
form `f ∈ boolAffineForms pts.toFinset` agrees on every `pts[i]` with `decide (∑_{r : ink r} coeffs i r = det)`
for `ink r := f pts[basisIdx r]`, and `∑_{r : ink r} coeffs i r ∈ {0, det}` for all `i`. -/
theorem boolAffineForm_of_adjugate {d : ℕ} (pts : List (Fin d → Bool))
    (basisIdx : Fin (d + 1) → Fin pts.length)
    (det : ℤ) (_hdet : det ≠ 0) (coeffs : Fin pts.length → Fin (d + 1) → ℤ)
    (hsum1 : ∀ i : Fin pts.length, ∑ r : Fin (d + 1), coeffs i r = det)
    (hsumJ : ∀ (i : Fin pts.length) (j : Fin d),
      ∑ r : Fin (d + 1), coeffs i r * (if pts[basisIdx r] j then 1 else 0) =
        det * (if pts[i] j then 1 else 0))
    {f : (Fin d → Bool) → Bool} (hf : IsBoolAffineForm pts.toFinset f) :
    let ink : Fin (d + 1) → Bool := fun r => f pts[basisIdx r]
    ∀ i : Fin pts.length,
      (∑ r : Fin (d + 1), if ink r then coeffs i r else 0) = if f pts[i] then det else 0 := by
  intro ink i
  obtain ⟨L, c, hLc⟩ := hf
  have hev := affine_eval_of_adjugate pts basisIdx det coeffs hsum1 hsumJ L c i
  have hpi : pts[i] ∈ pts.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
  rw [hLc pts[i] hpi] at hev
  have hsum_eq : ∑ r : Fin (d + 1), (coeffs i r : ℝ) * (L (boolToReal pts[basisIdx r]) + c) =
      ((∑ r : Fin (d + 1), if ink r then coeffs i r else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpr : pts[basisIdx r] ∈ pts.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [hLc pts[basisIdx r] hpr]
    change (coeffs i r : ℝ) * (if ink r then (1 : ℝ) else 0) = _
    cases ink r <;> simp
  rw [hsum_eq] at hev
  have hdet_lhs : (det : ℝ) * (if f pts[i] then (1 : ℝ) else 0) =
      ((if f pts[i] then det else 0 : ℤ) : ℝ) := by
    cases f pts[i] <;> simp
  rw [hdet_lhs] at hev
  exact Int.cast_injective (α := ℝ) hev.symm

end EqualSumsRandomSets
