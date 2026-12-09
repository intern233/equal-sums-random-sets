import EqualSumsRandomSets.UpperCertLowRank.Orbits
import EqualSumsRandomSets.UpperCertShapes.ShapesTables

/-!
# Core Low-Rank (`d = 1..4`) Coordinate-Split Variational Verifier (`VarCore`)

Provides:
1. `IsCoordSplit` and `exists_cube_iso_with_first_coord` (coordinate-preserving affine cube
   isomorphism placing the root splitting column `c0` at coordinate `0 : Fin d`).
2. Pure-GMP bitmask operations (`bitAndN`, `popN`, `submaskFinset`, `coordMask`, `normMask`,
   `canonLabelsLoop`, `labelledMaps`, `splitsMask`) and their exact finite-set specifications.
3. 4-step fraction-free integer Gaussian elimination (`gaussRankAux`, `rankLower`) with
   unconditional soundness `rankLower_le_boolAffineRank`.
4. Stream-threaded variational orbit checker (`VarEntry`, `checkVarEntry`, `checkOrbitStream`)
   and its soundness theorems (`orbit_pair_cap_of_stream`, `orbit_seven_cap_of_stream`,
   `orbit_fifteen_cap_of_stream`) ready for the 24 parallel chunks `Chunk00..23`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators RealInnerProductSpace
open Finset

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma pow2_sub_one_bit {n i : ℕ} (hi : i < n) : ((2 ^ n - 1) / 2 ^ i) % 2 = 1 := by
  have h1 : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
  have hni : 1 ≤ 2 ^ (n - i) := Nat.one_le_pow _ _ (by norm_num)
  have hi1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have hmul : 2 ^ i * 2 ^ (n - i) = 2 ^ i * (2 ^ (n - i) - 1) + 2 ^ i := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))).symm
  have hpow : 2 ^ n - 1 = 2 ^ i * (2 ^ (n - i) - 1) + (2 ^ i - 1) := by
    rw [h1, hmul]; omega
  rw [hpow, Nat.mul_add_div (Nat.pow_pos (by norm_num)),
      Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), add_zero]
  obtain ⟨q, hq⟩ := dvd_pow_self 2 (show n - i ≠ 0 by omega)
  have hq1 : 1 ≤ q := by omega
  omega

/-! ## 1. Coordinate-Split Predicate & Root-Coordinate Cube Isomorphism -/

/-- A binary prefix-tree split `(A, B)`: valid split (`|A|+|B| ≥ 2 → |A| ≥ 1 ∧ |B| ≥ 1`)
which, whenever `|A| + |B| ≥ 2`, is separated by some coordinate `c : Fin r`. -/
def IsCoordSplit {r : ℕ} (A B : Finset (Fin r → Bool)) : Prop :=
  IsValidSplit A B ∧
  (2 ≤ A.card + B.card → ∃ (c : Fin r) (val : Bool),
    (∀ x ∈ A, x c = val) ∧ (∀ x ∈ B, x c = !val))

lemma IsCoordSplit.symm {r : ℕ} {A B : Finset (Fin r → Bool)} (h : IsCoordSplit A B) :
    IsCoordSplit B A := by
  refine ⟨h.1.symm, fun h2 => ?_⟩
  obtain ⟨c, val, hA, hB⟩ := h.2 (by omega)
  exact ⟨c, !val, hB, fun x hx => by simp [hA x hx]⟩

lemma isBoolAffineForm_coord {r : ℕ} (X : Finset (Fin r → Bool)) (c : Fin r) :
    IsBoolAffineForm X (fun x => x c) :=
  ⟨{ toFun := fun v => v c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    0, fun x _ => by change (boolToReal x) c + 0 = _; simp [boolToReal]⟩

/-- A binary split `(S1, S2)` inside ambient set `X` induced by a Boolean affine form on `X`.
Preserved under ALL affine cube isomorphisms `φ : X → X0` (even for coordinates not in the basis!). -/
def IsAffineSplit {r : ℕ} (X S1 S2 : Finset (Fin r → Bool)) : Prop :=
  IsValidSplit S1 S2 ∧
  (2 ≤ S1.card + S2.card → ∃ (f : (Fin r → Bool) → Bool) (val : Bool),
    IsBoolAffineForm X f ∧ (∀ x ∈ S1, f x = val) ∧ (∀ x ∈ S2, f x = !val))

lemma IsAffineSplit.symm {r : ℕ} {X S1 S2 : Finset (Fin r → Bool)} (h : IsAffineSplit X S1 S2) :
    IsAffineSplit X S2 S1 := by
  refine ⟨h.1.symm, fun h2 => ?_⟩
  obtain ⟨f, val, haff, h1, h2'⟩ := h.2 (by omega)
  exact ⟨f, !val, haff, h2', fun x hx => by simp [h1 x hx]⟩

lemma IsCoordSplit.toAffineSplit {r : ℕ} (X : Finset (Fin r → Bool))
    {S1 S2 : Finset (Fin r → Bool)} (h : IsCoordSplit S1 S2) : IsAffineSplit X S1 S2 := by
  refine ⟨h.1, fun h2 => ?_⟩
  obtain ⟨c, val, h1, h2'⟩ := h.2 h2
  exact ⟨fun x => x c, val, isBoolAffineForm_coord X c, h1, h2'⟩

/-- Universal coordinate-split pair-cap hypothesis (all `r`, all `|A ∪ B| ≤ 128`). -/
def UniversalCoordPairCapHyp : Prop :=
  ∀ (r : ℕ) (A B : Finset (Fin r → Bool)),
    Disjoint A B → IsCoordSplit A B → (A ∪ B).card ≤ 128 →
    ∀ (p : {f // f ∈ boolAffineForms (A ∪ B)} → ℝ),
      (∀ f, 0 ≤ p f) → (∑ f, p f = 1) →
      nodeDeficit Subset.rfl p + nodeDeficit Finset.subset_union_left p +
        nodeDeficit Finset.subset_union_right p ≤
        (getPairCap A.card B.card : ℝ) / (U_CAP : ℝ)

/-- Universal coordinate-split seven-cap hypothesis (all `r`, all `|A1 ∪ A2 ∪ B1 ∪ B2| ≤ 128`). -/
def UniversalCoordSevenCapHyp : Prop :=
  ∀ (r : ℕ) (A1 A2 B1 B2 : Finset (Fin r → Bool)),
    Disjoint A1 A2 → Disjoint B1 B2 → Disjoint (A1 ∪ A2) (B1 ∪ B2) →
    IsCoordSplit (A1 ∪ A2) (B1 ∪ B2) → IsCoordSplit A1 A2 → IsCoordSplit B1 B2 →
    ((A1 ∪ A2) ∪ (B1 ∪ B2)).card ≤ 128 →
    let X := (A1 ∪ A2) ∪ (B1 ∪ B2)
    ∀ (p : {f // f ∈ boolAffineForms X} → ℝ),
      (∀ f, 0 ≤ p f) → (∑ f, p f = 1) →
      nodeDeficit Subset.rfl p +
        nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p ≤
        (getSevenCap A1.card A2.card B1.card B2.card : ℝ) / (U_CAP : ℝ)

/-- Coordinate-preserving cube isomorphism: if `c0 : Fin r` is nonconstant on `X`, then
`1 ≤ boolAffineRank X` and there exists an affine cube isomorphism `idx : Fin d → Fin r`
with **`idx ⟨0, hd⟩ = c0`** preserving all subgroup ranks and Boolean affine-form restrictions. -/
theorem exists_cube_iso_with_first_coord {r : ℕ} (X : Finset (Fin r → Bool))
    (c0 : Fin r) (hnc : ∃ x ∈ X, ∃ y ∈ X, x c0 ≠ y c0) :
    let d := boolAffineRank X
    ∃ (hd : 0 < d) (idx : Fin d → Fin r),
      idx ⟨0, hd⟩ = c0 ∧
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
  obtain ⟨x0, hx0, x1, hx1, hx01⟩ := hnc
  have hcard2 : 2 ≤ X.card := by
    have hne : x0 ≠ x1 := fun h => hx01 (by rw [h])
    have hsub : ({x0, x1} : Finset (Fin r → Bool)) ⊆ X := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hx0; exact hx1
    have h2 : ({x0, x1} : Finset (Fin r → Bool)).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]
  have hd_pos : 0 < d := by
    have hmr := minRank_le_boolAffineRank hcard2
    unfold minRank at hmr
    rw [if_neg (by omega)] at hmr
    exact lt_of_lt_of_le (Nat.succ_pos _) hmr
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
  let coord : Fin r → (↥V →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun v => (v : EuclideanSpace ℝ (Fin r)) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcoord_c0_ne : coord c0 ≠ 0 := by
    intro h0
    have htx1 : tr x1 ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx1))
    have hev : coord c0 ⟨tr x1, htx1⟩ = 0 := by rw [h0]; rfl
    change boolToReal x1 c0 - boolToReal x0 c0 = 0 at hev
    simp only [boolToReal_apply] at hev
    cases hx1c : x1 c0 <;> cases hx0c : x0 c0 <;> simp [hx1c, hx0c] at hx01 hev
  have hspan_dual : Submodule.span ℝ (Set.range coord) = ⊤ := by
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
  -- Extend `{coord c0}` inside `Set.range coord` to a basis `s` of `Module.Dual ℝ ↥V`!
  have hli0 : LinearIndepOn ℝ id ({coord c0} : Set (Module.Dual ℝ ↥V)) := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = ⟨coord c0, Set.mem_singleton _⟩ := Subtype.ext (Set.mem_singleton_iff.mp i.2)
    rw [Finset.sum_eq_single i
      (fun j _ hj => (hj (Subtype.ext ((Set.mem_singleton_iff.mp j.2).trans (Set.mem_singleton_iff.mp i.2).symm))).elim)
      (fun h => absurd (Finset.mem_univ _) h)] at hg
    exact (smul_eq_zero.mp hg).resolve_right (by change (i : Module.Dual ℝ ↥V) ≠ 0; rw [hi]; exact hcoord_c0_ne)
  obtain ⟨s, hs_sub, hc0_sub, hsp_le, hli_s⟩ :=
    exists_linearIndepOn_id_extension hli0 (Set.singleton_subset_iff.mpr (Set.mem_range_self c0))
  have hc0_mem_s : coord c0 ∈ s := hc0_sub (Set.mem_singleton _)
  have hsp_top : Submodule.span ℝ s = ⊤ := by
    rw [eq_top_iff, ← hspan_dual, Submodule.span_le]
    exact hsp_le
  have hs_fin : s.Finite := (Set.finite_range coord).subset hs_sub
  have hs_card : hs_fin.toFinset.card = d := by
    let _ : Fintype s := hs_fin.fintype
    have h1 := finrank_span_eq_card hli_s
    rw [show (Set.range fun x : s => id (x : Module.Dual ℝ ↥V)) = s from Subtype.range_coe_subtype] at h1
    change Module.finrank ℝ (Submodule.span ℝ s) = Fintype.card s at h1
    rw [hsp_top, finrank_top, Subspace.dual_finrank_eq, hdimV] at h1
    have h2 : Fintype.card s = hs_fin.toFinset.card := (Set.Finite.card_toFinset hs_fin).symm
    omega
  let eqv0 : Fin d ≃ hs_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let c0Sub : hs_fin.toFinset := ⟨coord c0, hs_fin.mem_toFinset.mpr hc0_mem_s⟩
  let eqv : Fin d ≃ hs_fin.toFinset :=
    (Equiv.swap (⟨0, hd_pos⟩ : Fin d) (eqv0.symm c0Sub)).trans eqv0
  have heqv0 : eqv ⟨0, hd_pos⟩ = c0Sub := by simp [eqv]
  have hchoose : ∀ j : Fin d, ∃ i : Fin r, coord i = (eqv j).1 := fun j =>
    hs_sub (hs_fin.mem_toFinset.mp (eqv j).2)
  let idx : Fin d → Fin r := fun j => if j = ⟨0, hd_pos⟩ then c0 else (hchoose j).choose
  have hidx0 : idx ⟨0, hd_pos⟩ = c0 := by simp [idx]
  have hidx : ∀ j : Fin d, coord (idx j) = (eqv j).1 := fun j => by
    dsimp only [idx]
    split_ifs with hj
    · subst hj; rw [heqv0]
    · exact (hchoose j).choose_spec
  let proj : (Fin r → Bool) → (Fin d → Bool) := fun x j => x (idx j)
  let P : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun j => v (idx j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP_bool : ∀ x : Fin r → Bool, P (boolToReal x) = boolToReal (proj x) := fun x => by
    ext j; rfl
  have hP_inj_V : ∀ v ∈ V, P v = 0 → v = 0 := fun v hv hPv => by
    have hcoord_s : ∀ φ ∈ s, φ ⟨v, hv⟩ = 0 := fun φ hφ => by
      have hφ' : φ ∈ hs_fin.toFinset := hs_fin.mem_toFinset.mpr hφ
      let j := eqv.symm ⟨φ, hφ'⟩
      have hj : coord (idx j) = φ := by rw [hidx j]; simp [j]
      rw [← hj]
      exact congrArg (fun w : EuclideanSpace ℝ (Fin d) => w j) hPv
    have hall_dual : ∀ φ : Module.Dual ℝ ↥V, φ ⟨v, hv⟩ = 0 := fun φ => by
      have hφ_mem : φ ∈ Submodule.span ℝ s := hsp_top ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun ψ _ => ψ ⟨v, hv⟩ = 0) hcoord_s (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h1 => by simp [h1]) hφ_mem
    have hself' := hall_dual (innerSL ℝ (⟨v, hv⟩ : ↥V)).toLinearMap
    have h0 : (⟨v, hv⟩ : ↥V) = 0 := inner_self_eq_zero.mp hself'
    exact congrArg Subtype.val h0
  have hPV_inj : Function.Injective (P.comp V.subtype) := fun u w h => by
    have h0 : P ((u - w : ↥V) : EuclideanSpace ℝ (Fin r)) = 0 := by
      change P (u.1 - w.1) = 0; rw [map_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (Subtype.ext (hP_inj_V _ (u - w).2 h0))
  have hfin_eq : Module.finrank ℝ ↥V = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hdimV, finrank_euclideanSpace_fin]
  let eV : ↥V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofBijective (P.comp V.subtype)
      ⟨hPV_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hPV_inj⟩
  have hproj_inj : Set.InjOn proj (X : Set _) := fun x hx y hy hxy => by
    have hxV : tr x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
    have hyV : tr y ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
    have hdiffV : boolToReal x - boolToReal y ∈ V := by
      have heq : boolToReal x - boolToReal y = tr x - tr y := by dsimp only [tr]; abel
      rw [heq]; exact V.sub_mem hxV hyV
    have hP0 : P (boolToReal x - boolToReal y) = 0 := by
      rw [map_sub, hP_bool, hP_bool, hxy, sub_self]
    exact boolToReal_injective (sub_eq_zero.mp (hP_inj_V _ hdiffV hP0))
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
    have hrg : LinearMap.range PU = Submodule.map P U := by ext z; simp [PU]
    rw [← hrg]
    exact (LinearEquiv.ofInjective PU hPU_inj).symm.finrank_eq
  have haff_iff : ∀ g : (Fin d → Bool) → Bool,
      IsBoolAffineForm (X.image proj) g ↔ IsBoolAffineForm X (fun x => g (proj x)) := fun g => by
    constructor
    · rintro ⟨L, c, hLc⟩
      refine ⟨L.comp P, c, fun x hx => ?_⟩
      simpa [hP_bool x] using hLc (proj x) (Finset.mem_image_of_mem _ hx)
    · rintro ⟨L, c, hLc⟩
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
  refine ⟨hd_pos, idx, hidx0, hproj_inj, by rw [hrank_pres X Subset.rfl], hrank_pres, haff_iff,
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

/-! ## 2. Pure-GMP Bitmask Operations & Labelled Projection Maps -/

/-- Pure-GMP bitwise AND on the lowest `k` bits (uses only `/ 2`, `% 2`, `* 2`, `+`). -/
def bitAndN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    if a == 0 || b == 0 then 0
    else (if a % 2 == 1 && b % 2 == 1 then 1 else 0) + 2 * bitAndN k (a / 2) (b / 2)

/-- Pure-GMP popcount on the lowest `k` bits. -/
def popN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => if a == 0 then 0 else a % 2 + popN k (a / 2)

lemma bitAndN_le_left : ∀ k a b, bitAndN k a b ≤ a
  | 0, _, _ => Nat.zero_le _
  | k + 1, a, b => by
    unfold bitAndN
    split_ifs with h0 h1
    · exact Nat.zero_le _
    · have := bitAndN_le_left k (a / 2) (b / 2)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
    · have := bitAndN_le_left k (a / 2) (b / 2); omega

lemma bitAndN_lt_pow : ∀ k a b, bitAndN k a b < 2 ^ k
  | 0, _, _ => by simp [bitAndN]
  | k + 1, a, b => by
    unfold bitAndN
    split_ifs
    · exact Nat.pow_pos (by norm_num)
    · have := bitAndN_lt_pow k (a / 2) (b / 2); rw [pow_succ']; omega
    · have := bitAndN_lt_pow k (a / 2) (b / 2); rw [pow_succ']; omega

lemma bit_bitAndN : ∀ k a b i,
    ((bitAndN k a b) / 2 ^ i) % 2 = 1 ↔ i < k ∧ (a / 2 ^ i) % 2 = 1 ∧ (b / 2 ^ i) % 2 = 1
  | 0, _, _, i => by simp [bitAndN]
  | k + 1, a, b, i => by
    unfold bitAndN
    by_cases h0 : (a == 0 || b == 0) = true
    · rw [if_pos h0]
      simp only [Bool.or_eq_true, beq_iff_eq] at h0
      rcases h0 with rfl | rfl <;> simp
    · rw [if_neg h0]
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, true_and]
        by_cases h1 : (a % 2 == 1 && b % 2 == 1) = true
        · rw [if_pos h1]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          omega
        · rw [if_neg h1]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hdiv : ((if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) + 2 * bitAndN k (a / 2) (b / 2)) / 2 =
            bitAndN k (a / 2) (b / 2) := by split_ifs <;> omega
        rw [hdiv, bit_bitAndN k (a / 2) (b / 2) i]
        omega

lemma bit_sub_of_bitAndN {k g f i : ℕ} (hg : g < 2 ^ k) :
    ((g - bitAndN k g f) / 2 ^ i) % 2 = 1 ↔ (g / 2 ^ i) % 2 = 1 ∧ ¬ (i < k ∧ (f / 2 ^ i) % 2 = 1) := by
  -- Prove by induction on `k` generalizing `g, f, i`!
  induction k generalizing g f i with
  | zero =>
    have hg0 : g = 0 := by simp at hg; omega
    subst hg0; simp [bitAndN]
  | succ k ih =>
    unfold bitAndN
    have hg2 : g / 2 < 2 ^ k := by rw [pow_succ'] at hg; omega
    by_cases h0 : (g == 0 || f == 0) = true
    · rw [if_pos h0, Nat.sub_zero]
      simp only [Bool.or_eq_true, beq_iff_eq] at h0
      rcases h0 with rfl | rfl <;> simp
    · rw [if_neg h0]
      have hle : bitAndN k (g / 2) (f / 2) ≤ g / 2 := bitAndN_le_left k (g / 2) (f / 2)
      have hbit_le : (if (g % 2 == 1 && f % 2 == 1) = true then 1 else 0) ≤ g % 2 := by
        split_ifs with h1
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
        · exact Nat.zero_le _
      have hsub : g - ((if (g % 2 == 1 && f % 2 == 1) = true then 1 else 0) + 2 * bitAndN k (g / 2) (f / 2)) =
          (g % 2 - if (g % 2 == 1 && f % 2 == 1) = true then 1 else 0) + 2 * (g / 2 - bitAndN k (g / 2) (f / 2)) := by
        omega
      rw [hsub]
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, true_and]
        split_ifs with h1
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hdiv : ((g % 2 - if (g % 2 == 1 && f % 2 == 1) = true then 1 else 0) +
            2 * (g / 2 - bitAndN k (g / 2) (f / 2))) / 2 = g / 2 - bitAndN k (g / 2) (f / 2) := by
          split_ifs <;> omega
        rw [hdiv, ih hg2]
        omega

lemma popN_eq_card : ∀ k g,
    popN k g = ((Finset.range k).filter fun i => (g / 2 ^ i) % 2 = 1).card
  | 0, _ => by simp [popN]
  | k + 1, g => by
    unfold popN
    by_cases hg0 : g = 0
    · subst hg0; simp
    · rw [if_neg (by simp [beq_false_of_ne hg0]), popN_eq_card k (g / 2)]
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      have hshift : ∀ i, ((g / 2) / 2 ^ i) % 2 = (g / 2 ^ (i + 1)) % 2 := fun i => by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      simp_rw [hshift]
      simp only [pow_zero, Nat.div_one]
      split_ifs <;> omega

/-- Subset of `Fin d → Bool` corresponding to bitmask `g` over point list `pts`. -/
def submaskFinset (d : ℕ) (pts : List ℕ) (g : ℕ) : Finset (Fin d → Bool) :=
  ((Finset.range pts.length).filter fun i => (g / 2 ^ i) % 2 = 1).image
    (fun i => finToPoint (pts.getD i 0))

lemma maskToPoints_nodup (d mask : ℕ) : (maskToPoints d mask).Nodup :=
  (List.nodup_range).filter _

lemma maskToPoints_lt {d mask p : ℕ} (hp : p ∈ maskToPoints d mask) : p < 2 ^ d := by
  unfold maskToPoints at hp
  simp only [List.mem_filter, List.mem_range] at hp
  exact hp.1

lemma submaskFinset_subset (d mask g : ℕ) :
    submaskFinset d (maskToPoints d mask) g ⊆ maskToFinset d mask := by
  intro x hx
  unfold submaskFinset at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have hmem : (maskToPoints d mask).getD i 0 ∈ maskToPoints d mask := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1]
    exact List.getElem_mem hi.1
  unfold maskToPoints at hmem
  simp only [List.mem_filter, List.mem_range] at hmem
  unfold maskToFinset
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem.1, hmem.2⟩, rfl⟩

lemma submaskFinset_zero (d : ℕ) (pts : List ℕ) : submaskFinset d pts 0 = ∅ := by
  unfold submaskFinset; simp

lemma submaskFinset_whole (d mask : ℕ) :
    let pts := maskToPoints d mask
    submaskFinset d pts (2 ^ pts.length - 1) = maskToFinset d mask := by
  intro pts
  apply Finset.Subset.antisymm (submaskFinset_subset d mask _)
  intro x hx
  unfold maskToFinset at hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_filter, Finset.mem_range] at hv
  have hv_mem : v ∈ pts := by
    unfold pts maskToPoints; exact List.mem_filter.mpr ⟨List.mem_range.mpr hv.1, hv.2⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_mem
  unfold submaskFinset
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, ?_⟩
  · exact pow2_sub_one_bit hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simpa using congrArg finToPoint hget

lemma finToPoint_getD_inj {d : ℕ} {pts : List ℕ} (hnodup : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < 2 ^ d) {i j : ℕ} (hi : i < pts.length) (hj : j < pts.length)
    (heq : finToPoint (d := d) (pts.getD i 0) = finToPoint (pts.getD j 0)) : i = j := by
  have hpi : pts.getD i 0 = pts[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hpj : pts.getD j 0 = pts[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hpi, hpj] at heq
  have hpt := congrArg pointToNat heq
  rw [pointToNat_finToPoint (hlt _ (List.getElem_mem hi)),
      pointToNat_finToPoint (hlt _ (List.getElem_mem hj))] at hpt
  exact (List.Nodup.getElem_inj_iff hnodup).mp hpt

lemma card_submaskFinset {d : ℕ} {pts : List ℕ} (hnodup : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < 2 ^ d) (g : ℕ) :
    (submaskFinset d pts g).card = popN pts.length g := by
  rw [popN_eq_card]; unfold submaskFinset
  apply Finset.card_image_of_injOn
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
  exact finToPoint_getD_inj hnodup hlt hi.1 hj.1 heq

lemma submaskFinset_split_union {d : ℕ} {pts : List ℕ} (hnodup : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < 2 ^ d) {g f : ℕ} (hg : g < 2 ^ pts.length) :
    let l := bitAndN pts.length g f
    let r := g - l
    Disjoint (submaskFinset d pts l) (submaskFinset d pts r) ∧
    submaskFinset d pts l ∪ submaskFinset d pts r = submaskFinset d pts g := by
  intro l r
  constructor
  · rw [Finset.disjoint_left]
    intro x hxl hxr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxl
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hxr
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    have hij := finToPoint_getD_inj hnodup hlt hi.1 hj.1 hjeq.symm
    subst hij
    have hl := (bit_bitAndN pts.length g f i).mp hi.2
    have hr := (bit_sub_of_bitAndN hg).mp hj.2
    exact hr.2 ⟨hl.1, hl.2.2⟩
  · ext x
    simp only [Finset.mem_union, submaskFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨i, ⟨hi, hl⟩, rfl⟩ | ⟨i, ⟨hi, hr⟩, rfl⟩)
      · exact ⟨i, ⟨hi, ((bit_bitAndN pts.length g f i).mp hl).2.1⟩, rfl⟩
      · exact ⟨i, ⟨hi, ((bit_sub_of_bitAndN hg).mp hr).1⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hgi⟩, rfl⟩
      by_cases hfi : (f / 2 ^ i) % 2 = 1
      · exact Or.inl ⟨i, ⟨hi, (bit_bitAndN pts.length g f i).mpr ⟨hi, hgi, hfi⟩⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨hi, (bit_sub_of_bitAndN hg).mpr ⟨hgi, fun h => hfi h.2⟩⟩, rfl⟩

/-- Bitmask of points in `pts` whose `j`-th coordinate is `true`. -/
def coordMask (pts : List ℕ) (j : ℕ) : ℕ :=
  (List.range pts.length).foldl (fun acc i =>
    if ((pts.getD i 0) / 2 ^ j) % 2 == 1 then acc + 2 ^ i else acc) 0

private lemma foldl_add_pow2_bit (l : List ℕ) (p : ℕ → Bool) :
    l.foldl (fun acc i => if p i then acc + 2 ^ i else acc) 0 =
    (l.map fun i => if p i then 2 ^ i else 0).sum := by
  have hgen : ∀ init, l.foldl (fun acc i => if p i then acc + 2 ^ i else acc) init =
      init + (l.map fun i => if p i then 2 ^ i else 0).sum := by
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs <;> rw [ih] <;> omega
  simpa using hgen 0

lemma sum_pow2_bit (n : ℕ) (p : ℕ → Bool) :
    (∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) < 2 ^ n ∧
    ∀ k, ((∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) / 2 ^ k) % 2 =
      if k < n ∧ p k = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hlt, hbit⟩ := ih
    rw [Finset.sum_range_succ]
    constructor
    · rw [pow_succ']; split_ifs <;> omega
    · intro k
      by_cases hk : k < n
      · have hdiv : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
        have heven : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
        obtain ⟨q, hq⟩ := heven
        have hadd : ((∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) + if p n then 2 ^ n else 0) / 2 ^ k =
            (∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) / 2 ^ k + if p n then 2 * q else 0 := by
          split_ifs with hpn
          · rw [hdiv, hq, add_comm, Nat.mul_add_div (Nat.pow_pos (by norm_num)), add_comm]
          · simp
        rw [hadd]
        have hmod : ((∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) / 2 ^ k + if p n then 2 * q else 0) % 2 =
            ((∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) / 2 ^ k) % 2 := by
          split_ifs <;> omega
        rw [hmod, hbit k]
        have hk' : k < n + 1 := by omega
        simp [hk, hk']
      · by_cases hkn : k = n
        · subst hkn
          have hq : ((∑ i ∈ Finset.range k, if p i then 2 ^ i else 0) + if p k then 2 ^ k else 0) / 2 ^ k =
              if p k then 1 else 0 := by
            split_ifs with hpk
            · rw [Nat.add_div_right _ (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt hlt, zero_add]
            · rw [add_zero, Nat.div_eq_of_lt hlt]
          rw [hq]
          cases hp : p k <;> simp
        · have hkgt : n + 1 ≤ k := by omega
          have hpow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkgt
          have hsum_lt : (∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) + (if p n then 2 ^ n else 0) < 2 ^ k := by
            have : (∑ i ∈ Finset.range n, if p i then 2 ^ i else 0) + (if p n then 2 ^ n else 0) < 2 ^ (n + 1) := by
              rw [pow_succ']; split_ifs <;> omega
            omega
          rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod, if_neg (by omega)]

lemma coordMask_spec (pts : List ℕ) (j : ℕ) :
    coordMask pts j < 2 ^ pts.length ∧
    ∀ i, (coordMask pts j / 2 ^ i) % 2 = 1 ↔ i < pts.length ∧ ((pts.getD i 0) / 2 ^ j) % 2 = 1 := by
  unfold coordMask
  rw [foldl_add_pow2_bit]
  have hsum : ((List.range pts.length).map fun i => if (((pts.getD i 0) / 2 ^ j) % 2 == 1) then 2 ^ i else 0).sum =
      ∑ i ∈ Finset.range pts.length, if (((pts.getD i 0) / 2 ^ j) % 2 == 1) then 2 ^ i else 0 := by
    induction pts.length with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hsum]
  obtain ⟨hlt, hbit⟩ := sum_pow2_bit pts.length (fun i => ((pts.getD i 0) / 2 ^ j) % 2 == 1)
  refine ⟨hlt, fun i => ?_⟩
  rw [hbit i]
  by_cases h : i < pts.length ∧ (pts.getD i 0 / 2 ^ j) % 2 = 1
  · rw [if_pos ⟨h.1, beq_iff_eq.mpr h.2⟩]; exact ⟨fun _ => h, fun _ => rfl⟩
  · have h' : ¬ (i < pts.length ∧ ((pts.getD i 0 / 2 ^ j) % 2 == 1) = true) := by
      simpa [beq_iff_eq] using h
    rw [if_neg h']; exact ⟨fun h0 => by omega, fun h1 => absurd h1 h⟩

lemma submaskFinset_coordMask (d mask : ℕ) (j : Fin d) :
    let pts := maskToPoints d mask
    let a := coordMask pts j.1
    submaskFinset d pts a = (maskToFinset d mask).filter (fun x => x j = true) ∧
    submaskFinset d pts (2 ^ pts.length - 1 - a) = (maskToFinset d mask).filter (fun x => x j = false) := by
  intro pts a
  obtain ⟨ha_lt, ha_bit⟩ := coordMask_spec pts j.1
  have hwhole := submaskFinset_whole d mask
  have hwhole_lt : 2 ^ pts.length - 1 < 2 ^ pts.length := by
    have := Nat.pow_pos (a := 2) (n := pts.length) (by norm_num); omega
  have hba : bitAndN pts.length (2 ^ pts.length - 1) a = a := by
    have hbits : ∀ k, ((bitAndN pts.length (2 ^ pts.length - 1) a) / 2 ^ k) % 2 = (a / 2 ^ k) % 2 := fun k => by
      by_cases h1 : (a / 2 ^ k) % 2 = 1
      · have hk : k < pts.length := ((ha_bit k).mp h1).1
        have hw1 : ((2 ^ pts.length - 1) / 2 ^ k) % 2 = 1 := pow2_sub_one_bit hk
        rw [h1]; exact (bit_bitAndN pts.length (2 ^ pts.length - 1) a k).mpr ⟨hk, hw1, h1⟩
      · have h0 : (a / 2 ^ k) % 2 = 0 := by omega
        rw [h0]
        by_contra hne
        have := ((bit_bitAndN pts.length (2 ^ pts.length - 1) a k).mp (by omega)).2.2
        omega
    have hlt1 := bitAndN_lt_pow pts.length (2 ^ pts.length - 1) a
    -- Two naturals with identical binary bits are equal!
    suffices ∀ m x y, x < 2 ^ m → y < 2 ^ m → (∀ k < m, (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2) → x = y by
      exact this pts.length _ _ hlt1 ha_lt (fun k _ => hbits k)
    intro m; induction m with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ m ih =>
      intro x y hx hy hb
      have h0 : x % 2 = y % 2 := by simpa using hb 0 (Nat.zero_lt_succ m)
      have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2) (by rw [pow_succ'] at hx; omega) (by rw [pow_succ'] at hy; omega)
        (fun k hk => by
          have := hb (k + 1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
      omega
  have ha_eq : submaskFinset d pts a = (maskToFinset d mask).filter (fun x => x j = true) := by
    ext x
    rw [Finset.mem_filter, ← hwhole]
    simp only [submaskFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hai⟩, rfl⟩
      have hbit := ((ha_bit i).mp hai).2
      have hx_j : finToPoint (d := d) (pts.getD i 0) j = true := by
        unfold finToPoint; rw [Nat.shiftRight_eq_div_pow, hbit]; decide
      exact ⟨⟨i, ⟨hi, pow2_sub_one_bit hi⟩, rfl⟩, hx_j⟩
    · rintro ⟨⟨i, ⟨hi, _⟩, rfl⟩, hxj⟩
      unfold finToPoint at hxj; rw [Nat.shiftRight_eq_div_pow] at hxj
      simp only [beq_iff_eq] at hxj
      exact ⟨i, ⟨hi, (ha_bit i).mpr ⟨hi, hxj⟩⟩, rfl⟩
  refine ⟨ha_eq, ?_⟩
  have ⟨hdisj, hunion⟩ := submaskFinset_split_union (maskToPoints_nodup d mask) (fun _ hp => maskToPoints_lt hp) (f := a) hwhole_lt
  rw [hba, ha_eq] at hdisj hunion
  rw [hwhole] at hunion
  ext x
  by_cases hxm : x ∈ maskToFinset d mask
  · cases hxj : x j
    · have hnotin : x ∉ (maskToFinset d mask).filter (fun y => y j = true) := by simp [hxj]
      have hin : x ∈ submaskFinset d pts (2 ^ pts.length - 1 - a) := by
        rw [← hunion] at hxm; exact (Finset.mem_union.mp hxm).resolve_left hnotin
      simp [hxm, hxj, hin]
    · have hin_l : x ∈ (maskToFinset d mask).filter (fun y => y j = true) := by simp [hxm, hxj]
      have hnotin_r : x ∉ submaskFinset d pts (2 ^ pts.length - 1 - a) :=
        Finset.disjoint_left.mp hdisj hin_l
      simp [hxj, hnotin_r]
  · have hnotin_r : x ∉ submaskFinset d pts (2 ^ pts.length - 1 - a) := fun hr =>
      hxm (submaskFinset_subset d mask _ hr)
    simp [hxm, hnotin_r]

/-- Normalized restriction mask: `f & span`, collapsing all-ones (`= span`) to `0`. -/
def normMask (n span f : ℕ) : ℕ :=
  let x := bitAndN n span f
  if x == span then 0 else x

/-- Find index of `x` in `l`, starting from `i`. -/
def findPos (x : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | y :: ys, i => if y == x then some i else findPos x ys (i + 1)

private lemma findPos_some {x : ℕ} {l : List ℕ} {base idx : ℕ}
    (h : findPos x l base = some idx) :
    base ≤ idx ∧ idx - base < l.length ∧ l.getD (idx - base) 0 = x := by
  induction l generalizing base with
  | nil => simp [findPos] at h
  | cons y ys ih =>
    unfold findPos at h
    by_cases hyx : y = x
    · rw [if_pos (beq_iff_eq.mpr hyx)] at h
      injection h with hEq; subst hEq; simp [hyx]
    · rw [if_neg (by simp [beq_false_of_ne hyx])] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      rw [hsub]; simpa using h3

private lemma findPos_none {x : ℕ} {l : List ℕ} {base : ℕ}
    (h : findPos x l base = none) : x ∉ l := by
  induction l generalizing base with
  | nil => simp
  | cons y ys ih =>
    unfold findPos at h
    by_cases hyx : y = x
    · rw [if_pos (beq_iff_eq.mpr hyx)] at h; simp at h
    · rw [if_neg (by simp [beq_false_of_ne hyx])] at h
      simp [Ne.symm hyx, ih h]

/-- Canonical first-appearance labelling of a `List ℕ`, returning `(labels, numDistinct)`. -/
def canonLabelsLoop : List ℕ → List ℕ → List ℕ × ℕ
  | [], names => ([], names.length)
  | x :: rest, names =>
    match findPos x names 0 with
    | some idx =>
      let res := canonLabelsLoop rest names
      (idx :: res.1, res.2)
    | none =>
      let res := canonLabelsLoop rest (names ++ [x])
      (names.length :: res.1, res.2)

lemma canonLabels_spec (xs : List ℕ) :
    let res := canonLabelsLoop xs []
    res.1.length = xs.length ∧
    (∀ i < xs.length, res.1.getD i 0 < xs.length) ∧
    (∀ i1 < xs.length, ∀ i2 < xs.length,
      res.1.getD i1 0 = res.1.getD i2 0 ↔ xs.getD i1 0 = xs.getD i2 0) ∧
    (res.2 ≤ 1 → ∀ i1 < xs.length, ∀ i2 < xs.length, xs.getD i1 0 = xs.getD i2 0) := by
  have haux : ∀ (ys names : List ℕ), names.Nodup →
      ∃ fn : List ℕ, fn.Nodup ∧ fn.length = (canonLabelsLoop ys names).2 ∧
        names.length ≤ fn.length ∧ fn.length ≤ names.length + ys.length ∧
        (∀ i < names.length, fn.getD i 0 = names.getD i 0) ∧
        (canonLabelsLoop ys names).1.length = ys.length ∧
        (∀ i < ys.length, (canonLabelsLoop ys names).1.getD i 0 < fn.length ∧
          fn.getD ((canonLabelsLoop ys names).1.getD i 0) 0 = ys.getD i 0) := by
    intro ys; induction ys with
    | nil => intro names hnd; exact ⟨names, hnd, rfl, le_rfl, by simp, fun _ _ => rfl, rfl, fun i hi => by simp at hi⟩
    | cons x rest ih =>
      intro names hnd; unfold canonLabelsLoop
      cases hfp : findPos x names 0 with
      | some idx =>
        dsimp only
        obtain ⟨_, hlt, hget⟩ := findPos_some hfp
        simp only [Nat.sub_zero] at hlt hget
        obtain ⟨fn, hnd', hlen, hge, hle, hpre, hl1, hm⟩ := ih names hnd
        refine ⟨fn, hnd', hlen, hge, by simp; omega, hpre, by simp [hl1], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨by simp; omega, ?_⟩
          have h1 := hpre idx hlt
          rw [hget] at h1
          exact h1
        | succ i => simpa using hm i (by simp at hi; omega)
      | none =>
        dsimp only
        have hx_not : x ∉ names := findPos_none hfp
        have hnd' : (names ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx_not (h ▸ ha)⟩
        obtain ⟨fn, hnd'', hlen, hge, hle, hpre, hl1, hm⟩ := ih (names ++ [x]) hnd'
        refine ⟨fn, hnd'', hlen, by simp at hge; omega, by simp at hle ⊢; omega, fun i hi => ?_, by simp [hl1], fun i hi => ?_⟩
        · have h1 := hpre i (by simp; omega)
          have h2 : (names ++ [x]).getD i 0 = names.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
          exact h1.trans h2
        · cases i with
          | zero =>
            have h1 := hpre names.length (by simp)
            have h2 : (names ++ [x]).getD names.length 0 = x := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp
            refine ⟨by simp at hge ⊢; omega, ?_⟩
            simpa [h2] using h1
          | succ i => simpa using hm i (by simp at hi; omega)
  obtain ⟨fn, hnd, hlen, _, hfn_le, _, hl1, hm⟩ := haux xs [] List.nodup_nil
  simp only [List.length_nil, zero_add] at hfn_le
  refine ⟨hl1, fun i hi => lt_of_lt_of_le (hm i hi).1 hfn_le, fun i1 hi1 i2 hi2 => ?_, fun hle1 i1 hi1 i2 hi2 => ?_⟩
  · obtain ⟨hlt1, heq1⟩ := hm i1 hi1
    obtain ⟨hlt2, heq2⟩ := hm i2 hi2
    constructor
    · intro h; rw [← heq1, ← heq2, h]
    · intro h
      have hfn : fn[(canonLabelsLoop xs []).1.getD i1 0]'hlt1 = fn[(canonLabelsLoop xs []).1.getD i2 0]'hlt2 := by
        rw [← getD_eq_getElem _ 0 hlt1, ← getD_eq_getElem _ 0 hlt2, heq1, heq2, h]
      exact (List.Nodup.getElem_inj_iff hnd).mp hfn
  · obtain ⟨hlt1, heq1⟩ := hm i1 hi1
    obtain ⟨hlt2, heq2⟩ := hm i2 hi2
    have h01 : (canonLabelsLoop xs []).1.getD i1 0 = 0 := by omega
    have h02 : (canonLabelsLoop xs []).1.getD i2 0 = 0 := by omega
    rw [← heq1, ← heq2, h01, h02]

/-- Exact mirror of `independent_caps.py`'s `labelled_maps`: drops trivial (`cnt ≤ 1`) groups. -/
def labelledMaps (n : ℕ) (forms : List ℕ) (groups : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  groups.filterMap fun (span, w) =>
    let res := canonLabelsLoop (forms.map (normMask n span)) []
    if 1 < res.2 then some (res.1, w) else none

/-- Sorted deduplicating insertion for mask split pairs `(l, r)`. -/
def insertUniquePair (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
    if p == q then q :: qs
    else if p.1 < q.1 || (p.1 == q.1 && p.2 < q.2) then p :: q :: qs
    else q :: insertUniquePair p qs

private lemma mem_insertUniquePair (p x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    x ∈ insertUniquePair p l ↔ x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [insertUniquePair]
  | cons q qs ih =>
    unfold insertUniquePair
    by_cases hpq : p = q
    · rw [if_pos (beq_iff_eq.mpr hpq)]; subst hpq; simp
    · rw [if_neg (by simp [beq_false_of_ne hpq])]
      split_ifs
      · simp
      · simp only [List.mem_cons, ih]; tauto

/-- Sorted list of all nontrivial affine-form cuts `(l, r)` (`l ≤ r`) of subset mask `g`. -/
def splitsMask (n : ℕ) (forms : List ℕ) (g : ℕ) : List (ℕ × ℕ) :=
  if popN n g ≤ 1 then [(g, 0)]
  else
    forms.foldl (fun acc f =>
      let l := bitAndN n g f
      let r := g - l
      if 0 < l && 0 < r then
        let p := if l ≤ r then (l, r) else (r, l)
        insertUniquePair p acc
      else acc) []

lemma mem_splitsMask_of_mem_forms {n g f : ℕ} {forms : List ℕ}
    (hpop : 1 < popN n g) (hf : f ∈ forms)
    (hl : 0 < bitAndN n g f) (hr : 0 < g - bitAndN n g f) :
    let l := bitAndN n g f
    let r := g - l
    (if l ≤ r then (l, r) else (r, l)) ∈ splitsMask n forms g := by
  unfold splitsMask
  rw [if_neg (by omega)]
  set step : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) := fun acc f' =>
    let l := bitAndN n g f'
    let r := g - l
    if 0 < l && 0 < r then insertUniquePair (if l ≤ r then (l, r) else (r, l)) acc else acc
  have hmono : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ acc → p ∈ l.foldl step acc := by
    intro l; induction l with
    | nil => intro acc p hp; exact hp
    | cons a t ih =>
      intro acc p hp; simp only [List.foldl_cons]
      apply ih; dsimp only [step]
      by_cases hcond : (decide (0 < bitAndN n g a) && decide (0 < g - bitAndN n g a)) = true
      · rw [if_pos hcond]; exact (mem_insertUniquePair _ _ _).mpr (Or.inr hp)
      · rw [if_neg hcond]; exact hp
  have hmem : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)), f ∈ l →
      (if bitAndN n g f ≤ g - bitAndN n g f then (bitAndN n g f, g - bitAndN n g f)
       else (g - bitAndN n g f, bitAndN n g f)) ∈ l.foldl step acc := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro acc h; simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | ht
      · apply hmono; dsimp only [step]
        have hcond : (decide (0 < bitAndN n g f) && decide (0 < g - bitAndN n g f)) = true := by
          simp [hl, hr]
        rw [if_pos hcond]
        exact (mem_insertUniquePair _ _ _).mpr (Or.inl rfl)
      · exact ih _ ht
  exact hmem forms [] hf

/-! ## 3. 4-Step Fraction-Free Integer Gaussian Elimination (`rankLower`) -/

def ptVec (d p : ℕ) : List ℤ :=
  (List.range d).map fun j => if (p / 2 ^ j) % 2 == 1 then 1 else 0

def collectSubPts : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p :: ps, g =>
    if g % 2 == 1 then p :: collectSubPts ps (g / 2) else collectSubPts ps (g / 2)

def subRows (d : ℕ) (pts : List ℕ) (g : ℕ) : List (List ℤ) :=
  match collectSubPts pts g with
  | [] => []
  | p0 :: rest =>
    let v0 := ptVec d p0
    rest.map fun p => List.zipWith (· - ·) (ptVec d p) v0

def firstNZIdx : List ℤ → ℕ → Option (ℕ × ℤ)
  | [], _ => none
  | a :: rest, i => if a != 0 then some (i, a) else firstNZIdx rest (i + 1)

def findPivot : List (List ℤ) → Option (List ℤ × ℕ × ℤ)
  | [] => none
  | r :: rest =>
    match firstNZIdx r 0 with
    | some (c, pc) => some (r, c, pc)
    | none => findPivot rest

def gaussRankAux : ℕ → List (List ℤ) → ℕ
  | 0, _ => 0
  | fuel + 1, rows =>
    match findPivot rows with
    | none => 0
    | some (piv, c, pc) =>
      let nextRows := rows.map fun r =>
        let rc := r.getD c 0
        List.zipWith (fun a b => pc * a - rc * b) r piv
      1 + gaussRankAux fuel nextRows

/-- Certified lower bound on `boolAffineRank (submaskFinset d pts g)` via fraction-free Gaussian elimination. -/
def rankLower (d : ℕ) (pts : List ℕ) (g : ℕ) : ℕ :=
  gaussRankAux d (subRows d pts g)

private lemma firstNZIdx_some {r : List ℤ} {base c : ℕ} {pc : ℤ}
    (h : firstNZIdx r base = some (c, pc)) :
    base ≤ c ∧ c - base < r.length ∧ r.getD (c - base) 0 = pc ∧ pc ≠ 0 := by
  induction r generalizing base with
  | nil => simp [firstNZIdx] at h
  | cons a rest ih =>
    unfold firstNZIdx at h
    by_cases ha : a = 0
    · rw [if_neg (by simp [ha])] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_, h4⟩
      have hsub : c - base = (c - (base + 1)) + 1 := by omega
      rw [hsub]; simpa using h3
    · rw [if_pos (by simp [ha])] at h
      injection h with hEq
      have hc : base = c := congrArg Prod.fst hEq
      have hpc : a = pc := congrArg Prod.snd hEq
      subst hc hpc; simp [ha]

private lemma findPivot_some {rows : List (List ℤ)} {piv : List ℤ} {c : ℕ} {pc : ℤ}
    (h : findPivot rows = some (piv, c, pc)) :
    piv ∈ rows ∧ c < piv.length ∧ piv.getD c 0 = pc ∧ pc ≠ 0 := by
  induction rows with
  | nil => simp [findPivot] at h
  | cons r rest ih =>
    unfold findPivot at h
    cases hf : firstNZIdx r 0 with
    | none =>
      rw [hf] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
    | some cp =>
      rw [hf] at h; rcases cp with ⟨c', pc'⟩
      injection h with hEq
      have hr : r = piv := congrArg Prod.fst hEq
      have hcp : (c', pc') = (c, pc) := congrArg Prod.snd hEq
      have hc : c' = c := congrArg Prod.fst hcp
      have hpc : pc' = pc := congrArg Prod.snd hcp
      subst hr hc hpc
      obtain ⟨_, hlt, hget, hne⟩ := firstNZIdx_some hf
      simp only [Nat.sub_zero] at hlt hget
      exact ⟨List.mem_cons_self .., hlt, hget, hne⟩

private noncomputable def listToVec (d : ℕ) (r : List ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (r.getD j.1 0 : ℝ))

private lemma gaussRankAux_le_finrank (d : ℕ) :
    ∀ (fuel : ℕ) (rows : List (List ℤ)),
      (∀ r ∈ rows, r.length = d) →
      gaussRankAux fuel rows ≤
        Module.finrank ℝ (Submodule.span ℝ ((rows.map (listToVec d)).toFinset : Set (EuclideanSpace ℝ (Fin d))))
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, rows, hlen => by
    unfold gaussRankAux
    cases hfp : findPivot rows with
    | none => exact Nat.zero_le _
    | some pcp =>
      rcases pcp with ⟨piv, c, pc⟩
      obtain ⟨hpiv_mem, hc_lt, hpiv_c, hpc_ne⟩ := findPivot_some hfp
      have hpiv_len : piv.length = d := hlen piv hpiv_mem
      have hc_d : c < d := by omega
      let nextRows := rows.map fun r =>
        let rc := r.getD c 0
        List.zipWith (fun a b => pc * a - rc * b) r piv
      have hnext_len : ∀ r' ∈ nextRows, r'.length = d := by
        intro r' hr'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        simp [hlen r hr, hpiv_len]
      let W := Submodule.span ℝ ((rows.map (listToVec d)).toFinset : Set (EuclideanSpace ℝ (Fin d)))
      let W' := Submodule.span ℝ ((nextRows.map (listToVec d)).toFinset : Set (EuclideanSpace ℝ (Fin d)))
      have hvec_step : ∀ r ∈ rows,
          listToVec d (List.zipWith (fun a b => pc * a - r.getD c 0 * b) r piv) =
          (pc : ℝ) • listToVec d r - (r.getD c 0 : ℝ) • listToVec d piv := by
        intro r hr; ext j
        have hjr : j.1 < r.length := by rw [hlen r hr]; exact j.2
        have hjp : j.1 < piv.length := by rw [hpiv_len]; exact j.2
        have hjl : j.1 < (List.zipWith (fun a b => pc * a - r.getD c 0 * b) r piv).length := by
          simp [hjr, hjp]
        change ((List.zipWith (fun a b => pc * a - r.getD c 0 * b) r piv).getD j.1 0 : ℝ) =
          (pc : ℝ) * (r.getD j.1 0 : ℝ) - (r.getD c 0 : ℝ) * (piv.getD j.1 0 : ℝ)
        rw [getD_eq_getElem _ 0 hjl, List.getElem_zipWith,
            getD_eq_getElem _ 0 hjr, getD_eq_getElem _ 0 hjp]
        push_cast; rfl
      have hW'_le : W' ≤ W := by
        rw [Submodule.span_le]
        intro v hv
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, nextRows] at hv
        obtain ⟨r', ⟨r, hr, rfl⟩, rfl⟩ := hv
        rw [hvec_step r hr]
        have hr_mem : listToVec d r ∈ W := Submodule.subset_span (by simp; exact ⟨r, hr, rfl⟩)
        have hp_mem : listToVec d piv ∈ W := Submodule.subset_span (by simp; exact ⟨piv, hpiv_mem, rfl⟩)
        exact W.sub_mem (W.smul_mem _ hr_mem) (W.smul_mem _ hp_mem)
      have hW'_zero_c : ∀ v ∈ W', v ⟨c, hc_d⟩ = 0 := fun v hv => by
        refine Submodule.span_induction (p := fun w _ => w ⟨c, hc_d⟩ = 0) ?_ (by simp)
          (fun _ _ _ _ h1 h2 => by simp only [WithLp.ofLp_add, Pi.add_apply, h1, h2, add_zero])
          (fun a _ _ h1 => by simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h1, mul_zero]) hv
        intro w hw
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, nextRows] at hw
        obtain ⟨r', ⟨r, hr, rfl⟩, rfl⟩ := hw
        rw [hvec_step r hr]
        change (pc : ℝ) * (r.getD c 0 : ℝ) - (r.getD c 0 : ℝ) * (piv.getD c 0 : ℝ) = 0
        rw [hpiv_c]; ring
      have hW'_lt : W' < W := lt_of_le_of_ne hW'_le fun heq => by
        have hp_mem : listToVec d piv ∈ W' := by
          rw [heq]; exact Submodule.subset_span (by simp; exact ⟨piv, hpiv_mem, rfl⟩)
        have h0 := hW'_zero_c _ hp_mem
        change (piv.getD c 0 : ℝ) = 0 at h0
        rw [hpiv_c] at h0
        exact hpc_ne (Int.cast_eq_zero.mp h0)
      have hfin_lt : Module.finrank ℝ W' < Module.finrank ℝ W := Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hih := gaussRankAux_le_finrank d fuel nextRows hnext_len
      change 1 + gaussRankAux fuel nextRows ≤ Module.finrank ℝ W
      have hih' : gaussRankAux fuel nextRows ≤ Module.finrank ℝ W' := hih
      omega

private lemma mem_collectSubPts_iff (pts : List ℕ) (g : ℕ) (p : ℕ) :
    p ∈ collectSubPts pts g ↔ ∃ i < pts.length, (g / 2 ^ i) % 2 = 1 ∧ pts.getD i 0 = p := by
  induction pts generalizing g with
  | nil => simp [collectSubPts]
  | cons q qs ih =>
    unfold collectSubPts
    by_cases hmod : g % 2 = 1
    · rw [if_pos (beq_iff_eq.mpr hmod), List.mem_cons, ih (g / 2)]
      constructor
      · rintro (rfl | ⟨i, hi, hb, hget⟩)
        · exact ⟨0, by simp, by simpa using hmod, rfl⟩
        · exact ⟨i + 1, by simp; omega, by rwa [pow_succ', ← Nat.div_div_eq_div_mul], by simpa using hget⟩
      · rintro ⟨i, hi, hb, hget⟩
        cases i with
        | zero => exact Or.inl (by simpa using hget.symm)
        | succ i =>
          refine Or.inr ⟨i, by simp at hi; omega, ?_, by simpa using hget⟩
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hb
    · rw [if_neg (by simp [beq_false_of_ne hmod]), ih (g / 2)]
      constructor
      · rintro ⟨i, hi, hb, hget⟩
        exact ⟨i + 1, by simp; omega, by rwa [pow_succ', ← Nat.div_div_eq_div_mul], by simpa using hget⟩
      · rintro ⟨i, hi, hb, hget⟩
        cases i with
        | zero => simp at hb; omega
        | succ i =>
          refine ⟨i, by simp at hi; omega, ?_, by simpa using hget⟩
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hb

/-- **Soundness of 4-step fraction-free Gaussian elimination**: `rankLower d pts g ≤ boolAffineRank (submaskFinset d pts g)`. -/
theorem rankLower_le_boolAffineRank (d : ℕ) (pts : List ℕ) (g : ℕ) :
    rankLower d pts g ≤ boolAffineRank (submaskFinset d pts g) := by
  unfold rankLower subRows
  cases hc : collectSubPts pts g with
  | nil => cases d <;> simp [gaussRankAux, findPivot]
  | cons p0 rest =>
    dsimp only
    let rows := rest.map fun p => List.zipWith (· - ·) (ptVec d p) (ptVec d p0)
    have hlen : ∀ r ∈ rows, r.length = d := fun r hr => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
      simp [ptVec]
    have h1 := gaussRankAux_le_finrank d d rows hlen
    have hpt_vec : ∀ p, listToVec d (ptVec d p) = boolToReal (finToPoint (d := d) p) := fun p => by
      ext j
      change ((ptVec d p).getD j.1 0 : ℝ) = if finToPoint (d := d) p j then 1 else 0
      have hj : j.1 < (ptVec d p).length := by simp [ptVec]
      rw [getD_eq_getElem _ 0 hj]
      simp only [ptVec, List.getElem_map, List.getElem_range, finToPoint, Nat.shiftRight_eq_div_pow]
      split_ifs <;> simp
    have hmem_sub : ∀ p ∈ collectSubPts pts g, finToPoint (d := d) p ∈ submaskFinset d pts g := fun p hp => by
      obtain ⟨i, hi, hbit, hget⟩ := (mem_collectSubPts_iff pts g p).mp hp
      unfold submaskFinset
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hbit⟩, by rw [hget]⟩
    have hp0_mem : finToPoint (d := d) p0 ∈ submaskFinset d pts g :=
      hmem_sub p0 (by rw [hc]; exact List.mem_cons_self ..)
    have hspan_le : Submodule.span ℝ ((rows.map (listToVec d)).toFinset : Set (EuclideanSpace ℝ (Fin d))) ≤
        vectorSpan ℝ (((submaskFinset d pts g).image boolToReal : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Submodule.span_le]
      intro v hv
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, rows] at hv
      obtain ⟨r, ⟨p, hp, rfl⟩, rfl⟩ := hv
      have hvec_eq : listToVec d (List.zipWith (· - ·) (ptVec d p) (ptVec d p0)) =
          boolToReal (finToPoint (d := d) p) - boolToReal (finToPoint (d := d) p0) := by
        rw [← hpt_vec p, ← hpt_vec p0]; ext j
        have hjl : j.1 < (List.zipWith (· - ·) (ptVec d p) (ptVec d p0)).length := by simp [ptVec]
        have hj1 : j.1 < (ptVec d p).length := by simp [ptVec]
        have hj2 : j.1 < (ptVec d p0).length := by simp [ptVec]
        change (((List.zipWith (· - ·) (ptVec d p) (ptVec d p0)).getD j.1 0 : ℤ) : ℝ) =
          (((ptVec d p).getD j.1 0 : ℤ) : ℝ) - (((ptVec d p0).getD j.1 0 : ℤ) : ℝ)
        rw [getD_eq_getElem _ 0 hjl, List.getElem_zipWith,
            getD_eq_getElem _ 0 hj1, getD_eq_getElem _ 0 hj2]
        push_cast; rfl
      rw [hvec_eq, vectorSpan_def]
      have hp_mem : finToPoint (d := d) p ∈ submaskFinset d pts g :=
        hmem_sub p (by rw [hc]; exact List.mem_cons_of_mem _ hp)
      exact Submodule.subset_span ⟨boolToReal (finToPoint p), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp_mem),
        boolToReal (finToPoint p0), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp0_mem), rfl⟩
    have h2 := Submodule.finrank_mono hspan_le
    exact h1.trans h2

/-! ## 4. Variational Certificate Entry, Stream Verifier, and Orbit Soundness -/

/-- Deduplicated variational certificate entry stored in chunk `BTree`s. -/
structure VarEntry where
  numForms : ℕ
  expIdx : ℕ
  key : List (List ℕ × ℕ)
  wits : List (List ℕ × List ℕ)

/-- Pure kernel check of a single `VarEntry` against `expTree`. -/
def checkVarEntry (e : VarEntry) : Bool :=
  let (_, expVal) := BTree.getMSB 8 expTree e.expIdx
  checkVarCert e.numForms e.key e.wits expVal

/-- Bitmask encoding of a Boolean form `f : (Fin d → Bool) → Bool` over `pts`. -/
def formMask {d : ℕ} (pts : List ℕ) (f : (Fin d → Bool) → Bool) : ℕ :=
  ∑ i : Fin pts.length, if f (finToPoint pts[i]) then 2 ^ i.1 else 0

private lemma formMask_bit {d : ℕ} (pts : List ℕ) (f : (Fin d → Bool) → Bool) (i : ℕ) :
    (formMask pts f / 2 ^ i) % 2 = 1 ↔ ∃ hi : i < pts.length, f (finToPoint pts[i]) = true := by
  unfold formMask
  have hsum : (∑ k : Fin pts.length, if f (finToPoint pts[k]) then 2 ^ k.1 else 0) =
      ∑ k ∈ Finset.range pts.length, if (if hk : k < pts.length then f (finToPoint pts[k]) else false) then 2 ^ k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [hsum]
  have hbit := (sum_pow2_bit pts.length (fun k => if hk : k < pts.length then f (finToPoint pts[k]) else false)).2 i
  rw [hbit]
  by_cases hi : i < pts.length
  · simp [hi]
  · simp [hi]

private lemma nat_eq_of_bits_eq : ∀ {m x y : ℕ}, x < 2 ^ m → y < 2 ^ m →
    (∀ i < m, (x / 2 ^ i) % 2 = (y / 2 ^ i) % 2) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | m + 1, x, y, hx, hy, hb => by
    have h0 : x % 2 = y % 2 := by simpa using hb 0 (Nat.zero_lt_succ m)
    have hdiv : x / 2 = y / 2 := nat_eq_of_bits_eq (m := m)
      (by rw [pow_succ'] at hx; omega) (by rw [pow_succ'] at hy; omega)
      (fun k hk => by
        have := hb (k + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    omega

private lemma normMask_bit {d mask span : ℕ} (hspan : span < 2 ^ (maskToPoints d mask).length)
    (f : (Fin d → Bool) → Bool) :
    let pts := maskToPoints d mask
    let S := submaskFinset d pts span
    normMask pts.length span (formMask pts f) < 2 ^ pts.length ∧
    ∀ i (hi : i < pts.length),
      (normMask pts.length span (formMask pts f) / 2 ^ i) % 2 = 1 ↔
      ((span / 2 ^ i) % 2 = 1 ∧ canonForm S f (finToPoint pts[i]) = true) := by
  intro pts S
  set n := pts.length
  set x := bitAndN n span (formMask pts f)
  have hx_lt : x < 2 ^ n := bitAndN_lt_pow n span (formMask pts f)
  have hall_iff : x = span ↔ ∀ z ∈ S, f z = true := by
    constructor
    · intro hxeq z hz
      unfold S submaskFinset at hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hbi : (x / 2 ^ i) % 2 = 1 := by rw [hxeq]; exact hi.2
      have hfm := ((bit_bitAndN n span (formMask pts f) i).mp hbi).2.2
      obtain ⟨hi', hft⟩ := (formMask_bit pts f i).mp hfm
      rwa [getD_eq_getElem _ 0 hi.1]
    · intro hall
      apply nat_eq_of_bits_eq hx_lt hspan
      intro i hi
      by_cases hs : (span / 2 ^ i) % 2 = 1
      · have hz : finToPoint (d := d) pts[i] ∈ S := by
          unfold S submaskFinset
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩,
            by rw [getD_eq_getElem _ 0 hi]⟩
        have hft : f (finToPoint pts[i]) = true := hall _ hz
        have hfm : (formMask pts f / 2 ^ i) % 2 = 1 := (formMask_bit pts f i).mpr ⟨hi, hft⟩
        rw [hs]; exact (bit_bitAndN n span (formMask pts f) i).mpr ⟨hi, hs, hfm⟩
      · have hs0 : (span / 2 ^ i) % 2 = 0 := by omega
        rw [hs0]
        by_contra hne
        have hlt2 : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h1 : (x / 2 ^ i) % 2 = 1 := by omega
        have := ((bit_bitAndN n span (formMask pts f) i).mp h1).2.1
        omega
  unfold normMask
  change (if x == span then 0 else x) < 2 ^ n ∧ _
  by_cases hxeq : x = span
  · rw [if_pos (beq_iff_eq.mpr hxeq)]
    refine ⟨Nat.pow_pos (by norm_num), fun i hi => ?_⟩
    have hall : ∀ z ∈ S, f z = true := hall_iff.mp hxeq
    simp only [Nat.zero_div, Nat.zero_mod, zero_ne_one, false_iff, not_and]
    intro _; unfold canonForm; rw [if_pos hall]; simp
  · rw [if_neg (by simp [beq_false_of_ne hxeq])]
    refine ⟨hx_lt, fun i hi => ?_⟩
    have hnot : ¬ ∀ z ∈ S, f z = true := fun h => hxeq (hall_iff.mpr h)
    rw [bit_bitAndN n span (formMask pts f) i]
    constructor
    · rintro ⟨_, hsi, hfm⟩
      obtain ⟨_, hft⟩ := (formMask_bit pts f i).mp hfm
      have hmem : finToPoint (d := d) pts[i] ∈ S := by
        unfold S submaskFinset
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hsi⟩,
          by rw [getD_eq_getElem _ 0 hi]⟩
      refine ⟨hsi, ?_⟩
      unfold canonForm; rw [if_neg hnot, if_pos hmem]; exact hft
    · rintro ⟨hsi, hcf⟩
      have hmem : finToPoint (d := d) pts[i] ∈ S := by
        unfold S submaskFinset
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hsi⟩,
          by rw [getD_eq_getElem _ 0 hi]⟩
      unfold canonForm at hcf; rw [if_neg hnot, if_pos hmem] at hcf
      exact ⟨hi, hsi, (formMask_bit pts f i).mpr ⟨hi, hcf⟩⟩

private lemma restrictForm_eq_iff_normMask {d mask span : ℕ}
    (hspan : span < 2 ^ (maskToPoints d mask).length)
    (f1 f2 : {f // f ∈ boolAffineForms (maskToFinset d mask)}) :
    let pts := maskToPoints d mask
    restrictForm (submaskFinset_subset d mask span) f1 =
    restrictForm (submaskFinset_subset d mask span) f2 ↔
    normMask pts.length span (formMask pts f1.1) = normMask pts.length span (formMask pts f2.1) := by
  intro pts
  obtain ⟨hlt1, hbit1⟩ := normMask_bit (d := d) (mask := mask) hspan f1.1
  obtain ⟨hlt2, hbit2⟩ := normMask_bit (d := d) (mask := mask) hspan f2.1
  set S := submaskFinset d pts span
  constructor
  · intro heq
    have hfun : canonForm S f1.1 = canonForm S f2.1 := congrArg Subtype.val heq
    apply nat_eq_of_bits_eq hlt1 hlt2
    intro i hi
    by_cases hb1 : (normMask pts.length span (formMask pts f1.1) / 2 ^ i) % 2 = 1
    · have ⟨hsi, hc1⟩ := (hbit1 i hi).mp hb1
      rw [hfun] at hc1
      rw [hb1]; exact ((hbit2 i hi).mpr ⟨hsi, hc1⟩).symm
    · have hb1' : (normMask pts.length span (formMask pts f1.1) / 2 ^ i) % 2 = 0 := by omega
      rw [hb1']
      by_contra hne
      have ⟨hsi, hc2⟩ := (hbit2 i hi).mp (by omega)
      rw [← hfun] at hc2
      exact hb1 ((hbit1 i hi).mpr ⟨hsi, hc2⟩)
  · intro hnm
    apply Subtype.ext; funext z
    change canonForm S f1.1 z = canonForm S f2.1 z
    by_cases hz : z ∈ S
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [getD_eq_getElem _ 0 hi.1]
      have hiff : canonForm S f1.1 (finToPoint pts[i]) = true ↔ canonForm S f2.1 (finToPoint pts[i]) = true := by
        constructor
        · intro h1
          have hb1 := (hbit1 i hi.1).mpr ⟨hi.2, h1⟩
          rw [hnm] at hb1; exact ((hbit2 i hi.1).mp hb1).2
        · intro h2
          have hb2 := (hbit2 i hi.1).mpr ⟨hi.2, h2⟩
          rw [← hnm] at hb2; exact ((hbit1 i hi.1).mp hb2).2
      cases hc1 : canonForm S f1.1 (finToPoint pts[i]) <;>
        cases hc2 : canonForm S f2.1 (finToPoint pts[i]) <;> simp [hc1, hc2] at hiff ⊢
    · have h1 := (mem_boolAffineForms.mp (restrictForm (submaskFinset_subset d mask span) f1).2).1 z hz
      have h2 := (mem_boolAffineForms.mp (restrictForm (submaskFinset_subset d mask span) f2).2).1 z hz
      exact h1.trans h2.symm

private lemma finEntropy_const_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (_hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (π : α → β)
    (hconst : ∀ a1 a2, π a1 = π a2) :
    finEntropy (pushforwardLaw p π) = 0 := by
  by_cases hne : Nonempty α
  · obtain ⟨a0⟩ := hne
    unfold finEntropy
    rw [Finset.sum_eq_single (π a0)]
    · have h1 : pushforwardLaw p π (π a0) = 1 := by
        unfold pushforwardLaw
        rw [Finset.sum_congr rfl fun a _ => if_pos (hconst a a0), hp1]
      rw [h1, shannonTerm, if_neg (by norm_num), Real.log_one, mul_zero]
    · intro b _ hb
      have h0 : pushforwardLaw p π b = 0 := by
        unfold pushforwardLaw
        exact Finset.sum_eq_zero fun a _ => if_neg fun h => hb (h.symm.trans (hconst a a0))
      rw [h0, shannonTerm, if_pos le_rfl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exfalso
    have h0 : ∑ a : α, p a = 0 := Finset.sum_eq_zero fun a _ => (hne ⟨a⟩).elim
    linarith

private lemma nodeDeficit_le_entropy_sub_rankLower {r : ℕ} {X S : Finset (Fin r → Bool)}
    (hSX : S ⊆ X) {p : {f // f ∈ boolAffineForms X} → ℝ}
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    {rk : ℕ} (hrk : rk ≤ boolAffineRank S) :
    nodeDeficit hSX p ≤ finEntropy (pushforwardLaw p (restrictForm hSX)) - (rk : ℝ) := by
  unfold nodeDeficit
  split_ifs with h1
  · have hrank0 : boolAffineRank S = 0 := by
      by_cases hne : S.Nonempty
      · have := boolAffineRank_le_card_sub_one hne; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        unfold boolAffineRank affineDim; rw [Finset.image_empty, Finset.coe_empty, vectorSpan_empty]; exact finrank_bot ℝ _
    have hrk0 : rk = 0 := by omega
    rw [hrk0, Nat.cast_zero, sub_zero]
    exact finEntropy_nonneg (pushforwardLaw_nonneg hp0 _) (le_of_eq (pushforwardLaw_sum_eq_one hp1 _))
  · have hrkR : (rk : ℝ) ≤ (boolAffineRank S : ℝ) := Nat.cast_le.mpr hrk
    linarith

/-- **Core Variational Soundness**: a single verified `VarEntry` certifies the weighted
sum of node deficits across `groups` on canonical orbit `o`. -/
theorem variational_groups_bound_of_varEntry {d : ℕ} (o : FullOrbitCert)
    (ho : checkFullOrbit d o = true)
    (hrank : boolAffineRank (maskToFinset d o.mask) = d)
    (groups : List (ℕ × ℕ))
    (hgroups_lt : ∀ g ∈ groups, g.1 < 2 ^ (maskToPoints d o.mask).length)
    (e : VarEntry) (he_chk : checkVarEntry e = true)
    (he_nf : e.numForms = o.forms.length)
    (he_key : e.key = labelledMaps (maskToPoints d o.mask).length o.forms groups)
    (cap5 : ℤ)
    (hu_le : ((BTree.getMSB 8 expTree e.expIdx).1 : ℤ) ≤
      (5 * d + (groups.map fun g => g.2 * rankLower d (maskToPoints d o.mask) g.1).sum : ℤ) * (U_CAP : ℤ) + cap5)
    (p : {f // f ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    5 * nodeDeficit Subset.rfl p +
      (groups.map fun g => (g.2 : ℝ) * nodeDeficit (submaskFinset_subset d o.mask g.1) p).sum ≤
      (cap5 : ℝ) / (U_CAP : ℝ) := by
  classical
  let pts := maskToPoints d o.mask
  let X0 := maskToFinset d o.mask
  unfold checkFullOrbit at ho
  simp only [Bool.and_eq_true] at ho
  have hadj : checkAdjugate d o.mask o.basisIdx o.det o.coeffs o.forms = true := ho.1.1
  have hmem_form : ∀ f : {f // f ∈ boolAffineForms X0}, formMask pts f.1 ∈ o.forms := fun f =>
    boolAffineForms_mask_mem_of_checkAdjugate hadj f.2
  -- Map each Boolean affine form on `X0` injectively to its index in `o.forms`!
  have hidx_ex : ∀ f : {f // f ∈ boolAffineForms X0}, ∃ i : Fin o.forms.length, o.forms[i] = formMask pts f.1 := fun f => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hmem_form f)
    exact ⟨⟨i, hi⟩, hget⟩
  choose idxOfForm hidxOfForm using hidx_ex
  have hidx_inj : Function.Injective idxOfForm := fun f1 f2 h => by
    have hfm : formMask pts f1.1 = formMask pts f2.1 := by rw [← hidxOfForm f1, ← hidxOfForm f2, h]
    have hwhole_lt : 2 ^ pts.length - 1 < 2 ^ pts.length := by
      have := Nat.pow_pos (a := 2) (n := pts.length) (by norm_num); omega
    have hreq : restrictForm (submaskFinset_subset d o.mask (2 ^ pts.length - 1)) f1 =
        restrictForm (submaskFinset_subset d o.mask (2 ^ pts.length - 1)) f2 :=
      (restrictForm_eq_iff_normMask hwhole_lt f1 f2).mpr (by rw [hfm])
    have hw := submaskFinset_whole d o.mask
    apply Subtype.ext; funext x
    have hcf := congrFun (congrArg Subtype.val hreq) x
    change canonForm (submaskFinset d pts (2 ^ pts.length - 1)) f1.1 x =
      canonForm (submaskFinset d pts (2 ^ pts.length - 1)) f2.1 x at hcf
    rw [hw, canonForm_eq_self_of_mem f1.2, canonForm_eq_self_of_mem f2.2] at hcf
    exact hcf
  -- Push `p` forward along `idxOfForm` to `p' : Fin o.forms.length → ℝ`
  let p' : Fin o.forms.length → ℝ := pushforwardLaw p idxOfForm
  have hp'0 : ∀ i, 0 ≤ p' i := pushforwardLaw_nonneg hp0 _
  have hp'1 : ∑ i, p' i = 1 := pushforwardLaw_sum_eq_one hp1 _
  have hH_eq : finEntropy p' = finEntropy p := finEntropy_pushforward_of_inj hidx_inj
  -- Build projection family `π` for `projs := labelledMaps pts.length o.forms groups`
  set projs := labelledMaps pts.length o.forms groups
  have hvar_chk : checkVarCert o.forms.length projs e.wits (BTree.getMSB 8 expTree e.expIdx).2 = true := by
    unfold checkVarEntry at he_chk
    rw [he_nf, he_key] at he_chk; exact he_chk
  have hexp_bd := expTree_sound e.expIdx
  let π : ∀ j : Fin projs.length, Fin o.forms.length → Fin (o.forms.length + 1) := fun j i =>
    ⟨min ((projs[j]).1.getD i.1 0) o.forms.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  -- Check that `projs[j].1.getD i 0 < o.forms.length` for every `j, i`!
  have hproj_lt_mem : ∀ pw ∈ projs, ∀ i < o.forms.length, pw.1.getD i 0 < o.forms.length := by
    intro pw hpw i hi
    unfold projs labelledMaps at hpw
    obtain ⟨⟨span, w⟩, _, hsome⟩ := List.mem_filterMap.mp hpw
    dsimp only at hsome
    by_cases hgt : 1 < (canonLabelsLoop (o.forms.map (normMask pts.length span)) []).2
    · rw [if_pos hgt] at hsome
      injection hsome with hEq
      have h1 : pw.1 = (canonLabelsLoop (o.forms.map (normMask pts.length span)) []).1 := by
        rw [← hEq]
      rw [h1]
      have hcs := (canonLabels_spec (o.forms.map (normMask pts.length span))).2.1 i (by simp [hi])
      simpa using hcs
    · rw [if_neg hgt] at hsome; simp at hsome
  have hproj_lt : ∀ (j : Fin projs.length) (i : Fin o.forms.length),
      (projs[j]).1.getD i.1 0 < o.forms.length := fun j i =>
    hproj_lt_mem projs[j] (List.getElem_mem j.2) i.1 i.2
  have hfiber : ∀ (j : Fin projs.length) (i1 i2 : Fin o.forms.length),
      π j i1 = π j i2 ↔ (projs[j]).1.getD i1.1 0 = (projs[j]).1.getD i2.1 0 := fun j i1 i2 => by
    simp only [π, Fin.mk.injEq]
    rw [Nat.min_eq_left (hproj_lt j i1).le, Nat.min_eq_left (hproj_lt j i2).le]
  have hvar := variational_of_checkVarCert hvar_chk hexp_bd π hfiber p' hp'0 hp'1
  rw [hH_eq] at hvar
  -- Relate `∑ j : Fin projs.length, (projs[j].2 : ℝ) * H(π_j _* p')` to the `groups` sum!
  have hsum_eq :
      (∑ j : Fin projs.length, ((projs[j]).2 : ℝ) * finEntropy (pushforwardLaw p' (π j))) =
      (groups.map fun g => (g.2 : ℝ) * finEntropy (pushforwardLaw p (restrictForm (submaskFinset_subset d o.mask g.1)))).sum := by
    -- Rewrite LHS as `(projs.map fun pw => (pw.2 : ℝ) * finEntropy (pushforwardLaw p' (fun i => ⟨min (pw.1.getD i.1 0) o.forms.length, ...⟩))).sum`!
    let evalProj : List ℕ × ℕ → ℝ := fun pw =>
      (pw.2 : ℝ) * finEntropy (pushforwardLaw p' (fun i : Fin o.forms.length =>
        (⟨min (pw.1.getD i.1 0) o.forms.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (o.forms.length + 1))))
    have hlhs : (∑ j : Fin projs.length, ((projs[j]).2 : ℝ) * finEntropy (pushforwardLaw p' (π j))) =
        (projs.map evalProj).sum := by
      have hlist : ∀ (l : List (List ℕ × ℕ)) (F : List ℕ × ℕ → ℝ),
          (∑ j : Fin l.length, F l[j]) = (l.map F).sum := by
        intro l F; induction l with
        | nil => simp
        | cons a t ih => exact (Fin.sum_univ_succ (fun j : Fin (t.length + 1) => F (a :: t)[j])).trans (by rw [List.map_cons, List.sum_cons, ← ih]; rfl)
      exact hlist projs evalProj
    rw [hlhs]
    -- Prove by induction on any sublist `gs` with `∀ g ∈ gs, g.1 < 2 ^ pts.length`!
    have hind : ∀ (gs : List (ℕ × ℕ)), (∀ g ∈ gs, g.1 < 2 ^ pts.length) →
        ((labelledMaps pts.length o.forms gs).map evalProj).sum =
        (gs.map fun g => (g.2 : ℝ) * finEntropy (pushforwardLaw p (restrictForm (submaskFinset_subset d o.mask g.1)))).sum := by
      intro gs; induction gs with
      | nil => intro _; simp [labelledMaps]
      | cons g rest ih =>
        intro hgs
        have hg_lt : g.1 < 2 ^ pts.length := hgs g (List.mem_cons_self ..)
        have hrest := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
        unfold labelledMaps
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        let res := canonLabelsLoop (o.forms.map (normMask pts.length g.1)) []
        have hcs := canonLabels_spec (o.forms.map (normMask pts.length g.1))
        by_cases hgt1 : 1 < res.2
        · rw [if_pos hgt1]; simp only [List.map_cons, List.sum_cons]
          have hterm : evalProj (res.1, g.2) =
              (g.2 : ℝ) * finEntropy (pushforwardLaw p (restrictForm (submaskFinset_subset d o.mask g.1))) := by
            dsimp only [evalProj]; congr 1
            rw [show p' = pushforwardLaw p idxOfForm from rfl, pushforwardLaw_comp]
            apply finEntropy_pushforward_of_fiber_eq
            intro f1 f2
            simp only [Function.comp_apply, Fin.mk.injEq]
            have hlt1 := hcs.2.1 (idxOfForm f1).1 (by simp [(idxOfForm f1).2])
            have hlt2 := hcs.2.1 (idxOfForm f2).1 (by simp [(idxOfForm f2).2])
            simp only [List.length_map] at hlt1 hlt2
            rw [Nat.min_eq_left hlt1.le, Nat.min_eq_left hlt2.le]
            rw [hcs.2.2.1 _ (by simp [(idxOfForm f1).2]) _ (by simp [(idxOfForm f2).2])]
            rw [getD_eq_getElem _ 0 (by simp [(idxOfForm f1).2]),
                getD_eq_getElem _ 0 (by simp [(idxOfForm f2).2]),
                List.getElem_map, List.getElem_map]
            have hf1 : o.forms[(idxOfForm f1).1]'(idxOfForm f1).2 = formMask pts f1.1 := hidxOfForm f1
            have hf2 : o.forms[(idxOfForm f2).1]'(idxOfForm f2).2 = formMask pts f2.1 := hidxOfForm f2
            rw [hf1, hf2]
            exact (restrictForm_eq_iff_normMask hg_lt f1 f2).symm
          rw [hterm]; exact congrArg (_ + ·) hrest
        · rw [if_neg hgt1]
          have hconst : ∀ f1 f2 : {f // f ∈ boolAffineForms X0},
              restrictForm (submaskFinset_subset d o.mask g.1) f1 =
              restrictForm (submaskFinset_subset d o.mask g.1) f2 := fun f1 f2 => by
            refine (restrictForm_eq_iff_normMask hg_lt f1 f2).mpr ?_
            have h1 := hcs.2.2.2 (Nat.le_of_not_lt hgt1) (idxOfForm f1).1 (by simp [(idxOfForm f1).2])
              (idxOfForm f2).1 (by simp [(idxOfForm f2).2])
            rw [getD_eq_getElem _ 0 (by simp [(idxOfForm f1).2]),
                getD_eq_getElem _ 0 (by simp [(idxOfForm f2).2]),
                List.getElem_map, List.getElem_map] at h1
            have hf1 : o.forms[(idxOfForm f1).1]'(idxOfForm f1).2 = formMask pts f1.1 := hidxOfForm f1
            have hf2 : o.forms[(idxOfForm f2).1]'(idxOfForm f2).2 = formMask pts f2.1 := hidxOfForm f2
            rwa [hf1, hf2] at h1
          rw [finEntropy_const_pushforward p hp0 hp1 _ hconst, mul_zero, zero_add]
          exact hrest
    exact hind groups hgroups_lt
  rw [hsum_eq] at hvar
  -- Subtract `5 * d + ∑ g.2 * rankLower` from both sides!
  have hroot_le : nodeDeficit Subset.rfl p ≤ finEntropy p - (d : ℝ) := by
    have h1 := nodeDeficit_le_entropy_sub_rankLower Subset.rfl hp0 hp1 (le_of_eq hrank.symm)
    rwa [show pushforwardLaw p (restrictForm Subset.rfl) = p by
      rw [restrictForm_refl X0, pushforwardLaw_id]] at h1
  have hgrp_le : (groups.map fun g => (g.2 : ℝ) * nodeDeficit (submaskFinset_subset d o.mask g.1) p).sum ≤
      (groups.map fun g => (g.2 : ℝ) * finEntropy (pushforwardLaw p (restrictForm (submaskFinset_subset d o.mask g.1)))).sum -
      ((groups.map fun g => g.2 * rankLower d pts g.1).sum : ℕ) := by
    clear * - hp0 hp1
    induction groups with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      have h1 := nodeDeficit_le_entropy_sub_rankLower (submaskFinset_subset d o.mask g.1) hp0 hp1
        (rankLower_le_boolAffineRank d pts g.1)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg g.2)
      linarith
  have hU_pos : (0 : ℝ) < (U_CAP : ℝ) := by unfold U_CAP; norm_num
  have huR : ((BTree.getMSB 8 expTree e.expIdx).1 : ℝ) / (U_CAP : ℝ) ≤
      (5 * (d : ℝ) + ((groups.map fun g => g.2 * rankLower d pts g.1).sum : ℕ)) + (cap5 : ℝ) / (U_CAP : ℝ) := by
    set S_rk : ℕ := (groups.map fun g => g.2 * rankLower d pts g.1).sum
    rw [div_le_iff₀ hU_pos, add_mul, div_mul_cancel₀ _ hU_pos.ne']
    have hcast : (((BTree.getMSB 8 expTree e.expIdx).1 : ℤ) : ℝ) ≤
        ((((5 * d + S_rk : ℕ) : ℤ) * (U_CAP : ℤ) + cap5 : ℤ) : ℝ) := by
      exact_mod_cast hu_le
    push_cast at hcast; linarith
  linarith

/-! ## 5. Stream-Threaded Orbit Checker (`checkOrbitStream`) & Soundness -/

/-- Option-threading list fold for witness streams. -/
def foldlOption {α : Type*} (f : α → List ℕ → Option (List ℕ)) : List α → List ℕ → Option (List ℕ)
  | [], s => some s
  | a :: as, s =>
    match f a s with
    | none => none
    | some s' => foldlOption f as s'

lemma foldlOption_isSome_mem {α : Type*} {f : α → List ℕ → Option (List ℕ)}
    {l : List α} {s : List ℕ} (h : (foldlOption f l s).isSome = true) :
    ∀ x ∈ l, ∃ s', (f x s').isSome = true := by
  induction l generalizing s with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
    intro x hx
    unfold foldlOption at h
    cases hfa : f a s with
    | none => rw [hfa] at h; simp at h
    | some s1 =>
      rw [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨s, by rw [hfa]; rfl⟩
      · exact ih h x hmem

/-- Check a single variational (or bypass) step consuming 0 (if bypassed) or 1 index from `idxs`. -/
def checkOneVarStep (varDepth : ℕ) (varTree : BTree VarEntry)
    (d n : ℕ) (pts forms : List ℕ) (groups : List (ℕ × ℕ)) (cap5 : ℤ)
    (bypass : Bool) (idxs : List ℕ) : Option (List ℕ) :=
  if bypass then some idxs
  else
    match idxs with
    | [] => none
    | idx :: rest =>
      let e := BTree.getMSB varDepth varTree idx
      let deg5 : ℕ := 5 * d + (groups.map fun g => g.2 * rankLower d pts g.1).sum
      let (u, _) := BTree.getMSB 8 expTree e.expIdx
      if e.numForms == forms.length &&
         e.key == labelledMaps n forms groups &&
         decide ((u : ℤ) ≤ (deg5 : ℤ) * (U_CAP : ℤ) + cap5) then
        some rest
      else none

private lemma checkOneVarStep_sound {varDepth d : ℕ} {varTree : BTree VarEntry}
    (htree : BTree.all checkVarEntry varTree = true)
    (o : FullOrbitCert) (ho : checkFullOrbit d o = true)
    (hrank : boolAffineRank (maskToFinset d o.mask) = d)
    (groups : List (ℕ × ℕ))
    (hgroups_lt : ∀ g ∈ groups, g.1 < 2 ^ (maskToPoints d o.mask).length)
    (cap5 : ℤ) (bypass : Bool) (idxs : List ℕ)
    (hok : (checkOneVarStep varDepth varTree d (maskToPoints d o.mask).length
      (maskToPoints d o.mask) o.forms groups cap5 bypass idxs).isSome = true) :
    bypass = true ∨
    ∀ (p : {f // f ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ),
      (∀ f, 0 ≤ p f) → (∑ f, p f = 1) →
      5 * nodeDeficit Subset.rfl p +
        (groups.map fun g => (g.2 : ℝ) * nodeDeficit (submaskFinset_subset d o.mask g.1) p).sum ≤
        (cap5 : ℝ) / (U_CAP : ℝ) := by
  unfold checkOneVarStep at hok
  by_cases hb : bypass = true
  · exact Or.inl hb
  · rw [if_neg hb] at hok
    cases idxs with
    | nil => simp at hok
    | cons idx rest =>
      dsimp only at hok
      split_ifs at hok with hcond
      · right; intro p hp0 hp1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact variational_groups_bound_of_varEntry o ho hrank groups hgroups_lt
          (BTree.getMSB varDepth varTree idx)
          (BTree.all_getMSB varDepth varTree idx htree)
          hcond.1.1 hcond.1.2 cap5 hcond.2 p hp0 hp1
      · simp at hok

/-- Full low-rank orbit verification stream checker (mirrors `independent_caps.py` `examine()`). -/
def checkOrbitStream (d varDepth : ℕ) (varTree : BTree VarEntry)
    (o : FullOrbitCert) (idxs : List ℕ) : Option (List ℕ) :=
  let pts := maskToPoints d o.mask
  let n := pts.length
  let whole := 2 ^ n - 1
  foldlOption (fun j s0 =>
    let a := coordMask pts j
    let b := whole - a
    let aa := popN n a
    let bb := popN n b
    let cap2 := 5 * getPairFast aa bb
    let byp2 := decide (5 * (scalarFast n + scalarFast aa + scalarFast bb) ≤ cap2)
    match checkOneVarStep varDepth varTree d n pts o.forms [(a, 5), (b, 5)] cap2 byp2 s0 with
    | none => none
    | some s1 =>
      if n > 12 then some s1
      else
        let sA := splitsMask n o.forms a
        let sB := splitsMask n o.forms b
        foldlOption (fun (a1, a2) s2 =>
          foldlOption (fun (b1, b2) s3 =>
            let ca1 := popN n a1; let ca2 := popN n a2
            let cb1 := popN n b1; let cb2 := popN n b2
            let cap7 := 5 * getSevenFast ca1 ca2 cb1 cb2
            let byp7 := decide (5 * cap7FallbackFast ca1 ca2 cb1 cb2 ≤ cap7)
            let grps7 := [(a, 5), (b, 5), (a1, 5), (a2, 5), (b1, 5), (b2, 5)]
            match checkOneVarStep varDepth varTree d n pts o.forms grps7 cap7 byp7 s3 with
            | none => none
            | some s4 =>
              if n > 8 then some s4
              else
                let sa1 := splitsMask n o.forms a1
                let sa2 := splitsMask n o.forms a2
                let sb1 := splitsMask n o.forms b1
                let sb2 := splitsMask n o.forms b2
                foldlOption (fun (a11, a12) s5 =>
                  foldlOption (fun (a21, a22) s6 =>
                    foldlOption (fun (b11, b12) s7 =>
                      foldlOption (fun (b21, b22) s8 =>
                        let cap15 := getFifteenFast (popN n a11) (popN n a12) (popN n a21) (popN n a22)
                          (popN n b11) (popN n b12) (popN n b21) (popN n b22)
                        let byp15 := decide (cap15FallbackFast (popN n a11) (popN n a12) (popN n a21) (popN n a22)
                          (popN n b11) (popN n b12) (popN n b21) (popN n b22) ≤ cap15)
                        let grps15 := [(a, 5), (b, 5), (a1, 5), (a2, 5), (b1, 5), (b2, 5),
                          (a11, 3), (a12, 3), (a21, 3), (a22, 3), (b11, 3), (b12, 3), (b21, 3), (b22, 3)]
                        checkOneVarStep varDepth varTree d n pts o.forms grps15 cap15 byp15 s8
                      ) sb2 s7
                    ) sb1 s6
                  ) sa2 s5
                ) sa1 s4
          ) sB s2
        ) sA s1
  ) (List.range d) idxs

/-- Check a chunk of orbits `(d, o)` against a single `varTree` and witness stream. -/
def checkOrbitsList (d varDepth : ℕ) (varTree : BTree VarEntry)
    (orbits : List FullOrbitCert) (idxs : List ℕ) : Bool :=
  (foldlOption (checkOrbitStream d varDepth varTree) orbits idxs).isSome

/-! ## 6. Coordinate-Split Fallback & Symmetry Helpers for Orbit Soundness -/

lemma cap7Fallback_bound_coord (hd4_table : D4TableHyp) (hpairs : UniversalCoordPairCapHyp)
    {r : ℕ} {A1 A2 B1 B2 : Finset (Fin r → Bool)}
    (hdisjA : Disjoint A1 A2) (hdisjB : Disjoint B1 B2) (hdisjAB : Disjoint (A1 ∪ A2) (B1 ∪ B2))
    (hAB : IsCoordSplit (A1 ∪ A2) (B1 ∪ B2)) (hA : IsCoordSplit A1 A2) (hB : IsCoordSplit B1 B2)
    (hcard : ((A1 ∪ A2) ∪ (B1 ∪ B2)).card ≤ 128)
    (p : {f // f ∈ boolAffineForms ((A1 ∪ A2) ∪ (B1 ∪ B2))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit Subset.rfl p +
      nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
      nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
      nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
      nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
      nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p ≤
      (cap7Fallback A1.card A2.card B1.card B2.card : ℝ) / (U_CAP : ℝ) := by
  let A := A1 ∪ A2
  let B := B1 ∪ B2
  let X := A ∪ B
  have hcardA : A.card = A1.card + A2.card := Finset.card_union_of_disjoint hdisjA
  have hcardB : B.card = B1.card + B2.card := Finset.card_union_of_disjoint hdisjB
  have hcardX : X.card = A1.card + A2.card + B1.card + B2.card := by
    rw [Finset.card_union_of_disjoint hdisjAB, hcardA, hcardB]; omega
  unfold cap7Fallback
  by_cases hmin0 : min (A1.card + A2.card) (B1.card + B2.card) = 0
  · rw [if_pos (beq_iff_eq.mpr hmin0), Int.cast_zero, zero_div]
    have hXle1 : X.card ≤ 1 := by
      by_contra h2
      have hAB2 : 2 ≤ A.card + B.card := by rw [← Finset.card_union_of_disjoint hdisjAB]; dsimp only [X, A, B] at h2; omega
      have ⟨ha, hb⟩ := hAB.1 hAB2
      dsimp only [A, B] at ha hb hcardA hcardB
      omega
    have hnd0 : ∀ {S : Finset (Fin r → Bool)} (hSX : S ⊆ X), nodeDeficit hSX p = 0 := fun hSX => by
      unfold nodeDeficit; rw [if_pos ((Finset.card_le_card hSX).trans hXle1)]
    rw [hnd0 Subset.rfl, hnd0 Finset.subset_union_left, hnd0 Finset.subset_union_right,
        hnd0 _, hnd0 _, hnd0 _, hnd0 _]; norm_num
  · rw [if_neg (by simp [beq_false_of_ne hmin0])]
    have hscX := scalar_nodeDeficit_full_of_d4 hd4_table Subset.rfl hcard hp0 hp1
    have hscA := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.subset_union_left : A ⊆ X)
      ((Finset.card_le_card Finset.subset_union_left).trans hcard) hp0 hp1
    have hscB := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.subset_union_right : B ⊆ X)
      ((Finset.card_le_card Finset.subset_union_right).trans hcard) hp0 hp1
    have hscA1 := scalar_nodeDeficit_full_of_d4 hd4_table
      (Finset.subset_union_left.trans Finset.subset_union_left : A1 ⊆ X)
      ((Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left : A1 ⊆ X)).trans hcard) hp0 hp1
    have hscA2 := scalar_nodeDeficit_full_of_d4 hd4_table
      (Finset.subset_union_right.trans Finset.subset_union_left : A2 ⊆ X)
      ((Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left : A2 ⊆ X)).trans hcard) hp0 hp1
    have hscB1 := scalar_nodeDeficit_full_of_d4 hd4_table
      (Finset.subset_union_left.trans Finset.subset_union_right : B1 ⊆ X)
      ((Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_right : B1 ⊆ X)).trans hcard) hp0 hp1
    have hscB2 := scalar_nodeDeficit_full_of_d4 hd4_table
      (Finset.subset_union_right.trans Finset.subset_union_right : B2 ⊆ X)
      ((Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_right : B2 ⊆ X)).trans hcard) hp0 hp1
    have hpAB := hpairs r A B hdisjAB hAB hcard p hp0 hp1
    let pA := pushforwardLaw p (restrictForm (Finset.subset_union_left : A ⊆ X))
    have hpA := hpairs r A1 A2 hdisjA hA ((Finset.card_le_card Finset.subset_union_left).trans hcard) pA
      (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
    rw [nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward] at hpA
    let pB := pushforwardLaw p (restrictForm (Finset.subset_union_right : B ⊆ X))
    have hpB := hpairs r B1 B2 hdisjB hB ((Finset.card_le_card Finset.subset_union_right).trans hcard) pB
      (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
    rw [nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward] at hpB
    rw [hcardX] at hscX; rw [hcardA] at hscA hpAB; rw [hcardB] at hscB hpAB
    have hU : (0 : ℝ) < (U_CAP : ℝ) := by unfold U_CAP; norm_num
    have hbound1 :
        nodeDeficit Subset.rfl p + nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p ≤
        ((getPairCap (A1.card + A2.card) (B1.card + B2.card) + scalarCapFull A1.card + scalarCapFull A2.card +
          scalarCapFull B1.card + scalarCapFull B2.card : ℤ) : ℝ) / (U_CAP : ℝ) := by
      push_cast; rw [add_div, add_div, add_div, add_div]; linarith
    have hbound2 :
        nodeDeficit Subset.rfl p + nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
        nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
        nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p ≤
        ((scalarCapFull (A1.card + A2.card + B1.card + B2.card) + getPairCap A1.card A2.card +
          getPairCap B1.card B2.card : ℤ) : ℝ) / (U_CAP : ℝ) := by
      push_cast; rw [add_div, add_div]; linarith
    dsimp only
    by_cases hmax :
        scalarCapFull (A1.card + A2.card + B1.card + B2.card) + scalarCapFull (A1.card + A2.card) +
          scalarCapFull (B1.card + B2.card) - getPairCap (A1.card + A2.card) (B1.card + B2.card) ≥
        (scalarCapFull (A1.card + A2.card) + scalarCapFull A1.card + scalarCapFull A2.card - getPairCap A1.card A2.card) +
        (scalarCapFull (B1.card + B2.card) + scalarCapFull B1.card + scalarCapFull B2.card - getPairCap B1.card B2.card)
    · rw [max_eq_left hmax]
      convert hbound1 using 2; congr 1; ring
    · rw [max_eq_right (le_of_not_ge hmax)]
      convert hbound2 using 2; congr 1; ring

lemma cap15Fallback_bound_coord (hd4_table : D4TableHyp) (hsevens : UniversalCoordSevenCapHyp)
    {r : ℕ} {a1 a2 a3 a4 b1 b2 b3 b4 : Finset (Fin r → Bool)}
    (hda12 : Disjoint a1 a2) (hda34 : Disjoint a3 a4) (hda : Disjoint (a1 ∪ a2) (a3 ∪ a4))
    (hdb12 : Disjoint b1 b2) (hdb34 : Disjoint b3 b4) (hdb : Disjoint (b1 ∪ b2) (b3 ∪ b4))
    (hdAB : Disjoint ((a1 ∪ a2) ∪ (a3 ∪ a4)) ((b1 ∪ b2) ∪ (b3 ∪ b4)))
    (hAB : IsCoordSplit ((a1 ∪ a2) ∪ (a3 ∪ a4)) ((b1 ∪ b2) ∪ (b3 ∪ b4)))
    (hA : IsCoordSplit (a1 ∪ a2) (a3 ∪ a4)) (hB : IsCoordSplit (b1 ∪ b2) (b3 ∪ b4))
    (ha12 : IsCoordSplit a1 a2) (ha34 : IsCoordSplit a3 a4)
    (hb12 : IsCoordSplit b1 b2) (hb34 : IsCoordSplit b3 b4)
    (hcard : (((a1 ∪ a2) ∪ (a3 ∪ a4)) ∪ ((b1 ∪ b2) ∪ (b3 ∪ b4))).card ≤ 128)
    (p : {f // f ∈ boolAffineForms (((a1 ∪ a2) ∪ (a3 ∪ a4)) ∪ ((b1 ∪ b2) ∪ (b3 ∪ b4)))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    5 * (nodeDeficit Subset.rfl p +
         nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
         nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
         nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
         nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
         nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p) +
    3 * (nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)) p) ≤
      (cap15Fallback a1.card a2.card a3.card a4.card b1.card b2.card b3.card b4.card : ℝ) / (U_CAP : ℝ) := by
  let A1 := a1 ∪ a2; let A2 := a3 ∪ a4; let B1 := b1 ∪ b2; let B2 := b3 ∪ b4
  let A := A1 ∪ A2; let B := B1 ∪ B2; let X := A ∪ B
  have hscX := scalar_nodeDeficit_full_of_d4 hd4_table Subset.rfl hcard hp0 hp1
  have h7top := hsevens r A1 A2 B1 B2 hda hdb hdAB hAB hA hB hcard p hp0 hp1
  let pA := pushforwardLaw p (restrictForm (Finset.subset_union_left : A ⊆ X))
  have h7A := hsevens r a1 a2 a3 a4 hda12 hda34 hda hA ha12 ha34
    ((Finset.card_le_card Finset.subset_union_left).trans hcard) pA
    (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
  rw [nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward,
      nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward] at h7A
  let pB := pushforwardLaw p (restrictForm (Finset.subset_union_right : B ⊆ X))
  have h7B := hsevens r b1 b2 b3 b4 hdb12 hdb34 hdb hB hb12 hb34
    ((Finset.card_le_card Finset.subset_union_right).trans hcard) pB
    (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
  rw [nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward,
      nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward, nodeDeficit_pushforward] at h7B
  have hcA1 : A1.card = a1.card + a2.card := Finset.card_union_of_disjoint hda12
  have hcA2 : A2.card = a3.card + a4.card := Finset.card_union_of_disjoint hda34
  have hcB1 : B1.card = b1.card + b2.card := Finset.card_union_of_disjoint hdb12
  have hcB2 : B2.card = b3.card + b4.card := Finset.card_union_of_disjoint hdb34
  have hcX : X.card = a1.card + a2.card + a3.card + a4.card + b1.card + b2.card + b3.card + b4.card := by
    rw [Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hda, Finset.card_union_of_disjoint hdb,
        hcA1, hcA2, hcB1, hcB2]; omega
  rw [hcA1, hcA2, hcB1, hcB2] at h7top
  rw [hcX] at hscX
  unfold cap15Fallback; dsimp only; push_cast
  rw [add_div, mul_div_assoc, mul_div_assoc, add_div, add_div]
  linarith

/-- Any coordinate split `(S1, S2)` of `submaskFinset d pts g` appears (up to order) in `splitsMask`. -/
lemma submaskFinset_splitsMask_exists {d : ℕ} (o : FullOrbitCert)
    (ho : checkFullOrbit d o = true)
    {g : ℕ} (hg : g < 2 ^ (maskToPoints d o.mask).length)
    {S1 S2 : Finset (Fin d → Bool)}
    (hdisj : Disjoint S1 S2) (hunion : S1 ∪ S2 = submaskFinset d (maskToPoints d o.mask) g)
    (hsplit : IsAffineSplit (maskToFinset d o.mask) S1 S2) :
    let pts := maskToPoints d o.mask
    ∃ l r, (l, r) ∈ splitsMask pts.length o.forms g ∧
      l < 2 ^ pts.length ∧ r < 2 ^ pts.length ∧
      ((S1 = submaskFinset d pts l ∧ S2 = submaskFinset d pts r) ∨
       (S1 = submaskFinset d pts r ∧ S2 = submaskFinset d pts l)) := by
  intro pts
  have hnodup := maskToPoints_nodup d o.mask
  have hlt : ∀ p ∈ pts, p < 2 ^ d := fun _ hp => maskToPoints_lt hp
  have hcard_g : S1.card + S2.card = popN pts.length g := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_submaskFinset hnodup hlt g]
  by_cases hle1 : popN pts.length g ≤ 1
  · refine ⟨g, 0, by unfold splitsMask; rw [if_pos hle1]; simp, hg, Nat.pow_pos (by norm_num), ?_⟩
    rw [submaskFinset_zero]
    by_cases h1 : S1.card = 0
    · have hs1 : S1 = ∅ := Finset.card_eq_zero.mp h1
      rw [hs1, Finset.empty_union] at hunion
      exact Or.inr ⟨hs1, hunion⟩
    · have h2 : S2.card = 0 := by omega
      have hs2 : S2 = ∅ := Finset.card_eq_zero.mp h2
      rw [hs2, Finset.union_empty] at hunion
      exact Or.inl ⟨hunion, hs2⟩
  · have h2 : 2 ≤ S1.card + S2.card := by omega
    obtain ⟨hS1_pos, hS2_pos⟩ := hsplit.1 h2
    obtain ⟨f, val, hf_aff, hS1_c, hS2_c⟩ := hsplit.2 h2
    set X0 := maskToFinset d o.mask
    have hcf_mem : canonForm X0 f ∈ boolAffineForms X0 :=
      canonForm_mem_boolAffineForms hf_aff
    unfold checkFullOrbit at ho; simp only [Bool.and_eq_true] at ho
    set fMask := formMask pts (canonForm X0 f)
    have hf_mem : fMask ∈ o.forms := by simpa [fMask, formMask, pts] using boolAffineForms_mask_mem_of_checkAdjugate ho.1.1 hcf_mem
    have hnot_all : ¬ ∀ x ∈ X0, f x = true := by
      cases val
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hS1_pos
        exact fun hall => Bool.false_ne_true ((hS1_c x hx).symm.trans (hall x (submaskFinset_subset d o.mask g (hunion ▸ Finset.mem_union_left _ hx))))
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hS2_pos
        exact fun hall => Bool.false_ne_true ((by simpa using hS2_c x hx : f x = false).symm.trans (hall x (submaskFinset_subset d o.mask g (hunion ▸ Finset.mem_union_right _ hx))))
    have hcf_on_X0 : ∀ x ∈ X0, canonForm X0 f x = f x := fun x hx => by
      unfold canonForm; rw [if_neg hnot_all, if_pos hx]
    set l0 := bitAndN pts.length g fMask
    set r0 := g - l0
    have hsub_l0 : submaskFinset d pts l0 = (submaskFinset d pts g).filter (fun x => f x = true) := by
      ext x
      rw [Finset.mem_filter]
      simp only [submaskFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi, hli⟩, rfl⟩
        have hba := (bit_bitAndN pts.length g fMask i).mp hli
        obtain ⟨_, hft⟩ := (formMask_bit pts _ i).mp hba.2.2
        have hx_mem : finToPoint (d := d) (pts.getD i 0) ∈ submaskFinset d pts g :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hba.2.1⟩, rfl⟩
        rw [getD_eq_getElem _ 0 hi] at hx_mem ⊢
        rw [hcf_on_X0 _ (submaskFinset_subset d o.mask g hx_mem)] at hft
        exact ⟨⟨i, ⟨hi, hba.2.1⟩, by rw [getD_eq_getElem _ 0 hi]⟩, hft⟩
      · rintro ⟨⟨i, ⟨hi, hgi⟩, rfl⟩, hxc⟩
        have hx_mem : finToPoint (d := d) (pts.getD i 0) ∈ X0 :=
          submaskFinset_subset d o.mask g (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hgi⟩, rfl⟩)
        rw [getD_eq_getElem _ 0 hi] at hx_mem hxc ⊢
        have hft : canonForm X0 f (finToPoint pts[i]) = true := by rw [hcf_on_X0 _ hx_mem]; exact hxc
        have hfm := (formMask_bit pts _ i).mpr ⟨hi, hft⟩
        exact ⟨i, ⟨hi, (bit_bitAndN pts.length g fMask i).mpr ⟨hi, hgi, hfm⟩⟩, by rw [getD_eq_getElem _ 0 hi]⟩
    have ⟨hd_lr, hu_lr⟩ := submaskFinset_split_union hnodup hlt (f := fMask) hg
    have hmatch : (S1 = submaskFinset d pts l0 ∧ S2 = submaskFinset d pts r0) ∨
        (S1 = submaskFinset d pts r0 ∧ S2 = submaskFinset d pts l0) := by
      cases val
      · -- S1 has x c = false, S2 has x c = true ⇒ S2 = l0, S1 = r0!
        have hS2_eq : S2 = submaskFinset d pts l0 := by
          rw [hsub_l0, ← hunion]; ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · intro hx; exact ⟨Or.inr hx, by simpa using hS2_c x hx⟩
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact absurd ((hS1_c x hx1).symm.trans hxt) Bool.false_ne_true
            · exact hx2
        have hS1_eq : S1 = submaskFinset d pts r0 := by
          ext x
          by_cases hx : x ∈ submaskFinset d pts g
          · rw [← hunion] at hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · have hnl0 : x ∉ submaskFinset d pts l0 := by rw [← hS2_eq]; exact Finset.disjoint_left.mp hdisj hx1
              have hxr0 : x ∈ submaskFinset d pts r0 := by
                have hx' : x ∈ submaskFinset d pts l0 ∪ submaskFinset d pts r0 := by rw [hu_lr, ← hunion]; exact Finset.mem_union_left _ hx1
                exact (Finset.mem_union.mp hx').resolve_left hnl0
              simp [hx1, hxr0]
            · have hnr0 : x ∉ submaskFinset d pts r0 := Finset.disjoint_left.mp hd_lr (hS2_eq ▸ hx2)
              have hn1 : x ∉ S1 := Finset.disjoint_right.mp hdisj hx2
              simp [hn1, hnr0]
          · have hn1 : x ∉ S1 := fun h => hx (hunion ▸ Finset.mem_union_left _ h)
            have hnr0 : x ∉ submaskFinset d pts r0 := fun h => hx (hu_lr ▸ Finset.mem_union_right _ h)
            simp [hn1, hnr0]
        exact Or.inr ⟨hS1_eq, hS2_eq⟩
      · -- S1 has x c = true, S2 has x c = false ⇒ S1 = l0, S2 = r0!
        have hS1_eq : S1 = submaskFinset d pts l0 := by
          rw [hsub_l0, ← hunion]; ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · intro hx; exact ⟨Or.inl hx, hS1_c x hx⟩
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact hx1
            · exact absurd ((by simpa using hS2_c x hx2 : f x = false).symm.trans hxt) Bool.false_ne_true
        have hS2_eq : S2 = submaskFinset d pts r0 := by
          ext x
          by_cases hx : x ∈ submaskFinset d pts g
          · rw [← hunion] at hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · have hnr0 : x ∉ submaskFinset d pts r0 := Finset.disjoint_left.mp hd_lr (hS1_eq ▸ hx1)
              have hn2 : x ∉ S2 := Finset.disjoint_left.mp hdisj hx1
              simp [hn2, hnr0]
            · have hnl0 : x ∉ submaskFinset d pts l0 := by rw [← hS1_eq]; exact Finset.disjoint_right.mp hdisj hx2
              have hxr0 : x ∈ submaskFinset d pts r0 := by
                have hx' : x ∈ submaskFinset d pts l0 ∪ submaskFinset d pts r0 := by rw [hu_lr, ← hunion]; exact Finset.mem_union_right _ hx2
                exact (Finset.mem_union.mp hx').resolve_left hnl0
              simp [hx2, hxr0]
          · have hn2 : x ∉ S2 := fun h => hx (hunion ▸ Finset.mem_union_right _ h)
            have hnr0 : x ∉ submaskFinset d pts r0 := fun h => hx (hu_lr ▸ Finset.mem_union_right _ h)
            simp [hn2, hnr0]
        exact Or.inl ⟨hS1_eq, hS2_eq⟩
    have hl0_pos : 0 < l0 := by
      by_contra h0; have hl0 : l0 = 0 := by omega
      rcases hmatch with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hl0, submaskFinset_zero] at h1; rw [h1] at hS1_pos; simp at hS1_pos
      · rw [hl0, submaskFinset_zero] at h2; rw [h2] at hS2_pos; simp at hS2_pos
    have hr0_pos : 0 < r0 := by
      by_contra h0; have hr0 : r0 = 0 := by omega
      rcases hmatch with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [hr0, submaskFinset_zero] at h2; rw [h2] at hS2_pos; simp at hS2_pos
      · rw [hr0, submaskFinset_zero] at h1; rw [h1] at hS1_pos; simp at hS1_pos
    have hmem_sp := mem_splitsMask_of_mem_forms (by omega : 1 < popN pts.length g) hf_mem hl0_pos hr0_pos
    have hl0_lt : l0 < 2 ^ pts.length := bitAndN_lt_pow pts.length g fMask
    have hr0_lt : r0 < 2 ^ pts.length := lt_of_le_of_lt (Nat.sub_le _ _) hg
    dsimp only at hmem_sp
    by_cases hord : l0 ≤ r0
    · rw [if_pos hord] at hmem_sp
      exact ⟨l0, r0, hmem_sp, hl0_lt, hr0_lt, hmatch⟩
    · rw [if_neg hord] at hmem_sp
      exact ⟨r0, l0, hmem_sp, hr0_lt, hl0_lt, hmatch.symm⟩

/-! ## 7. Orbit-Level Pair, Seven, and Fifteen Cap Soundness Theorems -/

private lemma sortPair_comm' (x y : ℕ) : sortPair x y = sortPair y x := by
  unfold sortPair; split_ifs <;> try rfl
  · congr 1 <;> omega
  · omega

private lemma key7_swap12 (a b c d : ℕ) : key7 a b c d = key7 b a c d := by
  unfold key7; rw [sortPair_comm' a b]

private lemma key7_swap34 (a b c d : ℕ) : key7 a b c d = key7 a b d c := by
  unfold key7; rw [sortPair_comm' c d]

private lemma key7_swapAB (a b c d : ℕ) : key7 a b c d = key7 c d a b := by
  unfold key7
  rcases sortPair a b with ⟨p1, p2⟩
  rcases sortPair c d with ⟨q1, q2⟩
  dsimp only
  by_cases h1 : (decide (p1 < q1) || (p1 == q1 && decide (p2 ≤ q2))) = true
  · rw [if_pos h1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    by_cases h2 : (decide (q1 < p1) || (q1 == p1 && decide (q2 ≤ p2))) = true
    · rw [if_pos h2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      have hp1 : p1 = q1 := by omega
      have hp2 : p2 = q2 := by omega
      subst hp1 hp2; rfl
    · rw [if_neg h2]
  · rw [if_neg h1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have h2 : (decide (q1 < p1) || (q1 == p1 && decide (q2 ≤ p2))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
    rw [if_pos h2]

private lemma lookupSeven_eq_of_key7 {a b c d a' b' c' d' : ℕ}
    (h : key7 a b c d = key7 a' b' c' d') : lookupSeven a b c d = lookupSeven a' b' c' d' := by
  unfold lookupSeven; rw [h]

lemma getSevenCap_swap12 (a b c d : ℕ) : getSevenCap a b c d = getSevenCap b a c d := by
  unfold getSevenCap
  rw [lookupSeven_eq_of_key7 (key7_swap12 a b c d)]
  have hcb : cap7Fallback a b c d = cap7Fallback b a c d := by
    unfold cap7Fallback
    simp only [Nat.add_comm a b, getPairCap_comm a b]
    split_ifs
    · rfl
    · congr 1
      · ring
      · congr 1; ring
  rw [hcb]

lemma getSevenCap_swap34 (a b c d : ℕ) : getSevenCap a b c d = getSevenCap a b d c := by
  unfold getSevenCap
  rw [lookupSeven_eq_of_key7 (key7_swap34 a b c d)]
  have hcb : cap7Fallback a b c d = cap7Fallback a b d c := by
    unfold cap7Fallback
    have hsum : a + b + c + d = a + b + d + c := by omega
    simp only [Nat.add_comm c d, getPairCap_comm c d, hsum]
    split_ifs
    · rfl
    · congr 1
      · ring
      · congr 1; ring
  rw [hcb]

lemma getSevenCap_swapAB (a b c d : ℕ) : getSevenCap a b c d = getSevenCap c d a b := by
  unfold getSevenCap
  rw [lookupSeven_eq_of_key7 (key7_swapAB a b c d)]
  have hcb : cap7Fallback a b c d = cap7Fallback c d a b := by
    unfold cap7Fallback
    have hmin : min (a + b) (c + d) = min (c + d) (a + b) := min_comm _ _
    have hsum : a + b + c + d = c + d + a + b := by omega
    rw [hmin]
    split_ifs
    · rfl
    · dsimp only; rw [hsum, getPairCap_comm (a + b) (c + d)]
      congr 1
      · ring
      · congr 1 <;> ring
  rw [hcb]

private lemma lookupFifteen_eq_of_key15 {a1 a2 a3 a4 b1 b2 b3 b4 a1' a2' a3' a4' b1' b2' b3' b4' : ℕ}
    (h : key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a1' a2' a3' a4' b1' b2' b3' b4') :
    lookupFifteen a1 a2 a3 a4 b1 b2 b3 b4 = lookupFifteen a1' a2' a3' a4' b1' b2' b3' b4' := by
  unfold lookupFifteen; rw [h]

private lemma getFifteenCap_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a2 a1 a3 a4 b1 b2 b3 b4 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a2 a1 a3 a4 b1 b2 b3 b4 := by
    unfold cap15Fallback; dsimp only
    rw [Nat.add_comm a1 a2, getSevenCap_swap12 a1 a2 a3 a4]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swap12 a1 a2 a3 a4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a2 a1 a3 a4 b1 b2 b3 b4)
  unfold getFifteenCap; rw [hfb, hlk]

private lemma getFifteenCap_swap34 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1 a2 a4 a3 b1 b2 b3 b4 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a1 a2 a4 a3 b1 b2 b3 b4 := by
    unfold cap15Fallback; dsimp only
    have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = a1 + a2 + a4 + a3 + b1 + b2 + b3 + b4 := by omega
    rw [hsum, Nat.add_comm a3 a4, getSevenCap_swap34 a1 a2 a3 a4]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swap34 a1 a2 a3 a4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a1 a2 a4 a3 b1 b2 b3 b4)
  unfold getFifteenCap; rw [hfb, hlk]

private lemma getFifteenCap_swap56 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1 a2 a3 a4 b2 b1 b3 b4 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a1 a2 a3 a4 b2 b1 b3 b4 := by
    unfold cap15Fallback; dsimp only
    have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = a1 + a2 + a3 + a4 + b2 + b1 + b3 + b4 := by omega
    rw [hsum, Nat.add_comm b1 b2, getSevenCap_swap12 b1 b2 b3 b4]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swap12 b1 b2 b3 b4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a1 a2 a3 a4 b2 b1 b3 b4)
  unfold getFifteenCap; rw [hfb, hlk]

private lemma getFifteenCap_swap78 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1 a2 a3 a4 b1 b2 b4 b3 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a1 a2 a3 a4 b1 b2 b4 b3 := by
    unfold cap15Fallback; dsimp only
    have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = a1 + a2 + a3 + a4 + b1 + b2 + b4 + b3 := by omega
    rw [hsum, Nat.add_comm b3 b4, getSevenCap_swap34 b1 b2 b3 b4]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swap34 b1 b2 b3 b4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a1 a2 a3 a4 b1 b2 b4 b3)
  unfold getFifteenCap; rw [hfb, hlk]

lemma getFifteenCap_symm_child {a1 a2 a3 a4 b1 b2 b3 b4 a1' a2' a3' a4' b1' b2' b3' b4' : ℕ}
    (h12 : (a1 = a1' ∧ a2 = a2') ∨ (a1 = a2' ∧ a2 = a1'))
    (h34 : (a3 = a3' ∧ a4 = a4') ∨ (a3 = a4' ∧ a4 = a3'))
    (h56 : (b1 = b1' ∧ b2 = b2') ∨ (b1 = b2' ∧ b2 = b1'))
    (h78 : (b3 = b3' ∧ b4 = b4') ∨ (b3 = b4' ∧ b4 = b3')) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1' a2' a3' a4' b1' b2' b3' b4' := by
  have s1 : getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1' a2' a3 a4 b1 b2 b3 b4 := by
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact getFifteenCap_swap12 ..
  have s2 : getFifteenCap a1' a2' a3 a4 b1 b2 b3 b4 = getFifteenCap a1' a2' a3' a4' b1 b2 b3 b4 := by
    rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact getFifteenCap_swap34 ..
  have s3 : getFifteenCap a1' a2' a3' a4' b1 b2 b3 b4 = getFifteenCap a1' a2' a3' a4' b1' b2' b3 b4 := by
    rcases h56 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact getFifteenCap_swap56 ..
  have s4 : getFifteenCap a1' a2' a3' a4' b1' b2' b3 b4 = getFifteenCap a1' a2' a3' a4' b1' b2' b3' b4' := by
    rcases h78 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact getFifteenCap_swap78 ..
  exact s1.trans (s2.trans (s3.trans s4))

lemma getFifteenCap_swapA12 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a3 a4 a1 a2 b1 b2 b3 b4 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a3 a4 a1 a2 b1 b2 b3 b4 := by
    unfold cap15Fallback; dsimp only
    have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = a3 + a4 + a1 + a2 + b1 + b2 + b3 + b4 := by omega
    rw [getSevenCap_swap12 (a1 + a2) (a3 + a4), getSevenCap_swapAB a1 a2 a3 a4, hsum]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swapAB a1 a2 a3 a4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a3 a4 a1 a2 b1 b2 b3 b4)
  unfold getFifteenCap; rw [hfb, hlk]

lemma getFifteenCap_swapB12 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap a1 a2 a3 a4 b3 b4 b1 b2 := by
  have hfb : cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 = cap15Fallback a1 a2 a3 a4 b3 b4 b1 b2 := by
    unfold cap15Fallback; dsimp only
    have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = a1 + a2 + a3 + a4 + b3 + b4 + b1 + b2 := by omega
    rw [getSevenCap_swap34 (a1 + a2) (a3 + a4) (b1 + b2) (b3 + b4), getSevenCap_swapAB b1 b2 b3 b4, hsum]
  have hlk := lookupFifteen_eq_of_key15 (by unfold key15; dsimp only; rw [key7_swapAB b1 b2 b3 b4] :
    key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 a1 a2 a3 a4 b3 b4 b1 b2)
  unfold getFifteenCap; rw [hfb, hlk]

lemma getFifteenCap_swapAB (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) :
    getFifteenCap a1 a2 a3 a4 b1 b2 b3 b4 = getFifteenCap b1 b2 b3 b4 a1 a2 a3 a4 := by
  have hk15 : key15 a1 a2 a3 a4 b1 b2 b3 b4 = key15 b1 b2 b3 b4 a1 a2 a3 a4 := by
    unfold key15; dsimp only
    rcases key7 a1 a2 a3 a4 with ⟨p1, p2, p3, p4⟩
    rcases key7 b1 b2 b3 b4 with ⟨q1, q2, q3, q4⟩
    dsimp only
    by_cases h1 : (decide (p1 < q1) || p1 == q1 && (decide (p2 < q2) || p2 == q2 && (decide (p3 < q3) || p3 == q3 && decide (p4 ≤ q4)))) = true
    · rw [if_pos h1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      by_cases h2 : (decide (q1 < p1) || q1 == p1 && (decide (q2 < p2) || q2 == p2 && (decide (q3 < p3) || q3 == p3 && decide (q4 ≤ p4)))) = true
      · rw [if_pos h2]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        have e1 : p1 = q1 := by omega
        have e2 : p2 = q2 := by omega
        have e3 : p3 = q3 := by omega
        have e4 : p4 = q4 := by omega
        subst e1 e2 e3 e4; rfl
      · rw [if_neg h2]
    · rw [if_neg h1]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have h2 : (decide (q1 < p1) || q1 == p1 && (decide (q2 < p2) || q2 == p2 && (decide (q3 < p3) || q3 == p3 && decide (q4 ≤ p4)))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
      rw [if_pos h2]
  unfold getFifteenCap
  rw [lookupFifteen_eq_of_key15 hk15]
  unfold cap15Fallback; dsimp only
  have hsum : a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 = b1 + b2 + b3 + b4 + a1 + a2 + a3 + a4 := by omega
  rw [getSevenCap_swapAB (a1 + a2) (a3 + a4) (b1 + b2) (b3 + b4), hsum]
  have hadd : getSevenCap a1 a2 a3 a4 + getSevenCap b1 b2 b3 b4 = getSevenCap b1 b2 b3 b4 + getSevenCap a1 a2 a3 a4 := add_comm _ _
  rw [add_assoc (scalarCapFull _), hadd, ← add_assoc]

private lemma card_maskToFinset_eq (d mask : ℕ) :
    (maskToFinset d mask).card = (maskToPoints d mask).length := by
  have h1 : (maskToFinset d mask).card = (maskToPoints d mask).toFinset.card := by
    unfold maskToFinset
    rw [Finset.card_image_of_injOn]
    · congr 1; ext v
      simp [maskToPoints]
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu hv
      have := congrArg pointToNat huv
      rwa [pointToNat_finToPoint hu.1, pointToNat_finToPoint hv.1] at this
  rw [h1, List.toFinset_card_of_nodup (maskToPoints_nodup d mask)]

/-- **Orbit Pair-Cap Theorem**: from `checkOrbitStream`, every coordinate split along `j : Fin d`
satisfies the universal pair entropy cap! -/
theorem orbit_pair_cap_of_stream {d varDepth : ℕ} (hd4 : d ≤ 4) (hd4_table : D4TableHyp)
    {varTree : BTree VarEntry} (htree : BTree.all checkVarEntry varTree = true)
    (o : FullOrbitCert) (ho : checkFullOrbit d o = true)
    (hrank : boolAffineRank (maskToFinset d o.mask) = d)
    {idxs : List ℕ} (hstream : (checkOrbitStream d varDepth varTree o idxs).isSome = true)
    (j : Fin d)
    (p : {f // f ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    let X0 := maskToFinset d o.mask
    let A := X0.filter (fun x => x j = true)
    let B := X0.filter (fun x => x j = false)
    nodeDeficit Subset.rfl p + nodeDeficit (Finset.filter_subset (fun x => x j = true) X0) p +
      nodeDeficit (Finset.filter_subset (fun x => x j = false) X0) p ≤
      (getPairCap A.card B.card : ℝ) / (U_CAP : ℝ) := by
  intro X0 A B
  let pts := maskToPoints d o.mask
  let n := pts.length
  have hn16 : n ≤ 16 := by
    have h1 : n ≤ 2 ^ d := by
      unfold n pts maskToPoints; exact (List.length_filter_le _ _).trans (by simp)
    have h2 : 2 ^ d ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hd4
    omega
  have hX0_card : X0.card = n := card_maskToFinset_eq d o.mask
  unfold checkOrbitStream at hstream
  obtain ⟨s0, hs0⟩ := foldlOption_isSome_mem hstream j.1 (List.mem_range.mpr j.2)
  let a := coordMask pts j.1
  let b := 2 ^ n - 1 - a
  have ⟨hA_eq, hB_eq⟩ := submaskFinset_coordMask d o.mask j
  have ha_lt : a < 2 ^ n := (coordMask_spec pts j.1).1
  have hb_lt : b < 2 ^ n := by have := Nat.pow_pos (a := 2) (n := n) (by norm_num); omega
  have hcA : A.card = popN n a := by
    dsimp only [A, X0]; rw [← hA_eq, card_submaskFinset (maskToPoints_nodup d o.mask) (fun _ hp => maskToPoints_lt hp)]
  have hcB : B.card = popN n b := by
    dsimp only [B, X0]; rw [← hB_eq, card_submaskFinset (maskToPoints_nodup d o.mask) (fun _ hp => maskToPoints_lt hp)]
  have hAB_sum : A.card + B.card = n := by
    rw [← hX0_card]
    have hd : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext x; simp [A, B]; cases x j <;> simp
  have hstep_some : (checkOneVarStep varDepth varTree d n pts o.forms [(a, 5), (b, 5)]
      (5 * getPairFast (popN n a) (popN n b))
      (decide (5 * (scalarFast n + scalarFast (popN n a) + scalarFast (popN n b)) ≤
        5 * getPairFast (popN n a) (popN n b))) s0).isSome = true := by
    dsimp only at hs0
    cases hst : checkOneVarStep varDepth varTree d n pts o.forms [(a, 5), (b, 5)]
        (5 * getPairFast (popN n a) (popN n b))
        (decide (5 * (scalarFast n + scalarFast (popN n a) + scalarFast (popN n b)) ≤
          5 * getPairFast (popN n a) (popN n b))) s0 with
    | none => rw [hst] at hs0; simp at hs0
    | some _ => rfl
  have hgrps_lt : ∀ g ∈ ([(a, 5), (b, 5)] : List (ℕ × ℕ)), g.1 < 2 ^ n := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl; exact ha_lt; exact hb_lt
  have hres := checkOneVarStep_sound htree o ho hrank [(a, 5), (b, 5)] hgrps_lt _ _ s0 hstep_some
  have hpf_eq : getPairFast (popN n a) (popN n b) = getPairCap A.card B.card := by
    rw [← hcA, ← hcB, getPairFast_eq (by omega)]
  rcases hres with hbyp | hvar
  · rw [decide_eq_true_eq, scalarFast_eq n (by omega), scalarFast_eq (popN n a) (by omega),
        scalarFast_eq (popN n b) (by omega), hpf_eq, ← hcA, ← hcB] at hbyp
    have hscX := scalar_nodeDeficit_full_of_d4 hd4_table Subset.rfl (by omega : X0.card ≤ 128) hp0 hp1
    have hscA := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.filter_subset (fun x => x j = true) X0)
      ((Finset.card_le_card (Finset.filter_subset _ X0)).trans (by omega : X0.card ≤ 128)) hp0 hp1
    have hscB := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.filter_subset (fun x => x j = false) X0)
      ((Finset.card_le_card (Finset.filter_subset _ X0)).trans (by omega : X0.card ≤ 128)) hp0 hp1
    rw [hX0_card] at hscX
    have hU : (0 : ℝ) < (U_CAP : ℝ) := by unfold U_CAP; norm_num
    have hcap_le : ((scalarCapFull n + scalarCapFull A.card + scalarCapFull B.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
        (getPairCap A.card B.card : ℝ) / (U_CAP : ℝ) := by
      apply div_le_div_of_nonneg_right _ hU.le
      have : scalarCapFull n + scalarCapFull A.card + scalarCapFull B.card ≤ getPairCap A.card B.card := by omega
      exact_mod_cast this
    push_cast at hcap_le; rw [add_div, add_div] at hcap_le
    linarith
  · have hv := hvar p hp0 hp1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
    rw [hpf_eq] at hv
    have hcongr : ∀ {S1 S2 : Finset (Fin d → Bool)} (h1 : S1 ⊆ X0) (h2 : S2 ⊆ X0), S1 = S2 →
        nodeDeficit h1 p = nodeDeficit h2 p := fun _ _ heq => by subst heq; rfl
    have hndA := hcongr (submaskFinset_subset d o.mask a) (Finset.filter_subset (fun x => x j = true) X0) hA_eq
    have hndB := hcongr (submaskFinset_subset d o.mask b) (Finset.filter_subset (fun x => x j = false) X0) hB_eq
    rw [hndA, hndB] at hv
    push_cast at hv; rw [mul_div_assoc] at hv; linarith

/-- **Orbit Seven-Cap Theorem (Affine-Split Version)**: from `checkOrbitStream`, for every
depth-2 affine split of `X0` (`|X0| ≤ 12`) with root split along `j : Fin d`, either
`cap7Fallback ≤ getSevenCap` (handled directly in ambient `Fin r → Bool`) OR the 7-node
entropy deficit sum is bounded by `getSevenCap / U_CAP`! -/
theorem orbit_seven_cap_of_stream {d varDepth : ℕ}
    {varTree : BTree VarEntry} (htree : BTree.all checkVarEntry varTree = true)
    (o : FullOrbitCert) (ho : checkFullOrbit d o = true)
    (hrank : boolAffineRank (maskToFinset d o.mask) = d)
    {idxs : List ℕ} (hstream : (checkOrbitStream d varDepth varTree o idxs).isSome = true)
    (hcard12 : (maskToFinset d o.mask).card ≤ 12)
    (j : Fin d)
    {A1 A2 B1 B2 : Finset (Fin d → Bool)}
    (hdisjA : Disjoint A1 A2) (hdisjB : Disjoint B1 B2)
    (hA_eq : A1 ∪ A2 = (maskToFinset d o.mask).filter (fun x => x j = true))
    (hB_eq : B1 ∪ B2 = (maskToFinset d o.mask).filter (fun x => x j = false))
    (hspA : IsAffineSplit (maskToFinset d o.mask) A1 A2)
    (hspB : IsAffineSplit (maskToFinset d o.mask) B1 B2)
    (p : {f // f ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    cap7Fallback A1.card A2.card B1.card B2.card ≤ getSevenCap A1.card A2.card B1.card B2.card ∨
    let X0 := maskToFinset d o.mask
    have hA_sub : A1 ∪ A2 ⊆ X0 := hA_eq ▸ Finset.filter_subset _ X0
    have hB_sub : B1 ∪ B2 ⊆ X0 := hB_eq ▸ Finset.filter_subset _ X0
    nodeDeficit Subset.rfl p + nodeDeficit hA_sub p + nodeDeficit hB_sub p +
      nodeDeficit (Finset.subset_union_left.trans hA_sub) p +
      nodeDeficit (Finset.subset_union_right.trans hA_sub) p +
      nodeDeficit (Finset.subset_union_left.trans hB_sub) p +
      nodeDeficit (Finset.subset_union_right.trans hB_sub) p ≤
      (getSevenCap A1.card A2.card B1.card B2.card : ℝ) / (U_CAP : ℝ) := by
  let X0 := maskToFinset d o.mask
  have hA_sub : A1 ∪ A2 ⊆ X0 := hA_eq ▸ Finset.filter_subset _ X0
  have hB_sub : B1 ∪ B2 ⊆ X0 := hB_eq ▸ Finset.filter_subset _ X0
  let pts := maskToPoints d o.mask
  let n := pts.length
  have hX0_card : X0.card = n := card_maskToFinset_eq d o.mask
  have hn12 : n ≤ 12 := by dsimp only [X0] at hX0_card; omega
  unfold checkOrbitStream at hstream
  obtain ⟨s0, hs0⟩ := foldlOption_isSome_mem hstream j.1 (List.mem_range.mpr j.2)
  let a := coordMask pts j.1
  let b := 2 ^ n - 1 - a
  have ⟨hAm, hBm⟩ := submaskFinset_coordMask d o.mask j
  have ha_lt : a < 2 ^ n := (coordMask_spec pts j.1).1
  have hb_lt : b < 2 ^ n := by have := Nat.pow_pos (a := 2) (n := n) (by norm_num); omega
  obtain ⟨a1, a2, ha12_mem, ha1_lt, ha2_lt, ha12_eq⟩ :=
    submaskFinset_splitsMask_exists o ho ha_lt hdisjA (hA_eq.trans hAm.symm) hspA
  obtain ⟨b1, b2, hb12_mem, hb1_lt, hb2_lt, hb12_eq⟩ :=
    submaskFinset_splitsMask_exists o ho hb_lt hdisjB (hB_eq.trans hBm.symm) hspB
  dsimp only at hs0
  cases hst1 : checkOneVarStep varDepth varTree d n pts o.forms [(a, 5), (b, 5)]
      (5 * getPairFast (popN n a) (popN n b))
      (decide (5 * (scalarFast n + scalarFast (popN n a) + scalarFast (popN n b)) ≤
        5 * getPairFast (popN n a) (popN n b))) s0 with
  | none => rw [hst1] at hs0; simp at hs0
  | some s1 =>
    rw [hst1] at hs0; dsimp only at hs0; rw [if_neg (by omega : ¬ n > 12)] at hs0
    obtain ⟨s2, hs2⟩ := foldlOption_isSome_mem hs0 (a1, a2) ha12_mem
    obtain ⟨s3, hs3⟩ := foldlOption_isSome_mem hs2 (b1, b2) hb12_mem
    dsimp only at hs3
    set grps7 := [(a, 5), (b, 5), (a1, 5), (a2, 5), (b1, 5), (b2, 5)]
    let ca1 := popN n a1; let ca2 := popN n a2; let cb1 := popN n b1; let cb2 := popN n b2
    have hstep7 : (checkOneVarStep varDepth varTree d n pts o.forms grps7
        (5 * getSevenFast ca1 ca2 cb1 cb2)
        (decide (5 * cap7FallbackFast ca1 ca2 cb1 cb2 ≤ 5 * getSevenFast ca1 ca2 cb1 cb2)) s3).isSome = true := by
      cases h7 : checkOneVarStep varDepth varTree d n pts o.forms grps7
          (5 * getSevenFast ca1 ca2 cb1 cb2)
          (decide (5 * cap7FallbackFast ca1 ca2 cb1 cb2 ≤ 5 * getSevenFast ca1 ca2 cb1 cb2)) s3 with
      | none => rw [h7] at hs3; simp at hs3
      | some _ => rfl
    have hgrps_lt : ∀ g ∈ grps7, g.1 < 2 ^ n := by
      intro g hg; simp only [grps7, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hres := checkOneVarStep_sound htree o ho hrank grps7 hgrps_lt _ _ s3 hstep7
    have hnodup := maskToPoints_nodup d o.mask
    have hlt_pts : ∀ q ∈ pts, q < 2 ^ d := fun _ hq => maskToPoints_lt hq
    have hca_eq : (A1.card = ca1 ∧ A2.card = ca2) ∨ (A1.card = ca2 ∧ A2.card = ca1) := by
      rcases ha12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
    have hcb_eq : (B1.card = cb1 ∧ B2.card = cb2) ∨ (B1.card = cb2 ∧ B2.card = cb1) := by
      rcases hb12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
      · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
    have hsum128 : ca1 + ca2 + cb1 + cb2 ≤ 128 := by
      have hAB_disj : Disjoint (A1 ∪ A2) (B1 ∪ B2) := by
        rw [hA_eq, hB_eq]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      have hAB_un : (A1 ∪ A2) ∪ (B1 ∪ B2) = X0 := by
        rw [hA_eq, hB_eq]; ext x; cases hxj : x j <;> simp [hxj, X0]
      have htot : A1.card + A2.card + B1.card + B2.card = X0.card := by
        rw [← hAB_un, Finset.card_union_of_disjoint hAB_disj,
            Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjB]; omega
      dsimp only [X0] at htot
      rcases hca_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcb_eq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have h7cap_eq : getSevenFast ca1 ca2 cb1 cb2 = getSevenCap A1.card A2.card B1.card B2.card := by
      rw [getSevenFast_eq hsum128]
      rcases hca_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcb_eq with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h1, h2, h3, h4]
      · rw [h1, h2, h3, h4, getSevenCap_swap34]
      · rw [h1, h2, h3, h4, getSevenCap_swap12]
      · rw [h1, h2, h3, h4, getSevenCap_swap12, getSevenCap_swap34]
    have hfb_eq : cap7FallbackFast ca1 ca2 cb1 cb2 = cap7Fallback A1.card A2.card B1.card B2.card := by
      rw [cap7FallbackFast_eq hsum128]
      have hfb_s12 : ∀ u v w z, cap7Fallback u v w z = cap7Fallback v u w z := fun u v w z => by
        unfold cap7Fallback; simp only [Nat.add_comm u v, getPairCap_comm u v]
        split_ifs
        · rfl
        · congr 1 <;> omega
      have hfb_s34 : ∀ u v w z, cap7Fallback u v w z = cap7Fallback u v z w := fun u v w z => by
        unfold cap7Fallback; simp only [Nat.add_comm w z, getPairCap_comm w z]
        have : u + v + w + z = u + v + z + w := by omega
        rw [this]; split_ifs
        · rfl
        · congr 1 <;> omega
      rcases hca_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcb_eq with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h1, h2, h3, h4]
      · rw [h1, h2, h3, h4, hfb_s34]
      · rw [h1, h2, h3, h4, hfb_s12]
      · rw [h1, h2, h3, h4, hfb_s12, hfb_s34]
    rcases hres with hbyp | hvar
    · left
      rw [decide_eq_true_eq, hfb_eq, h7cap_eq] at hbyp
      omega
    · right
      have hv := hvar p hp0 hp1
      simp only [grps7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
      rw [h7cap_eq] at hv
      have hcongr : ∀ {S1 S2 : Finset (Fin d → Bool)} (h1 : S1 ⊆ X0) (h2 : S2 ⊆ X0), S1 = S2 →
          nodeDeficit h1 p = nodeDeficit h2 p := fun _ _ heq => by subst heq; rfl
      have hndA := hcongr (submaskFinset_subset d o.mask a) hA_sub (hAm.trans hA_eq.symm)
      have hndB := hcongr (submaskFinset_subset d o.mask b) hB_sub (hBm.trans hB_eq.symm)
      have hndA12 : nodeDeficit (submaskFinset_subset d o.mask a1) p + nodeDeficit (submaskFinset_subset d o.mask a2) p =
          nodeDeficit (Finset.subset_union_left.trans hA_sub) p + nodeDeficit (Finset.subset_union_right.trans hA_sub) p := by
        rcases ha12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hcongr _ _ h1.symm, hcongr _ _ h2.symm]
        · rw [hcongr _ _ h2.symm, hcongr _ _ h1.symm, add_comm]
      have hndB12 : nodeDeficit (submaskFinset_subset d o.mask b1) p + nodeDeficit (submaskFinset_subset d o.mask b2) p =
          nodeDeficit (Finset.subset_union_left.trans hB_sub) p + nodeDeficit (Finset.subset_union_right.trans hB_sub) p := by
        rcases hb12_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hcongr _ _ h1.symm, hcongr _ _ h2.symm]
        · rw [hcongr _ _ h2.symm, hcongr _ _ h1.symm, add_comm]
      rw [hndA, hndB] at hv
      push_cast at hv; rw [mul_div_assoc] at hv
      linarith

/-- **Orbit Fifteen-Cap Theorem (Affine-Split Version)**: from `checkOrbitStream`, for every
depth-3 affine split of `X0` (`|X0| ≤ 8`) with root split along `j : Fin d`, either
`cap15Fallback ≤ getFifteenCap` (handled directly in ambient `Fin r → Bool`) OR the 15-node
entropy deficit sum is bounded by `getFifteenCap / U_CAP`! -/
theorem orbit_fifteen_cap_of_stream {d varDepth : ℕ}
    {varTree : BTree VarEntry} (htree : BTree.all checkVarEntry varTree = true)
    (o : FullOrbitCert) (ho : checkFullOrbit d o = true)
    (hrank : boolAffineRank (maskToFinset d o.mask) = d)
    {idxs : List ℕ} (hstream : (checkOrbitStream d varDepth varTree o idxs).isSome = true)
    (hcard8 : (maskToFinset d o.mask).card ≤ 8)
    (j : Fin d)
    {a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin d → Bool)}
    (hda1 : Disjoint a11 a12) (hda2 : Disjoint a21 a22) (hda : Disjoint (a11 ∪ a12) (a21 ∪ a22))
    (hdb1 : Disjoint b11 b12) (hdb2 : Disjoint b21 b22) (hdb : Disjoint (b11 ∪ b12) (b21 ∪ b22))
    (hA_eq : (a11 ∪ a12) ∪ (a21 ∪ a22) = (maskToFinset d o.mask).filter (fun x => x j = true))
    (hB_eq : (b11 ∪ b12) ∪ (b21 ∪ b22) = (maskToFinset d o.mask).filter (fun x => x j = false))
    (hspA : IsAffineSplit (maskToFinset d o.mask) (a11 ∪ a12) (a21 ∪ a22))
    (hspB : IsAffineSplit (maskToFinset d o.mask) (b11 ∪ b12) (b21 ∪ b22))
    (hspa1 : IsAffineSplit (maskToFinset d o.mask) a11 a12)
    (hspa2 : IsAffineSplit (maskToFinset d o.mask) a21 a22)
    (hspb1 : IsAffineSplit (maskToFinset d o.mask) b11 b12)
    (hspb2 : IsAffineSplit (maskToFinset d o.mask) b21 b22)
    (p : {f // f ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    cap15Fallback a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card ≤
      getFifteenCap a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card ∨
    let X0 := maskToFinset d o.mask
    have hA_sub : (a11 ∪ a12) ∪ (a21 ∪ a22) ⊆ X0 := hA_eq ▸ Finset.filter_subset _ X0
    have hB_sub : (b11 ∪ b12) ∪ (b21 ∪ b22) ⊆ X0 := hB_eq ▸ Finset.filter_subset _ X0
    5 * (nodeDeficit Subset.rfl p + nodeDeficit hA_sub p + nodeDeficit hB_sub p +
         nodeDeficit (Finset.subset_union_left.trans hA_sub) p +
         nodeDeficit (Finset.subset_union_right.trans hA_sub) p +
         nodeDeficit (Finset.subset_union_left.trans hB_sub) p +
         nodeDeficit (Finset.subset_union_right.trans hB_sub) p) +
    3 * (nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans hA_sub)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans hA_sub)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans hA_sub)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans hA_sub)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans hB_sub)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans hB_sub)) p +
         nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans hB_sub)) p +
         nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans hB_sub)) p) ≤
      (getFifteenCap a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ) := by
  let X0 := maskToFinset d o.mask
  have hA_sub : (a11 ∪ a12) ∪ (a21 ∪ a22) ⊆ X0 := hA_eq ▸ Finset.filter_subset _ X0
  have hB_sub : (b11 ∪ b12) ∪ (b21 ∪ b22) ⊆ X0 := hB_eq ▸ Finset.filter_subset _ X0
  let pts := maskToPoints d o.mask
  let n := pts.length
  have hX0_card : X0.card = n := card_maskToFinset_eq d o.mask
  have hn8 : n ≤ 8 := by dsimp only [X0] at hX0_card; omega
  have hfb_swapA12 : ∀ u1 u2 u3 u4 v1 v2 v3 v4,
      cap15Fallback u1 u2 u3 u4 v1 v2 v3 v4 = cap15Fallback u3 u4 u1 u2 v1 v2 v3 v4 := fun u1 u2 u3 u4 v1 v2 v3 v4 => by
    unfold cap15Fallback; dsimp only
    have hsum : u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4 = u3 + u4 + u1 + u2 + v1 + v2 + v3 + v4 := by omega
    rw [getSevenCap_swap12 (u1 + u2) (u3 + u4), getSevenCap_swapAB u1 u2 u3 u4, hsum]
  have hfb_swapB12 : ∀ u1 u2 u3 u4 v1 v2 v3 v4,
      cap15Fallback u1 u2 u3 u4 v1 v2 v3 v4 = cap15Fallback u1 u2 u3 u4 v3 v4 v1 v2 := fun u1 u2 u3 u4 v1 v2 v3 v4 => by
    unfold cap15Fallback; dsimp only
    have hsum : u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4 = u1 + u2 + u3 + u4 + v3 + v4 + v1 + v2 := by omega
    rw [getSevenCap_swap34 (u1 + u2) (u3 + u4) (v1 + v2) (v3 + v4), getSevenCap_swapAB v1 v2 v3 v4, hsum]
  have hordered :
      ∀ {x11 x12 x21 x22 y11 y12 y21 y22 : Finset (Fin d → Bool)}
        (hdx1 : Disjoint x11 x12) (hdx2 : Disjoint x21 x22) (hdx : Disjoint (x11 ∪ x12) (x21 ∪ x22))
        (hdy1 : Disjoint y11 y12) (hdy2 : Disjoint y21 y22) (hdy : Disjoint (y11 ∪ y12) (y21 ∪ y22))
        (hxA : (x11 ∪ x12) ∪ (x21 ∪ x22) = X0.filter (fun x => x j = true))
        (hyB : (y11 ∪ y12) ∪ (y21 ∪ y22) = X0.filter (fun x => x j = false))
        (hsx1 : IsAffineSplit X0 x11 x12) (hsx2 : IsAffineSplit X0 x21 x22)
        (hsy1 : IsAffineSplit X0 y11 y12) (hsy2 : IsAffineSplit X0 y21 y22)
        {ma1 ma2 mb1 mb2 : ℕ},
        (ma1, ma2) ∈ splitsMask n o.forms (coordMask pts j.1) →
        (mb1, mb2) ∈ splitsMask n o.forms (2 ^ n - 1 - coordMask pts j.1) →
        ma1 < 2 ^ n → ma2 < 2 ^ n → mb1 < 2 ^ n → mb2 < 2 ^ n →
        x11 ∪ x12 = submaskFinset d pts ma1 → x21 ∪ x22 = submaskFinset d pts ma2 →
        y11 ∪ y12 = submaskFinset d pts mb1 → y21 ∪ y22 = submaskFinset d pts mb2 →
        cap15Fallback x11.card x12.card x21.card x22.card y11.card y12.card y21.card y22.card ≤
          getFifteenCap x11.card x12.card x21.card x22.card y11.card y12.card y21.card y22.card ∨
        have hAs : (x11 ∪ x12) ∪ (x21 ∪ x22) ⊆ X0 := hxA ▸ Finset.filter_subset _ X0
        have hBs : (y11 ∪ y12) ∪ (y21 ∪ y22) ⊆ X0 := hyB ▸ Finset.filter_subset _ X0
        5 * (nodeDeficit Subset.rfl p + nodeDeficit hAs p + nodeDeficit hBs p +
             nodeDeficit (Finset.subset_union_left.trans hAs) p +
             nodeDeficit (Finset.subset_union_right.trans hAs) p +
             nodeDeficit (Finset.subset_union_left.trans hBs) p +
             nodeDeficit (Finset.subset_union_right.trans hBs) p) +
        3 * (nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans hAs)) p +
             nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans hAs)) p +
             nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans hAs)) p +
             nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans hAs)) p +
             nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_left.trans hBs)) p +
             nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_left.trans hBs)) p +
             nodeDeficit (Finset.subset_union_left.trans (Finset.subset_union_right.trans hBs)) p +
             nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans hBs)) p) ≤
          (getFifteenCap x11.card x12.card x21.card x22.card y11.card y12.card y21.card y22.card : ℝ) / (U_CAP : ℝ) := by
    intro x11 x12 x21 x22 y11 y12 y21 y22 hdx1 hdx2 hdx hdy1 hdy2 hdy hxA hyB hsx1 hsx2 hsy1 hsy2
      ma1 ma2 mb1 mb2 hma_mem hmb_mem hma1_lt hma2_lt hmb1_lt hmb2_lt hmx1 hmx2 hmy1 hmy2
    have hAs : (x11 ∪ x12) ∪ (x21 ∪ x22) ⊆ X0 := hxA ▸ Finset.filter_subset _ X0
    have hBs : (y11 ∪ y12) ∪ (y21 ∪ y22) ⊆ X0 := hyB ▸ Finset.filter_subset _ X0
    unfold checkOrbitStream at hstream
    obtain ⟨s0, hs0⟩ := foldlOption_isSome_mem hstream j.1 (List.mem_range.mpr j.2)
    let a := coordMask pts j.1
    let b := 2 ^ n - 1 - a
    have ⟨hAm, hBm⟩ := submaskFinset_coordMask d o.mask j
    have ha_lt : a < 2 ^ n := (coordMask_spec pts j.1).1
    have hb_lt : b < 2 ^ n := by have := Nat.pow_pos (a := 2) (n := n) (by norm_num); omega
    obtain ⟨m11, m12, hm1_mem, hm11_lt, hm12_lt, hm1_eq⟩ := submaskFinset_splitsMask_exists o ho hma1_lt hdx1 hmx1 hsx1
    obtain ⟨m21, m22, hm2_mem, hm21_lt, hm22_lt, hm2_eq⟩ := submaskFinset_splitsMask_exists o ho hma2_lt hdx2 hmx2 hsx2
    obtain ⟨n11, n12, hn1_mem, hn11_lt, hn12_lt, hn1_eq⟩ := submaskFinset_splitsMask_exists o ho hmb1_lt hdy1 hmy1 hsy1
    obtain ⟨n21, n22, hn2_mem, hn21_lt, hn22_lt, hn2_eq⟩ := submaskFinset_splitsMask_exists o ho hmb2_lt hdy2 hmy2 hsy2
    dsimp only at hs0
    cases hst1 : checkOneVarStep varDepth varTree d n pts o.forms [(a, 5), (b, 5)]
        (5 * getPairFast (popN n a) (popN n b))
        (decide (5 * (scalarFast n + scalarFast (popN n a) + scalarFast (popN n b)) ≤
          5 * getPairFast (popN n a) (popN n b))) s0 with
    | none => rw [hst1] at hs0; simp at hs0
    | some s1 =>
      rw [hst1] at hs0; dsimp only at hs0; rw [if_neg (by omega : ¬ n > 12)] at hs0
      obtain ⟨s2, hs2⟩ := foldlOption_isSome_mem hs0 (ma1, ma2) hma_mem
      obtain ⟨s3, hs3⟩ := foldlOption_isSome_mem hs2 (mb1, mb2) hmb_mem
      dsimp only at hs3
      cases hst7 : checkOneVarStep varDepth varTree d n pts o.forms
          [(a, 5), (b, 5), (ma1, 5), (ma2, 5), (mb1, 5), (mb2, 5)]
          (5 * getSevenFast (popN n ma1) (popN n ma2) (popN n mb1) (popN n mb2))
          (decide (5 * cap7FallbackFast (popN n ma1) (popN n ma2) (popN n mb1) (popN n mb2) ≤
            5 * getSevenFast (popN n ma1) (popN n ma2) (popN n mb1) (popN n mb2))) s3 with
      | none => rw [hst7] at hs3; simp at hs3
      | some s4 =>
        rw [hst7] at hs3; dsimp only at hs3; rw [if_neg (by omega : ¬ n > 8)] at hs3
        obtain ⟨s5, hs5⟩ := foldlOption_isSome_mem hs3 (m11, m12) hm1_mem
        obtain ⟨s6, hs6⟩ := foldlOption_isSome_mem hs5 (m21, m22) hm2_mem
        obtain ⟨s7, hs7⟩ := foldlOption_isSome_mem hs6 (n11, n12) hn1_mem
        obtain ⟨s8, hs8⟩ := foldlOption_isSome_mem hs7 (n21, n22) hn2_mem
        dsimp only at hs8
        set grps15 := [(a, 5), (b, 5), (ma1, 5), (ma2, 5), (mb1, 5), (mb2, 5),
          (m11, 3), (m12, 3), (m21, 3), (m22, 3), (n11, 3), (n12, 3), (n21, 3), (n22, 3)]
        have hgrps_lt : ∀ g ∈ grps15, g.1 < 2 ^ n := by
          intro g hg; simp only [grps15, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hres := checkOneVarStep_sound htree o ho hrank grps15 hgrps_lt _ _ s8 hs8
        have hnodup := maskToPoints_nodup d o.mask
        have hlt_pts : ∀ q ∈ pts, q < 2 ^ d := fun _ hq => maskToPoints_lt hq
        have hc1 : (x11.card = popN n m11 ∧ x12.card = popN n m12) ∨ (x11.card = popN n m12 ∧ x12.card = popN n m11) := by
          rcases hm1_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
          · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
        have hc2 : (x21.card = popN n m21 ∧ x22.card = popN n m22) ∨ (x21.card = popN n m22 ∧ x22.card = popN n m21) := by
          rcases hm2_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
          · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
        have hc3 : (y11.card = popN n n11 ∧ y12.card = popN n n12) ∨ (y11.card = popN n n12 ∧ y12.card = popN n n11) := by
          rcases hn1_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
          · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
        have hc4 : (y21.card = popN n n21 ∧ y22.card = popN n n22) ∨ (y21.card = popN n n22 ∧ y22.card = popN n n21) := by
          rcases hn2_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
          · right; rw [h1, h2, card_submaskFinset hnodup hlt_pts, card_submaskFinset hnodup hlt_pts]; exact ⟨rfl, rfl⟩
        have hdAB : Disjoint ((x11 ∪ x12) ∪ (x21 ∪ x22)) ((y11 ∪ y12) ∪ (y21 ∪ y22)) := by
          rw [hxA, hyB]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
        have hAB_un : ((x11 ∪ x12) ∪ (x21 ∪ x22)) ∪ ((y11 ∪ y12) ∪ (y21 ∪ y22)) = X0 := by
          rw [hxA, hyB]; ext x; cases hxj : x j <;> simp [hxj, X0]
        have htot : x11.card + x12.card + x21.card + x22.card + y11.card + y12.card + y21.card + y22.card = X0.card := by
          rw [← hAB_un, Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hdx,
              Finset.card_union_of_disjoint hdy, Finset.card_union_of_disjoint hdx1, Finset.card_union_of_disjoint hdx2,
              Finset.card_union_of_disjoint hdy1, Finset.card_union_of_disjoint hdy2]; omega
        have hsum128 : popN n m11 + popN n m12 + popN n m21 + popN n m22 +
            popN n n11 + popN n n12 + popN n n21 + popN n n22 ≤ 128 := by
          dsimp only [X0] at htot
          rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases hc3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases hc4 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> omega
        have h15_eq : getFifteenFast (popN n m11) (popN n m12) (popN n m21) (popN n m22)
            (popN n n11) (popN n n12) (popN n n21) (popN n n22) =
            getFifteenCap x11.card x12.card x21.card x22.card y11.card y12.card y21.card y22.card := by
          rw [getFifteenFast_eq hsum128]
          exact (getFifteenCap_symm_child hc1 hc2 hc3 hc4).symm
        have hfb15_eq : cap15FallbackFast (popN n m11) (popN n m12) (popN n m21) (popN n m22)
            (popN n n11) (popN n n12) (popN n n21) (popN n n22) =
            cap15Fallback x11.card x12.card x21.card x22.card y11.card y12.card y21.card y22.card := by
          unfold cap15FallbackFast cap15Fallback; dsimp only
          rw [getSevenFast_eq (by omega), scalarFast_eq _ hsum128, getSevenFast_eq (by omega), getSevenFast_eq (by omega)]
          have h12 : popN n m11 + popN n m12 = x11.card + x12.card := by rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have h34 : popN n m21 + popN n m22 = x21.card + x22.card := by rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have h56 : popN n n11 + popN n n12 = y11.card + y12.card := by rcases hc3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have h78 : popN n n21 + popN n n22 = y21.card + y22.card := by rcases hc4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hsum_eq : popN n m11 + popN n m12 + popN n m21 + popN n m22 +
              popN n n11 + popN n n12 + popN n n21 + popN n n22 =
              x11.card + x12.card + x21.card + x22.card + y11.card + y12.card + y21.card + y22.card := by omega
          have h7a : getSevenCap (popN n m11) (popN n m12) (popN n m21) (popN n m22) =
              getSevenCap x11.card x12.card x21.card x22.card := by
            rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · rw [h1, h2, h3, h4]
            · rw [h1, h2, h3, h4, getSevenCap_swap34]
            · rw [h1, h2, h3, h4, getSevenCap_swap12]
            · rw [h1, h2, h3, h4, getSevenCap_swap12, getSevenCap_swap34]
          have h7b : getSevenCap (popN n n11) (popN n n12) (popN n n21) (popN n n22) =
              getSevenCap y11.card y12.card y21.card y22.card := by
            rcases hc3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc4 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · rw [h1, h2, h3, h4]
            · rw [h1, h2, h3, h4, getSevenCap_swap34]
            · rw [h1, h2, h3, h4, getSevenCap_swap12]
            · rw [h1, h2, h3, h4, getSevenCap_swap12, getSevenCap_swap34]
          rw [hsum_eq, h12, h34, h56, h78, h7a, h7b]
        rcases hres with hbyp | hvar
        · left
          rw [decide_eq_true_eq, hfb15_eq, h15_eq] at hbyp
          exact hbyp
        · right
          have hv := hvar p hp0 hp1
          simp only [grps15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
          rw [h15_eq] at hv
          have hcongr : ∀ {S1 S2 : Finset (Fin d → Bool)} (h1 : S1 ⊆ X0) (h2 : S2 ⊆ X0), S1 = S2 →
              nodeDeficit h1 p = nodeDeficit h2 p := fun _ _ heq => by subst heq; rfl
          have hndA := hcongr (submaskFinset_subset d o.mask a) hAs (hAm.trans hxA.symm)
          have hndB := hcongr (submaskFinset_subset d o.mask b) hBs (hBm.trans hyB.symm)
          have hndA1 := hcongr (submaskFinset_subset d o.mask ma1) (Finset.subset_union_left.trans hAs) hmx1.symm
          have hndA2 := hcongr (submaskFinset_subset d o.mask ma2) (Finset.subset_union_right.trans hAs) hmx2.symm
          have hndB1 := hcongr (submaskFinset_subset d o.mask mb1) (Finset.subset_union_left.trans hBs) hmy1.symm
          have hndB2 := hcongr (submaskFinset_subset d o.mask mb2) (Finset.subset_union_right.trans hBs) hmy2.symm
          have hnd_pair : ∀ {U1 U2 : Finset (Fin d → Bool)} {m1 m2 : ℕ}
              (hU1 : U1 ⊆ X0) (hU2 : U2 ⊆ X0),
              (U1 = submaskFinset d pts m1 ∧ U2 = submaskFinset d pts m2) ∨
              (U1 = submaskFinset d pts m2 ∧ U2 = submaskFinset d pts m1) →
              nodeDeficit (submaskFinset_subset d o.mask m1) p + nodeDeficit (submaskFinset_subset d o.mask m2) p =
              nodeDeficit hU1 p + nodeDeficit hU2 p := by
            intro U1 U2 m1 m2 hU1 hU2 hpair
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hcongr _ _ h1.symm, hcongr _ _ h2.symm]
            · rw [hcongr _ _ h2.symm, hcongr _ _ h1.symm, add_comm]
          have hnd1 := hnd_pair (Finset.subset_union_left.trans (Finset.subset_union_left.trans hAs))
            (Finset.subset_union_right.trans (Finset.subset_union_left.trans hAs)) hm1_eq
          have hnd2 := hnd_pair (Finset.subset_union_left.trans (Finset.subset_union_right.trans hAs))
            (Finset.subset_union_right.trans (Finset.subset_union_right.trans hAs)) hm2_eq
          have hnd3 := hnd_pair (Finset.subset_union_left.trans (Finset.subset_union_left.trans hBs))
            (Finset.subset_union_right.trans (Finset.subset_union_left.trans hBs)) hn1_eq
          have hnd4 := hnd_pair (Finset.subset_union_left.trans (Finset.subset_union_right.trans hBs))
            (Finset.subset_union_right.trans (Finset.subset_union_right.trans hBs)) hn2_eq
          rw [hndA, hndB, hndA1, hndA2, hndB1, hndB2] at hv
          push_cast at hv; linarith
  let a := coordMask pts j.1
  let b := 2 ^ n - 1 - a
  have ⟨hAm, hBm⟩ := submaskFinset_coordMask d o.mask j
  have ha_lt : a < 2 ^ n := (coordMask_spec pts j.1).1
  have hb_lt : b < 2 ^ n := by have := Nat.pow_pos (a := 2) (n := n) (by norm_num); omega
  obtain ⟨ma1, ma2, hma_mem, hma1_lt, hma2_lt, hma_eq⟩ :=
    submaskFinset_splitsMask_exists o ho ha_lt hda (hA_eq.trans hAm.symm) hspA
  obtain ⟨mb1, mb2, hmb_mem, hmb1_lt, hmb2_lt, hmb_eq⟩ :=
    submaskFinset_splitsMask_exists o ho hb_lt hdb (hB_eq.trans hBm.symm) hspB
  have hcongr : ∀ {S1 S2 : Finset (Fin d → Bool)} (h1 : S1 ⊆ X0) (h2 : S2 ⊆ X0), S1 = S2 →
      nodeDeficit h1 p = nodeDeficit h2 p := fun _ _ heq => by subst heq; rfl
  rcases hma_eq with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;> rcases hmb_eq with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩
  · exact hordered hda1 hda2 hda hdb1 hdb2 hdb hA_eq hB_eq hspa1 hspa2 hspb1 hspb2
      hma_mem hmb_mem hma1_lt hma2_lt hmb1_lt hmb2_lt hA1 hA2 hB1 hB2
  · rcases hordered hda1 hda2 hda hdb2 hdb1 hdb.symm hA_eq (by rw [Finset.union_comm]; exact hB_eq)
        hspa1 hspa2 hspb2 hspb1 hma_mem hmb_mem hma1_lt hma2_lt hmb1_lt hmb2_lt hA1 hA2 hB2 hB1 with hfb | hvar
    · left; rw [hfb_swapB12, getFifteenCap_swapB12]; exact hfb
    · right; rw [getFifteenCap_swapB12]
      have heqB := hcongr (Finset.union_comm (b21 ∪ b22) (b11 ∪ b12) ▸ hB_sub) hB_sub (Finset.union_comm _ _)
      linarith [hvar, heqB]
  · rcases hordered hda2 hda1 hda.symm hdb1 hdb2 hdb (by rw [Finset.union_comm]; exact hA_eq) hB_eq
        hspa2 hspa1 hspb1 hspb2 hma_mem hmb_mem hma1_lt hma2_lt hmb1_lt hmb2_lt hA2 hA1 hB1 hB2 with hfb | hvar
    · left; rw [hfb_swapA12, getFifteenCap_swapA12]; exact hfb
    · right; rw [getFifteenCap_swapA12]
      have heqA := hcongr (Finset.union_comm (a21 ∪ a22) (a11 ∪ a12) ▸ hA_sub) hA_sub (Finset.union_comm _ _)
      linarith [hvar, heqA]
  · rcases hordered hda2 hda1 hda.symm hdb2 hdb1 hdb.symm
        (by rw [Finset.union_comm]; exact hA_eq) (by rw [Finset.union_comm]; exact hB_eq)
        hspa2 hspa1 hspb2 hspb1 hma_mem hmb_mem hma1_lt hma2_lt hmb1_lt hmb2_lt hA2 hA1 hB2 hB1 with hfb | hvar
    · left; rw [hfb_swapA12, hfb_swapB12, getFifteenCap_swapA12, getFifteenCap_swapB12]; exact hfb
    · right; rw [getFifteenCap_swapA12, getFifteenCap_swapB12]
      have heqA := hcongr (Finset.union_comm (a21 ∪ a22) (a11 ∪ a12) ▸ hA_sub) hA_sub (Finset.union_comm _ _)
      have heqB := hcongr (Finset.union_comm (b21 ∪ b22) (b11 ∪ b12) ▸ hB_sub) hB_sub (Finset.union_comm _ _)
      linarith [hvar, heqA, heqB]

end EqualSumsRandomSets
