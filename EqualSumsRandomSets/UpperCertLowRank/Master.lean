import EqualSumsRandomSets.UpperCertHighRank
import EqualSumsRandomSets.UpperCertLowRank.Orbits
import EqualSumsRandomSets.UpperCertLowRank.VarCore
import EqualSumsRandomSets.UpperCertLowRank.Chunk123
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_3
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_0
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_1
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_2
import EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_3

/-!
# Master Unconditional Entropy-Deficit Cap Theorems (All Ranks, `|X| ≤ 128`)

Combines:
- The low-rank (`d ∈ {1, 2, 3, 4}`) certified hypercube orbit classification (`Orbits.lean`) and
  all 33 certified variational chunks (`Chunk123` + `Chunk4_0_0..7_3`),
- The high-rank (`d ≥ 5`) simplex & table-fallback reductions (`UpperCertHighRank.lean`),
- The exact affine cube isomorphism pullback with root coordinate `c0` (`VarCore.lean`),

to prove **UNCONDITIONALLY** for every dimension `r : ℕ`, every subset `X ⊆ (Fin r → Bool)` with
`|X| ≤ 128`, every probability distribution `p` on `boolAffineForms X`, and every coordinate-split
tree:
1. `universal_scalar_cap`
2. `universal_coord_pair_cap : UniversalCoordPairCapHyp`
3. `universal_coord_seven_cap : UniversalCoordSevenCapHyp`
4. `universal_coord_fifteen_cap`
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Verified Variational Stream Coverage for All 362 Orbits (`d = 1..4`) -/

/-- Existence of a kernel-verified variational lookup tree and orbit stream for orbit `o`. -/
def HasVerifiedStream (d : ℕ) (o : FullOrbitCert) : Prop :=
  ∃ (varDepth : ℕ) (varTree : BTree VarEntry) (idxs : List ℕ),
    BTree.all checkVarEntry varTree = true ∧
    (checkOrbitStream d varDepth varTree o idxs).isSome = true

private lemma mem_slices11 {α : Type*} {L : List α} {x : α} (hx : x ∈ L) :
    x ∈ L.take 11 ∨ x ∈ (L.drop 11).take 11 ∨ x ∈ (L.drop 22).take 11 ∨ x ∈ L.drop 33 := by
  have h1 : L = L.take 11 ++ L.drop 11 := (List.take_append_drop 11 L).symm
  have h2 : L.drop 11 = (L.drop 11).take 11 ++ L.drop 22 := by
    simpa [List.drop_drop] using (List.take_append_drop 11 (L.drop 11)).symm
  have h3 : L.drop 22 = (L.drop 22).take 11 ++ L.drop 33 := by
    simpa [List.drop_drop] using (List.take_append_drop 11 (L.drop 22)).symm
  rw [h1, List.mem_append] at hx
  rcases hx with h | h
  · exact Or.inl h
  · rw [h2, List.mem_append] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · rw [h3, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

theorem hasVerifiedStream_fullOrbits1 {o : FullOrbitCert} (ho : o ∈ fullOrbits1) :
    HasVerifiedStream 1 o :=
  let ⟨idxs, h⟩ := Chunk123_d1_mem ho
  ⟨8, Chunk123_varTree, idxs, Chunk123_varTree_ok, h⟩

theorem hasVerifiedStream_fullOrbits2 {o : FullOrbitCert} (ho : o ∈ fullOrbits2) :
    HasVerifiedStream 2 o :=
  let ⟨idxs, h⟩ := Chunk123_d2_mem ho
  ⟨8, Chunk123_varTree, idxs, Chunk123_varTree_ok, h⟩

theorem hasVerifiedStream_fullOrbits3 {o : FullOrbitCert} (ho : o ∈ fullOrbits3) :
    HasVerifiedStream 3 o :=
  let ⟨idxs, h⟩ := Chunk123_d3_mem ho
  ⟨8, Chunk123_varTree, idxs, Chunk123_varTree_ok, h⟩

theorem hasVerifiedStream_fullOrbits4 {o : FullOrbitCert} (ho : o ∈ fullOrbits4) :
    HasVerifiedStream 4 o := by
  unfold fullOrbits4 at ho
  simp only [List.mem_append] at ho
  rcases ho with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · rcases mem_slices11 h0 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_0_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_0_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_0_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_0_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_0_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_0_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_0_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_0_3_varTree_ok, hs⟩
  · rcases mem_slices11 h1 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_1_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_1_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_1_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_1_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_1_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_1_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_1_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_1_3_varTree_ok, hs⟩
  · rcases mem_slices11 h2 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_2_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_2_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_2_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_2_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_2_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_2_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_2_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_2_3_varTree_ok, hs⟩
  · rcases mem_slices11 h3 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_3_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_3_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_3_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_3_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_3_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_3_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_3_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_3_3_varTree_ok, hs⟩
  · rcases mem_slices11 h4 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_4_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_4_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_4_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_4_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_4_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_4_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_4_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_4_3_varTree_ok, hs⟩
  · rcases mem_slices11 h5 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_5_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_5_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_5_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_5_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_5_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_5_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_5_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_5_3_varTree_ok, hs⟩
  · rcases mem_slices11 h6 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_6_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_6_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_6_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_6_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_6_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_6_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_6_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_6_3_varTree_ok, hs⟩
  · rcases mem_slices11 h7 with h | h | h | h
    · obtain ⟨idxs, hs⟩ := Chunk4_7_0_orbs_mem h; exact ⟨_, _, idxs, Chunk4_7_0_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_7_1_orbs_mem h; exact ⟨_, _, idxs, Chunk4_7_1_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_7_2_orbs_mem h; exact ⟨_, _, idxs, Chunk4_7_2_varTree_ok, hs⟩
    · obtain ⟨idxs, hs⟩ := Chunk4_7_3_orbs_mem h; exact ⟨_, _, idxs, Chunk4_7_3_varTree_ok, hs⟩

/-! ## 2. Affine Cube + Hypercube Symmetry Pullback to Certified Orbit Representative -/

private lemma canonForm_hypercubeSymm {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (S : Finset (Fin d → Bool)) (h : (Fin d → Bool) → Bool) (z : Fin d → Bool) (hz : z ∈ S) :
    canonForm (S.image (hypercubeSymm σ flip)) (fun y => h ((hypercubeSymm σ flip).symm y))
      (hypercubeSymm σ flip z) = canonForm S h z := by
  have hyS : hypercubeSymm σ flip z ∈ S.image (hypercubeSymm σ flip) := Finset.mem_image_of_mem _ hz
  have hall_iff : (∀ y ∈ S.image (hypercubeSymm σ flip), h ((hypercubeSymm σ flip).symm y) = true) ↔
      (∀ w ∈ S, h w = true) := by
    constructor
    · intro hall w hw; simpa using hall (hypercubeSymm σ flip w) (Finset.mem_image_of_mem _ hw)
    · intro hall y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      simpa using hall w hw
  unfold canonForm
  rw [if_pos hyS, if_pos hz]
  by_cases hA : ∀ w ∈ S, h w = true
  · rw [if_pos (hall_iff.mpr hA), if_pos hA]
  · rw [if_neg (mt hall_iff.mp hA), if_neg hA]; simp

private lemma canonForm_hypercubeSymm_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (S : Finset (Fin d → Bool)) (g : (Fin d → Bool) → Bool) (z : Fin d → Bool) (hz : z ∈ S) :
    canonForm S (fun w => g (hypercubeSymm σ flip w)) z =
      canonForm (S.image (hypercubeSymm σ flip)) g (hypercubeSymm σ flip z) := by
  simpa using (canonForm_hypercubeSymm σ flip S (fun w => g (hypercubeSymm σ flip w)) z hz).symm

/-- Unified pullback from any `X ⊆ (Fin r → Bool)` of affine rank `d ∈ {1, 2, 3, 4}` with
nonconstant root coordinate `c0` onto a kernel-certified canonical orbit `X0 = maskToFinset d o.mask`. -/
theorem exists_lowrank_orbit_iso {r d : ℕ} (X : Finset (Fin r → Bool))
    (hd_eq : boolAffineRank X = d) (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (c0 : Fin r) (hnc : ∃ x ∈ X, ∃ y ∈ X, x c0 ≠ y c0) :
    ∃ (o : FullOrbitCert) (φ : (Fin r → Bool) → (Fin d → Bool)) (j : Fin d) (fl0 : Bool),
      checkFullOrbit d o = true ∧
      HasVerifiedStream d o ∧
      X.image φ = maskToFinset d o.mask ∧
      boolAffineRank (maskToFinset d o.mask) = d ∧
      Set.InjOn φ (X : Set _) ∧
      (∀ Y ⊆ X, (Y.image φ).card = Y.card) ∧
      (∀ Y ⊆ X, boolAffineRank (Y.image φ) = boolAffineRank Y) ∧
      (∀ x ∈ X, (φ x) j = xor (x c0) fl0) ∧
      (∀ {Y1 Y2 : Finset (Fin r → Bool)}, Y1 ⊆ X → Y2 ⊆ X →
        IsAffineSplit X Y1 Y2 → IsAffineSplit (maskToFinset d o.mask) (Y1.image φ) (Y2.image φ)) ∧
      (∀ (p : {f // f ∈ boolAffineForms X} → ℝ), (∀ f, 0 ≤ p f) → (∑ f, p f = 1) →
        ∃ (p0 : {h // h ∈ boolAffineForms (maskToFinset d o.mask)} → ℝ),
          (∀ h, 0 ≤ p0 h) ∧ (∑ h, p0 h = 1) ∧
          (∀ {Y : Finset (Fin r → Bool)} (hYX : Y ⊆ X) (hY0 : Y.image φ ⊆ maskToFinset d o.mask),
            nodeDeficit hYX p = nodeDeficit hY0 p0)) := by
  classical
  obtain ⟨hd_pos, idx, hidx0, hinj_proj, hrank_im, hrank_sub, haff_iff, e1, he1⟩ :=
    exists_cube_iso_with_first_coord X c0 hnc
  subst hd_eq
  let proj : (Fin r → Bool) → (Fin (boolAffineRank X) → Bool) := fun x k => x (idx k)
  let Xc := X.image proj
  have horb : ∃ o σ flip, checkFullOrbit (boolAffineRank X) o = true ∧
      HasVerifiedStream (boolAffineRank X) o ∧
      Xc = (maskToFinset (boolAffineRank X) o.mask).image (hypercubeSymm σ flip) := by
    have hcases : boolAffineRank X = 1 ∨ boolAffineRank X = 2 ∨ boolAffineRank X = 3 ∨ boolAffineRank X = 4 := by
      omega
    rcases hcases with hd | hd | hd | hd
    · generalize hX_d : boolAffineRank X = d0 at hd hd_pos idx hidx0 hinj_proj hrank_im hrank_sub haff_iff e1 he1 proj Xc
      subst hd
      obtain ⟨o, ho_mem, σ, flip, hEq⟩ := exists_fullOrbit1 Xc hrank_im
      exact ⟨o, σ, flip, List.all_eq_true.mp checkFull1_ok o ho_mem, hasVerifiedStream_fullOrbits1 ho_mem, hEq⟩
    · generalize hX_d : boolAffineRank X = d0 at hd hd_pos idx hidx0 hinj_proj hrank_im hrank_sub haff_iff e1 he1 proj Xc
      subst hd
      obtain ⟨o, ho_mem, σ, flip, hEq⟩ := exists_fullOrbit2 Xc hrank_im
      exact ⟨o, σ, flip, List.all_eq_true.mp checkFull2_ok o ho_mem, hasVerifiedStream_fullOrbits2 ho_mem, hEq⟩
    · generalize hX_d : boolAffineRank X = d0 at hd hd_pos idx hidx0 hinj_proj hrank_im hrank_sub haff_iff e1 he1 proj Xc
      subst hd
      obtain ⟨o, ho_mem, σ, flip, hEq⟩ := exists_fullOrbit3 Xc hrank_im
      exact ⟨o, σ, flip, List.all_eq_true.mp checkFull3_ok o ho_mem, hasVerifiedStream_fullOrbits3 ho_mem, hEq⟩
    · generalize hX_d : boolAffineRank X = d0 at hd hd_pos idx hidx0 hinj_proj hrank_im hrank_sub haff_iff e1 he1 proj Xc
      subst hd
      obtain ⟨o, ho_mem, σ, flip, hEq⟩ := exists_fullOrbit4 Xc hrank_im
      exact ⟨o, σ, flip, List.all_eq_true.mp checkFull4_ok o ho_mem, hasVerifiedStream_fullOrbits4 ho_mem, hEq⟩
  obtain ⟨o, σ, flip, ho_ok, hstream, hXc_eq⟩ := horb
  let X0 := maskToFinset (boolAffineRank X) o.mask
  let sym := hypercubeSymm σ flip
  let φ : (Fin r → Bool) → (Fin (boolAffineRank X) → Bool) := fun x => sym.symm (proj x)
  let j : Fin (boolAffineRank X) := σ.symm ⟨0, hd_pos⟩
  let fl0 : Bool := flip ⟨0, hd_pos⟩
  have himg_sym : ∀ Y : Finset (Fin r → Bool), (Y.image φ).image sym = Y.image proj := fun Y => by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [φ]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨φ x, ⟨x, hx, rfl⟩, by simp [φ]⟩
  have hX_img : X.image φ = X0 := by
    ext z
    constructor
    · intro hz
      have h1 : sym z ∈ (X.image φ).image sym := Finset.mem_image_of_mem sym hz
      rw [himg_sym, show X.image proj = Xc from rfl, hXc_eq] at h1
      obtain ⟨w, hw, hws⟩ := Finset.mem_image.mp h1
      exact sym.injective hws ▸ hw
    · intro hz
      have h1 : sym z ∈ Xc := by rw [hXc_eq]; exact Finset.mem_image_of_mem sym hz
      obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp h1
      exact Finset.mem_image.mpr ⟨x, hx, by simp [φ, hxp]⟩
  have hinj_φ : Set.InjOn φ (X : Set _) := fun x hx y hy hxy =>
    hinj_proj hx hy (sym.symm.injective hxy)
  have hcard_sub : ∀ Y ⊆ X, (Y.image φ).card = Y.card := fun Y hYX =>
    Finset.card_image_of_injOn (hinj_φ.mono (Finset.coe_subset.mpr hYX))
  have hrank_sub_φ : ∀ Y ⊆ X, boolAffineRank (Y.image φ) = boolAffineRank Y := fun Y hYX => by
    have h1 := hypercubeSymm_boolAffineRank σ flip (Y.image φ)
    rw [show (Y.image φ).image (hypercubeSymm σ flip) = Y.image proj from himg_sym Y, hrank_sub Y hYX] at h1
    exact h1.symm
  have hrank0 : boolAffineRank X0 = boolAffineRank X := by
    rw [← hX_img]; exact hrank_sub_φ X Subset.rfl
  have hcoord0 : ∀ x ∈ X, (φ x) j = xor (x c0) fl0 := fun x _ => by
    have h1 : sym (φ x) ⟨0, hd_pos⟩ = proj x ⟨0, hd_pos⟩ := by simp [φ]
    change xor ((φ x) (σ.symm ⟨0, hd_pos⟩)) (flip ⟨0, hd_pos⟩) = x (idx ⟨0, hd_pos⟩) at h1
    rw [hidx0] at h1
    change (φ x) (σ.symm ⟨0, hd_pos⟩) = xor (x c0) (flip ⟨0, hd_pos⟩)
    cases h_a : (φ x) (σ.symm ⟨0, hd_pos⟩) <;> cases h_b : x c0 <;> cases h_c : flip ⟨0, hd_pos⟩ <;> simp_all
  have hfwd_aff : ∀ h : {h // h ∈ boolAffineForms X0},
      IsBoolAffineForm Xc (fun y => h.1 (sym.symm y)) := fun h => by
    rw [hXc_eq, hypercubeSymm_isBoolAffineForm]
    simpa [sym] using (mem_boolAffineForms.mp h.2).2.2
  have hbwd_aff : ∀ g : {g // g ∈ boolAffineForms Xc},
      IsBoolAffineForm X0 (fun z => g.1 (sym z)) := fun g => by
    have hg : IsBoolAffineForm (X0.image (hypercubeSymm σ flip)) g.1 := hXc_eq ▸ (mem_boolAffineForms.mp g.2).2.2
    exact (hypercubeSymm_isBoolAffineForm σ flip X0 g.1).mp hg
  let e2 : {h // h ∈ boolAffineForms X0} ≃ {g // g ∈ boolAffineForms Xc} :=
    { toFun := fun h => ⟨canonForm Xc (fun y => h.1 (sym.symm y)), canonForm_mem_boolAffineForms (hfwd_aff h)⟩
      invFun := fun g => ⟨canonForm X0 (fun z => g.1 (sym z)), canonForm_mem_boolAffineForms (hbwd_aff g)⟩
      left_inv := fun h => Subtype.ext <| by
        funext z
        by_cases hz : z ∈ X0
        · dsimp only [sym]
          have h1 := canonForm_hypercubeSymm_inv σ flip X0 (canonForm Xc (fun y => h.1 ((hypercubeSymm σ flip).symm y))) z hz
          rw [← hXc_eq, canonForm_of_subset Subset.rfl] at h1
          have h2 := canonForm_hypercubeSymm σ flip X0 h.1 z hz
          rw [← hXc_eq] at h2
          rw [h1, h2, canonForm_eq_self_of_mem h.2]
        · simp only [canonForm, hz, ↓reduceIte]
          exact ((mem_boolAffineForms.mp h.2).1 z hz).symm
      right_inv := fun g => Subtype.ext <| by
        funext y
        by_cases hy : y ∈ Xc
        · have hy0 : sym.symm y ∈ X0 := by
            rw [hXc_eq] at hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            simpa [sym] using hz
          have hsy : sym (sym.symm y) = y := sym.apply_symm_apply y
          dsimp only [sym] at hy0 hsy ⊢
          have h1 := canonForm_hypercubeSymm σ flip X0 (canonForm X0 (fun z => g.1 ((hypercubeSymm σ flip) z))) ((hypercubeSymm σ flip).symm y) hy0
          rw [← hXc_eq, hsy] at h1
          rw [h1, canonForm_of_subset Subset.rfl]
          have h2 := canonForm_hypercubeSymm_inv σ flip X0 g.1 ((hypercubeSymm σ flip).symm y) hy0
          rw [← hXc_eq, hsy] at h2
          rw [h2, canonForm_eq_self_of_mem g.2]
        · simp only [canonForm, hy, ↓reduceIte]
          exact ((mem_boolAffineForms.mp g.2).1 y hy).symm }
  let e : {h // h ∈ boolAffineForms X0} ≃ {f // f ∈ boolAffineForms X} := e2.trans e1
  have he_agree : ∀ (Y : Finset (Fin r → Bool)), Y ⊆ X →
      ∀ (h : {h // h ∈ boolAffineForms X0}) (x : Fin r → Bool), x ∈ Y →
        canonForm Y (e h).1 x = canonForm (Y.image φ) h.1 (φ x) := by
    intro Y hYX h x hxY
    have h1 := he1 Y hYX (e2 h) x hxY
    change canonForm Y (e h).1 x = canonForm (Y.image proj) (canonForm Xc (fun y => h.1 (sym.symm y))) (proj x) at h1
    rw [h1, canonForm_of_subset (Finset.image_subset_image hYX), ← himg_sym Y]
    have hpx : proj x = sym (φ x) := by simp [φ]
    rw [hpx]
    exact canonForm_hypercubeSymm σ flip (Y.image φ) h.1 (φ x) (Finset.mem_image_of_mem φ hxY)
  refine ⟨o, φ, j, fl0, ho_ok, hstream, hX_img, hrank0, hinj_φ, hcard_sub, hrank_sub_φ, hcoord0, ?_, ?_⟩
  · intro Y1 Y2 hY1 hY2 hsp
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · rw [hcard_sub Y1 hY1, hcard_sub Y2 hY2] at h2 ⊢; exact hsp.1 h2
    · rw [hcard_sub Y1 hY1, hcard_sub Y2 hY2] at h2
      obtain ⟨h1pos, h2pos⟩ := hsp.1 h2
      obtain ⟨f, val, hf_aff, hf1, hf2⟩ := hsp.2 h2
      have hnot_all : ¬ ∀ x ∈ X, f x = true := by
        cases val
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp h1pos
          exact fun hall => Bool.false_ne_true ((hf1 x hx).symm.trans (hall x (hY1 hx)))
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp h2pos
          exact fun hall => Bool.false_ne_true ((by simpa using hf2 x hx : f x = false).symm.trans (hall x (hY2 hx)))
      let cf : {f // f ∈ boolAffineForms X} := ⟨canonForm X f, canonForm_mem_boolAffineForms hf_aff⟩
      let h0 := e.symm cf
      refine ⟨h0.1, val, (mem_boolAffineForms.mp h0.2).2.2, ?_, ?_⟩
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hag := he_agree X Subset.rfl h0 x (hY1 hx)
        rw [hX_img, canonForm_eq_self_of_mem h0.2] at hag
        have hecf : (e h0).1 = canonForm X f := by simp [h0, cf]
        rw [hecf, canonForm_of_subset Subset.rfl] at hag
        have hcfx : canonForm X f x = f x := by unfold canonForm; rw [if_pos (hY1 hx), if_neg hnot_all]
        rw [← hag, hcfx, hf1 x hx]
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        have hag := he_agree X Subset.rfl h0 x (hY2 hx)
        rw [hX_img, canonForm_eq_self_of_mem h0.2] at hag
        have hecf : (e h0).1 = canonForm X f := by simp [h0, cf]
        rw [hecf, canonForm_of_subset Subset.rfl] at hag
        have hcfx : canonForm X f x = f x := by unfold canonForm; rw [if_pos (hY2 hx), if_neg hnot_all]
        rw [← hag, hcfx, hf2 x hx]
  · intro p hp0 hp1
    let p0 : {h // h ∈ boolAffineForms X0} → ℝ := fun h => p (e h)
    refine ⟨p0, fun h => hp0 (e h), by simpa [p0] using Equiv.sum_comp e p |>.trans hp1, ?_⟩
    intro Y hYX hY0
    unfold nodeDeficit
    rw [hcard_sub Y hYX, hrank_sub_φ Y hYX]
    by_cases h1 : Y.card ≤ 1
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      congr 1
      have hpf_eq : pushforwardLaw p (restrictForm hYX) = pushforwardLaw p0 (restrictForm hYX ∘ e) := by
        ext g
        unfold pushforwardLaw
        have hsum := Equiv.sum_comp e (fun f => if restrictForm hYX f = g then p f else 0)
        simpa [p0, Function.comp] using hsum.symm
      rw [hpf_eq]
      apply finEntropy_pushforward_of_fiber_eq (p := p0)
      intro h1' h2'
      simp only [Function.comp_apply, Subtype.ext_iff, restrictForm]
      constructor
      · intro heq
        funext z
        by_cases hz : z ∈ Y.image φ
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          rw [← he_agree Y hYX h1' x hx, ← he_agree Y hYX h2' x hx, heq]
        · simp [canonForm, hz]
      · intro heq
        funext x
        by_cases hx : x ∈ Y
        · rw [he_agree Y hYX h1' x hx, he_agree Y hYX h2' x hx, heq]
        · simp [canonForm, hx]

/-! ## 3. Table Support Bounds & Symmetry Helpers -/

private theorem sevenCapsList_sum_le_12 :
    sevenCapsList.all (fun e => decide (e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 ≤ 12)) = true := by
  decide

private theorem fifteenCapsList_sum_le_8 :
    fifteenCapsList.all (fun e => decide (e.1.1 + e.1.2.1 + e.1.2.2.1 + e.1.2.2.2 +
      e.2.1.1 + e.2.1.2.1 + e.2.1.2.2.1 + e.2.1.2.2.2 ≤ 8)) = true := by
  decide

private lemma key7_sum (a b c d : ℕ) :
    (key7 a b c d).1 + (key7 a b c d).2.1 + (key7 a b c d).2.2.1 + (key7 a b c d).2.2.2 = a + b + c + d := by
  unfold key7 sortPair; dsimp only; split_ifs <;> dsimp only <;> omega

private lemma key7_pair (a b c d : ℕ) :
    getPairCap ((key7 a b c d).1 + (key7 a b c d).2.1) ((key7 a b c d).2.2.1 + (key7 a b c d).2.2.2) =
      getPairCap (a + b) (c + d) := by
  have hsp : ∀ x y, (sortPair x y).1 + (sortPair x y).2 = x + y := fun x y => by unfold sortPair; split_ifs <;> omega
  have h1 := hsp a b; have h2 := hsp c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩; rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
  split_ifs <;> dsimp only
  · rw [h1, h2]
  · rw [h1, h2, getPairCap_comm]

private lemma cap7Fallback_key7 (a b c d : ℕ) :
    cap7Fallback (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 =
      cap7Fallback a b c d := by
  have hsp_pair : ∀ x y, getPairCap (sortPair x y).1 (sortPair x y).2 = getPairCap x y := fun x y => by
    unfold sortPair; split_ifs; rfl; exact getPairCap_comm y x
  have hsp_sum : ∀ x y, (sortPair x y).1 + (sortPair x y).2 = x + y := fun x y => by unfold sortPair; split_ifs <;> omega
  have h1 := hsp_sum a b; have h2 := hsp_sum c d
  have hp1 := hsp_pair a b; have hp2 := hsp_pair c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩; rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at h1 hp1; rw [hQ] at h2 hp2; dsimp only at h1 h2 hp1 hp2 ⊢
  split_ifs <;> dsimp only
  · unfold cap7Fallback; dsimp only; rw [h1, h2, hp1, hp2]
    have hsum4 : a + b + q1 + q2 = a + b + c + d := by omega
    rw [hsum4]
    split_ifs; rfl
    have hsc1 : scalarCapFull p1 + scalarCapFull p2 = scalarCapFull a + scalarCapFull b := by
      unfold sortPair at hP; split_ifs at hP <;> rcases hP with ⟨rfl, rfl⟩ <;> omega
    have hsc2 : scalarCapFull q1 + scalarCapFull q2 = scalarCapFull c + scalarCapFull d := by
      unfold sortPair at hQ; split_ifs at hQ <;> rcases hQ with ⟨rfl, rfl⟩ <;> omega
    omega
  · unfold cap7Fallback; dsimp only; rw [h1, h2, hp1, hp2, min_comm (c + d) (a + b), getPairCap_comm (c + d) (a + b)]
    have hsum4 : c + d + p1 + p2 = a + b + c + d := by omega
    rw [hsum4]
    split_ifs; rfl
    have hsc1 : scalarCapFull p1 + scalarCapFull p2 = scalarCapFull a + scalarCapFull b := by
      unfold sortPair at hP; split_ifs at hP <;> rcases hP with ⟨rfl, rfl⟩ <;> omega
    have hsc2 : scalarCapFull q1 + scalarCapFull q2 = scalarCapFull c + scalarCapFull d := by
      unfold sortPair at hQ; split_ifs at hQ <;> rcases hQ with ⟨rfl, rfl⟩ <;> omega
    omega

private lemma getSevenCap_key7 (a b c d : ℕ) :
    getSevenCap (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 =
      getSevenCap a b c d := by
  have hidem : key7 (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 = key7 a b c d := by
    unfold key7 sortPair; dsimp only; split_ifs <;> dsimp only at * <;> simp_all <;> omega
  have hlu : lookupSeven (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 =
      lookupSeven a b c d := by
    unfold lookupSeven; rw [hidem]
  unfold getSevenCap
  rw [hlu, cap7Fallback_key7]

private lemma getSevenCap_sortPair (x y z w : ℕ) :
    getSevenCap (sortPair x y).1 (sortPair x y).2 (sortPair z w).1 (sortPair z w).2 =
      getSevenCap x y z w := by
  unfold sortPair
  by_cases h1 : x ≤ y <;> by_cases h2 : z ≤ w <;> simp only [h1, h2, ↓reduceIte]
  · exact getSevenCap_swap34 x y w z
  · exact getSevenCap_swap12 y x z w
  · exact (getSevenCap_swap12 y x w z).trans (getSevenCap_swap34 x y w z)

private lemma getSevenCap_swap (a b c d : ℕ) : getSevenCap c d a b = getSevenCap a b c d :=
  (getSevenCap_swapAB a b c d).symm

private lemma sortPair_key7_sums (a b c d : ℕ) :
    sortPair ((key7 a b c d).1 + (key7 a b c d).2.1) ((key7 a b c d).2.2.1 + (key7 a b c d).2.2.2) =
      sortPair (a + b) (c + d) := by
  have hsp : ∀ x y, (sortPair x y).1 + (sortPair x y).2 = x + y := fun x y => by unfold sortPair; split_ifs <;> omega
  have h1 := hsp a b; have h2 := hsp c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩; rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
  split_ifs <;> dsimp only
  · rw [h1, h2]
  · rw [h1, h2]; unfold sortPair; split_ifs <;> simp_all <;> omega

private lemma lookupSeven_eq_none_of_gt12 {a1 a2 b1 b2 : ℕ} (hgt : 12 < a1 + a2 + b1 + b2) :
    lookupSeven a1 a2 b1 b2 = none := by
  unfold lookupSeven; dsimp only
  cases hfind : sevenCapsList.find? (fun e =>
      e.1 == (key7 a1 a2 b1 b2).1 && e.2.1 == (key7 a1 a2 b1 b2).2.1 &&
      e.2.2.1 == (key7 a1 a2 b1 b2).2.2.1 && e.2.2.2.1 == (key7 a1 a2 b1 b2).2.2.2) with
  | none => rfl
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hle12 := List.all_eq_true.mp sevenCapsList_sum_le_12 e hmem
    rw [decide_eq_true_eq] at hle12
    have hksum := key7_sum a1 a2 b1 b2
    omega

private lemma lookupFifteen_eq_none_of_gt8 {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (hgt : 8 < a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4) :
    lookupFifteen a1 a2 a3 a4 b1 b2 b3 b4 = none := by
  unfold lookupFifteen; dsimp only
  cases hfind : fifteenCapsList.find? (fun e =>
      e.1 == (key15 a1 a2 a3 a4 b1 b2 b3 b4).1 &&
      e.2.1 == (key15 a1 a2 a3 a4 b1 b2 b3 b4).2) with
  | none => rfl
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hle8 := List.all_eq_true.mp fifteenCapsList_sum_le_8 e hmem
    rw [decide_eq_true_eq] at hle8
    have hk_sum : (key15 a1 a2 a3 a4 b1 b2 b3 b4).1.1 + (key15 a1 a2 a3 a4 b1 b2 b3 b4).1.2.1 +
        (key15 a1 a2 a3 a4 b1 b2 b3 b4).1.2.2.1 + (key15 a1 a2 a3 a4 b1 b2 b3 b4).1.2.2.2 +
        (key15 a1 a2 a3 a4 b1 b2 b3 b4).2.1 + (key15 a1 a2 a3 a4 b1 b2 b3 b4).2.2.1 +
        (key15 a1 a2 a3 a4 b1 b2 b3 b4).2.2.2.1 + (key15 a1 a2 a3 a4 b1 b2 b3 b4).2.2.2.2 =
        a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 := by
      unfold key15; dsimp only; split_ifs <;> dsimp only <;>
        have hL := key7_sum a1 a2 a3 a4 <;> have hR := key7_sum b1 b2 b3 b4 <;> omega
    rcases e with ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, cap⟩
    dsimp only at hpred hle8
    have h1 := congrArg (fun t => t.1) hpred.1
    have h2 := congrArg (fun t => t.2.1) hpred.1
    have h3 := congrArg (fun t => t.2.2.1) hpred.1
    have h4 := congrArg (fun t => t.2.2.2) hpred.1
    have h5 := congrArg (fun t => t.1) hpred.2
    have h6 := congrArg (fun t => t.2.1) hpred.2
    have h7 := congrArg (fun t => t.2.2.1) hpred.2
    have h8 := congrArg (fun t => t.2.2.2) hpred.2
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
    omega

private lemma cap7Fallback_swapAB (u1 u2 v1 v2 : ℕ) :
    cap7Fallback u1 u2 v1 v2 = cap7Fallback v1 v2 u1 u2 := by
  unfold cap7Fallback; dsimp only
  have hsum : u1 + u2 + v1 + v2 = v1 + v2 + u1 + u2 := by omega
  rw [hsum, min_comm (u1 + u2) (v1 + v2), getPairCap_comm (u1 + u2) (v1 + v2)]
  split_ifs
  · rfl
  · omega

private lemma cap15Fallback_swapAB (u1 u2 u3 u4 v1 v2 v3 v4 : ℕ) :
    cap15Fallback u1 u2 u3 u4 v1 v2 v3 v4 = cap15Fallback v1 v2 v3 v4 u1 u2 u3 u4 := by
  unfold cap15Fallback
  have hsum : u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4 = v1 + v2 + v3 + v4 + u1 + u2 + u3 + u4 := by omega
  rw [hsum, getSevenCap_swapAB (u1 + u2) (u3 + u4) (v1 + v2) (v3 + v4)]
  ring

private lemma filter_eq_of_coord_xor {r d : ℕ} {X A B : Finset (Fin r → Bool)}
    {φ : (Fin r → Bool) → (Fin d → Bool)} {c0 : Fin r} {j : Fin d} {val fl0 : Bool}
    (hAB : A ∪ B = X) (hA : ∀ x ∈ A, x c0 = val) (hB : ∀ x ∈ B, x c0 = !val)
    (hcoord : ∀ x ∈ X, (φ x) j = xor (x c0) fl0) :
    A.image φ = (X.image φ).filter (fun z => z j = xor val fl0) ∧
    B.image φ = (X.image φ).filter (fun z => z j = !(xor val fl0)) := by
  have hAsub : A ⊆ X := hAB ▸ Finset.subset_union_left
  have hBsub : B ⊆ X := hAB ▸ Finset.subset_union_right
  constructor
  · ext z; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨⟨x, hAsub hxA, rfl⟩, by rw [hcoord x (hAsub hxA), hA x hxA]⟩
    · rintro ⟨⟨x, hxX, rfl⟩, hxj⟩
      rw [hcoord x hxX] at hxj
      have hx_mem : x ∈ A ∪ B := hAB.symm ▸ hxX
      rcases Finset.mem_union.mp hx_mem with hxA | hxB
      · exact ⟨x, hxA, rfl⟩
      · exfalso; rw [hB x hxB] at hxj
        cases val <;> cases fl0 <;> simp at hxj
  · ext z; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      refine ⟨⟨x, hBsub hxB, rfl⟩, ?_⟩
      rw [hcoord x (hBsub hxB), hB x hxB]
      cases val <;> cases fl0 <;> rfl
    · rintro ⟨⟨x, hxX, rfl⟩, hxj⟩
      rw [hcoord x hxX] at hxj
      have hx_mem : x ∈ A ∪ B := hAB.symm ▸ hxX
      rcases Finset.mem_union.mp hx_mem with hxA | hxB
      · exfalso; rw [hA x hxA] at hxj
        cases val <;> cases fl0 <;> simp at hxj
      · exact ⟨x, hxB, rfl⟩

/-! ## 4. High-Rank Coordinate-Split Seven & Fifteen Cap Reductions -/

private theorem highrank_seven_cap_coord (hpair : UniversalCoordPairCapHyp)
    {r : ℕ} {A1 A2 B1 B2 : Finset (Fin r → Bool)}
    (hdA : Disjoint A1 A2) (hdB : Disjoint B1 B2) (hdAB : Disjoint (A1 ∪ A2) (B1 ∪ B2))
    (hsAB : IsCoordSplit (A1 ∪ A2) (B1 ∪ B2)) (hsA : IsCoordSplit A1 A2) (hsB : IsCoordSplit B1 B2)
    (hm128 : ((A1 ∪ A2) ∪ (B1 ∪ B2)).card ≤ 128)
    (hcase : 5 ≤ boolAffineRank ((A1 ∪ A2) ∪ (B1 ∪ B2)) ∨ lookupSeven A1.card A2.card B1.card B2.card = none)
    (p : {f // f ∈ boolAffineForms ((A1 ∪ A2) ∪ (B1 ∪ B2))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit Subset.rfl p +
      nodeDeficit Finset.subset_union_left p + nodeDeficit Finset.subset_union_right p +
      nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_left) p +
      nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_left) p +
      nodeDeficit (Finset.subset_union_left.trans Finset.subset_union_right) p +
      nodeDeficit (Finset.subset_union_right.trans Finset.subset_union_right) p ≤
      (getSevenCap A1.card A2.card B1.card B2.card : ℝ) / (U_CAP : ℝ) := by
  let XL := A1 ∪ A2
  let XR := B1 ∪ B2
  let X := XL ∪ XR
  have hfb := cap7Fallback_bound_coord d4TableHyp_proved hpair hdA hdB hdAB hsAB hsA hsB hm128 p hp0 hp1
  unfold getSevenCap
  cases hlu : lookupSeven A1.card A2.card B1.card B2.card with
  | none => exact hfb
  | some target =>
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    dsimp only
    by_cases hyle : cap7Fallback A1.card A2.card B1.card B2.card ≤ target
    · rw [min_eq_left hyle]; exact hfb
    · rw [min_eq_right (le_of_not_ge hyle)]
      have hd5 : 5 ≤ boolAffineRank X := by
        rcases hcase with h | h; exact h; rw [hlu] at h; exact absurd h (by simp)
      have hXLc : XL.card = A1.card + A2.card := Finset.card_union_of_disjoint hdA
      have hXRc : XR.card = B1.card + B2.card := Finset.card_union_of_disjoint hdB
      have hXc : X.card = XL.card + XR.card := Finset.card_union_of_disjoint hdAB
      set k := key7 A1.card A2.card B1.card B2.card
      have hmem7 : (k.1, k.2.1, k.2.2.1, k.2.2.2, target) ∈ sevenCapsList := by
        unfold lookupSeven at hlu; dsimp only at hlu
        cases hfind : sevenCapsList.find? (fun e => e.1 == k.1 && e.2.1 == k.2.1 &&
            e.2.2.1 == k.2.2.1 && e.2.2.2.1 == k.2.2.2) with
        | none => rw [hfind] at hlu; simp at hlu
        | some e =>
          rw [hfind] at hlu; simp only [Option.some.injEq] at hlu
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          rcases e with ⟨e1, e2, e3, e4, e5⟩
          dsimp only at hpred hlu
          rw [← hpred.1.1.1, ← hpred.1.1.2, ← hpred.1.2, ← hpred.2, ← hlu]; exact hmem
      have hall := List.all_eq_true.mp checkHighRankSevens_ok _ hmem7
      dsimp only at hall
      have hksum : k.1 + k.2.1 + k.2.2.1 + k.2.2.2 = X.card := by
        dsimp only [k]; rw [key7_sum]; omega
      have hrank_le : boolAffineRank X ≤ X.card - 1 := boolAffineRank_le_card_sub_one (by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        have h0r : boolAffineRank (∅ : Finset (Fin r → Bool)) = 0 := by
          unfold boolAffineRank affineDim
          rw [Finset.image_empty, Finset.coe_empty, vectorSpan_empty, finrank_bot]
        rw [h0, h0r] at hd5; omega)
      rw [if_neg (by omega : ¬ k.1 + k.2.1 + k.2.2.1 + k.2.2.2 < 6)] at hall
      have hkpairs : getPairCap k.1 k.2.1 + getPairCap k.2.2.1 k.2.2.2 =
          getPairCap A1.card A2.card + getPairCap B1.card B2.card := by
        have hsp : ∀ x y, getPairCap (sortPair x y).1 (sortPair x y).2 = getPairCap x y := fun x y => by
          unfold sortPair; split_ifs; exact rfl; exact getPairCap_comm y x
        have h1 := hsp A1.card A2.card; have h2 := hsp B1.card B2.card
        dsimp only [k]; unfold key7
        rcases hP : sortPair A1.card A2.card with ⟨p1, p2⟩
        rcases hQ : sortPair B1.card B2.card with ⟨q1, q2⟩
        rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
        split_ifs <;> dsimp only
        · rw [h1, h2]
        · rw [h1, h2]; ring
      have hkfb : cap7Fallback k.1 k.2.1 k.2.2.1 k.2.2.2 = cap7Fallback A1.card A2.card B1.card B2.card :=
        cap7Fallback_key7 A1.card A2.card B1.card B2.card
      rw [hkfb, if_neg (by omega : ¬ cap7Fallback A1.card A2.card B1.card B2.card ≤ target),
          decide_eq_true_eq, hksum] at hall
      have hall' : scalarCap X.card 5 128 + getPairCap A1.card A2.card + getPairCap B1.card B2.card ≤ target := by
        linarith
      have hsc5 := scalar_nodeDeficit_bound_of_d4 d4TableHyp_proved (Finset.Subset.refl X) hm128
        (low := 5) (high := 128) (fun _ => hd5)
        (fun h2 => (boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by dsimp only [X, XL, XR] at *; omega))).trans (by dsimp only [X, XL, XR] at *; omega)) hp0 hp1
      have hpL := hpair r A1 A2 hdA hsA (by dsimp only [X, XL, XR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_left))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hpR := hpair r B1 B2 hdB hsB (by dsimp only [X, XL, XR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_right))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      simp only [nodeDeficit_pushforward] at hpL hpR
      have hleR : ((scalarCap X.card 5 128 + getPairCap A1.card A2.card + getPairCap B1.card B2.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
          (target : ℝ) / (U_CAP : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hall') hUpos.le
      have hadd : ((scalarCap X.card 5 128 + getPairCap A1.card A2.card + getPairCap B1.card B2.card : ℤ) : ℝ) / (U_CAP : ℝ) =
          (scalarCap X.card 5 128 : ℝ) / (U_CAP : ℝ) + (getPairCap A1.card A2.card : ℝ) / (U_CAP : ℝ) +
          (getPairCap B1.card B2.card : ℝ) / (U_CAP : ℝ) := by push_cast; ring
      linarith

private theorem highrank_fifteen_cap_coord
    (hpair : UniversalCoordPairCapHyp) (hseven : UniversalCoordSevenCapHyp)
    {r : ℕ} {a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin r → Bool)}
    (hda1 : Disjoint a11 a12) (hda2 : Disjoint a21 a22) (hda : Disjoint (a11 ∪ a12) (a21 ∪ a22))
    (hdb1 : Disjoint b11 b12) (hdb2 : Disjoint b21 b22) (hdb : Disjoint (b11 ∪ b12) (b21 ∪ b22))
    (hdAB : Disjoint ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsAB : IsCoordSplit ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsA : IsCoordSplit (a11 ∪ a12) (a21 ∪ a22)) (hsB : IsCoordSplit (b11 ∪ b12) (b21 ∪ b22))
    (hsa1 : IsCoordSplit a11 a12) (hsa2 : IsCoordSplit a21 a22)
    (hsb1 : IsCoordSplit b11 b12) (hsb2 : IsCoordSplit b21 b22)
    (hm128 : (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))).card ≤ 128)
    (hcase : 5 ≤ boolAffineRank (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))) ∨
      lookupFifteen a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card = none)
    (p : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ)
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
      (getFifteenCap a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ) := by
  let XLL := a11 ∪ a12; let XLR := a21 ∪ a22; let XRL := b11 ∪ b12; let XRR := b21 ∪ b22
  let XL := XLL ∪ XLR; let XR := XRL ∪ XRR; let X := XL ∪ XR
  have hfb := cap15Fallback_bound_coord d4TableHyp_proved hseven
    hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hm128 p hp0 hp1
  unfold getFifteenCap
  cases hlu : lookupFifteen a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card with
  | none => exact hfb
  | some target =>
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    dsimp only
    by_cases hyle : cap15Fallback a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card ≤ target
    · rw [min_eq_left hyle]; exact hfb
    · rw [min_eq_right (le_of_not_ge hyle)]
      have hd5 : 5 ≤ boolAffineRank X := by
        rcases hcase with h | h; exact h; rw [hlu] at h; exact absurd h (by simp)
      have h12 : XLL.card = a11.card + a12.card := Finset.card_union_of_disjoint hda1
      have h34 : XLR.card = a21.card + a22.card := Finset.card_union_of_disjoint hda2
      have h56 : XRL.card = b11.card + b12.card := Finset.card_union_of_disjoint hdb1
      have h78 : XRR.card = b21.card + b22.card := Finset.card_union_of_disjoint hdb2
      have hXLc : XL.card = XLL.card + XLR.card := Finset.card_union_of_disjoint hda
      have hXRc : XR.card = XRL.card + XRR.card := Finset.card_union_of_disjoint hdb
      have hXc : X.card = XL.card + XR.card := Finset.card_union_of_disjoint hdAB
      set k := key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card
      have hmem15 : (k.1, k.2, target) ∈ fifteenCapsList := by
        unfold lookupFifteen at hlu; dsimp only at hlu
        cases hfind : fifteenCapsList.find? (fun e => e.1 == k.1 && e.2.1 == k.2) with
        | none => rw [hfind] at hlu; simp at hlu
        | some e =>
          rw [hfind] at hlu; simp only [Option.some.injEq] at hlu
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          rcases e with ⟨e1, e2, e3⟩
          dsimp only at hpred hlu
          rw [← hpred.1, ← hpred.2, ← hlu]; exact hmem
      have hall := List.all_eq_true.mp checkHighRankFifteens_ok _ hmem15
      dsimp only at hall
      have hrank_le : boolAffineRank X ≤ X.card - 1 := boolAffineRank_le_card_sub_one (by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        have h0r : boolAffineRank (∅ : Finset (Fin r → Bool)) = 0 := by
          unfold boolAffineRank affineDim
          rw [Finset.image_empty, Finset.coe_empty, vectorSpan_empty, finrank_bot]
        rw [h0, h0r] at hd5; omega)
      have hksum : k.1.1 + k.1.2.1 + k.1.2.2.1 + k.1.2.2.2 + k.2.1 + k.2.2.1 + k.2.2.2.1 + k.2.2.2.2 = X.card := by
        dsimp only [k, key15]
        split_ifs <;> dsimp only <;>
          have hL := key7_sum a11.card a12.card a21.card a22.card <;>
          have hR := key7_sum b11.card b12.card b21.card b22.card <;> omega
      have hkmids : getSevenCap (k.1.1 + k.1.2.1) (k.1.2.2.1 + k.1.2.2.2) (k.2.1 + k.2.2.1) (k.2.2.2.1 + k.2.2.2.2) =
          getSevenCap (a11.card + a12.card) (a21.card + a22.card) (b11.card + b12.card) (b21.card + b22.card) := by
        dsimp only [k, key15]
        split_ifs
        · rw [← getSevenCap_sortPair, sortPair_key7_sums, sortPair_key7_sums, getSevenCap_sortPair]
        · rw [getSevenCap_swap, ← getSevenCap_sortPair, sortPair_key7_sums, sortPair_key7_sums, getSevenCap_sortPair]
      have hk_sides :
          2 * getPairCap (k.1.1 + k.1.2.1) (k.1.2.2.1 + k.1.2.2.2) + 3 * getSevenCap k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 +
          2 * getPairCap (k.2.1 + k.2.2.1) (k.2.2.2.1 + k.2.2.2.2) + 3 * getSevenCap k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
          2 * getPairCap (a11.card + a12.card) (a21.card + a22.card) + 3 * getSevenCap a11.card a12.card a21.card a22.card +
          2 * getPairCap (b11.card + b12.card) (b21.card + b22.card) + 3 * getSevenCap b11.card b12.card b21.card b22.card := by
        dsimp only [k, key15]
        split_ifs
        · rw [key7_pair, key7_pair, getSevenCap_key7, getSevenCap_key7]
        · rw [key7_pair, key7_pair, getSevenCap_key7, getSevenCap_key7]; ring
      have hkfb15 : cap15Fallback k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
          cap15Fallback a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card := by
        unfold cap15Fallback
        have hXc8 : X.card = a11.card + a12.card + a21.card + a22.card + b11.card + b12.card + b21.card + b22.card := by omega
        rw [hksum, hXc8, hkmids]
        have h7sum : getSevenCap k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 + getSevenCap k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
            getSevenCap a11.card a12.card a21.card a22.card + getSevenCap b11.card b12.card b21.card b22.card := by
          dsimp only [k, key15]; split_ifs <;> (rw [getSevenCap_key7, getSevenCap_key7]; try ring)
        linarith
      rw [if_neg (by omega : ¬ k.1.1 + k.1.2.1 + k.1.2.2.1 + k.1.2.2.2 + k.2.1 + k.2.2.1 + k.2.2.2.1 + k.2.2.2.2 < 6),
          hkfb15, if_neg (by omega : ¬ cap15Fallback a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card ≤ target),
          decide_eq_true_eq, hksum] at hall
      have hbound_int : 5 * scalarCap X.card 5 128 +
          2 * getPairCap (a11.card + a12.card) (a21.card + a22.card) + 3 * getSevenCap a11.card a12.card a21.card a22.card +
          2 * getPairCap (b11.card + b12.card) (b21.card + b22.card) + 3 * getSevenCap b11.card b12.card b21.card b22.card ≤ target := by
        linarith
      have hsc5 := scalar_nodeDeficit_bound_of_d4 d4TableHyp_proved (Finset.Subset.refl X) hm128
        (low := 5) (high := 128) (fun _ => hd5)
        (fun h2 => (boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega))).trans (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega)) hp0 hp1
      have hpL := hpair r XLL XLR hda hsA (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_left))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hpR := hpair r XRL XRR hdb hsB (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_right))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hL7 := hseven r a11 a12 a21 a22 hda1 hda2 hda hsA hsa1 hsa2 (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_left))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hR7 := hseven r b11 b12 b21 b22 hdb1 hdb2 hdb hsB hsb1 hsb2 (by dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at *; omega)
        (pushforwardLaw p (restrictForm Finset.subset_union_right))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      simp only [nodeDeficit_pushforward] at hpL hpR hL7 hR7
      rw [h12, h34] at hpL
      rw [h56, h78] at hpR
      have hleR : ((5 * scalarCap X.card 5 128 +
          2 * getPairCap (a11.card + a12.card) (a21.card + a22.card) + 3 * getSevenCap a11.card a12.card a21.card a22.card +
          2 * getPairCap (b11.card + b12.card) (b21.card + b22.card) + 3 * getSevenCap b11.card b12.card b21.card b22.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
          (target : ℝ) / (U_CAP : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hbound_int) hUpos.le
      push_cast at hleR
      have hdiv : (5 * (scalarCap X.card 5 128 : ℝ) +
          2 * (getPairCap (a11.card + a12.card) (a21.card + a22.card) : ℝ) + 3 * (getSevenCap a11.card a12.card a21.card a22.card : ℝ) +
          2 * (getPairCap (b11.card + b12.card) (b21.card + b22.card) : ℝ) + 3 * (getSevenCap b11.card b12.card b21.card b22.card : ℝ)) / (U_CAP : ℝ) =
          5 * ((scalarCap X.card 5 128 : ℝ) / (U_CAP : ℝ)) +
          2 * ((getPairCap (a11.card + a12.card) (a21.card + a22.card) : ℝ) / (U_CAP : ℝ)) +
          3 * ((getSevenCap a11.card a12.card a21.card a22.card : ℝ) / (U_CAP : ℝ)) +
          2 * ((getPairCap (b11.card + b12.card) (b21.card + b22.card) : ℝ) / (U_CAP : ℝ)) +
          3 * ((getSevenCap b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ)) := by ring
      linarith

/-! ## 5. Unconditional Universal Cap Theorems (Scalar, Pair, Seven, Fifteen) -/

/-- **Unconditional Universal Scalar Cap Theorem** (`|X| ≤ 128`, all ranks `d`). -/
theorem universal_scalar_cap {r : ℕ} {X : Finset (Fin r → Bool)}
    (hcard : X.card ≤ 128)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit Subset.rfl p ≤ (scalarCapFull X.card : ℝ) / (U_CAP : ℝ) :=
  scalar_nodeDeficit_full_of_d4 d4TableHyp_proved Subset.rfl hcard hp0 hp1

/-- **Unconditional Universal Pair Cap Theorem** (`|A ∪ B| ≤ 128`, all ranks `d`). -/
theorem universal_coord_pair_cap : UniversalCoordPairCapHyp := by
  intro r A B hdisj hsplit hcard p hp0 hp1
  let X := A ∪ B
  have hXc : X.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  by_cases h1 : X.card ≤ 1
  · exact highrank_pair_cap_of_d4 d4TableHyp_proved X A B rfl hdisj hsplit.1 hcard (Or.inr (Or.inr h1)) p hp0 hp1
  · by_cases hd5 : 5 ≤ boolAffineRank X
    · exact highrank_pair_cap_of_d4 d4TableHyp_proved X A B rfl hdisj hsplit.1 hcard (Or.inl hd5) p hp0 hp1
    · have h2 : 2 ≤ A.card + B.card := by omega
      have hd_pos : 1 ≤ boolAffineRank X := by
        by_contra h0
        have hr0 : boolAffineRank X = 0 := by omega
        have hle := card_le_two_pow_boolAffineRank X
        rw [hr0] at hle; norm_num at hle; omega
      obtain ⟨hApos, hBpos⟩ := hsplit.1 h2
      obtain ⟨c0, val, hAc, hBc⟩ := hsplit.2 h2
      have hnc : ∃ x ∈ X, ∃ y ∈ X, x c0 ≠ y c0 := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hApos
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hBpos
        exact ⟨x, Finset.mem_union_left B hx, y, Finset.mem_union_right A hy, by rw [hAc x hx, hBc y hy]; cases val <;> simp⟩
      obtain ⟨o, φ, j, fl0, ho_ok, ⟨varDepth, varTree, idxs, htree, hstream⟩,
        hX_img, hrank0, _, hcard_sub, _, hcoord0, _, hp_pull⟩ :=
        exists_lowrank_orbit_iso X rfl hd_pos (by omega) c0 hnc
      obtain ⟨p0, hp0_nn, hp0_sum, hnd_eq⟩ := hp_pull p hp0 hp1
      have hflt := filter_eq_of_coord_xor (X := X) (A := A) (B := B) rfl hAc hBc hcoord0
      rw [hX_img] at hflt
      have horb := orbit_pair_cap_of_stream (by omega) d4TableHyp_proved htree o ho_ok hrank0 hstream j p0 hp0_nn hp0_sum
      have hA_sub : A ⊆ X := Finset.subset_union_left
      have hB_sub : B ⊆ X := Finset.subset_union_right
      have hA0_sub : A.image φ ⊆ maskToFinset (boolAffineRank X) o.mask := hX_img ▸ Finset.image_subset_image hA_sub
      have hB0_sub : B.image φ ⊆ maskToFinset (boolAffineRank X) o.mask := hX_img ▸ Finset.image_subset_image hB_sub
      have hcongr : ∀ {S1 S2 : Finset (Fin (boolAffineRank X) → Bool)}
          (h1 : S1 ⊆ maskToFinset (boolAffineRank X) o.mask)
          (h2 : S2 ⊆ maskToFinset (boolAffineRank X) o.mask), S1 = S2 →
          nodeDeficit h1 p0 = nodeDeficit h2 p0 := fun _ _ heq => by subst heq; rfl
      have hndX := hnd_eq Subset.rfl (hX_img ▸ Subset.rfl)
      have hndX' := hcongr (hX_img ▸ Subset.rfl) Subset.rfl hX_img
      have hndA := hnd_eq hA_sub hA0_sub
      have hndB := hnd_eq hB_sub hB0_sub
      have hcA : (A.image φ).card = A.card := hcard_sub A hA_sub
      have hcB : (B.image φ).card = B.card := hcard_sub B hB_sub
      dsimp only at horb
      cases hxv : xor val fl0
      · rw [hxv] at hflt; simp only [Bool.not_false] at hflt
        have hc_t : ((maskToFinset (boolAffineRank X) o.mask).filter (fun x => x j = true)).card = B.card := by
          rw [← hflt.2, hcB]
        have hc_f : ((maskToFinset (boolAffineRank X) o.mask).filter (fun x => x j = false)).card = A.card := by
          rw [← hflt.1, hcA]
        rw [hc_t, hc_f, getPairCap_comm B.card A.card] at horb
        have h1' := hcongr hB0_sub (Finset.filter_subset _ _) hflt.2
        have h2' := hcongr hA0_sub (Finset.filter_subset _ _) hflt.1
        linarith
      · rw [hxv] at hflt; simp only [Bool.not_true] at hflt
        have hc_t : ((maskToFinset (boolAffineRank X) o.mask).filter (fun x => x j = true)).card = A.card := by
          rw [← hflt.1, hcA]
        have hc_f : ((maskToFinset (boolAffineRank X) o.mask).filter (fun x => x j = false)).card = B.card := by
          rw [← hflt.2, hcB]
        rw [hc_t, hc_f] at horb
        have h1' := hcongr hA0_sub (Finset.filter_subset _ _) hflt.1
        have h2' := hcongr hB0_sub (Finset.filter_subset _ _) hflt.2
        linarith

/-- **Unconditional Universal Seven-Projector Cap Theorem** (`|X| ≤ 128`, all ranks `d`). -/
theorem universal_coord_seven_cap : UniversalCoordSevenCapHyp := by
  dsimp only [UniversalCoordSevenCapHyp]
  intro r A1 A2 B1 B2 hdA hdB hdAB hsAB hsA hsB hcard p hp0 hp1
  let XL := A1 ∪ A2; let XR := B1 ∪ B2; let X := XL ∪ XR
  have hXc : X.card = A1.card + A2.card + B1.card + B2.card := by
    dsimp only [X, XL, XR]
    rw [Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB]; omega
  by_cases h1 : X.card ≤ 1
  · have hlu_none : lookupSeven A1.card A2.card B1.card B2.card = none := by
      have hall : sevenCapsList.all (fun e => decide (2 ≤ e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1)) = true := by decide
      unfold lookupSeven; dsimp only
      cases hfind : sevenCapsList.find? (fun e =>
        e.1 == (key7 A1.card A2.card B1.card B2.card).1 &&
        e.2.1 == (key7 A1.card A2.card B1.card B2.card).2.1 &&
        e.2.2.1 == (key7 A1.card A2.card B1.card B2.card).2.2.1 &&
        e.2.2.2.1 == (key7 A1.card A2.card B1.card B2.card).2.2.2) with
      | none => rfl
      | some e =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have he2 := decide_eq_true_eq.mp (List.all_eq_true.mp hall e hmem)
        have hks := key7_sum A1.card A2.card B1.card B2.card
        omega
    exact highrank_seven_cap_coord universal_coord_pair_cap hdA hdB hdAB hsAB hsA hsB hcard
      (Or.inr hlu_none) p hp0 hp1
  · by_cases hgt12 : 12 < X.card
    · exact highrank_seven_cap_coord universal_coord_pair_cap hdA hdB hdAB hsAB hsA hsB hcard
        (Or.inr (lookupSeven_eq_none_of_gt12 (by omega))) p hp0 hp1
    · by_cases hd5 : 5 ≤ boolAffineRank X
      · exact highrank_seven_cap_coord universal_coord_pair_cap hdA hdB hdAB hsAB hsA hsB hcard
          (Or.inl hd5) p hp0 hp1
      · have h2 : 2 ≤ XL.card + XR.card := by
          dsimp only [X, XL, XR] at h1 ⊢; rw [Finset.card_union_of_disjoint hdAB] at h1; omega
        have hd_pos : 1 ≤ boolAffineRank X := by
          by_contra h0
          have hr0 : boolAffineRank X = 0 := by omega
          have hle := card_le_two_pow_boolAffineRank X
          rw [hr0] at hle; norm_num at hle; omega
        obtain ⟨hLpos, hRpos⟩ := hsAB.1 h2
        obtain ⟨c0, val, hLc, hRc⟩ := hsAB.2 h2
        have hnc : ∃ x ∈ X, ∃ y ∈ X, x c0 ≠ y c0 := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hLpos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hRpos
          exact ⟨x, Finset.mem_union_left XR hx, y, Finset.mem_union_right XL hy,
            by rw [hLc x hx, hRc y hy]; cases val <;> simp⟩
        obtain ⟨o, φ, j, fl0, ho_ok, ⟨varDepth, varTree, idxs, htree, hstream⟩,
          hX_img, hrank0, hinj_φ, hcard_sub, _, hcoord0, haff_sp, hp_pull⟩ :=
          exists_lowrank_orbit_iso X rfl hd_pos (by omega) c0 hnc
        obtain ⟨p0, hp0_nn, hp0_sum, hnd_eq⟩ := hp_pull p hp0 hp1
        have hflt := filter_eq_of_coord_xor (X := X) (A := XL) (B := XR) rfl hLc hRc hcoord0
        rw [hX_img] at hflt
        have hA1X : A1 ⊆ X := Finset.subset_union_left.trans Finset.subset_union_left
        have hA2X : A2 ⊆ X := Finset.subset_union_right.trans Finset.subset_union_left
        have hB1X : B1 ⊆ X := Finset.subset_union_left.trans Finset.subset_union_right
        have hB2X : B2 ⊆ X := Finset.subset_union_right.trans Finset.subset_union_right
        have hdA' : Disjoint (A1.image φ) (A2.image φ) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨x2, hx2, hx12⟩ := Finset.mem_image.mp hz2
          have heq := hinj_φ (hA2X hx2) (hA1X hx1) hx12
          subst heq; exact Finset.disjoint_left.mp hdA hx1 hx2
        have hdB' : Disjoint (B1.image φ) (B2.image φ) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨x2, hx2, hx12⟩ := Finset.mem_image.mp hz2
          have heq := hinj_φ (hB2X hx2) (hB1X hx1) hx12
          subst heq; exact Finset.disjoint_left.mp hdB hx1 hx2
        have hspA' := haff_sp hA1X hA2X (hsA.toAffineSplit X)
        have hspB' := haff_sp hB1X hB2X (hsB.toAffineSplit X)
        have hcard12 : (maskToFinset (boolAffineRank X) o.mask).card ≤ 12 := by
          rw [← hX_img, hcard_sub X Subset.rfl]; omega
        have hU_pos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
        have hfb_all := cap7Fallback_bound_coord d4TableHyp_proved universal_coord_pair_cap
          hdA hdB hdAB hsAB hsA hsB hcard p hp0 hp1
        have hcongr : ∀ {S1 S2 : Finset (Fin (boolAffineRank X) → Bool)}
            (h1 : S1 ⊆ maskToFinset (boolAffineRank X) o.mask)
            (h2 : S2 ⊆ maskToFinset (boolAffineRank X) o.mask), S1 = S2 →
            nodeDeficit h1 p0 = nodeDeficit h2 p0 := fun _ _ heq => by subst heq; rfl
        have hndX := (hnd_eq Subset.rfl (hX_img ▸ Subset.rfl)).trans (hcongr _ Subset.rfl hX_img)
        have hndL := hnd_eq Finset.subset_union_left (hX_img ▸ Finset.image_subset_image Finset.subset_union_left)
        have hndR := hnd_eq Finset.subset_union_right (hX_img ▸ Finset.image_subset_image Finset.subset_union_right)
        have hndA1 := hnd_eq hA1X (hX_img ▸ Finset.image_subset_image hA1X)
        have hndA2 := hnd_eq hA2X (hX_img ▸ Finset.image_subset_image hA2X)
        have hndB1 := hnd_eq hB1X (hX_img ▸ Finset.image_subset_image hB1X)
        have hndB2 := hnd_eq hB2X (hX_img ▸ Finset.image_subset_image hB2X)
        have hc1 := hcard_sub A1 hA1X; have hc2 := hcard_sub A2 hA2X
        have hc3 := hcard_sub B1 hB1X; have hc4 := hcard_sub B2 hB2X
        cases hxv : xor val fl0
        · rw [hxv] at hflt; simp only [Bool.not_false] at hflt
          have hA_un : B1.image φ ∪ B2.image φ = (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = true) := by
            rw [← Finset.image_union]; exact hflt.2
          have hB_un : A1.image φ ∪ A2.image φ = (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = false) := by
            rw [← Finset.image_union]; exact hflt.1
          rcases orbit_seven_cap_of_stream htree o ho_ok hrank0 hstream hcard12 j hdB' hdA' hA_un hB_un
              hspB' hspA' p0 hp0_nn hp0_sum with hfb_le | hvar
          · rw [hc1, hc2, hc3, hc4, cap7Fallback_swapAB, getSevenCap_swapAB] at hfb_le
            have hfb_leR : (cap7Fallback A1.card A2.card B1.card B2.card : ℝ) ≤
                (getSevenCap A1.card A2.card B1.card B2.card : ℝ) := by exact_mod_cast hfb_le
            exact hfb_all.trans (div_le_div_of_nonneg_right hfb_leR hU_pos.le)
          · dsimp only at hvar
            rw [hc1, hc2, hc3, hc4, getSevenCap_swapAB] at hvar
            have eL := hcongr (hX_img ▸ Finset.image_subset_image (Finset.subset_union_left : A1 ∪ A2 ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2))) (hB_un ▸ Finset.filter_subset _ _) (Finset.image_union _ _)
            have eR := hcongr (hX_img ▸ Finset.image_subset_image (Finset.subset_union_right : B1 ∪ B2 ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2))) (hA_un ▸ Finset.filter_subset _ _) (Finset.image_union _ _)
            have eA1 := hcongr (hX_img ▸ Finset.image_subset_image hA1X) (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _)) rfl
            have eA2 := hcongr (hX_img ▸ Finset.image_subset_image hA2X) (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _)) rfl
            have eB1 := hcongr (hX_img ▸ Finset.image_subset_image hB1X) (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _)) rfl
            have eB2 := hcongr (hX_img ▸ Finset.image_subset_image hB2X) (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _)) rfl
            linarith
        · rw [hxv] at hflt; simp only [Bool.not_true] at hflt
          have hA_un : A1.image φ ∪ A2.image φ = (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = true) := by
            rw [← Finset.image_union]; exact hflt.1
          have hB_un : B1.image φ ∪ B2.image φ = (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = false) := by
            rw [← Finset.image_union]; exact hflt.2
          rcases orbit_seven_cap_of_stream htree o ho_ok hrank0 hstream hcard12 j hdA' hdB' hA_un hB_un
              hspA' hspB' p0 hp0_nn hp0_sum with hfb_le | hvar
          · rw [hc1, hc2, hc3, hc4] at hfb_le
            have hfb_leR : (cap7Fallback A1.card A2.card B1.card B2.card : ℝ) ≤
                (getSevenCap A1.card A2.card B1.card B2.card : ℝ) := by exact_mod_cast hfb_le
            exact hfb_all.trans (div_le_div_of_nonneg_right hfb_leR hU_pos.le)
          · dsimp only at hvar
            rw [hc1, hc2, hc3, hc4] at hvar
            have eL := hcongr (hX_img ▸ Finset.image_subset_image (Finset.subset_union_left : A1 ∪ A2 ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2))) (hA_un ▸ Finset.filter_subset _ _) (Finset.image_union _ _)
            have eR := hcongr (hX_img ▸ Finset.image_subset_image (Finset.subset_union_right : B1 ∪ B2 ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2))) (hB_un ▸ Finset.filter_subset _ _) (Finset.image_union _ _)
            have eA1 := hcongr (hX_img ▸ Finset.image_subset_image hA1X) (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _)) rfl
            have eA2 := hcongr (hX_img ▸ Finset.image_subset_image hA2X) (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _)) rfl
            have eB1 := hcongr (hX_img ▸ Finset.image_subset_image hB1X) (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _)) rfl
            have eB2 := hcongr (hX_img ▸ Finset.image_subset_image hB2X) (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _)) rfl
            linarith

/-- **Unconditional Universal Fifteen-Projector Cap Theorem** (`|X| ≤ 128`, all ranks `d`). -/
theorem universal_coord_fifteen_cap {r : ℕ}
    {a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin r → Bool)}
    (hda1 : Disjoint a11 a12) (hda2 : Disjoint a21 a22) (hda : Disjoint (a11 ∪ a12) (a21 ∪ a22))
    (hdb1 : Disjoint b11 b12) (hdb2 : Disjoint b21 b22) (hdb : Disjoint (b11 ∪ b12) (b21 ∪ b22))
    (hdAB : Disjoint ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsAB : IsCoordSplit ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsA : IsCoordSplit (a11 ∪ a12) (a21 ∪ a22)) (hsB : IsCoordSplit (b11 ∪ b12) (b21 ∪ b22))
    (hsa1 : IsCoordSplit a11 a12) (hsa2 : IsCoordSplit a21 a22)
    (hsb1 : IsCoordSplit b11 b12) (hsb2 : IsCoordSplit b21 b22)
    (hcard : (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))).card ≤ 128)
    (p : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ)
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
      (getFifteenCap a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ) := by
  let XLL := a11 ∪ a12; let XLR := a21 ∪ a22; let XRL := b11 ∪ b12; let XRR := b21 ∪ b22
  let XL := XLL ∪ XLR; let XR := XRL ∪ XRR; let X := XL ∪ XR
  have hXc : X.card = a11.card + a12.card + a21.card + a22.card + b11.card + b12.card + b21.card + b22.card := by
    rw [Finset.card_union_of_disjoint hdAB, Finset.card_union_of_disjoint hda, Finset.card_union_of_disjoint hdb,
        Finset.card_union_of_disjoint hda1, Finset.card_union_of_disjoint hda2,
        Finset.card_union_of_disjoint hdb1, Finset.card_union_of_disjoint hdb2]; omega
  by_cases h1 : X.card ≤ 1
  · have hlu_none : lookupFifteen a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card = none := by
      have hall : fifteenCapsList.all (fun e => decide (2 ≤ e.1.1 + e.1.2.1 + e.1.2.2.1 + e.1.2.2.2 +
          e.2.1.1 + e.2.1.2.1 + e.2.1.2.2.1 + e.2.1.2.2.2)) = true := by decide
      unfold lookupFifteen; dsimp only
      cases hfind : fifteenCapsList.find? (fun e =>
        e.1 == (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).1 &&
        e.2.1 == (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).2) with
      | none => rfl
      | some e =>
        exfalso
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have hge2 := decide_eq_true_eq.mp (List.all_eq_true.mp hall e hmem)
        have hks : (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).1.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).1.2.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).1.2.2.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).1.2.2.2 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).2.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).2.2.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).2.2.2.1 +
            (key15 a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card).2.2.2.2 = X.card := by
          unfold key15; dsimp only; split_ifs <;> dsimp only <;>
            have hL := key7_sum a11.card a12.card a21.card a22.card <;>
            have hR := key7_sum b11.card b12.card b21.card b22.card <;> omega
        rcases e with ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7, e8⟩, cap⟩
        dsimp only at hpred hge2
        have h1' := congrArg (fun t => t.1) hpred.1; have h2' := congrArg (fun t => t.2.1) hpred.1
        have h3' := congrArg (fun t => t.2.2.1) hpred.1; have h4' := congrArg (fun t => t.2.2.2) hpred.1
        have h5' := congrArg (fun t => t.1) hpred.2; have h6' := congrArg (fun t => t.2.1) hpred.2
        have h7' := congrArg (fun t => t.2.2.1) hpred.2; have h8' := congrArg (fun t => t.2.2.2) hpred.2
        dsimp only at h1' h2' h3' h4' h5' h6' h7' h8'; omega
    exact highrank_fifteen_cap_coord universal_coord_pair_cap universal_coord_seven_cap
      hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard (Or.inr hlu_none) p hp0 hp1
  · by_cases hgt8 : 8 < X.card
    · exact highrank_fifteen_cap_coord universal_coord_pair_cap universal_coord_seven_cap
        hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard
        (Or.inr (lookupFifteen_eq_none_of_gt8 (by omega))) p hp0 hp1
    · by_cases hd5 : 5 ≤ boolAffineRank X
      · exact highrank_fifteen_cap_coord universal_coord_pair_cap universal_coord_seven_cap
          hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard
          (Or.inl hd5) p hp0 hp1
      · have h2 : 2 ≤ XL.card + XR.card := by
          dsimp only [X, XL, XR, XLL, XLR, XRL, XRR] at h1 ⊢; rw [Finset.card_union_of_disjoint hdAB] at h1; omega
        have hd_pos : 1 ≤ boolAffineRank X := by
          by_contra h0
          have hr0 : boolAffineRank X = 0 := by omega
          have hle := card_le_two_pow_boolAffineRank X
          rw [hr0] at hle; norm_num at hle; omega
        obtain ⟨hLpos, hRpos⟩ := hsAB.1 h2
        obtain ⟨c0, val, hLc, hRc⟩ := hsAB.2 h2
        have hnc : ∃ x ∈ X, ∃ y ∈ X, x c0 ≠ y c0 := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hLpos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hRpos
          exact ⟨x, Finset.mem_union_left XR hx, y, Finset.mem_union_right XL hy,
            by rw [hLc x hx, hRc y hy]; cases val <;> simp⟩
        obtain ⟨o, φ, j, fl0, ho_ok, ⟨varDepth, varTree, idxs, htree, hstream⟩,
          hX_img, hrank0, hinj_φ, hcard_sub, _, hcoord0, haff_sp, hp_pull⟩ :=
          exists_lowrank_orbit_iso X rfl hd_pos (by omega) c0 hnc
        obtain ⟨p0, hp0_nn, hp0_sum, hnd_eq⟩ := hp_pull p hp0 hp1
        have hflt := filter_eq_of_coord_xor (X := X) (A := XL) (B := XR) rfl hLc hRc hcoord0
        rw [hX_img] at hflt
        have hXLX : XL ⊆ X := Finset.subset_union_left
        have hXRX : XR ⊆ X := Finset.subset_union_right
        have hLLX : XLL ⊆ X := Finset.subset_union_left.trans hXLX
        have hLRX : XLR ⊆ X := Finset.subset_union_right.trans hXLX
        have hRLX : XRL ⊆ X := Finset.subset_union_left.trans hXRX
        have hRRX : XRR ⊆ X := Finset.subset_union_right.trans hXRX
        have ha11X : a11 ⊆ X := Finset.subset_union_left.trans hLLX
        have ha12X : a12 ⊆ X := Finset.subset_union_right.trans hLLX
        have ha21X : a21 ⊆ X := Finset.subset_union_left.trans hLRX
        have ha22X : a22 ⊆ X := Finset.subset_union_right.trans hLRX
        have hb11X : b11 ⊆ X := Finset.subset_union_left.trans hRLX
        have hb12X : b12 ⊆ X := Finset.subset_union_right.trans hRLX
        have hb21X : b21 ⊆ X := Finset.subset_union_left.trans hRRX
        have hb22X : b22 ⊆ X := Finset.subset_union_right.trans hRRX
        have hdisj_img : ∀ {U V : Finset (Fin r → Bool)}, U ⊆ X → V ⊆ X → Disjoint U V →
            Disjoint (U.image φ) (V.image φ) := fun hU hV hd => by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨x2, hx2, hx12⟩ := Finset.mem_image.mp hz2
          have heq := hinj_φ (hV hx2) (hU hx1) hx12
          subst heq; exact Finset.disjoint_left.mp hd hx1 hx2
        have hda1' := hdisj_img ha11X ha12X hda1
        have hda2' := hdisj_img ha21X ha22X hda2
        have hda' : Disjoint (a11.image φ ∪ a12.image φ) (a21.image φ ∪ a22.image φ) := by
          rw [← Finset.image_union, ← Finset.image_union]; exact hdisj_img hLLX hLRX hda
        have hdb1' := hdisj_img hb11X hb12X hdb1
        have hdb2' := hdisj_img hb21X hb22X hdb2
        have hdb' : Disjoint (b11.image φ ∪ b12.image φ) (b21.image φ ∪ b22.image φ) := by
          rw [← Finset.image_union, ← Finset.image_union]; exact hdisj_img hRLX hRRX hdb
        have hspA' : IsAffineSplit (maskToFinset (boolAffineRank X) o.mask)
            (a11.image φ ∪ a12.image φ) (a21.image φ ∪ a22.image φ) := by
          rw [← Finset.image_union, ← Finset.image_union]; exact haff_sp hLLX hLRX (hsA.toAffineSplit X)
        have hspB' : IsAffineSplit (maskToFinset (boolAffineRank X) o.mask)
            (b11.image φ ∪ b12.image φ) (b21.image φ ∪ b22.image φ) := by
          rw [← Finset.image_union, ← Finset.image_union]; exact haff_sp hRLX hRRX (hsB.toAffineSplit X)
        have hspa1' := haff_sp ha11X ha12X (hsa1.toAffineSplit X)
        have hspa2' := haff_sp ha21X ha22X (hsa2.toAffineSplit X)
        have hspb1' := haff_sp hb11X hb12X (hsb1.toAffineSplit X)
        have hspb2' := haff_sp hb21X hb22X (hsb2.toAffineSplit X)
        have hcard8 : (maskToFinset (boolAffineRank X) o.mask).card ≤ 8 := by
          rw [← hX_img, hcard_sub X Subset.rfl]; omega
        have hU_pos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
        have hfb_all := cap15Fallback_bound_coord d4TableHyp_proved universal_coord_seven_cap
          hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard p hp0 hp1
        have hcongr : ∀ {S1 S2 : Finset (Fin (boolAffineRank X) → Bool)}
            (h1 : S1 ⊆ maskToFinset (boolAffineRank X) o.mask)
            (h2 : S2 ⊆ maskToFinset (boolAffineRank X) o.mask), S1 = S2 →
            nodeDeficit h1 p0 = nodeDeficit h2 p0 := fun _ _ heq => by subst heq; rfl
        have hndX := (hnd_eq Subset.rfl (hX_img ▸ Subset.rfl)).trans (hcongr _ Subset.rfl hX_img)
        have hndL := hnd_eq hXLX (hX_img ▸ Finset.image_subset_image hXLX)
        have hndR := hnd_eq hXRX (hX_img ▸ Finset.image_subset_image hXRX)
        have hndLL := hnd_eq hLLX (hX_img ▸ Finset.image_subset_image hLLX)
        have hndLR := hnd_eq hLRX (hX_img ▸ Finset.image_subset_image hLRX)
        have hndRL := hnd_eq hRLX (hX_img ▸ Finset.image_subset_image hRLX)
        have hndRR := hnd_eq hRRX (hX_img ▸ Finset.image_subset_image hRRX)
        have hnd1 := hnd_eq ha11X (hX_img ▸ Finset.image_subset_image ha11X)
        have hnd2 := hnd_eq ha12X (hX_img ▸ Finset.image_subset_image ha12X)
        have hnd3 := hnd_eq ha21X (hX_img ▸ Finset.image_subset_image ha21X)
        have hnd4 := hnd_eq ha22X (hX_img ▸ Finset.image_subset_image ha22X)
        have hnd5 := hnd_eq hb11X (hX_img ▸ Finset.image_subset_image hb11X)
        have hnd6 := hnd_eq hb12X (hX_img ▸ Finset.image_subset_image hb12X)
        have hnd7 := hnd_eq hb21X (hX_img ▸ Finset.image_subset_image hb21X)
        have hnd8 := hnd_eq hb22X (hX_img ▸ Finset.image_subset_image hb22X)
        have hc1 := hcard_sub a11 ha11X; have hc2 := hcard_sub a12 ha12X
        have hc3 := hcard_sub a21 ha21X; have hc4 := hcard_sub a22 ha22X
        have hc5 := hcard_sub b11 hb11X; have hc6 := hcard_sub b12 hb12X
        have hc7 := hcard_sub b21 hb21X; have hc8 := hcard_sub b22 hb22X
        have hXL_eq : XL.image φ = (a11.image φ ∪ a12.image φ) ∪ (a21.image φ ∪ a22.image φ) := by
          simp only [XL, XLL, XLR, Finset.image_union]
        have hXR_eq : XR.image φ = (b11.image φ ∪ b12.image φ) ∪ (b21.image φ ∪ b22.image φ) := by
          simp only [XR, XRL, XRR, Finset.image_union]
        cases hxv : xor val fl0
        · rw [hxv] at hflt; simp only [Bool.not_false] at hflt
          have hA_un : (b11.image φ ∪ b12.image φ) ∪ (b21.image φ ∪ b22.image φ) =
              (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = true) := hXR_eq.symm.trans hflt.2
          have hB_un : (a11.image φ ∪ a12.image φ) ∪ (a21.image φ ∪ a22.image φ) =
              (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = false) := hXL_eq.symm.trans hflt.1
          rcases orbit_fifteen_cap_of_stream htree o ho_ok hrank0 hstream hcard8 j
              hdb1' hdb2' hdb' hda1' hda2' hda' hA_un hB_un hspB' hspA' hspb1' hspb2' hspa1' hspa2'
              p0 hp0_nn hp0_sum with hfb_le | hvar
          · rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, cap15Fallback_swapAB, getFifteenCap_swapAB] at hfb_le
            exact hfb_all.trans (div_le_div_of_nonneg_right (by exact_mod_cast hfb_le) hU_pos.le)
          · dsimp only at hvar
            rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, getFifteenCap_swapAB] at hvar
            have eL := hcongr (hX_img ▸ Finset.image_subset_image hXLX) (hB_un ▸ Finset.filter_subset _ _) hXL_eq
            have eR := hcongr (hX_img ▸ Finset.image_subset_image hXRX) (hA_un ▸ Finset.filter_subset _ _) hXR_eq
            have eLL := hcongr (hX_img ▸ Finset.image_subset_image hLLX) (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eLR := hcongr (hX_img ▸ Finset.image_subset_image hLRX) (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eRL := hcongr (hX_img ▸ Finset.image_subset_image hRLX) (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eRR := hcongr (hX_img ▸ Finset.image_subset_image hRRX) (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have e1 := hcongr (hX_img ▸ Finset.image_subset_image ha11X) (Finset.subset_union_left.trans (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e2 := hcongr (hX_img ▸ Finset.image_subset_image ha12X) (Finset.subset_union_right.trans (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e3 := hcongr (hX_img ▸ Finset.image_subset_image ha21X) (Finset.subset_union_left.trans (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e4 := hcongr (hX_img ▸ Finset.image_subset_image ha22X) (Finset.subset_union_right.trans (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e5 := hcongr (hX_img ▸ Finset.image_subset_image hb11X) (Finset.subset_union_left.trans (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e6 := hcongr (hX_img ▸ Finset.image_subset_image hb12X) (Finset.subset_union_right.trans (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e7 := hcongr (hX_img ▸ Finset.image_subset_image hb21X) (Finset.subset_union_left.trans (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e8 := hcongr (hX_img ▸ Finset.image_subset_image hb22X) (Finset.subset_union_right.trans (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            linarith
        · rw [hxv] at hflt; simp only [Bool.not_true] at hflt
          have hA_un : (a11.image φ ∪ a12.image φ) ∪ (a21.image φ ∪ a22.image φ) =
              (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = true) := hXL_eq.symm.trans hflt.1
          have hB_un : (b11.image φ ∪ b12.image φ) ∪ (b21.image φ ∪ b22.image φ) =
              (maskToFinset (boolAffineRank X) o.mask).filter (fun z => z j = false) := hXR_eq.symm.trans hflt.2
          rcases orbit_fifteen_cap_of_stream htree o ho_ok hrank0 hstream hcard8 j
              hda1' hda2' hda' hdb1' hdb2' hdb' hA_un hB_un hspA' hspB' hspa1' hspa2' hspb1' hspb2'
              p0 hp0_nn hp0_sum with hfb_le | hvar
          · rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hfb_le
            exact hfb_all.trans (div_le_div_of_nonneg_right (by exact_mod_cast hfb_le) hU_pos.le)
          · dsimp only at hvar
            rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hvar
            have eL := hcongr (hX_img ▸ Finset.image_subset_image hXLX) (hA_un ▸ Finset.filter_subset _ _) hXL_eq
            have eR := hcongr (hX_img ▸ Finset.image_subset_image hXRX) (hB_un ▸ Finset.filter_subset _ _) hXR_eq
            have eLL := hcongr (hX_img ▸ Finset.image_subset_image hLLX) (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eLR := hcongr (hX_img ▸ Finset.image_subset_image hLRX) (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eRL := hcongr (hX_img ▸ Finset.image_subset_image hRLX) (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have eRR := hcongr (hX_img ▸ Finset.image_subset_image hRRX) (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _)) (Finset.image_union _ _)
            have e1 := hcongr (hX_img ▸ Finset.image_subset_image ha11X) (Finset.subset_union_left.trans (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e2 := hcongr (hX_img ▸ Finset.image_subset_image ha12X) (Finset.subset_union_right.trans (Finset.subset_union_left.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e3 := hcongr (hX_img ▸ Finset.image_subset_image ha21X) (Finset.subset_union_left.trans (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e4 := hcongr (hX_img ▸ Finset.image_subset_image ha22X) (Finset.subset_union_right.trans (Finset.subset_union_right.trans (hA_un ▸ Finset.filter_subset _ _))) rfl
            have e5 := hcongr (hX_img ▸ Finset.image_subset_image hb11X) (Finset.subset_union_left.trans (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e6 := hcongr (hX_img ▸ Finset.image_subset_image hb12X) (Finset.subset_union_right.trans (Finset.subset_union_left.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e7 := hcongr (hX_img ▸ Finset.image_subset_image hb21X) (Finset.subset_union_left.trans (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            have e8 := hcongr (hX_img ▸ Finset.image_subset_image hb22X) (Finset.subset_union_right.trans (Finset.subset_union_right.trans (hB_un ▸ Finset.filter_subset _ _))) rfl
            linarith

end EqualSumsRandomSets
