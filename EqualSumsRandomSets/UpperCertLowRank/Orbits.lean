import EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk0
import EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk1
import EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk2
import EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk3
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Complete `B_d` Hypercube Orbit Classification (`d = 1..4`) and Unconditional `D4TableHyp`

Proves:
1. `exists_fullOrbit1`, `exists_fullOrbit2`, `exists_fullOrbit3`, `exists_fullOrbit4`:
   Every full-rank subset `X ⊆ (Fin d → Bool)` (`boolAffineRank X = d`, `d ∈ {1, 2, 3, 4}`)
   equals `(maskToFinset d o.mask).image (hypercubeSymm σ flip)` for some certified
   `o ∈ fullOrbits_d` and `(σ, flip) ∈ B_d`.
2. `d4TableHyp_proved : D4TableHyp`: unconditionally discharges the rank-4 Boolean-affine-form
   table hypothesis used in `UpperCertTables` and `UpperCertHighRank`!
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

private lemma boolAffineRank_empty {d : ℕ} : boolAffineRank (∅ : Finset (Fin d → Bool)) = 0 := by
  unfold boolAffineRank affineDim
  rw [Finset.image_empty, Finset.coe_empty, vectorSpan_empty, finrank_bot]

/-! ## 1. `d = 1` and `d = 2` Full-Rank Orbit Classification -/

theorem exists_fullOrbit1 (X : Finset (Fin 1 → Bool)) (hr : boolAffineRank X = 1) :
    ∃ o ∈ fullOrbits1, ∃ (σ : Equiv.Perm (Fin 1)) (flip : Fin 1 → Bool),
      X = (maskToFinset 1 o.mask).image (hypercubeSymm σ flip) := by
  have hcard_ge : 2 ≤ X.card := by
    by_contra hlt
    have h1 : X.card ≤ 1 := by omega
    by_cases h0 : X.card = 0
    · rw [Finset.card_eq_zero.mp h0, boolAffineRank_empty] at hr; omega
    · have hne : X.Nonempty := Finset.card_pos.mp (by omega)
      have := boolAffineRank_le_card_sub_one hne; omega
  have hcard_le : X.card ≤ 2 := by
    calc X.card ≤ Fintype.card (Fin 1 → Bool) := Finset.card_le_univ X
      _ = 2 := by decide
  have hX_univ : X = Finset.univ := Finset.eq_univ_of_card X (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega)
  have hmask3 : maskToFinset 1 3 = Finset.univ := by decide
  refine ⟨fullOrbits1[0]'(by decide), List.getElem_mem (by decide), Equiv.refl _, fun _ => false, ?_⟩
  have hm : (fullOrbits1[0]'(by decide)).mask = 3 := rfl
  rw [hm, hmask3, hX_univ]
  ext x; simp [hypercubeSymm]

theorem exists_fullOrbit2 (X : Finset (Fin 2 → Bool)) (hr : boolAffineRank X = 2) :
    ∃ o ∈ fullOrbits2, ∃ (σ : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool),
      X = (maskToFinset 2 o.mask).image (hypercubeSymm σ flip) := by
  have hcard_ge : 3 ≤ X.card := by
    have hne : X.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, boolAffineRank_empty] at hr; omega
    have := boolAffineRank_le_card_sub_one hne; omega
  have hcard_le : X.card ≤ 4 := by
    calc X.card ≤ Fintype.card (Fin 2 → Bool) := Finset.card_le_univ X
      _ = 4 := by decide
  by_cases h4 : X.card = 4
  · have hX_univ : X = Finset.univ := Finset.eq_univ_of_card X (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega)
    have hmask15 : maskToFinset 2 15 = Finset.univ := by decide
    have hmem15 : ∃ o ∈ fullOrbits2, o.mask = 15 := by decide
    obtain ⟨o, ho, hm⟩ := hmem15
    refine ⟨o, ho, Equiv.refl _, fun _ => false, ?_⟩
    rw [hm, hmask15, hX_univ]; ext x; simp [hypercubeSymm]
  · have h3 : X.card = 3 := by omega
    have hcomp : (Finset.univ \ X).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
      have : Fintype.card (Fin 2 → Bool) = 4 := by decide
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcomp
    have hx0_notin : x0 ∉ X := by
      have : x0 ∈ Finset.univ \ X := by rw [hx0]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hX_eq : X = Finset.univ.erase x0 := by
      ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hy heq; exact hx0_notin (heq ▸ hy)
      · intro hne; by_contra hy
        have : y ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
        rw [hx0, Finset.mem_singleton] at this; exact hne this
    have hmem7 : ∃ o ∈ fullOrbits2, o.mask = 7 := by decide
    obtain ⟨o, ho, hm⟩ := hmem7
    let flip : Fin 2 → Bool := fun j => !(x0 j)
    refine ⟨o, ho, Equiv.refl _, flip, ?_⟩
    have hmask7 : maskToFinset 2 7 = Finset.univ.erase (fun _ : Fin 2 => true) := by decide
    rw [hm, hmask7, hX_eq]
    ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · intro hne
      refine ⟨hypercubeSymm (Equiv.refl _) flip y, ?_, ?_⟩
      · intro heq; apply hne; funext j
        have := congrFun heq j
        simp only [hypercubeSymm, Equiv.refl_symm, Equiv.coe_refl, id_eq, flip] at this
        cases hyj : y j <;> cases hx0j : x0 j <;> simp_all
      · funext j; simp [hypercubeSymm]
    · rintro ⟨z, hz, rfl⟩ heq
      apply hz; funext j
      have := congrFun heq j
      simp only [hypercubeSymm, Equiv.refl_symm, Equiv.coe_refl, id_eq, flip] at this
      cases hzj : z j <;> cases hx0j : x0 j <;> simp_all

/-! ## 2. `d = 3` Full-Rank Orbit Classification -/

def perm3Tuple : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 1)
  | 2 => (1, 0, 2)
  | 3 => (1, 2, 0)
  | 4 => (2, 0, 1)
  | 5 => (2, 1, 0)
  | _ => (0, 1, 2)

def invPerm3Tuple : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 1)
  | 2 => (1, 0, 2)
  | 3 => (2, 0, 1)
  | 4 => (1, 2, 0)
  | 5 => (2, 1, 0)
  | _ => (0, 1, 2)

def perm3Fn (pIdx : ℕ) (j : Fin 3) : Fin 3 :=
  let (p0, p1, p2) := perm3Tuple pIdx
  match j with
  | ⟨0, _⟩ => ⟨p0 % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨p1 % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨p2 % 3, Nat.mod_lt _ (by decide)⟩

def perm3InvFn (pIdx : ℕ) (j : Fin 3) : Fin 3 :=
  let (p0, p1, p2) := invPerm3Tuple pIdx
  match j with
  | ⟨0, _⟩ => ⟨p0 % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨p1 % 3, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨p2 % 3, Nat.mod_lt _ (by decide)⟩

theorem perm3_bijective_ok :
    (List.range 6).all (fun pIdx =>
      (List.finRange 3).all (fun j =>
        perm3Fn pIdx (perm3InvFn pIdx j) == j && perm3InvFn pIdx (perm3Fn pIdx j) == j)) = true := by decide

def perm3Equiv (pIdx : ℕ) (hp : pIdx < 6) : Equiv.Perm (Fin 3) where
  toFun := perm3Fn pIdx
  invFun := perm3InvFn pIdx
  left_inv j := by
    have h1 := List.all_eq_true.mp perm3_bijective_ok pIdx (List.mem_range.mpr hp)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2
  right_inv j := by
    have h1 := List.all_eq_true.mp perm3_bijective_ok pIdx (List.mem_range.mpr hp)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1

def flip3 (tr : ℕ) : Fin 3 → Bool := fun j => decide ((tr / 2 ^ j.1) % 2 = 1)

def wits3 : Array (ℕ × ℕ × ℕ) := #[
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (15,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (23,0,0),
  (0,0,0), (0,0,0), (0,0,0), (27,0,0), (0,0,0), (27,2,0), (30,0,0), (31,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (27,0,1),
  (0,0,0), (0,0,0), (0,0,0), (23,0,1), (0,0,0), (30,0,1), (27,2,1), (31,0,1),
  (0,0,0), (0,0,0), (0,0,0), (15,1,0), (0,0,0), (27,3,0), (30,1,0), (31,1,0),
  (0,0,0), (30,1,1), (27,3,1), (31,1,1), (60,0,0), (61,0,0), (61,0,1), (63,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (27,2,2),
  (0,0,0), (0,0,0), (0,0,0), (30,0,2), (0,0,0), (23,0,2), (27,0,2), (31,0,2),
  (0,0,0), (0,0,0), (0,0,0), (27,3,4), (0,0,0), (15,4,0), (30,4,0), (31,4,0),
  (0,0,0), (30,4,2), (60,2,0), (61,2,0), (27,3,6), (31,4,2), (61,2,2), (63,2,0),
  (0,0,0), (0,0,0), (0,0,0), (30,1,4), (0,0,0), (30,4,4), (60,3,0), (61,3,0),
  (0,0,0), (105,0,0), (30,4,7), (107,0,0), (30,1,7), (107,0,3), (61,3,3), (111,0,0),
  (0,0,0), (23,0,4), (27,0,5), (31,1,4), (27,2,6), (31,4,4), (61,3,4), (63,3,0),
  (30,0,7), (107,0,5), (61,2,5), (111,1,0), (61,0,6), (111,4,0), (126,0,0), (127,0,0),
  (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (30,0,3),
  (0,0,0), (0,0,0), (0,0,0), (27,2,3), (0,0,0), (27,0,3), (23,0,3), (31,0,3),
  (0,0,0), (0,0,0), (0,0,0), (30,1,5), (0,0,0), (30,4,6), (105,0,1), (107,0,1),
  (0,0,0), (60,3,1), (30,4,5), (61,3,1), (30,1,6), (61,3,2), (107,0,2), (111,0,1),
  (0,0,0), (0,0,0), (0,0,0), (27,3,5), (0,0,0), (60,2,1), (30,4,3), (61,2,1),
  (0,0,0), (30,4,1), (15,4,1), (31,4,1), (27,3,7), (61,2,3), (31,4,3), (63,2,1),
  (0,0,0), (27,0,4), (23,0,5), (31,1,5), (30,0,6), (61,2,4), (107,0,4), (111,1,1),
  (27,2,7), (61,3,5), (31,4,5), (63,3,1), (61,0,7), (126,0,1), (111,4,1), (127,0,1),
  (0,0,0), (0,0,0), (0,0,0), (60,0,2), (0,0,0), (27,3,2), (30,1,3), (61,0,2),
  (0,0,0), (30,1,2), (27,3,3), (61,0,3), (15,1,2), (31,1,2), (31,1,3), (63,0,2),
  (0,0,0), (27,2,4), (30,0,5), (61,0,4), (23,0,6), (31,4,6), (107,0,7), (111,4,2),
  (27,0,7), (61,3,6), (61,2,7), (126,0,2), (31,1,6), (63,3,2), (111,1,2), (127,0,2),
  (0,0,0), (30,0,4), (27,2,5), (61,0,5), (27,0,6), (61,2,6), (61,3,7), (126,0,3),
  (23,0,7), (107,0,6), (31,4,7), (111,4,3), (31,1,7), (111,1,3), (63,3,3), (127,0,3),
  (15,0,4), (31,0,4), (31,0,5), (63,0,4), (31,0,6), (63,2,4), (111,0,4), (127,0,4),
  (31,0,7), (111,0,5), (63,2,5), (127,0,5), (63,0,6), (127,0,6), (127,0,7), (255,0,0)
]

def checkOrbits3 : Bool :=
  (List.range 256).all fun m =>
    if (maskToPoints 3 m).length < 4 then true
    else
      let (rep, pIdx, tr) := wits3.getD m (0, 0, 0)
      (fullOrbits3.any (fun o => o.mask == rep) || degenOrbits3.any (fun o => o.mask == rep)) &&
      decide (pIdx < 6) && decide (tr < 8) &&
      (if h : pIdx < 6 then applySymmMask (perm3Equiv pIdx h).symm (flip3 tr) rep == m else false)

set_option maxRecDepth 2048 in
theorem checkOrbits3_ok : checkOrbits3 = true := by decide

theorem exists_fullOrbit3 (X : Finset (Fin 3 → Bool)) (hr : boolAffineRank X = 3) :
    ∃ o ∈ fullOrbits3, ∃ (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool),
      X = (maskToFinset 3 o.mask).image (hypercubeSymm σ flip) := by
  set m := finsetToMask X
  have hm_lt : m < 2 ^ (2 ^ 3) := finsetToMask_lt X
  have hm_fin : maskToFinset 3 m = X := maskToFinset_finsetToMask X
  have hcard_ge : 4 ≤ X.card := by
    have hne : X.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, boolAffineRank_empty] at hr; omega
    have := boolAffineRank_le_card_sub_one hne; omega
  have hlen : 4 ≤ (maskToPoints 3 m).length := by
    rw [← card_maskToFinset_eq_length, hm_fin]; exact hcard_ge
  have hchk := List.all_eq_true.mp checkOrbits3_ok m (List.mem_range.mpr (by omega))
  rw [if_neg (by omega : ¬ (maskToPoints 3 m).length < 4)] at hchk
  rcases hw : wits3.getD m (0, 0, 0) with ⟨rep, pIdx, tr⟩
  rw [hw] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hmem, hp⟩, htr⟩, hsym⟩ := hchk
  rw [dif_pos hp, beq_iff_eq] at hsym
  have hX_eq : X = (maskToFinset 3 rep).image (hypercubeSymm (perm3Equiv pIdx hp).symm (flip3 tr)) := by
    rw [← maskToFinset_applySymmMask, hsym, hm_fin]
  rcases hmem with hf | hd
  · obtain ⟨o, ho, heq⟩ := List.any_eq_true.mp hf
    exact ⟨o, ho, (perm3Equiv pIdx hp).symm, flip3 tr, by rw [beq_iff_eq.mp heq]; exact hX_eq⟩
  · exfalso
    obtain ⟨o, ho, heq⟩ := List.any_eq_true.mp hd
    have hnorm := List.all_eq_true.mp checkDegen3_ok o ho
    have hlt := boolAffineRank_lt_of_checkNormal hnorm
    rw [beq_iff_eq.mp heq] at hlt
    rw [hX_eq, hypercubeSymm_boolAffineRank] at hr; omega

/-! ## 3. `d = 4` Permutation Equivalence & `applySymm4` Soundness -/

def invPerm4Tuple : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 1, 3, 2)
  | 2 => (0, 2, 1, 3)
  | 3 => (0, 3, 1, 2)
  | 4 => (0, 2, 3, 1)
  | 5 => (0, 3, 2, 1)
  | 6 => (1, 0, 2, 3)
  | 7 => (1, 0, 3, 2)
  | 8 => (2, 0, 1, 3)
  | 9 => (3, 0, 1, 2)
  | 10 => (2, 0, 3, 1)
  | 11 => (3, 0, 2, 1)
  | 12 => (1, 2, 0, 3)
  | 13 => (1, 3, 0, 2)
  | 14 => (2, 1, 0, 3)
  | 15 => (3, 1, 0, 2)
  | 16 => (2, 3, 0, 1)
  | 17 => (3, 2, 0, 1)
  | 18 => (1, 2, 3, 0)
  | 19 => (1, 3, 2, 0)
  | 20 => (2, 1, 3, 0)
  | 21 => (3, 1, 2, 0)
  | 22 => (2, 3, 1, 0)
  | 23 => (3, 2, 1, 0)
  | _ => (0, 1, 2, 3)

def perm4Fn (pIdx : ℕ) (j : Fin 4) : Fin 4 :=
  let (p0, p1, p2, p3) := perm4Tuple pIdx
  match j with
  | ⟨0, _⟩ => ⟨p0 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨p1 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨p2 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨3, _⟩ => ⟨p3 % 4, Nat.mod_lt _ (by decide)⟩

def perm4InvFn (pIdx : ℕ) (j : Fin 4) : Fin 4 :=
  let (p0, p1, p2, p3) := invPerm4Tuple pIdx
  match j with
  | ⟨0, _⟩ => ⟨p0 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨1, _⟩ => ⟨p1 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨2, _⟩ => ⟨p2 % 4, Nat.mod_lt _ (by decide)⟩
  | ⟨3, _⟩ => ⟨p3 % 4, Nat.mod_lt _ (by decide)⟩

theorem perm4_bijective_ok :
    (List.range 24).all (fun pIdx =>
      (List.finRange 4).all (fun j =>
        perm4Fn pIdx (perm4InvFn pIdx j) == j && perm4InvFn pIdx (perm4Fn pIdx j) == j)) = true := by decide

def perm4Equiv (pIdx : ℕ) (hp : pIdx < 24) : Equiv.Perm (Fin 4) where
  toFun := perm4Fn pIdx
  invFun := perm4InvFn pIdx
  left_inv j := by
    have h1 := List.all_eq_true.mp perm4_bijective_ok pIdx (List.mem_range.mpr hp)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2
  right_inv j := by
    have h1 := List.all_eq_true.mp perm4_bijective_ok pIdx (List.mem_range.mpr hp)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1

def flip4 (tr : ℕ) : Fin 4 → Bool := fun j => decide ((tr / 2 ^ j.1) % 2 = 1)

private def symV4Nat (pIdx tr v : ℕ) : ℕ :=
  let (p0, p1, p2, p3) := perm4Tuple pIdx
  let b0 := (bit4 v p0 + tr % 2) % 2
  let b1 := (bit4 v p1 + (tr / 2) % 2) % 2
  let b2 := (bit4 v p2 + (tr / 4) % 2) % 2
  let b3 := (bit4 v p3 + tr / 8) % 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

private theorem symV4Nat_eq_pointToNat_ok :
    (List.range 24).all (fun pIdx =>
      if h : pIdx < 24 then
        (List.range 16).all (fun tr =>
          (List.range 16).all (fun v =>
            pow2_16 (symV4Nat pIdx tr v) ==
              2 ^ pointToNat (hypercubeSymm (perm4Equiv pIdx h).symm (flip4 tr) (finToPoint v))))
      else true) = true := by decide

private lemma applySymm4Loop_eq (pIdx tr : ℕ) (_hp : pIdx < 24) (_htr : tr < 16) :
    ∀ (k v m acc : ℕ), v + k = 16 → m < 2 ^ k →
      applySymm4Loop (perm4Tuple pIdx).1 (perm4Tuple pIdx).2.1 (perm4Tuple pIdx).2.2.1 (perm4Tuple pIdx).2.2.2
        (tr % 2) ((tr / 2) % 2) ((tr / 4) % 2) (tr / 8) k v m acc =
      acc + ∑ i ∈ Finset.range k,
        if (m / 2 ^ i) % 2 = 1 then pow2_16 (symV4Nat pIdx tr (v + i)) else 0 := by
  intro k
  induction k with
  | zero => intro v m acc _ _; simp [applySymm4Loop]
  | succ k ih =>
    intro v m acc hvk hm
    unfold applySymm4Loop
    by_cases hm0 : m = 0
    · rw [if_pos (beq_iff_eq.mpr hm0)]; subst hm0; simp
    · rw [if_neg (by simp [beq_false_of_ne hm0])]
      have hm_div : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
      let p0 := (perm4Tuple pIdx).1
      let p1 := (perm4Tuple pIdx).2.1
      let p2 := (perm4Tuple pIdx).2.2.1
      let p3 := (perm4Tuple pIdx).2.2.2
      let acc' := if (m % 2 == 1) = true then
        acc + pow2_16 ((bit4 v p0 + tr % 2) % 2 + 2 * ((bit4 v p1 + tr / 2 % 2) % 2) +
          4 * ((bit4 v p2 + tr / 4 % 2) % 2) + 8 * ((bit4 v p3 + tr / 8) % 2))
        else acc
      have hrec := ih (v + 1) (m / 2) acc' (by omega) hm_div
      change applySymm4Loop p0 p1 p2 p3 (tr % 2) (tr / 2 % 2) (tr / 4 % 2) (tr / 8) k (v + 1) (m / 2) acc' = _
      rw [hrec]
      rw [Finset.sum_range_succ']
      have hshift : ∀ i, (m / 2 / 2 ^ i) = m / 2 ^ (i + 1) := fun i => by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hsum_eq : (∑ i ∈ Finset.range k, if (m / 2 / 2 ^ i) % 2 = 1 then pow2_16 (symV4Nat pIdx tr (v + 1 + i)) else 0) =
          ∑ i ∈ Finset.range k, if (m / 2 ^ (i + 1)) % 2 = 1 then pow2_16 (symV4Nat pIdx tr (v + (i + 1))) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hshift, show v + 1 + i = v + (i + 1) by omega]
      rw [hsum_eq]
      have h0 : (m / 2 ^ 0) % 2 = m % 2 := by simp
      rw [h0, add_zero]
      by_cases hmod : m % 2 = 1
      · have hb : (m % 2 == 1) = true := beq_iff_eq.mpr hmod
        dsimp only [acc']; rw [if_pos hb, if_pos hmod]
        have hsym_eq : (bit4 v p0 + tr % 2) % 2 + 2 * ((bit4 v p1 + (tr / 2) % 2) % 2) +
            4 * ((bit4 v p2 + (tr / 4) % 2) % 2) + 8 * ((bit4 v p3 + tr / 8) % 2) =
            symV4Nat pIdx tr v := by
          unfold symV4Nat; rfl
        rw [hsym_eq]; omega
      · have hb : (m % 2 == 1) = false := beq_false_of_ne hmod
        dsimp only [acc']; rw [if_neg (by simp [hb]), if_neg hmod]; omega

lemma applySymm4_eq_applySymmMask {pIdx tr mask : ℕ} (hp : pIdx < 24) (htr : tr < 16) (hm : mask < 65536) :
    applySymm4 pIdx tr mask = applySymmMask (perm4Equiv pIdx hp).symm (flip4 tr) mask := by
  unfold applySymm4
  have hloop := applySymm4Loop_eq pIdx tr hp htr 16 0 mask 0 rfl (by simpa using hm)
  rcases hpt : perm4Tuple pIdx with ⟨p0, p1, p2, p3⟩
  rw [hpt] at hloop; dsimp only at hloop ⊢
  rw [hloop, zero_add]
  unfold applySymmMask maskToPoints
  have hfold : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ), l.foldl (fun a x => a + f x) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [List.foldl, ih, Nat.add_assoc]
  rw [hfold, zero_add]
  have hfilt : ∀ (n : ℕ) (P : ℕ → Bool) (f : ℕ → ℕ),
      (((List.range n).filter P).map f).sum = ∑ i ∈ Finset.range n, if P i = true then f i else 0 := by
    intro n P f; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp only [List.filter_cons, List.filter_nil]
      cases P n <;> simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv16 : v < 16 := Finset.mem_range.mp hv
  have hsh : (mask >>> v) = mask / 2 ^ v := Nat.shiftRight_eq_div_pow mask v
  rw [hsh]
  have h1 := List.all_eq_true.mp symV4Nat_eq_pointToNat_ok pIdx (List.mem_range.mpr hp)
  rw [dif_pos hp] at h1
  have h2 := List.all_eq_true.mp h1 tr (List.mem_range.mpr htr)
  have h3 := List.all_eq_true.mp h2 v (List.mem_range.mpr hv16)
  rw [beq_iff_eq] at h3
  by_cases hb : (mask / 2 ^ v) % 2 = 1
  · rw [if_pos hb, if_pos (beq_iff_eq.mpr hb), zero_add, h3]
  · rw [if_neg hb, if_neg (by simp [beq_false_of_ne hb])]

/-! ## 4. Soundness of `sweepNorm4` and `B_4` Normalization -/

private def bitSum (rem delta : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range rem, if (delta / 2 ^ v) % 2 = 1 then w v else 0

private lemma bitSum_le_rem (rem delta : ℕ) (w : ℕ → ℕ) (hw : ∀ v, w v ≤ 1) :
    bitSum rem delta w ≤ rem := by
  calc bitSum rem delta w ≤ ∑ _v ∈ Finset.range rem, 1 := by
        apply Finset.sum_le_sum; intro v _; split_ifs; exact hw v; exact Nat.zero_le 1
    _ = rem := by simp

private lemma sweepNorm4_sound :
    ∀ (rem m pop c0 c1 c2 c3 : ℕ) (wits : List (ℕ × ℕ × ℕ)),
      rem ≤ 16 → pop + rem ≤ 16 →
      (sweepNorm4 rem m pop c0 c1 c2 c3 wits).isSome = true →
      ∀ (delta : ℕ), delta < 2 ^ rem →
        let dp := bitSum rem delta (fun _ => 1)
        let dc0 := bitSum rem delta (fun v => v % 2)
        let dc1 := bitSum rem delta (fun v => (v / 2) % 2)
        let dc2 := bitSum rem delta (fun v => (v / 4) % 2)
        let dc3 := bitSum rem delta (fun v => v / 8)
        5 ≤ pop + dp → 1 ≤ c0 + dc0 → c0 + dc0 ≤ c1 + dc1 →
        c1 + dc1 ≤ c2 + dc2 → c2 + dc2 ≤ c3 + dc3 → 2 * (c3 + dc3) ≤ pop + dp →
        ∃ repIdx pIdx tr,
          (BTree.getMSB 9 rep4Tree repIdx).1 ≠ 0 ∧ pIdx < 24 ∧ tr < 16 ∧
          applySymm4 pIdx tr (BTree.getMSB 9 rep4Tree repIdx).1 = m + delta := by
  intro rem
  induction rem with
  | zero =>
    intro m pop c0 c1 c2 c3 wits _ _ hsome delta hdelta dp dc0 dc1 dc2 dc3 h5 h1 hc01 hc12 hc23 h2c3
    have hd0 : delta = 0 := by simpa using hdelta
    subst hd0
    have hdp : dp = 0 := by simp [dp, bitSum]
    have hdc0 : dc0 = 0 := by simp [dc0, bitSum]
    have hdc1 : dc1 = 0 := by simp [dc1, bitSum]
    have hdc2 : dc2 = 0 := by simp [dc2, bitSum]
    have hdc3 : dc3 = 0 := by simp [dc3, bitSum]
    have hdp' : bitSum 0 0 (fun _ => 1) = 0 := hdp
    have hdc0' : bitSum 0 0 (fun v => v % 2) = 0 := hdc0
    have hdc1' : bitSum 0 0 (fun v => (v / 2) % 2) = 0 := hdc1
    have hdc2' : bitSum 0 0 (fun v => (v / 4) % 2) = 0 := hdc2
    have hdc3' : bitSum 0 0 (fun v => v / 8) = 0 := hdc3
    dsimp only [dp, dc0, dc1, dc2, dc3] at h5 h1 hc01 hc12 hc23 h2c3
    rw [hdp'] at h5 h2c3
    rw [hdc0'] at h1 hc01
    rw [hdc1'] at hc01 hc12
    rw [hdc2'] at hc12 hc23
    rw [hdc3'] at hc23 h2c3
    simp only [add_zero] at h5 h1 hc01 hc12 hc23 h2c3
    unfold sweepNorm4 at hsome
    have hcond : (decide (5 ≤ pop) && decide (1 ≤ c0) && decide (c0 ≤ c1) &&
        decide (c1 ≤ c2) && decide (c2 ≤ c3) && decide (2 * c3 ≤ pop)) = true := by
      simp [h5, h1, hc01, hc12, hc23, h2c3]
    rw [if_pos hcond] at hsome
    cases wits with
    | nil => simp at hsome
    | cons hd rest =>
      rcases hd with ⟨repIdx, pIdx, tr⟩
      dsimp only at hsome
      split_ifs at hsome with hok
      · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hok
        exact ⟨repIdx, pIdx, tr, hok.1.1.1, hok.1.1.2, hok.1.2, by simpa using hok.2⟩
      · simp at hsome
  | succ rem ih =>
    intro m pop c0 c1 c2 c3 wits hrem16 hpop16 hsome delta hdelta dp dc0 dc1 dc2 dc3 h5 h1 hc01 hc12 hc23 h2c3
    have hdp_le : dp ≤ rem + 1 := bitSum_le_rem _ _ _ (fun _ => le_rfl)
    have hdc1_le : dc1 ≤ rem + 1 := bitSum_le_rem _ _ _ (fun v => by omega)
    have hdc2_le : dc2 ≤ rem + 1 := bitSum_le_rem _ _ _ (fun v => by omega)
    have hdc3_le' : dc3 ≤ rem + 1 := by
      calc dc3 = ∑ v ∈ Finset.range (rem + 1), if (delta / 2 ^ v) % 2 = 1 then v / 8 else 0 := rfl
        _ ≤ ∑ _v ∈ Finset.range (rem + 1), 1 := by
            apply Finset.sum_le_sum; intro v hv
            have hv16 : v < 16 := by have := Finset.mem_range.mp hv; omega
            split_ifs <;> omega
        _ = rem + 1 := by simp
    have hnot_prune : ¬ ((decide (pop + rem + 1 < 5) || decide (2 * c3 > 16) ||
        decide (2 * c3 > pop + rem + 1) || decide (c0 > c1 + rem + 1) ||
        decide (c1 > c2 + rem + 1) || decide (c2 > c3 + rem + 1)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    unfold sweepNorm4 at hsome
    rw [if_neg hnot_prune] at hsome
    cases hleft : sweepNorm4 rem m pop c0 c1 c2 c3 wits with
    | none => rw [hleft] at hsome; simp at hsome
    | some wits1 =>
      rw [hleft] at hsome
      have hpow16 : pow2_16 rem = 2 ^ rem := by
        have hlt16 : rem < 16 := by omega
        interval_cases rem <;> decide
      by_cases hbit : delta < 2 ^ rem
      · -- High bit `rem` of `delta` is 0!
        have hzero : (delta / 2 ^ rem) % 2 = 0 := by rw [Nat.div_eq_of_lt hbit]
        have hbitSum_lo : ∀ w : ℕ → ℕ, bitSum (rem + 1) delta w = bitSum rem delta w := fun w => by
          unfold bitSum; rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
        dsimp only [dp, dc0, dc1, dc2, dc3] at h5 h1 hc01 hc12 hc23 h2c3
        rw [hbitSum_lo (fun _ => 1)] at h5 h2c3
        rw [hbitSum_lo (fun v => v % 2)] at h1 hc01
        rw [hbitSum_lo (fun v => (v / 2) % 2)] at hc01 hc12
        rw [hbitSum_lo (fun v => (v / 4) % 2)] at hc12 hc23
        rw [hbitSum_lo (fun v => v / 8)] at hc23 h2c3
        exact ih m pop c0 c1 c2 c3 wits (by omega) (by omega) (by rw [hleft]; rfl) delta hbit h5 h1 hc01 hc12 hc23 h2c3
      · -- High bit `rem` of `delta` is 1!
        set delta' := delta - 2 ^ rem
        have hdelta'_lt : delta' < 2 ^ rem := by rw [pow_succ] at hdelta; omega
        have hdelta_eq : delta = 2 ^ rem + delta' := by omega
        have hone : (delta / 2 ^ rem) % 2 = 1 := by
          have hdiv1 : delta / 2 ^ rem = 1 := Nat.div_eq_of_lt_le (by omega)
            (by rw [show (1 + 1) * 2 ^ rem = 2 ^ (rem + 1) by rw [pow_succ]; ring]; exact hdelta)
          rw [hdiv1]
        have hlow_bit : ∀ v < rem, (delta / 2 ^ v) % 2 = (delta' / 2 ^ v) % 2 := fun v hv => by
          rw [hdelta_eq]
          have hdiv : 2 ^ rem = 2 ^ v * 2 ^ (rem - v) := by rw [← pow_add, Nat.add_sub_cancel' hv.le]
          rw [hdiv, Nat.mul_add_div (Nat.pow_pos (by norm_num : 0 < 2))]
          have heven : 2 ∣ 2 ^ (rem - v) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := heven; rw [hq]; omega
        have hbitSum_hi : ∀ w : ℕ → ℕ, bitSum (rem + 1) delta w = w rem + bitSum rem delta' w := fun w => by
          unfold bitSum
          rw [Finset.sum_range_succ, if_pos hone, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun v hv => by rw [hlow_bit v (Finset.mem_range.mp hv)]
        have hdp_eq := hbitSum_hi (fun _ => 1)
        have hdc0_eq := hbitSum_hi (fun v => v % 2)
        have hdc1_eq := hbitSum_hi (fun v => (v / 2) % 2)
        have hdc2_eq := hbitSum_hi (fun v => (v / 4) % 2)
        have hdc3_eq := hbitSum_hi (fun v => v / 8)
        dsimp only [dp, dc0, dc1, dc2, dc3] at h5 h1 hc01 hc12 hc23 h2c3
        rw [hdp_eq] at h5 h2c3; rw [hdc0_eq] at h1 hc01
        rw [hdc1_eq] at hc01 hc12; rw [hdc2_eq] at hc12 hc23; rw [hdc3_eq] at hc23 h2c3
        have hres := ih (m + pow2_16 rem) (pop + 1)
          (c0 + rem % 2) (c1 + (rem / 2) % 2) (c2 + (rem / 4) % 2) (c3 + rem / 8)
          wits1 (by omega) (by omega) hsome delta' hdelta'_lt
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨repIdx, pIdx, tr, hrep, hp, htr, heq⟩ := hres
        exact ⟨repIdx, pIdx, tr, hrep, hp, htr, by rw [heq, hpow16]; omega⟩

private lemma exists_rep4_of_normalized {m : ℕ} (hm : m < 65536)
    (h5 : 5 ≤ bitSum 16 m (fun _ => 1))
    (h1 : 1 ≤ bitSum 16 m (fun v => v % 2))
    (hc01 : bitSum 16 m (fun v => v % 2) ≤ bitSum 16 m (fun v => (v / 2) % 2))
    (hc12 : bitSum 16 m (fun v => (v / 2) % 2) ≤ bitSum 16 m (fun v => (v / 4) % 2))
    (hc23 : bitSum 16 m (fun v => (v / 4) % 2) ≤ bitSum 16 m (fun v => v / 8))
    (h2c3 : 2 * bitSum 16 m (fun v => v / 8) ≤ bitSum 16 m (fun _ => 1)) :
    ∃ repIdx pIdx tr,
      (BTree.getMSB 9 rep4Tree repIdx).1 ≠ 0 ∧ pIdx < 24 ∧ tr < 16 ∧
      applySymm4 pIdx tr (BTree.getMSB 9 rep4Tree repIdx).1 = m := by
  set lo := m % 16384
  have hlo_lt : lo < 2 ^ 14 := by dsimp only [lo]; omega
  set hi := m / 16384
  have hhi_lt : hi < 4 := by dsimp only [hi]; omega
  have hm_split : m = hi * 16384 + lo := by dsimp only [hi, lo]; omega
  have hlow_eq : ∀ v < 14, (m / 2 ^ v) % 2 = (lo / 2 ^ v) % 2 := fun v hv => by
    rw [hm_split]
    have hdiv : 16384 = 2 ^ v * 2 ^ (14 - v) := by
      have : 2 ^ 14 = 16384 := by decide
      rw [← this, ← pow_add, Nat.add_sub_cancel' hv.le]
    rw [show hi * 16384 = 2 ^ v * (hi * 2 ^ (14 - v)) by rw [hdiv]; ring]
    rw [Nat.mul_add_div (Nat.pow_pos (by norm_num))]
    have heven : 2 ∣ hi * 2 ^ (14 - v) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) hi
    obtain ⟨q, hq⟩ := heven; rw [hq]; omega
  have hbit14 : (m / 2 ^ 14) % 2 = hi % 2 := by
    dsimp only [hi]; have : (2 ^ 14 : ℕ) = 16384 := by decide
    rw [this]
  have hbit15 : (m / 2 ^ 15) % 2 = hi / 2 := by
    dsimp only [hi]; have : (2 ^ 15 : ℕ) = 16384 * 2 := by decide
    rw [this, ← Nat.div_div_eq_div_mul]; omega
  have hsum16 : ∀ w : ℕ → ℕ, bitSum 16 m w =
      (if hi % 2 = 1 then w 14 else 0) + (if hi / 2 = 1 then w 15 else 0) + bitSum 14 lo w := fun w => by
    unfold bitSum
    rw [show (16 : ℕ) = 14 + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, hbit15, hbit14]
    rw [show (14 + 1 : ℕ) = 15 by rfl]
    have h14 : (∑ v ∈ Finset.range 14, if (m / 2 ^ v) % 2 = 1 then w v else 0) =
        ∑ v ∈ Finset.range 14, if (lo / 2 ^ v) % 2 = 1 then w v else 0 :=
      Finset.sum_congr rfl fun v hv => by rw [hlow_eq v (Finset.mem_range.mp hv)]
    rw [h14]; omega
  rw [hsum16 (fun _ => 1)] at h5 h2c3
  rw [hsum16 (fun v => v % 2)] at h1 hc01
  rw [hsum16 (fun v => (v / 2) % 2)] at hc01 hc12
  rw [hsum16 (fun v => (v / 4) % 2)] at hc12 hc23
  rw [hsum16 (fun v => v / 8)] at hc23 h2c3
  interval_cases hi <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.zero_ne_one, ↓reduceIte] at h5 h1 hc01 hc12 hc23 h2c3
  · simpa [hm_split] using sweepNorm4_sound 14 0 0 0 0 0 0 wits4_0 (by omega) (by omega) sweepNorm4_chunk0_ok lo hlo_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [hm_split] using sweepNorm4_sound 14 16384 1 0 1 1 1 wits4_1 (by omega) (by omega) sweepNorm4_chunk1_ok lo hlo_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [hm_split] using sweepNorm4_sound 14 32768 1 1 1 1 1 wits4_2 (by omega) (by omega) sweepNorm4_chunk2_ok lo hlo_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simpa [hm_split] using sweepNorm4_sound 14 49152 2 1 2 2 2 wits4_3 (by omega) (by omega) sweepNorm4_chunk3_ok lo hlo_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma coord_count_eq_bitSum (X : Finset (Fin 4 → Bool)) (j : Fin 4) :
    (X.filter fun x => x j = true).card =
      bitSum 16 (finsetToMask X) (fun v => (v / 2 ^ j.1) % 2) := by
  set m := finsetToMask X
  have hm_fin : maskToFinset 4 m = X := maskToFinset_finsetToMask X
  have hsum : (X.filter fun x => x j = true).card =
      ∑ x ∈ X, if x j = true then 1 else 0 := Finset.card_filter _ _
  rw [hsum, ← hm_fin]
  unfold maskToFinset
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    unfold bitSum
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv16 : v < 16 := Finset.mem_range.mp hv
    have hsh : (m >>> v) = m / 2 ^ v := Nat.shiftRight_eq_div_pow m v
    rw [hsh]
    by_cases hmv : (m / 2 ^ v) % 2 = 1
    · rw [if_pos (beq_iff_eq.mpr hmv), if_pos hmv]
      unfold finToPoint
      rw [Nat.shiftRight_eq_div_pow]
      by_cases hbj : (v / 2 ^ j.1) % 2 = 1
      · simp [hbj]
      · have hbj0 : (v / 2 ^ j.1) % 2 = 0 := by omega
        simp [hbj0]
    · rw [if_neg (by simp [beq_false_of_ne hmv]), if_neg hmv]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have := congrArg pointToNat hab
    rwa [pointToNat_finToPoint ha.1, pointToNat_finToPoint hb.1] at this

private lemma card_eq_bitSum (X : Finset (Fin 4 → Bool)) :
    X.card = bitSum 16 (finsetToMask X) (fun _ => 1) := by
  set m := finsetToMask X
  have hm_fin : maskToFinset 4 m = X := maskToFinset_finsetToMask X
  rw [← hm_fin]; unfold maskToFinset
  rw [Finset.card_image_of_injOn, Finset.card_filter]
  · unfold bitSum
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hmv : (m / 2 ^ v) % 2 = 1
    · rw [if_pos (beq_iff_eq.mpr hmv), if_pos hmv]
    · rw [if_neg (by simp [beq_false_of_ne hmv]), if_neg hmv]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have := congrArg pointToNat hab
    rwa [pointToNat_finToPoint ha.1, pointToNat_finToPoint hb.1] at this

/-- Composition of two `hypercubeSymm` elements in `B_d`. -/
lemma hypercubeSymm_comp {d : ℕ} (σ1 σ2 : Equiv.Perm (Fin d)) (f1 f2 : Fin d → Bool) :
    (fun x => hypercubeSymm σ2 f2 (hypercubeSymm σ1 f1 x)) =
    hypercubeSymm (σ1.trans σ2) (fun j => xor (f1 (σ2.symm j)) (f2 j)) := by
  funext x j
  simp [hypercubeSymm]

/-- Every `X ⊆ (Fin 4 → Bool)` is `B_4`-equivalent to a set with `c_0 ≤ c_1 ≤ c_2 ≤ c_3` and `2 * c_3 ≤ |X|`. -/
private lemma exists_normalized_B4 (X : Finset (Fin 4 → Bool)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool),
      let X' := X.image (hypercubeSymm σ flip)
      let cnt := fun j : Fin 4 => (X'.filter fun x => x j = true).card
      cnt 0 ≤ cnt 1 ∧ cnt 1 ≤ cnt 2 ∧ cnt 2 ≤ cnt 3 ∧ 2 * cnt 3 ≤ X'.card := by
  -- Step 1: flip any coordinate j with 2 * cnt_X(j) > |X|
  let flip1 : Fin 4 → Bool := fun j => decide (X.card < 2 * (X.filter fun x => x j = true).card)
  let X1 := X.image (hypercubeSymm (Equiv.refl _) flip1)
  have hX1_card : X1.card = X.card := Finset.card_image_of_injective X (hypercubeSymm _ _).injective
  have hX1_half : ∀ j : Fin 4, 2 * (X1.filter fun x => x j = true).card ≤ X1.card := fun j => by
    have hfilt : (X1.filter fun x => x j = true).card =
        (X.filter fun x => xor (x j) (flip1 j) = true).card := by
      dsimp only [X1]
      rw [Finset.filter_image, Finset.card_image_of_injective _ (hypercubeSymm _ _).injective]
      rfl
    rw [hfilt, hX1_card]
    by_cases hgt : X.card < 2 * (X.filter fun x => x j = true).card
    · have hf : flip1 j = true := decide_eq_true hgt
      have heq : (X.filter fun x => xor (x j) (flip1 j) = true) = (X.filter fun x => x j = false) := by
        ext x; simp [hf]
      rw [heq]
      have hpart := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => x j = true)
      have hneg : (X.filter fun x => ¬ (x j = true)) = (X.filter fun x => x j = false) := by
        ext x; simp
      rw [hneg] at hpart; omega
    · have hf : flip1 j = false := decide_eq_false hgt
      have heq : (X.filter fun x => xor (x j) (flip1 j) = true) = (X.filter fun x => x j = true) := by
        ext x; simp [hf]
      rw [heq]; omega
  -- Step 2: sort coordinates by `Tuple.sort`
  let fcnt : Fin 4 → ℕ := fun j => (X1.filter fun x => x j = true).card
  let τ : Equiv.Perm (Fin 4) := Tuple.sort fcnt
  let σ := τ.symm
  have hX2_cnt : ∀ j : Fin 4,
      ((X1.image (hypercubeSymm σ (fun _ => false))).filter fun x => x j = true).card = fcnt (τ j) := fun j => by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (hypercubeSymm _ _).injective]
    dsimp only [fcnt, σ, hypercubeSymm]; simp
  have hmono : Monotone (fcnt ∘ τ) := Tuple.monotone_sort fcnt
  refine ⟨(Equiv.refl _).trans σ, fun j => xor (flip1 (σ.symm j)) false, ?_⟩
  have hcomp : X.image (hypercubeSymm ((Equiv.refl _).trans σ) (fun j => xor (flip1 (σ.symm j)) false)) =
      X1.image (hypercubeSymm σ (fun _ => false)) := by
    dsimp only [X1]
    rw [Finset.image_image]
    congr 1; exact (hypercubeSymm_comp (Equiv.refl _) σ flip1 (fun _ => false)).symm
  dsimp only
  rw [hcomp, hX2_cnt 0, hX2_cnt 1, hX2_cnt 2, hX2_cnt 3,
      Finset.card_image_of_injective _ (hypercubeSymm _ _).injective]
  exact ⟨hmono (by decide : (0 : Fin 4) ≤ 1), hmono (by decide : (1 : Fin 4) ≤ 2),
         hmono (by decide : (2 : Fin 4) ≤ 3), hX1_half (τ 3)⟩

theorem exists_fullOrbit4 (X : Finset (Fin 4 → Bool)) (hr : boolAffineRank X = 4) :
    ∃ o ∈ fullOrbits4, ∃ (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool),
      X = (maskToFinset 4 o.mask).image (hypercubeSymm σ flip) := by
  obtain ⟨σ1, flip1, h01, h12, h23, h2c3⟩ := exists_normalized_B4 X
  set X' := X.image (hypercubeSymm σ1 flip1)
  have hr' : boolAffineRank X' = 4 := by rw [hypercubeSymm_boolAffineRank]; exact hr
  have hcard5 : 5 ≤ X'.card := by
    have hne : X'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, boolAffineRank_empty] at hr'; omega
    have := boolAffineRank_le_card_sub_one hne; omega
  have hc0_pos : 1 ≤ (X'.filter fun x => x 0 = true).card := by
    by_contra h0
    have hzero : ∀ x ∈ X', x 0 = false := by
      intro x hx
      by_contra ht
      have hmem : x ∈ X'.filter (fun y => y 0 = true) :=
        Finset.mem_filter.mpr ⟨hx, Bool.eq_true_of_not_eq_false ht⟩
      have := Finset.card_pos.mpr ⟨x, hmem⟩; omega
    have hlt : boolAffineRank X' < 4 := by
      apply boolAffineRank_lt_of_normal (c0 := 0) (c := fun j => if j = 0 then 1 else 0)
      · exact ⟨0, by simp⟩
      · intro x hx
        have hsum : ∑ j : Fin 4, (if j = 0 then (1 : ℤ) else 0) * (if x j = true then 1 else 0) =
            if x 0 = true then 1 else 0 := by
          rw [Finset.sum_eq_single (0 : Fin 4)]
          · simp
          · intro b _ hb; simp [hb]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        rw [hsum, hzero x hx]; simp
    omega
  set m := finsetToMask X'
  have hm_lt : m < 65536 := by simpa using finsetToMask_lt X'
  have hcard_bs := card_eq_bitSum X'
  have hc0_bs := coord_count_eq_bitSum X' 0
  have hc1_bs := coord_count_eq_bitSum X' 1
  have hc2_bs := coord_count_eq_bitSum X' 2
  have hc3_bs := coord_count_eq_bitSum X' 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.div_one] at hc0_bs hc1_bs hc2_bs hc3_bs
  have h3_val : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3_val] at hc3_bs
  have hnorm_c2 : (fun v : ℕ => (v / 2 ^ 2) % 2) = (fun v => (v / 4) % 2) := rfl
  have hnorm_c3 : ∀ v ∈ Finset.range 16, (v / 2 ^ 3) % 2 = v / 8 := fun v hv => by
    have := Finset.mem_range.mp hv; omega
  have hc3_bs' : (X'.filter fun x => x 3 = true).card = bitSum 16 m (fun v => v / 8) := by
    rw [hc3_bs]; unfold bitSum; refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs; exact hnorm_c3 v hv; rfl
  rw [hnorm_c2] at hc2_bs
  have h5_bs : 5 ≤ bitSum 16 m (fun _ => 1) := by rwa [← hcard_bs]
  have h1_bs : 1 ≤ bitSum 16 m (fun v => v % 2) := by rwa [← hc0_bs]
  have h01_bs : bitSum 16 m (fun v => v % 2) ≤ bitSum 16 m (fun v => (v / 2) % 2) := by rw [← hc0_bs, ← hc1_bs]; exact h01
  have h12_bs : bitSum 16 m (fun v => (v / 2) % 2) ≤ bitSum 16 m (fun v => (v / 4) % 2) := by rw [← hc1_bs, ← hc2_bs]; exact h12
  have h23_bs : bitSum 16 m (fun v => (v / 4) % 2) ≤ bitSum 16 m (fun v => v / 8) := by rw [← hc2_bs, ← hc3_bs']; exact h23
  have h2c3_bs : 2 * bitSum 16 m (fun v => v / 8) ≤ bitSum 16 m (fun _ => 1) := by rw [← hc3_bs', ← hcard_bs]; exact h2c3
  obtain ⟨repIdx, pIdx, tr, hrep_ne, hp, htr, hsym_eq⟩ :=
    exists_rep4_of_normalized hm_lt h5_bs h1_bs h01_bs h12_bs h23_bs h2c3_bs
  set rep := (BTree.getMSB 9 rep4Tree repIdx).1
  have hrep_lt : rep < 65536 := by
    rcases rep4Tree_mem repIdx hrep_ne with ⟨o, ho, heq⟩ | ⟨o, ho, heq⟩
    · change o.mask = rep at heq
      have hall_lt : fullOrbits4.all (fun x => decide (x.mask < 65536)) = true := by
        unfold fullOrbits4
        simp only [List.all_append, Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
      have h1' := List.all_eq_true.mp hall_lt o ho
      rw [← heq]; exact decide_eq_true_eq.mp h1'
    · change o.mask = rep at heq
      have hall_lt : degenOrbits4.all (fun x => decide (x.mask < 65536)) = true := by decide
      have h1' := List.all_eq_true.mp hall_lt o ho
      rw [← heq]; exact decide_eq_true_eq.mp h1'
  have hmask_eq := applySymm4_eq_applySymmMask hp htr hrep_lt
  rw [hsym_eq] at hmask_eq
  have hX'_eq : X' = (maskToFinset 4 rep).image (hypercubeSymm (perm4Equiv pIdx hp).symm (flip4 tr)) := by
    rw [← maskToFinset_applySymmMask, ← hmask_eq, maskToFinset_finsetToMask]
  have hinv_sym : ∀ x, hypercubeSymm σ1.symm (fun j => flip1 (σ1 j)) (hypercubeSymm σ1 flip1 x) = x := fun x => by
    funext i; simp [hypercubeSymm]
  have hX_from_X' : X = X'.image (hypercubeSymm σ1.symm (fun j => flip1 (σ1 j))) := by
    dsimp only [X']; rw [Finset.image_image]
    ext y; simp [hinv_sym]
  rw [hX'_eq, Finset.image_image] at hX_from_X'
  have hcomp_eq : (hypercubeSymm σ1.symm (fun j => flip1 (σ1 j))) ∘ (hypercubeSymm (perm4Equiv pIdx hp).symm (flip4 tr)) =
      hypercubeSymm ((perm4Equiv pIdx hp).symm.trans σ1.symm) (fun j => xor (flip4 tr (σ1 j)) (flip1 (σ1 j))) :=
    hypercubeSymm_comp (perm4Equiv pIdx hp).symm σ1.symm (flip4 tr) (fun j => flip1 (σ1 j))
  rw [hcomp_eq] at hX_from_X'
  rcases rep4Tree_mem repIdx hrep_ne with ⟨o, ho, heq⟩ | ⟨o, ho, heq⟩
  · change o.mask = rep at heq
    exact ⟨o, ho, _, _, by rw [← heq] at hX_from_X'; exact hX_from_X'⟩
  · change o.mask = rep at heq
    exfalso
    have hnorm := List.all_eq_true.mp checkDegen4_ok o ho
    have hlt := boolAffineRank_lt_of_checkNormal hnorm
    rw [heq] at hlt
    rw [hX'_eq, hypercubeSymm_boolAffineRank] at hr'; omega

/-! ## 5. Unconditional Proof of `D4TableHyp` -/

/-- **Unconditional Rank-4 Boolean-Affine-Form Table Bound**: discharges `D4TableHyp`! -/
theorem d4TableHyp_proved : D4TableHyp := by
  intro X4 hr4
  obtain ⟨o, ho, σ, flip, hX4⟩ := exists_fullOrbit4 X4 hr4
  have hbound := d4_bound_of_mem_fullOrbits4 ho
  -- Hypercube symmetry preserves both cardinality and `(boolAffineForms _).card`!
  have hcard : X4.card = (maskToFinset 4 o.mask).card := by
    rw [hX4, Finset.card_image_of_injective _ (hypercubeSymm σ flip).injective]
  have hforms_card : (boolAffineForms X4).card = (boolAffineForms (maskToFinset 4 o.mask)).card := by
    let g := hypercubeSymm σ flip
    let fwd : ((Fin 4 → Bool) → Bool) → ((Fin 4 → Bool) → Bool) := fun f x => f (g x)
    apply Finset.card_bij (fun f _ => fwd f)
    · intro f hf
      obtain ⟨hout, hna, his⟩ := mem_boolAffineForms.mp hf
      rw [mem_boolAffineForms]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        apply hout (g x)
        intro hmem; rw [hX4] at hmem
        obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp hmem
        exact hx (g.injective hgz ▸ hz)
      · intro hne hall
        apply hna (by obtain ⟨x, hx⟩ := hne; exact ⟨g x, by rw [hX4]; exact Finset.mem_image_of_mem _ hx⟩)
        intro y hy; rw [hX4] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hall x hx
      · have hsym := (hypercubeSymm_isBoolAffineForm σ flip (maskToFinset 4 o.mask) f).mp
        rw [← hX4] at hsym
        exact hsym his
    · intro f1 _ f2 _ heq
      funext y
      have := congrFun heq (g.symm y)
      simpa [fwd] using this
    · intro h hh
      obtain ⟨hout, hna, his⟩ := mem_boolAffineForms.mp hh
      refine ⟨fun y => h (g.symm y), ?_, ?_⟩
      · rw [mem_boolAffineForms]
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          apply hout (g.symm y)
          intro hmem; apply hy; rw [hX4]
          exact Finset.mem_image.mpr ⟨g.symm y, hmem, g.apply_symm_apply y⟩
        · intro hne hall
          apply hna (by obtain ⟨y, hy⟩ := hne; rw [hX4] at hy; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
          intro x hx
          have := hall (g x) (by rw [hX4]; exact Finset.mem_image_of_mem _ hx)
          simpa using this
        · have hsym := (hypercubeSymm_isBoolAffineForm σ flip (maskToFinset 4 o.mask) (fun y => h (g.symm y))).mpr
          rw [← hX4] at hsym
          exact hsym (by simpa [g] using his)
      · funext x; simp [fwd]
  rw [hforms_card, hcard]
  exact hbound

end EqualSumsRandomSets
