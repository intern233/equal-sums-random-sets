import EqualSumsRandomSets.RenewalForestFlag
import EqualSumsRandomSets.RenewalPathCerts
import EqualSumsRandomSets.FGKConstant

/-!
# Kernel-Checked Renewal-Forest Certificates (`11/9`, `17/14`, `28/23`)

Pure-kernel (`decide`, zero `native_decide`) fixed-denominator `ℕ` interval-arithmetic verifier
for piecewise-constant readiness-conditioned sibling-coupled renewal forests, instantiating:
- the `(11, 9)` sibling forest (`> 0.355485`),
- the `(17, 14)` readiness-conditioned sibling forest (`> 0.3554939`), and
- the `(28, 23)` readiness-conditioned sibling forest (`> 0.3554943`),
strictly exceeding `fgkEta < 0.3534` and disproving Ford–Green–Koukoulopoulos Conjecture 1.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset Filter

/-! ## 1. Piecewise-constant gate policy specification -/

/-- Six-bucket lookup table defined by five cut thresholds. -/
def forestBucket (cuts : Fin 5 → ℕ) (h : ℕ) : Fin 6 :=
  if h < cuts 0 then 0
  else if h < cuts 1 then 1
  else if h < cuts 2 then 2
  else if h < cuts 3 then 3
  else if h < cuts 4 then 4
  else 5

/-- Integer-encoded piecewise-constant gate policy (with `e ≤ 0` stored as `eNeg = -G * e ≥ 0`). -/
structure PiecewiseForestData where
  n : ℕ
  m : ℕ
  H0 : ℕ
  G : ℕ
  cuts : Fin 5 → ℕ
  ao : Fin 6 → ℕ
  at_ : Fin 6 → ℕ
  bo : Fin 6 → ℕ
  bt : Fin 6 → ℕ
  eNeg : Fin 6 → ℕ

/-- Real-valued `GatePolicy` associated to `PiecewiseForestData`. -/
noncomputable def PiecewiseForestData.toGatePolicy (d : PiecewiseForestData) : GatePolicy where
  ao h := (d.ao (forestBucket d.cuts h) : ℝ) / d.G
  at_ h := (d.at_ (forestBucket d.cuts h) : ℝ) / d.G
  bo h := (d.bo (forestBucket d.cuts h) : ℝ) / d.G
  bt h := (d.bt (forestBucket d.cuts h) : ℝ) / d.G
  e h := -((d.eNeg (forestBucket d.cuts h) : ℝ) / d.G)

/-- Decidable check that all 6 buckets and all `6 × 6` sibling pairs define valid `(0, 1)` gates. -/
def validPiecewiseCheck (d : PiecewiseForestData) : Bool :=
  decide (1 ≤ d.m ∧ d.m < d.n ∧ d.n < 2 * d.m ∧ 0 < d.G) &&
  (List.finRange 6).all (fun b =>
    decide (0 < d.ao b ∧ d.ao b < d.G ∧ 0 < d.at_ b ∧ d.at_ b < d.G ∧
            0 < d.bo b ∧ d.bo b < d.G ∧ 0 < d.bt b ∧ d.bt b < d.G)) &&
  (List.finRange 6).all (fun b1 =>
    (List.finRange 6).all (fun b2 =>
      decide (d.eNeg b1 * d.G < d.bt b1 * d.at_ b2 ∧
              d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G < d.G * (d.G - d.at_ b2))))

lemma validPiecewiseCheck_params {d : PiecewiseForestData} (h : validPiecewiseCheck d = true) :
    1 ≤ d.m ∧ d.m < d.n ∧ d.n < 2 * d.m ∧ 0 < d.G := by
  unfold validPiecewiseCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

lemma validPiecewiseCheck_bucket {d : PiecewiseForestData} (h : validPiecewiseCheck d = true)
    (b : Fin 6) :
    0 < d.ao b ∧ d.ao b < d.G ∧ 0 < d.at_ b ∧ d.at_ b < d.G ∧
    0 < d.bo b ∧ d.bo b < d.G ∧ 0 < d.bt b ∧ d.bt b < d.G := by
  unfold validPiecewiseCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h.1.2 b

lemma validPiecewiseCheck_pair {d : PiecewiseForestData} (h : validPiecewiseCheck d = true)
    (b1 b2 : Fin 6) :
    d.eNeg b1 * d.G < d.bt b1 * d.at_ b2 ∧
    d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G < d.G * (d.G - d.at_ b2) := by
  unfold validPiecewiseCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h.2 b1 b2

lemma validPiecewiseCheck_sound {d : PiecewiseForestData} (h : validPiecewiseCheck d = true) :
    ValidGatePolicy d.n d.m d.toGatePolicy := by
  have hG : 0 < d.G := (validPiecewiseCheck_params h).2.2.2
  have hG' : (0 : ℝ) < d.G := by exact_mod_cast hG
  refine
    { ao_pos := fun k => div_pos (by exact_mod_cast (validPiecewiseCheck_bucket h _).1) hG'
      ao_lt := fun k => (div_lt_one hG').mpr (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.1)
      at_pos := fun k => div_pos (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.1) hG'
      at_lt := fun k => (div_lt_one hG').mpr (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.2.1)
      bo_pos := fun k => div_pos (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.2.2.1) hG'
      bo_lt := fun k => (div_lt_one hG').mpr (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.2.2.2.1)
      bt_pos := fun k => div_pos (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.2.2.2.2.1) hG'
      bt_lt := fun k => (div_lt_one hG').mpr (by exact_mod_cast (validPiecewiseCheck_bucket h _).2.2.2.2.2.2.2)
      bt1_pos := fun k _ => ?_
      bt1_lt := fun k _ => ?_
      bt0_pos := fun k _ => ?_
      bt0_lt := fun k _ => ?_ }
  · set b1 := forestBucket d.cuts k
    set b2 := forestBucket d.cuts (k - (d.n - d.m))
    have hb2 := validPiecewiseCheck_bucket h b2
    have hp := (validPiecewiseCheck_pair h b1 b2).1
    have hat : (0 : ℝ) < d.at_ b2 := by exact_mod_cast hb2.2.2.1
    have hp' : (d.eNeg b1 : ℝ) * d.G < (d.bt b1 : ℝ) * d.at_ b2 := by exact_mod_cast hp
    change (d.bt b1 : ℝ) / d.G + -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G) > 0
    have hrew : (d.bt b1 : ℝ) / d.G + -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G) =
        ((d.bt b1 : ℝ) * d.at_ b2 - (d.eNeg b1 : ℝ) * d.G) / (d.G * d.at_ b2) := by
      field_simp [hG'.ne', hat.ne']; ring
    rw [hrew]; exact div_pos (by linarith) (mul_pos hG' hat)
  · set b1 := forestBucket d.cuts k
    set b2 := forestBucket d.cuts (k - (d.n - d.m))
    have hb1 := validPiecewiseCheck_bucket h b1
    have hb2 := validPiecewiseCheck_bucket h b2
    have hat : (0 : ℝ) < (d.at_ b2 : ℝ) / d.G := div_pos (by exact_mod_cast hb2.2.2.1) hG'
    have hbt : (d.bt b1 : ℝ) / d.G < 1 := (div_lt_one hG').mpr (by exact_mod_cast hb1.2.2.2.2.2.2.2)
    have he : 0 ≤ (d.eNeg b1 : ℝ) / d.G := by positivity
    change (d.bt b1 : ℝ) / d.G + -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G) < 1
    have hle : -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg he hat.le)
    linarith
  · set b1 := forestBucket d.cuts k
    set b2 := forestBucket d.cuts (k - (d.n - d.m))
    have hb1 := validPiecewiseCheck_bucket h b1
    have hb2 := validPiecewiseCheck_bucket h b2
    have h1at : (0 : ℝ) < 1 - (d.at_ b2 : ℝ) / d.G := by
      have : (d.at_ b2 : ℝ) / d.G < 1 := (div_lt_one hG').mpr (by exact_mod_cast hb2.2.2.2.1)
      linarith
    have hbt : (0 : ℝ) < (d.bt b1 : ℝ) / d.G := div_pos (by exact_mod_cast hb1.2.2.2.2.2.2.1) hG'
    have he : 0 ≤ (d.eNeg b1 : ℝ) / d.G := by positivity
    change 0 < (d.bt b1 : ℝ) / d.G - -((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G)
    have hge : 0 ≤ ((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G) := div_nonneg he h1at.le
    rw [neg_div, sub_neg_eq_add]; linarith
  · set b1 := forestBucket d.cuts k
    set b2 := forestBucket d.cuts (k - (d.n - d.m))
    have hb2 := validPiecewiseCheck_bucket h b2
    have hp := (validPiecewiseCheck_pair h b1 b2).2
    have hsub : (0 : ℝ) < (d.G : ℝ) - d.at_ b2 := by
      have : (d.at_ b2 : ℝ) < d.G := by exact_mod_cast hb2.2.2.2.1
      linarith
    have hsub_cast : ((d.G - d.at_ b2 : ℕ) : ℝ) = (d.G : ℝ) - d.at_ b2 :=
      Nat.cast_sub hb2.2.2.2.1.le
    have hp' : (d.bt b1 : ℝ) * ((d.G : ℝ) - d.at_ b2) + (d.eNeg b1 : ℝ) * d.G <
        (d.G : ℝ) * ((d.G : ℝ) - d.at_ b2) := by
      rw [← hsub_cast]; exact_mod_cast hp
    change (d.bt b1 : ℝ) / d.G - -((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G) < 1
    have hrew : (d.bt b1 : ℝ) / d.G - -((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G) =
        ((d.bt b1 : ℝ) * ((d.G : ℝ) - d.at_ b2) + (d.eNeg b1 : ℝ) * d.G) /
          ((d.G : ℝ) * ((d.G : ℝ) - d.at_ b2)) := by
      field_simp [hG'.ne', hsub.ne']; ring
    rw [hrew, div_lt_one (mul_pos hG' hsub)]
    exact hp'

/-! ## 2. Precomputed ternary entropy table checker -/

/-- Checks that `jAo, jAt, jBo, kMat` are valid `D`-scaled lower bounds on the bucket entropies. -/
def forestEntTableCheck (d : PiecewiseForestData) (D mJ : ℕ)
    (jAo jAt jBo : Fin 6 → ℕ) (kMat : Fin 6 → Fin 6 → ℕ) : Bool :=
  (List.finRange 6).all (fun b =>
    decide (jAo b ≤ ternaryEntLowerNat D (d.ao b) d.G mJ ∧
            jAt b ≤ ternaryEntLowerNat D (d.at_ b) d.G mJ ∧
            jBo b ≤ ternaryEntLowerNat D (d.bo b) d.G mJ)) &&
  (List.finRange 6).all (fun b1 =>
    (List.finRange 6).all (fun b2 =>
      if kMat b1 b2 == 0 then true
      else
        let p1N := d.bt b1 * d.at_ b2 - d.eNeg b1 * d.G
        let p1D := d.G * d.at_ b2
        let p0N := d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G
        let p0D := d.G * (d.G - d.at_ b2)
        let j1 := ternaryEntLowerNat D p1N p1D mJ
        let j0 := ternaryEntLowerNat D p0N p0D mJ
        decide (kMat b1 b2 ≤ (d.at_ b2 * j1 + (d.G - d.at_ b2) * j0) / d.G)))

lemma forestEntTableCheck_sound {d : PiecewiseForestData} {D mJ : ℕ}
    {jAo jAt jBo : Fin 6 → ℕ} {kMat : Fin 6 → Fin 6 → ℕ}
    (hD : 0 < D) (hval : validPiecewiseCheck d = true)
    (htab : forestEntTableCheck d D mJ jAo jAt jBo kMat = true) :
    (∀ b : Fin 6, (jAo b : ℝ) / D ≤ ternaryEnt ((d.ao b : ℝ) / d.G)) ∧
    (∀ b : Fin 6, (jAt b : ℝ) / D ≤ ternaryEnt ((d.at_ b : ℝ) / d.G)) ∧
    (∀ b : Fin 6, (jBo b : ℝ) / D ≤ ternaryEnt ((d.bo b : ℝ) / d.G)) ∧
    (∀ b1 b2 : Fin 6, (kMat b1 b2 : ℝ) / D ≤
      ((d.at_ b2 : ℝ) / d.G) * ternaryEnt ((d.bt b1 : ℝ) / d.G + -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G)) +
      (1 - (d.at_ b2 : ℝ) / d.G) * ternaryEnt ((d.bt b1 : ℝ) / d.G - -((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G))) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hG : 0 < d.G := (validPiecewiseCheck_params hval).2.2.2
  have hG' : (0 : ℝ) < d.G := by exact_mod_cast hG
  unfold forestEntTableCheck at htab
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at htab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    have hb := validPiecewiseCheck_bucket hval b
    have hle : jAo b ≤ ternaryEntLowerNat D (d.ao b) d.G mJ := (decide_eq_true_eq.mp (htab.1 b)).1
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hD'.le)
      (ternaryEntLowerNat_le hD hb.1 hb.2.1 mJ)
  · intro b
    have hb := validPiecewiseCheck_bucket hval b
    have hle : jAt b ≤ ternaryEntLowerNat D (d.at_ b) d.G mJ := (decide_eq_true_eq.mp (htab.1 b)).2.1
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hD'.le)
      (ternaryEntLowerNat_le hD hb.2.2.1 hb.2.2.2.1 mJ)
  · intro b
    have hb := validPiecewiseCheck_bucket hval b
    have hle : jBo b ≤ ternaryEntLowerNat D (d.bo b) d.G mJ := (decide_eq_true_eq.mp (htab.1 b)).2.2
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hD'.le)
      (ternaryEntLowerNat_le hD hb.2.2.2.2.1 hb.2.2.2.2.2.1 mJ)
  · intro b1 b2
    have hb1 := validPiecewiseCheck_bucket hval b1
    have hb2 := validPiecewiseCheck_bucket hval b2
    have hp := validPiecewiseCheck_pair hval b1 b2
    have h12 := htab.2 b1 b2
    have hat : (0 : ℝ) < d.at_ b2 := by exact_mod_cast hb2.2.2.1
    have hsub : (0 : ℝ) < (d.G : ℝ) - d.at_ b2 := by
      have : (d.at_ b2 : ℝ) < d.G := by exact_mod_cast hb2.2.2.2.1
      linarith
    have hp1_eq : (d.bt b1 : ℝ) / d.G + -((d.eNeg b1 : ℝ) / d.G) / ((d.at_ b2 : ℝ) / d.G) =
        (((d.bt b1 * d.at_ b2 - d.eNeg b1 * d.G : ℕ) : ℝ)) / ((d.G * d.at_ b2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp.1.le]; push_cast; field_simp [hG'.ne', hat.ne']; ring
    have hp0_eq : (d.bt b1 : ℝ) / d.G - -((d.eNeg b1 : ℝ) / d.G) / (1 - (d.at_ b2 : ℝ) / d.G) =
        (((d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G : ℕ) : ℝ)) / ((d.G * (d.G - d.at_ b2) : ℕ) : ℝ) := by
      have hsc : ((d.G - d.at_ b2 : ℕ) : ℝ) = (d.G : ℝ) - d.at_ b2 := Nat.cast_sub hb2.2.2.2.1.le
      push_cast; rw [hsc]; field_simp [hG'.ne', hsub.ne']; ring
    have hp1_pos : 0 < d.bt b1 * d.at_ b2 - d.eNeg b1 * d.G := Nat.sub_pos_of_lt hp.1
    have hp1_lt : d.bt b1 * d.at_ b2 - d.eNeg b1 * d.G < d.G * d.at_ b2 := by
      have : d.bt b1 * d.at_ b2 < d.G * d.at_ b2 :=
        Nat.mul_lt_mul_of_pos_right hb1.2.2.2.2.2.2.2 hb2.2.2.1
      omega
    have hp0_pos : 0 < d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G := by
      have h1 : 0 < d.G - d.at_ b2 := Nat.sub_pos_of_lt hb2.2.2.2.1
      have h2 : 0 < d.bt b1 * (d.G - d.at_ b2) := Nat.mul_pos hb1.2.2.2.2.2.2.1 h1
      omega
    have hp0_lt : d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G < d.G * (d.G - d.at_ b2) := hp.2
    rw [hp1_eq, hp0_eq]
    by_cases hk0 : kMat b1 b2 = 0
    · rw [hk0]; simp only [Nat.cast_zero, zero_div]
      have ht1 := ternaryEnt_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        ((div_le_one (by exact_mod_cast (show 0 < d.G * d.at_ b2 from Nat.mul_pos hG hb2.2.2.1))).mpr
          (by exact_mod_cast hp1_lt.le))
      have ht0 := ternaryEnt_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        ((div_le_one (by exact_mod_cast (show 0 < d.G * (d.G - d.at_ b2) from
            Nat.mul_pos hG (Nat.sub_pos_of_lt hb2.2.2.2.1)))).mpr
          (by exact_mod_cast hp0_lt.le))
      have ha0 : (0 : ℝ) ≤ (d.at_ b2 : ℝ) / d.G := by positivity
      have ha1 : (d.at_ b2 : ℝ) / d.G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb2.2.2.2.1.le)
      exact add_nonneg (mul_nonneg ha0 ht1) (mul_nonneg (by linarith) ht0)
    · have hbeq : (kMat b1 b2 == 0) = false := beq_false_of_ne hk0
      rw [hbeq] at h12
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h12
      set j1 := ternaryEntLowerNat D (d.bt b1 * d.at_ b2 - d.eNeg b1 * d.G) (d.G * d.at_ b2) mJ
      set j0 := ternaryEntLowerNat D (d.bt b1 * (d.G - d.at_ b2) + d.eNeg b1 * d.G)
        (d.G * (d.G - d.at_ b2)) mJ
      have hj1 := ternaryEntLowerNat_le hD hp1_pos hp1_lt mJ
      have hj0 := ternaryEntLowerNat_le hD hp0_pos hp0_lt mJ
      have hsc : ((d.G - d.at_ b2 : ℕ) : ℝ) = (d.G : ℝ) - d.at_ b2 := Nat.cast_sub hb2.2.2.2.1.le
      have h1 : (kMat b1 b2 : ℝ) ≤ ((d.at_ b2 * j1 + (d.G - d.at_ b2) * j0 : ℕ) : ℝ) / d.G :=
        le_trans (by exact_mod_cast h12) (nat_div_cast_le _ _ hG)
      have h2 : (kMat b1 b2 : ℝ) / D ≤
          ((d.at_ b2 : ℝ) / d.G) * ((j1 : ℝ) / D) + (1 - (d.at_ b2 : ℝ) / d.G) * ((j0 : ℝ) / D) := by
        have h3 := div_le_div_of_nonneg_right h1 hD'.le
        refine le_trans h3 (le_of_eq ?_)
        push_cast; rw [hsc]; field_simp [hG'.ne', hD'.ne']
      have ha0 : (0 : ℝ) ≤ (d.at_ b2 : ℝ) / d.G := by positivity
      have ha1 : (d.at_ b2 : ℝ) / d.G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb2.2.2.2.1.le)
      exact le_trans h2 (add_le_add (mul_le_mul_of_nonneg_left hj1 ha0)
        (mul_le_mul_of_nonneg_left hj0 (by linarith)))

/-! ## 3. Pure-`ℕ` interval-arithmetic helpers and linear-time `L, S, F` enclosure -/

/-- Sound `D`-scaled interval `[lo, hi]` enclosing `(1 - r) * (u / G) + r * (v / G)`. -/
def mixBoundsNat (D G rLo rHi u v : ℕ) : ℕ × ℕ :=
  if u ≤ v then
    (((D - rLo) * u + rLo * v) / G, ((D - rHi) * u + rHi * v + G - 1) / G)
  else
    (((D - rHi) * u + rHi * v) / G, ((D - rLo) * u + rLo * v + G - 1) / G)

lemma mixBoundsNat_sound {D G rLo rHi u v : ℕ} {r : ℝ}
    (hD : 0 < D) (hG : 0 < G) (hr : rLo ≤ rHi) (hrD : rHi ≤ D) (hu : u ≤ G) (hv : v ≤ G)
    (hrLo : (rLo : ℝ) / D ≤ r) (hrHi : r ≤ (rHi : ℝ) / D) :
    let res := mixBoundsNat D G rLo rHi u v
    res.1 ≤ res.2 ∧ res.2 ≤ D ∧
    (res.1 : ℝ) / D ≤ (1 - r) * ((u : ℝ) / G) + r * ((v : ℝ) / G) ∧
    (1 - r) * ((u : ℝ) / G) + r * ((v : ℝ) / G) ≤ (res.2 : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  have hloD : rLo ≤ D := le_trans hr hrD
  have hsubLo : ((D - rLo : ℕ) : ℝ) = (D : ℝ) - rLo := Nat.cast_sub hloD
  have hsubHi : ((D - rHi : ℕ) : ℝ) = (D : ℝ) - rHi := Nat.cast_sub hrD
  have hceil_le : ∀ a : ℕ, a ≤ D * G → (a + G - 1) / G ≤ D := fun a ha => by
    have h1 : a + G - 1 ≤ D * G + (G - 1) := by omega
    calc (a + G - 1) / G ≤ (D * G + (G - 1)) / G := Nat.div_le_div_right h1
      _ = D + (G - 1) / G := by rw [Nat.mul_comm, Nat.mul_add_div hG]
      _ = D := by rw [Nat.div_eq_of_lt (by omega)]; omega
  unfold mixBoundsNat
  split_ifs with huv
  · have hmono_nat : (D - rLo) * u + rLo * v ≤ (D - rHi) * u + rHi * v := by
      have : ((D - rLo) * u + rLo * v : ℤ) ≤ (D - rHi) * u + rHi * v := by
        have h1 : ((D - rLo : ℕ) : ℤ) = (D : ℤ) - rLo := Nat.cast_sub hloD
        have h2 : ((D - rHi : ℕ) : ℤ) = (D : ℤ) - rHi := Nat.cast_sub hrD
        have huv' : (u : ℤ) ≤ v := by exact_mod_cast huv
        have hr' : (rLo : ℤ) ≤ rHi := by exact_mod_cast hr
        nlinarith
      exact_mod_cast this
    have hhi_bound : (D - rHi) * u + rHi * v ≤ D * G := by
      calc (D - rHi) * u + rHi * v ≤ (D - rHi) * G + rHi * G :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)
        _ = ((D - rHi) + rHi) * G := by rw [Nat.add_mul]
        _ = D * G := by rw [Nat.sub_add_cancel hrD]
    refine ⟨Nat.div_le_div_right (by omega), hceil_le _ hhi_bound, ?_, ?_⟩
    · have h1 := div_le_div_of_nonneg_right (nat_div_cast_le ((D - rLo) * u + rLo * v) G hG) hD'.le
      have h2 : (((D - rLo) * u + rLo * v : ℕ) : ℝ) / G / D =
          (1 - (rLo : ℝ) / D) * ((u : ℝ) / G) + ((rLo : ℝ) / D) * ((v : ℝ) / G) := by
        push_cast; rw [hsubLo]; field_simp [hD'.ne', hG'.ne']
      rw [h2] at h1
      have huv' : (u : ℝ) / G ≤ (v : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast huv) hG'.le
      nlinarith
    · have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast ((D - rHi) * u + rHi * v) G hG) hD'.le
      have h2 : (((D - rHi) * u + rHi * v : ℕ) : ℝ) / G / D =
          (1 - (rHi : ℝ) / D) * ((u : ℝ) / G) + ((rHi : ℝ) / D) * ((v : ℝ) / G) := by
        push_cast; rw [hsubHi]; field_simp [hD'.ne', hG'.ne']
      rw [h2] at h1
      have huv' : (u : ℝ) / G ≤ (v : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast huv) hG'.le
      nlinarith
  · have hvu : v ≤ u := by omega
    have hmono_nat : (D - rHi) * u + rHi * v ≤ (D - rLo) * u + rLo * v := by
      have : ((D - rHi) * u + rHi * v : ℤ) ≤ (D - rLo) * u + rLo * v := by
        have h1 : ((D - rLo : ℕ) : ℤ) = (D : ℤ) - rLo := Nat.cast_sub hloD
        have h2 : ((D - rHi : ℕ) : ℤ) = (D : ℤ) - rHi := Nat.cast_sub hrD
        have hvu' : (v : ℤ) ≤ u := by exact_mod_cast hvu
        have hr' : (rLo : ℤ) ≤ rHi := by exact_mod_cast hr
        nlinarith
      exact_mod_cast this
    have hhi_bound : (D - rLo) * u + rLo * v ≤ D * G := by
      calc (D - rLo) * u + rLo * v ≤ (D - rLo) * G + rLo * G :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)
        _ = ((D - rLo) + rLo) * G := by rw [Nat.add_mul]
        _ = D * G := by rw [Nat.sub_add_cancel hloD]
    refine ⟨Nat.div_le_div_right (by omega), hceil_le _ hhi_bound, ?_, ?_⟩
    · have h1 := div_le_div_of_nonneg_right (nat_div_cast_le ((D - rHi) * u + rHi * v) G hG) hD'.le
      have h2 : (((D - rHi) * u + rHi * v : ℕ) : ℝ) / G / D =
          (1 - (rHi : ℝ) / D) * ((u : ℝ) / G) + ((rHi : ℝ) / D) * ((v : ℝ) / G) := by
        push_cast; rw [hsubHi]; field_simp [hD'.ne', hG'.ne']
      rw [h2] at h1
      have hvu' : (v : ℝ) / G ≤ (u : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hvu) hG'.le
      nlinarith
    · have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast ((D - rLo) * u + rLo * v) G hG) hD'.le
      have h2 : (((D - rLo) * u + rLo * v : ℕ) : ℝ) / G / D =
          (1 - (rLo : ℝ) / D) * ((u : ℝ) / G) + ((rLo : ℝ) / D) * ((v : ℝ) / G) := by
        push_cast; rw [hsubLo]; field_simp [hD'.ne', hG'.ne']
      rw [h2] at h1
      have hvu' : (v : ℝ) / G ≤ (u : ℝ) / G := div_le_div_of_nonneg_right (by exact_mod_cast hvu) hG'.le
      nlinarith

/-- Sound `D`-scaled lower bound on `(1 - r) * a + r * b` given `a ≥ u / D`, `b ≥ v / D`. -/
def mixLoNat (D rLo rHi u v : ℕ) : ℕ :=
  if u ≤ v then ((D - rLo) * u + rLo * v) / D
  else ((D - rHi) * u + rHi * v) / D

lemma mixLoNat_sound {D rLo rHi u v : ℕ} {r a b : ℝ}
    (hD : 0 < D) (hr : rLo ≤ rHi) (hrD : rHi ≤ D)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrLo : (rLo : ℝ) / D ≤ r) (hrHi : r ≤ (rHi : ℝ) / D)
    (ha : (u : ℝ) / D ≤ a) (hb : (v : ℝ) / D ≤ b) :
    (mixLoNat D rLo rHi u v : ℝ) / D ≤ (1 - r) * a + r * b := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hloD : rLo ≤ D := le_trans hr hrD
  have hstep : (1 - r) * ((u : ℝ) / D) + r * ((v : ℝ) / D) ≤ (1 - r) * a + r * b :=
    add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) (mul_le_mul_of_nonneg_left hb hr0)
  refine le_trans ?_ hstep
  unfold mixLoNat
  split_ifs with huv
  · have hsubLo : ((D - rLo : ℕ) : ℝ) = (D : ℝ) - rLo := Nat.cast_sub hloD
    have h1 := div_le_div_of_nonneg_right (nat_div_cast_le ((D - rLo) * u + rLo * v) D hD) hD'.le
    have h2 : (((D - rLo) * u + rLo * v : ℕ) : ℝ) / D / D =
        (1 - (rLo : ℝ) / D) * ((u : ℝ) / D) + ((rLo : ℝ) / D) * ((v : ℝ) / D) := by
      push_cast; rw [hsubLo]; field_simp [hD'.ne']
    rw [h2] at h1
    have huv' : (u : ℝ) / D ≤ (v : ℝ) / D := div_le_div_of_nonneg_right (by exact_mod_cast huv) hD'.le
    nlinarith
  · have hvu : v ≤ u := by omega
    have hsubHi : ((D - rHi : ℕ) : ℝ) = (D : ℝ) - rHi := Nat.cast_sub hrD
    have h1 := div_le_div_of_nonneg_right (nat_div_cast_le ((D - rHi) * u + rHi * v) D hD) hD'.le
    have h2 : (((D - rHi) * u + rHi * v : ℕ) : ℝ) / D / D =
        (1 - (rHi : ℝ) / D) * ((u : ℝ) / D) + ((rHi : ℝ) / D) * ((v : ℝ) / D) := by
      push_cast; rw [hsubHi]; field_simp [hD'.ne']
    rw [h2] at h1
    have hvu' : (v : ℝ) / D ≤ (u : ℝ) / D := div_le_div_of_nonneg_right (by exact_mod_cast hvu) hD'.le
    nlinarith

/-- Box `(LLo, LHi, SLo, SHi, FLo, FHi)` enclosing `(L_h, S_h, F_h)` at scale `D`. -/
abbrev LSFBox := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Single linear-time step appending lag `h` onto the reversed table `acc` (length `h`). -/
def forestLSFStep (d : PiecewiseForestData) (D : ℕ) (acc : List LSFBox) (h : ℕ) : LSFBox :=
  if h < d.m then (D, D, D, D, D, D)
  else if h < d.n then
    let v := h - d.m
    let boxV := acc.getD (d.m - 1) (0, 0, 0, 0, 0, 0)
    let rLo := boxV.2.2.2.2.1
    let rHi := boxV.2.2.2.2.2
    let bo := d.bo (forestBucket d.cuts v)
    let sLo := (rLo * bo) / d.G
    let sHi := (rHi * bo + d.G - 1) / d.G
    (D, D, sLo, sHi, sLo, sHi)
  else
    let u := h - d.n
    let v := h - d.m
    let boxU := acc.getD (d.n - 1) (0, 0, 0, 0, 0, 0)
    let boxV := acc.getD (d.m - 1) (0, 0, 0, 0, 0, 0)
    let lLo := boxU.2.2.2.2.1
    let lHi := boxU.2.2.2.2.2
    let rLo := boxV.2.2.2.2.1
    let rHi := boxV.2.2.2.2.2
    let bu := forestBucket d.cuts u
    let bv := forestBucket d.cuts v
    let mL := mixBoundsNat D d.G rLo rHi (d.ao bu) (d.at_ bu)
    let mS := mixBoundsNat D d.G lLo lHi (d.bo bv) (d.bt bv)
    let LLo := (lLo * mL.1) / D
    let LHi := (lHi * mL.2 + D - 1) / D
    let SLo := (rLo * mS.1) / D
    let SHi := (rHi * mS.2 + D - 1) / D
    let cNum := d.at_ bu * d.bt bv - d.eNeg bv * d.G
    let den := D * d.G * d.G
    let FLo := (lLo * rLo * cNum) / den
    let FHi := (lHi * rHi * cNum + den - 1) / den
    (LLo, LHi, SLo, SHi, FLo, FHi)

/-- Builds the reversed table of `k` enclosures `[box_{k-1}, ..., box_0]` in `O(k)` time. -/
def forestLSFRev (d : PiecewiseForestData) (D : ℕ) : ℕ → List LSFBox
  | 0 => []
  | h + 1 =>
    let acc := forestLSFRev d D h
    forestLSFStep d D acc h :: acc

lemma forestLSFRev_length (d : PiecewiseForestData) (D : ℕ) :
    ∀ k, (forestLSFRev d D k).length = k
  | 0 => rfl
  | k + 1 => by simp [forestLSFRev, forestLSFRev_length d D k]

/-- Correctness predicate for an `LSFBox` at lag `h`. -/
def ValidLSFBox (d : PiecewiseForestData) (hm : 1 ≤ d.m) (hmn : d.m < d.n) (D h : ℕ)
    (box : LSFBox) : Prop :=
  box.1 ≤ box.2.1 ∧ box.2.1 ≤ D ∧
  box.2.2.1 ≤ box.2.2.2.1 ∧ box.2.2.2.1 ≤ D ∧
  box.2.2.2.2.1 ≤ box.2.2.2.2.2 ∧ box.2.2.2.2.2 ≤ D ∧
  (box.1 : ℝ) / D ≤ forestL d.n d.m hm hmn d.toGatePolicy h ∧
  forestL d.n d.m hm hmn d.toGatePolicy h ≤ (box.2.1 : ℝ) / D ∧
  (box.2.2.1 : ℝ) / D ≤ forestS d.n d.m hm hmn d.toGatePolicy h ∧
  forestS d.n d.m hm hmn d.toGatePolicy h ≤ (box.2.2.2.1 : ℝ) / D ∧
  (box.2.2.2.2.1 : ℝ) / D ≤ forestF d.n d.m hm hmn d.toGatePolicy h ∧
  forestF d.n d.m hm hmn d.toGatePolicy h ≤ (box.2.2.2.2.2 : ℝ) / D

lemma list_getD_cons_sub {α : Type*} (x : α) (xs : List α) (defv : α) (h j : ℕ) (hj : j < h) :
    (x :: xs).getD (h - j) defv = xs.getD (h - 1 - j) defv := by
  have h1 : h - j = (h - 1 - j) + 1 := by omega
  rw [h1]; rfl

lemma forestLSFRev_sound {d : PiecewiseForestData} {D : ℕ}
    (hD : 0 < D) (hval : validPiecewiseCheck d = true) :
    let hm := (validPiecewiseCheck_params hval).1
    let hmn := (validPiecewiseCheck_params hval).2.1
    ∀ k j, j < k →
      ValidLSFBox d hm hmn D j ((forestLSFRev d D k).getD (k - 1 - j) (0, 0, 0, 0, 0, 0)) := by
  intro hm hmn k
  have hG : 0 < d.G := (validPiecewiseCheck_params hval).2.2.2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hG' : (0 : ℝ) < d.G := by exact_mod_cast hG
  have hceil_le : ∀ a q : ℕ, 0 < q → a ≤ D * q → (a + q - 1) / q ≤ D := fun a q hq ha => by
    have h1 : a + q - 1 ≤ D * q + (q - 1) := by omega
    calc (a + q - 1) / q ≤ (D * q + (q - 1)) / q := Nat.div_le_div_right h1
      _ = D + (q - 1) / q := by rw [Nat.mul_comm, Nat.mul_add_div hq]
      _ = D := by rw [Nat.div_eq_of_lt (by omega)]; omega
  induction k with
  | zero => intro j hj; omega
  | succ h ih =>
    intro j hj
    by_cases hjeq : j = h
    · rw [hjeq]
      have hsub0 : h + 1 - 1 - h = 0 := by omega
      rw [hsub0]
      change ValidLSFBox d hm hmn D h (forestLSFStep d D (forestLSFRev d D h) h)
      unfold ValidLSFBox forestLSFStep
      by_cases hltm : h < d.m
      · rw [if_pos hltm]
        have hlsf : forestLSF d.n d.m hm hmn d.toGatePolicy h = (1, 1, 1) := by
          rw [forestLSF]; simp [hltm]
        simp only [forestL, forestS, forestF, hlsf, div_self hD'.ne']
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      · rw [if_neg hltm]
        by_cases hltn : h < d.n
        · rw [if_pos hltn]
          have hv : h - d.m < h := by omega
          have hidxV : d.m - 1 = h - 1 - (h - d.m) := by omega
          have hboxV := ih (h - d.m) hv
          rw [← hidxV] at hboxV
          set boxV := (forestLSFRev d D h).getD (d.m - 1) (0, 0, 0, 0, 0, 0)
          set rLo := boxV.2.2.2.2.1
          set rHi := boxV.2.2.2.2.2
          set bo := d.bo (forestBucket d.cuts (h - d.m))
          have hbo_lt : bo < d.G := (validPiecewiseCheck_bucket hval _).2.2.2.2.2.1
          have hr_le : rLo ≤ rHi := hboxV.2.2.2.2.1
          have hr_D : rHi ≤ D := hboxV.2.2.2.2.2.1
          have hrLo : (rLo : ℝ) / D ≤ forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) :=
            hboxV.2.2.2.2.2.2.2.2.2.2.1
          have hrHi : forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) ≤ (rHi : ℝ) / D :=
            hboxV.2.2.2.2.2.2.2.2.2.2.2
          have hlsf : forestLSF d.n d.m hm hmn d.toGatePolicy h =
              (1, forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) * ((bo : ℝ) / d.G),
                  forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) * ((bo : ℝ) / d.G)) := by
            rw [forestLSF]; simp only [if_neg hltm, if_pos hltn]; rfl
          have hs_le : (rLo * bo) / d.G ≤ (rHi * bo + d.G - 1) / d.G :=
            Nat.div_le_div_right (by have := Nat.mul_le_mul_right bo hr_le; omega)
          have hs_D : (rHi * bo + d.G - 1) / d.G ≤ D :=
            hceil_le _ _ hG (Nat.mul_le_mul hr_D hbo_lt.le)
          have hsLo : (((rLo * bo) / d.G : ℕ) : ℝ) / D ≤
              forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) * ((bo : ℝ) / d.G) := by
            have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (rLo * bo) d.G hG) hD'.le
            have h2 : ((rLo * bo : ℕ) : ℝ) / d.G / D = ((rLo : ℝ) / D) * ((bo : ℝ) / d.G) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right hrLo (by positivity))
          have hsHi : forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) * ((bo : ℝ) / d.G) ≤
              (((rHi * bo + d.G - 1) / d.G : ℕ) : ℝ) / D := by
            have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast (rHi * bo) d.G hG) hD'.le
            have h2 : ((rHi * bo : ℕ) : ℝ) / d.G / D = ((rHi : ℝ) / D) * ((bo : ℝ) / d.G) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans (mul_le_mul_of_nonneg_right hrHi (by positivity)) h1
          simp only [forestL, forestS, forestF, hlsf, div_self hD'.ne']
          exact ⟨le_rfl, le_rfl, hs_le, hs_D, hs_le, hs_D, le_rfl, le_rfl, hsLo, hsHi, hsLo, hsHi⟩
        · rw [if_neg hltn]
          have hu_lt : h - d.n < h := by omega
          have hv_lt : h - d.m < h := by omega
          have hidxU : d.n - 1 = h - 1 - (h - d.n) := by omega
          have hidxV : d.m - 1 = h - 1 - (h - d.m) := by omega
          have hboxU := ih (h - d.n) hu_lt
          have hboxV := ih (h - d.m) hv_lt
          rw [← hidxU] at hboxU; rw [← hidxV] at hboxV
          set boxU := (forestLSFRev d D h).getD (d.n - 1) (0, 0, 0, 0, 0, 0)
          set boxV := (forestLSFRev d D h).getD (d.m - 1) (0, 0, 0, 0, 0, 0)
          set lLo := boxU.2.2.2.2.1; set lHi := boxU.2.2.2.2.2
          set rLo := boxV.2.2.2.2.1; set rHi := boxV.2.2.2.2.2
          set bu := forestBucket d.cuts (h - d.n)
          set bv := forestBucket d.cuts (h - d.m)
          have hbu := validPiecewiseCheck_bucket hval bu
          have hbv := validPiecewiseCheck_bucket hval bv
          have hpair := validPiecewiseCheck_pair hval bv bu
          have hl_le : lLo ≤ lHi := hboxU.2.2.2.2.1
          have hl_D : lHi ≤ D := hboxU.2.2.2.2.2.1
          have hr_le : rLo ≤ rHi := hboxV.2.2.2.2.1
          have hr_D : rHi ≤ D := hboxV.2.2.2.2.2.1
          have hlLo := hboxU.2.2.2.2.2.2.2.2.2.2.1
          have hlHi := hboxU.2.2.2.2.2.2.2.2.2.2.2
          have hrLo := hboxV.2.2.2.2.2.2.2.2.2.2.1
          have hrHi := hboxV.2.2.2.2.2.2.2.2.2.2.2
          have hl0 : 0 ≤ forestF d.n d.m hm hmn d.toGatePolicy (h - d.n) :=
            le_trans (by positivity) hlLo
          have hr0 : 0 ≤ forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) :=
            le_trans (by positivity) hrLo
          have hmL := mixBoundsNat_sound hD hG hr_le hr_D hbu.2.1.le hbu.2.2.2.1.le hrLo hrHi
          have hmS := mixBoundsNat_sound hD hG hl_le hl_D hbv.2.2.2.2.2.1.le hbv.2.2.2.2.2.2.2.le hlLo hlHi
          set mL := mixBoundsNat D d.G rLo rHi (d.ao bu) (d.at_ bu)
          set mS := mixBoundsNat D d.G lLo lHi (d.bo bv) (d.bt bv)
          set cNum := d.at_ bu * d.bt bv - d.eNeg bv * d.G
          set den := D * d.G * d.G
          have hden : 0 < den := Nat.mul_pos (Nat.mul_pos hD hG) hG
          have hcNum_le : cNum ≤ d.G * d.G := by
            have : d.at_ bu * d.bt bv ≤ d.G * d.G :=
              Nat.mul_le_mul hbu.2.2.2.1.le hbv.2.2.2.2.2.2.2.le
            omega
          have hcNum_eq : (cNum : ℝ) / (d.G * d.G) =
              ((d.at_ bu : ℝ) / d.G) * ((d.bt bv : ℝ) / d.G) + -((d.eNeg bv : ℝ) / d.G) := by
            have hlt : d.eNeg bv * d.G ≤ d.at_ bu * d.bt bv := by
              have := hpair.1; rw [Nat.mul_comm (d.bt bv)] at this; exact this.le
            have hcast : (cNum : ℝ) = (d.at_ bu : ℝ) * d.bt bv - (d.eNeg bv : ℝ) * d.G := by
              dsimp only [cNum]; rw [Nat.cast_sub hlt]; push_cast; ring
            rw [hcast]; field_simp [hG'.ne']; ring
          have hL_le : (lLo * mL.1) / D ≤ (lHi * mL.2 + D - 1) / D :=
            Nat.div_le_div_right (by have := Nat.mul_le_mul hl_le hmL.1; omega)
          have hL_D : (lHi * mL.2 + D - 1) / D ≤ D := hceil_le _ _ hD (Nat.mul_le_mul hl_D hmL.2.1)
          have hS_le : (rLo * mS.1) / D ≤ (rHi * mS.2 + D - 1) / D :=
            Nat.div_le_div_right (by have := Nat.mul_le_mul hr_le hmS.1; omega)
          have hS_D : (rHi * mS.2 + D - 1) / D ≤ D := hceil_le _ _ hD (Nat.mul_le_mul hr_D hmS.2.1)
          have hF_le : (lLo * rLo * cNum) / den ≤ (lHi * rHi * cNum + den - 1) / den :=
            Nat.div_le_div_right (by have := Nat.mul_le_mul_right cNum (Nat.mul_le_mul hl_le hr_le); omega)
          have hF_D : (lHi * rHi * cNum + den - 1) / den ≤ D := by
            refine hceil_le _ _ hden ?_
            have h1 : lHi * rHi ≤ D * D := Nat.mul_le_mul hl_D hr_D
            calc lHi * rHi * cNum ≤ (D * D) * (d.G * d.G) := Nat.mul_le_mul h1 hcNum_le
              _ = D * den := by dsimp only [den]; ring
          have hlsf : forestLSF d.n d.m hm hmn d.toGatePolicy h =
              (forestF d.n d.m hm hmn d.toGatePolicy (h - d.n) *
                  ((1 - forestF d.n d.m hm hmn d.toGatePolicy (h - d.m)) * ((d.ao bu : ℝ) / d.G) +
                    forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) * ((d.at_ bu : ℝ) / d.G)),
               forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) *
                  ((1 - forestF d.n d.m hm hmn d.toGatePolicy (h - d.n)) * ((d.bo bv : ℝ) / d.G) +
                    forestF d.n d.m hm hmn d.toGatePolicy (h - d.n) * ((d.bt bv : ℝ) / d.G)),
               forestF d.n d.m hm hmn d.toGatePolicy (h - d.n) *
                  forestF d.n d.m hm hmn d.toGatePolicy (h - d.m) *
                  (((d.at_ bu : ℝ) / d.G) * ((d.bt bv : ℝ) / d.G) + -((d.eNeg bv : ℝ) / d.G))) := by
            rw [forestLSF]; simp only [if_neg hltm, if_neg hltn]; rfl
          simp only [forestL, forestS, forestF, hlsf]
          refine ⟨hL_le, hL_D, hS_le, hS_D, hF_le, hF_D, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (lLo * mL.1) D hD) hD'.le
            have h2 : ((lLo * mL.1 : ℕ) : ℝ) / D / D = ((lLo : ℝ) / D) * ((mL.1 : ℝ) / D) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul hlLo hmL.2.2.1 (by positivity) hl0)
          · have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast (lHi * mL.2) D hD) hD'.le
            have h2 : ((lHi * mL.2 : ℕ) : ℝ) / D / D = ((lHi : ℝ) / D) * ((mL.2 : ℝ) / D) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans (mul_le_mul hlHi hmL.2.2.2
              (le_trans (by positivity) hmL.2.2.1) (by positivity)) h1
          · have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (rLo * mS.1) D hD) hD'.le
            have h2 : ((rLo * mS.1 : ℕ) : ℝ) / D / D = ((rLo : ℝ) / D) * ((mS.1 : ℝ) / D) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul hrLo hmS.2.2.1 (by positivity) hr0)
          · have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast (rHi * mS.2) D hD) hD'.le
            have h2 : ((rHi * mS.2 : ℕ) : ℝ) / D / D = ((rHi : ℝ) / D) * ((mS.2 : ℝ) / D) := by
              push_cast; ring
            rw [h2] at h1
            exact le_trans (mul_le_mul hrHi hmS.2.2.2
              (le_trans (by positivity) hmS.2.2.1) (by positivity)) h1
          · rw [← hcNum_eq]
            have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (lLo * rLo * cNum) den hden) hD'.le
            have h2 : ((lLo * rLo * cNum : ℕ) : ℝ) / den / D =
                ((lLo : ℝ) / D) * ((rLo : ℝ) / D) * ((cNum : ℝ) / (d.G * d.G)) := by
              dsimp only [den]; push_cast; field_simp [hD'.ne', hG'.ne']
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right
              (mul_le_mul hlLo hrLo (by positivity) hl0) (by positivity))
          · rw [← hcNum_eq]
            have h1 := div_le_div_of_nonneg_right (le_nat_ceil_div_cast (lHi * rHi * cNum) den hden) hD'.le
            have h2 : ((lHi * rHi * cNum : ℕ) : ℝ) / den / D =
                ((lHi : ℝ) / D) * ((rHi : ℝ) / D) * ((cNum : ℝ) / (d.G * d.G)) := by
              dsimp only [den]; push_cast; field_simp [hD'.ne', hG'.ne']
            rw [h2] at h1
            exact le_trans (mul_le_mul_of_nonneg_right
              (mul_le_mul hlHi hrHi hr0 (by positivity)) (by positivity)) h1
    · have hjlt : j < h := by omega
      have hsub : h + 1 - 1 - j = h - j := by omega
      rw [hsub]
      have hget := list_getD_cons_sub (forestLSFStep d D (forestLSFRev d D h) h)
        (forestLSFRev d D h) (0, 0, 0, 0, 0, 0) h j hjlt
      exact hget ▸ ih j hjlt

/-! ## 4. Main certificate loop and soundness theorem -/

/-- Pure-`ℕ` verification loop over `h = k, ..., d.H0 - 1` checking ordinary, terminal, and tail
margins for both roles `A` and `B`. -/
def forestCertLoop (d : PiecewiseForestData) (D l2 : ℕ)
    (jAo jAt jBo : Fin 6 → ℕ) (kMat : Fin 6 → Fin 6 → ℕ)
    (tN tD dN dD : ℕ) (tbl : List LSFBox) (tblLen : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, PA, PB, _ => decide (D < PA ∧ D < PB)
  | rem + 1, h, PA, PB, powLo =>
    let gap := d.n - d.m
    let box := tbl.getD (tblLen - 1 - h) (0, 0, 0, 0, 0, 0)
    let LLo := box.1
    let SLo := box.2.2.1
    let FLo := box.2.2.2.2.1
    let FHi := box.2.2.2.2.2
    if 2 * FHi ≤ LLo + SLo then
      let lsLo := LLo + SLo - 2 * FHi
      let bh := forestBucket d.cuts h
      let boxA := tbl.getD (tblLen - 1 - (h + gap)) (0, 0, 0, 0, 0, 0)
      let ternA := mixLoNat D boxA.2.2.2.2.1 boxA.2.2.2.2.2 (jAo bh) (jAt bh)
      let ternB :=
        if h < gap then jBo bh
        else
          let bprev := forestBucket d.cuts (h - gap)
          let boxB := tbl.getD (tblLen - 1 - (h - gap)) (0, 0, 0, 0, 0, 0)
          mixLoNat D boxB.2.2.2.2.1 boxB.2.2.2.2.2 (jBo bh) (kMat bh bprev)
      let entA := (lsLo * l2 + FLo * ternA) / D
      let entB := (lsLo * l2 + FLo * ternB) / D
      let termA := PA + ((dD - dN) * powLo * entA) / (dD * D)
      let termB := PB + ((dD - dN) * powLo * entB) / (dD * D)
      let PA' := PA + ((tD - tN) * powLo * entA) / (tD * D)
      let PB' := PB + ((tD - tN) * powLo * entB) / (tD * D)
      let powLo' := (powLo * tN) / tD
      decide (D < termA ∧ D < termB ∧ D < PA' + powLo' ∧ D < PB' + powLo') &&
        forestCertLoop d D l2 jAo jAt jBo kMat tN tD dN dD tbl tblLen rem (h + 1) PA' PB' powLo'
    else false

/-- Complete pure-`ℕ` certificate check for a piecewise-constant forest witness. -/
def forestCertCheck (d : PiecewiseForestData) (D l2 : ℕ)
    (jAo jAt jBo : Fin 6 → ℕ) (kMat : Fin 6 → Fin 6 → ℕ)
    (tN tD dN dD : ℕ) : Bool :=
  let tblLen := d.H0 + (d.n - d.m)
  let tbl := forestLSFRev d D tblLen
  forestCertLoop d D l2 jAo jAt jBo kMat tN tD dN dD tbl tblLen d.H0 0 0 0 D

lemma forestCertLoop_sound {d : PiecewiseForestData} {D mJ l2 tN tD dN dD : ℕ}
    {jAo jAt jBo : Fin 6 → ℕ} {kMat : Fin 6 → Fin 6 → ℕ}
    (hD : 0 < D) (ht0 : 0 < tN) (ht1 : tN < tD) (hd0 : 0 < dN) (hd1 : dN < dD)
    (hval : validPiecewiseCheck d = true)
    (hl2 : (l2 : ℝ) / D ≤ Real.log 2)
    (htab : forestEntTableCheck d D mJ jAo jAt jBo kMat = true) :
    let hm := (validPiecewiseCheck_params hval).1
    let hmn := (validPiecewiseCheck_params hval).2.1
    let pol := d.toGatePolicy
    let τ : ℝ := (tN : ℝ) / tD
    let δ : ℝ := (dN : ℝ) / dD
    let tblLen := d.H0 + (d.n - d.m)
    let tbl := forestLSFRev d D tblLen
    ∀ (rem h PA PB powLo : ℕ), h + rem = d.H0 →
      (PA : ℝ) / D ≤ forestPartialSumA d.n d.m hm hmn pol τ h →
      (PB : ℝ) / D ≤ forestPartialSumB d.n d.m hm hmn pol τ h →
      (powLo : ℝ) / D ≤ τ ^ h →
      forestCertLoop d D l2 jAo jAt jBo kMat tN tD dN dD tbl tblLen rem h PA PB powLo = true →
      (∀ k, h ≤ k → k < d.H0 →
        1 < forestPartialSumA d.n d.m hm hmn pol τ (k + 1) + τ ^ (k + 1) ∧
        1 < forestPartialSumA d.n d.m hm hmn pol τ k +
              (1 - δ) * τ ^ k * forestEntA d.n d.m hm hmn pol k ∧
        1 < forestPartialSumB d.n d.m hm hmn pol τ (k + 1) + τ ^ (k + 1) ∧
        1 < forestPartialSumB d.n d.m hm hmn pol τ k +
              (1 - δ) * τ ^ k * forestEntB d.n d.m hm hmn pol k) ∧
      1 < forestPartialSumA d.n d.m hm hmn pol τ d.H0 ∧
      1 < forestPartialSumB d.n d.m hm hmn pol τ d.H0 := by
  intro hm hmn pol τ δ tblLen tbl
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have htD : 0 < tD := by omega
  have hdD : 0 < dD := by omega
  have htD' : (0 : ℝ) < tD := by exact_mod_cast htD
  have hdD' : (0 : ℝ) < dD := by exact_mod_cast hdD
  have hτ0 : 0 < τ := div_pos (by exact_mod_cast ht0) htD'
  have hτ1 : τ < 1 := (div_lt_one htD').mpr (by exact_mod_cast ht1)
  have hδ1 : δ < 1 := (div_lt_one hdD').mpr (by exact_mod_cast hd1)
  have hsubT : ((tD - tN : ℕ) : ℝ) / tD = 1 - τ := by
    rw [Nat.cast_sub ht1.le]; dsimp only [τ]; field_simp [htD'.ne']
  have hsubD : ((dD - dN : ℕ) : ℝ) / dD = 1 - δ := by
    rw [Nat.cast_sub hd1.le]; dsimp only [δ]; field_simp [hdD'.ne']
  have hpol : ValidGatePolicy d.n d.m pol := validPiecewiseCheck_sound hval
  have htable := forestEntTableCheck_sound hD hval htab
  have hbox_all := forestLSFRev_sound hD hval tblLen
  intro rem
  induction rem with
  | zero =>
    intro h PA PB powLo hrem hPA hPB _ hloop
    have hheq : h = d.H0 := by omega
    subst hheq
    unfold forestCertLoop at hloop
    simp only [decide_eq_true_eq] at hloop
    refine ⟨fun k hk1 hk2 => by omega, ?_, ?_⟩
    · have : (1 : ℝ) < (PA : ℝ) / D := (one_lt_div hD').mpr (by exact_mod_cast hloop.1)
      linarith
    · have : (1 : ℝ) < (PB : ℝ) / D := (one_lt_div hD').mpr (by exact_mod_cast hloop.2)
      linarith
  | succ rem ih =>
    intro h PA PB powLo hrem hPA hPB hpow hloop
    have hlt : h < d.H0 := by omega
    unfold forestCertLoop at hloop
    dsimp only at hloop
    set gap := d.n - d.m
    set box := tbl.getD (tblLen - 1 - h) (0, 0, 0, 0, 0, 0)
    set LLo := box.1; set SLo := box.2.2.1
    set FLo := box.2.2.2.2.1; set FHi := box.2.2.2.2.2
    by_cases hls_ok : 2 * FHi ≤ LLo + SLo
    · rw [if_pos hls_ok] at hloop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hloop
      obtain ⟨⟨hTermA_n, hTermB_n, hOrdA_n, hOrdB_n⟩, hloop_next⟩ := hloop
      have hbox := hbox_all h (by dsimp only [tblLen]; omega)
      set lsLo := LLo + SLo - 2 * FHi
      set bh := forestBucket d.cuts h
      set boxA := tbl.getD (tblLen - 1 - (h + gap)) (0, 0, 0, 0, 0, 0)
      set ternA := mixLoNat D boxA.2.2.2.2.1 boxA.2.2.2.2.2 (jAo bh) (jAt bh)
      set ternB :=
        if h < gap then jBo bh
        else
          let bprev := forestBucket d.cuts (h - gap)
          let boxB := tbl.getD (tblLen - 1 - (h - gap)) (0, 0, 0, 0, 0, 0)
          mixLoNat D boxB.2.2.2.2.1 boxB.2.2.2.2.2 (jBo bh) (kMat bh bprev)
      set entA := (lsLo * l2 + FLo * ternA) / D
      set entB := (lsLo * l2 + FLo * ternB) / D
      have hlsLo_le : (lsLo : ℝ) / D ≤
          forestL d.n d.m hm hmn pol h + forestS d.n d.m hm hmn pol h -
            2 * forestF d.n d.m hm hmn pol h := by
        have hsc : (lsLo : ℝ) = (LLo : ℝ) + SLo - 2 * FHi := by
          dsimp only [lsLo]; rw [Nat.cast_sub hls_ok]; push_cast; ring
        rw [hsc]
        have hL := hbox.2.2.2.2.2.2.1
        have hS := hbox.2.2.2.2.2.2.2.2.1
        have hF := hbox.2.2.2.2.2.2.2.2.2.2.2
        have hrew : ((LLo : ℝ) + SLo - 2 * FHi) / D =
            (LLo : ℝ) / D + (SLo : ℝ) / D - 2 * ((FHi : ℝ) / D) := by ring
        rw [hrew]; linarith
      have hternA_le : (ternA : ℝ) / D ≤ forestTernA d.n d.m hm hmn pol h := by
        have hboxA := hbox_all (h + gap) (by dsimp only [tblLen, gap]; omega)
        have hFd := forestF_mem_Icc d.n d.m hm hmn pol hpol (h + gap)
        exact mixLoNat_sound hD hboxA.2.2.2.2.1 hboxA.2.2.2.2.2.1 hFd.1 hFd.2
          hboxA.2.2.2.2.2.2.2.2.2.2.1 hboxA.2.2.2.2.2.2.2.2.2.2.2 (htable.1 bh) (htable.2.1 bh)
      have hternB_le : (ternB : ℝ) / D ≤ forestTernB d.n d.m hm hmn pol h := by
        unfold forestTernB
        dsimp only [ternB]
        by_cases hltg : h < gap
        · rw [if_pos hltg, if_pos (by dsimp only [gap] at hltg; exact hltg)]
          exact htable.2.2.1 bh
        · rw [if_neg hltg, if_neg (by dsimp only [gap] at hltg; exact hltg)]
          have hboxB := hbox_all (h - gap) (by dsimp only [tblLen, gap]; omega)
          have hFd := forestF_mem_Icc d.n d.m hm hmn pol hpol (h - gap)
          exact mixLoNat_sound hD hboxB.2.2.2.2.1 hboxB.2.2.2.2.2.1 hFd.1 hFd.2
            hboxB.2.2.2.2.2.2.2.2.2.2.1 hboxB.2.2.2.2.2.2.2.2.2.2.2
            (htable.2.2.1 bh) (htable.2.2.2 bh (forestBucket d.cuts (h - gap)))
      have hF0 : 0 ≤ forestF d.n d.m hm hmn pol h := (forestF_mem_Icc d.n d.m hm hmn pol hpol h).1
      have hls0 : 0 ≤ forestL d.n d.m hm hmn pol h + forestS d.n d.m hm hmn pol h -
          2 * forestF d.n d.m hm hmn pol h := forestLS_sub_twoF_nonneg d.n d.m hm hmn pol hpol h
      have hentA_le : (entA : ℝ) / D ≤ forestEntA d.n d.m hm hmn pol h := by
        have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (lsLo * l2 + FLo * ternA) D hD) hD'.le
        have h2 : ((lsLo * l2 + FLo * ternA : ℕ) : ℝ) / D / D =
            ((lsLo : ℝ) / D) * ((l2 : ℝ) / D) + ((FLo : ℝ) / D) * ((ternA : ℝ) / D) := by
          push_cast; ring
        rw [h2] at h1
        refine le_trans h1 (add_le_add ?_ ?_)
        · exact mul_le_mul hlsLo_le hl2 (by positivity) hls0
        · exact mul_le_mul hbox.2.2.2.2.2.2.2.2.2.2.1 hternA_le (by positivity) hF0
      have hentB_le : (entB : ℝ) / D ≤ forestEntB d.n d.m hm hmn pol h := by
        have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (lsLo * l2 + FLo * ternB) D hD) hD'.le
        have h2 : ((lsLo * l2 + FLo * ternB : ℕ) : ℝ) / D / D =
            ((lsLo : ℝ) / D) * ((l2 : ℝ) / D) + ((FLo : ℝ) / D) * ((ternB : ℝ) / D) := by
          push_cast; ring
        rw [h2] at h1
        refine le_trans h1 (add_le_add ?_ ?_)
        · exact mul_le_mul hlsLo_le hl2 (by positivity) hls0
        · exact mul_le_mul hbox.2.2.2.2.2.2.2.2.2.2.1 hternB_le (by positivity) hF0
      have hpow0 : 0 ≤ τ ^ h := pow_nonneg hτ0.le h
      have hterm_step : ∀ (P_nat E_nat : ℕ) (P_real E_real : ℝ),
          (P_nat : ℝ) / D ≤ P_real → (E_nat : ℝ) / D ≤ E_real →
          D < P_nat + ((dD - dN) * powLo * E_nat) / (dD * D) →
          1 < P_real + (1 - δ) * τ ^ h * E_real := fun Pn En Pr Er hP hE hchk => by
        have h1 : (1 : ℝ) < ((Pn + ((dD - dN) * powLo * En) / (dD * D) : ℕ) : ℝ) / D :=
          (one_lt_div hD').mpr (by exact_mod_cast hchk)
        have hdiv := nat_div_cast_le ((dD - dN) * powLo * En) (dD * D) (Nat.mul_pos hdD hD)
        have h2 : (((dD - dN) * powLo * En) / (dD * D) : ℕ) / (D : ℝ) ≤
            (1 - δ) * ((powLo : ℝ) / D) * ((En : ℝ) / D) := by
          have h3 := div_le_div_of_nonneg_right hdiv hD'.le
          refine le_trans h3 (le_of_eq ?_)
          rw [← hsubD]; push_cast; field_simp [hdD'.ne', hD'.ne']
        have h3 : (1 - δ) * ((powLo : ℝ) / D) * ((En : ℝ) / D) ≤ (1 - δ) * τ ^ h * Er :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hE (by positivity)
            (mul_nonneg (by linarith) hpow0)
        push_cast at h1; rw [add_div] at h1; linarith
      have hTermA_h := hterm_step PA entA _ _ hPA hentA_le hTermA_n
      have hTermB_h := hterm_step PB entB _ _ hPB hentB_le hTermB_n
      set PA' := PA + ((tD - tN) * powLo * entA) / (tD * D)
      set PB' := PB + ((tD - tN) * powLo * entB) / (tD * D)
      set powLo' := (powLo * tN) / tD
      have hPA' : (PA' : ℝ) / D ≤ forestPartialSumA d.n d.m hm hmn pol τ (h + 1) := by
        rw [forestPartialSumA, Finset.sum_range_succ]; change _ ≤ forestPartialSumA d.n d.m hm hmn pol τ h + _
        have hdiv := nat_div_cast_le ((tD - tN) * powLo * entA) (tD * D) (Nat.mul_pos htD hD)
        have h2 : ((((tD - tN) * powLo * entA) / (tD * D) : ℕ) : ℝ) / D ≤
            (1 - τ) * ((powLo : ℝ) / D) * ((entA : ℝ) / D) := by
          have h3 := div_le_div_of_nonneg_right hdiv hD'.le
          refine le_trans h3 (le_of_eq ?_)
          rw [← hsubT]; push_cast; field_simp [htD'.ne', hD'.ne']
        have h3 : (1 - τ) * ((powLo : ℝ) / D) * ((entA : ℝ) / D) ≤
            (1 - τ) * τ ^ h * forestEntA d.n d.m hm hmn pol h :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hentA_le (by positivity)
            (mul_nonneg (by linarith) hpow0)
        dsimp only [PA']; push_cast; rw [add_div]; linarith
      have hPB' : (PB' : ℝ) / D ≤ forestPartialSumB d.n d.m hm hmn pol τ (h + 1) := by
        rw [forestPartialSumB, Finset.sum_range_succ]; change _ ≤ forestPartialSumB d.n d.m hm hmn pol τ h + _
        have hdiv := nat_div_cast_le ((tD - tN) * powLo * entB) (tD * D) (Nat.mul_pos htD hD)
        have h2 : ((((tD - tN) * powLo * entB) / (tD * D) : ℕ) : ℝ) / D ≤
            (1 - τ) * ((powLo : ℝ) / D) * ((entB : ℝ) / D) := by
          have h3 := div_le_div_of_nonneg_right hdiv hD'.le
          refine le_trans h3 (le_of_eq ?_)
          rw [← hsubT]; push_cast; field_simp [htD'.ne', hD'.ne']
        have h3 : (1 - τ) * ((powLo : ℝ) / D) * ((entB : ℝ) / D) ≤
            (1 - τ) * τ ^ h * forestEntB d.n d.m hm hmn pol h :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hentB_le (by positivity)
            (mul_nonneg (by linarith) hpow0)
        dsimp only [PB']; push_cast; rw [add_div]; linarith
      have hpow' : (powLo' : ℝ) / D ≤ τ ^ (h + 1) := by
        rw [pow_succ]
        have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (powLo * tN) tD htD) hD'.le
        have h2 : ((powLo * tN : ℕ) : ℝ) / tD / D = ((powLo : ℝ) / D) * τ := by
          dsimp only [τ]; push_cast; ring
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hpow hτ0.le)
      have hOrdA_h : 1 < forestPartialSumA d.n d.m hm hmn pol τ (h + 1) + τ ^ (h + 1) := by
        have h1 : (1 : ℝ) < ((PA' + powLo' : ℕ) : ℝ) / D :=
          (one_lt_div hD').mpr (by exact_mod_cast hOrdA_n)
        push_cast at h1; rw [add_div] at h1; linarith
      have hOrdB_h : 1 < forestPartialSumB d.n d.m hm hmn pol τ (h + 1) + τ ^ (h + 1) := by
        have h1 : (1 : ℝ) < ((PB' + powLo' : ℕ) : ℝ) / D :=
          (one_lt_div hD').mpr (by exact_mod_cast hOrdB_n)
        push_cast at h1; rw [add_div] at h1; linarith
      have hnext := ih (h + 1) PA' PB' powLo' (by omega) hPA' hPB' hpow' hloop_next
      refine ⟨fun k hk1 hk2 => ?_, hnext.2.1, hnext.2.2⟩
      by_cases hkeq : k = h
      · subst hkeq; exact ⟨hOrdA_h, hTermA_h, hOrdB_h, hTermB_h⟩
      · exact hnext.1 k (by omega) hk2
    · rw [if_neg hls_ok] at hloop; exact absurd hloop (by decide)

/-! ## 5. Reusable bridge from a verified forest certificate to `β_k` and `zetaRatio` -/

theorem forest_beta_lower_bound_of_cert {d : PiecewiseForestData} {D mJ l2 tN tD dN dD : ℕ}
    {jAo jAt jBo : Fin 6 → ℕ} {kMat : Fin 6 → Fin 6 → ℕ}
    (hD : 0 < D) (ht0 : 0 < tN) (ht1 : tN < tD) (hd0 : 0 < dN) (hd1 : dN < dD)
    (hval : validPiecewiseCheck d = true)
    (hl2 : (l2 : ℝ) / D ≤ Real.log 2)
    (htab : forestEntTableCheck d D mJ jAo jAt jBo kMat = true)
    (hcert : forestCertCheck d D l2 jAo jAt jBo kMat tN tD dN dD = true) :
    let hm := (validPiecewiseCheck_params hval).1
    let hmn := (validPiecewiseCheck_params hval).2.1
    ∀ T ≥ 1,
      (1 / 16 : ℝ) ^ (d.n - 1) * ((dN : ℝ) / dD) * ((tN : ℝ) / tD) ^ (T - 1) ≤
        beta (forestLeafCard d.n d.m T hm hmn) := by
  intro hm hmn T hT
  have hparams := validPiecewiseCheck_params hval
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have htD' : (0 : ℝ) < tD := by exact_mod_cast (show 0 < tD by omega)
  have hdD' : (0 : ℝ) < dD := by exact_mod_cast (show 0 < dD by omega)
  have hsound := forestCertLoop_sound hD ht0 ht1 hd0 hd1 hval hl2 htab d.H0 0 0 0 D (Nat.zero_add _)
    (by simp [forestPartialSumA]) (by simp [forestPartialSumB]) (by simp [div_self hD'.ne']) hcert
  exact forest_beta_lower_bound d.n d.m hm hmn hparams.2.2.1 d.toGatePolicy
    (validPiecewiseCheck_sound hval)
    (div_pos (by exact_mod_cast ht0) htD') ((div_lt_one htD').mpr (by exact_mod_cast ht1))
    (div_pos (by exact_mod_cast hd0) hdD') ((div_lt_one hdD').mpr (by exact_mod_cast hd1))
    fifteen_sixteenths_log_three_gt_one d.H0
    (fun h hh => (hsound.1 h (Nat.zero_le _) hh).1)
    (fun h hh => (hsound.1 h (Nat.zero_le _) hh).2.1)
    hsound.2.1
    (fun h hh => (hsound.1 h (Nat.zero_le _) hh).2.2.1)
    (fun h hh => (hsound.1 h (Nat.zero_le _) hh).2.2.2)
    hsound.2.2 T hT

theorem forest_eventually_gt_of_beta {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {lam tau delta r : ℝ} (hlam : 1 < lam) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hdelta0 : 0 < delta) (hpoly : lam ^ n ≤ 1 + lam ^ (n - m))
    (hbeta : ∀ T ≥ 1, (1 / 16 : ℝ) ^ (n - 1) * delta * tau ^ (T - 1) ≤
      beta (forestLeafCard n m T hm hmn))
    (hexp : r < Real.log lam / Real.log (1 / tau))
    (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in atTop, r < zetaRatio k := by
  have hk_lo : ∀ T ≥ 1, (1 / lam ^ n) * lam ^ T ≤ (forestLeafCard n m T hm hmn : ℝ) :=
    fun T _ => forestLeafCard_ge_pow n m T hm hmn hlam.le hpoly
  have hbeta_lo : ∀ T ≥ 1,
      ((1 / 16 : ℝ) ^ (n - 1) * delta / tau) * tau ^ T ≤ beta (forestLeafCard n m T hm hmn) := by
    intro T hT
    have h := hbeta T hT
    have hpow : tau ^ T = tau ^ (T - 1) * tau := by rw [← pow_succ, Nat.sub_add_cancel hT]
    rw [hpow]
    have hrew : ((1 / 16 : ℝ) ^ (n - 1) * delta / tau) * (tau ^ (T - 1) * tau) =
        (1 / 16 : ℝ) ^ (n - 1) * delta * tau ^ (T - 1) := by field_simp [htau0.ne']
    rwa [hrew]
  let ε := (Real.log lam / Real.log (1 / tau) - r) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [le_zetaLower_of_seq (kseq := fun T => forestLeafCard n m T hm hmn)
    (lam := lam) (tau := tau)
    (c0 := (1 / 16 : ℝ) ^ (n - 1) * delta / tau)
    (c1 := 1 / lam ^ n)
    hlam htau0 htau1 (by positivity) (by positivity) hk_lo hbeta_lo hbeta_lt1 ε hε] with k hk
  dsimp [ε] at hk; linarith

/-! ## 6. Shared `log 2` lower bound and the three kernel-checked witnesses -/

lemma forestLog2_le : ((693147180552 : ℕ) : ℝ) / (10 ^ 12 : ℕ) ≤ Real.log 2 := by
  have hchk : 693147180552 ≤ logAtanhLowerNat (10 ^ 12) 2 1 18 := by decide
  have hle := logAtanhLowerNat_le_log (D := 10 ^ 12) (num := 2) (den := 1)
    (by norm_num) (by norm_num) (by norm_num) 18
  have hchkR : ((693147180552 : ℕ) : ℝ) ≤ (logAtanhLowerNat (10 ^ 12) 2 1 18 : ℝ) := by exact_mod_cast hchk
  have h1 := div_le_div_of_nonneg_right hchkR (by positivity : (0 : ℝ) ≤ (10 ^ 12 : ℕ))
  have h2 := le_trans h1 hle
  simpa using h2

/-! ### 6A. `(11, 9)` sibling-coupled renewal forest (`> 0.355485`) -/

def forest11Data : PiecewiseForestData where
  n := 11
  m := 9
  H0 := 45
  G := 10 ^ 8
  cuts := ![2, 7, 9, 11, 20]
  ao := ![37161000, 37164000, 37495000, 37614000, 37624000, 37737000]
  at_ := ![37161000, 37164000, 37495000, 37614000, 37624000, 37737000]
  bo := ![36522000, 37505000, 37508000, 37503000, 37939000, 38044000]
  bt := ![36522000, 37505000, 37508000, 37503000, 37939000, 38044000]
  eNeg := ![0, 355600, 354100, 355100, 82600, 44600]

def forest11JAo : Fin 6 → ℕ :=
  ![1095373749411, 1095368712549, 1094789336324, 1094569607629, 1094550868059, 1094336150773]

def forest11JBo : Fin 6 → ℕ :=
  ![1096358553257, 1094771104165, 1094765626199, 1094774754010, 1093938783533, 1093725383658]

def forest11KMat (b1 b2 : Fin 6) : ℕ :=
  match b1.1, b2.1 with
  | 1, 0 => 1094655420270
  | 1, 1 => 1094655424130
  | 2, 1 => 1094650924477
  | 3, 2 => 1094659814453
  | 4, 3 => 1093932607359
  | 4, 4 => 1093932608012
  | 5, 4 => 1093723585379
  | 5, 5 => 1093723587513
  | _, _ => 0

theorem forest11_beta_lower_bound :
    ∀ T ≥ 1,
      (1 / 16 : ℝ) ^ 10 * (1 / 100 : ℝ) * ((822287 : ℝ) / 10 ^ 6) ^ (T - 1) ≤
        beta (forestLeafCard 11 9 T (by omega) (by omega)) := by
  have hval : validPiecewiseCheck forest11Data = true := by decide
  have htab : forestEntTableCheck forest11Data (10 ^ 12) 14
      forest11JAo forest11JAo forest11JBo forest11KMat = true := by decide
  have hcert : forestCertCheck forest11Data (10 ^ 12) 693147180552
      forest11JAo forest11JAo forest11JBo forest11KMat 822287 (10 ^ 6) 1 100 = true := by decide
  have h := forest_beta_lower_bound_of_cert (d := forest11Data) (D := 10 ^ 12) (mJ := 14)
    (l2 := 693147180552) (tN := 822287) (tD := 10 ^ 6) (dN := 1) (dD := 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hval forestLog2_le htab hcert
  intro T hT
  have hT' := h T hT
  dsimp only [forest11Data] at hT'; norm_num at hT' ⊢; exact hT'

theorem forest11_exponent_gt :
    (355485 : ℝ) / 10 ^ 6 <
      Real.log ((1072032552 : ℝ) / 10 ^ 9) / Real.log (1 / ((822287 : ℝ) / 10 ^ 6)) := by
  rw [show (1 : ℝ) / ((822287 : ℝ) / 10 ^ 6) = (10 ^ 6 : ℝ) / 822287 by norm_num]
  have h := log_ratio_gt_of_nat (D := 10 ^ 15) (rN := 355485) (rD := 10 ^ 6)
    (num1 := 1072032552) (den1 := 10 ^ 9) (num2 := 10 ^ 6) (den2 := 822287) (m1 := 8) (m2 := 10)
    (a1 := 69556427859220) (a2 := 195665796445601)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)
  norm_num at h ⊢; exact h

theorem forest11_eventually_gt (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in atTop, (355485 : ℝ) / 10 ^ 6 < zetaRatio k :=
  forest_eventually_gt_of_beta (n := 11) (m := 9) (by omega) (by omega)
    (lam := (1072032552 : ℝ) / 10 ^ 9) (tau := (822287 : ℝ) / 10 ^ 6) (delta := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    forest11_beta_lower_bound forest11_exponent_gt hbeta_lt1

/-! ### 6B. `(17, 14)` readiness-conditioned sibling forest (`> 0.3554939`) -/

def forest17Data : PiecewiseForestData where
  n := 17
  m := 14
  H0 := 70
  G := 10 ^ 8
  cuts := ![3, 11, 14, 17, 31]
  ao := ![37160000, 37160000, 37691126, 37691135, 37691118, 37674362]
  at_ := ![37165391, 37168429, 37169287, 37170355, 37171011, 37727042]
  bo := ![36516300, 37500000, 37500000, 37500000, 38063253, 38047915]
  bt := ![36520000, 37498284, 37500554, 37500945, 37502344, 37904859]
  eNeg := ![0, 354984, 353549, 353306, 352429, 357575]

def forest17JAo : Fin 6 → ℕ :=
  ![1095375427508, 1095375427508, 1094423974038, 1094423956897, 1094423989274, 1094455844263]

def forest17JAt : Fin 6 → ℕ :=
  ![1095366375818, 1095361269419, 1095359826542, 1095358030073, 1095356926381, 1094355290943]

def forest17JBo : Fin 6 → ℕ :=
  ![1096366547262, 1094780225579, 1094780225579, 1094780225579, 1093685746640, 1093717336410]

def forest17KMat (b1 b2 : Fin 6) : ℕ :=
  match b1.1, b2.1 with
  | 1, 0 => 1094668067714
  | 1, 1 => 1094668071608
  | 2, 1 => 1094664867127
  | 3, 2 => 1094664312946
  | 4, 3 => 1094662330969
  | 4, 4 => 1094662331796
  | 5, 4 => 1093890696617
  | 5, 5 => 1093891396350
  | _, _ => 0

theorem forest17_beta_lower_bound :
    ∀ T ≥ 1,
      (1 / 16 : ℝ) ^ 16 * (1 / 100 : ℝ) * ((881434007 : ℝ) / 10 ^ 9) ^ (T - 1) ≤
        beta (forestLeafCard 17 14 T (by omega) (by omega)) := by
  have hval : validPiecewiseCheck forest17Data = true := by decide
  have htab : forestEntTableCheck forest17Data (10 ^ 12) 14
      forest17JAo forest17JAt forest17JBo forest17KMat = true := by decide
  have hcert : forestCertCheck forest17Data (10 ^ 12) 693147180552
      forest17JAo forest17JAt forest17JBo forest17KMat 881434007 (10 ^ 9) 1 100 = true := by decide
  have h := forest_beta_lower_bound_of_cert (d := forest17Data) (D := 10 ^ 12) (mJ := 14)
    (l2 := 693147180552) (tN := 881434007) (tD := 10 ^ 9) (dN := 1) (dD := 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hval forestLog2_le htab hcert
  intro T hT
  have hT' := h T hT
  dsimp only [forest17Data] at hT'; norm_num at hT' ⊢; exact hT'

theorem forest17_exponent_gt :
    (3554939 : ℝ) / 10 ^ 7 <
      Real.log ((1045886822 : ℝ) / 10 ^ 9) / Real.log (1 / ((881434007 : ℝ) / 10 ^ 9)) := by
  rw [show (1 : ℝ) / ((881434007 : ℝ) / 10 ^ 9) = (10 ^ 9 : ℝ) / 881434007 by norm_num]
  have h := log_ratio_gt_of_nat (D := 10 ^ 15) (rN := 3554939) (rD := 10 ^ 7)
    (num1 := 1045886822) (den1 := 10 ^ 9) (num2 := 10 ^ 9) (den2 := 881434007) (m1 := 8) (m2 := 10)
    (a1 := 44865159023785) (a2 := 126205144382322)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)
  norm_num at h ⊢; exact h

theorem forest17_eventually_gt (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in atTop, (3554939 : ℝ) / 10 ^ 7 < zetaRatio k :=
  forest_eventually_gt_of_beta (n := 17) (m := 14) (by omega) (by omega)
    (lam := (1045886822 : ℝ) / 10 ^ 9) (tau := (881434007 : ℝ) / 10 ^ 9) (delta := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    forest17_beta_lower_bound forest17_exponent_gt hbeta_lt1

/-! ### 6C. `(28, 23)` readiness-conditioned sibling forest (`> 0.3554943`, headline lower bound) -/

def forest28Data : PiecewiseForestData where
  n := 28
  m := 23
  H0 := 112
  G := 10 ^ 8
  cuts := ![5, 18, 23, 28, 51]
  ao := ![37160000, 37160000, 37688995, 37689003, 37688990, 37679547]
  at_ := ![37163531, 37166577, 37167416, 37168436, 37169095, 37735943]
  bo := ![36518683, 37500000, 37500000, 37500000, 38066684, 38057697]
  bt := ![36520000, 37501361, 37503659, 37504033, 37505407, 37882864]
  eNeg := ![0, 355221, 353767, 353525, 352666, 391784]

def forest28JAo : Fin 6 → ℕ :=
  ![1095375427508, 1095375427508, 1094428031946, 1094428016715, 1094428041467, 1094445999786]

def forest28JAt : Fin 6 → ℕ :=
  ![1095369500234, 1095364382811, 1095362972553, 1095361257649, 1095360149451, 1094338184424]

def forest28JBo : Fin 6 → ℕ :=
  ![1096363206915, 1094780225579, 1094780225579, 1094780225579, 1093678666578, 1093697201167]

def forest28KMat (b1 b2 : Fin 6) : ℕ :=
  match b1.1, b2.1 with
  | 1, 0 => 1094662305253
  | 1, 1 => 1094662309163
  | 2, 1 => 1094659063566
  | 3, 2 => 1094658539296
  | 4, 3 => 1094656589748
  | 4, 4 => 1094656590581
  | 5, 4 => 1093911081580
  | 5, 5 => 1093911938921
  | _, _ => 0

theorem forest28_beta_lower_bound :
    ∀ T ≥ 1,
      (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) * ((926149646268 : ℝ) / 10 ^ 12) ^ (T - 1) ≤
        beta (forestLeafCard 28 23 T (by omega) (by omega)) := by
  have hval : validPiecewiseCheck forest28Data = true := by decide
  have htab : forestEntTableCheck forest28Data (10 ^ 12) 14
      forest28JAo forest28JAt forest28JBo forest28KMat = true := by decide
  have hcert : forestCertCheck forest28Data (10 ^ 12) 693147180552
      forest28JAo forest28JAt forest28JBo forest28KMat 926149646268 (10 ^ 12) 1 100 = true := by decide
  have h := forest_beta_lower_bound_of_cert (d := forest28Data) (D := 10 ^ 12) (mJ := 14)
    (l2 := 693147180552) (tN := 926149646268) (tD := 10 ^ 12) (dN := 1) (dD := 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hval forestLog2_le htab hcert
  intro T hT
  have hT' := h T hT
  dsimp only [forest28Data] at hT'; norm_num at hT' ⊢; exact hT'

theorem forest28_exponent_gt :
    (3554943 : ℝ) / 10 ^ 7 <
      Real.log ((10276486495415 : ℝ) / 10 ^ 13) /
        Real.log (1 / ((926149646268 : ℝ) / 10 ^ 12)) := by
  rw [show (1 : ℝ) / ((926149646268 : ℝ) / 10 ^ 12) = (10 ^ 12 : ℝ) / 926149646268 by norm_num]
  have h := log_ratio_gt_of_nat (D := 10 ^ 15) (rN := 3554943) (rD := 10 ^ 7)
    (num1 := 10276486495415) (den1 := 10 ^ 13) (num2 := 10 ^ 12) (den2 := 926149646268)
    (m1 := 8) (m2 := 10) (a1 := 27273328011014) (a2 := 76719452351619)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)
  norm_num at h ⊢; exact h

theorem forest28_eventually_gt (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in atTop, (3554943 : ℝ) / 10 ^ 7 < zetaRatio k :=
  forest_eventually_gt_of_beta (n := 28) (m := 23) (by omega) (by omega)
    (lam := (10276486495415 : ℝ) / 10 ^ 13) (tau := (926149646268 : ℝ) / 10 ^ 12) (delta := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    forest28_beta_lower_bound forest28_exponent_gt hbeta_lt1

/-- Strict disproof separation: `fgkEta < 0.3554943`. -/
theorem fgkEta_lt_forest28 : fgkEta < (3554943 : ℝ) / 10 ^ 7 := by
  have h := fgkEta_lt; linarith

end EqualSumsRandomSets
