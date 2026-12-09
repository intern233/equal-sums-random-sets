import EqualSumsRandomSets.RenewalPathFlag
import EqualSumsRandomSets.LogBounds
import EqualSumsRandomSets.FGKConstant
import EqualSumsRandomSets.LimitExistence

/-!
# Kernel-Checked Renewal-Path Certificates and Refutation of FGK Conjecture 1

Provides fast fixed-denominator `ℕ` evaluators for powers, `log`, and ternary entropy
(verified purely in Lean's kernel via `decide`, with zero `native_decide`), and applies
them to `rp_beta_lower_bound` to establish:
1. **Direct refutation of FGK Conjecture 1** via the 4-state loop flag `(a = 3, b = 4)`:
   `β_{k_n} ≥ (1/16)^3 * (1/50) * (57/100)^(n - 1)` with `k_n ≥ lam4^n / lam4^3`,
   `lam4 = 122074 / 100000`, and `fgkEta < 3534 / 10000 < 3548 / 10000 < log lam4 / log (100/57)`.
2. **Improved renewal-path bound** `(a = 14, b = 17)`:
   `β_{k_n} ≥ (1/16)^16 * 10^(-10) * (88138623/10^8)^(n - 1)` with `k_n ≥ lam17^n / lam17^16`,
   `lam17 = 1045886822 / 10^9`, and `355341 / 10^6 < log lam17 / log (10^8 / 88138623)`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Fixed-denominator `ℕ` power, logarithm, and ternary-entropy evaluators -/

/-- Floor-rounded `(num / den)^k * D` in `ℕ`. -/
def powFloorNat (D num den : ℕ) : ℕ → ℕ
  | 0 => D
  | k + 1 => (powFloorNat D num den k * num) / den

/-- Ceiling-rounded `(num / den)^k * D` in `ℕ`. -/
def powCeilNat (D num den : ℕ) : ℕ → ℕ
  | 0 => D
  | k + 1 => (powCeilNat D num den k * num + den - 1) / den

lemma nat_div_cast_le (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

lemma le_nat_ceil_div_cast (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    rw [mul_comm] at hmod
    omega
  exact_mod_cast h1

lemma powFloorNat_le (D num den : ℕ) (hD : 0 < D) (hden : 0 < den) :
    ∀ k : ℕ, (powFloorNat D num den k : ℝ) / D ≤ ((num : ℝ) / den) ^ k := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  intro k
  induction k with
  | zero => simp [powFloorNat, div_self (ne_of_gt hD')]
  | succ k ih =>
    simp only [powFloorNat]
    calc (((powFloorNat D num den k * num) / den : ℕ) : ℝ) / D
        ≤ ((powFloorNat D num den k * num : ℕ) : ℝ) / den / D :=
          div_le_div_of_nonneg_right (nat_div_cast_le _ _ hden) hD'.le
      _ = ((powFloorNat D num den k : ℝ) / D) * ((num : ℝ) / den) := by push_cast; ring
      _ ≤ ((num : ℝ) / den) ^ k * ((num : ℝ) / den) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((num : ℝ) / den) ^ (k + 1) := by rw [pow_succ]

lemma le_powCeilNat (D num den : ℕ) (hD : 0 < D) (hden : 0 < den) :
    ∀ k : ℕ, ((num : ℝ) / den) ^ k ≤ (powCeilNat D num den k : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  intro k
  induction k with
  | zero => simp [powCeilNat, div_self (ne_of_gt hD')]
  | succ k ih =>
    simp only [powCeilNat]
    calc ((num : ℝ) / den) ^ (k + 1)
        = ((num : ℝ) / den) ^ k * ((num : ℝ) / den) := by rw [pow_succ]
      _ ≤ ((powCeilNat D num den k : ℝ) / D) * ((num : ℝ) / den) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((powCeilNat D num den k * num : ℕ) : ℝ) / den / D := by push_cast; ring
      _ ≤ (((powCeilNat D num den k * num + den - 1) / den : ℕ) : ℝ) / D :=
          div_le_div_of_nonneg_right (le_nat_ceil_div_cast _ _ hden) hD'.le

/-- Fixed-denominator `ℕ` lower bound for `log (num / den)` (`den ≤ num`) via `m` atanh terms. -/
def logAtanhLowerNatAux (D zN zD : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m + 1, i, acc =>
    let zPow := powFloorNat D zN zD (2 * i + 1)
    logAtanhLowerNatAux D zN zD m (i + 1) (acc + (2 * zPow) / (2 * i + 1))

def logAtanhLowerNat (D num den m : ℕ) : ℕ :=
  logAtanhLowerNatAux D (num - den) (num + den) m 0 0

lemma logAtanhLowerNatAux_eq (D zN zD : ℕ) :
    ∀ m i acc,
      logAtanhLowerNatAux D zN zD m i acc =
        acc + ∑ j ∈ Finset.range m, (2 * powFloorNat D zN zD (2 * (i + j) + 1)) / (2 * (i + j) + 1) := by
  intro m
  induction m with
  | zero => intro i acc; simp [logAtanhLowerNatAux]
  | succ m ih =>
    intro i acc
    simp only [logAtanhLowerNatAux, ih (i + 1)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∑ j ∈ Finset.range m,
          (2 * powFloorNat D zN zD (2 * (i + 1 + j) + 1)) / (2 * (i + 1 + j) + 1) =
        ∑ j ∈ Finset.range m,
          (2 * powFloorNat D zN zD (2 * (i + (j + 1)) + 1)) / (2 * (i + (j + 1)) + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have : i + 1 + j = i + (j + 1) := by omega
      rw [this]
    rw [hshift]; omega

lemma logAtanhLowerNat_le_log {D num den : ℕ} (hD : 0 < D) (hden : 0 < den) (hle : den ≤ num)
    (m : ℕ) :
    (logAtanhLowerNat D num den m : ℝ) / D ≤ Real.log ((num : ℝ) / den) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 : (1 : ℝ) ≤ (num : ℝ) / den := by rw [one_le_div hden']; exact_mod_cast hle
  have hz_eq : ((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) =
      ((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add]
    have hne : (den : ℝ) ≠ 0 := ne_of_gt hden'
    have hne2 : (num : ℝ) + den ≠ 0 := by positivity
    field_simp [hne, hne2]
  have hsum_le : (logAtanhLowerNat D num den m : ℝ) / D ≤ logAtanhLower ((num : ℝ) / den) m := by
    unfold logAtanhLowerNat logAtanhLower
    rw [logAtanhLowerNatAux_eq, zero_add, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Nat.zero_add]
    have hi_pos : 0 < 2 * i + 1 := by omega
    have hdiv : (((2 * powFloorNat D (num - den) (num + den) (2 * i + 1)) / (2 * i + 1) : ℕ) : ℝ) ≤
        (2 * (powFloorNat D (num - den) (num + den) (2 * i + 1) : ℝ)) / ((2 * i + 1 : ℕ) : ℝ) := by
      have := nat_div_cast_le (2 * powFloorNat D (num - den) (num + den) (2 * i + 1)) (2 * i + 1) hi_pos
      simpa [Nat.cast_mul] using this
    have hpow := powFloorNat_le D (num - den) (num + den) hD (by omega) (2 * i + 1)
    rw [hz_eq]
    calc (((2 * powFloorNat D (num - den) (num + den) (2 * i + 1)) / (2 * i + 1) : ℕ) : ℝ) / D
        ≤ (2 * (powFloorNat D (num - den) (num + den) (2 * i + 1) : ℝ)) / ((2 * i + 1 : ℕ) : ℝ) / D :=
          div_le_div_of_nonneg_right hdiv hD'.le
      _ = 2 * ((powFloorNat D (num - den) (num + den) (2 * i + 1) : ℝ) / D) / ((2 * i + 1 : ℕ) : ℝ) := by
          ring
      _ ≤ 2 * (((num - den : ℕ) : ℝ) / ((num + den : ℕ) : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = _ := by ring
  exact le_trans hsum_le (logAtanhLower_le_log h1 m)

/-- Fixed-denominator `ℕ` upper bound for `log (num / den)` (`den ≤ num`) via `m` atanh terms. -/
def logAtanhUpperNatAux (D zN zD : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m + 1, i, acc =>
    let zPow := powCeilNat D zN zD (2 * i + 1)
    logAtanhUpperNatAux D zN zD m (i + 1) (acc + (2 * zPow + (2 * i + 1) - 1) / (2 * i + 1))

def logAtanhUpperNat (D num den m : ℕ) : ℕ :=
  let zN := num - den
  let zD := num + den
  let main := logAtanhUpperNatAux D zN zD m 0 0
  let zPow := powCeilNat D zN zD (2 * m + 1)
  let tailDen := (2 * m + 1) * (zD * zD - zN * zN)
  let tail := (2 * zPow * (zD * zD) + tailDen - 1) / tailDen
  main + tail

lemma logAtanhUpperNatAux_eq (D zN zD : ℕ) :
    ∀ m i acc,
      logAtanhUpperNatAux D zN zD m i acc =
        acc + ∑ j ∈ Finset.range m,
          (2 * powCeilNat D zN zD (2 * (i + j) + 1) + (2 * (i + j) + 1) - 1) / (2 * (i + j) + 1) := by
  intro m
  induction m with
  | zero => intro i acc; simp [logAtanhUpperNatAux]
  | succ m ih =>
    intro i acc
    simp only [logAtanhUpperNatAux, ih (i + 1)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∑ j ∈ Finset.range m,
          (2 * powCeilNat D zN zD (2 * (i + 1 + j) + 1) + (2 * (i + 1 + j) + 1) - 1) /
            (2 * (i + 1 + j) + 1) =
        ∑ j ∈ Finset.range m,
          (2 * powCeilNat D zN zD (2 * (i + (j + 1)) + 1) + (2 * (i + (j + 1)) + 1) - 1) /
            (2 * (i + (j + 1)) + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have : i + 1 + j = i + (j + 1) := by omega
      rw [this]
    rw [hshift]; omega

lemma log_le_logAtanhUpperNat {D num den : ℕ} (hD : 0 < D) (hden : 0 < den) (hle : den ≤ num)
    (m : ℕ) :
    Real.log ((num : ℝ) / den) ≤ (logAtanhUpperNat D num den m : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 : (1 : ℝ) ≤ (num : ℝ) / den := by rw [one_le_div hden']; exact_mod_cast hle
  set zN := num - den
  set zD := num + den
  have hzD_pos : 0 < zD := by omega
  have hzlt : zN < zD := by omega
  have hz_eq : ((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) = (zN : ℝ) / (zD : ℝ) := by
    dsimp [zN, zD]
    rw [Nat.cast_sub hle, Nat.cast_add]
    have hne : (den : ℝ) ≠ 0 := ne_of_gt hden'
    have hne2 : (num : ℝ) + den ≠ 0 := by positivity
    field_simp [hne, hne2]
  have hmain : logAtanhLower ((num : ℝ) / den) m ≤
      (logAtanhUpperNatAux D zN zD m 0 0 : ℝ) / D := by
    unfold logAtanhLower
    rw [hz_eq, logAtanhUpperNatAux_eq, zero_add, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Nat.zero_add]
    have hi_pos : 0 < 2 * i + 1 := by omega
    have hpow := le_powCeilNat D zN zD hD hzD_pos (2 * i + 1)
    have hceil := le_nat_ceil_div_cast (2 * powCeilNat D zN zD (2 * i + 1)) (2 * i + 1) hi_pos
    calc 2 * (((zN : ℝ) / zD) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
        ≤ 2 * (((powCeilNat D zN zD (2 * i + 1) : ℝ) / D) / ((2 * i + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hpow (by positivity)
      _ = ((2 * powCeilNat D zN zD (2 * i + 1) : ℕ) : ℝ) / ((2 * i + 1 : ℕ) : ℝ) / D := by
          push_cast; ring
      _ ≤ (((2 * powCeilNat D zN zD (2 * i + 1) + (2 * i + 1) - 1) / (2 * i + 1) : ℕ) : ℝ) / D :=
          div_le_div_of_nonneg_right hceil hD'.le
  have htail_den_pos : 0 < (2 * m + 1) * (zD * zD - zN * zN) := by
    have hsq : zN * zN < zD * zD := Nat.mul_lt_mul'' hzlt hzlt
    exact Nat.mul_pos (by omega) (by omega)
  have htail : 2 * ((zN : ℝ) / zD) ^ (2 * m + 1) /
        (((2 * m + 1 : ℕ) : ℝ) * (1 - ((zN : ℝ) / zD) ^ 2)) ≤
      (((2 * powCeilNat D zN zD (2 * m + 1) * (zD * zD) +
        (2 * m + 1) * (zD * zD - zN * zN) - 1) /
        ((2 * m + 1) * (zD * zD - zN * zN)) : ℕ) : ℝ) / D := by
    have hpow := le_powCeilNat D zN zD hD hzD_pos (2 * m + 1)
    have h1z : (0 : ℝ) < 1 - ((zN : ℝ) / zD) ^ 2 := by
      have hlt : (zN : ℝ) / zD < 1 := by rw [div_lt_one (by exact_mod_cast hzD_pos)]; exact_mod_cast hzlt
      have hnn : 0 ≤ (zN : ℝ) / zD := by positivity
      nlinarith
    have hrew : (1 : ℝ) - ((zN : ℝ) / zD) ^ 2 = ((zD * zD - zN * zN : ℕ) : ℝ) / ((zD * zD : ℕ) : ℝ) := by
      have hsq : zN * zN ≤ zD * zD := le_of_lt (Nat.mul_lt_mul'' hzlt hzlt)
      rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_mul]
      have hzD' : (zD : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hzD_pos
      field_simp [hzD']
    have hceil := le_nat_ceil_div_cast
      (2 * powCeilNat D zN zD (2 * m + 1) * (zD * zD))
      ((2 * m + 1) * (zD * zD - zN * zN)) htail_den_pos
    calc 2 * ((zN : ℝ) / zD) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - ((zN : ℝ) / zD) ^ 2))
        ≤ 2 * ((powCeilNat D zN zD (2 * m + 1) : ℝ) / D) /
            (((2 * m + 1 : ℕ) : ℝ) * (1 - ((zN : ℝ) / zD) ^ 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = ((2 * powCeilNat D zN zD (2 * m + 1) * (zD * zD) : ℕ) : ℝ) /
            (((2 * m + 1) * (zD * zD - zN * zN) : ℕ) : ℝ) / D := by
          rw [hrew]
          have hsub_ne : ((zD * zD - zN * zN : ℕ) : ℝ) ≠ 0 := by
            have hsq : zN * zN < zD * zD := Nat.mul_lt_mul'' hzlt hzlt
            exact_mod_cast (show zD * zD - zN * zN ≠ 0 by omega)
          have hzD2_ne : ((zD * zD : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (show zD * zD ≠ 0 by positivity)
          have h2m_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD'
          push_cast
          field_simp [hsub_ne, hzD2_ne, h2m_ne, hD_ne]
      _ ≤ _ := div_le_div_of_nonneg_right hceil hD'.le
  have hup := log_le_logAtanhUpper h1 m
  unfold logAtanhUpper at hup
  rw [hz_eq] at hup
  unfold logAtanhUpperNat
  rw [Nat.cast_add, add_div]
  exact le_trans hup (add_le_add hmain htail)

/-- Generic kernel-friendly ratio comparison: `rN / rD < log(num1/den1) / log(num2/den2)`. -/
lemma log_ratio_gt_of_nat {D rN rD num1 den1 num2 den2 m1 m2 a1 a2 : ℕ}
    (hD : 0 < D) (hd1 : 0 < den1) (hl1 : den1 ≤ num1) (hd2 : 0 < den2) (hl2 : den2 < num2)
    (hrD : 0 < rD)
    (h1 : a1 ≤ logAtanhLowerNat D num1 den1 m1)
    (h2 : logAtanhUpperNat D num2 den2 m2 ≤ a2)
    (hchk : rN * a2 < rD * a1) :
    (rN : ℝ) / rD < Real.log ((num1 : ℝ) / den1) / Real.log ((num2 : ℝ) / den2) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hrD' : (0 : ℝ) < rD := by exact_mod_cast hrD
  have hden_pos : 0 < Real.log ((num2 : ℝ) / den2) :=
    Real.log_pos (by rw [one_lt_div (by exact_mod_cast hd2)]; exact_mod_cast hl2)
  have hnum_lo : (a1 : ℝ) / D ≤ Real.log ((num1 : ℝ) / den1) :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) hD'.le)
      (logAtanhLowerNat_le_log hD hd1 hl1 m1)
  have hden_hi : Real.log ((num2 : ℝ) / den2) ≤ (a2 : ℝ) / D :=
    le_trans (log_le_logAtanhUpperNat hD hd2 hl2.le m2)
      (div_le_div_of_nonneg_right (by exact_mod_cast h2) hD'.le)
  have hreal : (rN : ℝ) * a2 < (rD : ℝ) * a1 := by exact_mod_cast hchk
  rw [div_lt_div_iff₀ hrD' hden_pos]
  calc (rN : ℝ) * Real.log ((num2 : ℝ) / den2)
      ≤ (rN : ℝ) * ((a2 : ℝ) / D) := mul_le_mul_of_nonneg_left hden_hi (by positivity)
    _ < (rD : ℝ) * ((a1 : ℝ) / D) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_lt_div_of_pos_right hreal hD'
    _ ≤ (rD : ℝ) * Real.log ((num1 : ℝ) / den1) :=
        mul_le_mul_of_nonneg_left hnum_lo (by positivity)
    _ = Real.log ((num1 : ℝ) / den1) * (rD : ℝ) := mul_comm _ _

/-- Fixed-denominator `ℕ` lower bound for `ternaryEnt (pN / pD)` (`0 < pN < pD`). -/
def ternaryEntLowerNat (D pN pD m : ℕ) : ℕ :=
  let la := logAtanhLowerNat D pD pN m
  let lb := logAtanhLowerNat D (2 * pD) (pD - pN) m
  (pN * la + (pD - pN) * lb) / pD

lemma ternaryEntLowerNat_le {D pN pD : ℕ} (hD : 0 < D) (hp0 : 0 < pN) (hp1 : pN < pD) (m : ℕ) :
    (ternaryEntLowerNat D pN pD m : ℝ) / D ≤ ternaryEnt ((pN : ℝ) / pD) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpD' : (0 : ℝ) < pD := by exact_mod_cast (show 0 < pD by omega)
  have hp_pos : (0 : ℝ) < (pN : ℝ) / pD := by positivity
  have hp_lt1 : (pN : ℝ) / pD < 1 := (div_lt_one hpD').mpr (by exact_mod_cast hp1)
  have h1p_pos : (0 : ℝ) < (1 - (pN : ℝ) / pD) / 2 := by linarith
  have htern : ternaryEnt ((pN : ℝ) / pD) =
      ((pN : ℝ) / pD) * Real.log ((pD : ℝ) / pN) +
      (1 - (pN : ℝ) / pD) * Real.log ((2 * pD : ℝ) / ((pD - pN : ℕ) : ℝ)) := by
    unfold ternaryEnt shannonTerm
    rw [if_neg (not_le.mpr hp_pos), if_neg (not_le.mpr h1p_pos)]
    have hlog1 : -Real.log ((pN : ℝ) / pD) = Real.log ((pD : ℝ) / pN) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : -Real.log ((1 - (pN : ℝ) / pD) / 2) =
        Real.log ((2 * pD : ℝ) / ((pD - pN : ℕ) : ℝ)) := by
      rw [← Real.log_inv, inv_div]
      congr 1
      rw [Nat.cast_sub hp1.le]
      have hpD_ne : (pD : ℝ) ≠ 0 := ne_of_gt hpD'
      have hlt_r : (pN : ℝ) < pD := by exact_mod_cast hp1
      have hsub_ne : (pD : ℝ) - pN ≠ 0 := by linarith
      field_simp [hpD_ne, hsub_ne]
    calc -((pN : ℝ) / pD) * Real.log ((pN : ℝ) / pD) +
          2 * (-((1 - (pN : ℝ) / pD) / 2) * Real.log ((1 - (pN : ℝ) / pD) / 2))
        = ((pN : ℝ) / pD) * (-Real.log ((pN : ℝ) / pD)) +
          (1 - (pN : ℝ) / pD) * (-Real.log ((1 - (pN : ℝ) / pD) / 2)) := by ring
      _ = _ := by rw [hlog1, hlog2]
  have hla := logAtanhLowerNat_le_log hD hp0 hp1.le m
  have hlb := logAtanhLowerNat_le_log hD (show 0 < pD - pN by omega) (show pD - pN ≤ 2 * pD by omega) m
  have hsub_eq : (1 : ℝ) - (pN : ℝ) / pD = ((pD - pN : ℕ) : ℝ) / pD := by
    rw [Nat.cast_sub hp1.le]; field_simp [ne_of_gt hpD']
  rw [htern, hsub_eq]
  unfold ternaryEntLowerNat
  have hdiv := nat_div_cast_le
    (pN * logAtanhLowerNat D pD pN m + (pD - pN) * logAtanhLowerNat D (2 * pD) (pD - pN) m) pD (by omega)
  calc (((pN * logAtanhLowerNat D pD pN m + (pD - pN) * logAtanhLowerNat D (2 * pD) (pD - pN) m) / pD : ℕ) : ℝ) / D
      ≤ ((pN * logAtanhLowerNat D pD pN m + (pD - pN) * logAtanhLowerNat D (2 * pD) (pD - pN) m : ℕ) : ℝ) / pD / D :=
        div_le_div_of_nonneg_right hdiv hD'.le
    _ = ((pN : ℝ) / pD) * ((logAtanhLowerNat D pD pN m : ℝ) / D) +
        (((pD - pN : ℕ) : ℝ) / pD) * ((logAtanhLowerNat D (2 * pD) (pD - pN) m : ℝ) / D) := by
        push_cast; ring
    _ ≤ ((pN : ℝ) / pD) * Real.log ((pD : ℝ) / pN) +
        (((pD - pN : ℕ) : ℝ) / pD) * Real.log ((2 * pD : ℝ) / ((pD - pN : ℕ) : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hla (by positivity))
          (mul_le_mul_of_nonneg_left (by simpa [Nat.cast_mul] using hlb) (by positivity))

/-! ## 2. Fast `O(m/a)` semigroup counter and renewal-path certificate soundness -/

/-- Fast `O(k / a)` membership test for `k ∈ ⟨a, b⟩`. -/
def inSemigroupFast (a b k : ℕ) : Bool :=
  (List.range (k / a + 1)).any fun i => decide ((k - i * a) % b = 0)

lemma inSemigroupFast_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    inSemigroupFast a b k = inSemigroup a b k := by
  apply Bool.eq_iff_iff.mpr
  rw [inSemigroup_iff a b k ha hb]
  unfold inSemigroupFast
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hmod⟩
    have hle : i * a ≤ k := by
      have hi' : i ≤ k / a := by omega
      exact le_trans (Nat.mul_le_mul_right a hi') (Nat.div_mul_le_self k a)
    refine ⟨i, (k - i * a) / b, ?_⟩
    have hdiv := Nat.div_add_mod (k - i * a) b
    rw [hmod, add_zero, mul_comm] at hdiv
    omega
  · rintro ⟨i, j, h⟩
    have hi : i ≤ k / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    refine ⟨i, by omega, ?_⟩
    have hsub : k - i * a = j * b := by omega
    rw [hsub, Nat.mul_mod_left]

/-- Fast `List.length`-based semigroup counter matching `semigroupCount`. -/
def semigroupCountFast (a b : ℕ) (m : ℤ) : ℕ :=
  if m < 0 then 0
  else ((List.range (m.toNat + 1)).filter (fun k => inSemigroupFast a b k)).length

lemma semigroupCountFast_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℤ) :
    semigroupCountFast a b m = semigroupCount a b m := by
  unfold semigroupCountFast semigroupCount
  split_ifs with hm
  · rfl
  · have hfn : (fun k => inSemigroupFast a b k) = (fun k => inSemigroup a b k) :=
      funext (inSemigroupFast_eq ha hb)
    rw [hfn]
    have hnodup : (List.range (m.toNat + 1)).Nodup := List.nodup_range
    have hfin : (Finset.range (m.toNat + 1)).filter (fun k => inSemigroup a b k) =
        ((List.range (m.toNat + 1)).filter (fun k => inSemigroup a b k)).toFinset := by
      ext k; simp
    rw [hfin, List.toFinset_card_of_nodup (hnodup.filter _)]

lemma semigroupCount_sub_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (ℓ : ℕ) :
    semigroupCount a b ((ℓ : ℤ) - a) ≤ semigroupCount a b ℓ - 1 ∧
    semigroupCount a b ((ℓ : ℤ) - b) ≤ semigroupCount a b ℓ - 1 := by
  have hb1 : 1 ≤ b := by omega
  have hcard_pos : ((Finset.range (ℓ + 1)).filter (fun k => 0 < k ∧ inSemigroup a b k)).card =
      semigroupCount a b ℓ - 1 := by
    unfold semigroupCount
    rw [if_neg (by omega)]
    have hsp : (Finset.range (ℓ + 1)).filter (fun k => inSemigroup a b k) =
        insert 0 ((Finset.range (ℓ + 1)).filter (fun k => 0 < k ∧ inSemigroup a b k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hp, h2⟩
      · rintro (rfl | ⟨h1, _, h2⟩)
        · exact ⟨by omega, inSemigroup_zero a b ha hb1⟩
        · exact ⟨h1, h2⟩
    rw [show (ℓ : ℤ).toNat = ℓ from rfl, hsp, Finset.card_insert_of_notMem (by simp), Nat.add_sub_cancel]
  constructor
  · rw [← hcard_pos]
    unfold semigroupCount
    split_ifs with h
    · exact Nat.zero_le _
    · refine Finset.card_le_card_of_injOn (fun k => k + a) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨by omega, by omega, (inSemigroup_pos_iff a b (k + a) ha hb1 (by omega)).mpr ?_⟩
        exact Or.inl ⟨by omega, by simpa using hk.2⟩
      · intro k₁ _ k₂ _ heq; dsimp at heq; omega
  · rw [← hcard_pos]
    unfold semigroupCount
    split_ifs with h
    · exact Nat.zero_le _
    · refine Finset.card_le_card_of_injOn (fun k => k + b) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨by omega, by omega, (inSemigroup_pos_iff a b (k + b) ha hb1 (by omega)).mpr ?_⟩
        exact Or.inr ⟨by omega, by simpa using hk.2⟩
      · intro k₁ _ k₂ _ heq; dsimp at heq; omega

/-- Fixed-denominator `ℕ` lower bound on `rpLagEnt a b (pN / pD) ℓ` using fast semigroup counts. -/
def rpLagEntLoNat (a b D pN pD l2 hs ℓ : ℕ) : ℕ :=
  let na := semigroupCountFast a b ((ℓ : ℤ) - a)
  let nb := semigroupCountFast a b ((ℓ : ℤ) - b)
  let nc := semigroupCountFast a b ℓ - 1
  let c1 := (powFloorNat D pN pD na + powFloorNat D pN pD nb) - 2 * powCeilNat D pN pD nc
  (c1 * l2 + powFloorNat D pN pD nc * hs) / D

lemma rpLagEntLoNat_le {a b D pN pD l2 hs : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hD : 0 < D) (hp0 : 0 < pN) (hp1 : pN < pD)
    (hl2 : (l2 : ℝ) / D ≤ Real.log 2)
    (hhs : (hs : ℝ) / D ≤ ternaryEnt ((pN : ℝ) / pD)) (ℓ : ℕ) :
    (rpLagEntLoNat a b D pN pD l2 hs ℓ : ℝ) / D ≤ rpLagEnt a b ((pN : ℝ) / pD) ℓ := by
  have hb1 : 1 ≤ b := by omega
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpD_pos : 0 < pD := by omega
  set p : ℝ := (pN : ℝ) / pD
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by rw [div_lt_one (by exact_mod_cast hpD_pos)]; exact_mod_cast hp1
  set na := semigroupCount a b ((ℓ : ℤ) - a)
  set nb := semigroupCount a b ((ℓ : ℤ) - b)
  set nc := semigroupCount a b ℓ - 1
  have hna_eq : semigroupCountFast a b ((ℓ : ℤ) - a) = na := semigroupCountFast_eq ha hb1 _
  have hnb_eq : semigroupCountFast a b ((ℓ : ℤ) - b) = nb := semigroupCountFast_eq ha hb1 _
  have hnc_eq : semigroupCountFast a b ℓ - 1 = nc := by rw [semigroupCountFast_eq ha hb1]
  have ⟨hna, hnb⟩ := semigroupCount_sub_le ha hab ℓ
  have hpow_a := powFloorNat_le D pN pD hD hpD_pos na
  have hpow_b := powFloorNat_le D pN pD hD hpD_pos nb
  have hpow_c_lo := powFloorNat_le D pN pD hD hpD_pos nc
  have hpow_c_hi := le_powCeilNat D pN pD hD hpD_pos nc
  have hc1_nn : 0 ≤ p ^ na + p ^ nb - 2 * p ^ nc := by
    have h1 : p ^ nc ≤ p ^ na := pow_le_pow_of_le_one hp_pos.le hp_lt1.le hna
    have h2 : p ^ nc ≤ p ^ nb := pow_le_pow_of_le_one hp_pos.le hp_lt1.le hnb
    linarith
  set c1 : ℕ := (powFloorNat D pN pD na + powFloorNat D pN pD nb) - 2 * powCeilNat D pN pD nc
  have hc1_le : (c1 : ℝ) / D ≤ p ^ na + p ^ nb - 2 * p ^ nc := by
    by_cases hsub : 2 * powCeilNat D pN pD nc ≤ powFloorNat D pN pD na + powFloorNat D pN pD nb
    · have : (c1 : ℝ) = (powFloorNat D pN pD na : ℝ) + (powFloorNat D pN pD nb : ℝ) -
          2 * (powCeilNat D pN pD nc : ℝ) := by
        dsimp [c1]; rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul]; norm_num
      rw [this, sub_div, add_div, mul_div_assoc]; linarith [add_le_add hpow_a hpow_b, hpow_c_hi]
    · have hc0 : c1 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
      rw [hc0, Nat.cast_zero, zero_div]; exact hc1_nn
  have hterm1 : ((c1 : ℝ) / D) * ((l2 : ℝ) / D) ≤ (p ^ na + p ^ nb - 2 * p ^ nc) * Real.log 2 :=
    mul_le_mul hc1_le hl2 (by positivity) hc1_nn
  have hterm2 : ((powFloorNat D pN pD nc : ℝ) / D) * ((hs : ℝ) / D) ≤ p ^ nc * ternaryEnt p :=
    mul_le_mul hpow_c_lo hhs (by positivity) (by positivity)
  unfold rpLagEntLoNat rpLagEnt
  rw [hna_eq, hnb_eq, hnc_eq]
  have hdiv := nat_div_cast_le (c1 * l2 + powFloorNat D pN pD nc * hs) D hD
  calc (((c1 * l2 + powFloorNat D pN pD nc * hs) / D : ℕ) : ℝ) / D
      ≤ ((c1 * l2 + powFloorNat D pN pD nc * hs : ℕ) : ℝ) / D / D :=
        div_le_div_of_nonneg_right hdiv hD'.le
    _ = ((c1 : ℝ) / D) * ((l2 : ℝ) / D) + ((powFloorNat D pN pD nc : ℝ) / D) * ((hs : ℝ) / D) := by
        push_cast; ring
    _ ≤ (p ^ na + p ^ nb - 2 * p ^ nc) * Real.log 2 + p ^ nc * ternaryEnt p :=
        add_le_add hterm1 hterm2

/-- Tail-recursive `ℕ` certificate checker verifying all interior, terminal, and tail budgets
for `L = 1, …, L0` in pure kernel arithmetic. -/
def rpCertLoop (a b D pN pD tN tD dN dD l2 hs : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, running, _ => decide (D < running)
  | ℓ, rem + 1, running, tauLo =>
    let hLo := rpLagEntLoNat a b D pN pD l2 hs ℓ
    let tauH := (tauLo * hLo) / D
    let termLo := (tauH * (dD - dN)) / dD
    let stepLo := (tauH * (tD - tN)) / tD
    let running' := running + stepLo
    let tauLo' := (tauLo * tN) / tD
    decide (D < running + termLo) &&
    decide (D < running' + tauLo') &&
    rpCertLoop a b D pN pD tN tD dN dD l2 hs (ℓ + 1) rem running' tauLo'

lemma rpCertLoop_sound {a b D pN pD tN tD dN dD l2 hs : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hD : 0 < D)
    (hp0 : 0 < pN) (hp1 : pN < pD)
    (ht0 : 0 < tN) (ht1 : tN < tD)
    (hd0 : 0 < dN) (hd1 : dN < dD)
    (hl2 : (l2 : ℝ) / D ≤ Real.log 2)
    (hhs : (hs : ℝ) / D ≤ ternaryEnt ((pN : ℝ) / pD)) :
    ∀ (rem ℓ running tauLo : ℕ),
      (running : ℝ) / D ≤ rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) ℓ →
      (tauLo : ℝ) / D ≤ ((tN : ℝ) / tD) ^ ℓ →
      rpCertLoop a b D pN pD tN tD dN dD l2 hs ℓ rem running tauLo = true →
      1 < rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) (ℓ + rem) ∧
      (∀ L : ℕ, ℓ + 1 ≤ L → L ≤ ℓ + rem →
        1 - ((tN : ℝ) / tD) ^ L < rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) L) ∧
      (∀ L : ℕ, ℓ + 1 ≤ L → L ≤ ℓ + rem →
        1 < rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) (L - 1) +
          (1 - (dN : ℝ) / dD) * ((tN : ℝ) / tD) ^ (L - 1) * rpLagEnt a b ((pN : ℝ) / pD) (L - 1)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have htD_pos : 0 < tD := by omega
  have hdD_pos : 0 < dD := by omega
  intro rem
  induction rem with
  | zero =>
    intro ℓ running tauLo hrun _ hchk
    simp only [rpCertLoop, decide_eq_true_eq] at hchk
    have h1 : (1 : ℝ) < (running : ℝ) / D := by
      rw [one_lt_div hD']; exact_mod_cast hchk
    refine ⟨by simpa using lt_of_lt_of_le h1 hrun, fun L h1 h2 => by omega, fun L h1 h2 => by omega⟩
  | succ rem ih =>
    intro ℓ running tauLo hrun htau hchk
    simp only [rpCertLoop, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hterm_ok, hint_ok⟩, hnext⟩
    set hLo := rpLagEntLoNat a b D pN pD l2 hs ℓ
    set tauH := (tauLo * hLo) / D
    set termLo := (tauH * (dD - dN)) / dD
    set stepLo := (tauH * (tD - tN)) / tD
    set running' := running + stepLo
    set tauLo' := (tauLo * tN) / tD
    have hh_le : (hLo : ℝ) / D ≤ rpLagEnt a b ((pN : ℝ) / pD) ℓ :=
      rpLagEntLoNat_le ha hab hD hp0 hp1 hl2 hhs ℓ
    have htauH_le : (tauH : ℝ) / D ≤ ((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ := by
      have hdiv := nat_div_cast_le (tauLo * hLo) D hD
      calc (tauH : ℝ) / D
          ≤ ((tauLo * hLo : ℕ) : ℝ) / D / D := div_le_div_of_nonneg_right hdiv hD'.le
        _ = ((tauLo : ℝ) / D) * ((hLo : ℝ) / D) := by push_cast; ring
        _ ≤ ((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ :=
            mul_le_mul htau hh_le (by positivity) (by positivity)
    have hterm_le : (termLo : ℝ) / D ≤
        (1 - (dN : ℝ) / dD) * ((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ := by
      have hdiv := nat_div_cast_le (tauH * (dD - dN)) dD hdD_pos
      have h1d : ((dD - dN : ℕ) : ℝ) / dD = 1 - (dN : ℝ) / dD := by
        rw [Nat.cast_sub hd1.le]; field_simp [show (dD : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hdD_pos]
      calc (termLo : ℝ) / D
          ≤ ((tauH * (dD - dN) : ℕ) : ℝ) / dD / D := div_le_div_of_nonneg_right hdiv hD'.le
        _ = (((dD - dN : ℕ) : ℝ) / dD) * ((tauH : ℝ) / D) := by push_cast; ring
        _ = (1 - (dN : ℝ) / dD) * ((tauH : ℝ) / D) := by rw [h1d]
        _ ≤ (1 - (dN : ℝ) / dD) * (((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ) := by
            have hnn : 0 ≤ 1 - (dN : ℝ) / dD := by rw [← h1d]; positivity
            exact mul_le_mul_of_nonneg_left htauH_le hnn
        _ = _ := by ring
    have hstep_le : (stepLo : ℝ) / D ≤
        (1 - (tN : ℝ) / tD) * ((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ := by
      have hdiv := nat_div_cast_le (tauH * (tD - tN)) tD htD_pos
      have h1t : ((tD - tN : ℕ) : ℝ) / tD = 1 - (tN : ℝ) / tD := by
        rw [Nat.cast_sub ht1.le]; field_simp [show (tD : ℝ) ≠ 0 by exact_mod_cast ne_of_gt htD_pos]
      calc (stepLo : ℝ) / D
          ≤ ((tauH * (tD - tN) : ℕ) : ℝ) / tD / D := div_le_div_of_nonneg_right hdiv hD'.le
        _ = (((tD - tN : ℕ) : ℝ) / tD) * ((tauH : ℝ) / D) := by push_cast; ring
        _ = (1 - (tN : ℝ) / tD) * ((tauH : ℝ) / D) := by rw [h1t]
        _ ≤ (1 - (tN : ℝ) / tD) * (((tN : ℝ) / tD) ^ ℓ * rpLagEnt a b ((pN : ℝ) / pD) ℓ) := by
            have hnn : 0 ≤ 1 - (tN : ℝ) / tD := by rw [← h1t]; positivity
            exact mul_le_mul_of_nonneg_left htauH_le hnn
        _ = _ := by ring
    have hrun' : (running' : ℝ) / D ≤ rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) (ℓ + 1) := by
      unfold rpPartialSum; rw [Finset.sum_range_succ]
      change ((running + stepLo : ℕ) : ℝ) / D ≤ rpPartialSum a b ((pN : ℝ) / pD) ((tN : ℝ) / tD) ℓ + _
      rw [Nat.cast_add, add_div]
      exact add_le_add hrun hstep_le
    have htau' : (tauLo' : ℝ) / D ≤ ((tN : ℝ) / tD) ^ (ℓ + 1) := by
      have hdiv := nat_div_cast_le (tauLo * tN) tD htD_pos
      calc (tauLo' : ℝ) / D
          ≤ ((tauLo * tN : ℕ) : ℝ) / tD / D := div_le_div_of_nonneg_right hdiv hD'.le
        _ = ((tauLo : ℝ) / D) * ((tN : ℝ) / tD) := by push_cast; ring
        _ ≤ ((tN : ℝ) / tD) ^ ℓ * ((tN : ℝ) / tD) :=
            mul_le_mul_of_nonneg_right htau (by positivity)
        _ = ((tN : ℝ) / tD) ^ (ℓ + 1) := by rw [pow_succ]
    obtain ⟨hSL, hInt_rec, hTerm_rec⟩ := ih (ℓ + 1) running' tauLo' hrun' htau' hnext
    have heq_add : ℓ + (rem + 1) = (ℓ + 1) + rem := by omega
    rw [heq_add]
    refine ⟨hSL, ?_, ?_⟩
    · intro L hL1 hL2
      by_cases hLeq : L = ℓ + 1
      · subst hLeq
        have hgt : (1 : ℝ) < ((running' + tauLo' : ℕ) : ℝ) / D := by
          rw [one_lt_div hD']; exact_mod_cast hint_ok
        rw [Nat.cast_add, add_div] at hgt
        linarith
      · exact hInt_rec L (by omega) hL2
    · intro L hL1 hL2
      by_cases hLeq : L = ℓ + 1
      · subst hLeq
        simp only [Nat.add_sub_cancel]
        have hgt : (1 : ℝ) < ((running + termLo : ℕ) : ℝ) / D := by
          rw [one_lt_div hD']; exact_mod_cast hterm_ok
        rw [Nat.cast_add, add_div] at hgt
        linarith
      · exact hTerm_rec L (by omega) hL2

/-! ## 3. Shared `(15/16) log 3 > 1` lemma -/

theorem fifteen_sixteenths_log_three_gt_one : (1 : ℝ) < (15 / 16 : ℝ) * Real.log 3 := by
  have h1 : (logAtanhLowerNat (10 ^ 6) 3 1 4 : ℝ) / (10 ^ 6 : ℕ) ≤ Real.log ((3 : ℕ) / (1 : ℕ)) :=
    logAtanhLowerNat_le_log (by norm_num) (by norm_num) (by norm_num) 4
  have hlo : 1098065 ≤ logAtanhLowerNat (10 ^ 6) 3 1 4 := by decide
  have hlo' : ((1098065 : ℕ) : ℝ) / (10 ^ 6 : ℕ) ≤ Real.log 3 := by
    have hlog : Real.log ((3 : ℕ) / (1 : ℕ)) = Real.log 3 := by norm_num
    rw [hlog] at h1
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)) h1
  push_cast at hlo'
  linarith

/-! ## 4. Certificate 1: Four-State Loop Flag `(3, 4)` — Direct Refutation of FGK Conjecture 1 -/

private lemma cert34_l2_le : 6931471799 ≤ logAtanhLowerNat (10 ^ 10) 2 1 12 := by decide
private lemma cert34_hs_le : 10956383978 ≤ ternaryEntLowerNat (10 ^ 10) 37 100 12 := by decide

private lemma cert34_ok :
    rpCertLoop 3 4 (10 ^ 10) 37 100 57 100 1 50 6931471799 10956383978 0 11 0 (10 ^ 10) = true := by
  decide

/-- Unconditional exponential lower bound from the 4-state loop flag `(a = 3, b = 4)`. -/
theorem fourState_beta_lower_bound :
    ∀ n ≥ 1,
      (1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) * (57 / 100 : ℝ) ^ (n - 1) ≤
        beta (rpPathCard 3 4 n (by omega) (by omega)) := by
  have hl2_raw := logAtanhLowerNat_le_log (D := 10 ^ 10) (num := 2) (den := 1)
    (by norm_num) (by norm_num) (by norm_num) 12
  have hl2 : ((6931471799 : ℕ) : ℝ) / (10 ^ 10 : ℕ) ≤ Real.log 2 :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr cert34_l2_le) (by positivity))
      (by simpa using hl2_raw)
  have hhs_raw := ternaryEntLowerNat_le (D := 10 ^ 10) (pN := 37) (pD := 100)
    (by norm_num) (by norm_num) (by norm_num) 12
  have hhs : ((10956383978 : ℕ) : ℝ) / (10 ^ 10 : ℕ) ≤ ternaryEnt ((37 : ℝ) / 100) :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr cert34_hs_le) (by positivity))
      (by simpa using hhs_raw)
  have ⟨hSL, hInt, hTerm⟩ := rpCertLoop_sound (a := 3) (b := 4) (D := 10 ^ 10)
    (pN := 37) (pD := 100) (tN := 57) (tD := 100) (dN := 1) (dD := 50)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl2 hhs
    11 0 0 (10 ^ 10) (by simp [rpPartialSum]) (by norm_num) cert34_ok
  have hmain := rp_beta_lower_bound (a := 3) (b := 4) (by omega) (by omega)
    (p := (37 : ℝ) / 100) (τ := (57 : ℝ) / 100) (δ := (1 : ℝ) / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fifteen_sixteenths_log_three_gt_one
    (L0 := 11) (by simpa using hSL) (by simpa using hInt) (by simpa using hTerm)
  intro n hn
  simpa using hmain n hn

/-- Strict exponent separation: `fgkEta < 0.3534 < 0.3548 < log(1.22074) / log(100/57)`. -/
theorem fourState_exponent_separation :
    fgkEta < (3534 : ℝ) / 10000 ∧
    (3548 : ℝ) / 10000 < Real.log ((122074 : ℝ) / 100000) / Real.log (1 / ((57 : ℝ) / 100)) := by
  refine ⟨fgkEta_lt, ?_⟩
  have hlog_inv : (1 : ℝ) / ((57 : ℝ) / 100) = (100 : ℝ) / 57 := by norm_num
  rw [hlog_inv]
  simpa using log_ratio_gt_of_nat (D := 10 ^ 8) (rN := 3548) (rD := 10000)
    (num1 := 122074) (den1 := 100000) (num2 := 100) (den2 := 57) (m1 := 4) (m2 := 8)
    (a1 := 19945720) (a2 := 56211898)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-- Refutation of FGK Conjecture 1 from the 4-state flag (given `∀ k ≥ 2, beta k < 1`). -/
theorem fourState_eventually_gt_fgkEta (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, (3548 : ℝ) / 10000 ≤ zetaRatio k := by
  have hpoly : ((122074 : ℝ) / 100000) ^ 4 ≤ 1 + ((122074 : ℝ) / 100000) ^ (4 - 3) := by norm_num
  have hk_lo : ∀ n ≥ 1,
      (1 / ((122074 : ℝ) / 100000) ^ 3) * ((122074 : ℝ) / 100000) ^ n ≤
        (rpPathCard 3 4 n (by omega) (by omega) : ℝ) := fun n _ =>
    rpPathCard_ge_pow 3 4 n (by omega) (by omega) (by norm_num) hpoly
  have hbeta_lo : ∀ n ≥ 1,
      ((1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) / ((57 : ℝ) / 100)) * ((57 : ℝ) / 100) ^ n ≤
        beta (rpPathCard 3 4 n (by omega) (by omega)) := by
    intro n hn
    have h := fourState_beta_lower_bound n hn
    have hpow : ((57 : ℝ) / 100) ^ n = ((57 : ℝ) / 100) ^ (n - 1) * ((57 : ℝ) / 100) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    have hrew : ((1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) / ((57 : ℝ) / 100)) *
        (((57 : ℝ) / 100) ^ (n - 1) * ((57 : ℝ) / 100)) =
        (1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) * ((57 : ℝ) / 100) ^ (n - 1) := by ring
    rwa [hrew]
  let ε := Real.log ((122074 : ℝ) / 100000) / Real.log (1 / ((57 : ℝ) / 100)) - (3548 : ℝ) / 10000
  have hε : 0 < ε := sub_pos.mpr fourState_exponent_separation.2
  have hsub : Real.log ((122074 : ℝ) / 100000) / Real.log (1 / ((57 : ℝ) / 100)) - ε =
      (3548 : ℝ) / 10000 := by dsimp [ε]; ring
  filter_upwards [le_zetaLower_of_seq (kseq := fun n => rpPathCard 3 4 n (by omega) (by omega))
    (lam := (122074 : ℝ) / 100000) (tau := (57 : ℝ) / 100)
    (c0 := (1 / 16 : ℝ) ^ 3 * (1 / 50 : ℝ) / ((57 : ℝ) / 100))
    (c1 := 1 / ((122074 : ℝ) / 100000) ^ 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk_lo hbeta_lo hbeta_lt1 ε hε] with k hk
  rwa [hsub] at hk

/-! ## 5. Certificate 2: `(14, 17)` Renewal-Path Flag (`ζ > 0.355341`) -/

private lemma cert1417_l2_le : 693147180559936 ≤ logAtanhLowerNat (10 ^ 15) 2 1 18 := by decide
private lemma cert1417_hs_le : 1095370392321590 ≤ ternaryEntLowerNat (10 ^ 15) 37163 100000 22 := by
  decide

private lemma cert1417_ok :
    rpCertLoop 14 17 (10 ^ 15) 37163 100000 88138623 (10 ^ 8) 1 (10 ^ 10)
      693147180559936 1095370392321590 0 72 0 (10 ^ 15) = true := by
  decide

/-- Unconditional exponential lower bound from the `(14, 17)` renewal-path flag. -/
theorem rp1417_beta_lower_bound :
    ∀ n ≥ 1,
      (1 / 16 : ℝ) ^ 16 * (1 / (10 ^ 10 : ℝ)) * (88138623 / (10 ^ 8 : ℝ)) ^ (n - 1) ≤
        beta (rpPathCard 14 17 n (by omega) (by omega)) := by
  have hl2_raw := logAtanhLowerNat_le_log (D := 10 ^ 15) (num := 2) (den := 1)
    (by norm_num) (by norm_num) (by norm_num) 18
  have hl2 : ((693147180559936 : ℕ) : ℝ) / (10 ^ 15 : ℕ) ≤ Real.log 2 :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr cert1417_l2_le) (by positivity))
      (by simpa using hl2_raw)
  have hhs_raw := ternaryEntLowerNat_le (D := 10 ^ 15) (pN := 37163) (pD := 100000)
    (by norm_num) (by norm_num) (by norm_num) 22
  have hhs : ((1095370392321590 : ℕ) : ℝ) / (10 ^ 15 : ℕ) ≤ ternaryEnt ((37163 : ℝ) / 100000) :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr cert1417_hs_le) (by positivity))
      (by simpa using hhs_raw)
  have ⟨hSL, hInt, hTerm⟩ := rpCertLoop_sound (a := 14) (b := 17) (D := 10 ^ 15)
    (pN := 37163) (pD := 100000) (tN := 88138623) (tD := 10 ^ 8) (dN := 1) (dD := 10 ^ 10)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl2 hhs
    72 0 0 (10 ^ 15) (by simp [rpPartialSum]) (by norm_num) cert1417_ok
  have hmain := rp_beta_lower_bound (a := 14) (b := 17) (by omega) (by omega)
    (p := (37163 : ℝ) / 100000) (τ := (88138623 : ℝ) / (10 ^ 8 : ℕ)) (δ := (1 : ℝ) / (10 ^ 10 : ℕ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fifteen_sixteenths_log_three_gt_one
    (L0 := 72) (by simpa using hSL) (by simpa using hInt) (by simpa using hTerm)
  intro n hn
  have h := hmain n hn; norm_num at h ⊢; exact h

theorem rp1417_exponent_gt :
    (355341 : ℝ) / 10 ^ 6 <
      Real.log ((1045886822 : ℝ) / 10 ^ 9) / Real.log (1 / ((88138623 : ℝ) / 10 ^ 8)) := by
  have hlog_inv : (1 : ℝ) / ((88138623 : ℝ) / 10 ^ 8) = (10 ^ 8 : ℝ) / 88138623 := by norm_num
  rw [hlog_inv]
  have h := log_ratio_gt_of_nat (D := 10 ^ 12) (rN := 355341) (rD := 10 ^ 6)
    (num1 := 1045886822) (den1 := 10 ^ 9) (num2 := 10 ^ 8) (den2 := 88138623) (m1 := 4) (m2 := 6)
    (a1 := 44865159021) (a2 := 126259349575)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)
  norm_num at h ⊢; exact h

theorem rp1417_eventually_gt (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, (355341 : ℝ) / 10 ^ 6 ≤ zetaRatio k := by
  have hpoly : ((1045886822 : ℝ) / 10 ^ 9) ^ 17 ≤ 1 + ((1045886822 : ℝ) / 10 ^ 9) ^ (17 - 14) := by
    norm_num
  have hk_lo : ∀ n ≥ 1,
      (1 / ((1045886822 : ℝ) / 10 ^ 9) ^ 16) * ((1045886822 : ℝ) / 10 ^ 9) ^ n ≤
        (rpPathCard 14 17 n (by omega) (by omega) : ℝ) := fun n _ =>
    rpPathCard_ge_pow 14 17 n (by omega) (by omega) (by norm_num) hpoly
  have hbeta_lo : ∀ n ≥ 1,
      ((1 / 16 : ℝ) ^ 16 * (1 / (10 ^ 10 : ℝ)) / ((88138623 : ℝ) / 10 ^ 8)) *
        ((88138623 : ℝ) / 10 ^ 8) ^ n ≤
        beta (rpPathCard 14 17 n (by omega) (by omega)) := by
    intro n hn
    have h := rp1417_beta_lower_bound n hn
    have hpow : ((88138623 : ℝ) / 10 ^ 8) ^ n =
        ((88138623 : ℝ) / 10 ^ 8) ^ (n - 1) * ((88138623 : ℝ) / 10 ^ 8) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    have hrew : ((1 / 16 : ℝ) ^ 16 * (1 / (10 ^ 10 : ℝ)) / ((88138623 : ℝ) / 10 ^ 8)) *
        (((88138623 : ℝ) / 10 ^ 8) ^ (n - 1) * ((88138623 : ℝ) / 10 ^ 8)) =
        (1 / 16 : ℝ) ^ 16 * (1 / (10 ^ 10 : ℝ)) * ((88138623 : ℝ) / 10 ^ 8) ^ (n - 1) := by ring
    rwa [hrew]
  let ε := Real.log ((1045886822 : ℝ) / 10 ^ 9) / Real.log (1 / ((88138623 : ℝ) / 10 ^ 8)) -
    (355341 : ℝ) / 10 ^ 6
  have hε : 0 < ε := sub_pos.mpr rp1417_exponent_gt
  have hsub : Real.log ((1045886822 : ℝ) / 10 ^ 9) / Real.log (1 / ((88138623 : ℝ) / 10 ^ 8)) - ε =
      (355341 : ℝ) / 10 ^ 6 := by dsimp [ε]; ring
  filter_upwards [le_zetaLower_of_seq (kseq := fun n => rpPathCard 14 17 n (by omega) (by omega))
    (lam := (1045886822 : ℝ) / 10 ^ 9) (tau := (88138623 : ℝ) / 10 ^ 8)
    (c0 := (1 / 16 : ℝ) ^ 16 * (1 / (10 ^ 10 : ℝ)) / ((88138623 : ℝ) / 10 ^ 8))
    (c1 := 1 / ((1045886822 : ℝ) / 10 ^ 9) ^ 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk_lo hbeta_lo hbeta_lt1 ε hε] with k hk
  rwa [hsub] at hk

end EqualSumsRandomSets
