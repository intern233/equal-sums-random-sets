import EqualSumsRandomSets.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace EqualSumsRandomSets

open Filter Topology

/-!
# The Ford–Green–Koukoulopoulos Constant `η` (FGK Conjecture 1 & Prop. 12.2)

We define the recurrence
  `a₁(t) = 2`, `a₂(t) = 2 + 2^t`, `a_{j+1}(t) = a_j(t)^2 + a_j(t)^t - a_{j-1}(t)^{2t}`,
prove from scratch (without citing FGK Proposition 12.2 externally) that
  `W(t) = (1 - t/2)^{-1} - lim_{j→∞} 2^{2-j} log a_j(t)`
is well-defined, continuous, and strictly increasing on `[0, 1/3]`, with a unique root
`ρ ∈ (0, 1/3)`, and certify via exact rational enclosures that
  `W(9/32) > 5 * 10⁻⁶`, `ρ < 9/32`, and `η = log 2 / log(2/ρ) < 3534 / 10000`.
-/

/-- The FGK recurrence `a_j(t)` for `j ≥ 1` (with `fgkA t 0 = 2` as a dummy value). -/
noncomputable def fgkA (t : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 2 + (2 : ℝ) ^ t
  | j + 3 => (fgkA t (j + 2)) ^ 2 + (fgkA t (j + 2)) ^ t - (fgkA t (j + 1)) ^ (2 * t)

/-- Normalized logarithm `L_j(t) = log(a_{j+2}(t)) / 2^j` for `j ≥ 0`. -/
noncomputable def fgkLSeq (t : ℝ) (j : ℕ) : ℝ :=
  Real.log (fgkA t (j + 2)) / (2 : ℝ) ^ j

/-- The limit `L(t) = lim_{j → ∞} 2^{2-j} log a_j(t)`. -/
noncomputable def fgkL (t : ℝ) : ℝ :=
  ⨅ j : ℕ, fgkLSeq t j

/-- The FGK root-finding function `W(t) = (1 - t/2)⁻¹ - L(t)`. -/
noncomputable def fgkW (t : ℝ) : ℝ :=
  (1 - t / 2)⁻¹ - fgkL t

/-! ### Basic growth, monotonicity, and limit existence on `[0, 1/3]` -/

lemma fgkA_one (t : ℝ) : fgkA t 1 = 2 := rfl
lemma fgkA_two (t : ℝ) : fgkA t 2 = 2 + (2 : ℝ) ^ t := rfl
lemma fgkA_succ_succ_succ (t : ℝ) (j : ℕ) :
    fgkA t (j + 3) = (fgkA t (j + 2)) ^ 2 + (fgkA t (j + 2)) ^ t - (fgkA t (j + 1)) ^ (2 * t) := rfl

lemma two_rpow_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (1 : ℝ) ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 13 / 10 := by
  constructor
  · exact Real.one_le_rpow (by norm_num) ht0
  · calc (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = (2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by norm_num
      _ ≤ 13 / 10 := by
          apply rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num : 0 < 3)
          norm_num

lemma four_rpow_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) ∧ (2 : ℝ) ^ (2 * t) ≤ 16 / 10 := by
  constructor
  · exact Real.one_le_rpow (by norm_num) (by linarith)
  · calc (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by norm_num
      _ ≤ 16 / 10 := by
          apply rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num : 0 < 3)
          norm_num

lemma fgkA_two_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (3 : ℝ) ≤ fgkA t 2 ∧ fgkA t 2 ≤ 33 / 10 := by
  have h := two_rpow_bounds ht0 ht1
  rw [fgkA_two]
  constructor <;> linarith

lemma fgkA_three_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (84 / 10 : ℝ) ≤ fgkA t 3 ∧ fgkA t 3 ≤ (fgkA t 2) ^ 2 := by
  have h2 := fgkA_two_bounds ht0 ht1
  have h4 := four_rpow_bounds ht0 ht1
  have ha2t : (1 : ℝ) ≤ (fgkA t 2) ^ t := Real.one_le_rpow (by linarith) ht0
  have ha2t_le : (fgkA t 2) ^ t ≤ (2 : ℝ) ^ (2 * t) := by
    calc (fgkA t 2) ^ t ≤ ((2 : ℝ) ^ (2 : ℕ)) ^ t :=
          Real.rpow_le_rpow (by linarith) (by norm_num; linarith) ht0
      _ = (2 : ℝ) ^ (2 * t) := by
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3eq : fgkA t 3 = (fgkA t 2) ^ 2 + (fgkA t 2) ^ t - (2 : ℝ) ^ (2 * t) := rfl
  rw [h3eq]
  constructor
  · nlinarith
  · linarith

/-- Simultaneous induction for `fgkA t j`: lower bound `2^(2^k) + 1`, positivity `2 ≤ a_{k+1}`,
monotonicity `a_{k+1} ≤ a_{k+2}`, and sub-squaring `a_{k+2} ≤ a_{k+1}^2`. -/
lemma fgkA_basic_props {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∀ k : ℕ,
      (2 : ℝ) ≤ fgkA t (k + 1) ∧
      (2 : ℝ) ^ (2 ^ k) + 1 ≤ fgkA t (k + 2) ∧
      fgkA t (k + 1) ≤ fgkA t (k + 2) ∧
      fgkA t (k + 2) ≤ (fgkA t (k + 1)) ^ 2 := by
  intro k
  induction k with
  | zero =>
    have h2 := fgkA_two_bounds ht0 ht1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fgkA_one]
    · norm_num; linarith
    · rw [fgkA_one]; linarith
    · rw [fgkA_one]; norm_num; linarith
  | succ k ih =>
    rcases ih with ⟨hpos1, hlb, hmono, hsq⟩
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := one_le_pow₀ (by norm_num)
    have hpos2 : (2 : ℝ) ≤ fgkA t (k + 2) := by linarith
    have hprev_rpow : (fgkA t (k + 1)) ^ (2 * t) ≤ fgkA t (k + 2) := by
      calc (fgkA t (k + 1)) ^ (2 * t)
          ≤ (fgkA t (k + 2)) ^ (2 * t) :=
            Real.rpow_le_rpow (by linarith) hmono (by linarith)
        _ ≤ (fgkA t (k + 2)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = fgkA t (k + 2) := Real.rpow_one _
    have hcur_rpow_ge : (1 : ℝ) ≤ (fgkA t (k + 2)) ^ t :=
      Real.one_le_rpow (by linarith) ht0
    have hcur_rpow_le : (fgkA t (k + 2)) ^ t ≤ (fgkA t (k + 1)) ^ (2 * t) := by
      calc (fgkA t (k + 2)) ^ t
          ≤ ((fgkA t (k + 1)) ^ (2 : ℕ)) ^ t :=
            Real.rpow_le_rpow (by linarith) hsq ht0
        _ = (fgkA t (k + 1)) ^ (2 * t) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have heq : fgkA t (k + 3) =
        (fgkA t (k + 2)) ^ 2 + (fgkA t (k + 2)) ^ t - (fgkA t (k + 1)) ^ (2 * t) := rfl
    have hlb_next : (2 : ℝ) ^ (2 ^ (k + 1)) + 1 ≤ fgkA t (k + 3) := by
      rw [heq]
      have hpow_sq : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow_sq]
      nlinarith
    have hmono_next : fgkA t (k + 2) ≤ fgkA t (k + 3) := by
      rw [heq]; nlinarith
    have hsq_next : fgkA t (k + 3) ≤ (fgkA t (k + 2)) ^ 2 := by
      rw [heq]; linarith
    exact ⟨hpos2, hlb_next, hmono_next, hsq_next⟩

lemma fgkA_ge_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) (hj : 1 ≤ j) :
    (2 : ℝ) ≤ fgkA t j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (fgkA_basic_props ht0 ht1 k).1

lemma fgkA_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) (hj : 1 ≤ j) :
    0 < fgkA t j :=
  lt_of_lt_of_le (by norm_num) (fgkA_ge_two ht0 ht1 j hj)

lemma fgkA_ge_four_step {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (60 : ℝ) ≤ fgkA t 4 := by
  have h3 := fgkA_three_bounds ht0 ht1
  have h2 := fgkA_two_bounds ht0 ht1
  have h2rpow : (fgkA t 2) ^ (2 * t) ≤ 4 := by
    calc (fgkA t 2) ^ (2 * t) ≤ (4 : ℝ) ^ (2 * t) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one _
  have h3rpow : (1 : ℝ) ≤ (fgkA t 3) ^ t := Real.one_le_rpow (by linarith) ht0
  have heq : fgkA t 4 = (fgkA t 3) ^ 2 + (fgkA t 3) ^ t - (fgkA t 2) ^ (2 * t) := rfl
  rw [heq]
  nlinarith

lemma fgkA_sub_one_ge_seven_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∀ k : ℕ, 7 * (2 : ℝ) ^ k ≤ fgkA t (k + 3) - 1 := by
  intro k
  induction k with
  | zero =>
    have h3 := fgkA_three_bounds ht0 ht1
    norm_num; linarith
  | succ k ih =>
    have hbasic := fgkA_basic_props ht0 ht1 (k + 1)
    have hprev_rpow : (fgkA t (k + 2)) ^ (2 * t) ≤ fgkA t (k + 3) := by
      calc (fgkA t (k + 2)) ^ (2 * t)
          ≤ (fgkA t (k + 3)) ^ (2 * t) :=
            Real.rpow_le_rpow (by linarith [hbasic.1]) hbasic.2.2.1 (by linarith)
        _ ≤ (fgkA t (k + 3)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hbasic.1, hbasic.2.2.1]) (by linarith)
        _ = fgkA t (k + 3) := Real.rpow_one _
    have hcur_rpow : (1 : ℝ) ≤ (fgkA t (k + 3)) ^ t :=
      Real.one_le_rpow (by linarith [hbasic.1, hbasic.2.2.1]) ht0
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have heq : fgkA t (k + 4) =
        (fgkA t (k + 3)) ^ 2 + (fgkA t (k + 3)) ^ t - (fgkA t (k + 2)) ^ (2 * t) := rfl
    change 7 * (2 : ℝ) ^ (k + 1) ≤ fgkA t (k + 4) - 1
    rw [heq, pow_succ]
    nlinarith

lemma fgkA_sub_one_ge_fifty_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∀ k : ℕ, 50 * (2 : ℝ) ^ k ≤ fgkA t (k + 4) - 1 := by
  intro k
  induction k with
  | zero =>
    have h4 := fgkA_ge_four_step ht0 ht1
    norm_num; linarith
  | succ k ih =>
    have hbasic := fgkA_basic_props ht0 ht1 (k + 2)
    have hprev_rpow : (fgkA t (k + 3)) ^ (2 * t) ≤ fgkA t (k + 4) := by
      calc (fgkA t (k + 3)) ^ (2 * t)
          ≤ (fgkA t (k + 4)) ^ (2 * t) :=
            Real.rpow_le_rpow (by linarith [hbasic.1]) hbasic.2.2.1 (by linarith)
        _ ≤ (fgkA t (k + 4)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hbasic.1, hbasic.2.2.1]) (by linarith)
        _ = fgkA t (k + 4) := Real.rpow_one _
    have hcur_rpow : (1 : ℝ) ≤ (fgkA t (k + 4)) ^ t :=
      Real.one_le_rpow (by linarith [hbasic.1, hbasic.2.2.1]) ht0
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have heq : fgkA t (k + 5) =
        (fgkA t (k + 4)) ^ 2 + (fgkA t (k + 4)) ^ t - (fgkA t (k + 3)) ^ (2 * t) := rfl
    change 50 * (2 : ℝ) ^ (k + 1) ≤ fgkA t (k + 5) - 1
    rw [heq, pow_succ]
    nlinarith

lemma fgkLSeq_antitone {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Antitone (fgkLSeq t) := by
  apply antitone_nat_of_succ_le
  intro j
  have hbasic := fgkA_basic_props ht0 ht1 (j + 1)
  have hpos_s : 0 < fgkA t (j + 3) := fgkA_pos ht0 ht1 (j + 3) (by omega)
  have hlog : Real.log (fgkA t (j + 3)) ≤ 2 * Real.log (fgkA t (j + 2)) := by
    calc Real.log (fgkA t (j + 3))
        ≤ Real.log ((fgkA t (j + 2)) ^ 2) := Real.log_le_log hpos_s hbasic.2.2.2
      _ = 2 * Real.log (fgkA t (j + 2)) := by rw [Real.log_pow]; norm_num
  unfold fgkLSeq
  rw [pow_succ]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc Real.log (fgkA t (j + 3)) / ((2 : ℝ) ^ j * 2)
      ≤ (2 * Real.log (fgkA t (j + 2))) / ((2 : ℝ) ^ j * 2) :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = Real.log (fgkA t (j + 2)) / (2 : ℝ) ^ j := by field_simp [ne_of_gt h2j]

lemma fgkLSeq_ge_log_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) :
    Real.log 2 ≤ fgkLSeq t j := by
  have hbasic := fgkA_basic_props ht0 ht1 j
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ j) := by positivity
  have hlog : (2 : ℝ) ^ j * Real.log 2 ≤ Real.log (fgkA t (j + 2)) := by
    calc (2 : ℝ) ^ j * Real.log 2
        = ((2 ^ j : ℕ) : ℝ) * Real.log 2 := by push_cast; rfl
      _ = Real.log ((2 : ℝ) ^ (2 ^ j)) := by rw [Real.log_pow]
      _ ≤ Real.log (fgkA t (j + 2)) := Real.log_le_log hpow (by linarith [hbasic.2.1])
  unfold fgkLSeq
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).2 (by linarith)

lemma fgkLSeq_bddBelow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    BddBelow (Set.range (fgkLSeq t)) := by
  refine ⟨Real.log 2, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact fgkLSeq_ge_log_two ht0 ht1 j

lemma fgkLSeq_tendsto_fgkL {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Tendsto (fgkLSeq t) atTop (nhds (fgkL t)) :=
  tendsto_atTop_ciInf (fgkLSeq_antitone ht0 ht1) (fgkLSeq_bddBelow ht0 ht1)

lemma fgkL_le_fgkLSeq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) :
    fgkL t ≤ fgkLSeq t j :=
  ciInf_le (fgkLSeq_bddBelow ht0 ht1) j

/-! ### Derivatives of `fgkA` and `fgkLSeq` on `[0, 1/3]` -/

/-- Exact recursive derivative `a_j'(t)` of `fgkA t j`. -/
noncomputable def fgkADeriv (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => (2 : ℝ) ^ t * Real.log 2
  | j + 3 =>
      2 * fgkA t (j + 2) * fgkADeriv t (j + 2) +
      (fgkA t (j + 2)) ^ t *
        (Real.log (fgkA t (j + 2)) + t * fgkADeriv t (j + 2) / fgkA t (j + 2)) -
      (fgkA t (j + 1)) ^ (2 * t) *
        (2 * Real.log (fgkA t (j + 1)) + 2 * t * fgkADeriv t (j + 1) / fgkA t (j + 1))

private lemma hasDerivAt_rpow_self_mul {f : ℝ → ℝ} {f' t c : ℝ}
    (hf : HasDerivAt f f' t) (hpos : 0 < f t) :
    HasDerivAt (fun u => (f u) ^ (c * u))
      ((f t) ^ (c * t) * (c * Real.log (f t) + c * t * f' / f t)) t := by
  have hg : HasDerivAt (fun u => c * u) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h := hf.rpow hg hpos
  refine h.congr_deriv ?_
  have hft : f t ≠ 0 := ne_of_gt hpos
  have hrpow : (f t) ^ (c * t - 1) = (f t) ^ (c * t) / f t := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  rw [hrpow]
  field_simp [hft]
  ring

lemma hasDerivAt_fgkA {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∀ j : ℕ, 1 ≤ j → HasDerivAt (fun u => fgkA u j) (fgkADeriv t j) t := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    match j with
    | 0 => omega
    | 1 =>
      simpa [fgkA, fgkADeriv] using hasDerivAt_const t (2 : ℝ)
    | 2 =>
      have h2 : HasDerivAt (fun u : ℝ => (2 : ℝ) ^ u) ((2 : ℝ) ^ t * Real.log 2) t := by
        have h := (hasDerivAt_id t).const_rpow (by norm_num : (0 : ℝ) < 2)
        refine h.congr_deriv ?_
        simp [mul_comm]
      simpa [fgkA, fgkADeriv] using h2.const_add (2 : ℝ)
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hpos1 := fgkA_pos ht0 ht1 (k + 2) (by omega)
      have hpos0 := fgkA_pos ht0 ht1 (k + 1) (by omega)
      have hsq : HasDerivAt (fun u => (fgkA u (k + 2)) ^ 2)
          (2 * fgkA t (k + 2) * fgkADeriv t (k + 2)) t := by
        refine (h1.pow 2).congr_deriv ?_; ring
      have hr1 : HasDerivAt (fun u => (fgkA u (k + 2)) ^ u)
          ((fgkA t (k + 2)) ^ t *
            (Real.log (fgkA t (k + 2)) + t * fgkADeriv t (k + 2) / fgkA t (k + 2))) t := by
        simpa using hasDerivAt_rpow_self_mul (c := 1) h1 hpos1
      have hr0 : HasDerivAt (fun u => (fgkA u (k + 1)) ^ (2 * u))
          ((fgkA t (k + 1)) ^ (2 * t) *
            (2 * Real.log (fgkA t (k + 1)) + 2 * t * fgkADeriv t (k + 1) / fgkA t (k + 1))) t :=
        hasDerivAt_rpow_self_mul (c := 2) h0 hpos0
      exact (hsq.add hr1).sub hr0

/-- Normalized logarithmic derivative `u_j(t) = a_{j+2}'(t) / (2^j * a_{j+2}(t))`. -/
noncomputable def fgkU (t : ℝ) (j : ℕ) : ℝ :=
  fgkADeriv t (j + 2) / ((2 : ℝ) ^ j * fgkA t (j + 2))

lemma hasDerivAt_fgkLSeq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) :
    HasDerivAt (fun u => fgkLSeq u j) (fgkU t j) t := by
  have ha := hasDerivAt_fgkA ht0 ht1 (j + 2) (by omega)
  have hpos := fgkA_pos ht0 ht1 (j + 2) (by omega)
  have hlog := ha.log (ne_of_gt hpos)
  refine (hlog.div_const ((2 : ℝ) ^ j)).congr_deriv ?_
  unfold fgkU
  have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [ne_of_gt hpos, h2j]

/-! ### Uniform derivative bounds `0 ≤ fgkU t j ≤ 9/20` on `[0, 1/3]` -/

private lemma log_two_bounds : (69 / 100 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 := by
  constructor
  · have h := logAtanhLowerQ_le_log (q := 2) (by norm_num) 3
    have hq : (69 / 100 : ℚ) ≤ logAtanhLowerQ 2 3 := by
      norm_num [logAtanhLowerQ, Finset.sum_range_succ]
    have hq' : ((69 / 100 : ℚ) : ℝ) ≤ ((logAtanhLowerQ 2 3 : ℚ) : ℝ) := by exact_mod_cast hq
    norm_num at h hq'
    linarith
  · have h := log_le_logAtanhUpperQ (q := 2) (by norm_num) 3
    have hq : logAtanhUpperQ 2 3 ≤ (7 / 10 : ℚ) := by
      norm_num [logAtanhUpperQ, logAtanhLowerQ, Finset.sum_range_succ]
    have hq' : ((logAtanhUpperQ 2 3 : ℚ) : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) := by exact_mod_cast hq
    norm_num at h hq'
    linarith

private lemma fgkU_zero_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (23 / 100 : ℝ) ≤ fgkU t 0 ∧ fgkU t 0 ≤ 28 / 100 := by
  have h2 := two_rpow_bounds ht0 ht1
  have hl2 := log_two_bounds
  have hu0 : fgkU t 0 = (2 : ℝ) ^ t * Real.log 2 / (2 + (2 : ℝ) ^ t) := by
    simp [fgkU, fgkADeriv, fgkA]
  rw [hu0]
  have hden : 0 < 2 + (2 : ℝ) ^ t := by linarith
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

private lemma fgkU_one_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (9 / 100 : ℝ) ≤ fgkU t 1 ∧ fgkU t 1 ≤ 32 / 100 := by
  have h2 := fgkA_two_bounds ht0 ht1
  have h3 := fgkA_three_bounds ht0 ht1
  have h4 := four_rpow_bounds ht0 ht1
  have hl2 := log_two_bounds
  have hu0 := fgkU_zero_bounds ht0 ht1
  have hpos2 : 0 < fgkA t 2 := by linarith
  have hpos3 : 0 < fgkA t 3 := by linarith
  have hda2 : fgkADeriv t 2 = fgkA t 2 * fgkU t 0 := by
    simp [fgkU]; field_simp [ne_of_gt hpos2]
  have hda3_eq : fgkADeriv t 3 =
      2 * fgkA t 2 * fgkADeriv t 2 +
      (fgkA t 2) ^ t * (Real.log (fgkA t 2) + t * fgkADeriv t 2 / fgkA t 2) -
      (2 : ℝ) ^ (2 * t) * (2 * Real.log 2) := by
    simp [fgkADeriv, fgkA_one]
  have hterm_nonneg : 0 ≤ (fgkA t 2) ^ t * (Real.log (fgkA t 2) + t * fgkADeriv t 2 / fgkA t 2) := by
    have h1 : 0 ≤ (fgkA t 2) ^ t := Real.rpow_nonneg (by linarith) _
    have h2' : 0 ≤ Real.log (fgkA t 2) := Real.log_nonneg (by linarith)
    have h3' : 0 ≤ fgkADeriv t 2 := by rw [hda2]; nlinarith
    have h4' : 0 ≤ t * fgkADeriv t 2 / fgkA t 2 := by positivity
    nlinarith
  have ha2t_le_22t : (fgkA t 2) ^ t ≤ (2 : ℝ) ^ (2 * t) := by
    calc (fgkA t 2) ^ t ≤ ((2 : ℝ) ^ (2 : ℕ)) ^ t :=
          Real.rpow_le_rpow (by linarith) (by norm_num; linarith) ht0
      _ = (2 : ℝ) ^ (2 * t) := by
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlog_neg : (fgkA t 2) ^ t * Real.log (fgkA t 2) - (2 : ℝ) ^ (2 * t) * (2 * Real.log 2) ≤ 0 := by
    have hr2 : Real.log (fgkA t 2) ≤ 2 * Real.log 2 := by
      calc Real.log (fgkA t 2) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log hpos2 (by norm_num; linarith)
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlr0 : 0 ≤ Real.log (fgkA t 2) := Real.log_nonneg (by linarith)
    have hr0 : 0 ≤ (fgkA t 2) ^ t := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hu1_eq : fgkU t 1 = fgkADeriv t 3 / (2 * fgkA t 3) := by simp [fgkU]
  rw [hu1_eq]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    have hlow1 : 2 * fgkA t 2 * fgkADeriv t 2 - (2 : ℝ) ^ (2 * t) * (2 * Real.log 2) ≤ fgkADeriv t 3 := by
      linarith
    rw [hda2] at hlow1
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    have hup1 : fgkADeriv t 3 ≤
        2 * fgkA t 2 * fgkADeriv t 2 + (fgkA t 2) ^ t * (t * fgkADeriv t 2 / fgkA t 2) := by
      linarith
    have hsimp : t * fgkADeriv t 2 / fgkA t 2 = t * fgkU t 0 := by
      rw [hda2]; field_simp [ne_of_gt hpos2]
    have ha2t_le2 : (fgkA t 2) ^ t ≤ 2 := by linarith
    have hmul_term : (fgkA t 2) ^ t * (t * fgkU t 0) ≤ 2 * ((1 / 3) * (28 / 100)) := by
      have htu : t * fgkU t 0 ≤ (1 / 3) * (28 / 100) := by nlinarith
      have htu0 : 0 ≤ t * fgkU t 0 := by nlinarith
      have h1 : 0 ≤ (fgkA t 2) ^ t := Real.rpow_nonneg (by linarith) _
      nlinarith
    have ha3_ge : (fgkA t 2) ^ 2 - 6 / 10 ≤ fgkA t 3 := by
      have ha2t1 : (1 : ℝ) ≤ (fgkA t 2) ^ t := Real.one_le_rpow (by linarith) ht0
      have h3eq : fgkA t 3 = (fgkA t 2) ^ 2 + (fgkA t 2) ^ t - (2 : ℝ) ^ (2 * t) := rfl
      linarith
    rw [hsimp, hda2] at hup1
    nlinarith

set_option maxHeartbeats 400000 in
/-- One step of the inductive lower & upper bounds on `fgkU t (k + 2)`. -/
private lemma fgkU_step {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (k : ℕ)
    (hu_pp_nonneg : 0 ≤ fgkU t k) (hu_pp_le : fgkU t k ≤ 9 / 20)
    (hu_prev_nonneg : 0 ≤ fgkU t (k + 1))
    (hu_prev_le : fgkU t (k + 1) ≤ 9 / 20 - 13 / (100 * (2 : ℝ) ^ k)) :
    (fgkU t (k + 1) - (31 / 40) * ((fgkA t (k + 2)) ^ (2 * t) / fgkA t (k + 4)) ≤ fgkU t (k + 2)) ∧
    (fgkU t (k + 2) ≤ 9 / 20 - 13 / (100 * (2 : ℝ) ^ (k + 1))) := by
  have hbasic_prev := fgkA_basic_props ht0 ht1 (k + 1)
  have hbasic_cur := fgkA_basic_props ht0 ht1 (k + 2)
  have ha_pp_pos : 0 < fgkA t (k + 2) := fgkA_pos ht0 ht1 (k + 2) (by omega)
  have ha_prev_pos : 0 < fgkA t (k + 3) := fgkA_pos ht0 ht1 (k + 3) (by omega)
  have ha_cur_pos : 0 < fgkA t (k + 4) := fgkA_pos ht0 ht1 (k + 4) (by omega)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k2_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hda_prev : fgkADeriv t (k + 3) = (2 : ℝ) ^ (k + 1) * fgkA t (k + 3) * fgkU t (k + 1) := by
    unfold fgkU; field_simp [ne_of_gt ha_prev_pos]
  have hda_pp : fgkADeriv t (k + 2) = (2 : ℝ) ^ k * fgkA t (k + 2) * fgkU t k := by
    unfold fgkU; field_simp [ne_of_gt ha_pp_pos]
  have hda_pp_nonneg : 0 ≤ fgkADeriv t (k + 2) := by rw [hda_pp]; positivity
  have hda_prev_nonneg : 0 ≤ fgkADeriv t (k + 3) := by rw [hda_prev]; positivity
  have hprev_rpow_le : (fgkA t (k + 3)) ^ t ≤ (fgkA t (k + 2)) ^ (2 * t) := by
    calc (fgkA t (k + 3)) ^ t
        ≤ ((fgkA t (k + 2)) ^ (2 : ℕ)) ^ t :=
          Real.rpow_le_rpow (by linarith) hbasic_prev.2.2.2 ht0
      _ = (fgkA t (k + 2)) ^ (2 * t) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hpp_rpow_le_prev : (fgkA t (k + 2)) ^ (2 * t) ≤ fgkA t (k + 3) := by
    calc (fgkA t (k + 2)) ^ (2 * t)
        ≤ (fgkA t (k + 3)) ^ (2 * t) :=
          Real.rpow_le_rpow (by linarith) hbasic_prev.2.2.1 (by linarith)
      _ ≤ (fgkA t (k + 3)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hbasic_cur.1]) (by linarith)
      _ = fgkA t (k + 3) := Real.rpow_one _
  have ha_cur_eq : fgkA t (k + 4) =
      (fgkA t (k + 3)) ^ 2 + (fgkA t (k + 3)) ^ t - (fgkA t (k + 2)) ^ (2 * t) := rfl
  have ha_cur_ge : (fgkA t (k + 3)) ^ 2 - fgkA t (k + 3) ≤ fgkA t (k + 4) := by
    have h1 : (1 : ℝ) ≤ (fgkA t (k + 3)) ^ t := Real.one_le_rpow (by linarith [hbasic_cur.1]) ht0
    linarith
  have hda_cur_eq : fgkADeriv t (k + 4) =
      2 * fgkA t (k + 3) * fgkADeriv t (k + 3) +
      (fgkA t (k + 3)) ^ t *
        (Real.log (fgkA t (k + 3)) + t * fgkADeriv t (k + 3) / fgkA t (k + 3)) -
      (fgkA t (k + 2)) ^ (2 * t) *
        (2 * Real.log (fgkA t (k + 2)) + 2 * t * fgkADeriv t (k + 2) / fgkA t (k + 2)) := rfl
  have hfirst_eq : 2 * fgkA t (k + 3) * fgkADeriv t (k + 3) =
      (2 : ℝ) ^ (k + 2) * (fgkA t (k + 3)) ^ 2 * fgkU t (k + 1) := by
    rw [hda_prev, pow_succ (2 : ℝ) (k + 1)]; ring
  constructor
  · -- Lower step
    have hmid_nonneg : 0 ≤ (fgkA t (k + 3)) ^ t *
        (Real.log (fgkA t (k + 3)) + t * fgkADeriv t (k + 3) / fgkA t (k + 3)) := by
      have h1 : 0 ≤ (fgkA t (k + 3)) ^ t := Real.rpow_nonneg (by linarith) _
      have h2 : 0 ≤ Real.log (fgkA t (k + 3)) := Real.log_nonneg (by linarith [hbasic_cur.1])
      have h3 : 0 ≤ t * fgkADeriv t (k + 3) / fgkA t (k + 3) := by positivity
      nlinarith
    have hLpp : Real.log (fgkA t (k + 2)) ≤ (2 : ℝ) ^ k * (14 / 10) := by
      have hanti : fgkLSeq t k ≤ fgkLSeq t 0 := fgkLSeq_antitone ht0 ht1 (Nat.zero_le k)
      have hL0 : fgkLSeq t 0 ≤ 14 / 10 := by
        unfold fgkLSeq; simp only [pow_zero, div_one]
        have ha2 := fgkA_two_bounds ht0 ht1
        have hl2 := log_two_bounds
        calc Real.log (fgkA t 2) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
              Real.log_le_log (by linarith) (by norm_num; linarith)
          _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
          _ ≤ 14 / 10 := by linarith
      have hle := le_trans hanti hL0
      unfold fgkLSeq at hle
      have hmul := (div_le_iff₀ h2k_pos).1 hle
      linarith
    have hterm_pp : 2 * t * fgkADeriv t (k + 2) / fgkA t (k + 2) =
        2 * t * (2 : ℝ) ^ k * fgkU t k := by
      rw [hda_pp]; field_simp [ne_of_gt ha_pp_pos]
    have hsub_le : (fgkA t (k + 2)) ^ (2 * t) *
        (2 * Real.log (fgkA t (k + 2)) + 2 * t * fgkADeriv t (k + 2) / fgkA t (k + 2)) ≤
        (fgkA t (k + 2)) ^ (2 * t) * ((2 : ℝ) ^ k * (31 / 10)) := by
      rw [hterm_pp]
      have hr0 : 0 ≤ (fgkA t (k + 2)) ^ (2 * t) := Real.rpow_nonneg (by linarith) _
      have htu : 2 * t * fgkU t k ≤ 3 / 10 := by nlinarith
      have hbr : 2 * Real.log (fgkA t (k + 2)) + 2 * t * (2 : ℝ) ^ k * fgkU t k ≤
          (2 : ℝ) ^ k * (31 / 10) := by
        have : 2 * t * (2 : ℝ) ^ k * fgkU t k = (2 : ℝ) ^ k * (2 * t * fgkU t k) := by ring
        nlinarith
      exact mul_le_mul_of_nonneg_left hbr hr0
    have hden_pos : 0 < (2 : ℝ) ^ (k + 2) * fgkA t (k + 4) := by positivity
    change fgkU t (k + 1) - (31 / 40) * ((fgkA t (k + 2)) ^ (2 * t) / fgkA t (k + 4)) ≤
      fgkADeriv t (k + 4) / ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4))
    rw [le_div_iff₀ hden_pos]
    have h1 : (2 : ℝ) ^ (k + 2) * (fgkA t (k + 3)) ^ 2 * fgkU t (k + 1) -
        (fgkA t (k + 2)) ^ (2 * t) * ((2 : ℝ) ^ k * (31 / 10)) ≤ fgkADeriv t (k + 4) := by
      linarith
    have h2 : (2 : ℝ) ^ (k + 2) * fgkA t (k + 4) * fgkU t (k + 1) ≤
        (2 : ℝ) ^ (k + 2) * (fgkA t (k + 3)) ^ 2 * fgkU t (k + 1) := by
      have hle : fgkA t (k + 4) ≤ (fgkA t (k + 3)) ^ 2 := hbasic_cur.2.2.2
      have hfac : 0 ≤ (2 : ℝ) ^ (k + 2) * fgkU t (k + 1) := by positivity
      calc (2 : ℝ) ^ (k + 2) * fgkA t (k + 4) * fgkU t (k + 1)
          = fgkA t (k + 4) * ((2 : ℝ) ^ (k + 2) * fgkU t (k + 1)) := by ring
        _ ≤ (fgkA t (k + 3)) ^ 2 * ((2 : ℝ) ^ (k + 2) * fgkU t (k + 1)) :=
            mul_le_mul_of_nonneg_right hle hfac
        _ = (2 : ℝ) ^ (k + 2) * (fgkA t (k + 3)) ^ 2 * fgkU t (k + 1) := by ring
    have h3 : (31 / 40) * ((fgkA t (k + 2)) ^ (2 * t) / fgkA t (k + 4)) *
        ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) =
        (fgkA t (k + 2)) ^ (2 * t) * ((2 : ℝ) ^ k * (31 / 10)) := by
      have h4 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_succ, pow_succ]; ring
      rw [h4]; field_simp [ne_of_gt ha_cur_pos]; ring
    have hexpand :
        (fgkU t (k + 1) - (31 / 40) * ((fgkA t (k + 2)) ^ (2 * t) / fgkA t (k + 4))) *
          ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) =
        (2 : ℝ) ^ (k + 2) * fgkA t (k + 4) * fgkU t (k + 1) -
          (31 / 40) * ((fgkA t (k + 2)) ^ (2 * t) / fgkA t (k + 4)) *
            ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) := by ring
    linarith
  · -- Upper step
    have hlog_neg :
        (fgkA t (k + 3)) ^ t * Real.log (fgkA t (k + 3)) -
        (fgkA t (k + 2)) ^ (2 * t) * (2 * Real.log (fgkA t (k + 2))) ≤ 0 := by
      have hl : Real.log (fgkA t (k + 3)) ≤ 2 * Real.log (fgkA t (k + 2)) := by
        calc Real.log (fgkA t (k + 3)) ≤ Real.log ((fgkA t (k + 2)) ^ 2) :=
              Real.log_le_log ha_prev_pos hbasic_prev.2.2.2
          _ = 2 * Real.log (fgkA t (k + 2)) := by rw [Real.log_pow]; norm_num
      have h1 : 0 ≤ Real.log (fgkA t (k + 3)) := Real.log_nonneg (by linarith [hbasic_cur.1])
      have h2 : 0 ≤ (fgkA t (k + 3)) ^ t := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hsub_nonneg : 0 ≤ (fgkA t (k + 2)) ^ (2 * t) *
        (2 * t * fgkADeriv t (k + 2) / fgkA t (k + 2)) := by
      have h1 : 0 ≤ (fgkA t (k + 2)) ^ (2 * t) := Real.rpow_nonneg (by linarith) _
      have h2 : 0 ≤ 2 * t * fgkADeriv t (k + 2) / fgkA t (k + 2) := by positivity
      exact mul_nonneg h1 h2
    have hda_up : fgkADeriv t (k + 4) ≤
        2 * fgkA t (k + 3) * fgkADeriv t (k + 3) +
        (fgkA t (k + 3)) ^ t * (t * fgkADeriv t (k + 3) / fgkA t (k + 3)) := by
      linarith
    have hsimp2 : (fgkA t (k + 3)) ^ t * (t * fgkADeriv t (k + 3) / fgkA t (k + 3)) =
        (2 : ℝ) ^ (k + 2) * ((t / 2) * (fgkA t (k + 3)) ^ t) * fgkU t (k + 1) := by
      rw [hda_prev, pow_succ (2 : ℝ) (k + 1)]
      field_simp [ne_of_gt ha_prev_pos]
    have hdiff_le : (fgkA t (k + 3)) ^ 2 + (t / 2) * (fgkA t (k + 3)) ^ t ≤
        fgkA t (k + 4) + fgkA t (k + 3) := by
      have h0 : 0 ≤ (1 - t / 2) * (fgkA t (k + 3)) ^ t :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
      linarith
    have hsharp_num : fgkADeriv t (k + 4) ≤
        (2 : ℝ) ^ (k + 2) * (fgkA t (k + 4) + fgkA t (k + 3)) * fgkU t (k + 1) := by
      have hfac : 0 ≤ (2 : ℝ) ^ (k + 2) * fgkU t (k + 1) := by positivity
      have hle_mul := mul_le_mul_of_nonneg_right hdiff_le hfac
      linarith
    have h7 := fgkA_sub_one_ge_seven_mul_pow ht0 ht1 k
    have hratio : (fgkA t (k + 4) + fgkA t (k + 3)) / fgkA t (k + 4) ≤
        1 + 1 / (7 * (2 : ℝ) ^ k) := by
      have hden : 0 < fgkA t (k + 3) - 1 := by linarith
      have hden2 : 0 < (fgkA t (k + 3)) ^ 2 - fgkA t (k + 3) := by nlinarith
      have hfrac : fgkA t (k + 3) / fgkA t (k + 4) ≤ 1 / (7 * (2 : ℝ) ^ k) := by
        calc fgkA t (k + 3) / fgkA t (k + 4)
            ≤ fgkA t (k + 3) / ((fgkA t (k + 3)) ^ 2 - fgkA t (k + 3)) :=
              div_le_div_of_nonneg_left ha_prev_pos.le hden2 ha_cur_ge
          _ = 1 / (fgkA t (k + 3) - 1) := by
              have hne1 : fgkA t (k + 3) ≠ 0 := ne_of_gt ha_prev_pos
              have hne2 : fgkA t (k + 3) - 1 ≠ 0 := ne_of_gt hden
              field_simp [hne1, hne2]
          _ ≤ 1 / (7 * (2 : ℝ) ^ k) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h7
      rw [add_div, div_self (ne_of_gt ha_cur_pos)]
      linarith
    have hu_step : fgkU t (k + 2) ≤ (1 + 1 / (7 * (2 : ℝ) ^ k)) * fgkU t (k + 1) := by
      change fgkADeriv t (k + 4) / ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) ≤ _
      have h1 : fgkADeriv t (k + 4) / ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) ≤
          ((fgkA t (k + 4) + fgkA t (k + 3)) / fgkA t (k + 4)) * fgkU t (k + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have heq : ((fgkA t (k + 4) + fgkA t (k + 3)) / fgkA t (k + 4)) * fgkU t (k + 1) *
            ((2 : ℝ) ^ (k + 2) * fgkA t (k + 4)) =
            (2 : ℝ) ^ (k + 2) * (fgkA t (k + 4) + fgkA t (k + 3)) * fgkU t (k + 1) := by
          field_simp [ne_of_gt ha_cur_pos]
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hratio hu_prev_nonneg)
    set x : ℝ := 1 / (2 : ℝ) ^ k
    have hx_pos : 0 < x := by positivity
    have hpow_step : 13 / (100 * (2 : ℝ) ^ (k + 1)) = (13 / 200) * x := by
      simp only [x, pow_succ]; ring
    have hprev_x : fgkU t (k + 1) ≤ 9 / 20 - (13 / 100) * x := by
      have : 13 / (100 * (2 : ℝ) ^ k) = (13 / 100) * x := by simp only [x]; ring
      linarith
    have hratio_x : 1 + 1 / (7 * (2 : ℝ) ^ k) = 1 + x / 7 := by simp only [x]; ring
    rw [hpow_step]
    rw [hratio_x] at hu_step
    have hmul : (1 + x / 7) * fgkU t (k + 1) ≤ (1 + x / 7) * (9 / 20 - (13 / 100) * x) :=
      mul_le_mul_of_nonneg_left hprev_x (by linarith)
    nlinarith

private noncomputable def fgkULower : ℕ → ℝ
  | 0 => 23 / 100
  | 1 => 9 / 100
  | k + 2 => 1 / 100 + 4 / (100 * (2 : ℝ) ^ k)

private noncomputable def fgkUUpper : ℕ → ℝ
  | 0 => 28 / 100
  | k + 1 => 9 / 20 - 13 / (100 * (2 : ℝ) ^ k)

private lemma fgkULower_nonneg (j : ℕ) : 0 ≤ fgkULower j := by
  rcases j with _ | _ | k
  · norm_num [fgkULower]
  · norm_num [fgkULower]
  · unfold fgkULower; positivity

private lemma fgkUUpper_le (j : ℕ) : fgkUUpper j ≤ 9 / 20 := by
  rcases j with _ | k
  · norm_num [fgkUUpper]
  · unfold fgkUUpper
    have : (0 : ℝ) ≤ 13 / (100 * (2 : ℝ) ^ k) := by positivity
    linarith

private lemma fgkU_strong_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    ∀ j : ℕ, fgkULower j ≤ fgkU t j ∧ fgkU t j ≤ fgkUUpper j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact fgkU_zero_bounds ht0 ht1
    | 1 =>
      have h1 := fgkU_one_bounds ht0 ht1
      exact ⟨h1.1, by simp only [fgkUUpper, pow_zero, mul_one]; linarith [h1.2]⟩
    | k + 2 =>
      have h_prev := ih (k + 1) (by omega)
      have h_pp := ih k (by omega)
      have hu_pp_nonneg : 0 ≤ fgkU t k := le_trans (fgkULower_nonneg k) h_pp.1
      have hu_pp_le : fgkU t k ≤ 9 / 20 := le_trans h_pp.2 (fgkUUpper_le k)
      have hu_prev_nonneg : 0 ≤ fgkU t (k + 1) := le_trans (fgkULower_nonneg (k + 1)) h_prev.1
      have hu_prev_le : fgkU t (k + 1) ≤ 9 / 20 - 13 / (100 * (2 : ℝ) ^ k) := h_prev.2
      have hstep := fgkU_step ht0 ht1 k hu_pp_nonneg hu_pp_le hu_prev_nonneg hu_prev_le
      refine ⟨?_, hstep.2⟩
      cases k with
      | zero =>
        have ha4 := fgkA_ge_four_step ht0 ht1
        have ha2 := fgkA_two_bounds ht0 ht1
        have ha2_2t : (fgkA t 2) ^ (2 * t) ≤ 3 := by
          calc (fgkA t 2) ^ (2 * t) ≤ (4 : ℝ) ^ (2 * t) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
            _ ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (4 : ℝ) ^ (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by norm_num
            _ ≤ 3 := by
                apply rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num : 0 < 3)
                norm_num
        have hrat : (fgkA t 2) ^ (2 * t) / fgkA t 4 ≤ 3 / 60 := by
          calc (fgkA t 2) ^ (2 * t) / fgkA t 4 ≤ 3 / fgkA t 4 :=
                div_le_div_of_nonneg_right ha2_2t (by linarith)
            _ ≤ 3 / 60 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha4
        have hprev1 : (9 / 100 : ℝ) ≤ fgkU t 1 := h_prev.1
        change 1 / 100 + 4 / (100 * (2 : ℝ) ^ 0) ≤ fgkU t 2
        norm_num
        linarith [hstep.1]
      | succ m =>
        have h50 := fgkA_sub_one_ge_fifty_mul_pow ht0 ht1 m
        have hbasic_prev := fgkA_basic_props ht0 ht1 (m + 2)
        have ha_prev_pos : 0 < fgkA t (m + 4) := fgkA_pos ht0 ht1 (m + 4) (by omega)
        have ha_cur_pos : 0 < fgkA t (m + 5) := fgkA_pos ht0 ht1 (m + 5) (by omega)
        have hpp_rpow : (fgkA t (m + 3)) ^ (2 * t) ≤ fgkA t (m + 4) := by
          calc (fgkA t (m + 3)) ^ (2 * t)
              ≤ (fgkA t (m + 4)) ^ (2 * t) :=
                Real.rpow_le_rpow (by linarith [hbasic_prev.1]) hbasic_prev.2.2.1 (by linarith)
            _ ≤ (fgkA t (m + 4)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hbasic_prev.1, hbasic_prev.2.2.1]) (by linarith)
            _ = fgkA t (m + 4) := Real.rpow_one _
        have ha_cur_ge : (fgkA t (m + 4)) ^ 2 - fgkA t (m + 4) ≤ fgkA t (m + 5) := by
          have h1 : (1 : ℝ) ≤ (fgkA t (m + 4)) ^ t :=
            Real.one_le_rpow (by linarith [hbasic_prev.1, hbasic_prev.2.2.1]) ht0
          have heq : fgkA t (m + 5) =
              (fgkA t (m + 4)) ^ 2 + (fgkA t (m + 4)) ^ t - (fgkA t (m + 3)) ^ (2 * t) := rfl
          linarith
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hrat : (fgkA t (m + 3)) ^ (2 * t) / fgkA t (m + 5) ≤ 1 / (50 * (2 : ℝ) ^ m) := by
          have hden : 0 < fgkA t (m + 4) - 1 := by linarith
          have hden2 : 0 < (fgkA t (m + 4)) ^ 2 - fgkA t (m + 4) := by nlinarith
          calc (fgkA t (m + 3)) ^ (2 * t) / fgkA t (m + 5)
              ≤ fgkA t (m + 4) / fgkA t (m + 5) :=
                div_le_div_of_nonneg_right hpp_rpow ha_cur_pos.le
            _ ≤ fgkA t (m + 4) / ((fgkA t (m + 4)) ^ 2 - fgkA t (m + 4)) :=
                div_le_div_of_nonneg_left ha_prev_pos.le hden2 ha_cur_ge
            _ = 1 / (fgkA t (m + 4) - 1) := by
                have hne1 : fgkA t (m + 4) ≠ 0 := ne_of_gt ha_prev_pos
                have hne2 : fgkA t (m + 4) - 1 ≠ 0 := ne_of_gt hden
                field_simp [hne1, hne2]
            _ ≤ 1 / (50 * (2 : ℝ) ^ m) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) h50
        have hprev_lb : 1 / 100 + 4 / (100 * (2 : ℝ) ^ m) ≤ fgkU t (m + 2) := h_prev.1
        change 1 / 100 + 4 / (100 * (2 : ℝ) ^ (m + 1)) ≤ fgkU t (m + 3)
        have hpow_step : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
        rw [hpow_step]
        have hdiff : (31 / 40 : ℝ) * (1 / (50 * (2 : ℝ) ^ m)) ≤ 2 / (100 * (2 : ℝ) ^ m) := by
          have : (31 / 40 : ℝ) / 50 ≤ 2 / 100 := by norm_num
          calc (31 / 40 : ℝ) * (1 / (50 * (2 : ℝ) ^ m))
              = ((31 / 40 : ℝ) / 50) / (2 : ℝ) ^ m := by ring
            _ ≤ (2 / 100 : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right this h2m_pos.le
            _ = 2 / (100 * (2 : ℝ) ^ m) := by ring
        have hsplit : 4 / (100 * (2 * (2 : ℝ) ^ m)) + 2 / (100 * (2 : ℝ) ^ m) =
            4 / (100 * (2 : ℝ) ^ m) := by ring
        linarith [hstep.1]

/-- Uniform bounds `0 ≤ fgkU t j ≤ 9/20` for all `j ≥ 0` and `t ∈ [0, 1/3]`. -/
lemma fgkU_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) :
    0 ≤ fgkU t j ∧ fgkU t j ≤ 9 / 20 :=
  ⟨le_trans (fgkULower_nonneg j) (fgkU_strong_bounds ht0 ht1 j).1,
   le_trans (fgkU_strong_bounds ht0 ht1 j).2 (fgkUUpper_le j)⟩

/-! ### Lipschitz continuity of `fgkL` and strict monotonicity of `fgkW` on `[0, 1/3]` -/

lemma fgkLSeq_lipschitz {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1 / 3) (j : ℕ) :
    0 ≤ fgkLSeq t j - fgkLSeq s j ∧ fgkLSeq t j - fgkLSeq s j ≤ (9 / 20) * (t - s) := by
  have hconv : Convex ℝ (Set.Icc s t) := convex_Icc s t
  have hcont : ContinuousOn (fun u => fgkLSeq u j) (Set.Icc s t) := fun u hu =>
    (hasDerivAt_fgkLSeq (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun u => fgkLSeq u j) (interior (Set.Icc s t)) := fun u hu => by
    rw [interior_Icc] at hu
    exact (hasDerivAt_fgkLSeq (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j).differentiableAt.differentiableWithinAt
  constructor
  · have hmono : MonotoneOn (fun u => fgkLSeq u j) (Set.Icc s t) := by
      apply monotoneOn_of_deriv_nonneg hconv hcont hdiff
      intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_fgkLSeq (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j).deriv]
      exact (fgkU_bounds (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j).1
    linarith [hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst]
  · set g : ℝ → ℝ := fun u => (9 / 20) * u - fgkLSeq u j
    have hmono : MonotoneOn g (Set.Icc s t) := by
      apply monotoneOn_of_deriv_nonneg hconv
      · exact (continuousOn_const.mul continuousOn_id).sub hcont
      · exact ((differentiableOn_const (9 / 20)).mul differentiableOn_id).sub hdiff
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt g (9 / 20 - fgkU u j) u := by
          have h1 : HasDerivAt (fun v : ℝ => (9 / 20 : ℝ) * v) (9 / 20) u := by
            simpa using (hasDerivAt_id u).const_mul (9 / 20 : ℝ)
          exact h1.sub (hasDerivAt_fgkLSeq (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j)
        rw [hd.deriv]
        have hub := (fgkU_bounds (t := u) (by linarith [hu.1]) (by linarith [hu.2]) j).2
        linarith
    have hle := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    dsimp [g] at hle
    linarith

lemma fgkL_lipschitz {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1 / 3) :
    0 ≤ fgkL t - fgkL s ∧ fgkL t - fgkL s ≤ (9 / 20) * (t - s) := by
  have hts : Tendsto (fun j => fgkLSeq t j - fgkLSeq s j) atTop (nhds (fgkL t - fgkL s)) :=
    (fgkLSeq_tendsto_fgkL (by linarith) ht1).sub (fgkLSeq_tendsto_fgkL hs0 (by linarith))
  constructor
  · exact ge_of_tendsto hts (Eventually.of_forall fun j => (fgkLSeq_lipschitz hs0 hst ht1 j).1)
  · exact le_of_tendsto hts (Eventually.of_forall fun j => (fgkLSeq_lipschitz hs0 hst ht1 j).2)

/-- `fgkW` is strongly strictly increasing on `[0, 1/3]`: `W(t) - W(s) ≥ (1/20) * (t - s)`. -/
lemma fgkW_strongly_increasing {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1 / 3) :
    (1 / 20 : ℝ) * (t - s) ≤ fgkW t - fgkW s := by
  have hL := (fgkL_lipschitz hs0 hst ht1).2
  have h1s : 0 < 1 - s / 2 := by linarith
  have h1t : 0 < 1 - t / 2 := by linarith
  have hinv : (1 / 2 : ℝ) * (t - s) ≤ (1 - t / 2)⁻¹ - (1 - s / 2)⁻¹ := by
    rw [inv_sub_inv (ne_of_gt h1t) (ne_of_gt h1s)]
    have hprod : 0 < (1 - t / 2) * (1 - s / 2) := by positivity
    have hprod_le : (1 - t / 2) * (1 - s / 2) ≤ 1 := by nlinarith
    have hnum : (1 - s / 2) - (1 - t / 2) = (t - s) / 2 := by ring
    rw [hnum]
    calc (1 / 2 : ℝ) * (t - s) = ((t - s) / 2) / 1 := by ring
      _ ≤ ((t - s) / 2) / ((1 - t / 2) * (1 - s / 2)) :=
          div_le_div_of_nonneg_left (by linarith) hprod hprod_le
  unfold fgkW
  linarith

lemma fgkW_strictMonoOn : StrictMonoOn fgkW (Set.Icc 0 (1 / 3)) := by
  intro s hs t ht hlt
  have h := fgkW_strongly_increasing hs.1 (le_of_lt hlt) ht.2
  linarith

lemma fgkW_continuousOn : ContinuousOn fgkW (Set.Icc 0 (1 / 3)) := by
  have hL_cont : ContinuousOn fgkL (Set.Icc 0 (1 / 3)) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have h := fgkL_lipschitz hx.1 hle hy.2
      rw [abs_of_nonneg h.1]
      have hdist : y - x < ε := by
        rw [abs_of_nonneg (by linarith)] at hxy; exact hxy
      linarith
    · have h := fgkL_lipschitz hy.1 hle hx.2
      rw [abs_sub_comm, abs_of_nonneg h.1]
      have hdist : x - y < ε := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy; exact hxy
      linarith
  have hinv_cont : ContinuousOn (fun t : ℝ => (1 - t / 2)⁻¹) (Set.Icc 0 (1 / 3)) := by
    refine ContinuousOn.inv₀ ?_ fun t ht => by linarith [ht.2]
    exact continuousOn_const.sub (continuousOn_id.div_const 2)
  exact hinv_cont.sub hL_cont

/-! ### Exact rational endpoint checks: `W(0) < 0` and `W(9/32) > 5 * 10⁻⁶` -/

lemma fgkW_zero_neg : fgkW 0 < 0 := by
  have ha0 : ∀ k : ℕ, fgkA 0 (k + 2) = (3 : ℝ) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp [fgkA]; norm_num
    | succ k ih =>
      have heq : fgkA 0 (k + 3) =
          (fgkA 0 (k + 2)) ^ 2 + (fgkA 0 (k + 2)) ^ (0 : ℝ) - (fgkA 0 (k + 1)) ^ (2 * (0 : ℝ)) := rfl
      change fgkA 0 (k + 3) = (3 : ℝ) ^ (2 ^ (k + 1))
      rw [heq]
      simp only [mul_zero, Real.rpow_zero, add_sub_cancel_right]
      rw [ih, ← pow_mul, ← pow_succ]
  have hL0 : fgkL 0 = Real.log 3 := by
    have hconst : fgkLSeq 0 = fun _ => Real.log 3 := by
      ext j
      unfold fgkLSeq
      rw [ha0 j, Real.log_pow]
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast
      field_simp [h2j]
    unfold fgkL
    rw [hconst]
    exact ciInf_const
  have hl3 : (1 : ℝ) < Real.log 3 := by
    have h := logAtanhLowerQ_le_log (q := 3) (by norm_num) 2
    have hq : (1 : ℚ) < logAtanhLowerQ 3 2 := by
      norm_num [logAtanhLowerQ, Finset.sum_range_succ]
    have hq' : ((1 : ℚ) : ℝ) < ((logAtanhLowerQ 3 2 : ℚ) : ℝ) := by exact_mod_cast hq
    norm_num at h hq'
    linarith
  unfold fgkW
  rw [hL0]
  norm_num
  linarith

/-- Certified rational lower bound `W(9/32) > 5 * 10⁻⁶` (Manuscript p. 5). -/
lemma fgkW_nine_thirty_seconds_gt : (5 : ℝ) / 10 ^ 6 < fgkW (9 / 32) := by
  set t : ℝ := 9 / 32
  have ht0 : 0 ≤ t := by norm_num [t]
  have ht1 : t ≤ 1 / 3 := by norm_num [t]
  have ht_cast : t = ((9 : ℕ) : ℝ) / ((32 : ℕ) : ℝ) := by norm_num [t]
  have hb : (2 : ℝ) ^ t ≤ (1215248 : ℝ) / 10 ^ 6 := by
    rw [ht_cast]
    apply rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num : 0 < 32)
    norm_num
  have ha2_le : fgkA t 2 ≤ (3215248 : ℝ) / 10 ^ 6 := by
    rw [fgkA_two]; linarith
  have hmid : (fgkA t 2) ^ t ≤ (1388846 : ℝ) / 10 ^ 6 := by
    calc (fgkA t 2) ^ t ≤ ((3215248 : ℝ) / 10 ^ 6) ^ t :=
          Real.rpow_le_rpow (by linarith [fgkA_two_bounds ht0 ht1]) ha2_le ht0
      _ = ((3215248 : ℝ) / 10 ^ 6) ^ (((9 : ℕ) : ℝ) / ((32 : ℕ) : ℝ)) := by rw [ht_cast]
      _ ≤ (1388846 : ℝ) / 10 ^ 6 := by
          apply rpow_div_le_of_pow_le (by norm_num) (by norm_num) (by norm_num : 0 < 32)
          norm_num
  have hsmall : (1476826 : ℝ) / 10 ^ 6 ≤ (2 : ℝ) ^ (2 * t) := by
    rw [show 2 * t = ((18 : ℕ) : ℝ) / ((32 : ℕ) : ℝ) by norm_num [t]]
    apply le_rpow_div_of_le_pow (by norm_num) (by norm_num) (by norm_num : 0 < 32)
    norm_num
  let a3_hi : ℚ := (3215248 / 10 ^ 6) ^ 2 + 1388846 / 10 ^ 6 - 1476826 / 10 ^ 6
  have ha3_le : fgkA t 3 ≤ (a3_hi : ℝ) := by
    have hsq : (fgkA t 2) ^ 2 ≤ ((3215248 : ℝ) / 10 ^ 6) ^ 2 := by
      have h2 := fgkA_two_bounds ht0 ht1
      nlinarith
    calc fgkA t 3 = (fgkA t 2) ^ 2 + (fgkA t 2) ^ t - (2 : ℝ) ^ (2 * t) := rfl
      _ ≤ ((3215248 : ℝ) / 10 ^ 6) ^ 2 + (1388846 : ℝ) / 10 ^ 6 - (1476826 : ℝ) / 10 ^ 6 := by
          linarith
      _ = (a3_hi : ℝ) := by push_cast [a3_hi]; ring
  have ha3_pos : 0 < fgkA t 3 := fgkA_pos ht0 ht1 3 (by omega)
  have ha3_div8_ge : (1 : ℚ) ≤ a3_hi / 8 := by norm_num [a3_hi]
  have ha3_div8_pos : (0 : ℝ) < ((a3_hi / 8 : ℚ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((a3_hi / 8 : ℚ) : ℝ) := by exact_mod_cast ha3_div8_ge
    linarith
  have hlog_a3 : Real.log (fgkA t 3) ≤
      3 * ((logAtanhUpperQ 2 6 : ℚ) : ℝ) + ((logAtanhUpperQ (a3_hi / 8) 3 : ℚ) : ℝ) := by
    have hsplit : (a3_hi : ℝ) = (2 : ℝ) ^ (3 : ℕ) * ((a3_hi / 8 : ℚ) : ℝ) := by
      push_cast; ring
    have hl2 := log_le_logAtanhUpperQ (q := 2) (by norm_num) 6
    norm_num at hl2
    have hlrem := log_le_logAtanhUpperQ (q := a3_hi / 8) ha3_div8_ge 3
    calc Real.log (fgkA t 3) ≤ Real.log (a3_hi : ℝ) := Real.log_le_log ha3_pos ha3_le
      _ = Real.log ((2 : ℝ) ^ (3 : ℕ) * ((a3_hi / 8 : ℚ) : ℝ)) := by rw [hsplit]
      _ = 3 * Real.log 2 + Real.log ((a3_hi / 8 : ℚ) : ℝ) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt ha3_div8_pos), Real.log_pow]; norm_num
      _ ≤ 3 * ((logAtanhUpperQ 2 6 : ℚ) : ℝ) + ((logAtanhUpperQ (a3_hi / 8) 3 : ℚ) : ℝ) := by
          linarith
  have hL_le : fgkL t ≤ Real.log (fgkA t 3) / 2 := by
    simpa [fgkLSeq] using fgkL_le_fgkLSeq ht0 ht1 1
  have hrat : (5 : ℚ) / 10 ^ 6 <
      (64 : ℚ) / 55 - (3 * logAtanhUpperQ 2 6 + logAtanhUpperQ (a3_hi / 8) 3) / 2 := by
    norm_num [a3_hi, logAtanhUpperQ, logAtanhLowerQ, Finset.sum_range_succ]
  have hrat' : ((5 / 10 ^ 6 : ℚ) : ℝ) <
      (((64 : ℚ) / 55 - (3 * logAtanhUpperQ 2 6 + logAtanhUpperQ (a3_hi / 8) 3) / 2 : ℚ) : ℝ) := by
    exact_mod_cast hrat
  push_cast at hrat'
  have hinv : (1 - t / 2)⁻¹ = (64 : ℝ) / 55 := by norm_num [t]
  unfold fgkW
  rw [hinv]
  linarith

/-! ### Existence, uniqueness, and sharp upper bound for `ρ` and `η` -/

/-- Existence and uniqueness of the root `ρ ∈ (0, 1/3)` of `W(ρ) = 0`. -/
theorem existsUnique_fgkRho : ∃! ρ : ℝ, ρ ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ fgkW ρ = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (fgkW 0) (fgkW (9 / 32)) :=
    ⟨le_of_lt fgkW_zero_neg, le_of_lt (lt_trans (by norm_num) fgkW_nine_thirty_seconds_gt)⟩
  have hcont : ContinuousOn fgkW (Set.Icc 0 (9 / 32)) :=
    fgkW_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))
  obtain ⟨ρ, hρ_mem, hρ_zero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 9 / 32) hcont hmem
  refine ⟨ρ, ⟨⟨hρ_mem.1, le_trans hρ_mem.2 (by norm_num)⟩, hρ_zero⟩, ?_⟩
  rintro ρ' ⟨hρ'_mem, hρ'_zero⟩
  exact fgkW_strictMonoOn.injOn hρ'_mem ⟨hρ_mem.1, le_trans hρ_mem.2 (by norm_num)⟩
    (hρ'_zero.trans hρ_zero.symm)

/-- The unique FGK root `ρ ∈ (0, 1/3)` satisfying `W(ρ) = 0`. -/
noncomputable def fgkRho : ℝ :=
  Classical.choose existsUnique_fgkRho

lemma fgkRho_spec : fgkRho ∈ Set.Icc (0 : ℝ) (1 / 3) ∧ fgkW fgkRho = 0 :=
  (Classical.choose_spec existsUnique_fgkRho).1

lemma fgkRho_pos : 0 < fgkRho := by
  have h := fgkRho_spec
  rcases lt_or_eq_of_le h.1.1 with hpos | heq
  · exact hpos
  · exfalso
    have h0 : fgkW 0 = fgkW fgkRho := congrArg fgkW heq
    linarith [h.2, fgkW_zero_neg]

lemma fgkRho_lt_nine_thirty_seconds : fgkRho < 9 / 32 := by
  by_contra hle
  push Not at hle
  have hmono : fgkW (9 / 32) ≤ fgkW fgkRho := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (fgkW_strictMonoOn ⟨by norm_num, by norm_num⟩ fgkRho_spec.1 hlt)
  linarith [fgkRho_spec.2, fgkW_nine_thirty_seconds_gt]

/-- The FGK conjectured constant `η = log 2 / log(2 / ρ)` (FGK Theorem 2 & Conjecture 1). -/
noncomputable def fgkEta : ℝ :=
  Real.log 2 / Real.log (2 / fgkRho)

/-- Strict upper bound `η < log 2 / log(64/9) < 3534 / 10000` (Manuscript p. 5). -/
theorem fgkEta_lt : fgkEta < (3534 : ℝ) / 10000 := by
  have hρ_pos : 0 < fgkRho := fgkRho_pos
  have hρ_lt : fgkRho < 9 / 32 := fgkRho_lt_nine_thirty_seconds
  have hdiv : (64 : ℝ) / 9 < 2 / fgkRho := by
    rw [div_lt_div_iff₀ (by norm_num) hρ_pos]
    linarith
  have hlog_64_9_pos : 0 < Real.log ((64 : ℝ) / 9) := Real.log_pos (by norm_num)
  have hlog_div : Real.log ((64 : ℝ) / 9) < Real.log (2 / fgkRho) :=
    Real.log_lt_log (by norm_num) hdiv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep1 : fgkEta < Real.log 2 / Real.log ((64 : ℝ) / 9) := by
    unfold fgkEta
    exact div_lt_div_of_pos_left hlog2_pos hlog_64_9_pos hlog_div
  have hstep2 : Real.log 2 / Real.log ((64 : ℝ) / 9) < (3534 : ℝ) / 10000 := by
    rw [div_lt_iff₀ hlog_64_9_pos]
    have h64_9 : Real.log ((64 : ℝ) / 9) = 6 * Real.log 2 - 2 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_pow, Real.log_pow]
      norm_num
    rw [h64_9]
    have hl2 := logAtanhLowerQ_le_log (q := 2) (by norm_num) 4
    have hl3 := log_le_logAtanhUpperQ (q := 3) (by norm_num) 4
    norm_num at hl2 hl3
    have hq : (1767 : ℚ) * logAtanhUpperQ 3 4 < 2801 * logAtanhLowerQ 2 4 := by
      norm_num [logAtanhUpperQ, logAtanhLowerQ, Finset.sum_range_succ]
    have hq' : ((1767 * logAtanhUpperQ 3 4 : ℚ) : ℝ) <
        ((2801 * logAtanhLowerQ 2 4 : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at hq'
    linarith
  exact lt_trans hstep1 hstep2

end EqualSumsRandomSets
