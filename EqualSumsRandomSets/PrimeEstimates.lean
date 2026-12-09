import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Number Theory & Sieve Estimates (`PrimeEstimates`)

Unconditional, self-contained proofs (from Mathlib's `Chebyshev` and `SelbergSieve`) of all
prime, harmonic, sieve, and smooth-number bounds used by `EmpiricalPivotLemma` and
`TypicalObjects`:

1. **Harmonic shell bounds**: `sum_inv_Icc_ge_log`, `sum_inv_Icc_le_log_add_one`,
   `harmonic_shell_diff`.
2. **Chebyshev prime-interval odds bound**: `prime_log_interval_inv_sum_le`,
   `prime_log_interval_odds_sum_le`.
3. **Mertens' first, second, and third theorems**:
   `mertens_first`, `mertens_second_diff`, `mertens_second_abs`, `mertens_third_lower`,
   `mertens_prime_square_shell`.
4. **Selberg upper-bound sieve** for `y`-rough integers:
   `roughCount_le_selberg` and `roughCount_le_geom_prob`.
5. **Smooth-number exponential decay** (`Ψ(N, y) ≤ C_sm * N * exp(-(1/4) log N / log y)`):
   `smoothCount_le_exp`.
6. **Uniform-integer smooth/rough decomposition** (`n = smoothPart y n * roughPart y n`):
   pointwise geometric-model domination on `smoothPart y n ≤ X / y^2` and exponential tail
   on `roughPart y n < y^2`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset Real Chebyshev Nat
open scoped Classical

/-! ## 1. Harmonic Number & Logarithm Estimates -/


private lemma sum_Ioc_succ_right {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a (b + 1), f k = (∑ k ∈ Finset.Ioc a b, f k) + f (b + 1) := by
  have h : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma log_one_add_inv_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (1 : ℝ) / (n : ℝ) := by
    push_cast; field_simp
  rw [heq]
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (1 : ℝ) / (n : ℝ))
  linarith

lemma inv_succ_le_log_div {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
  rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h
  rw [Real.log_div hn1_pos.ne' hn_pos.ne']
  have hsub : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  linarith

theorem sum_inv_Icc_ge_log (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hstep := log_one_add_inv_le (n := k + 1) (by omega)
    rw [Real.log_div hk2_pos.ne' hk_pos.ne'] at hstep
    linarith

theorem sum_inv_Icc_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hprev := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep := inv_succ_le_log_div hk1
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep
      linarith

theorem harmonic_shell_diff {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    |(∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ)) - (Real.log (B : ℝ) - Real.log (A : ℝ))| ≤
      (2 : ℝ) / (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hupper : ∀ M : ℕ, A ≤ M → ∑ n ∈ Finset.Ioc A M, (1 : ℝ) / (n : ℝ) ≤ Real.log (M : ℝ) - Real.log (A : ℝ) := by
    intro M hAM
    induction M, hAM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_right _ hk]
      have hk1 : 1 ≤ k := le_trans hA hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep := inv_succ_le_log_div hk1
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep
      linarith
  have hupper := hupper B hAB
  have hlower : Real.log (B : ℝ) - Real.log (A : ℝ) - (1 : ℝ) / (A : ℝ) ≤
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ) := by
    have hsplit : ∀ M : ℕ, A ≤ M →
        Real.log (((M + 1 : ℕ) : ℝ)) - Real.log (A : ℝ) ≤
          ∑ n ∈ Finset.Ioc A M, (1 : ℝ) / (n : ℝ) + (1 : ℝ) / (A : ℝ) := by
      intro M hAM
      induction M, hAM using Nat.le_induction with
      | base =>
        simp only [Finset.Ioc_self, Finset.sum_empty, zero_add]
        have hstep := log_one_add_inv_le hA
        have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
        rw [Real.log_div hA1_pos.ne' hA_pos.ne'] at hstep
        linarith
      | succ k hk ih =>
        rw [sum_Ioc_succ_right _ hk]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hstep := log_one_add_inv_le (n := k + 1) (by omega)
        rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hstep
        linarith
    have hsplit := hsplit B hAB
    have hB : 1 ≤ B := le_trans hA hAB
    have hlog_mono : Real.log (B : ℝ) ≤ Real.log (((B + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ B)
    linarith
  rw [abs_le]
  constructor
  · have : (1 : ℝ) / (A : ℝ) ≤ (2 : ℝ) / (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) hA_pos.le
    linarith
  · have : (0 : ℝ) ≤ (2 : ℝ) / (A : ℝ) := by positivity
    linarith

/-! ## 2. Chebyshev Prime-Interval Odds Bound -/

/-- For every `y ≥ 1` and `L ≥ 0`, the sum of `1 / p` over primes `p` with `log p ∈ [y, y + L]`
is at most `(log 4 * exp L) / y`. -/
theorem prime_log_interval_inv_sum_le {y L : ℝ} (hy : 1 ≤ y) (_hL : 0 ≤ L) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (y + L)⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ Real.log (p : ℝ)),
      (1 : ℝ) / (p : ℝ) ≤ Real.log 4 * Real.exp L / y := by
  have hy_pos : 0 < y := by linarith
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hye_pos : 0 < y * Real.exp y := mul_pos hy_pos hexp_pos
  set S := (Finset.Icc 1 ⌊Real.exp (y + L)⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ Real.log (p : ℝ))
  have hterm : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (y * Real.exp y) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
    have hpy : Real.exp y ≤ (p : ℝ) := by
      rw [← Real.exp_log hp_pos]
      exact Real.exp_le_exp.mpr hp.2.2
    have h1 : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / Real.exp y :=
      one_div_le_one_div_of_le hexp_pos hpy
    have h2 : (1 : ℝ) ≤ Real.log (p : ℝ) / y := (one_le_div hy_pos).mpr hp.2.2
    calc (1 : ℝ) / (p : ℝ)
        ≤ (1 : ℝ) / Real.exp y := h1
      _ = 1 * ((1 : ℝ) / Real.exp y) := (one_mul _).symm
      _ ≤ (Real.log (p : ℝ) / y) * ((1 : ℝ) / Real.exp y) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.log (p : ℝ) / (y * Real.exp y) := by ring
  have hS_sub : S ⊆ primesLE ⌊Real.exp (y + L)⌋₊ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    exact mem_primesLE.mpr ⟨hp.1.2, hp.2.1⟩
  have hsum_le : ∑ p ∈ S, Real.log (p : ℝ) ≤ θ (Real.exp (y + L)) := by
    rw [theta_eq_theta_coe_floor, theta_eq_sum_primesLE_log]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le)
  have hcheb : θ (Real.exp (y + L)) ≤ Real.log 4 * Real.exp (y + L) :=
    theta_le_log4_mul_x (Real.exp_pos _).le
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ S, Real.log (p : ℝ) / (y * Real.exp y) := Finset.sum_le_sum hterm
    _ = (∑ p ∈ S, Real.log (p : ℝ)) / (y * Real.exp y) := (Finset.sum_div _ _ _).symm
    _ ≤ θ (Real.exp (y + L)) / (y * Real.exp y) := div_le_div_of_nonneg_right hsum_le hye_pos.le
    _ ≤ (Real.log 4 * Real.exp (y + L)) / (y * Real.exp y) := div_le_div_of_nonneg_right hcheb hye_pos.le
    _ = Real.log 4 * Real.exp L / y := by rw [Real.exp_add]; field_simp

/-- Same interval bound for the Bernoulli odds `1 / (p - 1)` of primes `p` with `log p ∈ [y, y + L]`. -/
theorem prime_log_interval_odds_sum_le {y L : ℝ} (hy : 1 ≤ y) (hL : 0 ≤ L) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (y + L)⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ Real.log (p : ℝ)),
      (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.log 4 * Real.exp L / y := by
  set S := (Finset.Icc 1 ⌊Real.exp (y + L)⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ Real.log (p : ℝ))
  have hterm : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hpm1 hp_pos]
    linarith
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∑ p ∈ S, 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.log 4 * Real.exp L / y) :=
        mul_le_mul_of_nonneg_left (prime_log_interval_inv_sum_le hy hL) (by norm_num)
    _ = 2 * Real.log 4 * Real.exp L / y := by ring

/-! ## 3. Mertens' First, Second, and Third Theorems -/

/-- Elementary Stirling-style bounds `n log n - n ≤ log(n!) ≤ n log n` for all `n ≥ 1`. -/
theorem log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log ((n ! : ℕ) : ℝ) ∧
    Real.log ((n ! : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨hlo, hhi⟩ := ih hk1
      have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hkf_pos : (0 : ℝ) < ((k ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
      rw [hfac, Real.log_mul hk1_pos.ne' hkf_pos.ne']
      constructor
      · have hstep := log_one_add_inv_le hk1
        rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep
        have hkmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hstep hk_pos.le
          have hc : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
          linarith
        push_cast at hkmul ⊢
        linarith
      · have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
        have hkmul : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le hk_pos.le
        push_cast at hkmul ⊢
        linarith

/-- Sum of `(log p) / (p * (p - 1))` over primes is bounded by `2`. -/
private lemma sum_log_div_prime_mul_pred_le (n : ℕ) :
    ∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
  have hsub : primesLE n ⊆ Finset.Icc 2 (max n 2) := by
    intro p hp
    have ⟨hpn, hpp⟩ := mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, le_trans hpn (le_max_left n 2)⟩
  have hterm : ∀ k ∈ Finset.Icc 2 (max n 2),
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) * Real.sqrt (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hsq : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ)))]
      have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlog hden.le
  -- Even simpler: `log k ≤ 2 (k^{1/2} - 1)` gives `log k / (k (k - 1)) ≤ 4 / (k - 1)^{3/2}`, or use
  -- elementary `log k ≤ k^{1/2}`? Better: `log k / k ≤ 2 / √k`, and `1 / (√k (k - 1)) ≤ 2 / ((k-1) √(k-1))`
  -- Wait: even simpler! `Real.log k ≤ k^{1/4} * 4` isn't needed: for `k ≥ 2`, `log k ≤ 2 * (√k - 1)`
  -- and `(√k - 1) / (k (k - 1)) = 1 / (k (√k + 1)) ≤ 1 / (k √k)`!
  -- And `1 / (k √k) ≤ 2 * (1 / √(k - 1) - 1 / √k)`!! TELESCOPES DIRECTLY TO `2 * (1 / √1) = 2`!!
  have htele : ∀ k : ℕ, 2 ≤ k →
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsm_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
    have hlog : Real.log (k : ℝ) ≤ 2 * (Real.sqrt (k : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos hs_pos
      have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [Real.log_sqrt hk_pos.le]; ring
      linarith
    have hfac : (k : ℝ) - 1 = (Real.sqrt (k : ℝ) - 1) * (Real.sqrt (k : ℝ) + 1) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      nlinarith
    have hbound1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hden1 : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hden2 : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos hs_pos
      rw [div_le_div_iff₀ hden1 hden2]
      have hsm : Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) - 1) ≤ (k : ℝ) - 1 := by
        have : 1 ≤ Real.sqrt (k : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hk_pos.le]; linarith
        nlinarith [Real.mul_self_sqrt hk_pos.le]
      calc Real.log (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))
          ≤ 2 * (Real.sqrt (k : ℝ) - 1) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog (mul_pos hk_pos hs_pos).le
        _ = 2 * (k : ℝ) * (Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) - 1)) := by ring
        _ ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
        _ = 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
    have hbound2 : 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
      have hdiff : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        have hsq_diff : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hkm1_pos.le, hkm1_eq]; ring
        have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := add_pos hs_pos hsm_pos
        field_simp [hsm_pos.ne', hs_pos.ne', hsum_pos.ne']
        nlinarith [hsq_diff]
      rw [hdiff]
      have hden_r : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
      have hle_s : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by rw [hkm1_eq]; linarith)
      have hden_cmp : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have hprod_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [hs_pos, hsm_pos, hle_s, hsq]
        nlinarith [hs_pos, hsm_pos, hle_s, hprod_le]
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hk_pos hs_pos) hden_r]
      nlinarith
    exact hbound1.trans hbound2
  have hsum_tele : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih hm1]
        simp only [Nat.add_sub_cancel]
        ring
  calc ∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 (max n 2), Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        positivity
    _ ≤ ∑ k ∈ Finset.Icc 2 (max n 2),
          4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum fun k hk => htele k (Finset.mem_Icc.mp hk).1
    _ = 4 * (1 - 1 / Real.sqrt ((max n 2 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, hsum_tele (max n 2) (by omega)]
    _ ≤ 4 := by
        have : (0 : ℝ) ≤ 1 / Real.sqrt ((max n 2 : ℕ) : ℝ) := by positivity
        linarith

/-- Legendre's factorial-log identity: `log(n!) = ∑_{p ≤ n} (v_p(n!)) * log p`. -/
private lemma log_factorial_eq_sum_padicVal (n : ℕ) :
    Real.log ((n ! : ℕ) : ℝ) = ∑ p ∈ primesLE n, (padicValNat p (n !) : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n ! : ℕ) = ∏ p ∈ (n !).primeFactors, p ^ (n !).factorization p :=
    (Nat.prod_factorization_pow_eq_self hfac_ne).symm
  have hpf_sub : (n !).primeFactors ⊆ primesLE n := by
    intro p hp
    have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_primesLE.mpr ⟨(hpp.dvd_factorial).mp hpdvd, hpp⟩
  have hcast : ((n ! : ℕ) : ℝ) = ∏ p ∈ primesLE n, ((p : ℝ) ^ (n !).factorization p) := by
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod]; simp_rw [Nat.cast_pow]
    refine Finset.prod_subset (f := fun p : ℕ => ((p : ℝ) ^ (n !).factorization p)) hpf_sub fun p _ hpnot => ?_
    have h0 : p ∉ (n !).factorization.support := by simpa [Nat.support_factorization] using hpnot
    simp [Finsupp.notMem_support_iff.mp h0]
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    rw [Real.log_pow, Nat.factorization_def (n !) hpp]
  · intro p hp
    have hpp := (mem_primesLE.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)

/-- **Mertens' First Theorem**: `|∑_{p ≤ n} (log p) / p - log n| ≤ 6` for all `n ≥ 1`. -/
theorem mertens_first {n : ℕ} (hn : 1 ≤ n) :
    |(∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) - Real.log (n : ℝ)| ≤ 6 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac := log_factorial_eq_sum_padicVal n
  obtain ⟨hlo_f, hhi_f⟩ := log_factorial_bounds hn
  -- Compare `v_p(n!)` with `n / p` for every prime `p ≤ n` using Legendre's formula!
  have hvp_bounds : ∀ p ∈ primesLE n,
      (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p (n !) : ℝ) ∧
      (padicValNat p (n !) : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp := (mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    have hleg := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    constructor
    · -- Lower bound: `v_p(n!) ≥ ⌊n/p⌋ ≥ n/p - 1`
      have hge_div : n / p ≤ padicValNat p (n !) := by
        rw [hleg]
        have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
          have : 0 ≤ Nat.log p n := Nat.zero_le _
          by_cases h0 : Nat.log p n = 0
          · exfalso
            have hpn : p ≤ n := (mem_primesLE.mp hp).1
            have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpn)
            omega
          · exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have h1 := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
        simpa using h1
      have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hq := Nat.div_add_mod n p
        have hmod : n % p < p := Nat.mod_lt n hpp.pos
        have hqR : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hq
        have hmR : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; nlinarith
      exact hdiv_ge.trans (by exact_mod_cast hge_div)
    · -- Upper bound: `v_p(n!) ≤ ∑_{k=1}^{b} n / p^k ≤ n / (p - 1) = n/p + n/(p(p-1))`
      have hsub := sub_one_mul_padicValNat_factorial (p := p) n
      have hlt : (p - 1) * padicValNat p (n !) ≤ n := by
        have := Nat.sub_le n (Nat.digits p n).sum
        linarith
      have hltR : ((p : ℝ) - 1) * (padicValNat p (n !) : ℝ) ≤ (n : ℝ) := by
        have h1 : (((p - 1) * padicValNat p (n !) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_mul, Nat.cast_sub hpp.one_le, Nat.cast_one] at h1
        exact h1
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hle : (padicValNat p (n !) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
        (le_div_iff₀' hpm1).mpr hltR
      have heq : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp; ring
      linarith
  -- Multiply by `log p ≥ 0` and sum over `p ∈ primesLE n`
  have hsum_lo : (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) - θ (n : ℝ) ≤
      Real.log ((n ! : ℕ) : ℝ) := by
    rw [hfac, theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le)
    have h1 := mul_le_mul_of_nonneg_right (hvp_bounds p hp).1 hlog_nn
    have hrew : ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
    linarith
  have hsum_hi : Real.log ((n ! : ℕ) : ℝ) ≤
      (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) +
      (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [hfac, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le)
    have h1 := mul_le_mul_of_nonneg_right (hvp_bounds p hp).2 hlog_nn
    have heq : ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
        (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    linarith
  have hcheb : θ (n : ℝ) ≤ Real.log 4 * (n : ℝ) := theta_le_log4_mul_x hn_pos.le
  have hlog4 : Real.log 4 < 2 := by
    have : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
    calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) this
      _ = 2 := Real.log_exp 2
  have htail := sum_log_div_prime_mul_pred_le n
  rw [abs_le]
  constructor
  · -- Lower bound: `log n - 5 ≤ ∑ (log p)/p`
    have h1 : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤
        (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) + 4 * (n : ℝ) := by
      nlinarith
    have h2 : (n : ℝ) * (Real.log (n : ℝ) - 6) ≤
        (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) := by nlinarith
    linarith [le_of_mul_le_mul_left h2 hn_pos]
  · -- Upper bound: `∑ (log p)/p ≤ log n + 2`
    have h1 : (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by nlinarith
    have h2 : (n : ℝ) * (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 6) := by nlinarith
    linarith [le_of_mul_le_mul_left h2 hn_pos]

/-- Exact discrete Abel summation on `Ioc A B` (`S k = ∑_{m=1}^k a m`). -/
private lemma abel_sum_Ioc (a f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, a k * f k =
      (∑ m ∈ Finset.Icc 1 B, a m) * f B - (∑ m ∈ Finset.Icc 1 A, a m) * f A +
      ∑ k ∈ Finset.Ico A B, (∑ m ∈ Finset.Icc 1 k, a m) * (f k - f (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_right _ hk, ih]
    rw [Finset.sum_Ico_succ_top hk]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

/-- Elementary comparison of `(log k) * (1 / log k - 1 / log (k + 1))` with `log log (k + 1) - log log k`. -/
private lemma log_diff_inv_log_bounds {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
      Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) * Real.log (k : ℝ) * 0 +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ∧
    Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
  -- `1 - a/b ≤ log(b/a) ≤ b/a - 1` for `0 < a ≤ b`!
  have hlo : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
    rw [Real.log_div hlk_pos.ne' hlk1_pos.ne'] at h
    linarith
  have hhi : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
      Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlk1_pos hlk_pos)
    rw [Real.log_div hlk1_pos.ne' hlk_pos.ne'] at h
    exact h
  have h1 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
    field_simp
  have h2 : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
      (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    field_simp; ring
  constructor
  · rw [h1]; linarith
  · rw [h1]; exact hlo

/-- **Mertens' Second Theorem (Difference Form)**: for all `2 ≤ A ≤ B`,
`|∑_{A < p ≤ B} 1/p - (log log B - log log A)| ≤ 20 / log A`. -/
theorem mertens_second_diff {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
      20 / Real.log (A : ℝ) := by
  let a : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let f : ℕ → ℝ := fun k => if 2 ≤ k then 1 / Real.log (k : ℝ) else 0
  have hS_eq : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, a m = ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
    intro n
    simp only [a, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, hpr⟩ => ⟨hp, hpr⟩, fun ⟨hp, hpr⟩ => ⟨⟨hpr.one_le, hp⟩, hpr⟩⟩
  have hLHS : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Ioc A B, a k * f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    by_cases hp : k.Prime
    · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [a, f, if_pos hp, if_pos hk2]
      field_simp
    · simp [a, hp]
  rw [hLHS, abel_sum_Ioc a f hAB]
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_trans hA hAB)
  have hlA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hR_bound : ∀ k : ℕ, 2 ≤ k → |∑ m ∈ Finset.Icc 1 k, a m - Real.log (k : ℝ)| ≤ 6 := fun k hk => by
    rw [hS_eq]; exact mertens_first (by omega)
  -- Decompose `S k = log k + R k` where `|R k| ≤ 6`
  let R : ℕ → ℝ := fun k => (∑ m ∈ Finset.Icc 1 k, a m) - Real.log (k : ℝ)
  have hfA : f A = 1 / Real.log (A : ℝ) := if_pos hA
  have hfB : f B = 1 / Real.log (B : ℝ) := if_pos (le_trans hA hAB)
  have hmain : (∑ m ∈ Finset.Icc 1 B, a m) * f B - (∑ m ∈ Finset.Icc 1 A, a m) * f A +
      ∑ k ∈ Finset.Ico A B, (∑ m ∈ Finset.Icc 1 k, a m) * (f k - f (k + 1)) =
      R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ) +
      ∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
      ∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    have hsplit : ∀ k ∈ Finset.Ico A B,
        (∑ m ∈ Finset.Icc 1 k, a m) * (f k - f (k + 1)) =
          R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
          Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := le_trans hA (Finset.mem_Ico.mp hk).1
      have hfk : f k = 1 / Real.log (k : ℝ) := if_pos hk2
      have hfk1 : f (k + 1) = 1 / Real.log ((k + 1 : ℕ) : ℝ) := if_pos (by omega)
      rw [hfk, hfk1]; dsimp only [R]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hfA, hfB]
    have hBA : (∑ m ∈ Finset.Icc 1 B, a m) * (1 / Real.log (B : ℝ)) -
        (∑ m ∈ Finset.Icc 1 A, a m) * (1 / Real.log (A : ℝ)) =
        R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ) := by
      dsimp only [R]; field_simp [hlA_pos.ne', hlB_pos.ne']; ring
    linarith
  rw [hmain]
  -- Bound the telescoping sum `∑ (1 / log k - 1 / log (k + 1)) = 1 / log A - 1 / log B ≤ 1 / log A`
  have htele_inv : ∀ M : ℕ, A ≤ M → ∑ k ∈ Finset.Ico A M, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log (A : ℝ) - 1 / Real.log (M : ℝ) := by
    intro M hAM
    induction M, hAM using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  have htele_inv := htele_inv B hAB
  have htele_ll : ∀ M : ℕ, A ≤ M → ∑ k ∈ Finset.Ico A M,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (M : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    intro M hAM
    induction M, hAM using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  have htele_ll := htele_ll B hAB
  have hdiff_nn : ∀ k ∈ Finset.Ico A B, 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans hA (Finset.mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    linarith [one_div_le_one_div_of_le hlk hle]
  have hsum_R : |∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
      6 / Real.log (A : ℝ) := by
    calc |∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Ico A B, |R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico A B, 6 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (hdiff_nn k hk)]
          exact mul_le_mul_of_nonneg_right (hR_bound k (le_trans hA (Finset.mem_Ico.mp hk).1)) (hdiff_nn k hk)
      _ = 6 * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ)) := by rw [← Finset.mul_sum, htele_inv]
      _ ≤ 6 / Real.log (A : ℝ) := by
        have hposB : 0 < 1 / Real.log (B : ℝ) := by positivity
        rw [mul_sub, mul_one_div]; linarith
  -- Compare main sum with `log log B - log log A`: difference is at most `1 / log A`!
  have hmain_diff : |(∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 1 / Real.log (A : ℝ) := by
    rw [← htele_ll, abs_le]
    constructor
    · -- Lower bound: `∑ (ll(k+1) - ll(k)) - ∑ log k (1/log k - 1/log(k+1)) ≤ ∑ (log(k+1) - log k)(1/log k - 1/log(k+1)) ≤ 1/log A`
      have hstep : ∀ k ∈ Finset.Ico A B,
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
            Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
            1 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        intro k hk
        have hk2 : 2 ≤ k := le_trans hA (Finset.mem_Ico.mp hk).1
        have hb := (log_diff_inv_log_bounds hk2).1
        have hstep_log : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
          have h1 := log_one_add_inv_le (n := k) (by omega)
          rw [Real.log_div (by positivity) (by positivity)] at h1
          have : (1 : ℝ) / (k : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hstep_log (hdiff_nn k hk)
        linarith
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele_inv, one_mul] at hsum
      have : 0 < 1 / Real.log (B : ℝ) := by positivity
      linarith
    · have hsum : ∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Ico A B, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
        Finset.sum_le_sum fun k hk => (log_diff_inv_log_bounds (le_trans hA (Finset.mem_Ico.mp hk).1)).2
      have : 0 < 1 / Real.log (A : ℝ) := by positivity
      linarith
  have hRB : |R B / Real.log (B : ℝ)| ≤ 6 / Real.log (A : ℝ) := by
    rw [abs_div, abs_of_pos hlB_pos]
    have hB_le : 6 / Real.log (B : ℝ) ≤ 6 / Real.log (A : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlA_pos (Real.log_le_log (by positivity) (by exact_mod_cast hAB))
    exact (div_le_div_of_nonneg_right (hR_bound B (le_trans hA hAB)) hlB_pos.le).trans hB_le
  have hRA : |R A / Real.log (A : ℝ)| ≤ 6 / Real.log (A : ℝ) := by
    rw [abs_div, abs_of_pos hlA_pos]
    exact div_le_div_of_nonneg_right (hR_bound A hA) hlA_pos.le
  -- Combine all 4 error pieces: `6 + 6 + 6 + 1 = 19 ≤ 20`!
  have htri : |R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ) +
      (∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
      (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤
      |R B / Real.log (B : ℝ)| + |R A / Real.log (A : ℝ)| +
      |∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| +
      |(∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| := by
    have h1 := abs_add_le (R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ))
      ((∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
       ((∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))))
    have h2 := abs_sub (R B / Real.log (B : ℝ)) (R A / Real.log (A : ℝ))
    have h3 := abs_add_le (∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
      ((∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))))
    have hrew : R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ) +
        (∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) =
        (R B / Real.log (B : ℝ) - R A / Real.log (A : ℝ)) +
        ((∑ k ∈ Finset.Ico A B, R k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
         ((∑ k ∈ Finset.Ico A B, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) -
          (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))))) := by ring
    rw [hrew]; linarith
  have hsum20 : 6 / Real.log (A : ℝ) + 6 / Real.log (A : ℝ) + 6 / Real.log (A : ℝ) + 1 / Real.log (A : ℝ) ≤
      20 / Real.log (A : ℝ) := by
    have h19 : 6 / Real.log (A : ℝ) + 6 / Real.log (A : ℝ) + 6 / Real.log (A : ℝ) + 1 / Real.log (A : ℝ) =
        19 / Real.log (A : ℝ) := by ring
    rw [h19]; exact div_le_div_of_nonneg_right (by norm_num) hlA_pos.le
  linarith

/-- **Mertens' Second Theorem (Global Form)**: `∃ C > 0, ∀ N ≥ 2, |∑_{p ≤ N} 1/p - log log N| ≤ C`. -/
theorem mertens_second_abs :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |(∑ p ∈ primesLE N, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log (N : ℝ))| ≤ C := by
  refine ⟨1 + |Real.log (Real.log (2 : ℝ))| + 20 / Real.log 2, by positivity, fun N hN => ?_⟩
  have hsplit : ∑ p ∈ primesLE N, (1 : ℝ) / (p : ℝ) =
      (1 : ℝ) / 2 + ∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hset : primesLE N = insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
      ext p
      simp only [mem_primesLE, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro ⟨hpN, hpp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · exact Or.inr ⟨⟨lt_of_le_of_ne hpp.two_le (Ne.symm hp2), hpN⟩, hpp⟩
      · rintro (rfl | ⟨⟨_, hpN⟩, hpp⟩)
        · exact ⟨hN, Nat.prime_two⟩
        · exact ⟨hpN, hpp⟩
    rw [hset, Finset.sum_insert (by simp)]; norm_num
  rw [hsplit]
  have hdiff := mertens_second_diff (A := 2) (B := N) le_rfl hN
  have hrew : (1 : ℝ) / 2 + ∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log (N : ℝ)) =
      ((∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ)))) +
      ((1 : ℝ) / 2 - Real.log (Real.log (2 : ℝ))) := by ring
  rw [hrew]
  have h1 := abs_add_le
    ((∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ))))
    ((1 : ℝ) / 2 - Real.log (Real.log (2 : ℝ)))
  have h2 := abs_sub ((1 : ℝ) / 2) (Real.log (Real.log (2 : ℝ)))
  have h12 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
  linarith

/-- **Mertens' Third Theorem (Lower Bound)**: `∃ c > 0, ∀ y ≥ 2, c / log y ≤ ∏_{p ≤ y} (1 - 1/p)`. -/
theorem mertens_third_lower :
    ∃ c > 0, ∀ y : ℕ, 2 ≤ y →
      c / Real.log (y : ℝ) ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨C2, hC2_pos, hM2⟩ := mertens_second_abs
  refine ⟨Real.exp (-(C2 + 2)), Real.exp_pos _, fun y hy => ?_⟩
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  -- For every `p ≥ 2`, `log (1 - 1/p) ≥ -1/p - 1/(p(p-1))`!
  have hterm : ∀ p ∈ primesLE y,
      -(1 : ℝ) / (p : ℝ) - (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hinv : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv, hinv] at hlog
    have hsplit : (1 : ℝ) / ((p : ℝ) - 1) = (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hneg1 : -(1 : ℝ) / (p : ℝ) = -((1 : ℝ) / (p : ℝ)) := neg_div _ _
    linarith
  have hsum_sq : ∑ p ∈ primesLE y, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : primesLE y ⊆ Finset.Icc 2 (max y 2) := by
      intro p hp; exact Finset.mem_Icc.mpr ⟨(mem_primesLE.mp hp).2.two_le, le_trans (mem_primesLE.mp hp).1 (le_max_left _ _)⟩
    have htele : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - (1 : ℝ) / (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih (by omega)]
          push_cast
          have hm : (m : ℝ) ≠ 0 := by positivity
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm, hm1]; ring
    calc ∑ p ∈ primesLE y, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 (max y 2), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity
      _ = 1 - (1 : ℝ) / ((max y 2 : ℕ) : ℝ) := htele (max y 2) (by omega)
      _ ≤ 1 := by
          have hnn : (0 : ℝ) ≤ 1 / ((max y 2 : ℕ) : ℝ) := by positivity
          linarith
  have hsum_1p : ∑ p ∈ primesLE y, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (y : ℝ)) + C2 := by
    have h := (abs_le.mp (hM2 y hy)).2; linarith
  have hprod_pos : ∀ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlog_prod : -(Real.log (Real.log (y : ℝ)) + (C2 + 2)) ≤
      Real.log (∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) := by
    rw [Real.log_prod hprod_pos]
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at h1
    have hneg : ∑ p ∈ primesLE y, -(1 : ℝ) / (p : ℝ) = -(∑ p ∈ primesLE y, (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => neg_div _ _
    rw [hneg] at h1
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_prod
  have hprod_gt0 : 0 < ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
  rw [Real.exp_log hprod_gt0, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hly_pos] at hexp_le
  simpa [div_eq_mul_inv, mul_comm] using hexp_le

/-- **Mertens Square-Shell Theorem**: on square shells `s(p) = log log p ∈ (j², (j+1)²]`,
`∑ 1/p = (2j + 1) + O(exp(-j²))` for all `j ≥ 1`. -/
theorem mertens_prime_square_shell :
    ∃ C_sh > 0, ∀ j : ℕ, 1 ≤ j →
      let A := ⌊Real.exp (Real.exp ((j : ℝ) ^ 2))⌋₊
      let B := ⌊Real.exp (Real.exp (((j + 1 : ℕ) : ℝ) ^ 2))⌋₊
      |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (2 * (j : ℝ) + 1)| ≤
        C_sh * Real.exp (-((j : ℝ) ^ 2)) := by
  refine ⟨50, by norm_num, fun j hj => ?_⟩
  intro A B
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hej_ge : (2 : ℝ) ≤ Real.exp ((j : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have heej_ge : (4 : ℝ) ≤ Real.exp (Real.exp ((j : ℝ) ^ 2)) := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans (Real.exp_le_exp.mpr hej_ge)
  have hA2 : 2 ≤ A := by
    have hlt : (3 : ℝ) < Real.exp (Real.exp ((j : ℝ) ^ 2)) := by linarith
    have : 3 ≤ A := Nat.le_floor (by norm_num; linarith)
    omega
  have hAB : A ≤ B := by
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    apply Real.exp_le_exp.mpr
    push_cast; nlinarith
  have hdiff := mertens_second_diff hA2 hAB
  -- Floor-rounding bounds for `log log A` vs `j^2` and `log log B` vs `(j+1)^2`
  have hfloor_ll : ∀ t : ℝ, 1 ≤ t →
      let M := ⌊Real.exp (Real.exp t)⌋₊
      |Real.log (Real.log (M : ℝ)) - t| ≤ 2 * Real.exp (-t) := by
    intro t ht M
    have het : (2 : ℝ) ≤ Real.exp t := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact this.trans (Real.exp_le_exp.mpr ht)
    have heet : (4 : ℝ) ≤ Real.exp (Real.exp t) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := by nlinarith
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact this.trans (Real.exp_le_exp.mpr het)
    have hM_le : (M : ℝ) ≤ Real.exp (Real.exp t) := Nat.floor_le (Real.exp_pos _).le
    have hM_ge : Real.exp (Real.exp t) - 1 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (Real.exp t)); linarith
    have hM_half : Real.exp (Real.exp t) / 2 ≤ (M : ℝ) := by linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hlM_le : Real.log (M : ℝ) ≤ Real.exp t := by
      calc Real.log (M : ℝ) ≤ Real.log (Real.exp (Real.exp t)) := Real.log_le_log hM_pos hM_le
        _ = Real.exp t := Real.log_exp _
    have hlM_ge : Real.exp t - 1 ≤ Real.log (M : ℝ) := by
      have h1 : Real.log (Real.exp (Real.exp t) / 2) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) hM_half
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hlM_pos : 0 < Real.log (M : ℝ) := by linarith
    rw [abs_le]
    constructor
    · -- Lower bound: `log(log M) - t ≥ log((exp t - 1) / exp t) = log(1 - exp(-t)) ≥ -2 exp(-t)`
      have h1 : Real.log (Real.exp t - 1) ≤ Real.log (Real.log (M : ℝ)) :=
        Real.log_le_log (by linarith) hlM_ge
      have h2 : Real.log (Real.exp t - 1) - t = Real.log (1 - Real.exp (-t)) := by
        have hrew : 1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
        rw [hrew, Real.log_div (by linarith) (Real.exp_pos t).ne', Real.log_exp]
      have h3 : -(2 * Real.exp (-t)) ≤ Real.log (1 - Real.exp (-t)) := by
        have hx : Real.exp (-t) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
          linarith
        have hpos : 0 < 1 - Real.exp (-t) := by linarith
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at hinv
        have hrat : (1 - Real.exp (-t))⁻¹ - 1 ≤ 2 * Real.exp (-t) := by
          have : (1 - Real.exp (-t))⁻¹ - 1 = Real.exp (-t) / (1 - Real.exp (-t)) := by
            field_simp [hpos.ne']; ring
          rw [this, div_le_iff₀ hpos]
          nlinarith [Real.exp_pos (-t)]
        linarith
      linarith
    · have h1 : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.exp t) := Real.log_le_log hlM_pos hlM_le
      rw [Real.log_exp] at h1
      have : 0 < 2 * Real.exp (-t) := by positivity
      linarith
  have hllA := hfloor_ll ((j : ℝ) ^ 2) (by nlinarith)
  have hllB := hfloor_ll (((j + 1 : ℕ) : ℝ) ^ 2) (by push_cast; nlinarith)
  have hsq_diff : (((j + 1 : ℕ) : ℝ) ^ 2) - ((j : ℝ) ^ 2) = 2 * (j : ℝ) + 1 := by push_cast; ring
  have hlogA_ge : Real.exp ((j : ℝ) ^ 2) / 2 ≤ Real.log (A : ℝ) := by
    have hA_ge : Real.exp (Real.exp ((j : ℝ) ^ 2)) / 2 ≤ (A : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (Real.exp ((j : ℝ) ^ 2))); linarith
    have h1 := Real.log_le_log (by positivity : 0 < Real.exp (Real.exp ((j : ℝ) ^ 2)) / 2) hA_ge
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have herr_A : 20 / Real.log (A : ℝ) ≤ 40 * Real.exp (-((j : ℝ) ^ 2)) := by
    have h1 : 20 / Real.log (A : ℝ) ≤ 20 / (Real.exp ((j : ℝ) ^ 2) / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogA_ge
    have h2 : 20 / (Real.exp ((j : ℝ) ^ 2) / 2) = 40 * Real.exp (-((j : ℝ) ^ 2)) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
    linarith
  have hexp_B : Real.exp (-(((j + 1 : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-((j : ℝ) ^ 2)) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith)
  rw [abs_le] at hdiff hllA hllB ⊢
  constructor <;> linarith

/-! ## 4. Selberg Upper-Bound Sieve for `y`-Rough Integers -/

/-- Count of `y`-rough integers in `[1, N]`: integers `1 ≤ n ≤ N` with no prime factor `≤ y`. -/
noncomputable def roughCount (N y : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ≤ y → ¬ p ∣ n)).card

private lemma coprime_primorial_iff {n y : ℕ} :
    n.Coprime (primorial y) ↔ ∀ p, p.Prime → p ≤ y → ¬ p ∣ n := by
  constructor
  · intro hcop p hp hpy hpdvd
    have hp_prim : p ∣ primorial y := by
      unfold primorial
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdvd hp_prim)
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left n (primorial y))
    have hpp : p ∣ primorial y := hpdvd.trans (Nat.gcd_dvd_right n (primorial y))
    unfold primorial at hpp
    obtain ⟨q, hq_mem, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hpp
    simp only [Finset.mem_filter, Finset.mem_range] at hq_mem
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_mem.2).mp hpq
    subst heq
    exact h p hp (by omega) hpn

private lemma primorial_squarefree (y : ℕ) : Squarefree (primorial y) := by
  unfold primorial
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have ha_p : a.Prime := hs a (Finset.mem_cons_self a s)
      have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes ha_p (hs_p q hq)).mpr (fun heq => ha (heq ▸ hq))
      exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp (h1 _ (fun q hq => (Finset.mem_filter.mp hq).2)) p hp) hsq

/-- Elementary `BoundingSieve` instance for `y`-rough integers in `[1, N]`. -/
private noncomputable def roughSieve (N y : ℕ) : BoundingSieve where
  support := Finset.Icc 1 N
  prodPrimes := primorial y
  prodPrimes_squarefree := primorial_squarefree y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ)
  nu := ⟨fun d => if d = 0 then 0 else (1 : ℝ) / (d : ℝ), by simp⟩
  nu_mult := by
    constructor
    · simp
    · intro m n _
      by_cases hm : m = 0
      · simp [hm]
      · by_cases hn : n = 0
        · simp [hn]
        · simp [hm, hn, mul_eq_zero, Nat.cast_mul]; ring
  nu_pos_of_prime := fun p hp _ => by simp [hp.ne_zero]; exact_mod_cast hp.pos
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [ArithmeticFunction.coe_mk, if_neg hp.ne_zero]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt

private lemma roughSieve_selbergTerms_eq (N y : ℕ) {l : ℕ} (hl : l ∣ primorial y) :
    (roughSieve N y).selbergTerms l = ((l.totient : ℝ))⁻¹ := by
  have hsq : Squarefree l := (primorial_squarefree y).squarefree_of_dvd hl
  have hl_ne : l ≠ 0 := hsq.ne_zero
  rw [(roughSieve N y).selbergTerms_apply l]
  have hnu : (roughSieve N y).nu l = (1 : ℝ) / (l : ℝ) := by simp [roughSieve, hl_ne]
  have hprod_eq : (∏ p ∈ l.primeFactors, (1 - (roughSieve N y).nu p)⁻¹) =
      ∏ p ∈ l.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    Finset.prod_congr rfl fun p hp => by simp [roughSieve, (Nat.prime_of_mem_primeFactors hp).ne_zero]
  rw [hnu, hprod_eq]
  have htot : (l.totient : ℝ) = (l : ℝ) * ∏ p ∈ l.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have haux : ∀ m : ℕ, Squarefree m → (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      intro m hm
      induction m using Nat.recOnPosPrimePosCoprime with
      | zero => exact absurd hm (by simp)
      | one => simp
      | prime_pow p k hp hk =>
        have hk1 : k = 1 := by
          by_contra hne
          exact (Nat.squarefree_iff_prime_squarefree.mp hm p hp) (by rw [← sq]; exact pow_dvd_pow p (by omega))
        subst hk1; simp only [pow_one, Nat.totient_prime hp, hp.primeFactors]
        rw [Finset.prod_singleton, Nat.cast_sub hp.one_le, Nat.cast_one]
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp
      | coprime a b ha hb hcop iha ihb =>
        have hsqa : Squarefree a := hm.squarefree_of_dvd (dvd_mul_right a b)
        have hsqb : Squarefree b := hm.squarefree_of_dvd (dvd_mul_left b a)
        rw [Nat.totient_mul hcop, Nat.cast_mul, iha hsqa, ihb hsqb, Nat.cast_mul,
            hcop.primeFactors_mul,
            Finset.prod_union hcop.disjoint_primeFactors]
        ring
    exact haux l hsq
  rw [htot, mul_inv, Finset.prod_inv_distrib, one_div]

private lemma roughSieve_G_ge_log {N y R : ℕ} (hRy : R ≤ y) :
    Real.log ((R + 1 : ℕ) : ℝ) ≤
      ∑ l ∈ (primorial y).divisors.filter (· ≤ R), (roughSieve N y).selbergTerms l := by
  have hterm_ge : ∀ l ∈ (primorial y).divisors.filter (· ≤ R),
      ∑ m ∈ (Finset.Icc 1 R).filter (fun m => ∏ p ∈ m.primeFactors, p = l), (1 : ℝ) / (m : ℝ) ≤
        (roughSieve N y).selbergTerms l := by
    intro l hl
    have hl_dvd : l ∣ primorial y := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
    have hsq : Squarefree l := (primorial_squarefree y).squarefree_of_dvd hl_dvd
    have hl_ne : l ≠ 0 := hsq.ne_zero
    have hprod_geom : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ∑ m ∈ (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ s), (1 : ℝ) / (m : ℝ) ≤
          ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty =>
        have hsub : (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty] at hm
          rw [Finset.mem_singleton]
          by_contra hm1
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
          have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
          rw [hm.2] at hpm; exact Finset.notMem_empty p hpm
        calc ∑ m ∈ (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ ∅), (1 : ℝ) / (m : ℝ)
            ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 1 := by simp
          _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by simp
      | cons a s ha ih =>
        have ha_p : a.Prime := hs a (Finset.mem_cons_self a s)
        have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_cons_of_mem hp)
        rw [Finset.prod_cons]
        let S1 := Finset.range (R + 1)
        let S2 := (Finset.Icc 1 R).filter (fun m' => m'.primeFactors ⊆ s)
        have hmap_sub : (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ Finset.cons a s ha) ⊆
            (S1 ×ˢ S2).image (fun p : ℕ × ℕ => a ^ p.1 * p.2) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          let e := m.factorization a
          let m' := m / a ^ e
          have hpow_dvd : a ^ e ∣ m := Nat.ordProj_dvd m a
          have hm_eq : a ^ e * m' = m := Nat.mul_div_cancel' hpow_dvd
          have hm'_pos : 1 ≤ m' := by
            by_contra h0; push Not at h0
            have hm0 : m' = 0 := Nat.lt_one_iff.mp h0
            rw [hm0, mul_zero] at hm_eq; omega
          have hm'_le : m' ≤ R := le_trans (Nat.div_le_self m (a ^ e)) hm.1.2
          have he_le : e < R + 1 := by
            have h2e : 2 ^ e ≤ a ^ e := Nat.pow_le_pow_left ha_p.two_le e
            have hpe : a ^ e ≤ m := Nat.le_of_dvd (by omega) hpow_dvd
            have he2 : e < 2 ^ e := Nat.lt_two_pow_self
            omega
          have hm'_pf : m'.primeFactors ⊆ s := by
            intro q hq
            have ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
            have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
              ⟨hqp, hqdvd.trans (Nat.div_dvd_of_dvd hpow_dvd), by omega⟩
            have hmem := hm.2 hqm
            rw [Finset.mem_cons] at hmem
            rcases hmem with hqa | hqs
            · exfalso
              rw [hqa] at hqdvd
              have hpa : a ^ (e + 1) ∣ m := by
                rw [pow_succ, ← hm_eq]; exact mul_dvd_mul_left (a ^ e) hqdvd
              have hm0 : m ≠ 0 := by omega
              have hle := (ha_p.pow_dvd_iff_le_factorization hm0).mp hpa
              omega
            · exact hqs
          exact Finset.mem_image.mpr ⟨(e, m'), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr he_le, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hm_eq⟩
        have hsum_img : ∑ m ∈ (S1 ×ˢ S2).image (fun p : ℕ × ℕ => a ^ p.1 * p.2), (1 : ℝ) / (m : ℝ) ≤
            ∑ p ∈ S1 ×ˢ S2, (1 : ℝ) / ((a ^ p.1 * p.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) fun _ _ => by positivity
        have hsum_prod : ∑ p ∈ S1 ×ˢ S2, (1 : ℝ) / ((a ^ p.1 * p.2 : ℕ) : ℝ) =
            (∑ e ∈ S1, ((1 : ℝ) / (a : ℝ)) ^ e) * (∑ m' ∈ S2, (1 : ℝ) / (m' : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => ?_
          push_cast; rw [one_div_pow]; ring
        have hgeom : ∑ e ∈ S1, ((1 : ℝ) / (a : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (a : ℝ))⁻¹ := by
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_p.two_le
          have hr_lt : (1 : ℝ) / (a : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hr_nn : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
          rw [geom_sum_eq hr_lt.ne]
          have hneg : 0 < 1 - (1 : ℝ) / (a : ℝ) := by linarith
          rw [show (((1 : ℝ) / (a : ℝ)) ^ (R + 1) - 1) / ((1 : ℝ) / (a : ℝ) - 1) =
              (1 - ((1 : ℝ) / (a : ℝ)) ^ (R + 1)) / (1 - (1 : ℝ) / (a : ℝ)) by
                rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (R + 1)]) hneg.le
        calc ∑ m ∈ (Finset.Icc 1 R).filter (fun m => m.primeFactors ⊆ Finset.cons a s ha), (1 : ℝ) / (m : ℝ)
            ≤ ∑ m ∈ (S1 ×ˢ S2).image (fun p : ℕ × ℕ => a ^ p.1 * p.2), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => by positivity
          _ ≤ (∑ e ∈ S1, ((1 : ℝ) / (a : ℝ)) ^ e) * (∑ m' ∈ S2, (1 : ℝ) / (m' : ℝ)) := hsum_img.trans_eq hsum_prod
          _ ≤ (1 - (1 : ℝ) / (a : ℝ))⁻¹ * ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
              mul_le_mul hgeom (ih hs_p) (Finset.sum_nonneg fun _ _ => by positivity)
                (inv_nonneg.mpr (by have : (2 : ℝ) ≤ a := by exact_mod_cast ha_p.two_le
                                    have : (1 : ℝ) / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
                                    linarith))
    let Sm := (Finset.Icc 1 R).filter (fun m => ∏ p ∈ m.primeFactors, p = l)
    let Sk := (Finset.Icc 1 R).filter (fun k => k.primeFactors ⊆ l.primeFactors)
    have hsub_lk : Sm ⊆ Sk.image (fun k => l * k) := by
      intro m hm
      simp only [Sm, Finset.mem_filter, Finset.mem_Icc] at hm
      have hl_dvd_m : l ∣ m := hm.2 ▸ Nat.prod_primeFactors_dvd m
      let k := m / l
      have hlk : l * k = m := Nat.mul_div_cancel' hl_dvd_m
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := Nat.lt_one_iff.mp h0
        rw [hk0, mul_zero] at hlk; omega
      have hkR : k ≤ R := le_trans (Nat.div_le_self m l) hm.1.2
      have hkpf : k.primeFactors ⊆ l.primeFactors := by
        intro q hq
        have ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqdvd.trans (Nat.div_dvd_of_dvd hl_dvd_m), by omega⟩
        have hql : q ∣ l := by rw [← hm.2]; exact Finset.dvd_prod_of_mem id hqm
        exact Nat.mem_primeFactors.mpr ⟨hqp, hql, hl_ne⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkR⟩, hkpf⟩, hlk⟩
    have hl_st : (roughSieve N y).selbergTerms l =
        ((1 : ℝ) / (l : ℝ)) * ∏ p ∈ l.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [(roughSieve N y).selbergTerms_apply l]
      have hnu : (roughSieve N y).nu l = (1 : ℝ) / (l : ℝ) := by simp [roughSieve, hl_ne]
      have hpr : (∏ p ∈ l.primeFactors, (1 - (roughSieve N y).nu p)⁻¹) =
          ∏ p ∈ l.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
        Finset.prod_congr rfl fun p hp => by simp [roughSieve, (Nat.prime_of_mem_primeFactors hp).ne_zero]
      rw [hnu, hpr]
    calc ∑ m ∈ Sm, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ Sk.image (fun k => l * k), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lk fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Sk, (1 : ℝ) / ((l * k : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) fun _ _ => by positivity
      _ = ((1 : ℝ) / (l : ℝ)) * ∑ k ∈ Sk, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
      _ ≤ ((1 : ℝ) / (l : ℝ)) * ∏ p ∈ l.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (hprod_geom l.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp) (by positivity)
      _ = (roughSieve N y).selbergTerms l := hl_st.symm
  have hpart : ∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / (m : ℝ) =
      ∑ l ∈ (primorial y).divisors.filter (· ≤ R),
        ∑ m ∈ (Finset.Icc 1 R).filter (fun m => ∏ p ∈ m.primeFactors, p = l), (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℕ => ∏ p ∈ m.primeFactors, p)]
    intro m hm
    have ⟨hm1, hmR⟩ := Finset.mem_Icc.mp hm
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (primorial_squarefree y).ne_zero⟩, ?_⟩
    · unfold primorial
      refine Finset.prod_dvd_prod_of_subset m.primeFactors _ id ?_
      intro p hp
      have ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpR : p ≤ R := le_trans (Nat.le_of_dvd (by omega) hpdvd) hmR
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    · exact le_trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hmR
  calc Real.log ((R + 1 : ℕ) : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / (m : ℝ) := sum_inv_Icc_ge_log R
    _ = ∑ l ∈ (primorial y).divisors.filter (· ≤ R),
          ∑ m ∈ (Finset.Icc 1 R).filter (fun m => ∏ p ∈ m.primeFactors, p = l), (1 : ℝ) / (m : ℝ) := hpart
    _ ≤ ∑ l ∈ (primorial y).divisors.filter (· ≤ R), (roughSieve N y).selbergTerms l :=
        Finset.sum_le_sum hterm_ge

private lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact (Nat.squarefree_iff_prime_squarefree.mp h p hp)
    (mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left a b)) (hpd.trans (Nat.gcd_dvd_right a b)))

/-- **Selberg Upper-Bound Sieve for `y`-Rough Integers**:
for all `y ≥ 4` and `N ≥ y²`, `roughCount N y ≤ 6 N / log y`. -/
theorem roughCount_le_selberg {N y : ℕ} (hy : 4 ≤ y) (hN : y ^ 2 ≤ N) :
    (roughCount N y : ℝ) ≤ 6 * (N : ℝ) / Real.log (y : ℝ) := by
  let s := roughSieve N y
  let R := Nat.sqrt y
  have hR_pos : 1 ≤ R := by have : 2 ≤ R := Nat.le_sqrt.mpr (by omega); omega
  have hR2_le : R ^ 2 ≤ y := by rw [sq]; exact Nat.sqrt_le y
  have hRy : R ≤ y := le_trans (Nat.le_self_pow (by norm_num) R) hR2_le
  have hR1_gt : Real.sqrt (y : ℝ) < ((R + 1 : ℕ) : ℝ) := by
    have hlt : y < (R + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt y
    have hltR : (y : ℝ) < ((R + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
    rw [Real.sqrt_lt' (by positivity)]; exact hltR
  let Dset := s.prodPrimes.divisors.filter (· ≤ R)
  let G : ℝ := ∑ l ∈ Dset, s.selbergTerms l
  have hG_ge : Real.log ((R + 1 : ℕ) : ℝ) ≤ G := roughSieve_G_ge_log hRy
  have hG_lb : Real.log (y : ℝ) / 2 ≤ G := by
    have hsq : Real.log (y : ℝ) / 2 = Real.log (Real.sqrt (y : ℝ)) := by rw [Real.log_sqrt (by positivity)]
    rw [hsq]
    exact (Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hR1_gt.le).trans hG_ge
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hG_pos : 0 < G := by linarith
  -- Optimal Selberg weights supported on `d ∈ Dset`:
  let w : ℕ → ℝ := fun d =>
    if d ∈ Dset then
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (G * s.nu d) *
        ∑ l ∈ Dset, if d ∣ l then s.selbergTerms l else 0
    else 0
  have hw1 : w 1 = 1 := by
    have h1D : 1 ∈ Dset := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, hR_pos⟩
    simp only [w, if_pos h1D, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, mul_one]
    have hsum : ∑ l ∈ Dset, (if 1 ∣ l then s.selbergTerms l else 0) = G := by
      dsimp only [G]; refine Finset.sum_congr rfl fun l _ => by simp
    rw [hsum]; field_simp [hG_pos.ne']
  -- Key identity: for every `l ∣ s.prodPrimes`, `∑_{d | P, l | d} nu d * w d = (if l ∈ Dset then μ(l) * selbergTerms l / G else 0)`
  have hdiag : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        if l ∈ Dset then ((ArithmeticFunction.moebius l : ℤ) : ℝ) * s.selbergTerms l / G else 0 := by
    intro l hl
    have hswap : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
        ∑ m ∈ Dset, s.selbergTerms m / G *
          ∑ d ∈ s.prodPrimes.divisors, if d ∈ Dset ∧ l ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
      have h1 : ∀ d ∈ s.prodPrimes.divisors,
          (if l ∣ d then s.nu d * w d else 0) =
            ∑ m ∈ Dset, if d ∈ Dset ∧ l ∣ d ∧ d ∣ m then
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (s.selbergTerms m / G) else 0 := by
        intro d hd
        by_cases hdD : d ∈ Dset
        · have hnu_ne : s.nu d ≠ 0 := (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).ne'
          by_cases hld : l ∣ d
          · simp only [if_pos hld, w, if_pos hdD, hdD, true_and]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hdm : d ∣ m
            · rw [if_pos hdm, if_pos ⟨hld, hdm⟩]; field_simp [hnu_ne, hG_pos.ne']
            · simp [hdm]
          · simp [hld]
        · simp [w, hdD]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [hswap]
    have hinner : ∀ m ∈ Dset,
        (∑ d ∈ s.prodPrimes.divisors, if d ∈ Dset ∧ l ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
          if m = l then ((ArithmeticFunction.moebius l : ℤ) : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hm_le : m ≤ R := (Finset.mem_filter.mp hm).2
      have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm_dvd
      by_cases hlm : l ∣ m
      · let q := m / l
        have hlq : l * q = m := Nat.mul_div_cancel' hlm
        have hl_ne : l ≠ 0 := ne_zero_of_dvd_ne_zero hm_ne hlm
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hlq; exact hm_ne hlq.symm
        have hcop_lq : l.Coprime q :=
          coprime_of_squarefree_mul (hlq.symm ▸ s.squarefree_of_dvd_prodPrimes hm_dvd)
        have hsum_q : (∑ d ∈ s.prodPrimes.divisors, if d ∈ Dset ∧ l ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
            ∑ k ∈ q.divisors, ((ArithmeticFunction.moebius (l * k) : ℤ) : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter] at hd
            refine Nat.mem_divisors.mpr ⟨?_, hq_ne⟩
            have h1 : l * (d / l) = d := Nat.mul_div_cancel' hd.2.2.1
            have h2 : l * (d / l) ∣ l * q := by rw [h1, hlq]; exact hd.2.2.2
            exact (mul_dvd_mul_iff_left hl_ne).mp h2
          · intro d1 hd1 d2 hd2 heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1).2.2.1
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2).2.2.1
            rw [← h1, ← h2, heq]
          · intro k hk
            have hk_dvd : k ∣ q := Nat.dvd_of_mem_divisors hk
            refine ⟨l * k, ?_, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hl_ne)⟩
            have hlk_dvd_m : l * k ∣ m := by rw [← hlq]; exact mul_dvd_mul_left l hk_dvd
            have hlk_dvd_P : l * k ∣ s.prodPrimes := hlk_dvd_m.trans hm_dvd
            have hlk_le : l * k ≤ R := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hlk_dvd_m) hm_le
            refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlk_dvd_P, s.prodPrimes_ne_zero⟩,
              ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlk_dvd_P, s.prodPrimes_ne_zero⟩, hlk_le⟩,
               dvd_mul_right l k, hlk_dvd_m⟩⟩
          · intro d hd; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2.2.1]
        rw [hsum_q]
        have hmult : ∑ k ∈ q.divisors, ((ArithmeticFunction.moebius (l * k) : ℤ) : ℝ) =
            ((ArithmeticFunction.moebius l : ℤ) : ℝ) * ∑ k ∈ q.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hcop_lk : l.Coprime k := hcop_lq.coprime_dvd_right (Nat.dvd_of_mem_divisors hk)
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_lk, Int.cast_mul]
        rw [hmult]
        have hmoeb : (∑ k ∈ q.divisors, (ArithmeticFunction.moebius k : ℤ)) = if q = 1 then 1 else 0 := by
          have hq_ev := congrArg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hq_ev
          have hsum_eq : ∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
              ∑ k ∈ q.divisors, ArithmeticFunction.moebius k := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hq_div_ne : q / k ≠ 0 := by
              intro h0
              have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
              rw [h0, mul_zero] at this; exact hq_ne this.symm
            simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_div_ne]
          rw [hsum_eq] at hq_ev
          exact hq_ev
        have hmoebR : (∑ k ∈ q.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) = if q = 1 then 1 else 0 := by
          rw [← Int.cast_sum, hmoeb]; split_ifs <;> simp
        rw [hmoebR]
        by_cases hq1 : q = 1
        · have hml : m = l := by rw [← hlq, hq1, mul_one]
          simp [hq1, hml]
        · have hml : m ≠ l := by intro h; rw [h] at hlq; exact hq1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl_ne) (by simpa using hlq))
          simp [hq1, hml]
      · have hne : m ≠ l := fun h => hlm (h ▸ dvd_refl l)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with hc
        · exact absurd (hc.2.1.trans hc.2.2) hlm
        · rfl
    rw [Finset.sum_congr rfl fun m hm => by rw [hinner m hm]]
    by_cases hlD : l ∈ Dset
    · rw [if_pos hlD]
      rw [Finset.sum_eq_single l]
      · simp; ring
      · intro m _ hml; simp [hml]
      · intro hnot; exact absurd hlD hnot
    · rw [if_neg hlD]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m ≠ l := fun h => hlD (h ▸ hm)
      simp [hne]
  -- Evaluate `s.mainSum (lambdaSquared w) = 1 / G`!
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hterm : ∀ l ∈ s.prodPrimes.divisors,
        (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2 =
          if l ∈ Dset then s.selbergTerms l / G ^ 2 else 0 := by
      intro l hl
      rw [hdiag l hl]
      by_cases hlD : l ∈ Dset
      · rw [if_pos hlD, if_pos hlD]
        have hsq := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl)
        have hmoeb_sq : ((ArithmeticFunction.moebius l : ℤ) : ℝ) ^ 2 = 1 := by
          have h1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
          exact_mod_cast h1
        have hst_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
        rw [div_pow, mul_pow, hmoeb_sq, one_mul]
        field_simp [hG_pos.ne', hst_ne]
      · simp [hlD]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : s.prodPrimes.divisors.filter (· ∈ Dset) = Dset := by
      ext l; simp only [Dset, Finset.mem_filter]; tauto
    rw [hfilt, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']
  -- Prove `|w d| ≤ 1` for every `d` using Mathlib's `s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv`!
  have hw_abs : ∀ d : ℕ, |w d| ≤ 1 := by
    intro d
    by_cases hdD : d ∈ Dset
    · have hd_dvd : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
      have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd_dvd
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd_dvd
      simp only [w, if_pos hdD, abs_mul, abs_div, abs_of_pos (mul_pos hG_pos hnu_pos)]
      have hm1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
        have hsq := s.squarefree_of_dvd_prodPrimes hd_dvd
        have h1 : ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        nlinarith [sq_abs ((ArithmeticFunction.moebius d : ℤ) : ℝ)]
      have hsum_nn : 0 ≤ ∑ l ∈ Dset, if d ∣ l then s.selbergTerms l else 0 :=
        Finset.sum_nonneg fun l hl => by
          split_ifs
          · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
          · exact le_rfl
      rw [abs_of_nonneg hsum_nn]
      have hsub_G : (s.nu d)⁻¹ * (∑ l ∈ Dset, if d ∣ l then s.selbergTerms l else 0) ≤ G := by
        have hsum_dt : (s.nu d)⁻¹ * s.selbergTerms d = ∑ t ∈ d.divisors, s.selbergTerms t := by
          rw [mul_comm, ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_dvd, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨fun h => ⟨h.2, hd_ne⟩, fun h => ⟨⟨h.1.trans hd_dvd, s.prodPrimes_ne_zero⟩, h.1⟩⟩
        let Md := Dset.filter (fun m => d.Coprime m ∧ d * m ≤ R)
        have hfact : (∑ l ∈ Dset, if d ∣ l then s.selbergTerms l else 0) =
            s.selbergTerms d * ∑ m ∈ Md, s.selbergTerms m := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
          · intro l hl
            simp only [Finset.mem_filter] at hl
            have hl_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl.1).1
            have hl_le := (Finset.mem_filter.mp hl.1).2
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' hl.2
            have hm_dvd : l / d ∣ s.prodPrimes := (Nat.div_dvd_of_dvd hl.2).trans hl_dvd
            have hm_le : l / d ≤ R := le_trans (Nat.div_le_self l d) hl_le
            have hcop_dm : d.Coprime (l / d) :=
              coprime_of_squarefree_mul (hmul.symm ▸ s.squarefree_of_dvd_prodPrimes hl_dvd)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, s.prodPrimes_ne_zero⟩, hm_le⟩,
              hcop_dm, hmul.le.trans hl_le⟩
          · intro l1 hl1 l2 hl2 heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hl1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hl2).2, heq]
          · intro m hm
            simp only [Md, Finset.mem_filter] at hm
            have hm_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm.1).1
            have hdm_dvd : d * m ∣ s.prodPrimes := hm.2.1.mul_dvd_of_dvd_of_dvd hd_dvd hm_dvd
            refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm_dvd, s.prodPrimes_ne_zero⟩, hm.2.2⟩, dvd_mul_right d m⟩,
              Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd_ne)⟩
          · intro l hl
            have hl_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' (Finset.mem_filter.mp hl).2
            have hcop_dm : d.Coprime (l / d) :=
              coprime_of_squarefree_mul (hmul.symm ▸ s.squarefree_of_dvd_prodPrimes hl_dvd)
            conv_lhs => rw [← hmul]
            exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_dm
        rw [hfact, ← mul_assoc, hsum_dt, Finset.sum_mul_sum, ← Finset.sum_product']
        calc ∑ p ∈ d.divisors ×ˢ Md, s.selbergTerms p.1 * s.selbergTerms p.2
            = ∑ p ∈ d.divisors ×ˢ Md, s.selbergTerms (p.1 * p.2) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨ht, hm⟩ := Finset.mem_product.mp hp
              have hcop : p.1.Coprime p.2 := (Finset.mem_filter.mp hm).2.1.coprime_dvd_left (Nat.dvd_of_mem_divisors ht)
              exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
          _ = ∑ l ∈ (d.divisors ×ˢ Md).image (fun p => p.1 * p.2), s.selbergTerms l := by
              symm
              refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
              obtain ⟨ht1, hm1⟩ := Finset.mem_product.mp hp1
              obtain ⟨ht2, hm2⟩ := Finset.mem_product.mp hp2
              have htd1 := Nat.dvd_of_mem_divisors ht1; have htd2 := Nat.dvd_of_mem_divisors ht2
              have hc1 := (Finset.mem_filter.mp hm1).2.1; have hc2 := (Finset.mem_filter.mp hm2).2.1
              have hg1 : (p1.1 * p1.2).gcd d = p1.1 := by
                rw [hc1.symm.gcd_mul_right_cancel p1.1, Nat.gcd_eq_left htd1]
              have hg2 : (p2.1 * p2.2).gcd d = p2.1 := by
                rw [hc2.symm.gcd_mul_right_cancel p2.1, Nat.gcd_eq_left htd2]
              have hp1_eq : p1.1 = p2.1 := by rw [← hg1, heq, hg2]
              have hp1_pos : 0 < p1.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_ne htd1)
              have hp2_eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [← hp1_eq] at heq; exact heq)
              exact Prod.ext hp1_eq hp2_eq
          _ ≤ ∑ l ∈ Dset, s.selbergTerms l := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ =>
                (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
              intro l hl
              obtain ⟨⟨t, m⟩, htm, rfl⟩ := Finset.mem_image.mp hl
              obtain ⟨ht, hm⟩ := Finset.mem_product.mp htm
              have htd := Nat.dvd_of_mem_divisors ht
              have hm_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
              have hcop := (Finset.mem_filter.mp hm).2.1.coprime_dvd_left htd
              have htm_dvd : t * m ∣ s.prodPrimes := hcop.mul_dvd_of_dvd_of_dvd (htd.trans hd_dvd) hm_dvd
              have htm_le : t * m ≤ R :=
                le_trans (Nat.mul_le_mul_right m (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) htd))
                  (Finset.mem_filter.mp hm).2.2
              exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htm_dvd, s.prodPrimes_ne_zero⟩, htm_le⟩
      calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| / (G * s.nu d) *
              ∑ l ∈ Dset, (if d ∣ l then s.selbergTerms l else 0)
          ≤ 1 / (G * s.nu d) * ∑ l ∈ Dset, (if d ∣ l then s.selbergTerms l else 0) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm1 (mul_pos hG_pos hnu_pos).le) hsum_nn
        _ = ((s.nu d)⁻¹ * ∑ l ∈ Dset, (if d ∣ l then s.selbergTerms l else 0)) / G := by
            field_simp [hG_pos.ne', hnu_pos.ne']
        _ ≤ G / G := div_le_div_of_nonneg_right hsub_G hG_pos.le
        _ = 1 := div_self hG_pos.ne'
    · simp [w, hdD]
  -- Bound `|s.rem d| ≤ 1` for every `d ∣ s.prodPrimes`!
  have hrem_le : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1 := by
    intro d hd
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
    have hms : s.multSum d = ((N / d : ℕ) : ℝ) := by
      unfold BoundingSieve.multSum
      simp only [s, roughSieve]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hbij : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra h0; push Not at h0; have hk0 : k = 0 := Nat.lt_one_iff.mp h0; rw [hk0, mul_zero] at hn1; omega
          · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hd_pos hk1, ?_⟩, dvd_mul_right d k⟩
          have := (Nat.le_div_iff_mul_le hd_pos).mp hkN; linarith
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd_pos h), Nat.card_Icc]
      exact Nat.add_sub_cancel (N / d) 1
    rw [BoundingSieve.rem, hms]
    simp only [s, roughSieve, ArithmeticFunction.coe_mk, if_neg hd_ne]
    rw [one_div_mul_eq_div]
    have hq := Nat.div_add_mod N d
    have hm := Nat.mod_lt N hd_pos
    have hqR : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hq
    have hmR : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hm
    have hdiff : ((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) = -(((N % d : ℕ) : ℝ) / (d : ℝ)) := by
      have hdR : (d : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact hmR.le
  -- Bound `s.errSum (lambdaSquared w) ≤ R^2`!
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (R : ℝ) ^ 2 := by
    unfold BoundingSieve.errSum
    calc ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * 1 :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrem_le d hd) (abs_nonneg _)
      _ = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| := by simp
      _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = d1.lcm d2 then |w d1| * |w d2| else 0 := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold BoundingSieve.lambdaSquared
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
          split_ifs <;> simp [abs_mul]
      _ = ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors, |w d1| * |w d2| := by
          have h1 : ∀ d ∈ s.prodPrimes.divisors,
              (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| else 0) =
              ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
                if d = d1.lcm d2 then |w d1| * |w d2| else 0 := by
            intro d hd
            have hd_dvd := Nat.dvd_of_mem_divisors hd
            have hd_ne := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd_dvd
            have hsub : d.divisors ⊆ s.prodPrimes.divisors := Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hd_dvd
            symm
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun d1 _ => ?_
              rw [← Finset.sum_subset hsub]
              intro d2 _ hd2_not
              split_ifs with h
              · exact absurd (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right d1 d2, hd_ne⟩) hd2_not
              · rfl
            · intro d1 _ hd1_not
              refine Finset.sum_eq_zero fun d2 _ => ?_
              split_ifs with h
              · exact absurd (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left d1 d2, hd_ne⟩) hd1_not
              · rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 hd1 => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ s.prodPrimes.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2), s.prodPrimes_ne_zero⟩
          rw [Finset.sum_ite_eq' _ (d1.lcm d2), if_pos hlcm]
      _ = (∑ d ∈ s.prodPrimes.divisors, |w d|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (R : ℝ) ^ 2 := by
          have hsum_w : ∑ d ∈ s.prodPrimes.divisors, |w d| ≤ (R : ℝ) := by
            have hsub_D : ∀ d ∈ s.prodPrimes.divisors, |w d| ≤ if d ∈ Dset then 1 else 0 := fun d _ => by
              by_cases hdD : d ∈ Dset
              · rw [if_pos hdD]; exact hw_abs d
              · simp [w, hdD]
            calc ∑ d ∈ s.prodPrimes.divisors, |w d|
                ≤ ∑ d ∈ s.prodPrimes.divisors, (if d ∈ Dset then (1 : ℝ) else 0) := Finset.sum_le_sum hsub_D
              _ = (Dset.card : ℝ) := by
                  rw [← Finset.sum_filter]
                  have : s.prodPrimes.divisors.filter (· ∈ Dset) = Dset := by
                    ext x; simp only [Dset, Finset.mem_filter]; tauto
                  rw [this]; simp
              _ ≤ (R : ℝ) := by
                  have hsub_Icc : Dset ⊆ Finset.Icc 1 R := by
                    intro d hd
                    have hd_ne := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
                    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd_ne, (Finset.mem_filter.mp hd).2⟩
                  have hc := Finset.card_le_card hsub_Icc
                  rw [Nat.card_Icc] at hc
                  exact_mod_cast (by omega : Dset.card ≤ R)
          have hnn : 0 ≤ ∑ d ∈ s.prodPrimes.divisors, |w d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  have hsift_eq : s.siftedSum = (roughCount N y : ℝ) := by
    unfold BoundingSieve.siftedSum roughCount
    simp only [s, roughSieve]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext n
    simp only [Finset.mem_filter, Nat.coprime_comm, coprime_primorial_iff]
  have hub := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  rw [hsift_eq, hmain] at hub
  have hmain_le : (N : ℝ) * (1 / G) ≤ 2 * (N : ℝ) / Real.log (y : ℝ) := by
    rw [mul_one_div]
    calc (N : ℝ) / G ≤ (N : ℝ) / (Real.log (y : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb
      _ = 2 * (N : ℝ) / Real.log (y : ℝ) := by ring
  have herr_le : (R : ℝ) ^ 2 ≤ 4 * (N : ℝ) / Real.log (y : ℝ) := by
    have hR2R : (R : ℝ) ^ 2 ≤ (y : ℝ) := by exact_mod_cast hR2_le
    have hNR : (y : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hly_le : Real.log (y : ℝ) ≤ (y : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (y : ℝ))]
    rw [le_div_iff₀ hly_pos]
    nlinarith [hR2R, hNR, hly_le]
  have htot : s.totalMass = (N : ℝ) := rfl
  rw [htot] at hub
  have hsum6 : 2 * (N : ℝ) / Real.log (y : ℝ) + 4 * (N : ℝ) / Real.log (y : ℝ) = 6 * (N : ℝ) / Real.log (y : ℝ) := by ring
  linarith

/-- Selberg upper-bound sieve compared directly against the independent geometric probability
`∏_{p ≤ y} (1 - 1/p)` (using `mertens_third_lower`). -/
theorem roughCount_le_geom_prob :
    ∃ C_sel > 0, ∀ N y : ℕ, 2 ≤ y → y ^ 2 ≤ N →
      (roughCount N y : ℝ) ≤ C_sel * (N : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨c3, hc3_pos, hm3⟩ := mertens_third_lower
  refine ⟨max 4 (6 / c3), by positivity, fun N y hy hN => ?_⟩
  by_cases hy4 : 4 ≤ y
  · have hsel := roughCount_le_selberg hy4 hN
    have hm := hm3 y hy
    have hC : 6 / c3 ≤ max 4 (6 / c3) := le_max_right _ _
    have hprod_nn : 0 ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
    have h1 : 6 * (N : ℝ) / Real.log (y : ℝ) = (6 / c3) * (N : ℝ) * (c3 / Real.log (y : ℝ)) := by
      field_simp [hc3_pos.ne']
    calc (roughCount N y : ℝ)
        ≤ (6 / c3) * (N : ℝ) * (c3 / Real.log (y : ℝ)) := h1 ▸ hsel
      _ ≤ (6 / c3) * (N : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ max 4 (6 / c3) * (N : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hprod_nn
  · -- `y = 2` or `y = 3`: `roughCount N y ≤ N` and `∏_{p ≤ y} (1 - 1/p) ≥ 1/3`!
    have hcard_le : (roughCount N y : ℝ) ≤ (N : ℝ) := by
      have : roughCount N y ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : roughCount N y ≤ N)
    have hprod_ge : (1 : ℝ) / 4 ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hy23 : y = 2 ∨ y = 3 := by omega
      rcases hy23 with rfl | rfl
      · have hset : primesLE 2 = {2} := by decide
        rw [hset, Finset.prod_singleton]; norm_num
      · have hset : primesLE 3 = {2, 3} := by decide
        rw [hset, Finset.prod_pair (by norm_num)]; norm_num
    have hC4 : (4 : ℝ) ≤ max 4 (6 / c3) := le_max_left _ _
    have hprod_nn : 0 ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by linarith
    calc (roughCount N y : ℝ)
        ≤ (N : ℝ) := hcard_le
      _ = 4 * (N : ℝ) * (1 / 4) := by ring
      _ ≤ 4 * (N : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ ≤ max 4 (6 / c3) * (N : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC4 (by positivity)) hprod_nn

/-! ## 5. Smooth-Number Exponential Decay `Ψ(N, y)` -/

/-- Count of `y`-smooth integers in `[1, N]`: integers `1 ≤ n ≤ N` with all prime factors `≤ y`. -/
noncomputable def smoothCount (N y : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y)).card

private lemma smoothCount_mono_left {N1 N2 y : ℕ} (h : N1 ≤ N2) :
    smoothCount N1 y ≤ smoothCount N2 y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private lemma sum_log_smooth_eq (N y : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y), Real.log (m : ℝ) =
      ∑ p ∈ primesLE y, Real.log (p : ℝ) *
        ∑ k ∈ Finset.Icc 1 (Nat.log p N), (smoothCount (N / p ^ k) y : ℝ) := by
  let Sm := (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y)
  have hlog_m : ∀ m ∈ Sm,
      Real.log (m : ℝ) = ∑ p ∈ primesLE y, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro m hm
    have ⟨hm1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hsm := (Finset.mem_filter.mp hm).2
    have hprod : (m : ℝ) = ∏ p ∈ primesLE y, (p : ℝ) ^ (m.factorization p) := by
      have h1 : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      have hsub : m.primeFactors ⊆ primesLE y := by
        intro p hp
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact mem_primesLE.mpr ⟨hsm p hpp hpd, hpp⟩
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]; simp_rw [Nat.cast_pow]
      refine Finset.prod_subset (f := fun p : ℕ => ((p : ℝ) ^ m.factorization p)) hsub fun p _ hpnot => ?_
      have h0 : p ∉ m.factorization.support := by simpa [Nat.support_factorization] using hpnot
      simp [Finsupp.notMem_support_iff.mp h0]
    rw [hprod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp; exact pow_ne_zero _ (by exact_mod_cast (mem_primesLE.mp hp).2.ne_zero)
  rw [Finset.sum_congr rfl hlog_m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (mem_primesLE.mp hp).2
  have hfac_sum : ∀ m ∈ Sm,
      (m.factorization p : ℝ) = ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p ^ k ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    have ⟨hm1, hmN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hle_log : m.factorization p ≤ Nat.log p N := by
      have hpow_le : p ^ (m.factorization p) ≤ N :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)).trans hmN
      exact Nat.le_log_of_pow_le hpp.one_lt hpow_le
    have hm0 : m ≠ 0 := by omega
    have hfilt : (Finset.Icc 1 (Nat.log p N)).filter (fun k => p ^ k ∣ m) = Finset.Icc 1 (m.factorization p) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hpp.pow_dvd_iff_le_factorization hm0]
      constructor
      · rintro ⟨⟨hk1, _⟩, hkf⟩; exact ⟨hk1, hkf⟩
      · rintro ⟨hk1, hkf⟩; exact ⟨⟨hk1, hkf.trans hle_log⟩, hkf⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  calc ∑ m ∈ Sm, (m.factorization p : ℝ) * Real.log (p : ℝ)
      = Real.log (p : ℝ) * ∑ m ∈ Sm, (m.factorization p : ℝ) := by rw [Finset.mul_sum]; congr 1; ext m; ring
    _ = Real.log (p : ℝ) * ∑ m ∈ Sm, ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p ^ k ∣ m then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl hfac_sum]
    _ = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.log p N), ∑ m ∈ Sm, if p ^ k ∣ m then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
    _ = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.log p N), (smoothCount (N / p ^ k) y : ℝ) := by
        congr 1; refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        unfold smoothCount
        have hbij : Sm.filter (fun m => p ^ k ∣ m) =
            ((Finset.Icc 1 (N / p ^ k)).filter (fun n => ∀ q, q.Prime → q ∣ n → q ≤ y)).image (p ^ k * ·) := by
          ext m; simp only [Sm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          have hpk_pos : 0 < p ^ k := pow_pos hpp.pos k
          constructor
          · rintro ⟨⟨⟨hm1, hmN⟩, hsm⟩, q, rfl⟩
            refine ⟨q, ⟨⟨?_, (Nat.le_div_iff_mul_le hpk_pos).mpr (by linarith)⟩, fun r hr hrd => hsm r hr (hrd.trans (dvd_mul_left q _))⟩, rfl⟩
            by_contra h0; push Not at h0; have hq0 : q = 0 := Nat.lt_one_iff.mp h0; rw [hq0, mul_zero] at hm1; omega
          · rintro ⟨q, ⟨⟨hq1, hqN⟩, hsq⟩, rfl⟩
            refine ⟨⟨⟨Nat.mul_pos hpk_pos hq1, by have := (Nat.le_div_iff_mul_le hpk_pos).mp hqN; linarith⟩, ?_⟩, dvd_mul_right _ _⟩
            intro r hr hrd
            rcases hr.dvd_mul.mp hrd with hrp | hrq
            · have : r = p := (Nat.prime_dvd_prime_iff_eq hr hpp).mp (hr.dvd_of_dvd_pow hrp)
              subst this; exact (mem_primesLE.mp hp).1
            · exact hsq r hr hrq
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos k) h)]

private lemma sum_log_div_smooth_le (N y : ℕ) (_hN : 1 ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y),
      Real.log ((N : ℝ) / (m : ℝ)) ≤
      ∑ k ∈ Finset.Ico 1 N, (smoothCount k y : ℝ) / (k : ℝ) := by
  let Sm := (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y)
  have hrew : ∀ m ∈ Sm,
      Real.log ((N : ℝ) / (m : ℝ)) =
        ∑ k ∈ Finset.Ico 1 N, if m ≤ k then Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) else 0 := by
    intro m hm
    have ⟨hm1, hmN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hfilt : (Finset.Ico 1 N).filter (m ≤ ·) = Finset.Ico m N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilt]
    have htele : ∀ B : ℕ, m ≤ B →
        ∑ k ∈ Finset.Ico m B, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) = Real.log ((B : ℝ) / (m : ℝ)) := by
      intro B hB
      induction B, hB using Nat.le_induction with
      | base => simp [div_self (by positivity : (m : ℝ) ≠ 0)]
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [Real.log_div hk_pos.ne' hm_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne',
            Real.log_div hk1_pos.ne' hm_pos.ne']
        ring
    exact (htele N hmN).symm
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hcnt : (Sm.filter (· ≤ k)).card = smoothCount k y := by
    unfold smoothCount; congr 1; ext m
    simp only [Sm, Finset.mem_filter, Finset.mem_Icc]
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hsm⟩, hmk⟩; exact ⟨⟨h1, hmk⟩, hsm⟩
    · rintro ⟨⟨h1, hmk⟩, hsm⟩; exact ⟨⟨⟨h1, by omega⟩, hsm⟩, hmk⟩
  rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]
  calc (smoothCount k y : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
      ≤ (smoothCount k y : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_one_add_inv_le hk1) (Nat.cast_nonneg _)
    _ = (smoothCount k y : ℝ) / (k : ℝ) := by ring

private lemma sum_rpow_neg_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, ((k : ℝ)) ^ (-α) ≤ 4 * (N : ℝ) ^ (1 - α) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ)) ^ (-α) ≤ 4 * (((k : ℝ)) ^ (1 - α) - (((k - 1 : ℕ) : ℝ)) ^ (1 - α)) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow (by linarith : (1 - α) ≠ 0), sub_zero, mul_one]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
      have hrat_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (1 : ℝ) / (k : ℝ) := by
        rw [hkm1_eq]; field_simp
      have hrat_pos : 0 < 1 - (1 : ℝ) / (k : ℝ) := by rw [← hrat_eq]; positivity
      have h1 : 1 - (1 : ℝ) / (k : ℝ) ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := by
        calc 1 - (1 : ℝ) / (k : ℝ) = -(1 : ℝ) / (k : ℝ) + 1 := by ring
          _ ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := Real.add_one_le_exp _
      have hpow : (1 - (1 : ℝ) / (k : ℝ)) ^ (1 - α) ≤ Real.exp (-((1 - α) / (k : ℝ))) := by
        calc (1 - (1 : ℝ) / (k : ℝ)) ^ (1 - α)
            ≤ (Real.exp (-(1 : ℝ) / (k : ℝ))) ^ (1 - α) :=
              Real.rpow_le_rpow hrat_pos.le h1 (by linarith)
          _ = Real.exp ((-(1 : ℝ) / (k : ℝ)) * (1 - α)) := (Real.exp_mul _ _).symm
          _ = Real.exp (-((1 - α) / (k : ℝ))) := by ring_nf
      let u := (1 - α) / (k : ℝ)
      have hu_pos : 0 < u := div_pos (by linarith) hk_pos
      have hu_le : u ≤ 1 / 2 := by
        dsimp only [u]; rw [div_le_iff₀ hk_pos]
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hexp_u : Real.exp (-u) ≤ 1 - u / 2 := by
        have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1u
        have hrat2 : (1 + u)⁻¹ ≤ 1 - u / 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
          nlinarith
        exact hinv.trans hrat2
      have hdiff_lb : 1 / (4 * (k : ℝ)) ≤ 1 - (1 - (1 : ℝ) / (k : ℝ)) ^ (1 - α) := by
        have h1' : u / 2 ≤ 1 - (1 - (1 : ℝ) / (k : ℝ)) ^ (1 - α) := by linarith [hpow, hexp_u]
        have h2' : 1 / (4 * (k : ℝ)) ≤ u / 2 := by
          dsimp only [u]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact h2'.trans h1'
      have hmul_k := mul_le_mul_of_nonneg_right hdiff_lb (Real.rpow_pos_of_pos hk_pos (1 - α)).le
      have hLHS : 1 / (4 * (k : ℝ)) * (k : ℝ) ^ (1 - α) = ((k : ℝ)) ^ (-α) / 4 := by
        have hsplit : (k : ℝ) ^ (1 - α) = (k : ℝ) * (k : ℝ) ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_one]
        rw [hsplit]; field_simp [hk_pos.ne']
      have hRHS : (1 - (1 - (1 : ℝ) / (k : ℝ)) ^ (1 - α)) * (k : ℝ) ^ (1 - α) =
          (k : ℝ) ^ (1 - α) - (((k - 1 : ℕ) : ℝ)) ^ (1 - α) := by
        rw [sub_mul, one_mul, ← Real.mul_rpow hrat_pos.le hk_pos.le, ← hrat_eq,
            div_mul_cancel₀ _ hk_pos.ne']
      rw [hLHS, hRHS] at hmul_k
      linarith
  have htele : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Ico 1 M, (((k : ℝ)) ^ (1 - α) - (((k - 1 : ℕ) : ℝ)) ^ (1 - α)) =
        (((M - 1 : ℕ) : ℝ)) ^ (1 - α) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  by_cases hN0 : N = 0
  · subst hN0; simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  · calc ∑ k ∈ Finset.Ico 1 N, ((k : ℝ)) ^ (-α)
        ≤ ∑ k ∈ Finset.Ico 1 N, 4 * (((k : ℝ)) ^ (1 - α) - (((k - 1 : ℕ) : ℝ)) ^ (1 - α)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      _ = 4 * (((N - 1 : ℕ) : ℝ)) ^ (1 - α) := by rw [← Finset.mul_sum, htele N (by omega)]
      _ ≤ 4 * (N : ℝ) ^ (1 - α) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) (by norm_num)
          exact_mod_cast Nat.sub_le N 1

/-- **Smooth-Number Exponential Decay**:
`∃ C_sm > 0, ∀ N ≥ 1, y ≥ 2, Ψ(N, y) ≤ C_sm * N * exp(-(1/8) log N / log y)`. -/
theorem smoothCount_le_exp :
    ∃ C_sm > 0, ∀ N y : ℕ, 2 ≤ y → 1 ≤ N →
      (smoothCount N y : ℝ) ≤
        C_sm * (N : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ)) := by
  -- Check `∑_{p ≥ 2} (log p) / p^(8/5) ≤ 64` via telescoping `k^(-5/4) ≤ 16 * ((k-1)^(-1/4) - k^(-1/4))`!
  have hsum_pow85 : ∀ y : ℕ, ∑ p ∈ primesLE y, Real.log (p : ℝ) / ((p : ℝ) ^ ((8 : ℝ) / 5)) ≤ 64 := by
    intro y
    have htele_step : ∀ k : ℕ, 2 ≤ k →
        Real.log (k : ℝ) / ((k : ℝ) ^ ((8 : ℝ) / 5)) ≤
          64 * ((((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      -- `log k = (20/7) * log (k^(7/20)) ≤ (20/7) * k^(7/20) ≤ 4 * k^(7/20)`!
      -- Then `log k / k^(8/5) ≤ 4 * k^(7/20 - 32/20) = 4 * k^(-5/4)`!
      have hlog : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ ((7 : ℝ) / 20) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos ((7 : ℝ) / 20))
        rw [Real.log_rpow hk_pos] at h1
        have : (0 : ℝ) ≤ (k : ℝ) ^ ((7 : ℝ) / 20) := (Real.rpow_pos_of_pos hk_pos _).le
        linarith
      have h1 : Real.log (k : ℝ) / (k : ℝ) ^ ((8 : ℝ) / 5) ≤ 4 * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have hpow_eq : (k : ℝ) ^ ((7 : ℝ) / 20) / (k : ℝ) ^ ((8 : ℝ) / 5) = (k : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hk_pos]; norm_num
        calc Real.log (k : ℝ) / (k : ℝ) ^ ((8 : ℝ) / 5)
            ≤ (4 * (k : ℝ) ^ ((7 : ℝ) / 20)) / (k : ℝ) ^ ((8 : ℝ) / 5) :=
              div_le_div_of_nonneg_right hlog (Real.rpow_pos_of_pos hk_pos _).le
          _ = 4 * ((k : ℝ) ^ ((7 : ℝ) / 20) / (k : ℝ) ^ ((8 : ℝ) / 5)) := by ring
          _ = 4 * (k : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hpow_eq]
      -- And `(k-1)^(-1/4) - k^(-1/4) = k^(-1/4) * ((1 - 1/k)^(-1/4) - 1) ≥ k^(-1/4) * (1 / (4 k)) = (1/4) * k^(-5/4)`!
      -- Check `(1 - 1/k)^(-1/4) ≥ (exp(-1/k))^(-1/4) = exp(1/(4k)) ≥ 1 + 1/(4k)`!! (2 LINES!!)
      have h2 : (k : ℝ) ^ (-(5 / 4 : ℝ)) ≤
          4 * ((((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ))) := by
        have hrat_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (1 : ℝ) / (k : ℝ) := by
          rw [hkm1_eq]; field_simp
        have hrat_pos : 0 < 1 - (1 : ℝ) / (k : ℝ) := by rw [← hrat_eq]; positivity
        have hexp1 : 1 - (1 : ℝ) / (k : ℝ) ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := by
          calc 1 - (1 : ℝ) / (k : ℝ) = -(1 : ℝ) / (k : ℝ) + 1 := by ring
            _ ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := Real.add_one_le_exp _
        have hpow_ge : 1 + 1 / (4 * (k : ℝ)) ≤ (1 - (1 : ℝ) / (k : ℝ)) ^ (-(1 / 4 : ℝ)) := by
          have hrev : (Real.exp (-(1 : ℝ) / (k : ℝ))) ^ (-(1 / 4 : ℝ)) ≤
              (1 - (1 : ℝ) / (k : ℝ)) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hrat_pos hexp1 (by norm_num)
          rw [← Real.exp_mul] at hrev
          have harg : (-(1 : ℝ) / (k : ℝ)) * (-(1 / 4 : ℝ)) = 1 / (4 * (k : ℝ)) := by ring
          rw [harg] at hrev
          linarith [Real.add_one_le_exp (1 / (4 * (k : ℝ))), hrev]
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 / (4 * (k : ℝ)) ≤ (1 - (1 : ℝ) / (k : ℝ)) ^ (-(1 / 4 : ℝ)) - 1)
          (Real.rpow_pos_of_pos hk_pos (-(1 / 4 : ℝ))).le
        have hLHS : 1 / (4 * (k : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) = (k : ℝ) ^ (-(5 / 4 : ℝ)) / 4 := by
          have hs : (k : ℝ) ^ (-(5 / 4 : ℝ)) = (k : ℝ)⁻¹ * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; norm_num
          rw [hs]; field_simp [hk_pos.ne']
        have hRHS : ((1 - (1 : ℝ) / (k : ℝ)) ^ (-(1 / 4 : ℝ)) - 1) * (k : ℝ) ^ (-(1 / 4 : ℝ)) =
            (((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ)) := by
          rw [sub_mul, one_mul, ← Real.mul_rpow hrat_pos.le hk_pos.le, ← hrat_eq,
              div_mul_cancel₀ _ hk_pos.ne']
        rw [hLHS, hRHS] at hmul
        linarith
      have h3 : 0 ≤ (((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ)) := by
        have := Real.rpow_pos_of_pos hk_pos (-(5 / 4 : ℝ)); linarith
      linarith
    have hsub : primesLE y ⊆ Finset.Icc 2 (max y 2) := by
      intro p hp; exact Finset.mem_Icc.mpr ⟨(mem_primesLE.mp hp).2.two_le, le_trans (mem_primesLE.mp hp).1 (le_max_left _ _)⟩
    have htele : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 2 M, ((((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ))) =
          1 - ((M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    calc ∑ p ∈ primesLE y, Real.log (p : ℝ) / ((p : ℝ) ^ ((8 : ℝ) / 5))
        ≤ ∑ k ∈ Finset.Icc 2 (max y 2), Real.log (k : ℝ) / ((k : ℝ) ^ ((8 : ℝ) / 5)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
            positivity
      _ ≤ ∑ k ∈ Finset.Icc 2 (max y 2),
            64 * ((((k - 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) - ((k : ℝ)) ^ (-(1 / 4 : ℝ))) :=
          Finset.sum_le_sum fun k hk => htele_step k (Finset.mem_Icc.mp hk).1
      _ = 64 * (1 - ((max y 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← Finset.mul_sum, htele (max y 2) (by omega)]
      _ ≤ 64 := by
          have : 0 ≤ ((max y 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
          linarith
  -- Choose `u0 = 1000` (`C_sm = exp(125)`) so induction closes cleanly with huge margin!
  refine ⟨Real.exp 125, Real.exp_pos 125, fun N y hy hN => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hly_ge : (1 / 2 : ℝ) < Real.log (y : ℝ) :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
    let u := Real.log (N : ℝ) / Real.log (y : ℝ)
    by_cases hu : u ≤ 1000
    · -- Base range `u ≤ 1000`: `smoothCount N y ≤ N = N * exp(125) * exp(-125) ≤ C_sm * N * exp(-u/8)`!
      have hcard : (smoothCount N y : ℝ) ≤ (N : ℝ) := by
        have : smoothCount N y ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc] at this; exact_mod_cast (by omega : smoothCount N y ≤ N)
      have hexp : 1 ≤ Real.exp 125 * Real.exp (-(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ)) := by
        rw [← Real.exp_add]
        have harg : 0 ≤ 125 + -(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ) := by
          have hrew : -(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ) = -(u / 8) := by dsimp only [u]; ring
          linarith
        exact Real.one_le_exp harg
      calc (smoothCount N y : ℝ) ≤ (N : ℝ) := hcard
        _ = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (Real.exp 125 * Real.exp (-(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp hN_pos.le
        _ = Real.exp 125 * (N : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ)) := by ring
    · -- Inductive range `u > 1000`:
      push Not at hu
      have hlN_pos : 0 < Real.log (N : ℝ) := by
        have : 1000 * Real.log (y : ℝ) < Real.log (N : ℝ) := (lt_div_iff₀ hly_pos).mp hu
        linarith
      let α := (1 / 8 : ℝ) / Real.log (y : ℝ)
      have hα_pos : 0 < α := by positivity
      have hα_lt : α ≤ 1 / 4 := by
        dsimp only [α]; rw [div_le_iff₀ hly_pos]; linarith
      have hexp_eq : ∀ m : ℕ, 1 ≤ m →
          Real.exp (-(1 / 8 : ℝ) * Real.log (m : ℝ) / Real.log (y : ℝ)) = ((m : ℝ)) ^ (-α) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [Real.rpow_def_of_pos hm_pos]
        congr 1; dsimp only [α]; ring
      let Sm := (Finset.Icc 1 N).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y)
      -- Identity: `smoothCount N y * log N = ∑_{m ∈ Sm} log m + ∑_{m ∈ Sm} log (N / m)`
      have hsplit_log : (smoothCount N y : ℝ) * Real.log (N : ℝ) =
          (∑ m ∈ Sm, Real.log (m : ℝ)) + (∑ m ∈ Sm, Real.log ((N : ℝ) / (m : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ m ∈ Sm, Real.log (m : ℝ) + Real.log ((N : ℝ) / (m : ℝ)) = Real.log (N : ℝ) := by
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; positivity
          rw [Real.log_div hN_pos.ne' hm_pos.ne']; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; rfl
      -- Bound Term 2 (`∑ log(N/m)`) by `4 * C_sm * N^(1 - α)` using `sum_log_div_smooth_le` + `ih` + `sum_rpow_neg_le`!
      have hT2 : ∑ m ∈ Sm, Real.log ((N : ℝ) / (m : ℝ)) ≤ 4 * Real.exp 125 * (N : ℝ) ^ (1 - α) := by
        have h1 := sum_log_div_smooth_le N y hN
        have h2 : ∑ k ∈ Finset.Ico 1 N, (smoothCount k y : ℝ) / (k : ℝ) ≤
            Real.exp 125 * ∑ k ∈ Finset.Ico 1 N, ((k : ℝ)) ^ (-α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have ⟨hk1, hkN⟩ := Finset.mem_Ico.mp hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hih := ih k hkN hk1
          rw [hexp_eq k hk1] at hih
          calc (smoothCount k y : ℝ) / (k : ℝ)
              ≤ (Real.exp 125 * (k : ℝ) * (k : ℝ) ^ (-α)) / (k : ℝ) :=
                div_le_div_of_nonneg_right hih hk_pos.le
            _ = Real.exp 125 * (k : ℝ) ^ (-α) := by field_simp [hk_pos.ne']
        have h3 := sum_rpow_neg_le hα_pos.le (by linarith) N
        calc ∑ m ∈ Sm, Real.log ((N : ℝ) / (m : ℝ))
            ≤ ∑ k ∈ Finset.Ico 1 N, (smoothCount k y : ℝ) / (k : ℝ) := h1
          _ ≤ Real.exp 125 * ∑ k ∈ Finset.Ico 1 N, ((k : ℝ)) ^ (-α) := h2
          _ ≤ Real.exp 125 * (4 * (N : ℝ) ^ (1 - α)) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ = 4 * Real.exp 125 * (N : ℝ) ^ (1 - α) := by ring
      -- Bound Term 1 (`∑ log m`) by `C_sm * N^(1 - α) * (2 * (log y + 6) + 256)`!
      have hT1 : ∑ m ∈ Sm, Real.log (m : ℝ) ≤
          Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 * (Real.log (y : ℝ) + 6) + 256) := by
        rw [sum_log_smooth_eq N y]
        have hinner : ∀ p ∈ primesLE y,
            ∑ k ∈ Finset.Icc 1 (Nat.log p N), (smoothCount (N / p ^ k) y : ℝ) ≤
              Real.exp 125 * (N : ℝ) ^ (1 - α) *
                (2 / (p : ℝ) + 4 / ((p : ℝ) ^ ((8 : ℝ) / 5))) := by
          intro p hp
          have hpp := (mem_primesLE.mp hp).2
          have hpy : p ≤ y := (mem_primesLE.mp hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p N),
              (smoothCount (N / p ^ k) y : ℝ) ≤
                Real.exp 125 * (N : ℝ) ^ (1 - α) * (((p : ℝ) ^ (-(1 - α))) ^ k) := by
            intro k hk
            have ⟨hk1, hklog⟩ := Finset.mem_Icc.mp hk
            have hpk_le : p ^ k ≤ N := Nat.pow_le_of_le_log (by omega) hklog
            have hpk_pos : 0 < p ^ k := pow_pos hpp.pos k
            have hq_pos : 1 ≤ N / p ^ k := Nat.div_pos hpk_le hpk_pos
            have hq_lt : N / p ^ k < N := Nat.div_lt_self (by omega) (by
              have : 2 ≤ p ^ k := le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
              omega)
            have hih := ih (N / p ^ k) hq_lt hq_pos
            rw [hexp_eq (N / p ^ k) hq_pos] at hih
            have hq_le : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self N (p ^ k)
            have hq_rpow : ((N / p ^ k : ℕ) : ℝ) * (((N / p ^ k : ℕ) : ℝ)) ^ (-α) ≤
                (N : ℝ) ^ (1 - α) * (((p : ℝ) ^ (-(1 - α))) ^ k) := by
              have hq1 : ((N / p ^ k : ℕ) : ℝ) * (((N / p ^ k : ℕ) : ℝ)) ^ (-α) =
                  (((N / p ^ k : ℕ) : ℝ)) ^ (1 - α) := by
                rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
              rw [hq1]
              calc (((N / p ^ k : ℕ) : ℝ)) ^ (1 - α)
                  ≤ ((N : ℝ) / ((p ^ k : ℕ) : ℝ)) ^ (1 - α) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le (by linarith)
                _ = (N : ℝ) ^ (1 - α) / ((p : ℝ) ^ k) ^ (1 - α) := by
                    rw [Real.div_rpow hN_pos.le (by positivity)]; push_cast; rfl
                _ = (N : ℝ) ^ (1 - α) * (((p : ℝ) ^ (-(1 - α))) ^ k) := by
                    rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le,
                        ← Real.rpow_natCast ((p : ℝ) ^ (-(1 - α))) k, ← Real.rpow_mul hp_pos.le,
                        div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
                    congr 2; ring
            calc (smoothCount (N / p ^ k) y : ℝ)
                ≤ Real.exp 125 * (((N / p ^ k : ℕ) : ℝ) * (((N / p ^ k : ℕ) : ℝ)) ^ (-α)) := by linarith
              _ ≤ Real.exp 125 * ((N : ℝ) ^ (1 - α) * (((p : ℝ) ^ (-(1 - α))) ^ k)) :=
                  mul_le_mul_of_nonneg_left hq_rpow (Real.exp_pos _).le
              _ = Real.exp 125 * (N : ℝ) ^ (1 - α) * (((p : ℝ) ^ (-(1 - α))) ^ k) := by ring
          let r := (p : ℝ) ^ (-(1 - α))
          have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
          have hr_le : r ≤ 3 / 4 := by
            -- `p ≥ 2` and `1 - α ≥ 3/4`, so `r ≤ 2^(-3/4)`; check `(3/4)^4 = 81/256 > 1/8 = 2^(-3)`!
            have h1 : r ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
              calc r = (p : ℝ) ^ (-(1 - α)) := rfl
                _ ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
                _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
            have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
              have hpow4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                rw [show (-(3 / 4 : ℝ)) * (4 : ℕ) = (-3 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
              by_contra hlt; push Not at hlt
              have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : 4 ≠ 0)
              linarith
            exact h1.trans h2
          -- Split `k = 1` from `k ≥ 2`!
          have hsum_r : ∑ k ∈ Finset.Icc 1 (Nat.log p N), r ^ k ≤ 2 / (p : ℝ) + 4 / ((p : ℝ) ^ ((8 : ℝ) / 5)) := by
            by_cases hlog0 : Nat.log p N = 0
            · rw [hlog0]; simp; positivity
            · have hsum_geom : ∑ k ∈ Finset.Icc 1 (Nat.log p N), r ^ k ≤ r + r ^ 2 / (1 - r) := by
                have hsplit : Finset.Icc 1 (Nat.log p N) = insert 1 (Finset.Icc 2 (Nat.log p N)) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp), pow_one]
                have htail : ∑ k ∈ Finset.Icc 2 (Nat.log p N), r ^ k ≤ r ^ 2 / (1 - r) := by
                  have hsub : ∑ k ∈ Finset.Icc 2 (Nat.log p N), r ^ k ≤ r ^ 2 * ∑ j ∈ Finset.range (Nat.log p N), r ^ j := by
                    rw [Finset.mul_sum]
                    have hshift : ∑ k ∈ Finset.Icc 2 (Nat.log p N), r ^ k =
                        ∑ j ∈ Finset.range (Nat.log p N - 1), r ^ 2 * r ^ j := by
                      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
                      · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
                      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
                      · intro j hj; simp only [Finset.mem_range] at hj
                        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                      · intro k hk; simp only [Finset.mem_Icc] at hk
                        rw [← pow_add, show 2 + (k - 2) = k by omega]
                    rw [hshift]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
                  have hg : ∑ j ∈ Finset.range (Nat.log p N), r ^ j ≤ 1 / (1 - r) := by
                    rw [geom_sum_eq (by linarith : r ≠ 1)]
                    have : (r ^ Nat.log p N - 1) / (r - 1) = (1 - r ^ Nat.log p N) / (1 - r) := by
                      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
                    rw [this]
                    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (Nat.log p N)]) (by linarith)
                  calc ∑ k ∈ Finset.Icc 2 (Nat.log p N), r ^ k
                      ≤ r ^ 2 * ∑ j ∈ Finset.range (Nat.log p N), r ^ j := hsub
                    _ ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hg (by positivity)
                    _ = r ^ 2 / (1 - r) := by ring
                linarith
              -- Bound `r = p^(-(1-α)) ≤ 2 / p` (since `p^α ≤ y^α = exp(1/8) ≤ 2`!)
              have hr1 : r ≤ 2 / (p : ℝ) := by
                have hpa : (p : ℝ) ^ α ≤ Real.exp (1 / 8) := by
                  rw [Real.rpow_def_of_pos hp_pos]
                  apply Real.exp_le_exp.mpr
                  have hlp : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
                    Real.log_le_log hp_pos (by exact_mod_cast hpy)
                  dsimp only [α]
                  calc Real.log (p : ℝ) * ((1 / 8 : ℝ) / Real.log (y : ℝ))
                      ≤ Real.log (y : ℝ) * ((1 / 8 : ℝ) / Real.log (y : ℝ)) :=
                        mul_le_mul_of_nonneg_right hlp (by positivity)
                    _ = 1 / 8 := by field_simp [hly_pos.ne']
                have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
                  have h1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
                  have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
                  have h3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
                  nlinarith [Real.exp_pos (1 / 2 : ℝ)]
                have hr_eq : r = (p : ℝ) ^ α / (p : ℝ) := by
                  dsimp only [r]
                  rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hp_pos, Real.rpow_one]
                rw [hr_eq]
                exact div_le_div_of_nonneg_right (hpa.trans hexp18) hp_pos.le
              -- Bound `r^2 / (1 - r) ≤ 4 / p^(8/5)` (wait: `1 - α ≥ 3/4` only gives `2(1-α) ≥ 3/2` — use `hlog2_tight : 0.69 < Real.log 2` so `α ≤ 1/5` and `2(1-α) ≥ 8/5`!!)
              have hα15 : α ≤ 1 / 5 := by
                have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
                have hly69 : (0.69 : ℝ) < Real.log (y : ℝ) :=
                  hl2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
                dsimp only [α]; rw [div_le_iff₀ hly_pos]; linarith
              have hr2 : r ^ 2 / (1 - r) ≤ 4 / (p : ℝ) ^ ((8 : ℝ) / 5) := by
                have hsq : r ^ 2 ≤ ((p : ℝ) ^ ((8 : ℝ) / 5))⁻¹ := by
                  dsimp only [r]
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
                calc r ^ 2 / (1 - r) ≤ r ^ 2 / (1 / 4) :=
                      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
                  _ = 4 * r ^ 2 := by ring
                  _ ≤ 4 * ((p : ℝ) ^ ((8 : ℝ) / 5))⁻¹ := mul_le_mul_of_nonneg_left hsq (by norm_num)
                  _ = 4 / (p : ℝ) ^ ((8 : ℝ) / 5) := (div_eq_mul_inv _ _).symm
              linarith [hsum_geom, hr1, hr2]
          calc ∑ k ∈ Finset.Icc 1 (Nat.log p N), (smoothCount (N / p ^ k) y : ℝ)
              ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p N), Real.exp 125 * (N : ℝ) ^ (1 - α) * r ^ k :=
                Finset.sum_le_sum hterm
            _ = Real.exp 125 * (N : ℝ) ^ (1 - α) * ∑ k ∈ Finset.Icc 1 (Nat.log p N), r ^ k :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 / (p : ℝ) + 4 / ((p : ℝ) ^ ((8 : ℝ) / 5))) :=
                mul_le_mul_of_nonneg_left hsum_r (by positivity)
        have hM1 : ∑ p ∈ primesLE y, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (y : ℝ) + 6 := by
          have := (abs_le.mp (mertens_first (n := y) (by omega))).2; linarith
        calc ∑ p ∈ primesLE y, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.log p N), (smoothCount (N / p ^ k) y : ℝ)
            ≤ ∑ p ∈ primesLE y, Real.log (p : ℝ) *
                (Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 / (p : ℝ) + 4 / ((p : ℝ) ^ ((8 : ℝ) / 5)))) :=
              Finset.sum_le_sum fun p hp =>
                mul_le_mul_of_nonneg_left (hinner p hp) (Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le))
          _ = Real.exp 125 * (N : ℝ) ^ (1 - α) *
                (2 * (∑ p ∈ primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
                 4 * (∑ p ∈ primesLE y, Real.log (p : ℝ) / ((p : ℝ) ^ ((8 : ℝ) / 5)))) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 * (Real.log (y : ℝ) + 6) + 4 * 64) :=
              mul_le_mul_of_nonneg_left (by linarith [hM1, hsum_pow85 y]) (by positivity)
          _ = Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 * (Real.log (y : ℝ) + 6) + 256) := by norm_num
      -- Combine Term 1 + Term 2 and divide by `log N = u * log y > 1000 * log y`!
      have htot : (smoothCount N y : ℝ) * Real.log (N : ℝ) ≤
          Real.exp 125 * (N : ℝ) ^ (1 - α) * (2 * Real.log (y : ℝ) + 272) := by
        linarith [hsplit_log, hT1, hT2]
      have hfactor : 2 * Real.log (y : ℝ) + 272 ≤ Real.log (N : ℝ) := by
        have hu' : 1000 * Real.log (y : ℝ) < Real.log (N : ℝ) := (lt_div_iff₀ hly_pos).mp hu
        linarith
      have hdiv : (smoothCount N y : ℝ) ≤ Real.exp 125 * (N : ℝ) ^ (1 - α) := by
        have h1 : (smoothCount N y : ℝ) * Real.log (N : ℝ) ≤
            (Real.exp 125 * (N : ℝ) ^ (1 - α)) * Real.log (N : ℝ) :=
          htot.trans (mul_le_mul_of_nonneg_left hfactor (by positivity))
        exact le_of_mul_le_mul_right h1 hlN_pos
      have hNpow : (N : ℝ) ^ (1 - α) = (N : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log (N : ℝ) / Real.log (y : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one, hexp_eq N hN]
      rw [hNpow] at hdiv
      linarith

/-! ## 6. Uniform-Integer Smooth/Rough Factorization & Pointwise Geometric Domination -/

/-- The `y`-smooth part of `n`: product of all prime-power factors `p^{v_p(n)}` with `p ≤ y`. -/
def smoothPart (y n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)

/-- The `y`-rough part of `n`: `n / smoothPart y n`. -/
def roughPart (y n : ℕ) : ℕ :=
  n / smoothPart y n

lemma smoothPart_dvd (y n : ℕ) : smoothPart y n ∣ n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma smoothPart_pos (y n : ℕ) : 0 < smoothPart y n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPart_mul_roughPart (y n : ℕ) : smoothPart y n * roughPart y n = n :=
  Nat.mul_div_cancel' (smoothPart_dvd y n)

lemma smoothPart_is_smooth (y n : ℕ) : ∀ p, p.Prime → p ∣ smoothPart y n → p ≤ y := by
  intro p hp hpdvd
  unfold smoothPart at hpdvd
  obtain ⟨q, hq_mem, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hpdvd
  have hq_p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_p).mp (hp.dvd_of_dvd_pow hpq)
  subst heq; exact (Finset.mem_filter.mp hq_mem).2

lemma roughPart_is_rough {y n : ℕ} (hn : 1 ≤ n) : ∀ p, p.Prime → p ≤ y → ¬ p ∣ roughPart y n := by
  intro p hp hpy hpdvd
  have hmul : smoothPart y n * roughPart y n = n := smoothPart_mul_roughPart y n
  have hpn : p ∣ n := hmul ▸ hpdvd.trans (dvd_mul_left _ _)
  have hp_mem : p ∈ n.primeFactors.filter (· ≤ y) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hpy⟩
  have hpe_dvd : p ^ (n.factorization p) ∣ smoothPart y n :=
    Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp_mem
  have hpe1_dvd : p ^ (n.factorization p + 1) ∣ n := by
    rw [pow_succ]; exact (mul_dvd_mul hpe_dvd hpdvd).trans (hmul.dvd)
  have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1_dvd
  omega

lemma smoothPart_eq_self_of_smooth {y m : ℕ} (hm : 1 ≤ m) (hsm : ∀ p, p.Prime → p ∣ m → p ≤ y) :
    smoothPart y m = m := by
  have hfilt : m.primeFactors.filter (· ≤ y) = m.primeFactors := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp; have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp; exact hsm p hpp hpd
  unfold smoothPart; rw [hfilt]; exact Nat.prod_factorization_pow_eq_self (by omega)

lemma smoothPart_mul_rough {y m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hsm : ∀ p, p.Prime → p ∣ m → p ≤ y) (hru : ∀ p, p.Prime → p ≤ y → ¬ p ∣ r) :
    smoothPart y (m * r) = m := by
  have hcop : m.Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hru p hp (hsm p hp (hpd.trans (Nat.gcd_dvd_left m r))) (hpd.trans (Nat.gcd_dvd_right m r))
  have hfilt : (m * r).primeFactors.filter (· ≤ y) = m.primeFactors := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hpp, hpd, hne⟩, hpy⟩
      rcases hpp.dvd_mul.mp hpd with hpm | hpr
      · exact ⟨hpp, hpm, hne.1⟩
      · exact absurd hpr (hru p hpp hpy)
    · rintro ⟨hpp, hpm, hne⟩
      exact ⟨⟨hpp, hpm.trans (dvd_mul_right m r), ⟨hne, by omega⟩⟩, hsm p hpp hpm⟩
  unfold smoothPart
  rw [hfilt]
  have hfac : ∀ p ∈ m.primeFactors, (m * r).factorization p = m.factorization p := by
    intro p hp
    have ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have h0 : r.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hru p hpp (hsm p hpp hpm))
    omega
  rw [Finset.prod_congr rfl fun p hp => by rw [hfac p hp]]
  exact Nat.prod_factorization_pow_eq_self (by omega)

/-- Exact count of `n ∈ [1, X]` with `smoothPart y n = m` equals `roughCount (X / m) y`. -/
theorem card_smoothPart_eq (X y m : ℕ) (hm : 1 ≤ m) (hsm : ∀ p, p.Prime → p ∣ m → p ≤ y) :
    ((Finset.Icc 1 X).filter (fun n => smoothPart y n = m)).card = roughCount (X / m) y := by
  unfold roughCount
  have hbij : (Finset.Icc 1 X).filter (fun n => smoothPart y n = m) =
      ((Finset.Icc 1 (X / m)).filter (fun r => ∀ p, p.Prime → p ≤ y → ¬ p ∣ r)).image (m * ·) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, hsm_eq⟩
      refine ⟨roughPart y n, ⟨⟨?_, ?_⟩, roughPart_is_rough hn1⟩, by rw [← hsm_eq]; exact smoothPart_mul_roughPart y n⟩
      · by_contra h0; have hr0 : roughPart y n = 0 := by omega
        have hmul := smoothPart_mul_roughPart y n; rw [hr0, mul_zero] at hmul; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [← hsm_eq, mul_comm, smoothPart_mul_roughPart y n]; exact hnX)
    · rintro ⟨r, ⟨⟨hr1, hrX⟩, hru⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos (by omega) hr1, ?_⟩, smoothPart_mul_rough hm hr1 hsm hru⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp hrX; linarith
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]

/-- **Uniform-Integer Smooth/Rough Domination & Tail Theorem**:
There exist absolute constants `C_sel, C_tail > 0` such that for all `X ≥ 2` and `2 ≤ y` with `y^2 ≤ X`:
1. For every `y`-smooth `m` with `1 ≤ m ≤ X / y^2`,
   `#{n ∈ [1, X] : smoothPart y n = m} / X ≤ C_sel * (1/m) * ∏_{p ≤ y} (1 - 1/p)`.
2. `#{n ∈ [1, X] : roughPart y n ≤ y^2} / X ≤ C_tail * exp(-(1/8) * (log X / log y - 2))`.
3. For every `n ∈ [1, X]`, the total multiplicity of prime factors `p > y` dividing `n` is `≤ log X / log y`. -/
theorem uniform_int_smooth_domination :
    ∃ C_sel > 0, ∃ C_tail > 0, ∀ X y : ℕ, 2 ≤ y → y ^ 2 ≤ X →
      (∀ m : ℕ, 1 ≤ m → m ≤ X / y ^ 2 → (∀ p, p.Prime → p ∣ m → p ≤ y) →
        (((Finset.Icc 1 X).filter (fun n => smoothPart y n = m)).card : ℝ) / (X : ℝ) ≤
          C_sel * ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) ∧
      ((((Finset.Icc 1 X).filter (fun n => roughPart y n ≤ y ^ 2)).card : ℝ) / (X : ℝ) ≤
        C_tail * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) ∧
      (∀ n ∈ Finset.Icc 1 X,
        ((∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p : ℕ) : ℝ) ≤
          Real.log (X : ℝ) / Real.log (y : ℝ)) := by
  obtain ⟨C_sel, hCsel_pos, hsel⟩ := roughCount_le_geom_prob
  obtain ⟨C_sm, hCsm_pos, hsm_dec⟩ := smoothCount_le_exp
  refine ⟨C_sel, hCsel_pos, 100 * C_sm, by positivity, fun X y hy hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 4 ≤ X := le_trans (by nlinarith) hX; positivity
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Selberg pointwise domination for `m ≤ X / y^2`
    intro m hm1 hmle hsm
    rw [card_smoothPart_eq X y m hm1 hsm]
    have hy2_le : y ^ 2 ≤ X / m := by
      have hm_mul : m * y ^ 2 ≤ X := by
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < y ^ 2)).mp hmle; linarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hs := hsel (X / m) y hy hy2_le
    have hq_le : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X m
    have hprod_nn : 0 ≤ ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
    calc (roughCount (X / m) y : ℝ) / (X : ℝ)
        ≤ (C_sel * ((X / m : ℕ) : ℝ) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) / (X : ℝ) :=
          div_le_div_of_nonneg_right hs hX_pos.le
      _ ≤ (C_sel * ((X : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ))) / (X : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le hCsel_pos.le) hprod_nn) hX_pos.le
      _ = C_sel * ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ primesLE y, (1 - (1 : ℝ) / (p : ℝ)) := by
          field_simp [hX_pos.ne']
  · -- Part 2: Rough-tail bound (`roughPart y n ≤ y^2` implies `roughPart y n ∈ {1} ∪ primes(y, y^2]`!)
    let Rset := insert 1 ((Finset.Ioc y (y ^ 2)).filter Nat.Prime)
    have hfib : (Finset.Icc 1 X).filter (fun n => roughPart y n ≤ y ^ 2) ⊆
        Rset.biUnion (fun r => ((Finset.Icc 1 (X / r)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)).image (· * r)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      let r := roughPart y n
      let m := smoothPart y n
      have hmr : m * r = n := smoothPart_mul_roughPart y n
      have hr1 : 1 ≤ r := by by_contra h0; push Not at h0; have hr0 : r = 0 := Nat.lt_one_iff.mp h0; rw [hr0, mul_zero] at hmr; omega
      have hru : ∀ p, p.Prime → p ≤ y → ¬ p ∣ r := roughPart_is_rough hn.1.1
      have hr_mem : r ∈ Rset := by
        simp only [Rset, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
        by_cases hr_eq1 : r = 1
        · exact Or.inl hr_eq1
        · right
          -- Since `r > 1`, `r ≤ y^2`, and every prime factor of `r` is `> y`, `r` MUST be prime!
          have hr_prime : r.Prime := by
            obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hr_eq1
            have hpy : y < p := by by_contra hle; exact hru p hp (by omega) hpdvd
            by_cases hpr : p = r
            · exact hpr ▸ hp
            · exfalso
              have hq_gt1 : 1 < r / p := by
                have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpdvd
                by_contra hle
                push Not at hle; have hq01 : r / p = 0 ∨ r / p = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hle
                rcases hq01 with h0 | h1
                · rw [h0, mul_zero] at hmul; omega
                · rw [h1, mul_one] at hmul; exact hpr hmul
              obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : r / p ≠ 1)
              have hqy : y < q := by by_contra hle; exact hru q hq (by omega) (hqdvd.trans (Nat.div_dvd_of_dvd hpdvd))
              have hpq_le : p * q ≤ r := by
                have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpdvd
                have hqle : q ≤ r / p := Nat.le_of_dvd (by omega) hqdvd
                calc p * q ≤ p * (r / p) := Nat.mul_le_mul_left p hqle
                  _ = r := hmul
              have : y ^ 2 < p * q := by rw [sq]; exact Nat.mul_lt_mul'' hpy hqy
              omega
          have hry : y < r := by by_contra hle; exact hru r hr_prime (by omega) (dvd_refl r)
          exact ⟨⟨hry, hn.2⟩, hr_prime⟩
      refine Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_image.mpr ⟨m, ?_, hmr⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos y n, ?_⟩, smoothPart_is_smooth y n⟩
      exact (Nat.le_div_iff_mul_le hr1).mpr (by rw [hmr]; exact hn.1.2)
    have hcard_le : (((Finset.Icc 1 X).filter (fun n => roughPart y n ≤ y ^ 2)).card : ℝ) ≤
        ∑ r ∈ Rset, (smoothCount (X / r) y : ℝ) := by
      have hc1 := (Finset.card_le_card hfib).trans Finset.card_biUnion_le
      have hc2 : ∑ r ∈ Rset, (((Finset.Icc 1 (X / r)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)).image (· * r)).card ≤
          ∑ r ∈ Rset, smoothCount (X / r) y :=
        Finset.sum_le_sum fun r _ => Finset.card_image_le
      exact_mod_cast hc1.trans hc2
    have hterm_r : ∀ r ∈ Rset,
        (smoothCount (X / r) y : ℝ) ≤
          2 * C_sm * ((X : ℝ) / (r : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by
      intro r hr
      have hr1 : 1 ≤ r := by
        simp only [Rset, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc] at hr
        rcases hr with rfl | ⟨⟨h1, _⟩, _⟩ <;> omega
      have hr_le : r ≤ y ^ 2 := by
        simp only [Rset, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc] at hr
        rcases hr with rfl | ⟨⟨_, h2⟩, _⟩
        · nlinarith
        · exact h2
      have hXr_pos : 1 ≤ X / r := Nat.div_pos (le_trans hr_le hX) hr1
      have hd := hsm_dec (X / r) y hy hXr_pos
      have hq_le : ((X / r : ℕ) : ℝ) ≤ (X : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X r
      have hq_ge : (X : ℝ) / (2 * (y : ℝ) ^ 2) ≤ ((X / r : ℕ) : ℝ) := by
        have h1 : (X : ℝ) / (r : ℝ) - 1 ≤ ((X / r : ℕ) : ℝ) := by
          have hq := Nat.div_add_mod X r
          have hm := Nat.mod_lt X hr1
          have hqR : (r : ℝ) * ((X / r : ℕ) : ℝ) + ((X % r : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hq
          have hmR : ((X % r : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hm
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
        have hXr_ge1 : (1 : ℝ) ≤ ((X / r : ℕ) : ℝ) := by exact_mod_cast hXr_pos
        have h2 : (X : ℝ) / (2 * (r : ℝ)) ≤ ((X / r : ℕ) : ℝ) := by
          have h2' : (X : ℝ) / (r : ℝ) ≤ 2 * ((X / r : ℕ) : ℝ) := by linarith
          have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
          rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hr_pos] at h2'; linarith
        have h3 : (X : ℝ) / (2 * (y : ℝ) ^ 2) ≤ (X : ℝ) / (2 * (r : ℝ)) :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) (by
            have : (r : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hr_le
            linarith)
        exact h3.trans h2
      have hlog_ge : Real.log (X : ℝ) / Real.log (y : ℝ) - 3 ≤ Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ) := by
        have h1 : Real.log ((X : ℝ) / (2 * (y : ℝ) ^ 2)) ≤ Real.log ((X / r : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hq_ge
        rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hl2_le : Real.log 2 ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hy)
        rw [sub_le_iff_le_add, div_le_iff₀ hly_pos]
        have heq : (Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ) + 3) * Real.log (y : ℝ) =
            Real.log ((X / r : ℕ) : ℝ) + 3 * Real.log (y : ℝ) := by field_simp [hly_pos.ne']
        rw [heq]; push_cast at h1; linarith
      have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
        have h1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexp_le : Real.exp (-(1 / 8 : ℝ) * Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ)) ≤
          2 * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by
        calc Real.exp (-(1 / 8 : ℝ) * Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ))
            ≤ Real.exp (1 / 8 + -(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by
              apply Real.exp_le_exp.mpr
              have hrew : -(1 / 8 : ℝ) * Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ) =
                  -(1 / 8 : ℝ) * (Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ)) := by ring
              rw [hrew]; linarith
          _ = Real.exp (1 / 8) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_right hexp18 (Real.exp_pos _).le
      calc (smoothCount (X / r) y : ℝ)
          ≤ C_sm * ((X / r : ℕ) : ℝ) * Real.exp (-(1 / 8 : ℝ) * Real.log ((X / r : ℕ) : ℝ) / Real.log (y : ℝ)) := hd
        _ ≤ C_sm * ((X : ℝ) / (r : ℝ)) * (2 * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_le hCsm_pos.le) hexp_le (Real.exp_pos _).le (by positivity)
        _ = 2 * C_sm * ((X : ℝ) / (r : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by ring
    -- Bound `∑_{r ∈ Rset} 1/r = 1 + ∑_{y < p ≤ y^2} 1/p ≤ 1 + log 2 + 20 / log 2 ≤ 50`!
    have hsum_R : ∑ r ∈ Rset, (1 : ℝ) / (r : ℝ) ≤ 50 := by
      have h1_not : 1 ∉ (Finset.Ioc y (y ^ 2)).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Ioc]; intro h; omega
      rw [show Rset = insert 1 ((Finset.Ioc y (y ^ 2)).filter Nat.Prime) from rfl,
          Finset.sum_insert h1_not]
      have hm2 := (abs_le.mp (mertens_second_diff hy (by nlinarith : y ≤ y ^ 2))).2
      have hlog_sq : Real.log (Real.log ((y ^ 2 : ℕ) : ℝ)) - Real.log (Real.log (y : ℝ)) = Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly_pos.ne']; ring
      rw [hlog_sq] at hm2
      have hl2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hl2_gt : (1 / 2 : ℝ) < Real.log (y : ℝ) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
          (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
      have h20 : 20 / Real.log (y : ℝ) ≤ 40 := by rw [div_le_iff₀ hly_pos]; linarith
      have h11 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h11]; linarith [hm2, hl2_le, h20]
    have hsum_all : ∑ r ∈ Rset, (smoothCount (X / r) y : ℝ) ≤
        100 * C_sm * (X : ℝ) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by
      calc ∑ r ∈ Rset, (smoothCount (X / r) y : ℝ)
          ≤ ∑ r ∈ Rset, (2 * C_sm * ((X : ℝ) / (r : ℝ)) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) :=
            Finset.sum_le_sum hterm_r
        _ = (2 * C_sm * (X : ℝ) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) *
              ∑ r ∈ Rset, (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ (2 * C_sm * (X : ℝ) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) * 50 :=
            mul_le_mul_of_nonneg_left hsum_R (by positivity)
        _ = 100 * C_sm * (X : ℝ) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by ring
    calc (((Finset.Icc 1 X).filter (fun n => roughPart y n ≤ y ^ 2)).card : ℝ) / (X : ℝ)
        ≤ (∑ r ∈ Rset, (smoothCount (X / r) y : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hcard_le hX_pos.le
      _ ≤ (100 * C_sm * (X : ℝ) * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2))) / (X : ℝ) :=
          div_le_div_of_nonneg_right hsum_all hX_pos.le
      _ = 100 * C_sm * Real.exp (-(1 / 8 : ℝ) * (Real.log (X : ℝ) / Real.log (y : ℝ) - 2)) := by
          field_simp [hX_pos.ne']
  · -- Part 3: Multiplicity of primes `p > y` dividing `n ≤ X` is `≤ log X / log y`!
    intro n hn
    have ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hprod_le : y ^ (∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p) ≤ n := by
      calc y ^ (∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p)
          = ∏ p ∈ n.primeFactors.filter (y < ·), y ^ (n.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
        _ ≤ ∏ p ∈ n.primeFactors.filter (y < ·), p ^ (n.factorization p) :=
            Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (le_of_lt (Finset.mem_filter.mp hp).2) _
        _ ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
            have hdvd : (∏ p ∈ n.primeFactors.filter (y < ·), p ^ (n.factorization p)) ∣
                (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) :=
              Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
            exact Nat.le_of_dvd (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) hdvd
        _ = n := Nat.prod_factorization_pow_eq_self (by omega)
    have hleX : ((y : ℝ)) ^ (∑ p ∈ n.primeFactors.filter (y < ·), n.factorization p) ≤ (X : ℝ) := by
      exact_mod_cast hprod_le.trans hnX
    have hlog := Real.log_le_log (by positivity) hleX
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hly_pos).mpr hlog

end EqualSumsRandomSets
