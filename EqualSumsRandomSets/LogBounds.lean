import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace EqualSumsRandomSets

open Finset

/-!
# Exact Rational Enclosures for `Real.log`, `Real.exp`, and `Real.rpow`

All bounds are proved from first principles (MVT / monotonicity of the atanh remainder
and Mathlib's exponential Taylor series) so that downstream certificates can verify
logarithmic and fractional-power inequalities purely by rational/integer arithmetic.
-/

/-- Computable rational lower bound for `log q` (`q ≥ 1`) via the atanh series. -/
def logAtanhLowerQ (q : ℚ) (m : ℕ) : ℚ :=
  let z := (q - 1) / (q + 1)
  2 * ∑ i ∈ range m, z ^ (2 * i + 1) / (2 * i + 1 : ℚ)

/-- Computable rational upper bound for `log q` (`q ≥ 1`) via the atanh series + geometric tail. -/
def logAtanhUpperQ (q : ℚ) (m : ℕ) : ℚ :=
  let z := (q - 1) / (q + 1)
  logAtanhLowerQ q m + 2 * z ^ (2 * m + 1) / ((2 * m + 1 : ℚ) * (1 - z ^ 2))

/-- Real version of the atanh lower bound for `log x`. -/
noncomputable def logAtanhLower (x : ℝ) (m : ℕ) : ℝ :=
  let z := (x - 1) / (x + 1)
  2 * ∑ i ∈ range m, z ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)

/-- Real version of the atanh upper bound for `log x`. -/
noncomputable def logAtanhUpper (x : ℝ) (m : ℕ) : ℝ :=
  let z := (x - 1) / (x + 1)
  logAtanhLower x m + 2 * z ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - z ^ 2))

lemma logAtanhLowerQ_cast (q : ℚ) (m : ℕ) :
    ((logAtanhLowerQ q m : ℚ) : ℝ) = logAtanhLower (q : ℝ) m := by
  simp [logAtanhLowerQ, logAtanhLower]

lemma logAtanhUpperQ_cast (q : ℚ) (m : ℕ) :
    ((logAtanhUpperQ q m : ℚ) : ℝ) = logAtanhUpper (q : ℝ) m := by
  simp [logAtanhUpperQ, logAtanhUpper, logAtanhLowerQ_cast]

private lemma hasDerivAt_log_atanh_diff (m : ℕ) {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun u => Real.log ((1 + u) / (1 - u)) -
        2 * ∑ i ∈ range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      (2 * t ^ (2 * m) / (1 - t ^ 2)) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd_log1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
    simpa [one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1p
  have hd_log2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := by
    have hsub : HasDerivAt (fun u => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    simpa [div_eq_mul_inv] using hsub.log h1m
  have hd_log : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
    have heq : ∀ᶠ u in nhds t, Real.log ((1 + u) / (1 - u)) =
        Real.log (1 + u) - Real.log (1 - u) := by
      have hopen : IsOpen {u : ℝ | -1 < u ∧ u < 1} :=
        (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
      filter_upwards [hopen.mem_nhds ⟨ht0, ht1⟩] with u hu
      exact Real.log_div (by linarith) (by linarith)
    refine ((hd_log1.sub hd_log2).congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [h1p, h1m, h1t2]
    ring
  have hd_sum : HasDerivAt
      (fun u => 2 * ∑ i ∈ range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      (2 * ∑ i ∈ range m, t ^ (2 * i)) t := by
    have hterm : ∀ i ∈ range m,
        HasDerivAt (fun u : ℝ => u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
          (t ^ (2 * i)) t := by
      intro i _
      have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * i + 1))
          (((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i)) t := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * i + 1) t
      have hpos : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine (hpow.div_const ((2 * i + 1 : ℕ) : ℝ)).congr_deriv ?_
      exact mul_div_cancel_left₀ _ hpos
    simpa using (HasDerivAt.sum hterm).const_mul (2 : ℝ)
  have hgeom : (∑ i ∈ range m, t ^ (2 * i)) = (1 - t ^ (2 * m)) / (1 - t ^ 2) := by
    have hsq : ∑ i ∈ range m, (t ^ 2) ^ i = ((t ^ 2) ^ m - 1) / (t ^ 2 - 1) :=
      geom_sum_eq (by nlinarith) m
    have heq_sum : (∑ i ∈ range m, t ^ (2 * i)) = ∑ i ∈ range m, (t ^ 2) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_mul]
    rw [heq_sum, hsq, ← pow_mul]
    have h1t2' : t ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1t2, h1t2']
    ring
  refine (hd_log.sub hd_sum).congr_deriv ?_
  rw [hgeom]
  field_simp [h1t2]
  ring

lemma logAtanhLower_le_log {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    logAtanhLower x m ≤ Real.log x := by
  set z : ℝ := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set f : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) -
      2 * ∑ i ∈ range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  have hmono : MonotoneOn f (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro u hu
      exact (hasDerivAt_log_atanh_diff m (t := u) (by linarith [hu.1]) (by linarith [hu.2])).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_log_atanh_diff m (t := u) (by linarith [hu.1]) (by linarith [hu.2])).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_log_atanh_diff m (t := u) (by linarith [hu.1]) (by linarith [hu.2])).deriv]
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hnum : 0 ≤ 2 * u ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hu.1) _)
      exact div_nonneg hnum h1u2.le
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : f 0 ≤ f z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hxz : (1 + z) / (1 - z) = x := by
    dsimp [z]
    have hxp : x + 1 ≠ 0 := by linarith
    field_simp [hxp]
    ring
  have : 0 ≤ Real.log x - logAtanhLower x m := by
    simpa [f, hf0, hxz, logAtanhLower, z] using hfz
  linarith

lemma log_le_logAtanhUpper {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    Real.log x ≤ logAtanhUpper x m := by
  set z : ℝ := (x - 1) / (x + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun u =>
    2 * u ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - z ^ 2)) -
      (Real.log ((1 + u) / (1 - u)) -
        2 * ∑ i ∈ range m, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
  have hdg : ∀ u ∈ Set.Icc 0 z,
      HasDerivAt g (2 * u ^ (2 * m) / (1 - z ^ 2) - 2 * u ^ (2 * m) / (1 - u ^ 2)) u := by
    intro u hu
    have hpow : HasDerivAt (fun v : ℝ => v ^ (2 * m + 1))
        (((2 * m + 1 : ℕ) : ℝ) * u ^ (2 * m)) u := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * m + 1) u
    have hd1 : HasDerivAt
        (fun v : ℝ => 2 * v ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - z ^ 2)))
        (2 * u ^ (2 * m) / (1 - z ^ 2)) u := by
      have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne : (1 - z ^ 2) ≠ 0 := ne_of_gt h1z2
      refine ((hpow.const_mul (2 : ℝ)).div_const (((2 * m + 1 : ℕ) : ℝ) * (1 - z ^ 2))).congr_deriv ?_
      field_simp [hpos, hne]
    exact hd1.sub (hasDerivAt_log_atanh_diff m (t := u) (by linarith [hu.1]) (by linarith [hu.2]))
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro u hu; exact (hdg u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hdg u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [(hdg u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).deriv]
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hle : 1 - z ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hnum : 0 ≤ 2 * u ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hu.1) _)
      have := div_le_div_of_nonneg_left hnum h1z2 hle
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgz : g 0 ≤ g z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hxz : (1 + z) / (1 - z) = x := by
    dsimp [z]
    have hxp : x + 1 ≠ 0 := by linarith
    field_simp [hxp]
    ring
  have : 0 ≤ logAtanhUpper x m - Real.log x := by
    have htmp : 0 ≤ 2 * z ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - z ^ 2)) -
        (Real.log x - logAtanhLower x m) := by
      simpa [g, hg0, hxz, logAtanhLower, z] using hgz
    unfold logAtanhUpper
    linarith
  linarith

lemma logAtanhLowerQ_le_log {q : ℚ} (hq : 1 ≤ q) (m : ℕ) :
    ((logAtanhLowerQ q m : ℚ) : ℝ) ≤ Real.log (q : ℝ) := by
  rw [logAtanhLowerQ_cast]
  exact logAtanhLower_le_log (by exact_mod_cast hq) m

lemma log_le_logAtanhUpperQ {q : ℚ} (hq : 1 ≤ q) (m : ℕ) :
    Real.log (q : ℝ) ≤ ((logAtanhUpperQ q m : ℚ) : ℝ) := by
  rw [logAtanhUpperQ_cast]
  exact log_le_logAtanhUpper (by exact_mod_cast hq) m

/-- Lower bound for `Real.exp x` using Taylor partial sum (for `x ≥ 0`). -/
lemma exp_taylor_lower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- Upper bound for `Real.exp x` via Taylor sum plus geometric remainder for `0 ≤ x < n`. -/
lemma exp_taylor_upper {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : x < (n : ℝ)) :
    Real.exp x ≤ (∑ k ∈ range n, x ^ k / (Nat.factorial k : ℝ)) +
      x ^ n / ((Nat.factorial n : ℝ) * (1 - x / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx hn
  have h1mx : 0 < 1 - x / (n : ℝ) := by
    rw [sub_pos, div_lt_one hnpos]
    exact hn
  have hsum : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable x).hasSum
  have htail : HasSum (fun j : ℕ => x ^ (j + n) / (Nat.factorial (j + n) : ℝ))
      (Real.exp x - ∑ k ∈ range n, x ^ k / (Nat.factorial k : ℝ)) :=
    (hasSum_nat_add_iff' n).2 hsum
  have hgeom : HasSum (fun j : ℕ => (x ^ n / (Nat.factorial n : ℝ)) * (x / (n : ℝ)) ^ j)
      ((x ^ n / (Nat.factorial n : ℝ)) * (1 - x / (n : ℝ))⁻¹) := by
    refine (hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hnpos).2 hn)).mul_left _
  have hle : ∀ j : ℕ, x ^ (j + n) / (Nat.factorial (j + n) : ℝ) ≤
      (x ^ n / (Nat.factorial n : ℝ)) * (x / (n : ℝ)) ^ j := by
    intro j
    rw [pow_add, mul_comm (x ^ j) (x ^ n), div_pow]
    have hfac : (Nat.factorial n : ℝ) * ((n : ℝ) ^ j) ≤ (Nat.factorial (j + n) : ℝ) := by
      clear hsum htail hgeom hn h1mx hx
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
        push_cast
        have h1 : (n : ℝ) ≤ (j + n + 1 : ℝ) := by linarith
        have h2 : (0 : ℝ) ≤ (Nat.factorial (j + n) : ℝ) := by positivity
        nlinarith
    have hfac_pos : 0 < (Nat.factorial n : ℝ) * ((n : ℝ) ^ j) := by positivity
    calc x ^ n * x ^ j / (Nat.factorial (j + n) : ℝ)
        ≤ x ^ n * x ^ j / ((Nat.factorial n : ℝ) * (n : ℝ) ^ j) :=
          div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
      _ = (x ^ n / (Nat.factorial n : ℝ)) * (x ^ j / (n : ℝ) ^ j) := by ring
  have hres := hasSum_le hle htail hgeom
  rw [← div_eq_mul_inv, div_div] at hres
  linarith

/-- Rational-power upper comparison via integer powers. -/
lemma rpow_div_le_of_pow_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    {a b : ℕ} (hb : 0 < b) (h : x ^ a ≤ q ^ b) :
    x ^ ((a : ℝ) / (b : ℝ)) ≤ q := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : (x ^ ((a : ℝ) / (b : ℝ))) ^ (b : ℝ) ≤ q ^ (b : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hb_pos),
      Real.rpow_natCast, Real.rpow_natCast]
    exact h
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hq hb_pos).mp h1

/-- Rational-power lower comparison via integer powers. -/
lemma le_rpow_div_of_le_pow {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    {a b : ℕ} (hb : 0 < b) (h : q ^ b ≤ x ^ a) :
    q ≤ x ^ ((a : ℝ) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : q ^ (b : ℝ) ≤ (x ^ ((a : ℝ) / (b : ℝ))) ^ (b : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hb_pos),
      Real.rpow_natCast, Real.rpow_natCast]
    exact h
  exact (Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx _) hb_pos).mp h1

end EqualSumsRandomSets
