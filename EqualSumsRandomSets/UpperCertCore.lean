import EqualSumsRandomSets.BooleanAffineForms
import EqualSumsRandomSets.LogBounds

/-!
# Upper-Bound Kernel-Certificate Core Infrastructure

Provides pure computable `ℕ`/`ℤ` checkers (100% kernel `decide`-compatible, zero `native_decide`)
and their rigorous soundness proofs connecting back to `ℝ` and `BooleanAffineForms`:

1. `expLowerNat` and `expLowerNat_le_exp`: pure `ℕ` Taylor + repeated-squaring lower bound
   on `Q * exp(num / den)`.
2. `checkLogcapTable` and `log_le_of_checkLogcapTable`: rational upper bounds on `log n`.
3. `finEntropy_le_log_card`, `finEntropy_pushforward_of_inj`, `finEntropy_pushforward_of_fiber_eq`.
4. `checkVarCert` and `variational_of_checkVarCert`: pure `ℕ` variational partition-function
   verifier proving `5 * H(p) + ∑_j w_j H((π_j)_* p) ≤ u / U_CAP` (`w_j ∈ {3, 5}`).
5. Bitmask encoding of `{0, 1}^d` (`finToPoint`, `pointToNat`, `maskToFinset`, `finsetToMask`),
   `B_d` hypercube symmetry on bitmasks (`applySymmMask`), normal-vector degeneracy checker
   (`checkNormal`), and exact `ℤ`-adjugate Boolean-affine-form completeness checker (`checkAdjugate`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Scales and Pure `ℕ` Exponential Lower Bound -/

def U_CAP : ℕ := 10000000
def D_INV : ℕ := 1000000000
def Q_EXP : ℕ := 1000000000000

lemma U_CAP_pos : 0 < U_CAP := by unfold U_CAP; norm_num
lemma D_INV_pos : 0 < D_INV := by unfold D_INV; norm_num
lemma Q_EXP_pos : 0 < Q_EXP := by unfold Q_EXP; norm_num

/-- Structurally-recursive binary-search `log2` (only 8 steps for all `n < 2^256`, zero well-founded
recursion in Lean 4's kernel!). Falls back to `Nat.log2 n` for `n ≥ 2^256`. -/
def fastLog2Aux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | shift + 1, lo =>
    let step := 2 ^ shift
    if 2 ^ (lo + step) ≤ n then fastLog2Aux n shift (lo + step)
    else fastLog2Aux n shift lo

def fastLog2 (n : ℕ) : ℕ :=
  if n < 2 ^ 256 then fastLog2Aux n 8 0 else Nat.log2 n

private lemma fastLog2Aux_spec (n : ℕ) :
    ∀ (s lo : ℕ), 2 ^ lo ≤ n → n < 2 ^ (lo + 2 ^ s) →
      2 ^ fastLog2Aux n s lo ≤ n ∧ n < 2 ^ (fastLog2Aux n s lo + 1) := by
  intro s
  induction s with
  | zero => intro lo h1 h2; simpa [fastLog2Aux] using ⟨h1, h2⟩
  | succ s ih =>
    intro lo h1 h2
    unfold fastLog2Aux
    dsimp only
    split_ifs with hle
    · refine ih (lo + 2 ^ s) hle ?_
      have heq : lo + 2 ^ s + 2 ^ s = lo + 2 ^ (s + 1) := by rw [pow_succ]; ring
      rwa [heq]
    · exact ih lo h1 (Nat.lt_of_not_ge hle)

lemma fastLog2_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ fastLog2 n ≤ n ∧ n < 2 ^ (fastLog2 n + 1) := by
  unfold fastLog2
  split_ifs with hlt
  · exact fastLog2Aux_spec n 8 0 (by simpa using hn) (by simpa using hlt)
  · have hne : n ≠ 0 := by omega
    exact ⟨Nat.log2_self_le hne, (Nat.log2_lt hne).mp (Nat.lt_succ_self _)⟩

lemma fastLog2_eq_log2 (n : ℕ) : fastLog2 n = Nat.log2 n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · obtain ⟨h1, h2⟩ := fastLog2_spec (by omega : 1 ≤ n)
    have hle : fastLog2 n ≤ Nat.log2 n := (Nat.le_log2 h0).mpr h1
    have hlt : Nat.log2 n < fastLog2 n + 1 := (Nat.log2_lt h0).mpr h2
    omega

/-- Structurally recursive pure-`ℕ` Taylor accumulation for `S * ∑_{i=0}^K (num/den')^i / i!`. -/
def expTaylorLoop (num den' : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, k, term, acc =>
    let term' := (term * num) / (den' * (k + 1))
    expTaylorLoop num den' rem (k + 1) term' (acc + term')

/-- Repeated squaring at scale `Q`: `v ↦ floor(v^2 / Q)` applied `j` times. -/
def expSquareLoop (Q : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | j + 1, v => expSquareLoop Q j ((v * v) / Q)

/-- Computable `ℕ` lower bound on `Q * exp(num / den)`. -/
def expLowerNat (num den Q : ℕ) : ℕ :=
  let j := if num ≤ den then 0 else fastLog2 (num / den) + 1
  let den' := den * 2 ^ j
  let S := Q * 100
  let acc := expTaylorLoop num den' 35 0 S S
  expSquareLoop Q j (acc / 100)

private lemma expTaylorLoop_le (num den' S : ℕ) (hden : 0 < den') :
    ∀ (rem k term acc : ℕ),
      (term : ℝ) ≤ (S : ℝ) * ((num : ℝ) / (den' : ℝ)) ^ k / (Nat.factorial k : ℝ) →
      (acc : ℝ) ≤ (S : ℝ) * ∑ i ∈ Finset.range (k + 1),
        ((num : ℝ) / (den' : ℝ)) ^ i / (Nat.factorial i : ℝ) →
      (expTaylorLoop num den' rem k term acc : ℝ) ≤
        (S : ℝ) * ∑ i ∈ Finset.range (k + rem + 1),
          ((num : ℝ) / (den' : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
  intro rem
  induction rem with
  | zero => intro k term acc _ hacc; simpa [expTaylorLoop] using hacc
  | succ rem ih =>
    intro k term acc hterm hacc
    have hd_pos : (0 : ℝ) < (den' * (k + 1) : ℕ) := by positivity
    have hterm' : (((term * num) / (den' * (k + 1)) : ℕ) : ℝ) ≤
        (S : ℝ) * ((num : ℝ) / (den' : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      have hdiv : (((term * num) / (den' * (k + 1)) : ℕ) : ℝ) ≤
          ((term * num : ℕ) : ℝ) / ((den' * (k + 1) : ℕ) : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self (term * num) (den' * (k + 1))
      refine hdiv.trans ?_
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hden_pos : (0 : ℝ) < (den' : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      calc ((term * num : ℕ) : ℝ) / ((den' * (k + 1) : ℕ) : ℝ)
          = (term : ℝ) * ((num : ℝ) / (den' : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hden_pos.ne', hk1_pos.ne']
        _ ≤ ((S : ℝ) * ((num : ℝ) / (den' : ℝ)) ^ k / (Nat.factorial k : ℝ)) *
              ((num : ℝ) / (den' : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
            gcongr
        _ = (S : ℝ) * ((num : ℝ) / (den' : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [hfac, pow_succ]; field_simp [hden_pos.ne', hk1_pos.ne', hfac_pos.ne']
    have hacc' : ((acc + (term * num) / (den' * (k + 1)) : ℕ) : ℝ) ≤
        (S : ℝ) * ∑ i ∈ Finset.range (k + 1 + 1),
          ((num : ℝ) / (den' : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
      rw [Nat.cast_add, Finset.sum_range_succ, mul_add (S : ℝ)]
      have h1 : (S : ℝ) * (((num : ℝ) / (den' : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
          (S : ℝ) * ((num : ℝ) / (den' : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring
      rw [h1]; exact add_le_add hacc hterm'
    have hrec := ih (k + 1) ((term * num) / (den' * (k + 1))) (acc + (term * num) / (den' * (k + 1)))
      hterm' hacc'
    simpa [expTaylorLoop, show k + 1 + rem + 1 = k + (rem + 1) + 1 by omega] using hrec

private lemma expSquareLoop_le (Q : ℕ) (hQ : 0 < Q) :
    ∀ (j v : ℕ) (y : ℝ), (v : ℝ) ≤ (Q : ℝ) * Real.exp y →
      (expSquareLoop Q j v : ℝ) ≤ (Q : ℝ) * Real.exp ((2 : ℝ) ^ j * y) := by
  intro j
  induction j with
  | zero => intro v y hv; simpa [expSquareLoop] using hv
  | succ j ih =>
    intro v y hv
    have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hv' : (((v * v) / Q : ℕ) : ℝ) ≤ (Q : ℝ) * Real.exp (2 * y) := by
      have hdiv : (((v * v) / Q : ℕ) : ℝ) ≤ ((v * v : ℕ) : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ hQpos]; exact_mod_cast Nat.div_mul_le_self (v * v) Q
      refine hdiv.trans ?_
      have hsq : ((v * v : ℕ) : ℝ) ≤ ((Q : ℝ) * Real.exp y) * ((Q : ℝ) * Real.exp y) := by
        push_cast; exact mul_le_mul hv hv (Nat.cast_nonneg v) (by positivity)
      calc ((v * v : ℕ) : ℝ) / (Q : ℝ)
          ≤ ((Q : ℝ) * Real.exp y * ((Q : ℝ) * Real.exp y)) / (Q : ℝ) := by gcongr
        _ = (Q : ℝ) * (Real.exp y * Real.exp y) := by field_simp [hQpos.ne']
        _ = (Q : ℝ) * Real.exp (2 * y) := by rw [← Real.exp_add, two_mul]
    have hrec := ih ((v * v) / Q) (2 * y) hv'
    simpa [expSquareLoop, pow_succ, mul_assoc, mul_comm (2 : ℝ)] using hrec

/-- Soundness of `expLowerNat`: `(expLowerNat num den Q : ℝ) ≤ Q * exp(num / den)`. -/
theorem expLowerNat_le_exp {num den Q : ℕ} (hden : 0 < den) (hQ : 0 < Q) :
    (expLowerNat num den Q : ℝ) ≤ (Q : ℝ) * Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expLowerNat
  set j := if num ≤ den then 0 else fastLog2 (num / den) + 1
  set den' := den * 2 ^ j
  have hden' : 0 < den' := Nat.mul_pos hden (Nat.pos_of_ne_zero (by positivity))
  have ht := expTaylorLoop_le num den' (Q * 100) hden' 35 0 (Q * 100) (Q * 100)
    (by simp) (by simp)
  have hexp : ∑ i ∈ Finset.range 36, ((num : ℝ) / (den' : ℝ)) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp ((num : ℝ) / (den' : ℝ)) :=
    exp_taylor_lower (by positivity) 36
  have hacc_le : (expTaylorLoop num den' 35 0 (Q * 100) (Q * 100) : ℝ) ≤
      ((Q * 100 : ℕ) : ℝ) * Real.exp ((num : ℝ) / (den' : ℝ)) :=
    ht.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hv0 : (((expTaylorLoop num den' 35 0 (Q * 100) (Q * 100)) / 100 : ℕ) : ℝ) ≤
      (Q : ℝ) * Real.exp ((num : ℝ) / (den' : ℝ)) := by
    have hdiv : (((expTaylorLoop num den' 35 0 (Q * 100) (Q * 100)) / 100 : ℕ) : ℝ) ≤
        (expTaylorLoop num den' 35 0 (Q * 100) (Q * 100) : ℝ) / 100 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
      exact_mod_cast Nat.div_mul_le_self _ 100
    refine hdiv.trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
    calc (expTaylorLoop num den' 35 0 (Q * 100) (Q * 100) : ℝ)
        ≤ ((Q * 100 : ℕ) : ℝ) * Real.exp ((num : ℝ) / (den' : ℝ)) := hacc_le
      _ = (Q : ℝ) * Real.exp ((num : ℝ) / (den' : ℝ)) * 100 := by push_cast; ring
  have hsq := expSquareLoop_le Q hQ j _ ((num : ℝ) / (den' : ℝ)) hv0
  have harg : (2 : ℝ) ^ j * ((num : ℝ) / (den' : ℝ)) = (num : ℝ) / (den : ℝ) := by
    dsimp only [den']; push_cast
    have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hd : (den : ℝ) ≠ 0 := by positivity
    field_simp [h2, hd]
  rwa [harg] at hsq

/-! ## 2. Computable Log-Cap Table & Basic Entropy Helpers -/

/-- Check that every `1 ≤ n < tbl.size` satisfies `n * Q_EXP ≤ expLowerNat tbl[n] U_CAP Q_EXP`. -/
def checkLogcapTable (tbl : Array ℕ) : Bool :=
  (List.range tbl.size).all fun n =>
    if n == 0 then true
    else n * Q_EXP ≤ expLowerNat (tbl.getD n 0) U_CAP Q_EXP

lemma log_le_of_checkLogcapTable {tbl : Array ℕ} (h : checkLogcapTable tbl = true)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < tbl.size) :
    Real.log (n : ℝ) ≤ (tbl.getD n 0 : ℝ) / (U_CAP : ℝ) := by
  have hall := List.all_eq_true.mp h n (List.mem_range.mpr hn2)
  have hne : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
  have h1 : ((n * Q_EXP : ℕ) : ℝ) ≤ (expLowerNat (tbl.getD n 0) U_CAP Q_EXP : ℝ) := by
    exact_mod_cast hall
  have h2 := h1.trans (expLowerNat_le_exp U_CAP_pos Q_EXP_pos)
  have hQpos : (0 : ℝ) < (Q_EXP : ℝ) := by exact_mod_cast Q_EXP_pos
  have h3 : (n : ℝ) ≤ Real.exp ((tbl.getD n 0 : ℝ) / (U_CAP : ℝ)) := by
    rw [Nat.cast_mul] at h2
    exact le_of_mul_le_mul_right (by linarith) hQpos
  calc Real.log (n : ℝ) ≤ Real.log (Real.exp ((tbl.getD n 0 : ℝ) / (U_CAP : ℝ))) :=
        Real.log_le_log (by positivity) h3
    _ = (tbl.getD n 0 : ℝ) / (U_CAP : ℝ) := Real.log_exp _

/-- Scale `10^11 = 10000 * U_CAP` for exact binary-reduced `logCapNat`. -/
def S_LOG : ℕ := 100000000000
def LOG2_HI : ℕ := 69314718056

/-- Pure-`ℕ` ceiling loop bounding `S_LOG * 2 * ∑_{j=k}^{k+rem-1} z^(2j+1) / (2j+1)` from above. -/
def logAtanhLoop (n2 d2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let p' := (p * n2 + d2 - 1) / d2
    let acc' := acc + (2 * p' + 2 * k) / (2 * k + 1)
    logAtanhLoop n2 d2 rem (k + 1) p' acc'

/-- Computable `ℕ` upper bound on `U_CAP * Real.log n`, valid unconditionally for ALL `n ≥ 1`. -/
def M_LOG : ℕ := 1073741824

def logCapNat (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let e := fastLog2 n
    let p2 := 2 ^ e
    let q := (n * M_LOG + p2 - 1) / p2
    let num := q - M_LOG
    let den := q + M_LOG
    let p0 := (S_LOG * num + den - 1) / den
    let acc := logAtanhLoop (num * num) (den * den) 10 1 p0 (2 * p0)
    let tot := e * LOG2_HI + acc + 1
    (tot + 9999) / 10000

private lemma nat_ceil_div_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod
    omega
  exact_mod_cast hnat

private lemma log_two_le_LOG2_HI : Real.log 2 ≤ (LOG2_HI : ℝ) / (S_LOG : ℝ) := by
  have hnat : 2 * (10 ^ 16) ≤ expLowerNat LOG2_HI S_LOG (10 ^ 16) := by decide
  have h1 : ((2 * (10 ^ 16) : ℕ) : ℝ) ≤ (expLowerNat LOG2_HI S_LOG (10 ^ 16) : ℝ) := by
    exact_mod_cast hnat
  have h2 := h1.trans (expLowerNat_le_exp (num := LOG2_HI) (den := S_LOG) (Q := 10 ^ 16)
    (by unfold S_LOG; norm_num) (by positivity))
  have hQpos : (0 : ℝ) < ((10 ^ 16 : ℕ) : ℝ) := by positivity
  have h3 : (2 : ℝ) ≤ Real.exp ((LOG2_HI : ℝ) / (S_LOG : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    exact le_of_mul_le_mul_right (by linarith) hQpos
  calc Real.log 2 ≤ Real.log (Real.exp ((LOG2_HI : ℝ) / (S_LOG : ℝ))) :=
        Real.log_le_log (by norm_num) h3
    _ = (LOG2_HI : ℝ) / (S_LOG : ℝ) := Real.log_exp _

private lemma logAtanhLoop_ge (num den : ℕ) (hden : 0 < den) :
    ∀ (rem k p acc : ℕ),
      (S_LOG : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (2 * k - 1) ≤ (p : ℝ) →
      1 ≤ k →
      (S_LOG : ℝ) * (2 * ∑ i ∈ Finset.range k,
          ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ (acc : ℝ) →
      (S_LOG : ℝ) * (2 * ∑ i ∈ Finset.range (k + rem),
          ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
        (logAtanhLoop (num * num) (den * den) rem k p acc : ℝ) := by
  intro rem
  induction rem with
  | zero => intro k p acc _ _ hacc; simpa [logAtanhLoop] using hacc
  | succ rem ih =>
    intro k p acc hp hk hacc
    set z : ℝ := (num : ℝ) / (den : ℝ)
    have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    have hd2 : 0 < den * den := Nat.mul_pos hden hden
    have hp' : (S_LOG : ℝ) * z ^ (2 * (k + 1) - 1) ≤ (((p * (num * num) + den * den - 1) / (den * den) : ℕ) : ℝ) := by
      have hceil := nat_ceil_div_ge (p * (num * num)) (den * den) hd2
      have hpow : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [hpow, pow_add]
      have hz2_nn : 0 ≤ z ^ 2 := by positivity
      calc (S_LOG : ℝ) * (z ^ (2 * k - 1) * z ^ 2)
          = ((S_LOG : ℝ) * z ^ (2 * k - 1)) * z ^ 2 := by ring
        _ ≤ (p : ℝ) * z ^ 2 := mul_le_mul_of_nonneg_right hp hz2_nn
        _ = ((p * (num * num) : ℕ) : ℝ) / ((den * den : ℕ) : ℝ) := by
            dsimp only [z]; push_cast; field_simp [hdenr.ne']
        _ ≤ _ := hceil
    set p' : ℕ := (p * (num * num) + den * den - 1) / (den * den)
    have h2k1 : 0 < 2 * k + 1 := by omega
    have hterm : (S_LOG : ℝ) * (2 * (z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) ≤
        (((2 * p' + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by
      have hceil := nat_ceil_div_ge (2 * p') (2 * k + 1) h2k1
      have h2k1r : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hexp] at hp'
      have hnum : (S_LOG : ℝ) * (2 * z ^ (2 * k + 1)) ≤ ((2 * p' : ℕ) : ℝ) := by
        push_cast; linarith
      calc (S_LOG : ℝ) * (2 * (z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
          = ((S_LOG : ℝ) * (2 * z ^ (2 * k + 1))) / ((2 * k + 1 : ℕ) : ℝ) := by ring
        _ ≤ ((2 * p' : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum h2k1r.le
        _ ≤ (((2 * p' + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by
            have heq : 2 * p' + (2 * k + 1) - 1 = 2 * p' + 2 * k := by omega
            rwa [heq] at hceil
    have hacc' : (S_LOG : ℝ) * (2 * ∑ i ∈ Finset.range (k + 1), z ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤
        ((acc + (2 * p' + 2 * k) / (2 * k + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, mul_add, Nat.cast_add (m := acc)]
      linarith
    have hstep := ih (k + 1) p' (acc + (2 * p' + 2 * k) / (2 * k + 1)) hp' (by omega) hacc'
    have heq : k + 1 + rem = k + (rem + 1) := by omega
    rw [heq] at hstep
    exact hstep

private lemma log_le_logCapNat_aux {n e M q num den p0 acc tot : ℕ}
    (hn : 2 ≤ n) (hM : 0 < M)
    (h2e_le : 2 ^ e ≤ n) (hn_lt : n < 2 ^ (e + 1))
    (hq : q = (n * M + 2 ^ e - 1) / 2 ^ e)
    (hnum : num = q - M) (hden : den = q + M)
    (hp0_def : p0 = (S_LOG * num + den - 1) / den)
    (hacc_def : acc = logAtanhLoop (num * num) (den * den) 10 1 p0 (2 * p0))
    (htot_def : tot = e * LOG2_HI + acc + 1) :
    Real.log (n : ℝ) ≤ (((tot + 9999) / 10000 : ℕ) : ℝ) / (U_CAP : ℝ) := by
  have h2e_pos : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
  have hq_ge : M ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le h2e_pos]
    have : M * 2 ^ e ≤ n * M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h2e_le
    omega
  have hq_le : q ≤ 2 * M := by
    rw [hq, Nat.div_le_iff_le_mul_add_pred h2e_pos]
    have h1 : n ≤ 2 ^ (e + 1) - 1 := by omega
    have h2 : n * M ≤ (2 ^ (e + 1) - 1) * M := Nat.mul_le_mul_right _ h1
    have h3 : (2 ^ (e + 1) - 1) * M = 2 * M * 2 ^ e - M := by
      rw [Nat.sub_mul, one_mul, pow_succ]
      have : 2 ^ e * 2 * M = 2 * M * 2 ^ e := by ring
      rw [this]
    have h4 : M ≤ 2 * M * 2 ^ e := by
      calc M ≤ 2 * M := by omega
        _ = 2 * M * 1 := (mul_one _).symm
        _ ≤ 2 * M * 2 ^ e := Nat.mul_le_mul_left _ h2e_pos
    have hcomm : 2 ^ e * (2 * M) = 2 * M * 2 ^ e := mul_comm _ _
    omega
  have hnat_nq : n * M ≤ q * 2 ^ e := by
    rw [hq]
    have hmod := Nat.div_add_mod (n * M + 2 ^ e - 1) (2 ^ e)
    have hlt := Nat.mod_lt (n * M + 2 ^ e - 1) h2e_pos
    rw [mul_comm] at hmod; omega
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set x : ℝ := (q : ℝ) / (M : ℝ)
  have hn_le_q : (n : ℝ) ≤ (2 : ℝ) ^ e * x := by
    have hcast : (n : ℝ) * (M : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ e := by exact_mod_cast hnat_nq
    dsimp only [x]
    rw [mul_div_assoc', le_div_iff₀ hMr]; linarith
  have hx1 : 1 ≤ x := by dsimp only [x]; rw [one_le_div hMr]; exact_mod_cast hq_ge
  have hlog_n : Real.log (n : ℝ) ≤ (e : ℝ) * Real.log 2 + Real.log x := by
    have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos_2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hpos_x : (0 : ℝ) < x := by linarith
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ e * x) := Real.log_le_log hpos_n hn_le_q
      _ = Real.log ((2 : ℝ) ^ e) + Real.log x := Real.log_mul hpos_2e.ne' hpos_x.ne'
      _ = (e : ℝ) * Real.log 2 + Real.log x := by rw [Real.log_pow]
  have hden_pos : 0 < den := by omega
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hz_eq : (x - 1) / (x + 1) = (num : ℝ) / (den : ℝ) := by
    dsimp only [x]
    rw [hnum, hden, Nat.cast_sub hq_ge, Nat.cast_add]
    have hd_ne : (q : ℝ) + (M : ℝ) ≠ 0 := by linarith [hMr, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    field_simp [hMr.ne', hd_ne]
  set z : ℝ := (num : ℝ) / (den : ℝ)
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hz_le : z ≤ 1 / 3 := by
    dsimp only [z]
    rw [div_le_div_iff₀ hdenr (by norm_num)]
    rw [hnum, hden, Nat.cast_sub hq_ge, Nat.cast_add]
    have hq_le_r : (q : ℝ) ≤ 2 * (M : ℝ) := by
      have : (q : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hq_le
      push_cast at this; exact this
    linarith
  have hlog_x := log_le_logAtanhUpper hx1 11
  unfold logAtanhUpper logAtanhLower at hlog_x
  rw [hz_eq] at hlog_x
  have hp0 : (S_LOG : ℝ) * z ^ (2 * 1 - 1) ≤ (p0 : ℝ) := by
    rw [hp0_def]
    have hceil := nat_ceil_div_ge (S_LOG * num) den hden_pos
    rw [Nat.cast_mul, mul_div_assoc] at hceil
    simpa only [mul_one, Nat.reduceSub, pow_one] using hceil
  have hacc0 : (S_LOG : ℝ) * (2 * ∑ i ∈ Finset.range 1, z ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ≤ ((2 * p0 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_ofNat]
    simp only [mul_one, Nat.reduceSub, pow_one] at hp0
    linarith
  have hloop := logAtanhLoop_ge num den hden_pos 10 1 p0 (2 * p0) hp0 le_rfl hacc0
  rw [← hacc_def] at hloop
  have htail : (S_LOG : ℝ) * (2 * z ^ (2 * 11 + 1) / (((2 * 11 + 1 : ℕ) : ℝ) * (1 - z ^ 2))) ≤ 1 := by
    have hz23 : z ^ 23 ≤ (1 / 3 : ℝ) ^ 23 := pow_le_pow_left₀ hz0 hz_le 23
    have h1z2 : (8 / 9 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
    have hden_ge : (23 : ℝ) * (8 / 9 : ℝ) ≤ (23 : ℝ) * (1 - z ^ 2) := by linarith
    have hnum_le : 2 * z ^ 23 ≤ 2 * (1 / 3 : ℝ) ^ 23 := by linarith
    have hfrac : 2 * z ^ 23 / ((23 : ℝ) * (1 - z ^ 2)) ≤ 2 * (1 / 3 : ℝ) ^ 23 / ((23 : ℝ) * (8 / 9 : ℝ)) := by
      calc 2 * z ^ 23 / ((23 : ℝ) * (1 - z ^ 2))
          ≤ 2 * (1 / 3 : ℝ) ^ 23 / ((23 : ℝ) * (1 - z ^ 2)) :=
            div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ 2 * (1 / 3 : ℝ) ^ 23 / ((23 : ℝ) * (8 / 9 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    have hnum_bound : (S_LOG : ℝ) * (2 * (1 / 3 : ℝ) ^ 23 / ((23 : ℝ) * (8 / 9 : ℝ))) ≤ 1 := by
      unfold S_LOG; norm_num
    have hSL_nn : (0 : ℝ) ≤ (S_LOG : ℝ) := Nat.cast_nonneg _
    calc (S_LOG : ℝ) * (2 * z ^ (2 * 11 + 1) / (((2 * 11 + 1 : ℕ) : ℝ) * (1 - z ^ 2)))
        = (S_LOG : ℝ) * (2 * z ^ 23 / ((23 : ℝ) * (1 - z ^ 2))) := by norm_num
      _ ≤ (S_LOG : ℝ) * (2 * (1 / 3 : ℝ) ^ 23 / ((23 : ℝ) * (8 / 9 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac hSL_nn
      _ ≤ 1 := hnum_bound
  have hSL_pos : (0 : ℝ) < (S_LOG : ℝ) := by unfold S_LOG; norm_num
  have hlog_x_SL : (S_LOG : ℝ) * Real.log x ≤ (acc : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left hlog_x hSL_pos.le
    rw [mul_add] at this
    have h11 : 1 + 10 = 11 := rfl
    rw [h11] at hloop
    linarith
  have hlog2_SL : (S_LOG : ℝ) * ((e : ℝ) * Real.log 2) ≤ (e : ℝ) * (LOG2_HI : ℝ) := by
    have h2 := log_two_le_LOG2_HI
    have h2' : (S_LOG : ℝ) * Real.log 2 ≤ (LOG2_HI : ℝ) := by
      rwa [le_div_iff₀ hSL_pos, mul_comm] at h2
    calc (S_LOG : ℝ) * ((e : ℝ) * Real.log 2)
        = (e : ℝ) * ((S_LOG : ℝ) * Real.log 2) := by ring
      _ ≤ (e : ℝ) * (LOG2_HI : ℝ) := mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _)
  have htot : (S_LOG : ℝ) * Real.log (n : ℝ) ≤ (tot : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_n hSL_pos.le
    rw [mul_add] at hmul
    have hcast : (tot : ℝ) = (e : ℝ) * (LOG2_HI : ℝ) + (acc : ℝ) + 1 := by
      rw [htot_def]; push_cast; ring
    linarith
  have hceil_tot := nat_ceil_div_ge tot 10000 (by norm_num)
  have hU_pos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
  have hSL_eq : (S_LOG : ℝ) = 10000 * (U_CAP : ℝ) := by unfold S_LOG U_CAP; norm_num
  have hstep1 : Real.log (n : ℝ) ≤ ((tot : ℝ) / 10000) / (U_CAP : ℝ) := by
    rw [le_div_iff₀ hU_pos, le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
    nlinarith [htot, hSL_eq]
  have hstep2 : ((tot : ℝ) / 10000) / (U_CAP : ℝ) ≤ (((tot + 9999) / 10000 : ℕ) : ℝ) / (U_CAP : ℝ) :=
    div_le_div_of_nonneg_right hceil_tot hU_pos.le
  exact hstep1.trans hstep2

/-- Soundness of `logCapNat`: `Real.log n ≤ logCapNat n / U_CAP` for EVERY `n ≥ 1`. -/
lemma log_le_logCapNat {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logCapNat n : ℝ) / (U_CAP : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have h1 : n = 1 := by omega
    subst h1; simp [logCapNat]
  · unfold logCapNat
    rw [if_neg hn1]
    have hn2 : 2 ≤ n := by omega
    obtain ⟨h2e_le, hn_lt⟩ := fastLog2_spec hn
    have hM_pos : 0 < M_LOG := by unfold M_LOG; norm_num
    exact log_le_logCapNat_aux (M := M_LOG) (q := (n * M_LOG + 2 ^ fastLog2 n - 1) / 2 ^ fastLog2 n)
      hn2 hM_pos h2e_le hn_lt rfl rfl rfl rfl rfl rfl

/-- Standard upper bound `finEntropy p ≤ Real.log (Fintype.card α)`. -/
lemma finEntropy_le_log_card {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    finEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  have hne : Nonempty α := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : ∑ a : α, p a = 0 := Finset.sum_eq_zero fun a _ => (IsEmpty.false a).elim
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  let q : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
  have hq0 : ∀ a, 0 < q a := fun _ => div_pos one_pos hcard_pos
  have hq1 : ∑ a : α, q a = 1 := by
    simp [q, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hg := gibbs_ineq hp0 hp1 hq0 hq1
  have hrhs : - ∑ a : α, p a * Real.log (q a) = Real.log (Fintype.card α : ℝ) := by
    simp only [q, one_div, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg,
               ← Finset.sum_mul, hp1, one_mul]
  rwa [hrhs] at hg

/-- Pushing forward a distribution along an injective map preserves `finEntropy`. -/
lemma finEntropy_pushforward_of_inj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} {f : α → β} (hf : Function.Injective f) :
    finEntropy (pushforwardLaw p f) = finEntropy p := by
  classical
  unfold finEntropy pushforwardLaw
  have hterm : ∀ b : β,
      shannonTerm (∑ a : α, if f a = b then p a else 0) =
        if h : ∃ a, f a = b then shannonTerm (p h.choose) else 0 := fun b => by
    by_cases h : ∃ a, f a = b
    · rw [dif_pos h]
      rw [Finset.sum_eq_single h.choose]
      · simp [h.choose_spec]
      · intro a _ hne; rw [if_neg]; intro ha; exact hne (hf (ha.trans h.choose_spec.symm))
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [dif_neg h]
      have h0 : ∑ a : α, (if f a = b then p a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => if_neg fun ha => h ⟨a, ha⟩
      rw [h0, shannonTerm, if_pos le_rfl]
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a1 _ a2 _ h => hf h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    rw [dif_pos hex, hf hex.choose_spec]
  · intro b _ hb
    have hnot : ¬ ∃ a, f a = b := fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    rw [dif_neg hnot]

/-- Composition law for `pushforwardLaw`. -/
lemma pushforwardLaw_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (p : α → ℝ) (f : α → β) (g : β → γ) :
    pushforwardLaw (pushforwardLaw p f) g = pushforwardLaw p (g ∘ f) := by
  funext c
  unfold pushforwardLaw
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then p a else 0 else 0) =
      ∑ a : α, if g b = c then (if f a = b then p a else 0) else 0 := fun b => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp [Function.comp]
  · intro b _ hne; simp [hne.symm]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Two maps `f : α → β` and `g : α → γ` with the same fibers induce the exact same
pushforward Shannon entropy for any distribution `p : α → ℝ`. -/
lemma finEntropy_pushforward_of_fiber_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (p : α → ℝ) (f : α → β) (g : α → γ)
    (hfiber : ∀ a1 a2 : α, f a1 = f a2 ↔ g a1 = g a2) :
    finEntropy (pushforwardLaw p f) = finEntropy (pushforwardLaw p g) := by
  classical
  -- Map `Finset.univ.image f ↔ Finset.univ.image g` via fiber representatives!
  have hzero_f : ∀ b : β, b ∉ Finset.univ.image f →
      shannonTerm (pushforwardLaw p f b) = 0 := fun b hb => by
    have h0 : pushforwardLaw p f b = 0 := Finset.sum_eq_zero fun a _ =>
      if_neg fun ha => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    rw [h0, shannonTerm, if_pos le_rfl]
  have hzero_g : ∀ c : γ, c ∉ Finset.univ.image g →
      shannonTerm (pushforwardLaw p g c) = 0 := fun c hc => by
    have h0 : pushforwardLaw p g c = 0 := Finset.sum_eq_zero fun a _ =>
      if_neg fun ha => hc (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    rw [h0, shannonTerm, if_pos le_rfl]
  unfold finEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun b _ hb => hzero_f b hb),
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun c _ hc => hzero_g c hc)]
  -- Bijection `φ : b ∈ image f ↦ g (choose a with f a = b)`
  refine Finset.sum_bij (fun b hb => g (Finset.mem_image.mp hb).choose) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image.mpr ⟨(Finset.mem_image.mp hb).choose, Finset.mem_univ _, rfl⟩
  · intro b1 hb1 b2 hb2 heq
    have h1 := (Finset.mem_image.mp hb1).choose_spec.2
    have h2 := (Finset.mem_image.mp hb2).choose_spec.2
    rw [← h1, ← h2]
    exact (hfiber _ _).mpr heq
  · intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (hfiber _ _).mp (Finset.mem_image.mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)).choose_spec.2
  · intro b hb
    congr 1; unfold pushforwardLaw
    set a0 := (Finset.mem_image.mp hb).choose
    have ha : f a0 = b := (Finset.mem_image.mp hb).choose_spec.2
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : f a = b ↔ g a = g a0 := by
      rw [← ha]; exact hfiber a a0
    by_cases h : f a = b
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]

/-! ## 3. Computable Variational Partition-Function Checker -/

/-- Check one category `(a, y)` of a projection witness of weight `w ∈ {3, 5}` (in fifths). -/
def checkProjEntry (w den a y : ℕ) : Bool :=
  if a == 0 then false
  else if w == 5 then decide (D_INV * den ≤ y * a)
  else if w == 3 then decide (D_INV ^ 5 * den ^ 3 ≤ y ^ 5 * a ^ 3)
  else false

/-- Check an entire projection witness `(labels, w)` against `(aVals, yVals)`. -/
def checkProjWit (numForms : ℕ) (labels : List ℕ) (w : ℕ) (aVals yVals : List ℕ) : Bool :=
  labels.length == numForms &&
  aVals.length == yVals.length &&
  0 < aVals.length &&
  labels.all (fun c => c < aVals.length) &&
  let den := aVals.sum
  (List.zipWith (checkProjEntry w den) aVals yVals).all id

/-- Compute the integer upper bound `∑_{i=0}^{numForms-1} ∏_j yVals_j[labels_j[i]]`. -/
def varUpperSum (numForms : ℕ) (projs : List (List ℕ × ℕ)) (wits : List (List ℕ × List ℕ)) : ℕ :=
  (List.range numForms).foldl (fun acc i =>
    let prod := (List.zip projs wits).foldl (fun p ((labels, _), (_, yVals)) =>
      p * yVals.getD (labels.getD i 0) 0) 1
    acc + prod) 0

/-- Full pure-`ℕ` variational certificate check. -/
def checkVarCert (numForms : ℕ) (projs : List (List ℕ × ℕ))
    (wits : List (List ℕ × List ℕ)) (expVal : ℕ) : Bool :=
  projs.length == wits.length &&
  (List.zipWith (fun (labels, w) (aVals, yVals) => checkProjWit numForms labels w aVals yVals) projs wits).all id &&
  decide (varUpperSum numForms projs wits * Q_EXP ≤ D_INV ^ projs.length * expVal)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, Nat.add_assoc]

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, Nat.mul_assoc]

private lemma list_sum_map_range_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma list_sum_map_range_int (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **Soundness of `checkVarCert`**: if `checkVarCert numForms projs wits expVal = true` and
`(expVal : ℝ) ≤ Q_EXP * exp(u / (5 * U_CAP))`, then for ANY probability distribution `p` on
`Fin numForms` and ANY projections `π_j : Fin numForms → Z j` sharing the exact fibers of
`labels_j`, `5 * H(p) + ∑_j w_j * H((π_j)_* p) ≤ u / U_CAP`. -/
theorem variational_of_checkVarCert {numForms u : ℕ}
    {projs : List (List ℕ × ℕ)} {wits : List (List ℕ × List ℕ)} {expVal : ℕ}
    (hcheck : checkVarCert numForms projs wits expVal = true)
    (hexp : (expVal : ℝ) ≤ (Q_EXP : ℝ) * Real.exp ((u : ℝ) / (5 * (U_CAP : ℝ))))
    {Z : Fin projs.length → Type*} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]
    (π : ∀ j, Fin numForms → Z j)
    (hfiber : ∀ j i1 i2, π j i1 = π j i2 ↔ (projs[j]).1.getD i1.1 0 = (projs[j]).1.getD i2.1 0)
    (p : Fin numForms → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    5 * finEntropy p +
      ∑ j : Fin projs.length,
        ((projs[j]).2 : ℝ) * finEntropy (pushforwardLaw p (π j)) ≤
      (u : ℝ) / (U_CAP : ℝ) := by
  unfold checkVarCert at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hlen, hall_wits⟩, hbound_nat⟩ := hcheck
  have hj_ok : ∀ j : Fin projs.length,
      checkProjWit numForms (projs[j]).1 (projs[j]).2 (wits[j.1]'(hlen ▸ j.2)).1
        (wits[j.1]'(hlen ▸ j.2)).2 = true := fun j => by
    have hmem : checkProjWit numForms (projs[j]).1 (projs[j]).2
        (wits[j.1]'(hlen ▸ j.2)).1 (wits[j.1]'(hlen ▸ j.2)).2 ∈
        List.zipWith (fun (labels, w) (aVals, yVals) => checkProjWit numForms labels w aVals yVals) projs wits := by
      rw [List.mem_iff_getElem]
      refine ⟨j.1, by simp [← hlen, j.2], by simp⟩
    simpa using List.all_eq_true.mp hall_wits _ hmem
  let aLen : Fin projs.length → ℕ := fun j => (wits[j.1]'(hlen ▸ j.2)).1.length
  let aAt : ∀ j : Fin projs.length, Fin (aLen j) → ℕ := fun j c =>
    (wits[j.1]'(hlen ▸ j.2)).1[c.1]'c.2
  have hj_facts : ∀ j : Fin projs.length,
      (projs[j]).1.length = numForms ∧
      aLen j = (wits[j.1]'(hlen ▸ j.2)).2.length ∧
      0 < aLen j ∧
      (∀ i : Fin numForms, (projs[j]).1.getD i.1 0 < aLen j) ∧
      (∀ c : Fin (aLen j), 0 < aAt j c) ∧
      (∀ c : Fin (aLen j),
        (((wits[j.1]'(hlen ▸ j.2)).1.sum : ℝ) / (aAt j c : ℝ)) ^ (((projs[j]).2 : ℝ) / 5) ≤
          ((wits[j.1]'(hlen ▸ j.2)).2.getD c.1 0 : ℝ) / (D_INV : ℝ)) := fun j => by
    have h1 := hj_ok j
    unfold checkProjWit at h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨hl_len, hay_len⟩, hpos_len⟩, hlab_lt⟩, hzip_ok⟩ := h1
    have hlab_i : ∀ i : Fin numForms, (projs[j]).1.getD i.1 0 < aLen j := fun i => by
      have hi_lt : i.1 < (projs[j]).1.length := by omega
      have hget : (projs[j]).1.getD i.1 0 = (projs[j]).1[i.1]'hi_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
      rw [hget]
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hlab_lt _ (List.getElem_mem hi_lt))
    have hc_lt : ∀ c : Fin (aLen j), c.1 < (wits[j.1]'(hlen ▸ j.2)).2.length := fun c => by
      have hc1 : c.1 < (wits[j.1]'(hlen ▸ j.2)).1.length := c.2; omega
    have hentry : ∀ c : Fin (aLen j),
        checkProjEntry (projs[j]).2 (wits[j.1]'(hlen ▸ j.2)).1.sum (aAt j c)
          ((wits[j.1]'(hlen ▸ j.2)).2[c.1]'(hc_lt c)) = true := fun c => by
      have hcy : c.1 < (wits[j.1]'(hlen ▸ j.2)).2.length := hc_lt c
      have hmem : checkProjEntry (projs[j]).2 (wits[j.1]'(hlen ▸ j.2)).1.sum (aAt j c)
            ((wits[j.1]'(hlen ▸ j.2)).2[c.1]'hcy) ∈
          List.zipWith (checkProjEntry (projs[j]).2 (wits[j.1]'(hlen ▸ j.2)).1.sum)
            (wits[j.1]'(hlen ▸ j.2)).1 (wits[j.1]'(hlen ▸ j.2)).2 := by
        rw [List.mem_iff_getElem]
        refine ⟨c.1, by simp [aLen, hcy, c.2], by simp [aAt]⟩
      simpa using List.all_eq_true.mp hzip_ok _ hmem
    have ha_pos : ∀ c : Fin (aLen j), 0 < aAt j c := fun c => by
      have hc := hentry c; unfold checkProjEntry at hc
      by_cases h0 : aAt j c = 0
      · simp [h0] at hc
      · omega
    have hpow : ∀ c : Fin (aLen j),
        (((wits[j.1]'(hlen ▸ j.2)).1.sum : ℝ) / (aAt j c : ℝ)) ^ (((projs[j]).2 : ℝ) / 5) ≤
          ((wits[j.1]'(hlen ▸ j.2)).2.getD c.1 0 : ℝ) / (D_INV : ℝ) := fun c => by
      have hcy : c.1 < (wits[j.1]'(hlen ▸ j.2)).2.length := hc_lt c
      have hc := hentry c; unfold checkProjEntry at hc
      have hne0 : (aAt j c == 0) = false := beq_false_of_ne (ha_pos c).ne'
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hc
      have hy_get : (wits[j.1]'(hlen ▸ j.2)).2.getD c.1 0 = (wits[j.1]'(hlen ▸ j.2)).2[c.1]'hcy := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcy]; rfl
      rw [hy_get]
      set den := (wits[j.1]'(hlen ▸ j.2)).1.sum
      set a := aAt j c
      set y := (wits[j.1]'(hlen ▸ j.2)).2[c.1]'hcy
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos c
      have hDR : (0 : ℝ) < (D_INV : ℝ) := by exact_mod_cast D_INV_pos
      by_cases hw5 : (projs[j]).2 = 5
      · rw [hw5] at hc ⊢
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
        have hR : (D_INV : ℝ) * (den : ℝ) ≤ (y : ℝ) * (a : ℝ) := by exact_mod_cast hc
        have h1 : (5 : ℝ) / 5 = 1 := by norm_num
        rw [Nat.cast_ofNat, h1, Real.rpow_one, div_le_div_iff₀ haR hDR]
        linarith
      · have h5f : ((projs[j]).2 == 5) = false := beq_false_of_ne hw5
        simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hw3 : (projs[j]).2 = 3
        · rw [hw3] at hc ⊢
          simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
          have hR : (D_INV : ℝ) ^ 5 * (den : ℝ) ^ 3 ≤ (y : ℝ) ^ 5 * (a : ℝ) ^ 3 := by exact_mod_cast hc
          have hpow_div : ((den : ℝ) / (a : ℝ)) ^ 3 ≤ ((y : ℝ) / (D_INV : ℝ)) ^ 5 := by
            rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos haR 3) (pow_pos hDR 5)]
            linarith
          exact rpow_div_le_of_pow_le (by positivity) (by positivity) (by norm_num : (0 : ℕ) < 5) hpow_div
        · have h3f : ((projs[j]).2 == 3) = false := beq_false_of_ne hw3
          simp only [h3f, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true] at hc
    exact ⟨hl_len, hay_len, hpos_len, hlab_i, ha_pos, hpow⟩
  let πNat : ∀ j : Fin projs.length, Fin numForms → Fin (aLen j) := fun j i =>
    ⟨(projs[j]).1.getD i.1 0, (hj_facts j).2.2.2.1 i⟩
  let denR : Fin projs.length → ℝ := fun j => ((wits[j.1]'(hlen ▸ j.2)).1.sum : ℝ)
  have hden_pos : ∀ j : Fin projs.length, 0 < denR j := fun j => by
    have hpos_len := (hj_facts j).2.2.1
    have h0 := (hj_facts j).2.2.2.2.1 ⟨0, hpos_len⟩
    have hle : aAt j ⟨0, hpos_len⟩ ≤ (wits[j.1]'(hlen ▸ j.2)).1.sum :=
      List.le_sum_of_mem (List.getElem_mem hpos_len)
    have hpos : 0 < (wits[j.1]'(hlen ▸ j.2)).1.sum := lt_of_lt_of_le h0 hle
    dsimp only [denR]; exact_mod_cast hpos
  let q : ∀ j : Fin projs.length, Fin (aLen j) → ℝ := fun j c => (aAt j c : ℝ) / denR j
  have hq_pos : ∀ j c, 0 < q j c := fun j c =>
    div_pos (by exact_mod_cast (hj_facts j).2.2.2.2.1 c) (hden_pos j)
  have hq_sum : ∀ j, ∑ c : Fin (aLen j), q j c = 1 := fun j => by
    simp only [q, ← Finset.sum_div]
    have hsum_eq : ∑ c : Fin (aLen j), (aAt j c : ℝ) = denR j := by
      dsimp only [denR, aAt, aLen]
      rw [← Nat.cast_sum, Fin.sum_univ_getElem]
    rw [hsum_eq, div_self (hden_pos j).ne']
  have hvar := variational_entropy_le_log_sum p hp0 hp1 πNat
    (fun j => ((projs[j]).2 : ℝ) / 5) (fun _ => by positivity) q hq_pos hq_sum
  have hpush_eq : ∀ j : Fin projs.length,
      finEntropy (pushforwardLaw p (π j)) = finEntropy (pushforwardLaw p (πNat j)) := fun j =>
    finEntropy_pushforward_of_fiber_eq p (π j) (πNat j) fun i1 i2 =>
      (hfiber j i1 i2).trans (Fin.ext_iff (a := πNat j i1) (b := πNat j i2)).symm
  have hpart_le : ∑ i : Fin numForms, ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) ≤
      (varUpperSum numForms projs wits : ℝ) / (D_INV : ℝ) ^ projs.length := by
    have hterm : ∀ i : Fin numForms,
        ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) ≤
          (∏ j : Fin projs.length, ((wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℝ)) /
            (D_INV : ℝ) ^ projs.length := fun i => by
      have hfactor : ∀ j : Fin projs.length,
          (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) ≤
            ((wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℝ) / (D_INV : ℝ) := fun j => by
        have hinv : (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) =
            (denR j / (aAt j (πNat j i) : ℝ)) ^ (((projs[j]).2 : ℝ) / 5) := by
          rw [Real.rpow_neg (hq_pos j (πNat j i)).le, ← Real.inv_rpow (hq_pos j (πNat j i)).le]
          simp [q, inv_div]
        rw [hinv]
        exact (hj_facts j).2.2.2.2.2 (πNat j i)
      calc ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5))
          ≤ ∏ j : Fin projs.length,
              (((wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℝ) / (D_INV : ℝ)) :=
            Finset.prod_le_prod (fun j _ => (Real.rpow_pos_of_pos (hq_pos j (πNat j i)) _).le) fun j _ => hfactor j
        _ = (∏ j : Fin projs.length, ((wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℝ)) /
              (D_INV : ℝ) ^ projs.length := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [← Finset.sum_div] at hsum_le
    refine hsum_le.trans_eq (congrArg (· / (D_INV : ℝ) ^ projs.length) ?_)
    unfold varUpperSum
    rw [foldl_add_eq_sum, zero_add]
    have hnat_eq : ∑ i : Fin numForms,
        ∏ j : Fin projs.length, (wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 =
      ((List.range numForms).map fun i =>
        (List.zip projs wits).foldl (fun p ((labels, _), (_, yVals)) =>
          p * yVals.getD (labels.getD i 0) 0) 1).sum := by
      rw [list_sum_map_range_nat, Fin.sum_univ_eq_sum_range (f := fun i => ∏ j : Fin projs.length, (wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i 0) 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [foldl_mul_eq_prod, one_mul]
      have hlist_eq : (List.zip projs wits).map (fun ((labels, _), (_, yVals)) =>
          yVals.getD (labels.getD i 0) 0) =
        List.ofFn (fun j : Fin projs.length =>
          (wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i 0) 0) := by
        apply List.ext_getElem (by simp [hlen])
        intro k hk1 hk2
        simp [List.getElem_zip]
      rw [hlist_eq, List.prod_ofFn]
    have hcast : ∑ i : Fin numForms,
        ∏ j : Fin projs.length, ((wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℝ) =
      ((∑ i : Fin numForms, ∏ j : Fin projs.length,
        (wits[j.1]'(hlen ▸ j.2)).2.getD ((projs[j]).1.getD i.1 0) 0 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat_eq]
  have hQ_pos : (0 : ℝ) < (Q_EXP : ℝ) := by exact_mod_cast Q_EXP_pos
  have hD_pos : (0 : ℝ) < (D_INV : ℝ) ^ projs.length := pow_pos (by exact_mod_cast D_INV_pos) _
  have hpart_pos : 0 < ∑ i : Fin numForms, ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) := by
    have hne : Nonempty (Fin numForms) := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      have : ∑ i : Fin numForms, p i = 0 := Finset.sum_eq_zero fun i _ => (IsEmpty.false i).elim
      linarith
    exact Finset.sum_pos (fun i _ => Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hq_pos j _) _) Finset.univ_nonempty
  have hpart_exp : ∑ i : Fin numForms, ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5)) ≤
      Real.exp ((u : ℝ) / (5 * (U_CAP : ℝ))) := by
    have hnatR : (varUpperSum numForms projs wits : ℝ) * (Q_EXP : ℝ) ≤
        (D_INV : ℝ) ^ projs.length * (expVal : ℝ) := by exact_mod_cast hbound_nat
    have h1 : (varUpperSum numForms projs wits : ℝ) / (D_INV : ℝ) ^ projs.length ≤
        (expVal : ℝ) / (Q_EXP : ℝ) := by
      rw [div_le_div_iff₀ hD_pos hQ_pos]; linarith
    have h2 : (expVal : ℝ) / (Q_EXP : ℝ) ≤ Real.exp ((u : ℝ) / (5 * (U_CAP : ℝ))) := by
      rw [div_le_iff₀ hQ_pos]; linarith
    exact hpart_le.trans (h1.trans h2)
  have hlog : Real.log (∑ i : Fin numForms, ∏ j : Fin projs.length, (q j (πNat j i)) ^ (-(((projs[j]).2 : ℝ) / 5))) ≤
      (u : ℝ) / (5 * (U_CAP : ℝ)) := by
    calc Real.log _ ≤ Real.log (Real.exp ((u : ℝ) / (5 * (U_CAP : ℝ)))) :=
          Real.log_le_log hpart_pos hpart_exp
      _ = (u : ℝ) / (5 * (U_CAP : ℝ)) := Real.log_exp _
  have hcomb := hvar.trans hlog
  simp_rw [hpush_eq]
  have hmul5 : 5 * (finEntropy p + ∑ j : Fin projs.length, (((projs[j]).2 : ℝ) / 5) * finEntropy (pushforwardLaw p (πNat j))) ≤
      5 * ((u : ℝ) / (5 * (U_CAP : ℝ))) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
  have hlhs_eq : 5 * (finEntropy p + ∑ j : Fin projs.length, (((projs[j]).2 : ℝ) / 5) * finEntropy (pushforwardLaw p (πNat j))) =
      5 * finEntropy p + ∑ j : Fin projs.length, ((projs[j]).2 : ℝ) * finEntropy (pushforwardLaw p (πNat j)) := by
    rw [mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hrhs_eq : 5 * ((u : ℝ) / (5 * (U_CAP : ℝ))) = (u : ℝ) / (U_CAP : ℝ) := by ring
  linarith

/-! ## 4. Hypercube Bitmask Encoding, `B_d` Symmetry, and Adjugate/Normal Checkers -/

/-- Decode an integer `v` into a Boolean point `Fin d → Bool` via its lowest `d` bits. -/
def finToPoint {d : ℕ} (v : ℕ) : Fin d → Bool :=
  fun j => (v >>> j.1) % 2 == 1

/-- Encode a Boolean point `x : Fin d → Bool` as an integer `< 2^d`. -/
def pointToNat {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ j : Fin d, if x j then 2 ^ j.1 else 0

private lemma sum_two_pow_range_lt (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma pointToNat_lt {d : ℕ} (x : Fin d → Bool) : pointToNat x < 2 ^ d := by
  unfold pointToNat
  calc ∑ j : Fin d, (if x j then 2 ^ j.1 else 0)
      ≤ ∑ j : Fin d, 2 ^ j.1 := Finset.sum_le_sum fun j _ => by cases x j <;> simp
    _ = ∑ j ∈ Finset.range d, 2 ^ j := Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) d
    _ < 2 ^ d := sum_two_pow_range_lt d

lemma nat_bit_sum {d : ℕ} (f : Fin d → Bool) (k : Fin d) :
    ((∑ j : Fin d, if f j then 2 ^ j.1 else 0) >>> k.1) % 2 = if f k then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  let sLo := Finset.univ.filter fun j : Fin d => j.1 < k.1
  let sHi := Finset.univ.filter fun j : Fin d => k.1 < j.1
  have hpart : (Finset.univ : Finset (Fin d)) = insert k (sLo ∪ sHi) := by
    ext j; simp only [sLo, sHi, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    by_cases h : j = k
    · exact Or.inl h
    · right; have hne : j.1 ≠ k.1 := fun heq => h (Fin.ext heq); omega
  have hk_not : k ∉ sLo ∪ sHi := by simp [sLo, sHi]
  have hdisj : Disjoint sLo sHi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  rw [hpart, Finset.sum_insert hk_not, Finset.sum_union hdisj]
  have hLo_lt : ∑ j ∈ sLo, (if f j then 2 ^ j.1 else 0) < 2 ^ k.1 := by
    calc ∑ j ∈ sLo, (if f j then 2 ^ j.1 else 0)
        ≤ ∑ j ∈ sLo, 2 ^ j.1 := Finset.sum_le_sum fun j _ => by cases f j <;> simp
      _ = ∑ j ∈ Finset.range k.1, 2 ^ j := by
          refine Finset.sum_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) k.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩) (fun _ _ => rfl)
      _ < 2 ^ k.1 := sum_two_pow_range_lt k.1
  have hHi_dvd : 2 ^ (k.1 + 1) ∣ ∑ j ∈ sHi, (if f j then 2 ^ j.1 else 0) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hgt : k.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    cases f j
    · simp
    · simpa using Nat.pow_dvd_pow 2 hgt
  obtain ⟨q, hq⟩ := hHi_dvd
  rw [hq, show (if f k then 2 ^ k.1 else 0) + (∑ j ∈ sLo, (if f j then 2 ^ j.1 else 0) + 2 ^ (k.1 + 1) * q) =
      ∑ j ∈ sLo, (if f j then 2 ^ j.1 else 0) + 2 ^ k.1 * ((if f k then 1 else 0) + 2 * q) by
    cases f k <;> simp [pow_succ] <;> ring]
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt hLo_lt, zero_add]
  cases f k <;> simp

lemma finToPoint_pointToNat {d : ℕ} (x : Fin d → Bool) :
    finToPoint (pointToNat x) = x := by
  funext k; unfold finToPoint pointToNat; rw [nat_bit_sum]; cases x k <;> rfl

lemma pointToNat_finToPoint {d : ℕ} {v : ℕ} (hv : v < 2 ^ d) :
    pointToNat (finToPoint (d := d) v) = v := by
  induction d generalizing v with
  | zero => simp at hv; simp [pointToNat, hv]
  | succ d ih =>
    have hlo : v / 2 < 2 ^ d := by rw [pow_succ'] at hv; omega
    have hih := ih hlo
    unfold pointToNat finToPoint at hih ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.shiftRight_zero, pow_zero, Fin.val_succ]
    have htail : ∑ i : Fin d, (if (v >>> (i.1 + 1)) % 2 == 1 then 2 ^ (i.1 + 1) else 0) =
        2 * ∑ i : Fin d, (if ((v / 2) >>> i.1) % 2 == 1 then 2 ^ i.1 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hsh : v >>> (i.1 + 1) = (v / 2) >>> i.1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul]
      rw [hsh]; split_ifs <;> simp [pow_succ']
    rw [htail, hih]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

/-- Decode a bitmask `mask < 2^(2^d)` into a finite subset of `Fin d → Bool`. -/
def maskToFinset (d mask : ℕ) : Finset (Fin d → Bool) :=
  ((Finset.range (2 ^ d)).filter (fun v => (mask >>> v) % 2 == 1)).image finToPoint

/-- Encode a finite subset `X ⊆ (Fin d → Bool)` as a bitmask `< 2^(2^d)`. -/
def finsetToMask {d : ℕ} (X : Finset (Fin d → Bool)) : ℕ :=
  ∑ x ∈ X, 2 ^ pointToNat x

lemma mem_maskToFinset {d mask : ℕ} {x : Fin d → Bool} :
    x ∈ maskToFinset d mask ↔ (mask >>> pointToNat x) % 2 = 1 := by
  unfold maskToFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨v, ⟨hv_lt, hv_bit⟩, rfl⟩
    rwa [pointToNat_finToPoint hv_lt]
  · intro hbit
    exact ⟨pointToNat x, ⟨pointToNat_lt x, hbit⟩, finToPoint_pointToNat x⟩

lemma finsetToMask_lt {d : ℕ} (X : Finset (Fin d → Bool)) : finsetToMask X < 2 ^ (2 ^ d) := by
  unfold finsetToMask
  have hsub : X.image pointToNat ⊆ Finset.range (2 ^ d) := fun v hv => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (pointToNat_lt x)
  have hinj : Function.Injective (pointToNat (d := d)) := fun x y h => by
    have := congrArg (finToPoint (d := d)) h
    rwa [finToPoint_pointToNat, finToPoint_pointToNat] at this
  calc ∑ x ∈ X, 2 ^ pointToNat x
      = ∑ v ∈ X.image pointToNat, 2 ^ v := (Finset.sum_image fun x _ y _ h => hinj h).symm
    _ ≤ ∑ v ∈ Finset.range (2 ^ d), 2 ^ v := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ (2 ^ d) := sum_two_pow_range_lt (2 ^ d)

lemma maskToFinset_finsetToMask {d : ℕ} (X : Finset (Fin d → Bool)) :
    maskToFinset d (finsetToMask X) = X := by
  ext x; rw [mem_maskToFinset]
  let f : Fin (2 ^ d) → Bool := fun v => decide (finToPoint v.1 ∈ X)
  have hsum : finsetToMask X = ∑ v : Fin (2 ^ d), if f v then 2 ^ v.1 else 0 := by
    unfold finsetToMask
    have hinj : Function.Injective (pointToNat (d := d)) := fun a b h => by
      have := congrArg (finToPoint (d := d)) h
      rwa [finToPoint_pointToNat, finToPoint_pointToNat] at this
    rw [← Finset.sum_filter (p := fun v : Fin (2 ^ d) => f v = true)]
    refine Finset.sum_bij (fun a _ => ⟨pointToNat a, pointToNat_lt a⟩)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, finToPoint_pointToNat, ha]⟩)
      (fun a1 _ a2 _ h => hinj (congrArg Fin.val h))
      (fun v hv => ⟨finToPoint v.1, by
        have := (Finset.mem_filter.mp hv).2; simpa [f] using this,
        Fin.ext (pointToNat_finToPoint v.2)⟩)
      (fun _ _ => rfl)
  rw [hsum]
  have hbit := nat_bit_sum f ⟨pointToNat x, pointToNat_lt x⟩
  change ((∑ v : Fin (2 ^ d), if f v then 2 ^ v.1 else 0) >>> pointToNat x) % 2 = 1 ↔ x ∈ X
  rw [hbit]
  simp [f, finToPoint_pointToNat]

/-- List of vertices (`< 2^d`) in a bitmask, in ascending order. -/
def maskToPoints (d mask : ℕ) : List ℕ :=
  (List.range (2 ^ d)).filter fun v => (mask >>> v) % 2 == 1

/-- Check an integer normal-vector degeneracy certificate for `mask` in `{0, 1}^d`. -/
def checkNormal (d mask : ℕ) (c0 : ℤ) (c : List ℤ) : Bool :=
  c.length == d &&
  c.any (fun x => x != 0) &&
  (maskToPoints d mask).all fun v =>
    let s := (List.range d).foldl (fun acc j =>
      acc + (if (v >>> j) % 2 == 1 then c.getD j 0 else 0)) c0
    s == 0

theorem boolAffineRank_lt_of_checkNormal {d mask : ℕ} {c0 : ℤ} {c : List ℤ}
    (h : checkNormal d mask c0 c = true) :
    boolAffineRank (maskToFinset d mask) < d := by
  unfold checkNormal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hclen, hany⟩, hall⟩ := h
  obtain ⟨x, hxmem, hxne⟩ := List.any_eq_true.mp hany
  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hxmem
  let cf : Fin d → ℤ := fun j => c.getD j.1 0
  have hne : ∃ j : Fin d, cf j ≠ 0 := by
    refine ⟨⟨j0, hclen ▸ hj0⟩, ?_⟩
    have hget : cf ⟨j0, hclen ▸ hj0⟩ = c[j0]'hj0 := by simp [cf, List.getD_eq_getElem?_getD, hj0]
    rw [hget]; simpa using hxne
  refine boolAffineRank_lt_of_normal (maskToFinset d mask) c0 cf hne fun x hx => ?_
  have hbit := mem_maskToFinset.mp hx
  have hv_mem : pointToNat x ∈ maskToPoints d mask := by
    unfold maskToPoints; rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (pointToNat_lt x), by simp [hbit]⟩
  have hv_zero := List.all_eq_true.mp hall _ hv_mem
  have hfold : ∀ (l : List ℕ) (f : ℕ → ℤ) (init : ℤ),
      l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [List.foldl, ih, add_assoc]
  rw [beq_iff_eq, hfold] at hv_zero
  have hsum_eq : ((List.range d).map fun j =>
      if (pointToNat x >>> j) % 2 = 1 then c.getD j 0 else 0).sum =
      ∑ j : Fin d, cf j * (if x j then 1 else 0) := by
    rw [list_sum_map_range_int, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxj : (pointToNat x >>> j.1) % 2 = if x j then 1 else 0 := by
      unfold pointToNat; exact nat_bit_sum x j
    rw [hxj]; cases x j <;> simp [cf]
  rwa [hsum_eq] at hv_zero

/-- Compute the bitmask of a hypercube symmetry `(σ, flip)` applied to `mask` in `{0, 1}^d`. -/
def applySymmMask {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (mask : ℕ) : ℕ :=
  (maskToPoints d mask).foldl (fun acc v => acc + 2 ^ pointToNat (hypercubeSymm σ flip (finToPoint v))) 0

lemma maskToFinset_applySymmMask {d : ℕ} (σ : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (mask : ℕ) :
    maskToFinset d (applySymmMask σ flip mask) = (maskToFinset d mask).image (hypercubeSymm σ flip) := by
  have hpts_nodup : (maskToPoints d mask).Nodup :=
    (List.nodup_range (n := 2 ^ d)).filter _
  have hpts_finset : ((maskToPoints d mask).toFinset).image (finToPoint (d := d)) = maskToFinset d mask := by
    ext x; unfold maskToFinset maskToPoints
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_range]
  have hsum_eq : applySymmMask σ flip mask = finsetToMask ((maskToFinset d mask).image (hypercubeSymm σ flip)) := by
    unfold applySymmMask finsetToMask
    rw [foldl_add_eq_sum, zero_add, ← hpts_finset, Finset.image_image]
    rw [Finset.sum_image]
    · rw [← List.sum_toFinset _ hpts_nodup]; rfl
    · intro a ha b hb heq
      have ha' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
      have hb' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
      have h1 : finToPoint (d := d) a = finToPoint (d := d) b := (hypercubeSymm σ flip).injective heq
      rw [← pointToNat_finToPoint ha', ← pointToNat_finToPoint hb', h1]
  rw [hsum_eq, maskToFinset_finsetToMask]

/-- Computable exact `ℤ`-adjugate completeness checker for an orbit `mask` in `{0, 1}^d`:
verifies `det ≠ 0`, `∑_r coeffs[i][r] = det`, `∑_r coeffs[i][r] * pts[basisIdx[r]]_j = det * pts[i]_j`,
and that EVERY `ink ∈ {0..2^(d+1)-1}` producing `{0, det}` on all points (and not identically `det`)
has its point-index bitmask listed in `forms`! -/
def checkAdjugate (d mask : ℕ) (basisIdx : List ℕ) (det : ℤ)
    (coeffs : List (List ℤ)) (forms : List ℕ) : Bool :=
  let pts := maskToPoints d mask
  let n := pts.length
  det != 0 &&
  basisIdx.length == d + 1 &&
  basisIdx.all (fun r => r < n) &&
  coeffs.length == n &&
  coeffs.all (fun row => row.length == d + 1) &&
  -- Verify `∑_r coeffs[i][r] = det` and coordinate equations for all `i < n`, `j < d`
  (List.range n).all (fun i =>
    let row := coeffs.getD i []
    let s1 := (List.range (d + 1)).foldl (fun acc r => acc + row.getD r 0) 0
    s1 == det &&
    (List.range d).all fun j =>
      let lhs := (List.range (d + 1)).foldl (fun acc r =>
        let v := pts.getD (basisIdx.getD r 0) 0
        acc + (if (v >>> j) % 2 == 1 then row.getD r 0 else 0)) 0
      let rhs := if ((pts.getD i 0) >>> j) % 2 == 1 then det else 0
      lhs == rhs) &&
  -- Verify every valid `ink ∈ [0, 2^(d+1))` gives a bitmask in `forms` (unless identically `det`)
  let full := (1 <<< n) - 1
  (List.range (2 ^ (d + 1))).all fun ink =>
    let res := (List.range n).foldl (fun (ok, m) i =>
      let row := coeffs.getD i []
      let val := (List.range (d + 1)).foldl (fun acc r =>
        acc + (if (ink >>> r) % 2 == 1 then row.getD r 0 else 0)) 0
      if val == 0 then (ok, m)
      else if val == det then (ok, m + (1 <<< i))
      else (false, m)) (true, 0)
    if res.1 && res.2 != full then forms.contains res.2 else true

/-- Soundness of `checkAdjugate`: every canonical Boolean affine form `f ∈ boolAffineForms (maskToFinset d mask)`
has its point-index bitmask (in `maskToPoints d mask` order) listed in `forms`! -/
theorem boolAffineForms_mask_mem_of_checkAdjugate {d mask : ℕ} {basisIdx : List ℕ}
    {det : ℤ} {coeffs : List (List ℤ)} {forms : List ℕ}
    (h : checkAdjugate d mask basisIdx det coeffs forms = true)
    {f : (Fin d → Bool) → Bool} (hf : f ∈ boolAffineForms (maskToFinset d mask)) :
    let pts := maskToPoints d mask
    let fMask := ∑ i : Fin pts.length, if f (finToPoint pts[i]) then 2 ^ i.1 else 0
    fMask ∈ forms := by
  intro pts fMask
  unfold checkAdjugate at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hdet, hbLen⟩, hbLt⟩, hcLen⟩, hcRows⟩, hEqs⟩, hInks⟩ := h
  set n := pts.length
  let ptsP : List (Fin d → Bool) := pts.map finToPoint
  have hptsP_len : ptsP.length = n := List.length_map _
  have hptsP_toFinset : ptsP.toFinset = maskToFinset d mask := by
    ext x; simp only [ptsP, List.mem_toFinset, List.mem_map, maskToFinset, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range, pts, maskToPoints, List.mem_filter, List.mem_range]
  let bIdx : Fin (d + 1) → Fin ptsP.length := fun r =>
    ⟨basisIdx.getD r.1 0, by
      have hr : r.1 < basisIdx.length := by omega
      have hget : basisIdx.getD r.1 0 = basisIdx[r.1]'hr := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
      rw [hget, hptsP_len]
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hbLt _ (List.getElem_mem hr))⟩
  let cMat : Fin ptsP.length → Fin (d + 1) → ℤ := fun i r => (coeffs.getD i.1 []).getD r.1 0
  have hfold_int : ∀ (l : List ℕ) (g : ℕ → ℤ) (init : ℤ),
      l.foldl (fun acc x => acc + g x) init = init + (l.map g).sum := by
    intro l g; induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [List.foldl, ih, add_assoc]
  have hsum1 : ∀ i : Fin ptsP.length, ∑ r : Fin (d + 1), cMat i r = det := fun i => by
    have hi := List.all_eq_true.mp hEqs i.1 (List.mem_range.mpr (hptsP_len ▸ i.2))
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have h1 := hi.1
    rw [hfold_int, zero_add, list_sum_map_range_int, ← Fin.sum_univ_eq_sum_range] at h1
    exact h1
  have hsumJ : ∀ (i : Fin ptsP.length) (j : Fin d),
      ∑ r : Fin (d + 1), cMat i r * (if ptsP[bIdx r] j then 1 else 0) =
        det * (if ptsP[i] j then 1 else 0) := fun i j => by
    have hi := List.all_eq_true.mp hEqs i.1 (List.mem_range.mpr (hptsP_len ▸ i.2))
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    have hj := List.all_eq_true.mp hi.2 j.1 (List.mem_range.mpr j.2)
    rw [beq_iff_eq, hfold_int, zero_add, list_sum_map_range_int, ← Fin.sum_univ_eq_sum_range] at hj
    have hpts_get : ∀ k (hk : k < n), pts.getD k 0 = pts[k]'hk := fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have hlhs : ∑ r : Fin (d + 1), cMat i r * (if ptsP[bIdx r] j then 1 else 0) =
        ∑ r : Fin (d + 1), if (pts.getD (basisIdx.getD r.1 0) 0 >>> j.1) % 2 = 1 then cMat i r else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hbr_lt : basisIdx.getD r.1 0 < n := hptsP_len ▸ (bIdx r).2
      have hgetP : ptsP[bIdx r] = finToPoint (pts[basisIdx.getD r.1 0]'hbr_lt) := by
        simp [ptsP, bIdx]
      rw [hgetP, hpts_get _ hbr_lt]
      unfold finToPoint
      by_cases hbit : (pts[basisIdx.getD r.1 0]'hbr_lt >>> j.1) % 2 = 1
      · simp
      · simp
    have hrhs : det * (if ptsP[i] j then 1 else 0) =
        if (pts.getD i.1 0 >>> j.1) % 2 = 1 then det else 0 := by
      have hi_lt : i.1 < n := hptsP_len ▸ i.2
      have hgetP : ptsP[i] = finToPoint (pts[i.1]'hi_lt) := by simp [ptsP]
      rw [hgetP, hpts_get _ hi_lt]
      unfold finToPoint
      by_cases hbit : (pts[i.1]'hi_lt >>> j.1) % 2 = 1 <;> simp [hbit]
    rw [hlhs, hrhs]; exact hj
  -- Apply `boolAffineForm_of_adjugate`!
  have hf_aff : IsBoolAffineForm ptsP.toFinset f := hptsP_toFinset ▸ (mem_boolAffineForms.mp hf).2.2
  have hval := boolAffineForm_of_adjugate ptsP bIdx det hdet cMat hsum1 hsumJ hf_aff
  -- Let `ink := ∑ r : Fin (d + 1), if f ptsP[bIdx r] then 2^r else 0 < 2^(d + 1)`
  let inkFn : Fin (d + 1) → Bool := fun r => f ptsP[bIdx r]
  let ink : ℕ := ∑ r : Fin (d + 1), if inkFn r then 2 ^ r.1 else 0
  have hink_lt : ink < 2 ^ (d + 1) := by
    calc ink ≤ ∑ r : Fin (d + 1), 2 ^ r.1 := Finset.sum_le_sum fun r _ => by cases inkFn r <;> simp
      _ = ∑ r ∈ Finset.range (d + 1), 2 ^ r := Fin.sum_univ_eq_sum_range _ _
      _ < 2 ^ (d + 1) := sum_two_pow_range_lt (d + 1)
  have hink_ok := List.all_eq_true.mp hInks ink (List.mem_range.mpr hink_lt)
  -- Show the inner fold computes `(true, fMask)`!
  have hstep_val : ∀ (i : ℕ) (hi : i < n),
      (List.range (d + 1)).foldl (fun acc r =>
        acc + (if (ink >>> r) % 2 = 1 then (coeffs.getD i []).getD r 0 else 0)) 0 =
      if f (finToPoint (pts[i]'hi)) then det else 0 := fun i hi => by
    rw [hfold_int, zero_add, list_sum_map_range_int, ← Fin.sum_univ_eq_sum_range]
    let ii : Fin ptsP.length := ⟨i, hptsP_len.symm ▸ hi⟩
    have hvi := hval ii
    have hpi : ptsP[ii] = finToPoint (pts[i]'hi) := by simp [ptsP, ii]
    rw [hpi] at hvi
    rw [← hvi]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hbit : (ink >>> r.1) % 2 = if inkFn r then 1 else 0 := nat_bit_sum inkFn r
    rw [hbit]; dsimp only [inkFn, cMat, ii]; by_cases hfr : f ptsP[bIdx r] = true <;> simp
  have hfold_res : ∀ (k : ℕ) (hk : k ≤ n),
      (List.range k).foldl (fun x i =>
        if (List.range (d + 1)).foldl (fun acc r =>
            acc + (if (ink >>> r) % 2 = 1 then (coeffs.getD i []).getD r 0 else 0)) 0 = 0 then (x.1, x.2)
        else if (List.range (d + 1)).foldl (fun acc r =>
            acc + (if (ink >>> r) % 2 = 1 then (coeffs.getD i []).getD r 0 else 0)) 0 = det then (x.1, x.2 + (1 <<< i))
        else (false, x.2)) (true, 0) =
      (true, ∑ i ∈ Finset.range k, if h : i < n then (if f (finToPoint (pts[i]'h)) then 2 ^ i else 0) else 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ (n := k), List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, dif_pos (by omega : k < n)]
      rw [hstep_val k (by omega)]
      cases hfk : f (finToPoint (pts[k]'(by omega)))
      · simp
      · simp [hdet, Nat.shiftLeft_eq]
  have hres_n := hfold_res n le_rfl
  have hfMask_eq : (∑ i ∈ Finset.range n, if h : i < n then (if f (finToPoint (pts[i]'h)) then 2 ^ i else 0) else 0) = fMask := by
    dsimp only [fMask]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  rw [hfMask_eq] at hres_n
  have hne_full : fMask ≠ (1 <<< n) - 1 := by
    by_cases hn0 : n = 0
    · exfalso
      have h0lt : 0 < basisIdx.length := by omega
      have := decide_eq_true_eq.mp (List.all_eq_true.mp hbLt _ (List.getElem_mem h0lt))
      omega
    · intro heq
      have hX_ne : (maskToFinset d mask).Nonempty := by
        have h0lt : 0 < n := Nat.pos_of_ne_zero hn0
        refine ⟨finToPoint (pts[0]'h0lt), ?_⟩
        rw [← hptsP_toFinset]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pts[0]'h0lt, List.getElem_mem h0lt, rfl⟩)
      apply (mem_boolAffineForms.mp hf).2.1 hX_ne
      intro y hy
      rw [← hptsP_toFinset, List.mem_toFinset, List.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      by_contra hfalse
      have hfi : f (finToPoint (pts[i]'hi)) = false := Bool.eq_false_iff.mpr hfalse
      have hsum_all : ∑ j : Fin n, 2 ^ j.1 = 2 ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        generalize n = m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hlt : fMask < ∑ j : Fin n, 2 ^ j.1 := by
        apply Finset.sum_lt_sum
        · intro j _; cases f (finToPoint pts[j]) <;> simp
        · refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
          simp [hfi]
      rw [hsum_all] at hlt
      have hsh : (1 <<< n) = 2 ^ n := by simp [Nat.shiftLeft_eq]
      omega
  rw [hres_n] at hink_ok
  simp only [true_and, hne_full, ne_eq, not_false_eq_true, ↓reduceIte] at hink_ok
  exact List.contains_iff_mem.mp hink_ok

end EqualSumsRandomSets
