import EqualSumsRandomSets.UpperCertTables

/-!
# High-Rank (`d ≥ 5`) and Full-Rank Simplex (`d = m - 1`) Upper-Bound Certificates

Verifies by pure kernel `decide` (zero `native_decide`):
1. All 7,486 scalar rank checks for `2 ≤ m ≤ 128` (`scalarCap m 0 128 = scalarCap m 0 100`).
2. All 52 secondary full-rank simplex (`d = m - 1`) rational/exp tests (`highranks.py`), plus
   all non-simplex `5 ≤ d ≤ m - 2` pair checks.
3. All 115 seven-projector `rank ≥ 5` checks (`highranks.py`).
4. All 19 fifteen-projector `rank ≥ 5` checks (`highranks.py`).

Proves the unconditional `d ≥ 5` (and table-fallback) pair, seven-projector, and fifteen-projector
entropy cap theorems from `BooleanAffineForms` and `UpperCertTables`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Kernel-Checked High-Rank Tables (`highranks.py`) -/

def S_SIMPLEX : ℕ := 1000000

/-- Exact 52 rational simplex witnesses `(a, b, target, pLn, pRn)` at denominator `10^6`. -/
def simplexWits : List (ℕ × ℕ × ℤ × ℕ × ℕ) := [
  (1, 5, -14244310, 1000000, 39224),
  (1, 6, -18630737, 1000000, 19371),
  (1, 7, -23405177, 1000000, 9627),
  (1, 8, -23518289, 1000000, 4799),
  (1, 9, -27954421, 1000000, 2396),
  (1, 10, -30677547, 1000000, 1197),
  (1, 11, -33062678, 1000000, 598),
  (1, 13, -36456298, 1000000, 150),
  (1, 14, -37582529, 1000000, 75),
  (1, 15, -38583364, 1000000, 37),
  (2, 4, -10833458, 411256, 87260),
  (2, 5, -16172527, 412767, 42718),
  (2, 6, -19905910, 413498, 21138),
  (2, 7, -24001294, 413858, 10515),
  (2, 8, -24589699, 414036, 5244),
  (2, 9, -28260415, 414125, 2619),
  (2, 10, -30406014, 414169, 1308),
  (2, 12, -33679981, 414203, 327),
  (2, 13, -36379893, 414208, 163),
  (2, 14, -37597241, 414211, 82),
  (3, 3, -9784805, 186924, 186924),
  (3, 4, -14774394, 188918, 89712),
  (3, 5, -19065304, 189851, 43975),
  (3, 6, -23015171, 190302, 21773),
  (3, 7, -26116720, 190524, 10834),
  (3, 8, -27408837, 190634, 5404),
  (3, 9, -30502026, 190689, 2699),
  (3, 11, -35207002, 190730, 674),
  (3, 12, -36116720, 190737, 337),
  (3, 13, -38907749, 190740, 168),
  (4, 4, -17886783, 90775, 90775),
  (4, 5, -23026143, 91272, 44520),
  (4, 6, -25982175, 91512, 22049),
  (4, 7, -29787436, 91630, 10973),
  (4, 8, -30502026, 91689, 5473),
  (4, 10, -35915060, 91733, 1366),
  (4, 11, -38495319, 91740, 683),
  (4, 12, -39496154, 91744, 341),
  (5, 5, -26355178, 44774, 44774),
  (5, 6, -30014922, 44898, 22178),
  (5, 7, -33242656, 44958, 11037),
  (5, 9, -37224681, 45003, 2750),
  (5, 10, -39565408, 45011, 1374),
  (5, 11, -42236784, 45015, 687),
  (6, 6, -32644172, 22240, 22240),
  (6, 8, -37213709, 22286, 5522),
  (6, 9, -40502026, 22294, 2758),
  (6, 10, -42933870, 22297, 1378),
  (7, 7, -39726853, 11084, 11084),
  (7, 8, -39784805, 11092, 5529),
  (7, 9, -44016005, 11096, 2761),
  (8, 8, -39784805, 5533, 5533)
]

/-- Check a single simplex witness against an explicit `expVal` (opaque in soundness proofs!). -/
def checkOneSimplexWithExp (a b : ℕ) (target : ℤ) (pLn pRn expVal : ℕ) : Bool :=
  let nl := 2 ^ a - 2
  let nr := 2 ^ b - 2
  let okL := if nl == 0 then pLn == S_SIMPLEX else 0 < pLn && pLn < S_SIMPLEX
  let okR := if nr == 0 then pRn == S_SIMPLEX else 0 < pRn && pRn < S_SIMPLEX
  let qL := if nl == 0 then 1 else S_SIMPLEX - pLn
  let qR := if nr == 0 then 1 else S_SIMPLEX - pRn
  let den := pLn * pRn * qL * qR
  let num0 := 3 * S_SIMPLEX * S_SIMPLEX * qL * qR
  let num1 := if nl == 0 then 0 else 2 * nl * nl * S_SIMPLEX * S_SIMPLEX * pLn * qR
  let num2 := if nr == 0 then 0 else 2 * nr * nr * S_SIMPLEX * S_SIMPLEX * pRn * qL
  let num3 := if nl == 0 || nr == 0 then 0 else nl * nl * nr * nr * S_SIMPLEX * S_SIMPLEX * pLn * pRn
  let num := num0 + num1 + num2 + num3
  let uZ : ℤ := target + (U_CAP : ℤ) * (2 * (a + b : ℤ) - 3)
  okL && okR && 0 ≤ uZ &&
  decide (num * Q_EXP ≤ den * expVal)

/-- Check a single simplex witness `(a, b, target, pLn, pRn)` using pure `ℕ` arithmetic + `expLowerNat`. -/
def checkOneSimplex (a b : ℕ) (target : ℤ) (pLn pRn : ℕ) : Bool :=
  let uZ : ℤ := target + (U_CAP : ℤ) * (2 * (a + b : ℤ) - 3)
  checkOneSimplexWithExp a b target pLn pRn (expLowerNat uZ.toNat U_CAP Q_EXP)

/-- Verify all 64 `pairCapsList` entries for `d ≥ 5` (both non-simplex `5 ≤ d ≤ m - 2` and simplex `d = m - 1`). -/
def checkHighRankPairs : Bool :=
  pairCapsList.all fun (a, b, target) =>
    let m := a + b
    if m < 6 then true
    else if scalarCapFull m + scalarCapFull a + scalarCapFull b ≤ target then true
    else
      let nonSimplexOk := if 7 ≤ m then scalarCap m 5 (m - 2) + scalarCapFull a + scalarCapFull b ≤ target else true
      let simplexOk := match simplexWits.find? (fun e => e.1 == a && e.2.1 == b) with
        | some (_, _, t', pLn, pRn) => t' == target && checkOneSimplex a b target pLn pRn
        | none => false
      nonSimplexOk && simplexOk

/-- Verify all 123 `sevenCapsList` entries for `d ≥ 5`. -/
def checkHighRankSevens : Bool :=
  sevenCapsList.all fun (a, b, c, d, target) =>
    let m := a + b + c + d
    if m < 6 then true
    else if cap7Fallback a b c d ≤ target then true
    else scalarCap m 5 128 + getPairCap a b + getPairCap c d ≤ target

/-- Verify all 26 `fifteenCapsList` entries for `d ≥ 5`. -/
def checkHighRankFifteens : Bool :=
  fifteenCapsList.all fun ((a1, a2, a3, a4), (b1, b2, b3, b4), target) =>
    let m := a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4
    if m < 6 then true
    else if cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4 ≤ target then true
    else
      5 * scalarCap m 5 128 +
      2 * getPairCap (a1 + a2) (a3 + a4) + 3 * getSevenCap a1 a2 a3 a4 +
      2 * getPairCap (b1 + b2) (b3 + b4) + 3 * getSevenCap b1 b2 b3 b4 ≤ target

/-- Verify scalar cap invariance on `[lo, lo + len)` (`high = 128` equals `high = 100`). -/
def checkScalarRange (lo len : ℕ) : Bool :=
  (List.range len).all fun t =>
    let m := lo + t
    if m < 2 then true else scalarCap m 0 128 == scalarCap m 0 100

set_option maxRecDepth 4096 in
theorem checkHighRankPairs_ok : checkHighRankPairs = true := by decide
set_option maxRecDepth 4096 in
theorem checkHighRankSevens_ok : checkHighRankSevens = true := by decide
theorem checkHighRankFifteens_ok : checkHighRankFifteens = true := by decide
set_option maxRecDepth 4096 in
theorem checkScalar128_a : checkScalarRange 2 60 = true := by decide
set_option maxRecDepth 4096 in
theorem checkScalar128_b : checkScalarRange 62 35 = true := by decide
set_option maxRecDepth 4096 in
theorem checkScalar128_c : checkScalarRange 97 32 = true := by decide

/-! ## 2. Soundness of `checkOneSimplex` and High-Rank (`d ≥ 5`) Pair Theorem -/

private lemma nodeDeficit_eq_sub_of_card_pos {r : ℕ} {X S : Finset (Fin r → Bool)}
    (hSX : S ⊆ X) (hS : 1 ≤ S.card)
    {p : {f // f ∈ boolAffineForms X} → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit hSX p = finEntropy (pushforwardLaw p (restrictForm hSX)) - (boolAffineRank S : ℝ) := by
  unfold nodeDeficit
  split_ifs with h1
  · have hS1 : S.card = 1 := by omega
    have hrank0 : boolAffineRank S = 0 := by
      have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
      have hle := boolAffineRank_le_card_sub_one hpos
      rw [hS1] at hle; omega
    have hcard1 : Fintype.card {f // f ∈ boolAffineForms S} = 1 := by
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hS1
      rw [Fintype.card_coe]
      have hforms : boolAffineForms S = {fun _ => false} := by
        ext f; simp only [mem_boolAffineForms, Finset.mem_singleton]
        constructor
        · rintro ⟨hout, hna, _⟩; funext y
          by_cases hy : y ∈ S
          · have hy0 : y = x0 := by rw [hx0, Finset.mem_singleton] at hy; exact hy
            subst hy0; by_contra hft
            exact hna ⟨y, hy⟩ (fun z hz => by rw [hx0, Finset.mem_singleton] at hz; rw [hz]; exact Bool.eq_true_of_not_eq_false hft)
          · exact hout y hy
        · rintro rfl; exact ⟨fun _ _ => rfl, fun ⟨z, hz⟩ hall => by simpa using hall z hz, ⟨0, 0, fun _ _ => by simp⟩⟩
      rw [hforms]; simp
    have hge0 := finEntropy_nonneg (pushforwardLaw_nonneg hp0 (restrictForm hSX)) (pushforwardLaw_sum_eq_one hp1 _).le
    have hle0 := finEntropy_le_log_card (pushforwardLaw_nonneg hp0 (restrictForm hSX)) (pushforwardLaw_sum_eq_one hp1 _)
    rw [hcard1] at hle0; simp only [Nat.cast_one, Real.log_one] at hle0
    rw [hrank0, Nat.cast_zero]; linarith
  · rfl

private lemma simplex_log_bound_of_checkOneSimplexWithExp
    {a b : ℕ} {target : ℤ} {pLn pRn expVal : ℕ}
    (hcheck : checkOneSimplexWithExp a b target pLn pRn expVal = true)
    (hexp : (expVal : ℝ) ≤ (Q_EXP : ℝ) * Real.exp (((target + (U_CAP : ℤ) * (2 * (a + b : ℤ) - 3)).toNat : ℝ) / (U_CAP : ℝ))) :
    let nl : ℕ := 2 ^ a - 2
    let nr : ℕ := 2 ^ b - 2
    let pL : ℝ := (pLn : ℝ) / (S_SIMPLEX : ℝ)
    let pR : ℝ := (pRn : ℝ) / (S_SIMPLEX : ℝ)
    0 < pL ∧ 0 < pR ∧
    (nl = 0 → pL = 1) ∧ (0 < nl → pL < 1) ∧
    (nr = 0 → pR = 1) ∧ (0 < nr → pR < 1) ∧
    Real.log (3 / (pL * pR) +
      (if nl = 0 then 0 else 2 * (nl : ℝ) ^ 2 / ((1 - pL) * pR)) +
      (if nr = 0 then 0 else 2 * (nr : ℝ) ^ 2 / (pL * (1 - pR))) +
      (if nl = 0 ∨ nr = 0 then 0 else (nl : ℝ) ^ 2 * (nr : ℝ) ^ 2 / ((1 - pL) * (1 - pR)))) ≤
      (target : ℝ) / (U_CAP : ℝ) + (2 * ((a : ℝ) + (b : ℝ)) - 3) := by
  set nl := 2 ^ a - 2
  set nr := 2 ^ b - 2
  unfold checkOneSimplexWithExp at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hokL, hokR⟩, huZ_nonneg⟩, hnat⟩ := hcheck
  have hS_pos_nat : 0 < S_SIMPLEX := by unfold S_SIMPLEX; norm_num
  have hSpos : (0 : ℝ) < (S_SIMPLEX : ℝ) := by exact_mod_cast hS_pos_nat
  have hpL_props : 0 < pLn ∧ (nl = 0 → pLn = S_SIMPLEX) ∧ (0 < nl → pLn < S_SIMPLEX) := by
    by_cases h0 : nl = 0
    · have h0' : 2 ^ a - 2 = 0 := h0
      rw [if_pos h0', beq_iff_eq] at hokL
      exact ⟨by omega, fun _ => hokL, fun h => by omega⟩
    · have h0' : ¬ (2 ^ a - 2 = 0) := h0
      rw [if_neg h0', Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hokL
      exact ⟨hokL.1, fun h => absurd h h0, fun _ => hokL.2⟩
  have hpR_props : 0 < pRn ∧ (nr = 0 → pRn = S_SIMPLEX) ∧ (0 < nr → pRn < S_SIMPLEX) := by
    by_cases h0 : nr = 0
    · have h0' : 2 ^ b - 2 = 0 := h0
      rw [if_pos h0', beq_iff_eq] at hokR
      exact ⟨by omega, fun _ => hokR, fun h => by omega⟩
    · have h0' : ¬ (2 ^ b - 2 = 0) := h0
      rw [if_neg h0', Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hokR
      exact ⟨hokR.1, fun h => absurd h h0, fun _ => hokR.2⟩
  let pL : ℝ := (pLn : ℝ) / (S_SIMPLEX : ℝ)
  let pR : ℝ := (pRn : ℝ) / (S_SIMPLEX : ℝ)
  have hpL0 : 0 < pL := div_pos (by exact_mod_cast hpL_props.1) hSpos
  have hpR0 : 0 < pR := div_pos (by exact_mod_cast hpR_props.1) hSpos
  have hpL1 : nl = 0 → pL = 1 := fun h => by dsimp only [pL]; rw [hpL_props.2.1 h, div_self hSpos.ne']
  have hpL_lt : 0 < nl → pL < 1 := fun h => by
    dsimp only [pL]; rw [div_lt_one hSpos]; exact_mod_cast hpL_props.2.2 h
  have hpR1 : nr = 0 → pR = 1 := fun h => by dsimp only [pR]; rw [hpR_props.2.1 h, div_self hSpos.ne']
  have hpR_lt : 0 < nr → pR < 1 := fun h => by
    dsimp only [pR]; rw [div_lt_one hSpos]; exact_mod_cast hpR_props.2.2 h
  refine ⟨hpL0, hpR0, hpL1, hpL_lt, hpR1, hpR_lt, ?_⟩
  set qL : ℕ := if nl = 0 then 1 else S_SIMPLEX - pLn
  set qR : ℕ := if nr = 0 then 1 else S_SIMPLEX - pRn
  have hqL_pos : (0 : ℝ) < (qL : ℝ) := by
    dsimp only [qL]; by_cases h0 : nl = 0
    · simp [h0]
    · rw [if_neg h0]
      have hlt := hpL_props.2.2 (Nat.pos_of_ne_zero h0)
      exact_mod_cast (by omega : 0 < S_SIMPLEX - pLn)
  have hqR_pos : (0 : ℝ) < (qR : ℝ) := by
    dsimp only [qR]; by_cases h0 : nr = 0
    · simp [h0]
    · rw [if_neg h0]
      have hlt := hpR_props.2.2 (Nat.pos_of_ne_zero h0)
      exact_mod_cast (by omega : 0 < S_SIMPLEX - pRn)
  have hden_pos : (0 : ℝ) < ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
    push_cast; exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hpL_props.1) (by exact_mod_cast hpR_props.1)) hqL_pos) hqR_pos
  have h1mL : nl ≠ 0 → 1 - pL = (qL : ℝ) / (S_SIMPLEX : ℝ) := fun h => by
    have hlt := hpL_props.2.2 (Nat.pos_of_ne_zero h)
    dsimp only [pL, qL]; rw [if_neg h, Nat.cast_sub hlt.le]; field_simp [hSpos.ne']
  have h1mR : nr ≠ 0 → 1 - pR = (qR : ℝ) / (S_SIMPLEX : ℝ) := fun h => by
    have hlt := hpR_props.2.2 (Nat.pos_of_ne_zero h)
    dsimp only [pR, qR]; rw [if_neg h, Nat.cast_sub hlt.le]; field_simp [hSpos.ne']
  set num0 := 3 * S_SIMPLEX * S_SIMPLEX * qL * qR
  set num1 := if nl = 0 then 0 else 2 * nl * nl * S_SIMPLEX * S_SIMPLEX * pLn * qR
  set num2 := if nr = 0 then 0 else 2 * nr * nr * S_SIMPLEX * S_SIMPLEX * pRn * qL
  set num3 := if nl = 0 ∨ nr = 0 then 0 else nl * nl * nr * nr * S_SIMPLEX * S_SIMPLEX * pLn * pRn
  have hfrac_eq :
      (3 / (pL * pR) +
        (if nl = 0 then 0 else 2 * (nl : ℝ) ^ 2 / ((1 - pL) * pR)) +
        (if nr = 0 then 0 else 2 * (nr : ℝ) ^ 2 / (pL * (1 - pR))) +
        (if nl = 0 ∨ nr = 0 then 0 else (nl : ℝ) ^ 2 * (nr : ℝ) ^ 2 / ((1 - pL) * (1 - pR)))) =
      ((num0 + num1 + num2 + num3 : ℕ) : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
    have hpLn_ne : (pLn : ℝ) ≠ 0 := by exact_mod_cast hpL_props.1.ne'
    have hpRn_ne : (pRn : ℝ) ≠ 0 := by exact_mod_cast hpR_props.1.ne'
    have hqL_ne : (qL : ℝ) ≠ 0 := hqL_pos.ne'
    have hqR_ne : (qR : ℝ) ≠ 0 := hqR_pos.ne'
    have ht0 : 3 / (pL * pR) = (num0 : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
      dsimp only [pL, pR, num0]; push_cast; field_simp [hSpos.ne', hpLn_ne, hpRn_ne, hqL_ne, hqR_ne]
    have ht1 : (if nl = 0 then (0 : ℝ) else 2 * (nl : ℝ) ^ 2 / ((1 - pL) * pR)) =
        (num1 : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
      by_cases h0 : nl = 0
      · simp [h0, num1]
      · rw [if_neg h0, h1mL h0]; dsimp only [pR, num1]; rw [if_neg h0]
        push_cast; field_simp [hSpos.ne', hpLn_ne, hpRn_ne, hqL_ne, hqR_ne]
    have ht2 : (if nr = 0 then (0 : ℝ) else 2 * (nr : ℝ) ^ 2 / (pL * (1 - pR))) =
        (num2 : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
      by_cases h0 : nr = 0
      · simp [h0, num2]
      · rw [if_neg h0, h1mR h0]; dsimp only [pL, num2]; rw [if_neg h0]
        push_cast; field_simp [hSpos.ne', hpLn_ne, hpRn_ne, hqL_ne, hqR_ne]
    have ht3 : (if nl = 0 ∨ nr = 0 then (0 : ℝ) else (nl : ℝ) ^ 2 * (nr : ℝ) ^ 2 / ((1 - pL) * (1 - pR))) =
        (num3 : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) := by
      by_cases h0 : nl = 0 ∨ nr = 0
      · rw [if_pos h0]; dsimp only [num3]; rw [if_pos h0]; simp
      · push Not at h0
        rw [if_neg (not_or.mpr h0), h1mL h0.1, h1mR h0.2]; dsimp only [num3]; rw [if_neg (not_or.mpr h0)]
        push_cast; field_simp [hSpos.ne', hpLn_ne, hpRn_ne, hqL_ne, hqR_ne]
    rw [ht0, ht1, ht2, ht3]; push_cast; ring
  rw [hfrac_eq]
  set uZ : ℤ := target + (U_CAP : ℤ) * (2 * (a + b : ℤ) - 3)
  have hu_cast : ((uZ.toNat : ℕ) : ℝ) = (uZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg huZ_nonneg
  have hQpos : (0 : ℝ) < (Q_EXP : ℝ) := by exact_mod_cast Q_EXP_pos
  have hnat_eq : (num0 + num1 + num2 + num3) * Q_EXP ≤ (pLn * pRn * qL * qR) * expVal := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hnat
    exact hnat
  have hnatR : ((num0 + num1 + num2 + num3 : ℕ) : ℝ) * (Q_EXP : ℝ) ≤
      ((pLn * pRn * qL * qR : ℕ) : ℝ) * (expVal : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hnat_eq
    simpa only [Nat.cast_mul] using hcast
  have hdiv_exp : ((num0 + num1 + num2 + num3 : ℕ) : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ) ≤
      Real.exp ((uZ : ℝ) / (U_CAP : ℝ)) := by
    rw [div_le_iff₀ hden_pos, ← hu_cast]
    have h1 := hnatR.trans (mul_le_mul_of_nonneg_left hexp hden_pos.le)
    have h2 : ((num0 + num1 + num2 + num3 : ℕ) : ℝ) * (Q_EXP : ℝ) ≤
        (Real.exp ((uZ.toNat : ℝ) / (U_CAP : ℝ)) * ((pLn * pRn * qL * qR : ℕ) : ℝ)) * (Q_EXP : ℝ) := by
      calc ((num0 + num1 + num2 + num3 : ℕ) : ℝ) * (Q_EXP : ℝ)
          ≤ ((pLn * pRn * qL * qR : ℕ) : ℝ) * ((Q_EXP : ℝ) * Real.exp ((uZ.toNat : ℝ) / (U_CAP : ℝ))) := h1
        _ = (Real.exp ((uZ.toNat : ℝ) / (U_CAP : ℝ)) * ((pLn * pRn * qL * qR : ℕ) : ℝ)) * (Q_EXP : ℝ) := by ring
    exact le_of_mul_le_mul_right h2 hQpos
  have hnum_pos : (0 : ℝ) < ((num0 + num1 + num2 + num3 : ℕ) : ℝ) := by
    have h0 : 0 < num0 := by
      dsimp only [num0]
      have hqL' : 0 < qL := by exact_mod_cast hqL_pos
      have hqR' : 0 < qR := by exact_mod_cast hqR_pos
      positivity
    exact_mod_cast (by omega : 0 < num0 + num1 + num2 + num3)
  have hlog_le : Real.log (((num0 + num1 + num2 + num3 : ℕ) : ℝ) / ((pLn * pRn * qL * qR : ℕ) : ℝ)) ≤
      (uZ : ℝ) / (U_CAP : ℝ) := by
    calc Real.log _ ≤ Real.log (Real.exp ((uZ : ℝ) / (U_CAP : ℝ))) :=
          Real.log_le_log (div_pos hnum_pos hden_pos) hdiv_exp
      _ = (uZ : ℝ) / (U_CAP : ℝ) := Real.log_exp _
  have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
  have huZ_split : (uZ : ℝ) / (U_CAP : ℝ) =
      (target : ℝ) / (U_CAP : ℝ) + (2 * ((a : ℝ) + (b : ℝ)) - 3) := by
    dsimp only [uZ]; push_cast; field_simp [hUpos.ne']
  linarith

private lemma simplex_sub_rank_eq {r : ℕ} {X S : Finset (Fin r → Bool)}
    (hfull : boolAffineRank X = X.card - 1) (hSne : S.Nonempty) (hSX : S ⊆ X) :
    boolAffineRank S = S.card - 1 := by
  apply le_antisymm (boolAffineRank_le_card_sub_one hSne)
  obtain ⟨s0, hs0⟩ := hSne
  have htr_le : vectorSpan ℝ ((X.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) ≤
      vectorSpan ℝ ((S.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) ⊔
      Submodule.span ℝ ((((X \ S).image (fun x => boolToReal x - boolToReal s0) : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha', b, hb', rfl⟩
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have hmem : ∀ x ∈ X, boolToReal x - boolToReal s0 ∈
        vectorSpan ℝ ((S.image boolToReal : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))) ⊔
        Submodule.span ℝ ((((X \ S).image (fun x => boolToReal x - boolToReal s0) : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r)))) := fun x hx => by
      by_cases hxS : x ∈ S
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxS))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs0)))
      · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))))
    show boolToReal xa - boolToReal xb ∈ _
    have heq : boolToReal xa - boolToReal xb = (boolToReal xa - boolToReal s0) - (boolToReal xb - boolToReal s0) := by abel
    rw [heq]; exact Submodule.sub_mem _ (hmem xa hxa) (hmem xb hxb)
  have h1 := (Submodule.finrank_mono htr_le).trans (finrank_sup_le_add _ _)
  have h2 : Module.finrank ℝ (Submodule.span ℝ ((((X \ S).image (fun x => boolToReal x - boolToReal s0) : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))))) ≤ (X \ S).card := by
    have hcard := finrank_span_le_card (R := ℝ) ((((X \ S).image (fun x => boolToReal x - boolToReal s0) : Finset (EuclideanSpace ℝ (Fin r))) : Set (EuclideanSpace ℝ (Fin r))))
    have himg : ((X \ S).image (fun x => boolToReal x - boolToReal s0)).card ≤ (X \ S).card := Finset.card_image_le
    have hcs : ((X \ S).image (fun x => boolToReal x - boolToReal s0) : Set (EuclideanSpace ℝ (Fin r))).toFinset.card =
        ((X \ S).image (fun x => boolToReal x - boolToReal s0)).card := by simp
    omega
  have hsdiff : (X \ S).card = X.card - S.card := Finset.card_sdiff_of_subset hSX
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s0, hs0⟩
  have hSle : S.card ≤ X.card := Finset.card_le_card hSX
  unfold boolAffineRank affineDim at hfull ⊢; omega

private lemma simplex_cap_of_checkOneSimplexWithExp {r : ℕ} {X XL XR : Finset (Fin r → Bool)}
    (hpart : X = XL ∪ XR) (hdisj : Disjoint XL XR)
    (ha : 1 ≤ XL.card) (hb : 1 ≤ XR.card)
    (hfull : boolAffineRank X = X.card - 1)
    {target : ℤ} {pLn pRn expVal : ℕ}
    (hcheck : checkOneSimplexWithExp XL.card XR.card target pLn pRn expVal = true)
    (hexp : (expVal : ℝ) ≤ (Q_EXP : ℝ) * Real.exp (((target + (U_CAP : ℤ) * (2 * (XL.card + XR.card : ℤ) - 3)).toNat : ℝ) / (U_CAP : ℝ)))
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hpart ▸ Finset.subset_union_left) p +
    nodeDeficit (hpart ▸ Finset.subset_union_right) p ≤
      (target : ℝ) / (U_CAP : ℝ) := by
  have hXcard : X.card = XL.card + XR.card := by rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hrXL : boolAffineRank XL = XL.card - 1 :=
    simplex_sub_rank_eq hfull (Finset.card_pos.mp (by omega)) (hpart ▸ Finset.subset_union_left)
  have hrXR : boolAffineRank XR = XR.card - 1 :=
    simplex_sub_rank_eq hfull (Finset.card_pos.mp (by omega)) (hpart ▸ Finset.subset_union_right)
  obtain ⟨hpL0, hpR0, hpL1, hpL_lt, hpR1, hpR_lt, hlog⟩ :=
    simplex_log_bound_of_checkOneSimplexWithExp hcheck hexp
  have hsimp := simplex_pair_entropy_bound hpart hdisj ha hb hfull p hp0 hp1
    ((pLn : ℝ) / (S_SIMPLEX : ℝ)) ((pRn : ℝ) / (S_SIMPLEX : ℝ)) hpL0 hpR0 hpL1 hpL_lt hpR1 hpR_lt
  dsimp only at hsimp
  have htot := hsimp.trans hlog
  have hdim_sum : (boolAffineRank X : ℝ) + (boolAffineRank XL : ℝ) + (boolAffineRank XR : ℝ) =
      2 * ((XL.card : ℝ) + (XR.card : ℝ)) - 3 := by
    rw [hfull, hrXL, hrXR, hXcard]
    have h1 : (1 : ℕ) ≤ XL.card + XR.card := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub ha, Nat.cast_sub hb]; push_cast; ring
  have hndX : nodeDeficit (Finset.Subset.refl X) p = finEntropy p - (boolAffineRank X : ℝ) :=
    nodeDeficit_self (by omega) p
  have hndL := nodeDeficit_eq_sub_of_card_pos (hpart ▸ Finset.subset_union_left) ha hp0 hp1
  have hndR := nodeDeficit_eq_sub_of_card_pos (hpart ▸ Finset.subset_union_right) hb hp0 hp1
  rw [hndX, hndL, hndR]
  have hL_eq : restrictForm (hpart ▸ Finset.subset_union_left) =
      (fun f : {f // f ∈ boolAffineForms X} =>
        (⟨canonForm XL f.1, canonForm_mem_boolAffineForms (by
          obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
          exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_left XR hx)⟩)⟩ :
          {f // f ∈ boolAffineForms XL})) := funext fun _ => Subtype.ext rfl
  have hR_eq : restrictForm (hpart ▸ Finset.subset_union_right) =
      (fun f : {f // f ∈ boolAffineForms X} =>
        (⟨canonForm XR f.1, canonForm_mem_boolAffineForms (by
          obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
          exact ⟨L, c, fun x hx => hLc x (hpart ▸ Finset.mem_union_right XL hx)⟩)⟩ :
          {f // f ∈ boolAffineForms XR})) := funext fun _ => Subtype.ext rfl
  rw [hL_eq, hR_eq]
  linarith [htot, hdim_sum]

/-- Soundness of `checkOneSimplex`: connects the pure `ℕ` witness to `simplex_pair_entropy_bound`. -/
theorem simplex_cap_of_checkOneSimplex {r : ℕ} {X XL XR : Finset (Fin r → Bool)}
    (hpart : X = XL ∪ XR) (hdisj : Disjoint XL XR)
    (ha : 1 ≤ XL.card) (hb : 1 ≤ XR.card)
    (hfull : boolAffineRank X = X.card - 1)
    {target : ℤ} {pLn pRn : ℕ}
    (hcheck : checkOneSimplex XL.card XR.card target pLn pRn = true)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hpart ▸ Finset.subset_union_left) p +
    nodeDeficit (hpart ▸ Finset.subset_union_right) p ≤
      (target : ℝ) / (U_CAP : ℝ) :=
  simplex_cap_of_checkOneSimplexWithExp hpart hdisj ha hb hfull hcheck
    (expLowerNat_le_exp U_CAP_pos Q_EXP_pos) p hp0 hp1

/-- **High-Rank (`d ≥ 5`) and Fallback Pair Cap Theorem**: proves the pair entropy cap whenever
either `5 ≤ boolAffineRank X` OR `lookupPair XL.card XR.card = none` OR `X.card ≤ 1`. -/
theorem highrank_pair_cap_of_d4 (hd4_table : D4TableHyp)
    {r : ℕ} (X XL XR : Finset (Fin r → Bool))
    (hpart : X = XL ∪ XR) (hdisj : Disjoint XL XR) (hsplit : IsValidSplit XL XR)
    (hm128 : X.card ≤ 128)
    (hcase : 5 ≤ boolAffineRank X ∨ lookupPair XL.card XR.card = none ∨ X.card ≤ 1)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hpart ▸ Finset.subset_union_left) p +
    nodeDeficit (hpart ▸ Finset.subset_union_right) p ≤
      (getPairCap XL.card XR.card : ℝ) / (U_CAP : ℝ) := by
  have hXcard : X.card = XL.card + XR.card := by rw [hpart, Finset.card_union_of_disjoint hdisj]
  by_cases hm1 : X.card ≤ 1
  · rw [nodeDeficit_eq_zero_of_le_one _ hm1,
        nodeDeficit_eq_zero_of_le_one _ (by omega : XL.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : XR.card ≤ 1)]
    have h0 : getPairCap XL.card XR.card = 0 := by
      unfold getPairCap
      have : (XL.card == 0 || XR.card == 0) = true := by
        rcases (by omega : XL.card = 0 ∨ XR.card = 0) with h | h <;> simp [h]
      rw [if_pos this]; simp [scalarCapFull, scalarCap, (by omega : XL.card + XR.card ≤ 1)]
    rw [h0]; simp
  · have hm2 : 2 ≤ X.card := by omega
    obtain ⟨ha, hb⟩ := hsplit (by omega)
    have hne0 : (XL.card == 0 || XR.card == 0) = false := by
      simp [beq_false_of_ne (by omega : XL.card ≠ 0), beq_false_of_ne (by omega : XR.card ≠ 0)]
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    have hscX := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.Subset.refl X) hm128 hp0 hp1
    have hscL := scalar_nodeDeficit_full_of_d4 hd4_table (hpart ▸ Finset.subset_union_left) (by omega) hp0 hp1
    have hscR := scalar_nodeDeficit_full_of_d4 hd4_table (hpart ▸ Finset.subset_union_right) (by omega) hp0 hp1
    unfold getPairCap
    rw [if_neg (by simp [hne0])]
    cases hlu : lookupPair XL.card XR.card with
    | none =>
      rw [hXcard] at hscX
      have hadd : ((scalarCapFull (XL.card + XR.card) + scalarCapFull XL.card + scalarCapFull XR.card : ℤ) : ℝ) / (U_CAP : ℝ) =
          (scalarCapFull (XL.card + XR.card) : ℝ) / (U_CAP : ℝ) +
          (scalarCapFull XL.card : ℝ) / (U_CAP : ℝ) + (scalarCapFull XR.card : ℝ) / (U_CAP : ℝ) := by
        push_cast; ring
      rw [hadd]; linarith
    | some target =>
      have hd5 : 5 ≤ boolAffineRank X := by rcases hcase with h | h | h; exact h; rw [hlu] at h; exact absurd h (by simp); omega
      -- Extract the matching entry `(a, b, target) ∈ pairCapsList` where `(a, b) = sortPair XL.card XR.card`!
      have hpair_mem : (sortPair XL.card XR.card |>.1, sortPair XL.card XR.card |>.2, target) ∈ pairCapsList := by
        unfold lookupPair at hlu
        set sp := sortPair XL.card XR.card
        cases hfind : pairCapsList.find? (fun e => e.1 == sp.1 && e.2.1 == sp.2) with
        | none => simp [hfind] at hlu
        | some e =>
          simp only [hfind, Option.some.injEq] at hlu
          have hmem := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          rcases e with ⟨e1, e2, e3⟩
          dsimp only at hpred hlu
          rw [← hpred.1, ← hpred.2, ← hlu]; exact hmem
      have hall := List.all_eq_true.mp checkHighRankPairs_ok _ hpair_mem
      dsimp only at hall
      set a := (sortPair XL.card XR.card).1
      set b := (sortPair XL.card XR.card).2
      have hab_sum : a + b = X.card := by
        dsimp only [a, b, sortPair]; split_ifs <;> omega
      have hrank_le : boolAffineRank X ≤ X.card - 1 := boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega))
      have hm6 : ¬ (a + b < 6) := by omega
      rw [if_neg hm6] at hall
      by_cases htriv : scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b ≤ target
      · have hsum_ab : scalarCapFull a + scalarCapFull b = scalarCapFull XL.card + scalarCapFull XR.card := by
          dsimp only [a, b, sortPair]; split_ifs <;> ring
        have hleR : ((scalarCapFull X.card + scalarCapFull XL.card + scalarCapFull XR.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
            (target : ℝ) / (U_CAP : ℝ) := by
          apply div_le_div_of_nonneg_right _ hUpos.le
          have : scalarCapFull X.card + scalarCapFull XL.card + scalarCapFull XR.card ≤ target := by rw [← hab_sum]; linarith
          exact_mod_cast this
        have hadd : ((scalarCapFull X.card + scalarCapFull XL.card + scalarCapFull XR.card : ℤ) : ℝ) / (U_CAP : ℝ) =
            (scalarCapFull X.card : ℝ) / (U_CAP : ℝ) + (scalarCapFull XL.card : ℝ) / (U_CAP : ℝ) +
            (scalarCapFull XR.card : ℝ) / (U_CAP : ℝ) := by push_cast; ring
        linarith
      · rw [if_neg htriv, Bool.and_eq_true] at hall
        obtain ⟨hnonSimp, hSimp⟩ := hall
        by_cases hfull : boolAffineRank X = X.card - 1
        · -- Full-rank simplex case: extract `(a, b, target, pLn, pRn)` from `simplexWits`!
          cases hsf : simplexWits.find? (fun e => e.1 == a && e.2.1 == b) with
          | none => simp [hsf] at hSimp
          | some e =>
            rcases e with ⟨e1, e2, t', pLn, pRn⟩
            simp only [hsf, Bool.and_eq_true, beq_iff_eq] at hSimp
            have hchk : checkOneSimplex a b target pLn pRn = true := hSimp.2
            by_cases hle : XL.card ≤ XR.card
            · have ha_eq : a = XL.card := by simp [a, sortPair, hle]
              have hb_eq : b = XR.card := by simp [b, sortPair, hle]
              rw [ha_eq, hb_eq] at hchk
              exact simplex_cap_of_checkOneSimplex hpart hdisj ha hb hfull hchk p hp0 hp1
            · have ha_eq : a = XR.card := by simp [a, sortPair, hle]
              have hb_eq : b = XL.card := by simp [b, sortPair, hle]
              rw [ha_eq, hb_eq] at hchk
              have hpart' : X = XR ∪ XL := by rw [Finset.union_comm]; exact hpart
              have hs := simplex_cap_of_checkOneSimplex hpart' hdisj.symm hb ha hfull hchk p hp0 hp1
              linarith
        · -- Non-simplex high rank `5 ≤ d ≤ X.card - 2` (so `X.card ≥ 7`)!
          have hm7 : 7 ≤ a + b := by omega
          simp only [hm7, ↓reduceIte, decide_eq_true_eq] at hnonSimp
          have hsc5 := scalar_nodeDeficit_bound_of_d4 hd4_table (Finset.Subset.refl X) hm128
            (low := 5) (high := X.card - 2) (fun _ => hd5) (fun _ => by omega) hp0 hp1
          have hsum_ab : scalarCapFull a + scalarCapFull b = scalarCapFull XL.card + scalarCapFull XR.card := by
            dsimp only [a, b, sortPair]; split_ifs <;> ring
          have hleR : ((scalarCap X.card 5 (X.card - 2) + scalarCapFull XL.card + scalarCapFull XR.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
              (target : ℝ) / (U_CAP : ℝ) := by
            apply div_le_div_of_nonneg_right _ hUpos.le
            have : scalarCap X.card 5 (X.card - 2) + scalarCapFull XL.card + scalarCapFull XR.card ≤ target := by
              rw [← hab_sum]; linarith
            exact_mod_cast this
          have hadd : ((scalarCap X.card 5 (X.card - 2) + scalarCapFull XL.card + scalarCapFull XR.card : ℤ) : ℝ) / (U_CAP : ℝ) =
              (scalarCap X.card 5 (X.card - 2) : ℝ) / (U_CAP : ℝ) +
              (scalarCapFull XL.card : ℝ) / (U_CAP : ℝ) + (scalarCapFull XR.card : ℝ) / (U_CAP : ℝ) := by push_cast; ring
          linarith

/-! ## 3. Seven-Projector Fallback & High-Rank (`d ≥ 5`) Theorem -/

/-- Soundness of `cap7Fallback` from `D4TableHyp` and `UniversalPairCapHyp`. -/
theorem cap7Fallback_bound (hd4_table : D4TableHyp) (hpair : UniversalPairCapHyp)
    {r : ℕ} (X XL XR X1 X2 X3 X4 : Finset (Fin r → Bool))
    (hX : X = XL ∪ XR) (hXL : XL = X1 ∪ X2) (hXR : XR = X3 ∪ X4)
    (hdLR : Disjoint XL XR) (hd12 : Disjoint X1 X2) (hd34 : Disjoint X3 X4)
    (hsLR : IsValidSplit XL XR) (hs12 : IsValidSplit X1 X2) (hs34 : IsValidSplit X3 X4)
    (hm128 : X.card ≤ 128)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hX ▸ Finset.subset_union_left) p +
    nodeDeficit (hX ▸ Finset.subset_union_right) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) p ≤
      (cap7Fallback X1.card X2.card X3.card X4.card : ℝ) / (U_CAP : ℝ) := by
  have hXLc : XL.card = X1.card + X2.card := by rw [hXL, Finset.card_union_of_disjoint hd12]
  have hXRc : XR.card = X3.card + X4.card := by rw [hXR, Finset.card_union_of_disjoint hd34]
  have hXc : X.card = XL.card + XR.card := by rw [hX, Finset.card_union_of_disjoint hdLR]
  unfold cap7Fallback
  by_cases hmin0 : min (X1.card + X2.card) (X3.card + X4.card) = 0
  · have hbeq : (min (X1.card + X2.card) (X3.card + X4.card) == 0) = true := beq_iff_eq.mpr hmin0
    rw [if_pos hbeq]
    have hX1 : X.card ≤ 1 := by
      by_contra hgt
      obtain ⟨ha, hb⟩ := hsLR (by omega)
      omega
    rw [nodeDeficit_eq_zero_of_le_one _ hX1,
        nodeDeficit_eq_zero_of_le_one _ (by omega : XL.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : XR.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : X1.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : X2.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : X3.card ≤ 1),
        nodeDeficit_eq_zero_of_le_one _ (by omega : X4.card ≤ 1)]
    simp
  · have hbeq : (min (X1.card + X2.card) (X3.card + X4.card) == 0) = false := beq_false_of_ne hmin0
    rw [if_neg (by simp [hbeq])]
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    -- Bound 1 (parent pair + 4 leaves): `getPairCap (a+b) (c+d) + scalar a + scalar b + scalar c + scalar d`
    have hp_top := hpair X XL XR hX hdLR hsLR hm128 p hp0 hp1
    have hs1 := scalar_nodeDeficit_full_of_d4 hd4_table ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) (by omega) hp0 hp1
    have hs2 := scalar_nodeDeficit_full_of_d4 hd4_table ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) (by omega) hp0 hp1
    have hs3 := scalar_nodeDeficit_full_of_d4 hd4_table ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) (by omega) hp0 hp1
    have hs4 := scalar_nodeDeficit_full_of_d4 hd4_table ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) (by omega) hp0 hp1
    -- Bound 2 (root scalar + left pair + right pair): `scalar m + getPairCap a b + getPairCap c d`
    have hsX := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.Subset.refl X) hm128 hp0 hp1
    have hpL := hpair XL X1 X2 hXL hd12 hs12 (by omega)
      (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_left)))
      (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
    have hpR := hpair XR X3 X4 hXR hd34 hs34 (by omega)
      (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_right)))
      (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
    simp only [nodeDeficit_pushforward] at hpL hpR
    rw [hXLc, hXRc] at hp_top
    have hXc4 : X.card = X1.card + X2.card + X3.card + X4.card := by omega
    rw [hXc4] at hsX
    -- The RHS integer equals `min (bound1) (bound2)`!
    set a := X1.card; set b := X2.card; set c := X3.card; set d := X4.card
    set sSum := scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) +
      scalarCapFull a + scalarCapFull b + scalarCapFull c + scalarCapFull d
    set pLoss := scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) - getPairCap (a + b) (c + d)
    set lLoss := scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b - getPairCap a b
    set rLoss := scalarCapFull (c + d) + scalarCapFull c + scalarCapFull d - getPairCap c d
    dsimp only
    by_cases hcmp : pLoss ≤ lLoss + rLoss
    · change _ ≤ ((sSum - max pLoss (lLoss + rLoss) : ℤ) : ℝ) / (U_CAP : ℝ)
      rw [max_eq_right hcmp]
      have hid : sSum - (lLoss + rLoss) = scalarCapFull (a + b + c + d) + getPairCap a b + getPairCap c d := by
        dsimp only [sSum, lLoss, rLoss]; ring
      rw [hid]; push_cast
      have hdiv : ((scalarCapFull (a + b + c + d) : ℝ) + (getPairCap a b : ℝ) + (getPairCap c d : ℝ)) / (U_CAP : ℝ) =
          (scalarCapFull (a + b + c + d) : ℝ) / (U_CAP : ℝ) + (getPairCap a b : ℝ) / (U_CAP : ℝ) +
          (getPairCap c d : ℝ) / (U_CAP : ℝ) := by ring
      rw [hdiv]; linarith
    · change _ ≤ ((sSum - max pLoss (lLoss + rLoss) : ℤ) : ℝ) / (U_CAP : ℝ)
      rw [max_eq_left (le_of_not_ge hcmp)]
      have hid : sSum - pLoss = getPairCap (a + b) (c + d) + scalarCapFull a + scalarCapFull b + scalarCapFull c + scalarCapFull d := by
        dsimp only [sSum, pLoss]; ring
      rw [hid]; push_cast
      have hdiv : ((getPairCap (a + b) (c + d) : ℝ) + (scalarCapFull a : ℝ) + (scalarCapFull b : ℝ) +
          (scalarCapFull c : ℝ) + (scalarCapFull d : ℝ)) / (U_CAP : ℝ) =
          (getPairCap (a + b) (c + d) : ℝ) / (U_CAP : ℝ) + (scalarCapFull a : ℝ) / (U_CAP : ℝ) +
          (scalarCapFull b : ℝ) / (U_CAP : ℝ) + (scalarCapFull c : ℝ) / (U_CAP : ℝ) +
          (scalarCapFull d : ℝ) / (U_CAP : ℝ) := by ring
      rw [hdiv]; linarith

private lemma key7_sum (a b c d : ℕ) :
    (key7 a b c d).1 + (key7 a b c d).2.1 + (key7 a b c d).2.2.1 + (key7 a b c d).2.2.2 = a + b + c + d := by
  dsimp only [key7, sortPair]; split_ifs <;> dsimp only <;> omega

private lemma key7_pair (a b c d : ℕ) :
    getPairCap ((key7 a b c d).1 + (key7 a b c d).2.1) ((key7 a b c d).2.2.1 + (key7 a b c d).2.2.2) =
    getPairCap (a + b) (c + d) := by
  have hsp : ∀ x y, (sortPair x y).1 + (sortPair x y).2 = x + y := fun x y => by
    unfold sortPair; split_ifs <;> omega
  have h1 := hsp a b; have h2 := hsp c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩
  rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
  split_ifs <;> dsimp only
  · rw [h1, h2]
  · rw [h1, h2, getPairCap_comm]

private lemma key7_idem (a b c d : ℕ) :
    key7 (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 = key7 a b c d := by
  have hsp : ∀ x y, x ≤ y → sortPair x y = (x, y) := fun x y h => by simp [sortPair, h]
  have hkey_ord : ∀ a b c d,
      (key7 a b c d).1 ≤ (key7 a b c d).2.1 ∧ (key7 a b c d).2.2.1 ≤ (key7 a b c d).2.2.2 ∧
      ((key7 a b c d).1 < (key7 a b c d).2.2.1 ∨
        ((key7 a b c d).1 = (key7 a b c d).2.2.1 ∧ (key7 a b c d).2.1 ≤ (key7 a b c d).2.2.2)) := by
    intro a b c d; unfold key7 sortPair
    by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d <;> simp only [hab, hcd, ↓reduceIte] <;>
      split_ifs with h <;> dsimp only at h ⊢ <;>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
      omega
  obtain ⟨h1, h2, h3⟩ := hkey_ord a b c d
  set k := key7 a b c d
  unfold key7
  rw [hsp k.1 k.2.1 h1, hsp k.2.2.1 k.2.2.2 h2]
  have hc : (decide (k.1 < k.2.2.1) || (k.1 == k.2.2.1 && decide (k.2.1 ≤ k.2.2.2))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h3
  dsimp only; rw [if_pos hc]

private lemma key7_sortPair_eq (p1 p2 q1 q2 : ℕ) :
    key7 (sortPair p1 p2).1 (sortPair p1 p2).2 (sortPair q1 q2).1 (sortPair q1 q2).2 = key7 p1 p2 q1 q2 := by
  have hsp : ∀ x y, sortPair (sortPair x y).1 (sortPair x y).2 = sortPair x y := fun x y => by
    unfold sortPair; split_ifs <;> first | rfl | (exfalso; omega)
  unfold key7; rw [hsp p1 p2, hsp q1 q2]

private lemma key7_swap_eq (p1 p2 q1 q2 : ℕ) :
    key7 q1 q2 p1 p2 = key7 p1 p2 q1 q2 := by
  unfold key7
  rcases sortPair p1 p2 with ⟨a1, a2⟩
  rcases sortPair q1 q2 with ⟨b1, b2⟩
  dsimp only
  by_cases h1 : (decide (b1 < a1) || (b1 == a1 && decide (b2 ≤ a2))) = true
  · rw [if_pos h1]
    by_cases h2 : (decide (a1 < b1) || (a1 == b1 && decide (a2 ≤ b2))) = true
    · rw [if_pos h2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
      have e1 : b1 = a1 := by omega
      have e2 : b2 = a2 := by omega
      rw [e1, e2]
    · rw [if_neg h2]
  · rw [if_neg h1]
    by_cases h2 : (decide (a1 < b1) || (a1 == b1 && decide (a2 ≤ b2))) = true
    · rw [if_pos h2]
    · exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
      omega

private lemma cap7Fallback_key7 (a b c d : ℕ) :
    cap7Fallback (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 =
    cap7Fallback a b c d := by
  have hsp : ∀ x y, getPairCap (sortPair x y).1 (sortPair x y).2 = getPairCap x y ∧
      (sortPair x y).1 + (sortPair x y).2 = x + y ∧
      scalarCapFull (sortPair x y).1 + scalarCapFull (sortPair x y).2 = scalarCapFull x + scalarCapFull y := fun x y => by
    unfold sortPair; split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨getPairCap_comm y x, add_comm y x, add_comm _ _⟩
  obtain ⟨hPp, hPs, hPsc⟩ := hsp a b
  obtain ⟨hQp, hQs, hQsc⟩ := hsp c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩
  rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at hPp hPs hPsc; rw [hQ] at hQp hQs hQsc
  dsimp only at hPp hPs hPsc hQp hQs hQsc ⊢
  split_ifs
  · dsimp only; unfold cap7Fallback
    rw [hPs, hQs, hPp, hQp]
    split_ifs with h0
    · rfl
    · dsimp only
      have hm : a + b + q1 + q2 = a + b + c + d := by omega
      rw [hm]
      have hs : scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) +
          scalarCapFull p1 + scalarCapFull p2 + scalarCapFull q1 + scalarCapFull q2 =
          scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) +
          scalarCapFull a + scalarCapFull b + scalarCapFull c + scalarCapFull d := by linarith
      have hlr : (scalarCapFull (a + b) + scalarCapFull p1 + scalarCapFull p2 - getPairCap a b) +
          (scalarCapFull (c + d) + scalarCapFull q1 + scalarCapFull q2 - getPairCap c d) =
          (scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b - getPairCap a b) +
          (scalarCapFull (c + d) + scalarCapFull c + scalarCapFull d - getPairCap c d) := by linarith
      rw [hs, hlr]
  · dsimp only; unfold cap7Fallback
    rw [hPs, hQs, hPp, hQp, min_comm (c + d) (a + b)]
    split_ifs with h0
    · rfl
    · dsimp only
      have hm : c + d + p1 + p2 = a + b + c + d := by omega
      have hpc : getPairCap (c + d) (a + b) = getPairCap (a + b) (c + d) := getPairCap_comm _ _
      rw [hm, hpc]
      have hs : scalarCapFull (a + b + c + d) + scalarCapFull (c + d) + scalarCapFull (a + b) +
          scalarCapFull q1 + scalarCapFull q2 + scalarCapFull p1 + scalarCapFull p2 =
          scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) +
          scalarCapFull a + scalarCapFull b + scalarCapFull c + scalarCapFull d := by linarith
      have hp : scalarCapFull (a + b + c + d) + scalarCapFull (c + d) + scalarCapFull (a + b) - getPairCap (a + b) (c + d) =
          scalarCapFull (a + b + c + d) + scalarCapFull (a + b) + scalarCapFull (c + d) - getPairCap (a + b) (c + d) := by ring
      have hlr : (scalarCapFull (c + d) + scalarCapFull q1 + scalarCapFull q2 - getPairCap c d) +
          (scalarCapFull (a + b) + scalarCapFull p1 + scalarCapFull p2 - getPairCap a b) =
          (scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b - getPairCap a b) +
          (scalarCapFull (c + d) + scalarCapFull c + scalarCapFull d - getPairCap c d) := by linarith
      rw [hs, hp, hlr]

private lemma getSevenCap_key7 (a b c d : ℕ) :
    getSevenCap (key7 a b c d).1 (key7 a b c d).2.1 (key7 a b c d).2.2.1 (key7 a b c d).2.2.2 =
    getSevenCap a b c d := by
  unfold getSevenCap lookupSeven
  rw [cap7Fallback_key7, key7_idem]

private lemma getSevenCap_sortPair (p1 p2 q1 q2 : ℕ) :
    getSevenCap (sortPair p1 p2).1 (sortPair p1 p2).2 (sortPair q1 q2).1 (sortPair q1 q2).2 =
    getSevenCap p1 p2 q1 q2 := by
  rw [← getSevenCap_key7, key7_sortPair_eq, getSevenCap_key7]

private lemma getSevenCap_swap (p1 p2 q1 q2 : ℕ) :
    getSevenCap q1 q2 p1 p2 = getSevenCap p1 p2 q1 q2 := by
  rw [← getSevenCap_key7 q1 q2 p1 p2, key7_swap_eq, getSevenCap_key7]

private lemma sortPair_key7_sums (a b c d : ℕ) :
    sortPair ((key7 a b c d).1 + (key7 a b c d).2.1) ((key7 a b c d).2.2.1 + (key7 a b c d).2.2.2) =
    sortPair (a + b) (c + d) := by
  have hsp : ∀ x y, (sortPair x y).1 + (sortPair x y).2 = x + y := fun x y => by
    unfold sortPair; split_ifs <;> omega
  have h1 := hsp a b; have h2 := hsp c d
  unfold key7
  rcases hP : sortPair a b with ⟨p1, p2⟩
  rcases hQ : sortPair c d with ⟨q1, q2⟩
  rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
  split_ifs <;> dsimp only
  · rw [h1, h2]
  · rw [h2, h1, sortPair_comm]

/-- **High-Rank (`d ≥ 5`) and Fallback Seven-Projector Cap Theorem**. -/
theorem highrank_seven_cap_of_d4 (hd4_table : D4TableHyp) (hpair : UniversalPairCapHyp)
    {r : ℕ} (X XL XR X1 X2 X3 X4 : Finset (Fin r → Bool))
    (hX : X = XL ∪ XR) (hXL : XL = X1 ∪ X2) (hXR : XR = X3 ∪ X4)
    (hdLR : Disjoint XL XR) (hd12 : Disjoint X1 X2) (hd34 : Disjoint X3 X4)
    (hsLR : IsValidSplit XL XR) (hs12 : IsValidSplit X1 X2) (hs34 : IsValidSplit X3 X4)
    (hm128 : X.card ≤ 128)
    (hcase : 5 ≤ boolAffineRank X ∨ lookupSeven X1.card X2.card X3.card X4.card = none)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hX ▸ Finset.subset_union_left) p +
    nodeDeficit (hX ▸ Finset.subset_union_right) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) p ≤
      (getSevenCap X1.card X2.card X3.card X4.card : ℝ) / (U_CAP : ℝ) := by
  have hfb := cap7Fallback_bound hd4_table hpair X XL XR X1 X2 X3 X4 hX hXL hXR hdLR hd12 hd34 hsLR hs12 hs34 hm128 p hp0 hp1
  unfold getSevenCap
  cases hlu : lookupSeven X1.card X2.card X3.card X4.card with
  | none => exact hfb
  | some target =>
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    dsimp only
    by_cases hyle : cap7Fallback X1.card X2.card X3.card X4.card ≤ target
    · rw [min_eq_left hyle]; exact hfb
    · rw [min_eq_right (le_of_not_ge hyle)]
      have hd5 : 5 ≤ boolAffineRank X := by rcases hcase with h | h; exact h; rw [hlu] at h; exact absurd h (by simp)
      have hXLc : XL.card = X1.card + X2.card := by rw [hXL, Finset.card_union_of_disjoint hd12]
      have hXRc : XR.card = X3.card + X4.card := by rw [hXR, Finset.card_union_of_disjoint hd34]
      have hXc : X.card = XL.card + XR.card := by rw [hX, Finset.card_union_of_disjoint hdLR]
      set k := key7 X1.card X2.card X3.card X4.card
      have hmem7 : (k.1, k.2.1, k.2.2.1, k.2.2.2, target) ∈ sevenCapsList := by
        unfold lookupSeven at hlu; dsimp only at hlu
        cases hfind : sevenCapsList.find? (fun e => e.1 == k.1 && e.2.1 == k.2.1 && e.2.2.1 == k.2.2.1 && e.2.2.2.1 == k.2.2.2) with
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
      have hm6 : ¬ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2 < 6) := by omega
      rw [if_neg hm6] at hall
      have hkpairs : getPairCap k.1 k.2.1 + getPairCap k.2.2.1 k.2.2.2 =
          getPairCap X1.card X2.card + getPairCap X3.card X4.card := by
        have hsp : ∀ x y, getPairCap (sortPair x y).1 (sortPair x y).2 = getPairCap x y := fun x y => by
          unfold sortPair; split_ifs; exact rfl; exact getPairCap_comm y x
        have h1 := hsp X1.card X2.card; have h2 := hsp X3.card X4.card
        dsimp only [k]; unfold key7
        rcases hP : sortPair X1.card X2.card with ⟨p1, p2⟩
        rcases hQ : sortPair X3.card X4.card with ⟨q1, q2⟩
        rw [hP] at h1; rw [hQ] at h2; dsimp only at h1 h2 ⊢
        split_ifs <;> dsimp only
        · rw [h1, h2]
        · rw [h1, h2]; ring
      have hkfb : cap7Fallback k.1 k.2.1 k.2.2.1 k.2.2.2 = cap7Fallback X1.card X2.card X3.card X4.card :=
        cap7Fallback_key7 X1.card X2.card X3.card X4.card
      rw [hkfb, if_neg (by omega : ¬ cap7Fallback X1.card X2.card X3.card X4.card ≤ target), decide_eq_true_eq] at hall
      rw [hksum] at hall
      have hall' : scalarCap X.card 5 128 + getPairCap X1.card X2.card + getPairCap X3.card X4.card ≤ target := by
        linarith
      have hsc5 := scalar_nodeDeficit_bound_of_d4 hd4_table (Finset.Subset.refl X) hm128
        (low := 5) (high := 128) (fun _ => hd5)
        (fun h2 => (boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega))).trans (by omega)) hp0 hp1
      have hpL := hpair XL X1 X2 hXL hd12 hs12 (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_left)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hpR := hpair XR X3 X4 hXR hd34 hs34 (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_right)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      simp only [nodeDeficit_pushforward] at hpL hpR
      have hleR : ((scalarCap X.card 5 128 + getPairCap X1.card X2.card + getPairCap X3.card X4.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
          (target : ℝ) / (U_CAP : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hall') hUpos.le
      have hadd : ((scalarCap X.card 5 128 + getPairCap X1.card X2.card + getPairCap X3.card X4.card : ℤ) : ℝ) / (U_CAP : ℝ) =
          (scalarCap X.card 5 128 : ℝ) / (U_CAP : ℝ) + (getPairCap X1.card X2.card : ℝ) / (U_CAP : ℝ) +
          (getPairCap X3.card X4.card : ℝ) / (U_CAP : ℝ) := by push_cast; ring
      linarith

/-! ## 4. Fifteen-Projector Fallback & High-Rank (`d ≥ 5`) Theorem -/

/-- Soundness of `cap15Fallback` from `D4TableHyp` and `UniversalSevenCapHyp`. -/
theorem cap15Fallback_bound (hd4_table : D4TableHyp) (hseven : UniversalSevenCapHyp)
    {r : ℕ} (X XL XR XLL XLR XRL XRR X1 X2 X3 X4 X5 X6 X7 X8 : Finset (Fin r → Bool))
    (hX : X = XL ∪ XR) (hXL : XL = XLL ∪ XLR) (hXR : XR = XRL ∪ XRR)
    (hLL : XLL = X1 ∪ X2) (hLR : XLR = X3 ∪ X4) (hRL : XRL = X5 ∪ X6) (hRR : XRR = X7 ∪ X8)
    (hdLR : Disjoint XL XR) (hdL : Disjoint XLL XLR) (hdR : Disjoint XRL XRR)
    (hd12 : Disjoint X1 X2) (hd34 : Disjoint X3 X4) (hd56 : Disjoint X5 X6) (hd78 : Disjoint X7 X8)
    (hsLR : IsValidSplit XL XR) (hsL : IsValidSplit XLL XLR) (hsR : IsValidSplit XRL XRR)
    (hs12 : IsValidSplit X1 X2) (hs34 : IsValidSplit X3 X4) (hs56 : IsValidSplit X5 X6) (hs78 : IsValidSplit X7 X8)
    (hm128 : X.card ≤ 128)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    5 * nodeDeficit (Finset.Subset.refl X) p +
    5 * nodeDeficit (hX ▸ Finset.subset_union_left) p +
    5 * nodeDeficit (hX ▸ Finset.subset_union_right) p +
    5 * nodeDeficit ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) p +
    5 * nodeDeficit ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) p +
    5 * nodeDeficit ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) p +
    5 * nodeDeficit ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) p +
    3 * nodeDeficit ((hLL ▸ Finset.subset_union_left).trans ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLL ▸ Finset.subset_union_right).trans ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLR ▸ Finset.subset_union_left).trans ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLR ▸ Finset.subset_union_right).trans ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hRL ▸ Finset.subset_union_left).trans ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRL ▸ Finset.subset_union_right).trans ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRR ▸ Finset.subset_union_left).trans ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRR ▸ Finset.subset_union_right).trans ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right))) p ≤
      (cap15Fallback X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card : ℝ) / (U_CAP : ℝ) := by
  have h12 : XLL.card = X1.card + X2.card := by rw [hLL, Finset.card_union_of_disjoint hd12]
  have h34 : XLR.card = X3.card + X4.card := by rw [hLR, Finset.card_union_of_disjoint hd34]
  have h56 : XRL.card = X5.card + X6.card := by rw [hRL, Finset.card_union_of_disjoint hd56]
  have h78 : XRR.card = X7.card + X8.card := by rw [hRR, Finset.card_union_of_disjoint hd78]
  have hXLc : XL.card = XLL.card + XLR.card := by rw [hXL, Finset.card_union_of_disjoint hdL]
  have hXRc : XR.card = XRL.card + XRR.card := by rw [hXR, Finset.card_union_of_disjoint hdR]
  have hXc : X.card = XL.card + XR.card := by rw [hX, Finset.card_union_of_disjoint hdLR]
  have htop := hseven X XL XR XLL XLR XRL XRR hX hXL hXR hdLR hdL hdR hsLR hsL hsR hm128 p hp0 hp1
  have hscX := scalar_nodeDeficit_full_of_d4 hd4_table (Finset.Subset.refl X) hm128 hp0 hp1
  have hL7 := hseven XL XLL XLR X1 X2 X3 X4 hXL hLL hLR hdL hd12 hd34 hsL hs12 hs34 (by omega)
    (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_left)))
    (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
  have hR7 := hseven XR XRL XRR X5 X6 X7 X8 hXR hRL hRR hdR hd56 hd78 hsR hs56 hs78 (by omega)
    (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_right)))
    (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
  simp only [nodeDeficit_pushforward] at hL7 hR7
  rw [h12, h34, h56, h78] at htop
  have hXc8 : X.card = X1.card + X2.card + X3.card + X4.card + X5.card + X6.card + X7.card + X8.card := by omega
  rw [hXc8] at hscX
  unfold cap15Fallback
  push_cast
  have hdiv : (2 * (getSevenCap (X1.card + X2.card) (X3.card + X4.card) (X5.card + X6.card) (X7.card + X8.card) : ℝ) +
      3 * ((scalarCapFull (X1.card + X2.card + X3.card + X4.card + X5.card + X6.card + X7.card + X8.card) : ℝ) +
        (getSevenCap X1.card X2.card X3.card X4.card : ℝ) + (getSevenCap X5.card X6.card X7.card X8.card : ℝ))) / (U_CAP : ℝ) =
      2 * ((getSevenCap (X1.card + X2.card) (X3.card + X4.card) (X5.card + X6.card) (X7.card + X8.card) : ℝ) / (U_CAP : ℝ)) +
      3 * ((scalarCapFull (X1.card + X2.card + X3.card + X4.card + X5.card + X6.card + X7.card + X8.card) : ℝ) / (U_CAP : ℝ)) +
      3 * ((getSevenCap X1.card X2.card X3.card X4.card : ℝ) / (U_CAP : ℝ)) +
      3 * ((getSevenCap X5.card X6.card X7.card X8.card : ℝ) / (U_CAP : ℝ)) := by ring
  rw [hdiv]; linarith

/-- **High-Rank (`d ≥ 5`) and Fallback Fifteen-Projector Cap Theorem**. -/
theorem highrank_fifteen_cap_of_d4 (hd4_table : D4TableHyp)
    (hpair : UniversalPairCapHyp) (hseven : UniversalSevenCapHyp)
    {r : ℕ} (X XL XR XLL XLR XRL XRR X1 X2 X3 X4 X5 X6 X7 X8 : Finset (Fin r → Bool))
    (hX : X = XL ∪ XR) (hXL : XL = XLL ∪ XLR) (hXR : XR = XRL ∪ XRR)
    (hLL : XLL = X1 ∪ X2) (hLR : XLR = X3 ∪ X4) (hRL : XRL = X5 ∪ X6) (hRR : XRR = X7 ∪ X8)
    (hdLR : Disjoint XL XR) (hdL : Disjoint XLL XLR) (hdR : Disjoint XRL XRR)
    (hd12 : Disjoint X1 X2) (hd34 : Disjoint X3 X4) (hd56 : Disjoint X5 X6) (hd78 : Disjoint X7 X8)
    (hsLR : IsValidSplit XL XR) (hsL : IsValidSplit XLL XLR) (hsR : IsValidSplit XRL XRR)
    (hs12 : IsValidSplit X1 X2) (hs34 : IsValidSplit X3 X4) (hs56 : IsValidSplit X5 X6) (hs78 : IsValidSplit X7 X8)
    (hm128 : X.card ≤ 128)
    (hcase : 5 ≤ boolAffineRank X ∨ lookupFifteen X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card = none)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    5 * nodeDeficit (Finset.Subset.refl X) p +
    5 * nodeDeficit (hX ▸ Finset.subset_union_left) p +
    5 * nodeDeficit (hX ▸ Finset.subset_union_right) p +
    5 * nodeDeficit ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) p +
    5 * nodeDeficit ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) p +
    5 * nodeDeficit ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) p +
    5 * nodeDeficit ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) p +
    3 * nodeDeficit ((hLL ▸ Finset.subset_union_left).trans ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLL ▸ Finset.subset_union_right).trans ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLR ▸ Finset.subset_union_left).trans ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hLR ▸ Finset.subset_union_right).trans ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left))) p +
    3 * nodeDeficit ((hRL ▸ Finset.subset_union_left).trans ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRL ▸ Finset.subset_union_right).trans ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRR ▸ Finset.subset_union_left).trans ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right))) p +
    3 * nodeDeficit ((hRR ▸ Finset.subset_union_right).trans ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right))) p ≤
      (getFifteenCap X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card : ℝ) / (U_CAP : ℝ) := by
  have hfb := cap15Fallback_bound hd4_table hseven X XL XR XLL XLR XRL XRR X1 X2 X3 X4 X5 X6 X7 X8
    hX hXL hXR hLL hLR hRL hRR hdLR hdL hdR hd12 hd34 hd56 hd78 hsLR hsL hsR hs12 hs34 hs56 hs78 hm128 p hp0 hp1
  unfold getFifteenCap
  cases hlu : lookupFifteen X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card with
  | none => exact hfb
  | some target =>
    have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
    dsimp only
    by_cases hyle : cap15Fallback X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card ≤ target
    · rw [min_eq_left hyle]; exact hfb
    · rw [min_eq_right (le_of_not_ge hyle)]
      have hd5 : 5 ≤ boolAffineRank X := by rcases hcase with h | h; exact h; rw [hlu] at h; exact absurd h (by simp)
      have h12 : XLL.card = X1.card + X2.card := by rw [hLL, Finset.card_union_of_disjoint hd12]
      have h34 : XLR.card = X3.card + X4.card := by rw [hLR, Finset.card_union_of_disjoint hd34]
      have h56 : XRL.card = X5.card + X6.card := by rw [hRL, Finset.card_union_of_disjoint hd56]
      have h78 : XRR.card = X7.card + X8.card := by rw [hRR, Finset.card_union_of_disjoint hd78]
      have hXLc : XL.card = XLL.card + XLR.card := by rw [hXL, Finset.card_union_of_disjoint hdL]
      have hXRc : XR.card = XRL.card + XRR.card := by rw [hXR, Finset.card_union_of_disjoint hdR]
      have hXc : X.card = XL.card + XR.card := by rw [hX, Finset.card_union_of_disjoint hdLR]
      -- Extract the matching entry in `fifteenCapsList`!
      set k := key15 X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card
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
          have hL := key7_sum X1.card X2.card X3.card X4.card <;>
          have hR := key7_sum X5.card X6.card X7.card X8.card <;> omega
      have hkmids : getSevenCap (k.1.1 + k.1.2.1) (k.1.2.2.1 + k.1.2.2.2) (k.2.1 + k.2.2.1) (k.2.2.2.1 + k.2.2.2.2) =
          getSevenCap (X1.card + X2.card) (X3.card + X4.card) (X5.card + X6.card) (X7.card + X8.card) := by
        dsimp only [k, key15]
        split_ifs
        · rw [← getSevenCap_sortPair, sortPair_key7_sums, sortPair_key7_sums, getSevenCap_sortPair]
        · rw [getSevenCap_swap, ← getSevenCap_sortPair, sortPair_key7_sums, sortPair_key7_sums, getSevenCap_sortPair]
      have hk_sides :
          2 * getPairCap (k.1.1 + k.1.2.1) (k.1.2.2.1 + k.1.2.2.2) + 3 * getSevenCap k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 +
          2 * getPairCap (k.2.1 + k.2.2.1) (k.2.2.2.1 + k.2.2.2.2) + 3 * getSevenCap k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
          2 * getPairCap (X1.card + X2.card) (X3.card + X4.card) + 3 * getSevenCap X1.card X2.card X3.card X4.card +
          2 * getPairCap (X5.card + X6.card) (X7.card + X8.card) + 3 * getSevenCap X5.card X6.card X7.card X8.card := by
        dsimp only [k, key15]
        split_ifs
        · rw [key7_pair, key7_pair, getSevenCap_key7, getSevenCap_key7]
        · rw [key7_pair, key7_pair, getSevenCap_key7, getSevenCap_key7]; ring
      have hkfb15 : cap15Fallback k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
          cap15Fallback X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card := by
        unfold cap15Fallback
        have hXc8 : X.card = X1.card + X2.card + X3.card + X4.card + X5.card + X6.card + X7.card + X8.card := by omega
        rw [hksum, hXc8, hkmids]
        have h7sum : getSevenCap k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 + getSevenCap k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 =
            getSevenCap X1.card X2.card X3.card X4.card + getSevenCap X5.card X6.card X7.card X8.card := by
          dsimp only [k, key15]; split_ifs <;> (rw [getSevenCap_key7, getSevenCap_key7]; try ring)
        linarith
      have hm6 : ¬ (k.1.1 + k.1.2.1 + k.1.2.2.1 + k.1.2.2.2 + k.2.1 + k.2.2.1 + k.2.2.2.1 + k.2.2.2.2 < 6) := by omega
      rw [if_neg hm6, hkfb15, if_neg (by omega : ¬ cap15Fallback X1.card X2.card X3.card X4.card X5.card X6.card X7.card X8.card ≤ target),
          decide_eq_true_eq] at hall
      rw [hksum] at hall
      have hbound_int : 5 * scalarCap X.card 5 128 +
          2 * getPairCap (X1.card + X2.card) (X3.card + X4.card) + 3 * getSevenCap X1.card X2.card X3.card X4.card +
          2 * getPairCap (X5.card + X6.card) (X7.card + X8.card) + 3 * getSevenCap X5.card X6.card X7.card X8.card ≤ target := by
        linarith
      have hsc5 := scalar_nodeDeficit_bound_of_d4 hd4_table (Finset.Subset.refl X) hm128
        (low := 5) (high := 128) (fun _ => hd5)
        (fun h2 => (boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega))).trans (by omega)) hp0 hp1
      have hpL := hpair XL XLL XLR hXL hdL hsL (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_left)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hpR := hpair XR XRL XRR hXR hdR hsR (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_right)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hL7 := hseven XL XLL XLR X1 X2 X3 X4 hXL hLL hLR hdL hd12 hd34 hsL hs12 hs34 (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_left)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      have hR7 := hseven XR XRL XRR X5 X6 X7 X8 hXR hRL hRR hdR hd56 hd78 hsR hs56 hs78 (by omega)
        (pushforwardLaw p (restrictForm (hX ▸ Finset.subset_union_right)))
        (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)
      simp only [nodeDeficit_pushforward] at hpL hpR hL7 hR7
      rw [h12, h34] at hpL
      rw [h56, h78] at hpR
      have hleR : ((5 * scalarCap X.card 5 128 +
          2 * getPairCap (X1.card + X2.card) (X3.card + X4.card) + 3 * getSevenCap X1.card X2.card X3.card X4.card +
          2 * getPairCap (X5.card + X6.card) (X7.card + X8.card) + 3 * getSevenCap X5.card X6.card X7.card X8.card : ℤ) : ℝ) / (U_CAP : ℝ) ≤
          (target : ℝ) / (U_CAP : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hbound_int) hUpos.le
      push_cast at hleR
      have hdiv : (5 * (scalarCap X.card 5 128 : ℝ) +
          2 * (getPairCap (X1.card + X2.card) (X3.card + X4.card) : ℝ) + 3 * (getSevenCap X1.card X2.card X3.card X4.card : ℝ) +
          2 * (getPairCap (X5.card + X6.card) (X7.card + X8.card) : ℝ) + 3 * (getSevenCap X5.card X6.card X7.card X8.card : ℝ)) / (U_CAP : ℝ) =
          5 * ((scalarCap X.card 5 128 : ℝ) / (U_CAP : ℝ)) +
          2 * ((getPairCap (X1.card + X2.card) (X3.card + X4.card) : ℝ) / (U_CAP : ℝ)) +
          3 * ((getSevenCap X1.card X2.card X3.card X4.card : ℝ) / (U_CAP : ℝ)) +
          2 * ((getPairCap (X5.card + X6.card) (X7.card + X8.card) : ℝ) / (U_CAP : ℝ)) +
          3 * ((getSevenCap X5.card X6.card X7.card X8.card : ℝ) / (U_CAP : ℝ)) := by ring
      rw [hdiv] at hleR
      linarith

end EqualSumsRandomSets
