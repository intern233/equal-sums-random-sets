import EqualSumsRandomSets.UpperCertTransfer.Hist0
import EqualSumsRandomSets.UpperCertTransfer.Hist1
import EqualSumsRandomSets.UpperCertTransfer.Hist2
import EqualSumsRandomSets.UpperCertTransfer.Hist3

/-!
# Master 6-Delay Impulse Transfer Contraction Theorem (`σ = 193 / 500`)

Combines the kernel-certified 16,384-history impulse checks (`Hist0..3`) and 4,841 ratio ceilings
(`Ratios0..3`) to prove geometric contraction of the segmentation inverse-power sum:
`∑_{w : |w| = n} ((1 + 10^(-6))^(-n) * F_seg w)^(-(193/307)) ≤ C_tr * ρ^n`
with `ρ = (99999 / 100000) * (1000001 / 1000000)^(193 / 307) < 1`.
-/

set_option exponentiation.threshold 512

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Combined 16,384-History Certificate & `minRatio6` Soundness -/

theorem checkHistAll_ok :
    ∀ h < 16384, ∃ r0 r1, checkOneHistWithTree ratiosTree h r0 r1 = true := by
  intro h hh
  by_cases h1 : h < 4096
  · exact checkHistTree_sound 12 0 histTree0 checkHist0_ok h (Nat.zero_le _) h1
  · by_cases h2 : h < 8192
    · exact checkHistTree_sound 12 4096 histTree1 checkHist1_ok h (by omega) h2
    · by_cases h3 : h < 12288
      · exact checkHistTree_sound 12 8192 histTree2 checkHist2_ok h (by omega) h3
      · exact checkHistTree_sound 12 12288 histTree3 checkHist3_ok h (by omega) hh

private lemma minRatioStep_spec (cur : ℕ × ℕ) (x y : ℕ)
    (P : ℕ → ℕ → Prop)
    (_hcur : ∀ a b, cur = (a, b) → 0 < b → P a b)
    (hcur_le : ∀ a b, cur = (a, b) → 0 < b → ∀ x' y', P x' y' → a * y' ≤ b * x') :
    let res := minRatioStep cur x y
    (0 < res.2 → res.1 * (D_TR * y) ≤ res.2 * x) ∧
    (0 < cur.2 → 0 < res.2 ∧ ∀ x' y', P x' y' → res.1 * y' ≤ res.2 * x') := by
  unfold minRatioStep
  by_cases hy0 : y = 0
  · rw [if_pos (beq_iff_eq.mpr hy0)]
    refine ⟨fun _ => by simp [hy0], fun hpos => ⟨hpos, hcur_le cur.1 cur.2 rfl hpos⟩⟩
  · rw [if_neg (by simp [beq_false_of_ne hy0])]
    have hD_pos : 0 < D_TR := by unfold D_TR; norm_num
    have hb0_pos : 0 < D_TR * y := Nat.mul_pos hD_pos (Nat.pos_of_ne_zero hy0)
    by_cases hc0 : cur.2 = 0
    · rw [if_pos (beq_iff_eq.mpr hc0)]
      exact ⟨fun _ => by dsimp only; exact le_of_eq (mul_comm _ _), fun hpos => by omega⟩
    · rw [if_neg (by simp [beq_false_of_ne hc0])]
      have hcpos : 0 < cur.2 := Nat.pos_of_ne_zero hc0
      by_cases hlt : x * cur.2 < cur.1 * (D_TR * y)
      · rw [if_pos hlt]
        refine ⟨fun _ => by dsimp only; exact le_of_eq (mul_comm _ _), fun _ => ⟨hb0_pos, fun x' y' hP => ?_⟩⟩
        have hprev := hcur_le cur.1 cur.2 rfl hcpos x' y' hP
        -- x / (D_TR * y) < cur.1 / cur.2 <= x' / y' => x * y' <= (D_TR * y) * x'
        have hmul : x * y' * cur.2 ≤ (D_TR * y) * x' * cur.2 := by
          calc x * y' * cur.2 = (x * cur.2) * y' := by ring
            _ ≤ (cur.1 * (D_TR * y)) * y' := Nat.mul_le_mul_right y' hlt.le
            _ = (D_TR * y) * (cur.1 * y') := by ring
            _ ≤ (D_TR * y) * (cur.2 * x') := Nat.mul_le_mul_left _ hprev
            _ = (D_TR * y) * x' * cur.2 := by ring
        exact Nat.le_of_mul_le_mul_right hmul hcpos
      · rw [if_neg hlt]
        refine ⟨fun _ => by rw [mul_comm cur.2 x]; exact Nat.le_of_not_lt hlt, fun _ => ⟨hcpos, hcur_le cur.1 cur.2 rfl hcpos⟩⟩

private lemma minRatioStep_le_of_le {cur : ℕ × ℕ} {x y x' y' : ℕ}
    (h1 : 0 < cur.2 → cur.1 * y' ≤ cur.2 * x')
    (_h2 : 0 < (minRatioStep cur x y).2) :
    (minRatioStep cur x y).1 * (D_TR * y) ≤ (minRatioStep cur x y).2 * x ∧
    (0 < cur.2 → (minRatioStep cur x y).1 * y' ≤ (minRatioStep cur x y).2 * x') := by
  unfold minRatioStep
  by_cases hy0 : y = 0
  · rw [if_pos (beq_iff_eq.mpr hy0)] 
    exact ⟨by simp [hy0], fun hc => h1 hc⟩
  · rw [if_neg (by simp [beq_false_of_ne hy0])] 
    by_cases hc0 : cur.2 = 0
    · rw [if_pos (beq_iff_eq.mpr hc0)] 
      exact ⟨le_of_eq (mul_comm _ _), fun hc => by omega⟩
    · rw [if_neg (by simp [beq_false_of_ne hc0])] 
      have hcpos : 0 < cur.2 := Nat.pos_of_ne_zero hc0
      by_cases hlt : x * cur.2 < cur.1 * (D_TR * y)
      · rw [if_pos hlt]
        refine ⟨le_of_eq (mul_comm _ _), fun _ => ?_⟩
        have hprev := h1 hcpos
        have hmul : x * y' * cur.2 ≤ (D_TR * y) * x' * cur.2 := by
          calc x * y' * cur.2 = (x * cur.2) * y' := by ring
            _ ≤ (cur.1 * (D_TR * y)) * y' := Nat.mul_le_mul_right y' hlt.le
            _ = (D_TR * y) * (cur.1 * y') := by ring
            _ ≤ (D_TR * y) * (cur.2 * x') := Nat.mul_le_mul_left _ hprev
            _ = (D_TR * y) * x' * cur.2 := by ring
        exact Nat.le_of_mul_le_mul_right hmul hcpos
      · rw [if_neg hlt]
        exact ⟨by rw [mul_comm cur.2 x]; exact Nat.le_of_not_lt hlt, fun _ => h1 hcpos⟩

private lemma minRatioStep_pos_of_pos {cur : ℕ × ℕ} {x y : ℕ} (h : 0 < cur.2) :
    0 < (minRatioStep cur x y).2 := by
  unfold minRatioStep
  by_cases hy0 : y = 0
  · rw [if_pos (beq_iff_eq.mpr hy0)]; exact h
  · rw [if_neg (by simp [beq_false_of_ne hy0])]
    have hne : (cur.2 == 0) = false := beq_false_of_ne (by omega)
    rw [if_neg (by simp [hne])]
    split_ifs
    · exact Nat.mul_pos (by unfold D_TR; norm_num) (Nat.pos_of_ne_zero hy0)
    · exact h

private lemma minRatioStep_pos_of_y_pos (cur : ℕ × ℕ) {x y : ℕ} (hy : 0 < y) :
    0 < (minRatioStep cur x y).2 := by
  by_cases hc : 0 < cur.2
  · exact minRatioStep_pos_of_pos hc
  · unfold minRatioStep
    have hyne : (y == 0) = false := beq_false_of_ne (by omega)
    have hc0 : cur.2 = 0 := by omega
    rw [if_neg (by simp [hyne]), if_pos (beq_iff_eq.mpr hc0)]
    exact Nat.mul_pos (by unfold D_TR; norm_num) hy

/-- Soundness of `minRatio6`: if `(num, div) = minRatio6 nxt bot` with `0 < div`, then
`num * (D_TR * bot.v_j) ≤ div * nxt.v_j` for all 6 coordinates `j ∈ {0..5}`! -/
lemma minRatio6_le (nxt bot : Vec6) (hpos : 0 < (minRatio6 nxt bot).2) :
    let r := minRatio6 nxt bot
    r.1 * (D_TR * bot.v0) ≤ r.2 * nxt.v0 ∧
    r.1 * (D_TR * bot.v1) ≤ r.2 * nxt.v1 ∧
    r.1 * (D_TR * bot.v2) ≤ r.2 * nxt.v2 ∧
    r.1 * (D_TR * bot.v3) ≤ r.2 * nxt.v3 ∧
    r.1 * (D_TR * bot.v4) ≤ r.2 * nxt.v4 ∧
    r.1 * (D_TR * bot.v5) ≤ r.2 * nxt.v5 := by
  unfold minRatio6 at hpos ⊢
  set r0 := minRatioStep (0, 0) nxt.v0 bot.v0
  set r1 := minRatioStep r0 nxt.v1 bot.v1
  set r2 := minRatioStep r1 nxt.v2 bot.v2
  set r3 := minRatioStep r2 nxt.v3 bot.v3
  set r4 := minRatioStep r3 nxt.v4 bot.v4
  set r5 := minRatioStep r4 nxt.v5 bot.v5
  have h5 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hpos).1
  have h4 : r5.1 * (D_TR * bot.v4) ≤ r5.2 * nxt.v4 := by
    by_cases hy : bot.v4 = 0
    · simp [hy]
    · have hp4 : 0 < r4.2 := minRatioStep_pos_of_y_pos r3 (Nat.pos_of_ne_zero hy)
      have h44 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hp4).1
      exact (minRatioStep_le_of_le (fun _ => h44) hpos).2 hp4
  have h3 : r5.1 * (D_TR * bot.v3) ≤ r5.2 * nxt.v3 := by
    by_cases hy : bot.v3 = 0
    · simp [hy]
    · have hp3 : 0 < r3.2 := minRatioStep_pos_of_y_pos r2 (Nat.pos_of_ne_zero hy)
      have hp4 : 0 < r4.2 := minRatioStep_pos_of_pos hp3
      have h33 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hp3).1
      have h34 := (minRatioStep_le_of_le (fun _ => h33) hp4).2 hp3
      exact (minRatioStep_le_of_le (fun _ => h34) hpos).2 hp4
  have h2 : r5.1 * (D_TR * bot.v2) ≤ r5.2 * nxt.v2 := by
    by_cases hy : bot.v2 = 0
    · simp [hy]
    · have hp2 : 0 < r2.2 := minRatioStep_pos_of_y_pos r1 (Nat.pos_of_ne_zero hy)
      have hp3 : 0 < r3.2 := minRatioStep_pos_of_pos hp2
      have hp4 : 0 < r4.2 := minRatioStep_pos_of_pos hp3
      have h22 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hp2).1
      have h23 := (minRatioStep_le_of_le (fun _ => h22) hp3).2 hp2
      have h24 := (minRatioStep_le_of_le (fun _ => h23) hp4).2 hp3
      exact (minRatioStep_le_of_le (fun _ => h24) hpos).2 hp4
  have h1 : r5.1 * (D_TR * bot.v1) ≤ r5.2 * nxt.v1 := by
    by_cases hy : bot.v1 = 0
    · simp [hy]
    · have hp1 : 0 < r1.2 := minRatioStep_pos_of_y_pos r0 (Nat.pos_of_ne_zero hy)
      have hp2 : 0 < r2.2 := minRatioStep_pos_of_pos hp1
      have hp3 : 0 < r3.2 := minRatioStep_pos_of_pos hp2
      have hp4 : 0 < r4.2 := minRatioStep_pos_of_pos hp3
      have h11 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hp1).1
      have h12 := (minRatioStep_le_of_le (fun _ => h11) hp2).2 hp1
      have h13 := (minRatioStep_le_of_le (fun _ => h12) hp3).2 hp2
      have h14 := (minRatioStep_le_of_le (fun _ => h13) hp4).2 hp3
      exact (minRatioStep_le_of_le (fun _ => h14) hpos).2 hp4
  have h0 : r5.1 * (D_TR * bot.v0) ≤ r5.2 * nxt.v0 := by
    by_cases hy : bot.v0 = 0
    · simp [hy]
    · have hp0 : 0 < r0.2 := minRatioStep_pos_of_y_pos (0, 0) (Nat.pos_of_ne_zero hy)
      have hp1 : 0 < r1.2 := minRatioStep_pos_of_pos hp0
      have hp2 : 0 < r2.2 := minRatioStep_pos_of_pos hp1
      have hp3 : 0 < r3.2 := minRatioStep_pos_of_pos hp2
      have hp4 : 0 < r4.2 := minRatioStep_pos_of_pos hp3
      have h00 := (minRatioStep_le_of_le (x' := 0) (y' := 0) (fun _ => Nat.zero_le _) hp0).1
      have h01 := (minRatioStep_le_of_le (fun _ => h00) hp1).2 hp0
      have h02 := (minRatioStep_le_of_le (fun _ => h01) hp2).2 hp1
      have h03 := (minRatioStep_le_of_le (fun _ => h02) hp3).2 hp2
      have h04 := (minRatioStep_le_of_le (fun _ => h03) hp4).2 hp3
      exact (minRatioStep_le_of_le (fun _ => h04) hpos).2 hp4
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ## 2. 6-Delay Segmentation Recurrence `F_seg` (Newest-Bit-First Word Encoding) -/

/-- Binary encoding of a newest-first word `b :: w` (newest bit `b` is LSB). -/
def bitsRev : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * bitsRev w + if b then 1 else 0

lemma bitsRev_mod_drop (w : List Bool) :
    ∀ s : ℕ, bitsRev (w.drop s) = bitsRev w / 2 ^ s := by
  intro s
  induction s generalizing w with
  | zero => simp
  | succ s ih =>
    cases w with
    | nil => simp [bitsRev]
    | cons b tl =>
      simp only [List.drop_succ_cons, bitsRev]
      rw [ih tl, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1
      cases b
      · simp
      · simp; omega

/-- Price coefficient `b_w = greatSixPrices[idx] / D_TR` for a nonempty word of length `1 ≤ k ≤ 6`. -/
noncomputable def priceCoeff (k word : ℕ) : ℝ :=
  (priceWord k word : ℝ) / (D_TR : ℝ)

lemma priceCoeff_nonneg (k word : ℕ) : 0 ≤ priceCoeff k word := by
  unfold priceCoeff; positivity

set_option maxRecDepth 2048 in
private theorem priceWord1_pos : 0 < priceWord 1 0 ∧ 0 < priceWord 1 1 := by decide

lemma priceWord1_pos_all (word : ℕ) : 0 < priceWord 1 word := by
  unfold priceWord
  have hmod : word % 2 ^ 1 = 0 ∨ word % 2 ^ 1 = 1 := by omega
  rcases hmod with h | h <;> rw [h]
  · exact priceWord1_pos.1
  · exact priceWord1_pos.2

/-- 6-delay segmentation sum `F_seg` on newest-first binary words (`[] ↦ 1`). -/
noncomputable def F_seg : List Bool → ℝ
  | [] => 1
  | b :: w =>
    let word := bitsRev (b :: w)
    let f1 := priceCoeff 1 word * F_seg w
    let f2 := if 1 ≤ w.length then priceCoeff 2 word * F_seg (w.drop 1) else 0
    let f3 := if 2 ≤ w.length then priceCoeff 3 word * F_seg (w.drop 2) else 0
    let f4 := if 3 ≤ w.length then priceCoeff 4 word * F_seg (w.drop 3) else 0
    let f5 := if 4 ≤ w.length then priceCoeff 5 word * F_seg (w.drop 4) else 0
    let f6 := if 5 ≤ w.length then priceCoeff 6 word * F_seg (w.drop 5) else 0
    f1 + f2 + f3 + f4 + f5 + f6
termination_by w => w.length
decreasing_by all_goals simp_wf

lemma F_seg_pos (w : List Bool) : 0 < F_seg w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => simp [F_seg]
    | cons b tl =>
      rw [F_seg]
      have htl_pos : 0 < F_seg tl := ih tl.length (by simp at hn; omega) tl rfl
      have hp1 : 0 < priceCoeff 1 (bitsRev (b :: tl)) := by
        unfold priceCoeff
        exact div_pos (by exact_mod_cast priceWord1_pos_all _) (by unfold D_TR; norm_num)
      have hnonneg : ∀ k, 0 ≤ F_seg (tl.drop k) := fun k =>
        (ih (tl.drop k).length (by simp at hn; simp [List.length_drop]; omega) (tl.drop k) rfl).le
      have hf1 : 0 < priceCoeff 1 (bitsRev (b :: tl)) * F_seg tl := mul_pos hp1 htl_pos
      have hf2 : 0 ≤ if 1 ≤ tl.length then priceCoeff 2 (bitsRev (b :: tl)) * F_seg (tl.drop 1) else 0 := by
        split_ifs; exact mul_nonneg (priceCoeff_nonneg _ _) (hnonneg 1); exact le_rfl
      have hf3 : 0 ≤ if 2 ≤ tl.length then priceCoeff 3 (bitsRev (b :: tl)) * F_seg (tl.drop 2) else 0 := by
        split_ifs; exact mul_nonneg (priceCoeff_nonneg _ _) (hnonneg 2); exact le_rfl
      have hf4 : 0 ≤ if 3 ≤ tl.length then priceCoeff 4 (bitsRev (b :: tl)) * F_seg (tl.drop 3) else 0 := by
        split_ifs; exact mul_nonneg (priceCoeff_nonneg _ _) (hnonneg 3); exact le_rfl
      have hf5 : 0 ≤ if 4 ≤ tl.length then priceCoeff 5 (bitsRev (b :: tl)) * F_seg (tl.drop 4) else 0 := by
        split_ifs; exact mul_nonneg (priceCoeff_nonneg _ _) (hnonneg 4); exact le_rfl
      have hf6 : 0 ≤ if 5 ≤ tl.length then priceCoeff 6 (bitsRev (b :: tl)) * F_seg (tl.drop 5) else 0 := by
        split_ifs; exact mul_nonneg (priceCoeff_nonneg _ _) (hnonneg 5); exact le_rfl
      linarith

/-- Rescaled value `F_scaled w = D_TR ^ w.length * F_seg w`. -/
noncomputable def F_scaled (w : List Bool) : ℝ :=
  (D_TR : ℝ) ^ w.length * F_seg w

private lemma coeff6_spec (word : ℕ) :
    let (c1, c2, c3, c4, c5, c6) := coeff6 word
    c1 = priceWord 1 word ∧
    c2 = priceWord 2 word * D_TR ∧
    c3 = priceWord 3 word * D_TR ^ 2 ∧
    c4 = priceWord 4 word * D_TR ^ 3 ∧
    c5 = priceWord 5 word * D_TR ^ 4 ∧
    c6 = priceWord 6 word * D_TR ^ 5 := by
  have hmod : word % 64 < 64 := Nat.mod_lt _ (by decide)
  have hchk := List.all_eq_true.mp checkCoeff6_ok (word % 64) (List.mem_range.mpr hmod)
  have hpw : ∀ k, 1 ≤ k → k ≤ 6 → priceWord k (word % 64) = priceWord k word := fun k hk1 hk6 => by
    unfold priceWord
    have hdvd : 2 ^ k ∣ 64 := by interval_cases k <;> decide
    rw [Nat.mod_mod_of_dvd word hdvd]
  have hcoeff : coeff6 (word % 64) = coeff6 word := by
    unfold coeff6; rw [Nat.mod_mod]
  rw [hcoeff, hpw 1 (by omega) (by omega), hpw 2 (by omega) (by omega), hpw 3 (by omega) (by omega),
      hpw 4 (by omega) (by omega), hpw 5 (by omega) (by omega), hpw 6 (by omega) (by omega)] at hchk
  rcases hco : coeff6 word with ⟨c1, c2, c3, c4, c5, c6⟩
  rw [hco] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk.1.1.1.1.1, hchk.1.1.1.1.2, hchk.1.1.1.2, hchk.1.1.2, hchk.1.2, hchk.2⟩

private def dotVec6 (v : Vec6) (u0 u1 u2 u3 u4 u5 : ℝ) : ℝ :=
  (v.v0 : ℝ) * u0 + (v.v1 : ℝ) * u1 + (v.v2 : ℝ) * u2 +
  (v.v3 : ℝ) * u3 + (v.v4 : ℝ) * u4 + (v.v5 : ℝ) * u5

private lemma dotVec6_advance6 (word : ℕ) (h0 h1 h2 h3 h4 h5 : Vec6) (u0 u1 u2 u3 u4 u5 : ℝ) :
    let (c1, c2, c3, c4, c5, c6) := coeff6 word
    dotVec6 (advance6 word h0 h1 h2 h3 h4 h5) u0 u1 u2 u3 u4 u5 =
      (c1 : ℝ) * dotVec6 h5 u0 u1 u2 u3 u4 u5 + (c2 : ℝ) * dotVec6 h4 u0 u1 u2 u3 u4 u5 +
      (c3 : ℝ) * dotVec6 h3 u0 u1 u2 u3 u4 u5 + (c4 : ℝ) * dotVec6 h2 u0 u1 u2 u3 u4 u5 +
      (c5 : ℝ) * dotVec6 h1 u0 u1 u2 u3 u4 u5 + (c6 : ℝ) * dotVec6 h0 u0 u1 u2 u3 u4 u5 := by
  unfold advance6 dotVec6
  rcases coeff6 word with ⟨c1, c2, c3, c4, c5, c6⟩
  dsimp only; push_cast; ring

/-- One step of the rescaled 6-delay recurrence for any word `w` of length `≥ 6`. -/
lemma F_scaled_step (w : List Bool) (hw : 6 ≤ w.length) :
    let (c1, c2, c3, c4, c5, c6) := coeff6 (bitsRev w)
    F_scaled w =
      (c1 : ℝ) * F_scaled (w.drop 1) + (c2 : ℝ) * F_scaled (w.drop 2) +
      (c3 : ℝ) * F_scaled (w.drop 3) + (c4 : ℝ) * F_scaled (w.drop 4) +
      (c5 : ℝ) * F_scaled (w.drop 5) + (c6 : ℝ) * F_scaled (w.drop 6) := by
  cases w with
  | nil => simp at hw
  | cons b tl =>
    have htl5 : 5 ≤ tl.length := by simp at hw; omega
    have hc := coeff6_spec (bitsRev (b :: tl))
    rcases hce : coeff6 (bitsRev (b :: tl)) with ⟨c1, c2, c3, c4, c5, c6⟩
    rw [hce] at hc; dsimp only at hc ⊢
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hc
    have hD : (D_TR : ℝ) ≠ 0 := by unfold D_TR; norm_num
    unfold F_scaled
    rw [F_seg]
    simp only [List.length_cons, List.drop_succ_cons, List.drop_zero, List.length_drop,
      (by omega : 1 ≤ tl.length), (by omega : 2 ≤ tl.length), (by omega : 3 ≤ tl.length),
      (by omega : 4 ≤ tl.length), (by omega : 5 ≤ tl.length), ↓reduceIte]
    unfold priceCoeff
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    have hlen : ∀ k ≤ 5, tl.length + 1 = (tl.length - k) + (k + 1) := fun k hk => by omega
    have hp1 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) * (D_TR : ℝ) ^ tl.length := by rw [pow_succ']
    have hp2 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) ^ 2 * (D_TR : ℝ) ^ (tl.length - 1) := by
      rw [← pow_add, show 2 + (tl.length - 1) = tl.length + 1 by omega]
    have hp3 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) ^ 3 * (D_TR : ℝ) ^ (tl.length - 2) := by
      rw [← pow_add, show 3 + (tl.length - 2) = tl.length + 1 by omega]
    have hp4 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) ^ 4 * (D_TR : ℝ) ^ (tl.length - 3) := by
      rw [← pow_add, show 4 + (tl.length - 3) = tl.length + 1 by omega]
    have hp5 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) ^ 5 * (D_TR : ℝ) ^ (tl.length - 4) := by
      rw [← pow_add, show 5 + (tl.length - 4) = tl.length + 1 by omega]
    have hp6 : (D_TR : ℝ) ^ (tl.length + 1) = (D_TR : ℝ) ^ 6 * (D_TR : ℝ) ^ (tl.length - 5) := by
      rw [← pow_add, show 6 + (tl.length - 5) = tl.length + 1 by omega]
    push_cast
    have hcancel : ∀ (k : ℕ) (p x Dp : ℝ),
        ((D_TR : ℝ) ^ (k + 1) * Dp) * (p / (D_TR : ℝ) * x) = p * (D_TR : ℝ) ^ k * (Dp * x) := by
      intro k p x Dp; rw [pow_succ]; field_simp [hD]
    have ht1 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 1 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg tl) =
        (priceWord 1 (bitsRev (b :: tl)) : ℝ) * ((D_TR : ℝ) ^ tl.length * F_seg tl) := by
      rw [hp1]
      have hc := hcancel 0 (priceWord 1 (bitsRev (b :: tl)) : ℝ) (F_seg tl) ((D_TR : ℝ) ^ tl.length)
      rw [pow_one, pow_zero, mul_one] at hc; exact hc
    have ht2 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 2 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg (tl.drop 1)) =
        (priceWord 2 (bitsRev (b :: tl)) : ℝ) * (D_TR : ℝ) * ((D_TR : ℝ) ^ (tl.length - 1) * F_seg (tl.drop 1)) := by
      rw [hp2]
      have hc := hcancel 1 (priceWord 2 (bitsRev (b :: tl)) : ℝ) (F_seg (tl.drop 1)) ((D_TR : ℝ) ^ (tl.length - 1))
      rw [pow_one] at hc; exact hc
    have ht3 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 3 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg (tl.drop 2)) =
        (priceWord 3 (bitsRev (b :: tl)) : ℝ) * (D_TR : ℝ) ^ 2 * ((D_TR : ℝ) ^ (tl.length - 2) * F_seg (tl.drop 2)) := by
      rw [hp3]; exact hcancel 2 (priceWord 3 (bitsRev (b :: tl)) : ℝ) (F_seg (tl.drop 2)) ((D_TR : ℝ) ^ (tl.length - 2))
    have ht4 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 4 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg (tl.drop 3)) =
        (priceWord 4 (bitsRev (b :: tl)) : ℝ) * (D_TR : ℝ) ^ 3 * ((D_TR : ℝ) ^ (tl.length - 3) * F_seg (tl.drop 3)) := by
      rw [hp4]; exact hcancel 3 (priceWord 4 (bitsRev (b :: tl)) : ℝ) (F_seg (tl.drop 3)) ((D_TR : ℝ) ^ (tl.length - 3))
    have ht5 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 5 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg (tl.drop 4)) =
        (priceWord 5 (bitsRev (b :: tl)) : ℝ) * (D_TR : ℝ) ^ 4 * ((D_TR : ℝ) ^ (tl.length - 4) * F_seg (tl.drop 4)) := by
      rw [hp5]; exact hcancel 4 (priceWord 5 (bitsRev (b :: tl)) : ℝ) (F_seg (tl.drop 4)) ((D_TR : ℝ) ^ (tl.length - 4))
    have ht6 : (D_TR : ℝ) ^ (tl.length + 1) * ((priceWord 6 (bitsRev (b :: tl)) : ℝ) / (D_TR : ℝ) * F_seg (tl.drop 5)) =
        (priceWord 6 (bitsRev (b :: tl)) : ℝ) * (D_TR : ℝ) ^ 5 * ((D_TR : ℝ) ^ (tl.length - 5) * F_seg (tl.drop 5)) := by
      rw [hp6]; exact hcancel 5 (priceWord 6 (bitsRev (b :: tl)) : ℝ) (F_seg (tl.drop 5)) ((D_TR : ℝ) ^ (tl.length - 5))
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4, ht5, ht6]

/-! ## 3. Single-Word Impulse Contraction and Global Geometric Sum Bound -/

private lemma coeff6_mod_div (w : List Bool) (s : ℕ) (hs : s ≤ 8) :
    coeff6 (bitsRev w % 16384 / 2 ^ s) = coeff6 (bitsRev (w.drop s)) := by
  rw [bitsRev_mod_drop]
  unfold coeff6
  congr 1
  have h14 : 16384 = 2 ^ s * (64 * 2 ^ (8 - s)) := by
    interval_cases s <;> decide
  have h2s : 0 < 2 ^ s := Nat.pow_pos (by norm_num)
  have hq : bitsRev w % 16384 / 2 ^ s % 64 = bitsRev w / 2 ^ s % 64 := by
    have hdiv := Nat.div_add_mod (bitsRev w) 16384
    have : bitsRev w / 2 ^ s = (bitsRev w / 16384) * (64 * 2 ^ (8 - s)) + bitsRev w % 16384 / 2 ^ s := by
      have hdiv' : bitsRev w = 2 ^ s * (bitsRev w / 16384 * (64 * 2 ^ (8 - s))) + bitsRev w % 16384 := by
        calc bitsRev w = 16384 * (bitsRev w / 16384) + bitsRev w % 16384 := hdiv.symm
          _ = (2 ^ s * (64 * 2 ^ (8 - s))) * (bitsRev w / 16384) + bitsRev w % 16384 := by rw [h14]
          _ = 2 ^ s * (bitsRev w / 16384 * (64 * 2 ^ (8 - s))) + bitsRev w % 16384 := by ring
      conv_lhs => rw [hdiv']
      rw [Nat.mul_add_div h2s]
    rw [this]
    have hdvd : 64 ∣ bitsRev w / 16384 * (64 * 2 ^ (8 - s)) := by
      exact dvd_mul_of_dvd_right (dvd_mul_right 64 _) _
    obtain ⟨q, hq'⟩ := hdvd; rw [hq']; omega
  exact hq

/-- Key single-word Perron contraction: for any newest-first word `w` of length `≥ 14`,
`∑ e : Bool, weightAt (last14 (e :: w)) * (F_seg (e :: w))^(-(193/307)) ≤ (99999 / 100000) * weightAt (last14 w) * (F_seg w)^(-(193/307))`. -/
theorem F_seg_step_contraction (w : List Bool) (hw : 14 ≤ w.length) :
    let h := bitsRev w % 16384
    let h0 := (2 * h) % 16384
    let h1 := (2 * h + 1) % 16384
    (weightAt h0 : ℝ) * (F_seg (false :: w)) ^ (-(193 / 307 : ℝ)) +
    (weightAt h1 : ℝ) * (F_seg (true :: w)) ^ (-(193 / 307 : ℝ)) ≤
      (99999 / 100000 : ℝ) * (weightAt h : ℝ) * (F_seg w) ^ (-(193 / 307 : ℝ)) := by
  intro h h0 h1
  have hh_lt : h < 16384 := Nat.mod_lt _ (by decide)
  obtain ⟨r0, r1, hchk⟩ := checkHistAll_ok h hh_lt
  -- Connect `runImpulse9 h` to `F_scaled (w.drop s)` for `s = 14..0`!
  set u0 := F_scaled (w.drop 14)
  set u1 := F_scaled (w.drop 13)
  set u2 := F_scaled (w.drop 12)
  set u3 := F_scaled (w.drop 11)
  set u4 := F_scaled (w.drop 10)
  set u5 := F_scaled (w.drop 9)
  have hu_nn : 0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ u3 ∧ 0 ≤ u4 ∧ 0 ≤ u5 :=
    ⟨by unfold u0 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le,
     by unfold u1 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le,
     by unfold u2 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le,
     by unfold u3 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le,
     by unfold u4 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le,
     by unfold u5 F_scaled; exact mul_nonneg (by positivity) (F_seg_pos _).le⟩
  have hstep_dot : ∀ (s : ℕ) (hs : s ≤ 8) (v0 v1 v2 v3 v4 v5 : Vec6),
      dotVec6 v0 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 6)) →
      dotVec6 v1 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 5)) →
      dotVec6 v2 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 4)) →
      dotVec6 v3 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 3)) →
      dotVec6 v4 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 2)) →
      dotVec6 v5 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop (s + 1)) →
      dotVec6 (advance6 (h / 2 ^ s) v0 v1 v2 v3 v4 v5) u0 u1 u2 u3 u4 u5 = F_scaled (w.drop s) := by
    intro s hs v0 v1 v2 v3 v4 v5 e0 e1 e2 e3 e4 e5
    have hdot := dotVec6_advance6 (h / 2 ^ s) v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5
    have hfs := F_scaled_step (w.drop s) (by rw [List.length_drop]; omega)
    rw [coeff6_mod_div w s hs] at hdot
    simp only [List.drop_drop] at hfs
    rcases coeff6 (bitsRev (w.drop s)) with ⟨c1, c2, c3, c4, c5, c6⟩
    dsimp only at hdot hfs
    rw [hdot, e0, e1, e2, e3, e4, e5, hfs]
  have hd0 : dotVec6 ⟨1, 0, 0, 0, 0, 0⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 14) := by simp [dotVec6, u0]
  have hd1 : dotVec6 ⟨0, 1, 0, 0, 0, 0⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 13) := by simp [dotVec6, u1]
  have hd2 : dotVec6 ⟨0, 0, 1, 0, 0, 0⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 12) := by simp [dotVec6, u2]
  have hd3 : dotVec6 ⟨0, 0, 0, 1, 0, 0⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 11) := by simp [dotVec6, u3]
  have hd4 : dotVec6 ⟨0, 0, 0, 0, 1, 0⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 10) := by simp [dotVec6, u4]
  have hd5 : dotVec6 ⟨0, 0, 0, 0, 0, 1⟩ u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 9) := by simp [dotVec6, u5]
  set v6  := advance6 (h / 256) ⟨1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0⟩ ⟨0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1⟩
  set v7  := advance6 (h / 128) ⟨0,1,0,0,0,0⟩ ⟨0,0,1,0,0,0⟩ ⟨0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1⟩ v6
  set v8  := advance6 (h / 64)  ⟨0,0,1,0,0,0⟩ ⟨0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1⟩ v6 v7
  set v9  := advance6 (h / 32)  ⟨0,0,0,1,0,0⟩ ⟨0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1⟩ v6 v7 v8
  set v10 := advance6 (h / 16)  ⟨0,0,0,0,1,0⟩ ⟨0,0,0,0,0,1⟩ v6 v7 v8 v9
  set v11 := advance6 (h / 8)   ⟨0,0,0,0,0,1⟩ v6 v7 v8 v9 v10
  set v12 := advance6 (h / 4)   v6 v7 v8 v9 v10 v11
  set v13 := advance6 (h / 2)   v7 v8 v9 v10 v11 v12
  set v14 := advance6 h         v8 v9 v10 v11 v12 v13
  have hd6 : dotVec6 v6 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 8) := hstep_dot 8 (by omega) _ _ _ _ _ _ hd0 hd1 hd2 hd3 hd4 hd5
  have hd7 : dotVec6 v7 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 7) := hstep_dot 7 (by omega) _ _ _ _ _ _ hd1 hd2 hd3 hd4 hd5 hd6
  have hd8 : dotVec6 v8 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 6) := hstep_dot 6 (by omega) _ _ _ _ _ _ hd2 hd3 hd4 hd5 hd6 hd7
  have hd9 : dotVec6 v9 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 5) := hstep_dot 5 (by omega) _ _ _ _ _ _ hd3 hd4 hd5 hd6 hd7 hd8
  have hd10 : dotVec6 v10 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 4) := hstep_dot 4 (by omega) _ _ _ _ _ _ hd4 hd5 hd6 hd7 hd8 hd9
  have hd11 : dotVec6 v11 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 3) := hstep_dot 3 (by omega) _ _ _ _ _ _ hd5 hd6 hd7 hd8 hd9 hd10
  have hd12 : dotVec6 v12 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 2) := hstep_dot 2 (by omega) _ _ _ _ _ _ hd6 hd7 hd8 hd9 hd10 hd11
  have hd13 : dotVec6 v13 u0 u1 u2 u3 u4 u5 = F_scaled (w.drop 1) := hstep_dot 1 (by omega) _ _ _ _ _ _ hd7 hd8 hd9 hd10 hd11 hd12
  have hd14 : dotVec6 v14 u0 u1 u2 u3 u4 u5 = F_scaled w := by
    simpa only [Nat.pow_zero, Nat.div_one, List.drop_zero] using
      hstep_dot 0 (by omega) _ _ _ _ _ _ hd8 hd9 hd10 hd11 hd12 hd13
  have hchild : ∀ (e : Bool),
      dotVec6 (advance6 ((2 * h + if e then 1 else 0) % 16384) v9 v10 v11 v12 v13 v14) u0 u1 u2 u3 u4 u5 =
        F_scaled (e :: w) := fun e => by
    have hdot := dotVec6_advance6 ((2 * h + if e then 1 else 0) % 16384) v9 v10 v11 v12 v13 v14 u0 u1 u2 u3 u4 u5
    have hfs := F_scaled_step (e :: w) (by simp; omega)
    have hc_eq : coeff6 ((2 * h + if e then 1 else 0) % 16384) = coeff6 (bitsRev (e :: w)) := by
      unfold coeff6 bitsRev
      congr 1
      have hdvd : 64 ∣ 16384 := by decide
      rw [Nat.mod_mod_of_dvd _ hdvd]
      dsimp only [h]
      have h1 : 2 * (bitsRev w % 16384) % 64 = (2 * bitsRev w) % 64 := by omega
      cases e <;> simp <;> omega
    rw [hc_eq] at hdot
    simp only [List.drop_succ_cons, List.drop_zero] at hfs
    rcases coeff6 (bitsRev (e :: w)) with ⟨c1, c2, c3, c4, c5, c6⟩
    dsimp only at hdot hfs
    rw [hdot, hd9, hd10, hd11, hd12, hd13, hd14, hfs]
  -- Unpack `hchk : checkOneHistWithTree ratiosTree h r0 r1 = true`
  unfold checkOneHistWithTree at hchk
  have hrun_eq : runImpulse9 h = (v9, v10, v11, v12, v13, v14) := rfl
  rw [hrun_eq] at hchk; dsimp only at hchk
  set nxt0 := advance6 h0 v9 v10 v11 v12 v13 v14
  set nxt1 := advance6 h1 v9 v10 v11 v12 v13 v14
  rcases hm0 : minRatio6 nxt0 v14 with ⟨num0, div0⟩
  rcases hm1 : minRatio6 nxt1 v14 with ⟨num1, div1⟩
  rcases hr0 : BTree.getMSB 13 ratiosTree r0 with ⟨a0, b0, c0⟩
  rcases hr1 : BTree.getMSB 13 ratiosTree r1 with ⟨a1, b1, c1⟩
  rw [hm0, hm1, hr0, hr1] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hnum0, hdiv0⟩, heq0⟩, hnum1⟩, hdiv1⟩, heq1⟩, hout⟩ := hchk
  -- Helper deriving `(F_seg (e :: w))^(-193/307) ≤ (c / DEN_TR) * (F_seg w)^(-193/307)` for each child `e`!
  have hbound_child : ∀ (e : Bool) (nxt : Vec6) (num div rIdx a b0 c : ℕ),
      dotVec6 nxt u0 u1 u2 u3 u4 u5 = F_scaled (e :: w) →
      minRatio6 nxt v14 = (num, div) →
      BTree.getMSB 13 ratiosTree rIdx = (a, b0, c) →
      0 < num → 0 < div → num * b0 = div * a →
      (F_seg (e :: w)) ^ (-(193 / 307 : ℝ)) ≤ ((c : ℝ) / (DEN_TR : ℝ)) * (F_seg w) ^ (-(193 / 307 : ℝ)) := by
    intro e nxt num div rIdx a b0 c hdot hm hr hnum hdiv heq_ab
    have hmr := minRatio6_le nxt v14 (by rw [hm]; exact hdiv)
    rw [hm] at hmr; dsimp only at hmr
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hmr
    -- Multiply each `m_j` by `u_j ≥ 0` and sum!
    have hsum_le : (num : ℝ) * ((D_TR : ℝ) * F_scaled w) ≤ (div : ℝ) * F_scaled (e :: w) := by
      rw [← hd14, ← hdot]; unfold dotVec6
      have hterm : ∀ (x y : ℕ) (u : ℝ), 0 ≤ u → num * (D_TR * y) ≤ div * x →
          (num : ℝ) * ((D_TR : ℝ) * ((y : ℝ) * u)) ≤ (div : ℝ) * ((x : ℝ) * u) := fun x y u hu hxy => by
        have hxyR : ((num * (D_TR * y) : ℕ) : ℝ) ≤ ((div * x : ℕ) : ℝ) := Nat.cast_le.mpr hxy
        push_cast at hxyR
        nlinarith
      have t0 := hterm nxt.v0 v14.v0 u0 hu_nn.1 m0
      have t1 := hterm nxt.v1 v14.v1 u1 hu_nn.2.1 m1
      have t2 := hterm nxt.v2 v14.v2 u2 hu_nn.2.2.1 m2
      have t3 := hterm nxt.v3 v14.v3 u3 hu_nn.2.2.2.1 m3
      have t4 := hterm nxt.v4 v14.v4 u4 hu_nn.2.2.2.2.1 m4
      have t5 := hterm nxt.v5 v14.v5 u5 hu_nn.2.2.2.2.2 m5
      linarith
    -- Cancel `(D_TR : ℝ) ^ (w.length + 1) > 0` to get `num * F_seg w ≤ div * F_seg (e :: w)`!
    have hDpow_pos : (0 : ℝ) < (D_TR : ℝ) ^ (w.length + 1) := by unfold D_TR; positivity
    have hF_ratio : (num : ℝ) * F_seg w ≤ (div : ℝ) * F_seg (e :: w) := by
      unfold F_scaled at hsum_le
      simp only [List.length_cons] at hsum_le
      have h1' : (num : ℝ) * ((D_TR : ℝ) * ((D_TR : ℝ) ^ w.length * F_seg w)) =
          ((num : ℝ) * F_seg w) * (D_TR : ℝ) ^ (w.length + 1) := by rw [pow_succ']; ring
      have h2' : (div : ℝ) * ((D_TR : ℝ) ^ (w.length + 1) * F_seg (e :: w)) =
          ((div : ℝ) * F_seg (e :: w)) * (D_TR : ℝ) ^ (w.length + 1) := by ring
      rw [h1', h2'] at hsum_le
      exact le_of_mul_le_mul_right hsum_le hDpow_pos
    -- Unpack `checkOneRatio` from `checkRatiosAll_ok`!
    have hrc := BTree.all_getMSB 13 ratiosTree rIdx checkRatiosAll_ok
    rw [hr] at hrc; unfold checkOneRatio at hrc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
    obtain ⟨⟨ha_pos, hb0_pos⟩, hpow_nat⟩ := hrc
    have hFw_pos : 0 < F_seg w := F_seg_pos w
    have hFew_pos : 0 < F_seg (e :: w) := F_seg_pos (e :: w)
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hb0R : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0_pos
    have hdivR : (0 : ℝ) < (div : ℝ) := by exact_mod_cast hdiv
    have hDENR : (0 : ℝ) < (DEN_TR : ℝ) := by unfold DEN_TR; norm_num
    -- `F_seg w / F_seg (e :: w) ≤ b0 / a`
    have hq_le : F_seg w / F_seg (e :: w) ≤ (b0 : ℝ) / (a : ℝ) := by
      rw [div_le_div_iff₀ hFew_pos haR]
      have heqR : (num : ℝ) * (b0 : ℝ) = (div : ℝ) * (a : ℝ) := by exact_mod_cast heq_ab
      have hmul : (F_seg w * (a : ℝ)) * (div : ℝ) ≤ ((b0 : ℝ) * F_seg (e :: w)) * (div : ℝ) := by
        calc (F_seg w * (a : ℝ)) * (div : ℝ) = F_seg w * ((div : ℝ) * (a : ℝ)) := by ring
          _ = F_seg w * ((num : ℝ) * (b0 : ℝ)) := by rw [← heqR]
          _ = (b0 : ℝ) * ((num : ℝ) * F_seg w) := by ring
          _ ≤ (b0 : ℝ) * ((div : ℝ) * F_seg (e :: w)) := mul_le_mul_of_nonneg_left hF_ratio hb0R.le
          _ = ((b0 : ℝ) * F_seg (e :: w)) * (div : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hdivR
    -- `(b0 / a)^(193 / 307) ≤ c / DEN_TR` from `hpow_nat : b0^193 * DEN_TR^307 ≤ c^307 * a^193`!
    have hrpow_le : ((b0 : ℝ) / (a : ℝ)) ^ ((193 : ℝ) / 307) ≤ (c : ℝ) / (DEN_TR : ℝ) := by
      refine rpow_div_le_of_pow_le (a := 193) (b := 307) (by positivity) (by positivity) (by norm_num) ?_
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos haR 193) (pow_pos hDENR 307)]
      have hpR : ((b0 ^ P_TR * DEN_TR ^ B_TR : ℕ) : ℝ) ≤ ((c ^ B_TR * a ^ P_TR : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpow_nat
      unfold P_TR B_TR at hpR; push_cast at hpR; exact hpR
    have hstep1 : (F_seg w / F_seg (e :: w)) ^ ((193 : ℝ) / 307) ≤ (c : ℝ) / (DEN_TR : ℝ) :=
      (Real.rpow_le_rpow (div_nonneg hFw_pos.le hFew_pos.le) hq_le (by norm_num)).trans hrpow_le
    rw [Real.div_rpow hFw_pos.le hFew_pos.le] at hstep1
    have hneg_eq : ∀ {x : ℝ}, 0 < x → x ^ (-(193 / 307 : ℝ)) = (x ^ ((193 : ℝ) / 307))⁻¹ := fun hx => by
      rw [Real.rpow_neg hx.le]
    rw [hneg_eq hFew_pos, hneg_eq hFw_pos]
    have h1 : (F_seg w ^ ((193 : ℝ) / 307)) / (F_seg (e :: w) ^ ((193 : ℝ) / 307)) ≤ (c : ℝ) / (DEN_TR : ℝ) := hstep1
    have hpFw : 0 < F_seg w ^ ((193 : ℝ) / 307) := Real.rpow_pos_of_pos hFw_pos _
    rw [div_eq_mul_inv] at h1
    have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpFw.le)
    rwa [mul_comm (F_seg w ^ ((193 : ℝ) / 307)), mul_assoc, mul_inv_cancel₀ hpFw.ne', mul_one] at this
  have hb0 := hbound_child false nxt0 num0 div0 r0 a0 b0 c0 (by simpa [nxt0, h0] using hchild false) hm0 hr0 hnum0 hdiv0 heq0
  have hb1 := hbound_child true nxt1 num1 div1 r1 a1 b1 c1 (by simpa [nxt1, h1] using hchild true) hm1 hr1 hnum1 hdiv1 heq1
  have hw0_nn : (0 : ℝ) ≤ (weightAt h0 : ℝ) := Nat.cast_nonneg _
  have hw1_nn : (0 : ℝ) ≤ (weightAt h1 : ℝ) := Nat.cast_nonneg _
  have hF_nn : 0 ≤ (F_seg w) ^ (-(193 / 307 : ℝ)) := (Real.rpow_pos_of_pos (F_seg_pos w) _).le
  have houtR : ((weightAt h0 * c0 + weightAt h1 * c1 : ℕ) : ℝ) * 100000 ≤
      99999 * (DEN_TR : ℝ) * (weightAt h : ℝ) := by
    have hlt := Nat.cast_lt (α := ℝ).mpr hout
    dsimp only [h0, h1]
    push_cast at hlt ⊢; linarith
  have hDEN_pos : (0 : ℝ) < (DEN_TR : ℝ) := by unfold DEN_TR; norm_num
  have hcomb : (weightAt h0 : ℝ) * ((c0 : ℝ) / (DEN_TR : ℝ)) +
      (weightAt h1 : ℝ) * ((c1 : ℝ) / (DEN_TR : ℝ)) ≤
      (99999 / 100000 : ℝ) * (weightAt h : ℝ) := by
    have h1' : (weightAt h0 : ℝ) * ((c0 : ℝ) / (DEN_TR : ℝ)) + (weightAt h1 : ℝ) * ((c1 : ℝ) / (DEN_TR : ℝ)) =
        (((weightAt h0 * c0 + weightAt h1 * c1 : ℕ) : ℝ)) / (DEN_TR : ℝ) := by push_cast; ring
    rw [h1', div_le_iff₀ hDEN_pos]; linarith
  calc (weightAt h0 : ℝ) * (F_seg (false :: w)) ^ (-(193 / 307 : ℝ)) +
        (weightAt h1 : ℝ) * (F_seg (true :: w)) ^ (-(193 / 307 : ℝ))
      ≤ (weightAt h0 : ℝ) * (((c0 : ℝ) / (DEN_TR : ℝ)) * (F_seg w) ^ (-(193 / 307 : ℝ))) +
        (weightAt h1 : ℝ) * (((c1 : ℝ) / (DEN_TR : ℝ)) * (F_seg w) ^ (-(193 / 307 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hb0 hw0_nn) (mul_le_mul_of_nonneg_left hb1 hw1_nn)
    _ = ((weightAt h0 : ℝ) * ((c0 : ℝ) / (DEN_TR : ℝ)) + (weightAt h1 : ℝ) * ((c1 : ℝ) / (DEN_TR : ℝ))) *
        (F_seg w) ^ (-(193 / 307 : ℝ)) := by ring
    _ ≤ ((99999 / 100000 : ℝ) * (weightAt h : ℝ)) * (F_seg w) ^ (-(193 / 307 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcomb hF_nn
    _ = (99999 / 100000 : ℝ) * (weightAt h : ℝ) * (F_seg w) ^ (-(193 / 307 : ℝ)) := by ring

/-- Strict geometric ratio `< 1` with `ε = 10^(-6)` budget slack! -/
noncomputable def transferRho : ℝ :=
  (99999 / 100000 : ℝ) * ((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307)

lemma transferRho_pos : 0 < transferRho := by
  unfold transferRho; positivity

lemma transferRho_lt_one : transferRho < 1 := by
  unfold transferRho
  have h1 : ((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307) < (100000 : ℝ) / 99999 := by
    have hpow : (((1000001 : ℝ) / 1000000) ^ 193) < ((100000 : ℝ) / 99999) ^ 307 := by
      rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hnat : (99999 ^ 307 * 1000001 ^ 193 : ℝ) < (100000 ^ 307 * 1000000 ^ 193 : ℝ) := by
        exact_mod_cast perturbation_margin_ok
      rw [mul_comm (1000001 ^ 193 : ℝ)]; exact hnat
    have hne : ((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307) ≤ (100000 : ℝ) / 99999 :=
      rpow_div_le_of_pow_le (a := 193) (b := 307) (by positivity) (by positivity) (by norm_num) hpow.le
    refine lt_of_le_of_ne hne fun heq => ?_
    have hpow_eq : (((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307)) ^ (307 : ℝ) =
        ((100000 : ℝ) / 99999) ^ (307 : ℝ) := congrArg (· ^ (307 : ℝ)) heq
    rw [← Real.rpow_mul (by positivity)] at hpow_eq
    have hmul : ((193 : ℝ) / 307) * 307 = 193 := by norm_num
    rw [hmul] at hpow_eq
    have h193 : ((1000001 : ℝ) / 1000000) ^ (193 : ℝ) = ((1000001 : ℝ) / 1000000) ^ (193 : ℕ) :=
      Real.rpow_natCast _ 193
    have h307 : ((100000 : ℝ) / 99999) ^ (307 : ℝ) = ((100000 : ℝ) / 99999) ^ (307 : ℕ) :=
      Real.rpow_natCast _ 307
    rw [h193, h307] at hpow_eq
    linarith
  have hpos : (0 : ℝ) < 99999 / 100000 := by norm_num
  calc (99999 / 100000 : ℝ) * ((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307)
      < (99999 / 100000 : ℝ) * ((100000 : ℝ) / 99999) := mul_lt_mul_of_pos_left h1 hpos
    _ = 1 := by norm_num

/-- Convert a finite binary vector `Fin n → Bool` into a newest-first `List Bool` of length `n`. -/
def vecToWord : ∀ {n : ℕ}, (Fin n → Bool) → List Bool
  | 0, _ => []
  | _ + 1, v => v 0 :: vecToWord (fun i => v i.succ)

lemma vecToWord_length : ∀ {n : ℕ} (v : Fin n → Bool), (vecToWord v).length = n
  | 0, _ => rfl
  | _ + 1, v => by simp [vecToWord, vecToWord_length]

/-- Weighted Perron potential at depth `n`: `∑_{v : Fin n → Bool} weightAt(last14 v) * (F_seg v)^(-193/307)`. -/
noncomputable def perronPhi (n : ℕ) : ℝ :=
  ∑ v : Fin n → Bool,
    (weightAt (bitsRev (vecToWord v) % 16384) : ℝ) * (F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))

lemma perronPhi_step (n : ℕ) (hn : 14 ≤ n) :
    perronPhi (n + 1) ≤ (99999 / 100000 : ℝ) * perronPhi n := by
  unfold perronPhi
  -- Split `Fin (n + 1) → Bool` into `(e : Bool) × (v : Fin n → Bool)` via `Fin.cons`!
  let eEquiv : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, fun i => f i.succ)
      left_inv := fun ⟨b, v⟩ => by ext <;> simp
      right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Fintype.sum_bool]
  have hcons : ∀ b : Bool, vecToWord (eEquiv (b, v)) = b :: vecToWord v := fun b => by
    simp [eEquiv, vecToWord]
  rw [hcons true, hcons false]
  have hmod_f : bitsRev (false :: vecToWord v) % 16384 = (2 * (bitsRev (vecToWord v) % 16384)) % 16384 := by
    simp only [bitsRev, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
  have hmod_t : bitsRev (true :: vecToWord v) % 16384 = (2 * (bitsRev (vecToWord v) % 16384) + 1) % 16384 := by
    simp only [bitsRev, ↓reduceIte]; omega
  rw [hmod_f, hmod_t, add_comm]
  have hstep := F_seg_step_contraction (vecToWord v) (by rw [vecToWord_length]; exact hn)
  dsimp only at hstep
  linarith

/-- **Master Transfer Geometric Contraction Theorem**:
There exists a constant `C_tr > 0` such that for ALL `n : ℕ`,
`∑_{v : Fin n → Bool} ((1000001 / 1000000)^(-n) * F_seg (vecToWord v))^(-(193 / 307)) ≤ C_tr * transferRho ^ n`! -/
theorem F_seg_inv_rpow_sum_le :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ n : ℕ,
      (∑ v : Fin n → Bool,
        (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ≤
      C_tr * transferRho ^ n := by
  have hphi_le : ∀ k : ℕ, perronPhi (14 + k) ≤ (99999 / 100000 : ℝ) ^ k * perronPhi 14 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := perronPhi_step (14 + k) (by omega)
      have h2 : (99999 / 100000 : ℝ) * perronPhi (14 + k) ≤
          (99999 / 100000 : ℝ) * ((99999 / 100000 : ℝ) ^ k * perronPhi 14) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc perronPhi (14 + (k + 1)) = perronPhi (14 + k + 1) := by ring_nf
        _ ≤ (99999 / 100000 : ℝ) * perronPhi (14 + k) := h1
        _ ≤ (99999 / 100000 : ℝ) ^ (k + 1) * perronPhi 14 := by rw [pow_succ']; linarith
  -- Since `weightAt h ≥ 1` for all `h`, `∑ (F_seg v)^(-193/307) ≤ perronPhi n`!
  have hsum_le_phi : ∀ n, (∑ v : Fin n → Bool, (F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ≤ perronPhi n := by
    intro n; unfold perronPhi
    apply Finset.sum_le_sum; intro v _
    have hw1 : (1 : ℝ) ≤ (weightAt (bitsRev (vecToWord v) % 16384) : ℝ) := by
      exact_mod_cast weightAt_pos (bitsRev (vecToWord v) % 16384)
    have hnn : 0 ≤ (F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ)) :=
      (Real.rpow_pos_of_pos (F_seg_pos _) _).le
    nlinarith
  have hslack_factor : ∀ (n : ℕ) (v : Fin n → Bool),
      (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ)) =
      (((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307)) ^ n * (F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ)) := by
    intro n v
    rw [Real.mul_rpow (by positivity) (F_seg_pos _).le]
    congr 1
    have hinv : ((1000000 : ℝ) / 1000001) ^ n = (((1000001 : ℝ) / 1000000) ^ n)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
  -- Choose `C_tr` covering both `n < 14` (finite max) and `n ≥ 14`!
  let M_init : ℝ := ∑ m ∈ Finset.range 14,
    (∑ v : Fin m → Bool, (((1000000 : ℝ) / 1000001) ^ m * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) /
      transferRho ^ m
  let C_tail : ℝ := perronPhi 14 / (99999 / 100000 : ℝ) ^ 14
  refine ⟨max M_init C_tail + 1, ?_, fun n => ?_⟩
  · have hM_nn : 0 ≤ M_init := Finset.sum_nonneg fun m _ =>
      div_nonneg (Finset.sum_nonneg fun v _ => (Real.rpow_pos_of_pos (mul_pos (by positivity) (F_seg_pos _)) _).le)
        (pow_pos transferRho_pos m).le
    have hle : M_init ≤ max M_init C_tail := le_max_left _ _
    linarith
  · by_cases hn : n < 14
    · have hterm_le : (∑ v : Fin n → Bool, (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) /
          transferRho ^ n ≤ M_init := by
        apply Finset.single_le_sum (f := fun m =>
          (∑ v : Fin m → Bool, (((1000000 : ℝ) / 1000001) ^ m * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) /
            transferRho ^ m)
        · intro m _
          exact div_nonneg (Finset.sum_nonneg fun v _ => (Real.rpow_pos_of_pos (mul_pos (by positivity) (F_seg_pos _)) _).le)
            (pow_pos transferRho_pos m).le
        · exact Finset.mem_range.mpr hn
      have hrho_pos : 0 < transferRho ^ n := pow_pos transferRho_pos n
      rw [div_le_iff₀ hrho_pos] at hterm_le
      have hC : M_init ≤ max M_init C_tail + 1 := by linarith [le_max_left M_init C_tail]
      exact hterm_le.trans (mul_le_mul_of_nonneg_right hC hrho_pos.le)
    · have hn14 : 14 ≤ n := by omega
      simp_rw [hslack_factor]
      rw [← Finset.mul_sum]
      have hsum : (∑ v : Fin n → Bool, (F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ≤
          (99999 / 100000 : ℝ) ^ (n - 14) * perronPhi 14 := by
        have hstep := hphi_le (n - 14)
        rw [show 14 + (n - 14) = n by omega] at hstep
        exact (hsum_le_phi n).trans hstep
      have hpow_fac : (99999 / 100000 : ℝ) ^ (n - 14) * perronPhi 14 =
          C_tail * (99999 / 100000 : ℝ) ^ n := by
        dsimp only [C_tail]
        have hpos14 : (99999 / 100000 : ℝ) ^ 14 ≠ 0 := by positivity
        have hsplit : (99999 / 100000 : ℝ) ^ n = (99999 / 100000 : ℝ) ^ 14 * (99999 / 100000 : ℝ) ^ (n - 14) := by
          rw [← pow_add, Nat.add_sub_cancel' hn14]
        rw [hsplit]; field_simp [hpos14]
      rw [hpow_fac] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (pow_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < (1000001 : ℝ) / 1000000) ((193 : ℝ) / 307)).le n)
      have hrho_pow : (((1000001 : ℝ) / 1000000) ^ ((193 : ℝ) / 307)) ^ n * (C_tail * (99999 / 100000 : ℝ) ^ n) =
          C_tail * transferRho ^ n := by
        unfold transferRho; rw [mul_pow]; ring
      rw [hrho_pow] at hmul
      have hC : C_tail ≤ max M_init C_tail + 1 := by linarith [le_max_right M_init C_tail]
      exact hmul.trans (mul_le_mul_of_nonneg_right hC (pow_pos transferRho_pos n).le)

end EqualSumsRandomSets
