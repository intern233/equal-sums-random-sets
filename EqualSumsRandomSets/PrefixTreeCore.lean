import EqualSumsRandomSets.UpperCertShapes.ShapesMaster
import EqualSumsRandomSets.UpperCertTransfer.TransferMaster
import EqualSumsRandomSets.UpperCertLowRank.VarCore
import EqualSumsRandomSets.LimitExistence
import EqualSumsRandomSets.RenewalForestCerts
import Mathlib.Analysis.MeanInequalities

/-!
# Depth-6 Prefix-Tree Budget, First-Passage Telescoping, and Exponent Amplification (`PrefixTreeCore`)

Proves the complete deterministic prefix-tree engine connecting:
1. `UniversalFifteenCapHyp` + `active_shape_depth6_budget` → pointwise depth-6 budget (`g = 986123 / 10^7`).
2. `checkDPPrices_ok`, `checkDP3..5_ok` → exact DP soundness bounding active depth-1..6 price sums by
   `priceSide 0 + priceSide 1`.
3. Telescoping first-passage inequality + discrete Hölder (`p = 500/193`, `q = 500/307`) +
   `F_seg_inv_rpow_sum_le` (`TransferMaster`) → universal prefix-tree `193/500`-power sum bound
   `∑_{n ≤ N} ∑_{|w| = n} t(w)^(193/500) ≤ C_tree * t([])^(193/500)`.
4. Concrete contracted binary `PrefixTree L` with sibling ordering by descending split scale (`t_L ≥ t_R`),
   depth-6 boundary representatives (`≤ 128` rows), exact LCA visibility projection `projGt s`,
   pointwise 15-projection budget aligned with fixed `subReps sub w`, and the cardinality bound
   `(Y.card - 1) * t_lo^(193/500) ≤ C_tree * t_root^(193/500)`.
5. Amplification from `(k - 1) * beta k ^ (193/500) ≤ C` + `beta_pow_le_beta_pow` + `RenewalForestCerts`
   → `∀ k ≥ 2, beta k ≤ k ^ (-(500/193))` and `∃ ζ, Tendsto zetaRatio atTop (nhds ζ) ∧ 0.3554943 < ζ ≤ 193/500`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset Filter

/-! ## 1. Universal 15-Projection Cap Interface & Pointwise Budget -/

/-- Exact statement of the unconditional 15-projection deficit cap proved in `UpperCertLowRank.Master`. -/
def UniversalFifteenCapHyp : Prop :=
  ∀ {r : ℕ} {a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin r → Bool)},
    Disjoint a11 a12 → Disjoint a21 a22 → Disjoint (a11 ∪ a12) (a21 ∪ a22) →
    Disjoint b11 b12 → Disjoint b21 b22 → Disjoint (b11 ∪ b12) (b21 ∪ b22) →
    Disjoint ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)) →
    IsCoordSplit ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)) →
    IsCoordSplit (a11 ∪ a12) (a21 ∪ a22) → IsCoordSplit (b11 ∪ b12) (b21 ∪ b22) →
    IsCoordSplit a11 a12 → IsCoordSplit a21 a22 →
    IsCoordSplit b11 b12 → IsCoordSplit b21 b22 →
    (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))).card ≤ 128 →
    ∀ (p : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ),
      (∀ f, 0 ≤ p f) → (∑ f, p f = 1) →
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
        (getFifteenCap a11.card a12.card a21.card a22.card b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ)

/-- Fundamental two-row deficit constant `g = G_SH / U_CAP = 986123 / 10^7`. -/
noncomputable def gBudget : ℝ := (G_SH : ℝ) / (U_CAP : ℝ)

lemma gBudget_pos : 0 < gBudget := by
  unfold gBudget G_SH U_CAP; norm_num

/-- Two subsets `S₁, S₂ ⊆ X` have the same `nodeDeficit` if they are equal or both have `card ≤ 1`. -/
lemma nodeDeficit_congr_set {r : ℕ} {X S₁ S₂ : Finset (Fin r → Bool)}
    (h1 : S₁ ⊆ X) (h2 : S₂ ⊆ X) (p : {f // f ∈ boolAffineForms X} → ℝ)
    (heq : S₁ = S₂ ∨ (S₁.card ≤ 1 ∧ S₂.card ≤ 1)) :
    nodeDeficit h1 p = nodeDeficit h2 p := by
  rcases heq with rfl | ⟨c1, c2⟩
  · rfl
  · rw [nodeDeficit_eq_zero_of_le_one h1 c1, nodeDeficit_eq_zero_of_le_one h2 c2]

/-- Weighted 15-projection deficit sum (weights `1` on depths 0..2 and `3/5` on depth 3, scaled by 5). -/
noncomputable def fifteenDeficit5 {r : ℕ}
    (a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin r → Bool))
    (p : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ) : ℝ :=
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
       nodeDeficit (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)) p)

/-- Combining `active_shape_depth6_budget` with `UniversalFifteenCapHyp` yields the single-scale
weighted price + 15-projection deficit budget `g * (P / D_TR) + (1/5) * D15 ≤ g`. -/
theorem pointwise_shape_budget (h15 : UniversalFifteenCapHyp) {r : ℕ}
    {a11 a12 a21 a22 b11 b12 b21 b22 : Finset (Fin r → Bool)}
    (hda1 : Disjoint a11 a12) (hda2 : Disjoint a21 a22) (hda : Disjoint (a11 ∪ a12) (a21 ∪ a22))
    (hdb1 : Disjoint b11 b12) (hdb2 : Disjoint b21 b22) (hdb : Disjoint (b11 ∪ b12) (b21 ∪ b22))
    (hdAB : Disjoint ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsAB : IsCoordSplit ((a11 ∪ a12) ∪ (a21 ∪ a22)) ((b11 ∪ b12) ∪ (b21 ∪ b22)))
    (hsA : IsCoordSplit (a11 ∪ a12) (a21 ∪ a22)) (hsB : IsCoordSplit (b11 ∪ b12) (b21 ∪ b22))
    (hsa1 : IsCoordSplit a11 a12) (hsa2 : IsCoordSplit a21 a22)
    (hsb1 : IsCoordSplit b11 b12) (hsb2 : IsCoordSplit b21 b22)
    (hL : validSide1 a11.card a12.card a21.card a22.card = true)
    (hR : validSide1 b11.card b12.card b21.card b22.card = true)
    (hord : 2 ≤ b11.card + b12.card + b21.card + b22.card →
      2 ≤ a11.card + a12.card + a21.card + a22.card)
    (hcard : (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))).card ≤ 128)
    (p : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    gBudget * (((priceSide 0 a11.card a12.card a21.card a22.card +
                 priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ) / (D_TR : ℝ)) +
      (1 / 5 : ℝ) * fifteenDeficit5 a11 a12 a21 a22 b11 b12 b21 b22 p ≤ gBudget := by
  have hsh := active_shape_depth6_budget hL hR hord
  have hshR : (5 : ℝ) * (G_SH : ℝ) *
      (((priceSide 0 a11.card a12.card a21.card a22.card +
         priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ)) +
      (FIX_SH : ℝ) * (getFifteenCap a11.card a12.card a21.card a22.card
        b11.card b12.card b21.card b22.card : ℝ) ≤
      (5 : ℝ) * (FIX_SH : ℝ) * (G_SH : ℝ) := by
    exact_mod_cast hsh
  have hcap : fifteenDeficit5 a11 a12 a21 a22 b11 b12 b21 b22 p ≤
      (getFifteenCap a11.card a12.card a21.card a22.card
        b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ) :=
    h15 hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard p hp0 hp1
  have hfix : (FIX_SH : ℝ) = (D_TR : ℝ) := by unfold FIX_SH D_TR; norm_num
  have hDpos : (0 : ℝ) < (D_TR : ℝ) := by unfold D_TR; norm_num
  have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by unfold U_CAP; norm_num
  have hden_pos : (0 : ℝ) < 5 * (D_TR : ℝ) * (U_CAP : ℝ) := by positivity
  rw [hfix] at hshR
  have hdiv : (5 * (G_SH : ℝ) *
      ((priceSide 0 a11.card a12.card a21.card a22.card +
        priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ) +
      (D_TR : ℝ) * (getFifteenCap a11.card a12.card a21.card a22.card
        b11.card b12.card b21.card b22.card : ℝ)) / (5 * (D_TR : ℝ) * (U_CAP : ℝ)) ≤
      (5 * (D_TR : ℝ) * (G_SH : ℝ)) / (5 * (D_TR : ℝ) * (U_CAP : ℝ)) :=
    div_le_div_of_nonneg_right hshR hden_pos.le
  have hLHS : (5 * (G_SH : ℝ) *
      ((priceSide 0 a11.card a12.card a21.card a22.card +
        priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ) +
      (D_TR : ℝ) * (getFifteenCap a11.card a12.card a21.card a22.card
        b11.card b12.card b21.card b22.card : ℝ)) / (5 * (D_TR : ℝ) * (U_CAP : ℝ)) =
      gBudget * (((priceSide 0 a11.card a12.card a21.card a22.card +
                   priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ) / (D_TR : ℝ)) +
      (1 / 5 : ℝ) * ((getFifteenCap a11.card a12.card a21.card a22.card
        b11.card b12.card b21.card b22.card : ℝ) / (U_CAP : ℝ)) := by
    unfold gBudget; field_simp [hDpos.ne', hUpos.ne']
  have hRHS : (5 * (D_TR : ℝ) * (G_SH : ℝ)) / (5 * (D_TR : ℝ) * (U_CAP : ℝ)) = gBudget := by
    unfold gBudget; field_simp [hDpos.ne', hUpos.ne']
  rw [hLHS, hRHS] at hdiv
  linarith

/-! ## 2. Depth-6 DP Price Soundness -/

lemma priceD1_eq_priceWord {w : ℕ} (hw : w < 2) : priceD1 w = priceWord 1 w := by
  have hc := checkDPPrices_ok
  unfold checkDPPrices at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 1)]
  interval_cases w
  · simpa using hc.1.1.1
  · simpa using hc.1.1.2

lemma priceD2_eq_priceWord {w : ℕ} (hw : w < 4) : priceD2 w = priceWord 2 w := by
  have hc := checkDPPrices_ok
  unfold checkDPPrices at hc
  simp only [Bool.and_eq_true] at hc
  have h := List.all_eq_true.mp hc.1.2 w (List.mem_range.mpr hw)
  rw [beq_iff_eq] at h
  unfold priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 2)]
  simpa using h

lemma priceD3_eq_priceWord {w : ℕ} (hw : w < 8) : priceD3 w = priceWord 3 w := by
  unfold priceD3 priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 3)]; rfl

lemma priceD4_eq_priceWord {w : ℕ} (hw : w < 16) : priceD4 w = priceWord 4 w := by
  unfold priceD4 priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 4)]; rfl

lemma priceD5_eq_priceWord {w : ℕ} (hw : w < 32) : priceD5 w = priceWord 5 w := by
  unfold priceD5 priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 5)]; rfl

lemma priceD6_eq_priceWord {w : ℕ} (hw : w < 64) : priceD6 w = priceWord 6 w := by
  have hc := checkDPPrices_ok
  unfold checkDPPrices at hc
  simp only [Bool.and_eq_true] at hc
  have h := List.all_eq_true.mp hc.2 w (List.mem_range.mpr hw)
  rw [beq_iff_eq] at h
  unfold priceWord
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 6)]
  simpa using h

lemma dp5_one {w : ℕ} (hw : w < 32) : dp5 w 1 = 0 := by
  have h := List.all_eq_true.mp checkDP5_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma dp5_step {w n0 n1 : ℕ} (hw : w < 32) (hn0 : 1 ≤ n0 ∧ n0 ≤ 2) (hn1 : 1 ≤ n1 ∧ n1 ≤ 2)
    (hord : 2 ≤ n1 → 2 ≤ n0) :
    (if n0 = 1 then 0 else priceWord 6 (2 * w)) +
      (if n1 = 1 then 0 else priceWord 6 (2 * w + 1)) + priceWord 5 w ≤ dp5 w (n0 + n1) := by
  have h := List.all_eq_true.mp checkDP5_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true] at h
  have h0 := List.all_eq_true.mp h.2 (n0 - 1) (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 (n1 - 1) (List.mem_range.mpr (by omega))
  have hn0e : n0 - 1 + 1 = n0 := by omega
  have hn1e : n1 - 1 + 1 = n1 := by omega
  simp only [hn0e, hn1e] at h1
  have hno : ¬ (decide (2 ≤ n1) = true ∧ decide (n0 < 2) = true) := by
    simp only [decide_eq_true_eq]; omega
  rw [if_neg hno, decide_eq_true_eq] at h1
  rw [priceD6_eq_priceWord (by omega), priceD6_eq_priceWord (by omega), priceD5_eq_priceWord hw] at h1
  simpa [beq_iff_eq] using h1

lemma dp4_one {w : ℕ} (hw : w < 16) : dp4 w 1 = 0 := by
  have h := List.all_eq_true.mp checkDP4_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma dp4_step {w n0 n1 : ℕ} (hw : w < 16) (hn0 : 1 ≤ n0 ∧ n0 ≤ 4) (hn1 : 1 ≤ n1 ∧ n1 ≤ 4)
    (hord : 2 ≤ n1 → 2 ≤ n0) :
    dp5 (2 * w) n0 + dp5 (2 * w + 1) n1 + priceWord 4 w ≤ dp4 w (n0 + n1) := by
  have h := List.all_eq_true.mp checkDP4_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true] at h
  have h0 := List.all_eq_true.mp h.2 (n0 - 1) (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 (n1 - 1) (List.mem_range.mpr (by omega))
  have hn0e : n0 - 1 + 1 = n0 := by omega
  have hn1e : n1 - 1 + 1 = n1 := by omega
  simp only [hn0e, hn1e] at h1
  have hno : ¬ (decide (2 ≤ n1) = true ∧ decide (n0 < 2) = true) := by
    simp only [decide_eq_true_eq]; omega
  rw [if_neg hno, decide_eq_true_eq] at h1
  rwa [priceD4_eq_priceWord hw] at h1

lemma dp3_one {w : ℕ} (hw : w < 8) : dp3 w 1 = 0 := by
  have h := List.all_eq_true.mp checkDP3_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma dp3_step {w n0 n1 : ℕ} (hw : w < 8) (hn0 : 1 ≤ n0 ∧ n0 ≤ 8) (hn1 : 1 ≤ n1 ∧ n1 ≤ 8)
    (hord : 2 ≤ n1 → 2 ≤ n0) :
    dp4 (2 * w) n0 + dp4 (2 * w + 1) n1 + priceWord 3 w ≤ dp3 w (n0 + n1) := by
  have h := List.all_eq_true.mp checkDP3_ok w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true] at h
  have h0 := List.all_eq_true.mp h.2 (n0 - 1) (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 (n1 - 1) (List.mem_range.mpr (by omega))
  have hn0e : n0 - 1 + 1 = n0 := by omega
  have hn1e : n1 - 1 + 1 = n1 := by omega
  simp only [hn0e, hn1e] at h1
  have hno : ¬ (decide (2 ≤ n1) = true ∧ decide (n0 < 2) = true) := by
    simp only [decide_eq_true_eq]; omega
  rw [if_neg hno, decide_eq_true_eq] at h1
  rwa [priceD3_eq_priceWord hw] at h1

/-! ## 3. Telescoping First-Passage Inequality & `193/500`-Power Sum Bound -/

/-- Slack factor `1 / (1 + 10^-6) = 1000000 / 1000001`. -/
noncomputable def epsSlack : ℝ := (1000000 : ℝ) / 1000001

lemma epsSlack_pos : 0 < epsSlack := by unfold epsSlack; norm_num
lemma epsSlack_le_one : epsSlack ≤ 1 := by unfold epsSlack; norm_num

/-- Slack-damped segmentation potential `F_slack w = epsSlack^|w| * F_seg w`. -/
noncomputable def F_slack (w : List Bool) : ℝ :=
  epsSlack ^ w.length * F_seg w

lemma F_slack_nil : F_slack [] = 1 := by simp [F_slack, F_seg]

lemma F_slack_pos (w : List Bool) : 0 < F_slack w :=
  mul_pos (pow_pos epsSlack_pos _) (F_seg_pos w)

lemma bitsRev_lt_two_pow (w : List Bool) : bitsRev w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsRev]
  | cons b tl ih =>
    simp only [bitsRev, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma bitsRev_append (s u : List Bool) :
    bitsRev (s ++ u) = 2 ^ s.length * bitsRev u + bitsRev s := by
  induction s with
  | nil => simp [bitsRev]
  | cons b tl ih =>
    simp only [List.cons_append, bitsRev, List.length_cons, pow_succ]
    rw [ih]; ring

lemma bitsRev_append_mod (s u : List Bool) :
    bitsRev (s ++ u) % 2 ^ s.length = bitsRev s := by
  rw [bitsRev_append, Nat.mul_add_mod, Nat.mod_eq_of_lt (bitsRev_lt_two_pow s)]

lemma priceCoeff_append (s u : List Bool) :
    priceCoeff s.length (bitsRev (s ++ u)) = priceCoeff s.length (bitsRev s) := by
  unfold priceCoeff priceWord
  rw [bitsRev_append_mod, Nat.mod_eq_of_lt (bitsRev_lt_two_pow s)]

lemma vecToWord_injective {n : ℕ} : Function.Injective (vecToWord (n := n)) := by
  induction n with
  | zero => intro v1 v2 _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro v1 v2 h
    simp only [vecToWord, List.cons.injEq] at h
    funext i
    refine Fin.cases h.1 (fun j => ?_) i
    exact congrFun (ih h.2) j

def wordToVec : ∀ {n : ℕ} (w : List Bool), w.length = n → (Fin n → Bool)
  | 0, _, _ => fun i => Fin.elim0 i
  | _ + 1, [], h => by simp at h
  | _ + 1, b :: tl, h => Fin.cons b (wordToVec tl (by simpa using h))

lemma vecToWord_wordToVec {n : ℕ} (w : List Bool) (hw : w.length = n) :
    vecToWord (wordToVec w hw) = w := by
  induction n generalizing w with
  | zero => cases w with | nil => rfl | cons => simp at hw
  | succ m ih =>
    cases w with
    | nil => simp at hw
    | cons b tl =>
      simp only [wordToVec, vecToWord, Fin.cons_zero, Fin.cons_succ]
      congr 1; exact ih tl (by simpa using hw)

def splitWordEquiv (k m : ℕ) : ((Fin k → Bool) × (Fin m → Bool)) ≃ (Fin (k + m) → Bool) where
  toFun p := wordToVec (vecToWord p.1 ++ vecToWord p.2) (by simp [vecToWord_length])
  invFun w := (wordToVec ((vecToWord w).take k) (by simp [vecToWord_length]),
               wordToVec ((vecToWord w).drop k) (by simp [vecToWord_length]))
  left_inv p := by
    apply Prod.ext <;> funext i
    · have h1 : (vecToWord (wordToVec (vecToWord p.1 ++ vecToWord p.2)
          (by rw [List.length_append, vecToWord_length, vecToWord_length]))).take k = vecToWord p.1 := by
        rw [vecToWord_wordToVec, List.take_left' (vecToWord_length p.1)]
      exact congrFun (vecToWord_injective (by rw [vecToWord_wordToVec, h1])) i
    · have h2 : (vecToWord (wordToVec (vecToWord p.1 ++ vecToWord p.2)
          (by rw [List.length_append, vecToWord_length, vecToWord_length]))).drop k = vecToWord p.2 := by
        rw [vecToWord_wordToVec, List.drop_left' (vecToWord_length p.1)]
      exact congrFun (vecToWord_injective (by rw [vecToWord_wordToVec, h2])) i
  right_inv w := by
    apply vecToWord_injective
    rw [vecToWord_wordToVec, vecToWord_wordToVec, vecToWord_wordToVec, List.take_append_drop]

lemma vecToWord_splitWordEquiv {k m : ℕ} (s : Fin k → Bool) (u : Fin m → Bool) :
    vecToWord (splitWordEquiv k m (s, u)) = vecToWord s ++ vecToWord u := by
  simp [splitWordEquiv, vecToWord_wordToVec]

lemma F_slack_le_step (w : List Bool) (hw : 1 ≤ w.length) :
    F_slack w ≤ ∑ k ∈ Finset.Icc 1 (min 6 w.length),
      epsSlack * priceCoeff k (bitsRev w) * F_slack (w.drop k) := by
  cases w with
  | nil => simp at hw
  | cons b tl =>
    unfold F_slack
    rw [F_seg]
    have hpow : ∀ k, 1 ≤ k → k ≤ tl.length + 1 →
        epsSlack ^ (tl.length + 1) ≤ epsSlack * epsSlack ^ (tl.length + 1 - k) := by
      intro k hk1 hk2
      have heq : epsSlack ^ (tl.length + 1) = epsSlack ^ k * epsSlack ^ (tl.length + 1 - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk2]
      rw [heq]
      have hk_le : epsSlack ^ k ≤ epsSlack := by
        calc epsSlack ^ k = epsSlack * epsSlack ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hk1]
          _ ≤ epsSlack * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ epsSlack_pos.le epsSlack_le_one) epsSlack_pos.le
          _ = epsSlack := mul_one _
      exact mul_le_mul_of_nonneg_right hk_le (pow_nonneg epsSlack_pos.le _)
    have hterm : ∀ k, 1 ≤ k → k ≤ 6 →
        (if k - 1 ≤ tl.length then
          epsSlack ^ (tl.length + 1) * (priceCoeff k (bitsRev (b :: tl)) * F_seg (tl.drop (k - 1)))
         else 0) ≤
        if k ≤ min 6 (tl.length + 1) then
          epsSlack * priceCoeff k (bitsRev (b :: tl)) * (epsSlack ^ ((b :: tl).drop k).length * F_seg ((b :: tl).drop k))
        else 0 := by
      intro k hk1 hk6
      by_cases hk : k ≤ min 6 (tl.length + 1)
      · have hle : k - 1 ≤ tl.length := by omega
        have hk2 : k ≤ tl.length + 1 := by omega
        rw [if_pos hle, if_pos hk]
        have hdrop : (b :: tl).drop k = tl.drop (k - 1) := by
          cases k with | zero => omega | succ m => simp
        rw [hdrop, List.length_drop]
        have hlen : tl.length - (k - 1) = tl.length + 1 - k := by omega
        rw [hlen]
        have hnn : 0 ≤ priceCoeff k (bitsRev (b :: tl)) * F_seg (tl.drop (k - 1)) :=
          mul_nonneg (priceCoeff_nonneg _ _) (F_seg_pos _).le
        calc epsSlack ^ (tl.length + 1) * (priceCoeff k (bitsRev (b :: tl)) * F_seg (tl.drop (k - 1)))
            ≤ (epsSlack * epsSlack ^ (tl.length + 1 - k)) *
                (priceCoeff k (bitsRev (b :: tl)) * F_seg (tl.drop (k - 1))) :=
              mul_le_mul_of_nonneg_right (hpow k hk1 hk2) hnn
          _ = epsSlack * priceCoeff k (bitsRev (b :: tl)) *
                (epsSlack ^ (tl.length + 1 - k) * F_seg (tl.drop (k - 1))) := by ring
      · have hle : ¬ (k - 1 ≤ tl.length) := by omega
        rw [if_neg hk, if_neg hle]
    have h6 : ∑ k ∈ Finset.Icc 1 (min 6 (b :: tl).length),
          epsSlack * priceCoeff k (bitsRev (b :: tl)) *
            (epsSlack ^ ((b :: tl).drop k).length * F_seg ((b :: tl).drop k)) =
        ∑ k ∈ Finset.Icc 1 6,
          if k ≤ min 6 (tl.length + 1) then
            epsSlack * priceCoeff k (bitsRev (b :: tl)) *
              (epsSlack ^ ((b :: tl).drop k).length * F_seg ((b :: tl).drop k))
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter, List.length_cons]; omega
    rw [h6]
    have hsum6 : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
      intro f
      rw [show (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} by decide]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
        Finset.sum_singleton]
      ring
    rw [hsum6]; simp only [List.length_cons]
    have h1 := hterm 1 (by omega) (by omega)
    have h2 := hterm 2 (by omega) (by omega)
    have h3 := hterm 3 (by omega) (by omega)
    have h4 := hterm 4 (by omega) (by omega)
    have h5 := hterm 5 (by omega) (by omega)
    have h6' := hterm 6 (by omega) (by omega)
    simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, List.drop_zero,
      show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, show 4 - 1 = 3 by rfl,
      show 5 - 1 = 4 by rfl, show 6 - 1 = 5 by rfl] at h1 h2 h3 h4 h5 h6'
    have hsplit : ∀ (P : Prop) [Decidable P] (a x : ℝ),
        a * (if P then x else 0) = if P then a * x else 0 := by
      intro P _ a x; split_ifs <;> ring
    rw [mul_add, mul_add, mul_add, mul_add, mul_add,
        hsplit, hsplit, hsplit, hsplit, hsplit]
    linarith

theorem telescoping_first_passage {N : ℕ} {t : List Bool → ℝ}
    (ht_nn : ∀ w, 0 ≤ t w)
    (hlocal : ∀ m < N, ∀ u : Fin m → Bool,
      ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
        epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u) ≤
      t (vecToWord u)) :
    ∀ n ≤ N, ∑ v : Fin n → Bool, F_slack (vecToWord v) * t (vecToWord v) ≤ t [] := by
  intro n hn
  let S : ℕ → ℝ := fun m => ∑ v : Fin m → Bool, F_slack (vecToWord v) * t (vecToWord v)
  have hS0 : S 0 = t [] := by
    simp only [S, Fintype.sum_unique, vecToWord, F_slack_nil, one_mul]
  have hsum_le : ∑ m ∈ Finset.range n, ∑ u : Fin m → Bool,
      F_slack (vecToWord u) * (∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
        epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u)) ≤
      ∑ m ∈ Finset.range n, S m := by
    refine Finset.sum_le_sum fun m hm => ?_
    refine Finset.sum_le_sum fun u _ => ?_
    exact mul_le_mul_of_nonneg_left (hlocal m (lt_of_lt_of_le (Finset.mem_range.mp hm) hn) u)
      (F_slack_pos _).le
  have hterm_reidx : ∀ (k m : ℕ),
      ∑ u : Fin m → Bool, ∑ s : Fin k → Bool,
        F_slack (vecToWord u) * (epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u)) =
      ∑ w : Fin (k + m) → Bool,
        t (vecToWord w) * (epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k)) := by
    intro k m
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (splitWordEquiv k m) _ _ fun ⟨s, u⟩ => ?_
    rw [vecToWord_splitWordEquiv, List.drop_left' (vecToWord_length s)]
    have hpc := priceCoeff_append (vecToWord s) (vecToWord u)
    rw [vecToWord_length s] at hpc
    rw [hpc]; ring
  have hLHS_ge : ∑ r ∈ Finset.Icc 1 n, S r ≤
      ∑ m ∈ Finset.range n, ∑ u : Fin m → Bool,
        F_slack (vecToWord u) * (∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
          epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u)) := by
    have hrew1 : ∑ m ∈ Finset.range n, ∑ u : Fin m → Bool,
        F_slack (vecToWord u) * (∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
          epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u)) =
        ∑ k ∈ Finset.Icc 1 6, ∑ m ∈ Finset.range n,
          ∑ w : Fin (k + m) → Bool,
            t (vecToWord w) * (epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k)) := by
      have h1 : ∀ m, ∑ u : Fin m → Bool,
          F_slack (vecToWord u) * (∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
            epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u)) =
          ∑ k ∈ Finset.Icc 1 6, ∑ w : Fin (k + m) → Bool,
            t (vecToWord w) * (epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k)) := by
        intro m
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact hterm_reidx k m
      simp_rw [h1]; rw [Finset.sum_comm]
    rw [hrew1]
    let G : ℕ → ℕ → ℝ := fun k r =>
      ∑ w : Fin r → Bool,
        t (vecToWord w) * (epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k))
    have hG_nn : ∀ k r, 0 ≤ G k r := fun k r =>
      Finset.sum_nonneg fun w _ =>
        mul_nonneg (ht_nn _) (mul_nonneg (mul_nonneg epsSlack_pos.le (priceCoeff_nonneg _ _)) (F_slack_pos _).le)
    have hdrop : ∑ k ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 n, (if k ≤ r then G k r else 0) ≤
        ∑ k ∈ Finset.Icc 1 6, ∑ m ∈ Finset.range n, G k (k + m) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_filter]
      have hbij : ∑ r ∈ (Finset.Icc 1 n).filter (k ≤ ·), G k r =
          ∑ m ∈ (Finset.range n).filter (fun m => k + m ≤ n), G k (k + m) := by
        refine Finset.sum_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
        · intro r1 hr1 r2 hr2 h
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr1 hr2; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨k + m, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          congr 1; omega
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => hG_nn k (k + m)
    have hswap : ∑ r ∈ Finset.Icc 1 n, S r ≤
        ∑ k ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 n, (if k ≤ r then G k r else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      calc S r = ∑ w : Fin r → Bool, F_slack (vecToWord w) * t (vecToWord w) := rfl
        _ ≤ ∑ w : Fin r → Bool,
              (∑ k ∈ Finset.Icc 1 (min 6 r),
                epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k)) * t (vecToWord w) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hstep := F_slack_le_step (vecToWord w) (by rw [vecToWord_length]; exact hr1)
            rw [vecToWord_length] at hstep
            exact mul_le_mul_of_nonneg_right hstep (ht_nn _)
        _ = ∑ w : Fin r → Bool, ∑ k ∈ Finset.Icc 1 6,
              if k ≤ r then t (vecToWord w) *
                (epsSlack * priceCoeff k (bitsRev (vecToWord w)) * F_slack ((vecToWord w).drop k)) else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => by ring)
            ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
        _ = ∑ k ∈ Finset.Icc 1 6, if k ≤ r then G k r else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp [G]
    exact hswap.trans hdrop
  have htel : ∑ r ∈ Finset.Icc 1 n, S r ≤ ∑ m ∈ Finset.range n, S m := hLHS_ge.trans hsum_le
  cases n with
  | zero => simp only [Fintype.sum_unique, vecToWord, F_slack_nil, one_mul]; exact le_rfl
  | succ m =>
    have hL : ∑ r ∈ Finset.Icc 1 (m + 1), S r = S (m + 1) + ∑ r ∈ Finset.Icc 1 m, S r := by
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
    have hR : ∑ r ∈ Finset.range (m + 1), S r = S 0 + ∑ r ∈ Finset.Icc 1 m, S r := by
      have hsub : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp)]
    rw [hL, hR, hS0] at htel
    linarith

/-- **Universal Prefix-Tree `193/500`-Power Sum Theorem**. -/
theorem prefix_tree_sigma_sum_bound :
    ∃ C_tree : ℝ, 0 < C_tree ∧ ∀ (N : ℕ) (t : List Bool → ℝ),
      (∀ w, 0 ≤ t w) →
      (∀ m < N, ∀ u : Fin m → Bool,
        ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
          epsSlack * priceCoeff k (bitsRev (vecToWord s)) * t (vecToWord s ++ vecToWord u) ≤
        t (vecToWord u)) →
      ∑ n ∈ Finset.range (N + 1), ∑ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500) ≤
        C_tree * (t []) ^ ((193 : ℝ) / 500) := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := F_seg_inv_rpow_sum_le
  set r : ℝ := transferRho ^ ((307 : ℝ) / 500)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos transferRho_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one transferRho_pos.le transferRho_lt_one (by norm_num)
  have h1mr_pos : 0 < 1 - r := by linarith
  refine ⟨C_tr ^ ((307 : ℝ) / 500) / (1 - r), by positivity, fun N t ht_nn hlocal => ?_⟩
  have hfp := telescoping_first_passage ht_nn hlocal
  have hconj : Real.HolderConjugate ((500 : ℝ) / 193) ((500 : ℝ) / 307) := by
    constructor <;> norm_num
  have hdepth : ∀ n ≤ N,
      ∑ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500) ≤
        (t []) ^ ((193 : ℝ) / 500) * (C_tr ^ ((307 : ℝ) / 500) * r ^ n) := by
    intro n hn
    let f : (Fin n → Bool) → ℝ := fun v => (F_slack (vecToWord v) * t (vecToWord v)) ^ ((193 : ℝ) / 500)
    let g : (Fin n → Bool) → ℝ := fun v => (F_slack (vecToWord v)) ^ (-(193 : ℝ) / 500)
    have hf_nn : ∀ v ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ f v := fun v _ =>
      Real.rpow_nonneg (mul_nonneg (F_slack_pos _).le (ht_nn _)) _
    have hg_nn : ∀ v ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ g v := fun v _ =>
      (Real.rpow_pos_of_pos (F_slack_pos _) _).le
    have hprod_eq : ∀ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500) = f v * g v := by
      intro v
      dsimp only [f, g]
      rw [Real.mul_rpow (F_slack_pos _).le (ht_nn _), mul_comm ((F_slack _) ^ _), mul_assoc,
          ← Real.rpow_add (F_slack_pos _)]
      have h0 : (193 : ℝ) / 500 + -(193 : ℝ) / 500 = 0 := by ring
      rw [h0, Real.rpow_zero, mul_one]
    have hf_pow : ∀ v : Fin n → Bool, (f v) ^ ((500 : ℝ) / 193) = F_slack (vecToWord v) * t (vecToWord v) := by
      intro v
      dsimp only [f]
      rw [← Real.rpow_mul (mul_nonneg (F_slack_pos _).le (ht_nn _))]
      norm_num
    have hg_pow : ∀ v : Fin n → Bool,
        (g v) ^ ((500 : ℝ) / 307) = (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ)) := by
      intro v
      dsimp only [g]
      rw [← Real.rpow_mul (F_slack_pos _).le]
      have hexp : (-(193 : ℝ) / 500) * ((500 : ℝ) / 307) = -(193 / 307 : ℝ) := by norm_num
      rw [hexp]
      unfold F_slack epsSlack; rw [vecToWord_length]
    have hH := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
    have hL : ∑ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500) ≤
        (∑ v : Fin n → Bool, F_slack (vecToWord v) * t (vecToWord v)) ^ ((193 : ℝ) / 500) *
        (∑ v : Fin n → Bool, (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ^ ((307 : ℝ) / 500) := by
      calc ∑ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500)
          = ∑ v : Fin n → Bool, f v * g v := Finset.sum_congr rfl fun v _ => hprod_eq v
        _ ≤ (∑ v : Fin n → Bool, |f v| ^ ((500 : ℝ) / 193)) ^ (1 / ((500 : ℝ) / 193)) *
            (∑ v : Fin n → Bool, |g v| ^ ((500 : ℝ) / 307)) ^ (1 / ((500 : ℝ) / 307)) := hH
        _ = (∑ v : Fin n → Bool, F_slack (vecToWord v) * t (vecToWord v)) ^ ((193 : ℝ) / 500) *
            (∑ v : Fin n → Bool, (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ^ ((307 : ℝ) / 500) := by
            have he1 : (1 : ℝ) / ((500 : ℝ) / 193) = (193 : ℝ) / 500 := by norm_num
            have he2 : (1 : ℝ) / ((500 : ℝ) / 307) = (307 : ℝ) / 500 := by norm_num
            rw [he1, he2]
            congr 1
            · congr 1; refine Finset.sum_congr rfl fun v _ => by rw [abs_of_nonneg (hf_nn v (mem_univ v)), hf_pow]
            · congr 1; refine Finset.sum_congr rfl fun v _ => by rw [abs_of_nonneg (hg_nn v (mem_univ v)), hg_pow]
    have h1 : (∑ v : Fin n → Bool, F_slack (vecToWord v) * t (vecToWord v)) ^ ((193 : ℝ) / 500) ≤
        (t []) ^ ((193 : ℝ) / 500) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun v _ => mul_nonneg (F_slack_pos _).le (ht_nn _))
        (hfp n hn) (by norm_num)
    have h2 : (∑ v : Fin n → Bool, (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ^ ((307 : ℝ) / 500) ≤
        C_tr ^ ((307 : ℝ) / 500) * r ^ n := by
      have hsum_nn : 0 ≤ ∑ v : Fin n → Bool,
          (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ)) :=
        Finset.sum_nonneg fun v _ => (Real.rpow_pos_of_pos (mul_pos (by positivity) (F_seg_pos _)) _).le
      calc (∑ v : Fin n → Bool, (((1000000 : ℝ) / 1000001) ^ n * F_seg (vecToWord v)) ^ (-(193 / 307 : ℝ))) ^ ((307 : ℝ) / 500)
          ≤ (C_tr * transferRho ^ n) ^ ((307 : ℝ) / 500) :=
            Real.rpow_le_rpow hsum_nn (hCtr n) (by norm_num)
        _ = C_tr ^ ((307 : ℝ) / 500) * (transferRho ^ n) ^ ((307 : ℝ) / 500) :=
            Real.mul_rpow hCtr_pos.le (pow_nonneg transferRho_pos.le n)
        _ = C_tr ^ ((307 : ℝ) / 500) * r ^ n := by
            congr 1; dsimp only [r]
            rw [← Real.rpow_natCast transferRho, ← Real.rpow_mul transferRho_pos.le,
                mul_comm (n : ℝ), Real.rpow_mul transferRho_pos.le, Real.rpow_natCast]
    exact hL.trans (mul_le_mul h1 h2 (Real.rpow_nonneg (Finset.sum_nonneg fun v _ =>
      (Real.rpow_pos_of_pos (mul_pos (by positivity) (F_seg_pos _)) _).le) _)
      (Real.rpow_nonneg (ht_nn []) _))
  have hgeom : ∑ n ∈ Finset.range (N + 1), r ^ n ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hrew : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (N + 1)]) h1mr_pos.le
  calc ∑ n ∈ Finset.range (N + 1), ∑ v : Fin n → Bool, (t (vecToWord v)) ^ ((193 : ℝ) / 500)
      ≤ ∑ n ∈ Finset.range (N + 1), (t []) ^ ((193 : ℝ) / 500) * (C_tr ^ ((307 : ℝ) / 500) * r ^ n) :=
        Finset.sum_le_sum fun n hn => hdepth n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    _ = ((t []) ^ ((193 : ℝ) / 500) * C_tr ^ ((307 : ℝ) / 500)) * ∑ n ∈ Finset.range (N + 1), r ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ((t []) ^ ((193 : ℝ) / 500) * C_tr ^ ((307 : ℝ) / 500)) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (Real.rpow_nonneg (ht_nn []) _) (Real.rpow_nonneg hCtr_pos.le _))
    _ = (C_tr ^ ((307 : ℝ) / 500) / (1 - r)) * (t []) ^ ((193 : ℝ) / 500) := by ring

/-! ## 4. Concrete Contracted Binary Prefix Tree & Boundary Representatives -/

/-- Contracted binary prefix tree on rows `Fin L → Bool`. -/
inductive PrefixTree (L : ℕ) where
  | leaf (row : Fin L → Bool)
  | node (splitIdx : Fin L) (rows : Finset (Fin L → Bool)) (left right : PrefixTree L)

namespace PrefixTree

def allRows {L : ℕ} : PrefixTree L → Finset (Fin L → Bool)
  | leaf y => {y}
  | node _ rows _ _ => rows

def pickRep {L : ℕ} : PrefixTree L → (Fin L → Bool)
  | leaf y => y
  | node _ _ left _ => left.pickRep

def splitScale {L : ℕ} (scale : Fin L → ℝ) : PrefixTree L → ℝ
  | leaf _ => 0
  | node i _ _ _ => scale i

def child {L : ℕ} : Bool → PrefixTree L → Option (PrefixTree L)
  | _, leaf _ => none
  | false, node _ _ left _ => some left
  | true, node _ _ _ right => some right

def followRev {L : ℕ} (T : PrefixTree L) : List Bool → Option (PrefixTree L)
  | [] => some T
  | b :: w => (followRev T w).bind (child b)

lemma followRev_append {L : ℕ} (T : PrefixTree L) (s u : List Bool) :
    T.followRev (s ++ u) = (T.followRev u).bind (fun sub => sub.followRev s) := by
  induction s with
  | nil => cases h : T.followRev u <;> simp [followRev, h]
  | cons b tl ih =>
    simp only [List.cons_append, followRev, ih]
    cases T.followRev u <;> rfl

def nodeScale {L : ℕ} (scale : Fin L → ℝ) (T : PrefixTree L) (w : List Bool) : ℝ :=
  match T.followRev w with
  | some sub => sub.splitScale scale
  | none => 0

def depth {L : ℕ} : PrefixTree L → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + max l.depth r.depth

def internalCount {L : ℕ} : PrefixTree L → ℕ
  | leaf _ => 0
  | node _ _ l r => 1 + l.internalCount + r.internalCount

def leafCount {L : ℕ} : PrefixTree L → ℕ
  | leaf _ => 1
  | node _ _ l r => l.leafCount + r.leafCount

lemma internalCount_add_one {L : ℕ} (T : PrefixTree L) :
    T.internalCount + 1 = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node _ _ l r ihl ihr => simp only [internalCount, leafCount]; omega

def Valid {L : ℕ} (scale : Fin L → ℝ) : PrefixTree L → Prop
  | leaf _ => True
  | node i rows l r =>
      rows = l.allRows ∪ r.allRows ∧
      Disjoint l.allRows r.allRows ∧
      (∃ val : Bool, (∀ y ∈ l.allRows, y i = val) ∧ (∀ y ∈ r.allRows, y i = !val)) ∧
      (∀ y ∈ rows, ∀ z ∈ rows, ∀ j : Fin L, i < j → y j = z j) ∧
      r.splitScale scale ≤ l.splitScale scale ∧
      l.splitScale scale < scale i ∧
      r.splitScale scale < scale i ∧
      l.Valid scale ∧ r.Valid scale

lemma pickRep_mem {L : ℕ} {scale : Fin L → ℝ} {T : PrefixTree L} (hV : T.Valid scale) :
    T.pickRep ∈ T.allRows := by
  induction T with
  | leaf y => simp [pickRep, allRows]
  | node i rows l r ihl _ =>
    rcases hV with ⟨hrows, _, _, _, _, _, _, hlV, _⟩
    rw [allRows, hrows]
    exact Finset.mem_union_left _ (ihl hlV)

lemma allRows_nonempty {L : ℕ} {scale : Fin L → ℝ} {T : PrefixTree L} (hV : T.Valid scale) :
    T.allRows.Nonempty := ⟨T.pickRep, pickRep_mem hV⟩

lemma card_allRows_eq_leafCount {L : ℕ} {scale : Fin L → ℝ} {T : PrefixTree L} (hV : T.Valid scale) :
    T.allRows.card = T.leafCount := by
  induction T with
  | leaf y => simp [allRows, leafCount]
  | node i rows l r ihl ihr =>
    rcases hV with ⟨hrows, hdisj, _, _, _, _, _, hlV, hrV⟩
    rw [allRows, hrows, Finset.card_union_of_disjoint hdisj, ihl hlV, ihr hrV]; rfl

lemma splitScale_nonneg {L : ℕ} {scale : Fin L → ℝ} (hpos : ∀ i, 0 < scale i) (T : PrefixTree L) :
    0 ≤ T.splitScale scale := by
  cases T with
  | leaf _ => exact le_rfl
  | node i _ _ _ => exact (hpos i).le

lemma nodeScale_nonneg {L : ℕ} {scale : Fin L → ℝ} (hpos : ∀ i, 0 < scale i) (T : PrefixTree L) (w : List Bool) :
    0 ≤ T.nodeScale scale w := by
  unfold nodeScale
  cases T.followRev w with
  | none => exact le_rfl
  | some sub => exact splitScale_nonneg hpos sub

lemma followRev_valid {L : ℕ} {scale : Fin L → ℝ} {T : PrefixTree L} (hV : T.Valid scale) :
    ∀ (w : List Bool) {sub : PrefixTree L}, T.followRev w = some sub → sub.Valid scale := by
  intro w
  induction w with
  | nil => intro sub h; simp [followRev] at h; exact h ▸ hV
  | cons b tl ih =>
    intro sub h
    simp only [followRev] at h
    cases htl : T.followRev tl with
    | none => rw [htl] at h; simp at h
    | some par =>
      rw [htl] at h; simp only [Option.bind_some] at h
      have hparV := ih htl
      cases par with
      | leaf _ => simp [child] at h
      | node i rows l r =>
        rcases hparV with ⟨_, _, _, _, _, _, _, hlV, hrV⟩
        cases b <;> simp [child] at h <;> subst h
        · exact hlV
        · exact hrV

lemma nodeScale_le_splitScale {L : ℕ} {scale : Fin L → ℝ} (hpos : ∀ i, 0 < scale i)
    {T : PrefixTree L} (hV : T.Valid scale) (q : List Bool) :
    T.nodeScale scale q ≤ T.splitScale scale := by
  induction q with
  | nil => simp [nodeScale, followRev]
  | cons b tl ih =>
    unfold nodeScale
    cases h1 : T.followRev tl with
    | none => simp [followRev, h1, splitScale_nonneg hpos]
    | some par =>
      have hparV := followRev_valid hV tl h1
      have hpar_le : par.splitScale scale ≤ T.splitScale scale := by
        simpa [nodeScale, h1] using ih
      simp only [followRev, h1, Option.bind_some]
      cases par with
      | leaf _ => simp [child, splitScale_nonneg hpos]
      | node i' _ l' r' =>
        rcases hparV with ⟨_, _, _, _, _, hll, hrr, _, _⟩
        cases b <;> simp only [child]
        · exact hll.le.trans hpar_le
        · exact hrr.le.trans hpar_le

lemma sum_internal_indicator {L : ℕ} {scale : Fin L → ℝ} (hpos : ∀ i, 0 < scale i) (T : PrefixTree L) :
    ∀ N, T.depth ≤ N →
      (∑ n ∈ Finset.range (N + 1), ∑ v : Fin n → Bool,
        if 0 < T.nodeScale scale (vecToWord v) then (1 : ℝ) else 0) = (T.internalCount : ℝ) := by
  induction T with
  | leaf y =>
    intro N _
    simp only [internalCount, Nat.cast_zero]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun v _ => ?_
    have h0 : (PrefixTree.leaf y).nodeScale scale (vecToWord v) = 0 := by
      unfold nodeScale
      cases hv : vecToWord v with
      | nil => simp [followRev, splitScale]
      | cons b tl =>
        have hnone : ∀ (w : List Bool) (b : Bool), (PrefixTree.leaf y).followRev (b :: w) = none := by
          intro w; induction w with
          | nil => intro _; rfl
          | cons b' tl' ih' => intro b0; rw [followRev, ih' b']; rfl
        rw [hnone tl b]
    simp [h0]
  | node i rows l r ihl ihr =>
    intro N hN
    cases N with
    | zero => simp [depth] at hN
    | succ M =>
      have hlM : l.depth ≤ M := by simp [depth] at hN; omega
      have hrM : r.depth ≤ M := by simp [depth] at hN; omega
      rw [Finset.sum_range_succ']
      have hroot : (∑ v : Fin 0 → Bool,
          if 0 < (node i rows l r).nodeScale scale (vecToWord v) then (1 : ℝ) else 0) = 1 := by
        simp [vecToWord, nodeScale, followRev, splitScale, hpos i]
      rw [hroot]
      have hstep : ∀ n,
          (∑ v : Fin (n + 1) → Bool,
            if 0 < (node i rows l r).nodeScale scale (vecToWord v) then (1 : ℝ) else 0) =
          (∑ v : Fin n → Bool, if 0 < l.nodeScale scale (vecToWord v) then (1 : ℝ) else 0) +
          (∑ v : Fin n → Bool, if 0 < r.nodeScale scale (vecToWord v) then (1 : ℝ) else 0) := by
        intro n
        rw [← Fintype.sum_equiv (splitWordEquiv n 1) _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type_right]
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b, invFun := fun f => f 0,
            left_inv := fun _ => rfl, right_inv := fun f => by funext j; fin_cases j; rfl }
        rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl), Fintype.sum_bool, add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;>
          (rw [vecToWord_splitWordEquiv]; simp only [e1, Equiv.coe_fn_mk, vecToWord, nodeScale, followRev_append, followRev, child, Option.bind_some]; rfl)
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [ihl M hlM, ihr M hrM]
      simp only [internalCount, Nat.cast_add, Nat.cast_one]; ring

/-- Canonical prefix-tree construction on any nonempty `Y : Finset (Fin L → Bool)`. -/
noncomputable def build {L : ℕ} (scale : Fin L → ℝ) :
    ∀ (Y : Finset (Fin L → Bool)), Y.Nonempty → PrefixTree L := fun Y hY =>
  if h1 : Y.card ≤ 1 then
    PrefixTree.leaf hY.choose
  else
    have hex : ∃ i : Fin L, ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 i ≠ y2 i := by
      obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
      by_contra hall; push Not at hall
      exact hne (funext fun i => hall i y1 hy1 y2 hy2)
    let S := Finset.univ.filter (fun i : Fin L => ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 i ≠ y2 i)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let iStar := S.max' hSne
    let Y0 := Y.filter (fun y => y iStar = false)
    let Y1 := Y.filter (fun y => y iStar = true)
    have hiStar : ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 iStar ≠ y2 iStar :=
      (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hY0ne : Y0.Nonempty := by
      obtain ⟨y1, hy1, y2, hy2, hne⟩ := hiStar
      cases h1' : y1 iStar
      · exact ⟨y1, Finset.mem_filter.mpr ⟨hy1, h1'⟩⟩
      · cases h2' : y2 iStar
        · exact ⟨y2, Finset.mem_filter.mpr ⟨hy2, h2'⟩⟩
        · exact absurd (h1'.trans h2'.symm) hne
    have hY1ne : Y1.Nonempty := by
      obtain ⟨y1, hy1, y2, hy2, hne⟩ := hiStar
      cases h1' : y1 iStar
      · cases h2' : y2 iStar
        · exact absurd (h1'.trans h2'.symm) hne
        · exact ⟨y2, Finset.mem_filter.mpr ⟨hy2, h2'⟩⟩
      · exact ⟨y1, Finset.mem_filter.mpr ⟨hy1, h1'⟩⟩
    have hcard_sum : Y0.card + Y1.card = Y.card := by
      have hu : Y0 ∪ Y1 = Y := by
        ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_filter]; cases y iStar <;> simp
      have hd : Disjoint Y0 Y1 := Finset.disjoint_left.mpr fun y h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; simp_all
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hlt0 : Y0.card < Y.card := by have := hY1ne.card_pos; omega
    have hlt1 : Y1.card < Y.card := by have := hY0ne.card_pos; omega
    let T0 := build scale Y0 hY0ne
    let T1 := build scale Y1 hY1ne
    if T1.splitScale scale ≤ T0.splitScale scale then
      PrefixTree.node iStar Y T0 T1
    else
      PrefixTree.node iStar Y T1 T0
termination_by Y _ => Y.card

lemma build_spec {L : ℕ} {scale : Fin L → ℝ}
    (hpos : ∀ i, 0 < scale i) (hmono : StrictMono scale) :
    ∀ (Y : Finset (Fin L → Bool)) (hY : Y.Nonempty),
      (build scale Y hY).allRows = Y ∧
      (build scale Y hY).Valid scale ∧
      (∀ (i : Fin L), (∀ y ∈ Y, ∀ z ∈ Y, ∀ k : Fin L, i ≤ k → y k = z k) →
        (build scale Y hY).splitScale scale < scale i) := by
  intro Y
  induction hn : Y.card using Nat.strong_induction_on generalizing Y with
  | _ m ih =>
    intro hY
    rw [build]
    by_cases h1 : Y.card ≤ 1
    · rw [dif_pos h1]
      have hsing : {hY.choose} = Y := by
        have hmem := hY.choose_spec
        have hsub : ({hY.choose} : Finset _) ⊆ Y := Finset.singleton_subset_iff.mpr hmem
        exact Finset.eq_of_subset_of_card_le hsub (by simp; omega)
      exact ⟨hsing, trivial, fun i _ => by simp only [splitScale]; exact hpos i⟩
    · rw [dif_neg h1]
      dsimp only
      let S := Finset.univ.filter (fun i : Fin L => ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 i ≠ y2 i)
      have hex : ∃ i : Fin L, ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 i ≠ y2 i := by
        obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
        by_contra hall; push Not at hall
        exact hne (funext fun i => hall i y1 hy1 y2 hy2)
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let iStar := S.max' hSne
      let Y0 := Y.filter (fun y => y iStar = false)
      let Y1 := Y.filter (fun y => y iStar = true)
      have hiStar : ∃ y1 ∈ Y, ∃ y2 ∈ Y, y1 iStar ≠ y2 iStar :=
        (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hY0ne : Y0.Nonempty := by
        obtain ⟨y1, hy1, y2, hy2, hne⟩ := hiStar
        cases h1' : y1 iStar
        · exact ⟨y1, Finset.mem_filter.mpr ⟨hy1, h1'⟩⟩
        · cases h2' : y2 iStar
          · exact ⟨y2, Finset.mem_filter.mpr ⟨hy2, h2'⟩⟩
          · exact absurd (h1'.trans h2'.symm) hne
      have hY1ne : Y1.Nonempty := by
        obtain ⟨y1, hy1, y2, hy2, hne⟩ := hiStar
        cases h1' : y1 iStar
        · cases h2' : y2 iStar
          · exact absurd (h1'.trans h2'.symm) hne
          · exact ⟨y2, Finset.mem_filter.mpr ⟨hy2, h2'⟩⟩
        · exact ⟨y1, Finset.mem_filter.mpr ⟨hy1, h1'⟩⟩
      have hu : Y0 ∪ Y1 = Y := by
        ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_filter]; cases y iStar <;> simp
      have hd : Disjoint Y0 Y1 := Finset.disjoint_left.mpr fun y h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; simp_all
      have hcard_sum : Y0.card + Y1.card = Y.card := by rw [← Finset.card_union_of_disjoint hd, hu]
      have hlt0 : Y0.card < m := by have := hY1ne.card_pos; omega
      have hlt1 : Y1.card < m := by have := hY0ne.card_pos; omega
      obtain ⟨h0_rows, h0_val, h0_lt⟩ := ih Y0.card hlt0 Y0 rfl hY0ne
      obtain ⟨h1_rows, h1_val, h1_lt⟩ := ih Y1.card hlt1 Y1 rfl hY1ne
      have hconst_gt : ∀ y ∈ Y, ∀ z ∈ Y, ∀ j : Fin L, iStar < j → y j = z j := by
        intro y hy z hz j hj
        by_contra hne
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, y, hy, z, hz, hne⟩
        exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hj)
      have h0_const : ∀ y ∈ Y0, ∀ z ∈ Y0, ∀ k : Fin L, iStar ≤ k → y k = z k := by
        intro y hy z hz k hk
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exact hconst_gt y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 k hlt
        · rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]
      have h1_const : ∀ y ∈ Y1, ∀ z ∈ Y1, ∀ k : Fin L, iStar ≤ k → y k = z k := by
        intro y hy z hz k hk
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exact hconst_gt y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 k hlt
        · rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]
      have hlt_sc0 : (build scale Y0 hY0ne).splitScale scale < scale iStar := h0_lt iStar h0_const
      have hlt_sc1 : (build scale Y1 hY1ne).splitScale scale < scale iStar := h1_lt iStar h1_const
      have hlt_i : ∀ i : Fin L, (∀ y ∈ Y, ∀ z ∈ Y, ∀ k : Fin L, i ≤ k → y k = z k) →
          scale iStar < scale i := by
        intro i hi
        have hlt : iStar < i := by
          by_contra hle; push Not at hle
          obtain ⟨y1, hy1, y2, hy2, hne⟩ := hiStar
          exact hne (hi y1 hy1 y2 hy2 iStar hle)
        exact hmono hlt
      split_ifs with hord
      · exact ⟨rfl, ⟨by rw [h0_rows, h1_rows, hu], by rw [h0_rows, h1_rows]; exact hd,
          ⟨false, fun y hy => (Finset.mem_filter.mp (show y ∈ Y0 from h0_rows ▸ hy)).2,
                  fun y hy => by simpa using (Finset.mem_filter.mp (show y ∈ Y1 from h1_rows ▸ hy)).2⟩,
          hconst_gt, hord, hlt_sc0, hlt_sc1, h0_val, h1_val⟩, hlt_i⟩
      · exact ⟨rfl, ⟨by rw [h0_rows, h1_rows, Finset.union_comm, hu],
          by rw [h0_rows, h1_rows]; exact hd.symm,
          ⟨true, fun y hy => (Finset.mem_filter.mp (show y ∈ Y1 from h1_rows ▸ hy)).2,
                 fun y hy => by simpa using (Finset.mem_filter.mp (show y ∈ Y0 from h0_rows ▸ hy)).2⟩,
          hconst_gt, le_of_not_ge hord, hlt_sc1, hlt_sc0, h1_val, h0_val⟩, hlt_i⟩

/-! ### Depth-6 Boundary Representatives, `projGt`, Active Prices & Pointwise Budget -/

noncomputable def boundaryReps {L : ℕ} : ℕ → PrefixTree L → Finset (Fin L → Bool)
  | 0, T => {T.pickRep}
  | _ + 1, leaf y => {y}
  | d + 1, node _ _ l r => boundaryReps d l ∪ boundaryReps d r

noncomputable def subReps {L : ℕ} (sub : PrefixTree L) (w : List Bool) : Finset (Fin L → Bool) :=
  match sub.followRev w with
  | some t => boundaryReps (7 - w.length) t
  | none => ∅

lemma boundaryReps_subset {L : ℕ} {scale : Fin L → ℝ} :
    ∀ (d : ℕ) {T : PrefixTree L}, T.Valid scale → boundaryReps d T ⊆ T.allRows
  | 0, T, hV => Finset.singleton_subset_iff.mpr (pickRep_mem hV)
  | _ + 1, leaf _, _ => Subset.rfl
  | d + 1, node _ _ _ _, hV => by
    rcases hV with ⟨hrows, _, _, _, _, _, _, hlV, hrV⟩
    rw [boundaryReps, allRows, hrows]
    exact Finset.union_subset_union (boundaryReps_subset d hlV) (boundaryReps_subset d hrV)

lemma boundaryReps_nonempty {L : ℕ} : ∀ (d : ℕ) (T : PrefixTree L), (boundaryReps d T).Nonempty
  | 0, _ => Finset.singleton_nonempty _
  | _ + 1, leaf _ => Finset.singleton_nonempty _
  | d + 1, node _ _ l _ => (boundaryReps_nonempty d l).mono Finset.subset_union_left

lemma boundaryReps_card_le {L : ℕ} : ∀ (d : ℕ) (T : PrefixTree L), (boundaryReps d T).card ≤ 2 ^ d
  | 0, _ => by simp [boundaryReps]
  | _ + 1, leaf _ => by simp [boundaryReps]; exact Nat.one_le_two_pow
  | d + 1, node _ _ l r => by
    calc (boundaryReps d l ∪ boundaryReps d r).card
        ≤ (boundaryReps d l).card + (boundaryReps d r).card := Finset.card_union_le _ _
      _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add (boundaryReps_card_le d l) (boundaryReps_card_le d r)
      _ = 2 ^ (d + 1) := by rw [pow_succ]; ring

lemma subReps_subset_root {L : ℕ} (sub : PrefixTree L) (w : List Bool) (hw : w.length ≤ 7) :
    subReps sub w ⊆ boundaryReps 7 sub := by
  induction w generalizing sub with
  | nil => simp [subReps, followRev]
  | cons b tl ih =>
    unfold subReps
    cases htl : sub.followRev tl with
    | none => simp [followRev, htl]
    | some par =>
      have hsub_par : boundaryReps (7 - tl.length) par ⊆ boundaryReps 7 sub := by
        have h := ih sub (by simp at hw; omega)
        simpa [subReps, htl] using h
      simp only [followRev, htl, Option.bind_some, List.length_cons]
      cases par with
      | leaf _ => simp [child]
      | node i rows l r =>
        have heq : 7 - tl.length = (7 - (tl.length + 1)) + 1 := by simp at hw; omega
        rw [heq, boundaryReps] at hsub_par
        cases b
        · simp only [child]; exact Finset.subset_union_left.trans hsub_par
        · simp only [child]; exact Finset.subset_union_right.trans hsub_par

noncomputable def projGt {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (y : Fin L → Bool) : Fin L → Bool :=
  fun j => if s < scale j then y j else false

lemma projGt_const_of_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hle : T.splitScale scale ≤ s)
    {y z : Fin L → Bool} (hy : y ∈ T.allRows) (hz : z ∈ T.allRows) :
    projGt scale s y = projGt scale s z := by
  cases T with
  | leaf w =>
    simp only [allRows, Finset.mem_singleton] at hy hz; rw [hy, hz]
  | node i rows l r =>
    rcases hV with ⟨_, _, _, hconst, _, _, _, _, _⟩
    simp only [splitScale] at hle
    funext j; unfold projGt
    split_ifs with hs
    · exact hconst y hy z hz j (hmono.lt_iff_lt.mp (lt_of_le_of_lt hle hs))
    · rfl

lemma card_image_projGt_eq_one_of_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hle : T.splitScale scale ≤ s)
    {S : Finset (Fin L → Bool)} (hSne : S.Nonempty) (hST : S ⊆ T.allRows) :
    (S.image (projGt scale s)).card = 1 := by
  obtain ⟨y0, hy0⟩ := hSne
  have heq : S.image (projGt scale s) = {projGt scale s y0} := by
    ext x; simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact projGt_const_of_le hmono hV hle (hST hy) (hST hy0)
    · rintro rfl; exact ⟨y0, hy0, rfl⟩
  rw [heq, Finset.card_singleton]

lemma card_image_projGt_le_one_of_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hle : T.splitScale scale ≤ s)
    {S : Finset (Fin L → Bool)} (hST : S ⊆ T.allRows) :
    (S.image (projGt scale s)).card ≤ 1 := by
  by_cases hSne : S.Nonempty
  · exact le_of_eq (card_image_projGt_eq_one_of_le hmono hV hle hSne hST)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

lemma projGt_active_split {L : ℕ} {scale : Fin L → ℝ}
    {i : Fin L} {rows : Finset (Fin L → Bool)} {l r : PrefixTree L}
    (hV : (PrefixTree.node i rows l r).Valid scale) {s : ℝ} (hact : s < scale i)
    {SL SR : Finset (Fin L → Bool)} (hSLne : SL.Nonempty) (hSRne : SR.Nonempty)
    (hSL : SL ⊆ l.allRows) (hSR : SR ⊆ r.allRows) :
    Disjoint (SL.image (projGt scale s)) (SR.image (projGt scale s)) ∧
    IsCoordSplit (SL.image (projGt scale s)) (SR.image (projGt scale s)) := by
  rcases hV with ⟨_, _, ⟨val, hlval, hrval⟩, _, _, _, _, _, _⟩
  have hcoordL : ∀ x ∈ SL.image (projGt scale s), x i = val := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [projGt, if_pos hact]; exact hlval y (hSL hy)
  have hcoordR : ∀ x ∈ SR.image (projGt scale s), x i = !val := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [projGt, if_pos hact]; exact hrval y (hSR hy)
  refine ⟨Finset.disjoint_left.mpr fun x h1 h2 => ?_, ?_, fun _ => ⟨i, val, hcoordL, hcoordR⟩⟩
  · have e1 := hcoordL x h1; have e2 := hcoordR x h2
    rw [e1] at e2; cases val <;> simp at e2
  · intro _; exact ⟨(hSLne.image _).card_pos, (hSRne.image _).card_pos⟩

lemma isCoordSplit_of_card_le_one {r : ℕ} {A B : Finset (Fin r → Bool)}
    (h : A.card + B.card ≤ 1) : IsCoordSplit A B :=
  ⟨fun h2 => by omega, fun h2 => by omega⟩

lemma visCount_spec {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale) :
    ∀ (d : ℕ) {T : PrefixTree L}, T.Valid scale → ∀ {s : ℝ}, 0 ≤ s →
      1 ≤ ((boundaryReps d T).image (projGt scale s)).card ∧
      ((boundaryReps d T).image (projGt scale s)).card ≤ 2 ^ d ∧
      (1 ≤ d → (2 ≤ ((boundaryReps d T).image (projGt scale s)).card ↔ s < T.splitScale scale)) := by
  intro d T hV s hs
  refine ⟨((boundaryReps_nonempty d T).image _).card_pos,
    Finset.card_image_le.trans (boundaryReps_card_le d T), fun hd1 => ?_⟩
  cases d with
  | zero => omega
  | succ d' =>
    cases T with
    | leaf y =>
      simp only [boundaryReps, Finset.image_singleton, Finset.card_singleton, splitScale]
      exact ⟨fun h => by omega, fun h => by linarith⟩
    | node i rows l r =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, _, _, _, hlV, hrV⟩
      constructor
      · intro h2
        by_contra hle; push Not at hle
        have h1 := card_image_projGt_eq_one_of_le hmono hVfull hle
          (boundaryReps_nonempty (d' + 1) _) (boundaryReps_subset (d' + 1) hVfull)
        omega
      · intro hact
        simp only [boundaryReps, Finset.image_union]
        have ⟨hdisj, _⟩ := projGt_active_split hVfull hact
          (boundaryReps_nonempty d' l) (boundaryReps_nonempty d' r)
          (boundaryReps_subset d' hlV) (boundaryReps_subset d' hrV)
        rw [Finset.card_union_of_disjoint hdisj]
        have h1L := ((boundaryReps_nonempty d' l).image (projGt scale s)).card_pos
        have h1R := ((boundaryReps_nonempty d' r).image (projGt scale s)).card_pos
        omega

noncomputable def activePriceRem {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) :
    ℕ → ℕ → PrefixTree L → ℕ
  | 0, w, T => if s < T.splitScale scale then priceWord 6 w else 0
  | rem + 1, w, T =>
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r =>
            activePriceRem scale s rem (2 * w) l +
            activePriceRem scale s rem (2 * w + 1) r +
            priceWord (6 - (rem + 1)) w
      else 0

noncomputable def activePriceFrom {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (d0 w : ℕ) (T : PrefixTree L) : ℕ :=
  if 1 ≤ d0 ∧ d0 ≤ 6 then activePriceRem scale s (6 - d0) w T else 0

private lemma activePriceFrom_eq6 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 6 w T = if s < T.splitScale scale then priceWord 6 w else 0 := rfl

private lemma activePriceFrom_eq5 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 5 w T =
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r => activePriceFrom scale s 6 (2 * w) l + activePriceFrom scale s 6 (2 * w + 1) r + priceWord 5 w
      else 0 := rfl

private lemma activePriceFrom_eq4 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 4 w T =
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r => activePriceFrom scale s 5 (2 * w) l + activePriceFrom scale s 5 (2 * w + 1) r + priceWord 4 w
      else 0 := rfl

private lemma activePriceFrom_eq3 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 3 w T =
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r => activePriceFrom scale s 4 (2 * w) l + activePriceFrom scale s 4 (2 * w + 1) r + priceWord 3 w
      else 0 := rfl

private lemma activePriceFrom_eq2 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 2 w T =
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r => activePriceFrom scale s 3 (2 * w) l + activePriceFrom scale s 3 (2 * w + 1) r + priceWord 2 w
      else 0 := rfl

private lemma activePriceFrom_eq1 {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (w : ℕ) (T : PrefixTree L) :
    activePriceFrom scale s 1 w T =
      if s < T.splitScale scale then
        match T with
        | leaf _ => 0
        | node _ _ l r => activePriceFrom scale s 2 (2 * w) l + activePriceFrom scale s 2 (2 * w + 1) r + priceWord 1 w
      else 0 := rfl

private lemma activePriceFrom_6_eq {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hs : 0 ≤ s) (w : ℕ) :
    activePriceFrom scale s 6 w T =
      if ((boundaryReps 1 T).image (projGt scale s)).card = 1 then 0 else priceWord 6 w := by
  have ⟨h1, _, hiff⟩ := visCount_spec hmono 1 hV hs
  have hiff1 := hiff (by omega)
  rw [activePriceFrom_eq6]
  by_cases hact : s < T.splitScale scale
  · rw [if_pos hact, if_neg (by have := hiff1.mpr hact; omega)]
  · rw [if_neg hact, if_pos (by by_contra hne; exact hact (hiff1.mp (by omega)))]

private lemma activePriceFrom_5_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hs : 0 ≤ s) {w : ℕ} (hw : w < 32) :
    activePriceFrom scale s 5 w T ≤ dp5 w ((boundaryReps 2 T).image (projGt scale s)).card := by
  rw [activePriceFrom_eq5]
  split_ifs with hact
  · cases T with
    | leaf _ => simp
    | node i rows l r =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
      have h1L := visCount_spec hmono 1 hlV hs
      have h1R := visCount_spec hmono 1 hrV hs
      have ⟨hdisj, _⟩ := projGt_active_split hVfull hact
        (boundaryReps_nonempty 1 l) (boundaryReps_nonempty 1 r)
        (boundaryReps_subset 1 hlV) (boundaryReps_subset 1 hrV)
      have hcard_eq : ((boundaryReps 2 (node i rows l r)).image (projGt scale s)).card =
          ((boundaryReps 1 l).image (projGt scale s)).card + ((boundaryReps 1 r).image (projGt scale s)).card := by
        simp only [boundaryReps, Finset.image_union, Finset.card_union_of_disjoint hdisj]
      dsimp only; rw [hcard_eq, activePriceFrom_6_eq hmono hlV hs, activePriceFrom_6_eq hmono hrV hs]
      refine dp5_step hw ⟨h1L.1, h1L.2.1⟩ ⟨h1R.1, h1R.2.1⟩ fun h2R => ?_
      exact (h1L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h1R.2.2 (by omega)).mp h2R) hlr)
  · exact Nat.zero_le _

private lemma activePriceFrom_4_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hs : 0 ≤ s) {w : ℕ} (hw : w < 16) :
    activePriceFrom scale s 4 w T ≤ dp4 w ((boundaryReps 3 T).image (projGt scale s)).card := by
  rw [activePriceFrom_eq4]
  split_ifs with hact
  · cases T with
    | leaf _ => simp
    | node i rows l r =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
      have h2L := visCount_spec hmono 2 hlV hs
      have h2R := visCount_spec hmono 2 hrV hs
      have ⟨hdisj, _⟩ := projGt_active_split hVfull hact
        (boundaryReps_nonempty 2 l) (boundaryReps_nonempty 2 r)
        (boundaryReps_subset 2 hlV) (boundaryReps_subset 2 hrV)
      have hcard_eq : ((boundaryReps 3 (node i rows l r)).image (projGt scale s)).card =
          ((boundaryReps 2 l).image (projGt scale s)).card + ((boundaryReps 2 r).image (projGt scale s)).card := by
        simp only [boundaryReps, Finset.image_union, Finset.card_union_of_disjoint hdisj]
      rw [hcard_eq]
      have hL := activePriceFrom_5_le hmono hlV hs (by omega : 2 * w < 32)
      have hR := activePriceFrom_5_le hmono hrV hs (by omega : 2 * w + 1 < 32)
      have hstep := dp4_step hw ⟨h2L.1, h2L.2.1⟩ ⟨h2R.1, h2R.2.1⟩ fun h2R' =>
        (h2L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h2R.2.2 (by omega)).mp h2R') hlr)
      dsimp only; omega
  · exact Nat.zero_le _

private lemma activePriceFrom_3_le {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T : PrefixTree L} (hV : T.Valid scale) {s : ℝ} (hs : 0 ≤ s) {w : ℕ} (hw : w < 8) :
    activePriceFrom scale s 3 w T ≤ dp3 w ((boundaryReps 4 T).image (projGt scale s)).card := by
  rw [activePriceFrom_eq3]
  split_ifs with hact
  · cases T with
    | leaf _ => simp
    | node i rows l r =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
      have h3L := visCount_spec hmono 3 hlV hs
      have h3R := visCount_spec hmono 3 hrV hs
      have ⟨hdisj, _⟩ := projGt_active_split hVfull hact
        (boundaryReps_nonempty 3 l) (boundaryReps_nonempty 3 r)
        (boundaryReps_subset 3 hlV) (boundaryReps_subset 3 hrV)
      have hcard_eq : ((boundaryReps 4 (node i rows l r)).image (projGt scale s)).card =
          ((boundaryReps 3 l).image (projGt scale s)).card + ((boundaryReps 3 r).image (projGt scale s)).card := by
        simp only [boundaryReps, Finset.image_union, Finset.card_union_of_disjoint hdisj]
      rw [hcard_eq]
      have hL := activePriceFrom_4_le hmono hlV hs (by omega : 2 * w < 16)
      have hR := activePriceFrom_4_le hmono hrV hs (by omega : 2 * w + 1 < 16)
      have hstep := dp3_step hw ⟨h3L.1, h3L.2.1⟩ ⟨h3R.1, h3R.2.1⟩ fun h2R' =>
        (h3L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h3R.2.2 (by omega)).mp h2R') hlr)
      dsimp only; omega
  · exact Nat.zero_le _

lemma activePriceFrom_eq_sum_words {L : ℕ} {scale : Fin L → ℝ} (hpos : ∀ i, 0 < scale i)
    {i : Fin L} {rows : Finset (Fin L → Bool)} {l r : PrefixTree L}
    (hV : (PrefixTree.node i rows l r).Valid scale) {s : ℝ} (hs : 0 ≤ s) :
    (activePriceFrom scale s 1 0 l + activePriceFrom scale s 1 1 r : ℕ) =
      ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        if s < (PrefixTree.node i rows l r).nodeScale scale (vecToWord v) then
          priceWord k (bitsRev (vecToWord v))
        else 0 := by
  have haux : ∀ (d0 : ℕ) (_ : 1 ≤ d0) (_ : d0 ≤ 6) (w : List Bool) (_ : w.length = d0)
      (T : PrefixTree L), T.Valid scale →
      activePriceFrom scale s d0 (bitsRev w) T =
        ∑ m ∈ Finset.range (7 - d0), ∑ u : Fin m → Bool,
          if s < T.nodeScale scale (vecToWord u) then
            priceWord (m + d0) (bitsRev (vecToWord u ++ w))
          else 0 := by
    have hstep : ∀ (d0 : ℕ), (d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5) →
        (∀ (w' : List Bool), w'.length = d0 + 1 → ∀ (T' : PrefixTree L), T'.Valid scale →
          activePriceFrom scale s (d0 + 1) (bitsRev w') T' =
            ∑ m ∈ Finset.range (7 - (d0 + 1)), ∑ u : Fin m → Bool,
              if s < T'.nodeScale scale (vecToWord u) then
                priceWord (m + (d0 + 1)) (bitsRev (vecToWord u ++ w'))
              else 0) →
        ∀ (w : List Bool), w.length = d0 → ∀ (T : PrefixTree L), T.Valid scale →
          activePriceFrom scale s d0 (bitsRev w) T =
            ∑ m ∈ Finset.range (7 - d0), ∑ u : Fin m → Bool,
              if s < T.nodeScale scale (vecToWord u) then
                priceWord (m + d0) (bitsRev (vecToWord u ++ w))
              else 0 := by
      intro d0 hd ih w hwlen T hTV
      have h7 : 7 - d0 = (7 - (d0 + 1)) + 1 := by omega
      rw [h7, Finset.sum_range_succ']
      have h0term : (∑ u : Fin 0 → Bool,
          if s < T.nodeScale scale (vecToWord u) then priceWord (0 + d0) (bitsRev (vecToWord u ++ w)) else 0) =
          if s < T.splitScale scale then priceWord d0 (bitsRev w) else 0 := by
        simp [vecToWord, nodeScale, followRev]
      rw [h0term]
      cases T with
      | leaf y =>
        have hdef : activePriceFrom scale s d0 (bitsRev w) (PrefixTree.leaf y) = 0 := by
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [activePriceFrom_eq1, activePriceFrom_eq2, activePriceFrom_eq3, activePriceFrom_eq4, activePriceFrom_eq5, splitScale, not_lt.mpr hs]
        have hnot : ¬ (s < (PrefixTree.leaf y).splitScale scale) := by simp [splitScale]; linarith
        rw [hdef, if_neg hnot, add_zero]
        symm
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun u _ => ?_
        have h0 : (PrefixTree.leaf y).nodeScale scale (vecToWord u) ≤ 0 := by
          simpa [splitScale] using nodeScale_le_splitScale hpos hTV (vecToWord u)
        rw [if_neg (not_lt.mpr (h0.trans hs))]
      | node j rws tl tr =>
        have hdef : activePriceFrom scale s d0 (bitsRev w) (PrefixTree.node j rws tl tr) =
            if s < (PrefixTree.node j rws tl tr).splitScale scale then
              activePriceFrom scale s (d0 + 1) (2 * bitsRev w) tl +
              activePriceFrom scale s (d0 + 1) (2 * bitsRev w + 1) tr + priceWord d0 (bitsRev w)
            else 0 := by
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [activePriceFrom_eq1, activePriceFrom_eq2, activePriceFrom_eq3, activePriceFrom_eq4, activePriceFrom_eq5]
        rw [hdef]
        have hTfull := hTV; rcases hTV with ⟨_, _, _, _, _, _, _, htlV, htrV⟩
        by_cases hact : s < (PrefixTree.node j rws tl tr).splitScale scale
        · rw [if_pos hact, if_pos hact]
          have heq0 : 2 * bitsRev w = bitsRev (false :: w) := by simp [bitsRev]
          have heq1 : 2 * bitsRev w + 1 = bitsRev (true :: w) := by simp [bitsRev]
          rw [heq1, heq0, ih (false :: w) (by simp [hwlen]) tl htlV, ih (true :: w) (by simp [hwlen]) tr htrV]
          rw [← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Fintype.sum_equiv (splitWordEquiv m 1) _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
          let e1 : Bool ≃ (Fin 1 → Bool) :=
            { toFun := fun b _ => b, invFun := fun f => f 0,
              left_inv := fun _ => rfl, right_inv := fun f => by funext k; fin_cases k; rfl }
          rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl), Fintype.sum_bool, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [vecToWord_splitWordEquiv]
            simp only [e1, Equiv.coe_fn_mk, vecToWord, nodeScale, followRev_append, followRev, child, Option.bind_some,
              List.append_assoc, List.singleton_append]
            congr 2; omega
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [vecToWord_splitWordEquiv]
            simp only [e1, Equiv.coe_fn_mk, vecToWord, nodeScale, followRev_append, followRev, child, Option.bind_some,
              List.append_assoc, List.singleton_append]
            congr 2; omega
        · rw [if_neg hact, if_neg hact, add_zero]
          have hle_j : (PrefixTree.node j rws tl tr).splitScale scale ≤ s := not_lt.mp hact
          symm
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun u _ => ?_
          rw [if_neg (not_lt.mpr ((nodeScale_le_splitScale hpos hTfull _).trans hle_j))]
    have h6 : ∀ (w : List Bool), w.length = 6 → ∀ (T : PrefixTree L), T.Valid scale →
        activePriceFrom scale s 6 (bitsRev w) T =
          ∑ m ∈ Finset.range (7 - 6), ∑ u : Fin m → Bool,
            if s < T.nodeScale scale (vecToWord u) then
              priceWord (m + 6) (bitsRev (vecToWord u ++ w))
            else 0 := by
      intro w _ T _
      simp [activePriceFrom_eq6, vecToWord, nodeScale, followRev]
    have h5 := hstep 5 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h6
    have h4 := hstep 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h5
    have h3 := hstep 3 (Or.inr (Or.inr (Or.inl rfl))) h4
    have h2 := hstep 2 (Or.inr (Or.inl rfl)) h3
    have h1 := hstep 1 (Or.inl rfl) h2
    intro d0 hd1 hd6 w hwlen T hTV
    interval_cases d0
    · exact h1 w hwlen T hTV
    · exact h2 w hwlen T hTV
    · exact h3 w hwlen T hTV
    · exact h4 w hwlen T hTV
    · exact h5 w hwlen T hTV
    · exact h6 w hwlen T hTV
  rcases hV with ⟨_, _, _, _, _, _, _, hlV, hrV⟩
  have hL := haux 1 (by omega) (by omega) [false] rfl l hlV
  have hR := haux 1 (by omega) (by omega) [true] rfl r hrV
  simp [bitsRev] at hL hR
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
  · intro m1 _ m2 _ h; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _
    rw [← Fintype.sum_equiv (splitWordEquiv m 1) _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    let e1 : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b, invFun := fun f => f 0,
        left_inv := fun _ => rfl, right_inv := fun f => by funext k; fin_cases k; rfl }
    rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl), Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;>
      (rw [vecToWord_splitWordEquiv]; simp only [e1, Equiv.coe_fn_mk, vecToWord, nodeScale, followRev_append,
        followRev, child, Option.bind_some]; rfl)

noncomputable def child2Slots {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (T2 : PrefixTree L) :
    Finset (Fin L → Bool) × Finset (Fin L → Bool) :=
  if s < T2.splitScale scale then
    match T2 with
    | leaf _ => ((boundaryReps 5 T2).image (projGt scale s), ∅)
    | node _ _ tL tR => ((boundaryReps 4 tL).image (projGt scale s), (boundaryReps 4 tR).image (projGt scale s))
  else
    ((boundaryReps 5 T2).image (projGt scale s), ∅)

noncomputable def side1Slots {L : ℕ} (scale : Fin L → ℝ) (s : ℝ) (T1 : PrefixTree L) :
    Finset (Fin L → Bool) × Finset (Fin L → Bool) × Finset (Fin L → Bool) × Finset (Fin L → Bool) :=
  if s < T1.splitScale scale then
    match T1 with
    | leaf _ => ((boundaryReps 6 T1).image (projGt scale s), ∅, ∅, ∅)
    | node _ _ tL tR =>
        let (a1, a2) := child2Slots scale s tL
        let (a3, a4) := child2Slots scale s tR
        (a1, a2, a3, a4)
  else
    ((boundaryReps 6 T1).image (projGt scale s), ∅, ∅, ∅)

private lemma child2Slots_spec {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T2 : PrefixTree L} (hV : T2.Valid scale) {s : ℝ} (hs : 0 ≤ s) {w2 : ℕ} (hw2 : w2 < 4) :
    let p := child2Slots scale s T2
    p.1 ∪ p.2 = (boundaryReps 5 T2).image (projGt scale s) ∧
    Disjoint p.1 p.2 ∧
    IsCoordSplit p.1 p.2 ∧
    validChild2 p.1.card p.2.card = true ∧
    activePriceFrom scale s 2 w2 T2 ≤
      (if p.1.card + p.2.card ≤ 1 then 0 else dp3 (2 * w2) p.1.card + dp3 (2 * w2 + 1) p.2.card + priceD2 w2) ∧
    (p.1 = (match T2.child false with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (p.1.card ≤ 1 ∧ (match T2.child false with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (p.2 = (match T2.child true with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (p.2.card ≤ 1 ∧ (match T2.child true with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) := by
  dsimp only
  unfold child2Slots
  by_cases hact : s < T2.splitScale scale
  · rw [if_pos hact]
    cases T2 with
    | leaf y => simp [splitScale] at hact; linarith
    | node i rows tL tR =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
      have h4L := visCount_spec hmono 4 hlV hs
      have h4R := visCount_spec hmono 4 hrV hs
      have ⟨hdisj, hsp⟩ := projGt_active_split hVfull hact
        (boundaryReps_nonempty 4 tL) (boundaryReps_nonempty 4 tR)
        (boundaryReps_subset 4 hlV) (boundaryReps_subset 4 hrV)
      have hord : ¬ (2 ≤ ((boundaryReps 4 tR).image (projGt scale s)).card ∧
          ((boundaryReps 4 tL).image (projGt scale s)).card < 2) := by
        intro ⟨h2R, hltL⟩
        have h2L := (h4L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h4R.2.2 (by omega)).mp h2R) hlr)
        omega
      refine ⟨by simp [boundaryReps, Finset.image_union], hdisj, hsp, ?_, ?_, Or.inl rfl, Or.inl rfl⟩
      · unfold validChild2
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_true_eq, decide_eq_false_iff_not]
        right
        refine ⟨⟨⟨⟨h4L.1, by simpa using h4L.2.1⟩, h4R.1⟩, by simpa using h4R.2.1⟩, ?_⟩
        by_cases h2R : 2 ≤ ((boundaryReps 4 tR).image (projGt scale s)).card
        · right; omega
        · left; exact h2R
      · dsimp only
        rw [if_neg (by have := h4L.1; have := h4R.1; omega), activePriceFrom_eq2, if_pos hact]
        have hL := activePriceFrom_3_le hmono hlV hs (by omega : 2 * w2 < 8)
        have hR := activePriceFrom_3_le hmono hrV hs (by omega : 2 * w2 + 1 < 8)
        dsimp only; rw [priceD2_eq_priceWord hw2]; omega
  · rw [if_neg hact]
    have hle : T2.splitScale scale ≤ s := not_lt.mp hact
    have hcard1 : ((boundaryReps 5 T2).image (projGt scale s)).card = 1 :=
      card_image_projGt_eq_one_of_le hmono hV hle (boundaryReps_nonempty 5 T2) (boundaryReps_subset 5 hV)
    have hch_le : ∀ b : Bool,
        (match T2.child b with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1 := by
      intro b; cases T2 with
      | leaf _ => simp [child]
      | node i rows tL tR =>
        have hVfull := hV; rcases hV with ⟨hrows, _, _, _, _, _, _, hlV, hrV⟩
        cases b <;> simp only [child]
        · exact card_image_projGt_le_one_of_le hmono hVfull hle
            ((boundaryReps_subset 4 hlV).trans (by rw [allRows, hrows]; exact Finset.subset_union_left))
        · exact card_image_projGt_le_one_of_le hmono hVfull hle
            ((boundaryReps_subset 4 hrV).trans (by rw [allRows, hrows]; exact Finset.subset_union_right))
    refine ⟨by simp, Finset.disjoint_empty_right _, isCoordSplit_of_card_le_one (by simp [hcard1]),
      by simp [validChild2, hcard1], by rw [activePriceFrom_eq2, if_neg hact]; exact Nat.zero_le _,
      Or.inr ⟨by rw [hcard1], hch_le false⟩, Or.inr ⟨by simp, hch_le true⟩⟩

private lemma side1Slots_spec {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    {T1 : PrefixTree L} (hV : T1.Valid scale) {s : ℝ} (hs : 0 ≤ s) {side : ℕ} (hside : side < 2) :
    let q := side1Slots scale s T1
    let c1 := q.1; let c2 := q.2.1; let c3 := q.2.2.1; let c4 := q.2.2.2
    ((c1 ∪ c2) ∪ (c3 ∪ c4)) = (boundaryReps 6 T1).image (projGt scale s) ∧
    Disjoint c1 c2 ∧ Disjoint c3 c4 ∧ Disjoint (c1 ∪ c2) (c3 ∪ c4) ∧
    IsCoordSplit c1 c2 ∧ IsCoordSplit c3 c4 ∧ IsCoordSplit (c1 ∪ c2) (c3 ∪ c4) ∧
    validSide1 c1.card c2.card c3.card c4.card = true ∧
    activePriceFrom scale s 1 side T1 ≤ priceSide side c1.card c2.card c3.card c4.card ∧
    (c1 ∪ c2 = (match T1.child false with | some t => (boundaryReps 5 t).image (projGt scale s) | none => ∅) ∨
      ((c1 ∪ c2).card ≤ 1 ∧ (match T1.child false with | some t => (boundaryReps 5 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (c3 ∪ c4 = (match T1.child true with | some t => (boundaryReps 5 t).image (projGt scale s) | none => ∅) ∨
      ((c3 ∪ c4).card ≤ 1 ∧ (match T1.child true with | some t => (boundaryReps 5 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (c1 = (match T1.followRev [false, false] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (c1.card ≤ 1 ∧ (match T1.followRev [false, false] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (c2 = (match T1.followRev [true, false] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (c2.card ≤ 1 ∧ (match T1.followRev [true, false] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (c3 = (match T1.followRev [false, true] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (c3.card ≤ 1 ∧ (match T1.followRev [false, true] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) ∧
    (c4 = (match T1.followRev [true, true] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅) ∨
      (c4.card ≤ 1 ∧ (match T1.followRev [true, true] with | some t => (boundaryReps 4 t).image (projGt scale s) | none => ∅).card ≤ 1)) := by
  dsimp only
  unfold side1Slots
  by_cases hact : s < T1.splitScale scale
  · rw [if_pos hact]
    cases T1 with
    | leaf y => simp [splitScale] at hact; linarith
    | node i rows tL tR =>
      have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
      have hL := child2Slots_spec hmono hlV hs (by omega : 2 * side < 4)
      have hR := child2Slots_spec hmono hrV hs (by omega : 2 * side + 1 < 4)
      rcases hL with ⟨huL, hdL, hspL, hvalL, hprL, hc1m, hc2m⟩
      rcases hR with ⟨huR, hdR, hspR, hvalR, hprR, hc3m, hc4m⟩
      have h5L := visCount_spec hmono 5 hlV hs
      have h5R := visCount_spec hmono 5 hrV hs
      have ⟨hdisj, hsp⟩ := projGt_active_split hVfull hact
        (boundaryReps_nonempty 5 tL) (boundaryReps_nonempty 5 tR)
        (boundaryReps_subset 5 hlV) (boundaryReps_subset 5 hrV)
      have hcL_eq : (child2Slots scale s tL).1.card + (child2Slots scale s tL).2.card =
          ((boundaryReps 5 tL).image (projGt scale s)).card := by
        rw [← Finset.card_union_of_disjoint hdL, huL]
      have hcR_eq : (child2Slots scale s tR).1.card + (child2Slots scale s tR).2.card =
          ((boundaryReps 5 tR).image (projGt scale s)).card := by
        rw [← Finset.card_union_of_disjoint hdR, huR]
      refine ⟨by rw [huL, huR]; simp [boundaryReps, Finset.image_union],
        hdL, hdR, by rw [huL, huR]; exact hdisj, hspL, hspR, by rw [huL, huR]; exact hsp, ?_, ?_,
        Or.inl (by simpa [child] using huL), Or.inl (by simpa [child] using huR), ?_, ?_, ?_, ?_⟩
      · unfold validSide1
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        right
        refine ⟨⟨hvalL, hvalR⟩, ?_⟩
        by_cases h2R : 2 ≤ (child2Slots scale s tR).1.card + (child2Slots scale s tR).2.card
        · right
          have h2L := (h5L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h5R.2.2 (by omega)).mp (hcR_eq ▸ h2R)) hlr)
          omega
        · left; exact h2R
      · dsimp only
        rw [priceSide, activePriceFrom_eq1, if_pos hact, if_neg (by have := h5L.1; have := h5R.1; omega)]
        dsimp only
        rw [show 4 * side + 3 = 2 * (2 * side + 1) + 1 by omega,
            show 4 * side + 2 = 2 * (2 * side + 1) by omega,
            show 4 * side + 1 = 2 * (2 * side) + 1 by omega,
            show 4 * side = 2 * (2 * side) by omega,
            priceD1_eq_priceWord hside]
        omega
      · simpa [followRev, child] using hc1m
      · simpa [followRev, child] using hc2m
      · simpa [followRev, child] using hc3m
      · simpa [followRev, child] using hc4m
  · rw [if_neg hact]
    have hle : T1.splitScale scale ≤ s := not_lt.mp hact
    have hcard1 : ((boundaryReps 6 T1).image (projGt scale s)).card = 1 :=
      card_image_projGt_eq_one_of_le hmono hV hle (boundaryReps_nonempty 6 T1) (boundaryReps_subset 6 hV)
    have hsub_le : ∀ (w : List Bool) (d : ℕ),
        (match T1.followRev w with | some t => (boundaryReps d t).image (projGt scale s) | none => ∅).card ≤ 1 := by
      intro w d
      cases hw : T1.followRev w with
      | none => simp
      | some t =>
        have htV := followRev_valid hV w hw
        have hsub_rows : ∀ (w' : List Bool) (t' : PrefixTree L), T1.followRev w' = some t' → t'.allRows ⊆ T1.allRows := by
          intro w'
          induction w' with
          | nil => intro t' ht'; simp [followRev] at ht'; subst ht'; exact Subset.rfl
          | cons b tl ih =>
            intro t' ht'
            simp only [followRev] at ht'
            cases htl : T1.followRev tl with
            | none => rw [htl] at ht'; simp at ht'
            | some par =>
              rw [htl] at ht'; simp only [Option.bind_some] at ht'
              have hpar_sub := ih par htl
              have hparV := followRev_valid hV tl htl
              cases par with
              | leaf _ => simp [child] at ht'
              | node i' rws' l' r' =>
                rcases hparV with ⟨hrows, _, _, _, _, _, _, _, _⟩
                have hpar_eq : (PrefixTree.node i' rws' l' r').allRows = l'.allRows ∪ r'.allRows := hrows
                cases b <;> simp [child] at ht' <;> subst ht'
                · exact (Finset.subset_union_left.trans (hpar_eq ▸ hpar_sub))
                · exact (Finset.subset_union_right.trans (hpar_eq ▸ hpar_sub))
        exact card_image_projGt_le_one_of_le hmono hV hle ((boundaryReps_subset d htV).trans (hsub_rows w t hw))
    have hch_le : ∀ b : Bool,
        (match T1.child b with | some t => (boundaryReps 5 t).image (projGt scale s) | none => ∅).card ≤ 1 := by
      intro b; simpa [followRev] using hsub_le [b] 5
    refine ⟨by simp, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
      isCoordSplit_of_card_le_one (by simp [hcard1]), isCoordSplit_of_card_le_one (by simp),
      isCoordSplit_of_card_le_one (by simp [hcard1]),
      by simp [validSide1, hcard1], by rw [activePriceFrom_eq1, if_neg hact]; exact Nat.zero_le _,
      Or.inr ⟨by simp [hcard1], hch_le false⟩, Or.inr ⟨by simp, hch_le true⟩,
      Or.inr ⟨by rw [hcard1], hsub_le [false, false] 4⟩, Or.inr ⟨by simp, hsub_le [true, false] 4⟩,
      Or.inr ⟨by simp, hsub_le [false, true] 4⟩, Or.inr ⟨by simp, hsub_le [true, true] 4⟩⟩

/-- Weighted 15-projection deficit sum evaluated directly on the 15 fixed subsets `subReps sub w`
projected under `projGt scale s`. -/
noncomputable def subFifteenDeficit5 {L : ℕ} (scale : Fin L → ℝ) (sub : PrefixTree L) (s : ℝ)
    (p : {f // f ∈ boolAffineForms ((boundaryReps 7 sub).image (projGt scale s))} → ℝ) : ℝ :=
  let hSub := fun (w : List Bool) (hw : w.length ≤ 7) =>
    Finset.image_subset_image (f := projGt scale s) (subReps_subset_root sub w hw)
  5 * (nodeDeficit (hSub [] (by decide)) p +
       nodeDeficit (hSub [false] (by decide)) p + nodeDeficit (hSub [true] (by decide)) p +
       nodeDeficit (hSub [false, false] (by decide)) p + nodeDeficit (hSub [true, false] (by decide)) p +
       nodeDeficit (hSub [false, true] (by decide)) p + nodeDeficit (hSub [true, true] (by decide)) p) +
  3 * (nodeDeficit (hSub [false, false, false] (by decide)) p + nodeDeficit (hSub [true, false, false] (by decide)) p +
       nodeDeficit (hSub [false, true, false] (by decide)) p + nodeDeficit (hSub [true, true, false] (by decide)) p +
       nodeDeficit (hSub [false, false, true] (by decide)) p + nodeDeficit (hSub [true, false, true] (by decide)) p +
       nodeDeficit (hSub [false, true, true] (by decide)) p + nodeDeficit (hSub [true, true, true] (by decide)) p)

/-- **Master Pointwise Prefix-Tree Depth-6 Budget Theorem**:
For ANY valid internal subtree `sub` of `PrefixTree L`, ANY threshold `s ∈ [0, sub.splitScale scale)`,
and ANY probability distribution `p` on `boolAffineForms ((boundaryReps 7 sub).image (projGt scale s))`:
`gBudget * (∑_{1 ≤ k ≤ 6, active} priceCoeff k (bitsRev v)) + (1/5) * subFifteenDeficit5 scale sub s p ≤ gBudget`. -/
theorem pointwise_budget_at_scale (h15 : UniversalFifteenCapHyp) {L : ℕ} {scale : Fin L → ℝ}
    (hpos : ∀ i, 0 < scale i) (hmono : StrictMono scale)
    {sub : PrefixTree L} (hV : sub.Valid scale) {s : ℝ} (hs : 0 ≤ s) (hact : s < sub.splitScale scale)
    (p : {f // f ∈ boolAffineForms ((boundaryReps 7 sub).image (projGt scale s))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
      if s < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
      (1 / 5 : ℝ) * subFifteenDeficit5 scale sub s p ≤ gBudget := by
  cases sub with
  | leaf y => simp [splitScale] at hact; linarith
  | node i rows l r =>
    have hVfull := hV; rcases hV with ⟨_, _, _, _, hlr, _, _, hlV, hrV⟩
    have hL := side1Slots_spec hmono hlV hs (by omega : 0 < 2)
    have hR := side1Slots_spec hmono hrV hs (by omega : 1 < 2)
    let a11 := (side1Slots scale s l).1
    let a12 := (side1Slots scale s l).2.1
    let a21 := (side1Slots scale s l).2.2.1
    let a22 := (side1Slots scale s l).2.2.2
    let b11 := (side1Slots scale s r).1
    let b12 := (side1Slots scale s r).2.1
    let b21 := (side1Slots scale s r).2.2.1
    let b22 := (side1Slots scale s r).2.2.2
    rcases hL with ⟨huL, hda1, hda2, hda, hsa1, hsa2, hsA, hvalL, hprL,
      hmLL, hmLR, hm11, hm12, hm21, hm22⟩
    rcases hR with ⟨huR, hdb1, hdb2, hdb, hsb1, hsb2, hsB, hvalR, hprR,
      hmRL, hmRR, hm31, hm32, hm41, hm42⟩
    have ⟨hdAB, hsAB⟩ := projGt_active_split hVfull hact
      (boundaryReps_nonempty 6 l) (boundaryReps_nonempty 6 r)
      (boundaryReps_subset 6 hlV) (boundaryReps_subset 6 hrV)
    rw [← huL, ← huR] at hdAB hsAB
    have hXeq : (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))) =
        (boundaryReps 7 (node i rows l r)).image (projGt scale s) := by
      rw [huL, huR]; simp [boundaryReps, Finset.image_union]
    have hcard : (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22))).card ≤ 128 := by
      rw [hXeq]; exact Finset.card_image_le.trans (by simpa using boundaryReps_card_le 7 (node i rows l r))
    have h6L := visCount_spec hmono 6 hlV hs
    have h6R := visCount_spec hmono 6 hrV hs
    have hcardL_sum : a11.card + a12.card + a21.card + a22.card =
        ((boundaryReps 6 l).image (projGt scale s)).card := by
      dsimp only [a11, a12, a21, a22]
      rw [← huL, Finset.card_union_of_disjoint hda, Finset.card_union_of_disjoint hda1,
          Finset.card_union_of_disjoint hda2]; omega
    have hcardR_sum : b11.card + b12.card + b21.card + b22.card =
        ((boundaryReps 6 r).image (projGt scale s)).card := by
      dsimp only [b11, b12, b21, b22]
      rw [← huR, Finset.card_union_of_disjoint hdb, Finset.card_union_of_disjoint hdb1,
          Finset.card_union_of_disjoint hdb2]; omega
    have hord : 2 ≤ b11.card + b12.card + b21.card + b22.card →
        2 ≤ a11.card + a12.card + a21.card + a22.card := by
      intro h2R
      have h2L := (h6L.2.2 (by omega)).mpr (lt_of_lt_of_le ((h6R.2.2 (by omega)).mp (hcardR_sum ▸ h2R)) hlr)
      omega
    -- Transport `p` across `hXeq : X_slots = X_root`.
    let p' : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} → ℝ :=
      fun f => p ⟨f.1, hXeq ▸ f.2⟩
    have hp0' : ∀ f, 0 ≤ p' f := fun f => hp0 _
    have hp1' : ∑ f, p' f = 1 := by
      let e : {f // f ∈ boolAffineForms (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))} ≃
          {f // f ∈ boolAffineForms ((boundaryReps 7 (node i rows l r)).image (projGt scale s))} :=
        Equiv.subtypeEquivRight (fun f => by rw [hXeq])
      exact (Fintype.sum_equiv e p' p (fun f => rfl)).trans hp1
    have hbud := pointwise_shape_budget h15 hda1 hda2 hda hdb1 hdb2 hdb hdAB hsAB hsA hsB
      hsa1 hsa2 hsb1 hsb2 hvalL hvalR hord hcard p' hp0' hp1'
    -- Compare the price sum against `priceSide 0 + priceSide 1`.
    have hprice_nat : ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        (if s < (node i rows l r).nodeScale scale (vecToWord v) then priceWord k (bitsRev (vecToWord v)) else 0) ≤
        priceSide 0 a11.card a12.card a21.card a22.card + priceSide 1 b11.card b12.card b21.card b22.card := by
      rw [← activePriceFrom_eq_sum_words hpos hVfull hs]
      dsimp only [a11, a12, a21, a22, b11, b12, b21, b22]; omega
    have hprice_real : (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        if s < (node i rows l r).nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) ≤
        ((priceSide 0 a11.card a12.card a21.card a22.card +
          priceSide 1 b11.card b12.card b21.card b22.card : ℕ) : ℝ) / (D_TR : ℝ) := by
      have hLHS : (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          if s < (node i rows l r).nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) =
          ((∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
            if s < (node i rows l r).nodeScale scale (vecToWord v) then priceWord k (bitsRev (vecToWord v)) else 0 : ℕ) : ℝ) / (D_TR : ℝ) := by
        push_cast; simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp only [priceCoeff, zero_div]
      rw [hLHS]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hprice_nat) (by unfold D_TR; positivity)
    -- Match `fifteenDeficit5 ... p'` term-by-term with `subFifteenDeficit5 ... p`!
    have hdef_eq : subFifteenDeficit5 scale (node i rows l r) s p =
        fifteenDeficit5 a11 a12 a21 a22 b11 b12 b21 b22 p' := by
      have htr : ∀ {S₁ S₂ : Finset (Fin L → Bool)}
          (h1 : S₁ ⊆ (boundaryReps 7 (node i rows l r)).image (projGt scale s))
          (h2 : S₂ ⊆ (((a11 ∪ a12) ∪ (a21 ∪ a22)) ∪ ((b11 ∪ b12) ∪ (b21 ∪ b22)))),
          (S₂ = S₁ ∨ (S₂.card ≤ 1 ∧ S₁.card ≤ 1)) →
          nodeDeficit h1 p = nodeDeficit h2 p' := by
        intro S₁ S₂ h1 h2 hrel
        have hnode : ∀ {X₁ X₂ : Finset (Fin L → Bool)} (hX : X₁ = X₂)
            (hS : S₂ ⊆ X₁) (q : {f // f ∈ boolAffineForms X₂} → ℝ),
            nodeDeficit (hX ▸ hS) q = nodeDeficit hS (fun f => q ⟨f.1, hX ▸ f.2⟩) := by
          intro X₁ X₂ hX hS q; subst hX; rfl
        rw [← hnode hXeq h2 p]
        exact (nodeDeficit_congr_set (hXeq ▸ h2) h1 p hrel).symm
      have hsub_img : ∀ (w : List Bool),
          (subReps (node i rows l r) w).image (projGt scale s) =
          match (node i rows l r).followRev w with
          | some t => (boundaryReps (7 - w.length) t).image (projGt scale s)
          | none => ∅ := by
        intro w; unfold subReps; cases (node i rows l r).followRev w <;> simp
      unfold subFifteenDeficit5 fifteenDeficit5
      dsimp only
      have e0 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [] (by decide))) Subset.rfl (Or.inl hXeq)
      have eL := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false] (by decide))) Finset.subset_union_left
        (Or.inl (by rw [hsub_img]; simpa [followRev, child] using huL))
      have eR := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true] (by decide))) Finset.subset_union_right
        (Or.inl (by rw [hsub_img]; simpa [followRev, child] using huR))
      have eLL := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, false] (by decide)))
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (by rw [hsub_img]; simpa [followRev, child] using hmLL)
      have eLR := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, false] (by decide)))
        (Finset.subset_union_right.trans Finset.subset_union_left)
        (by rw [hsub_img]; simpa [followRev, child] using hmLR)
      have eRL := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, true] (by decide)))
        (Finset.subset_union_left.trans Finset.subset_union_right)
        (by rw [hsub_img]; simpa [followRev, child] using hmRL)
      have eRR := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, true] (by decide)))
        (Finset.subset_union_right.trans Finset.subset_union_right)
        (by rw [hsub_img]; simpa [followRev, child] using hmRR)
      have e11 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, false, false] (by decide)))
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (by rw [hsub_img]; simpa [followRev, child] using hm11)
      have e12 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, false, false] (by decide)))
        (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (by rw [hsub_img]; simpa [followRev, child] using hm12)
      have e21 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, true, false] (by decide)))
        (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
        (by rw [hsub_img]; simpa [followRev, child] using hm21)
      have e22 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, true, false] (by decide)))
        (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
        (by rw [hsub_img]; simpa [followRev, child] using hm22)
      have e31 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, false, true] (by decide)))
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right))
        (by rw [hsub_img]; simpa [followRev, child] using hm31)
      have e32 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, false, true] (by decide)))
        (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right))
        (by rw [hsub_img]; simpa [followRev, child] using hm32)
      have e41 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [false, true, true] (by decide)))
        (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
        (by rw [hsub_img]; simpa [followRev, child] using hm41)
      have e42 := htr (Finset.image_subset_image (subReps_subset_root (node i rows l r) [true, true, true] (by decide)))
        (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
        (by rw [hsub_img]; simpa [followRev, child] using hm42)
      rw [e0, eL, eR, eLL, eLR, eRL, eRR, e11, e12, e21, e22, e31, e32, e41, e42]
    rw [hdef_eq]
    have hm := mul_le_mul_of_nonneg_left hprice_real gBudget_pos.le
    linarith

/-- **Prefix-Tree Cardinality Bound from Local Depth-6 Slack**:
If every internal node `sub` of `T = build scale Y hY` satisfies `t_lo ≤ sub.splitScale scale`
and satisfies the local depth-6 slack inequality, then
`(Y.card - 1) * t_lo ^ (193 / 500) ≤ C_tree * (T.splitScale scale) ^ (193 / 500)`. -/
theorem card_bound_of_local_slack :
    ∃ C_tree : ℝ, 0 < C_tree ∧
    ∀ {L : ℕ} {scale : Fin L → ℝ} (_ : ∀ i, 0 < scale i) (_ : StrictMono scale)
      {Y : Finset (Fin L → Bool)} (hY : Y.Nonempty) {t_lo : ℝ} (_ : 0 ≤ t_lo),
      let T := build scale Y hY
      (∀ (w : List Bool) (sub : PrefixTree L), T.followRev w = some sub →
        0 < sub.splitScale scale → t_lo ≤ sub.splitScale scale) →
      (∀ (w : List Bool) (sub : PrefixTree L), T.followRev w = some sub →
        0 < sub.splitScale scale →
        ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
          epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale scale (vecToWord s) ≤
        sub.splitScale scale) →
      ((Y.card : ℝ) - 1) * t_lo ^ ((193 : ℝ) / 500) ≤
        C_tree * (T.splitScale scale) ^ ((193 : ℝ) / 500) := by
  obtain ⟨C_tree, hCpos, hbound⟩ := prefix_tree_sigma_sum_bound
  refine ⟨C_tree, hCpos, fun {L scale} hpos hmono {Y} hY {t_lo} htlo hmin hloc => ?_⟩
  set T := build scale Y hY
  obtain ⟨hrows, hV, _⟩ := build_spec hpos hmono Y hY
  have hloc_all : ∀ m < T.depth, ∀ u : Fin m → Bool,
      ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
        epsSlack * priceCoeff k (bitsRev (vecToWord s)) * T.nodeScale scale (vecToWord s ++ vecToWord u) ≤
      T.nodeScale scale (vecToWord u) := by
    intro m _ u
    simp only [nodeScale]
    cases hu : T.followRev (vecToWord u) with
    | none =>
      have h0 : ∀ k, ∀ s : Fin k → Bool, T.followRev (vecToWord s ++ vecToWord u) = none := by
        intro k s; rw [followRev_append, hu]; rfl
      simp [h0]
    | some sub =>
      by_cases hsub0 : 0 < sub.splitScale scale
      · have hrew : ∀ k, ∀ s : Fin k → Bool,
            (match T.followRev (vecToWord s ++ vecToWord u) with | some t => t.splitScale scale | none => 0) =
            sub.nodeScale scale (vecToWord s) := by
          intro k s; rw [followRev_append, hu]; rfl
        simp_rw [hrew]
        exact hloc (vecToWord u) sub hu hsub0
      · have hsub_eq0 : sub.splitScale scale = 0 :=
          le_antisymm (not_lt.mp hsub0) (splitScale_nonneg hpos sub)
        have hsubV := followRev_valid hV (vecToWord u) hu
        have h0 : ∀ k, ∀ s : Fin k → Bool,
            (match T.followRev (vecToWord s ++ vecToWord u) with | some t => t.splitScale scale | none => 0) = 0 := by
          intro k s
          have hle : sub.nodeScale scale (vecToWord s) ≤ sub.splitScale scale :=
            nodeScale_le_splitScale hpos hsubV (vecToWord s)
          have hnn := nodeScale_nonneg hpos sub (vecToWord s)
          rw [followRev_append, hu]
          change sub.nodeScale scale (vecToWord s) = 0; linarith
        simp [h0, hsub_eq0]
  have hsum_ub := hbound T.depth (T.nodeScale scale) (nodeScale_nonneg hpos T) hloc_all
  have hroot_eq : T.nodeScale scale [] = T.splitScale scale := rfl
  rw [hroot_eq] at hsum_ub
  have hsum_lb : ((Y.card : ℝ) - 1) * t_lo ^ ((193 : ℝ) / 500) ≤
      ∑ n ∈ Finset.range (T.depth + 1), ∑ v : Fin n → Bool,
        (T.nodeScale scale (vecToWord v)) ^ ((193 : ℝ) / 500) := by
    have hcard_int : (T.internalCount : ℝ) = (Y.card : ℝ) - 1 := by
      have h1 := T.internalCount_add_one
      have h2 := card_allRows_eq_leafCount hV
      rw [hrows] at h2
      have hnat : T.internalCount + 1 = Y.card := h1.trans h2.symm
      have : (T.internalCount : ℝ) + 1 = (Y.card : ℝ) := by exact_mod_cast hnat
      linarith
    rw [← hcard_int, ← sum_internal_indicator hpos T T.depth le_rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hgt : 0 < T.nodeScale scale (vecToWord v)
    · rw [if_pos hgt, one_mul]
      unfold nodeScale at hgt ⊢
      cases hv : T.followRev (vecToWord v) with
      | none => rw [hv] at hgt; linarith
      | some sub =>
        rw [hv] at hgt; dsimp only at hgt ⊢
        exact Real.rpow_le_rpow htlo (hmin (vecToWord v) sub hv hgt) (by norm_num)
    · rw [if_neg hgt, zero_mul]
      exact Real.rpow_nonneg (nodeScale_nonneg hpos T _) _
  exact hsum_lb.trans hsum_ub

end PrefixTree

/-! ## 5. Amplification: `(k - 1) * β_k^(193/500) ≤ C` → `β_k ≤ k^{-(500/193)}` and `ζ` Bounds -/

/-- For any `k ≥ 2`, `0 < beta k` follows unconditionally from `forest28_beta_lower_bound`
and monotonicity `beta_antitone`. -/
theorem beta_pos_of_ge_two {k : ℕ} (_hk : 2 ≤ k) : 0 < beta k := by
  set lam : ℝ := (101 : ℝ) / 100
  have hlam1 : 1 < lam := by unfold lam; norm_num
  have hpoly : lam ^ 28 ≤ 1 + lam ^ (28 - 23) := by unfold lam; norm_num
  have hgrow : Tendsto (fun T : ℕ => (1 / lam ^ 28) * lam ^ T) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt hlam1)
  obtain ⟨T0, hT0⟩ := (hgrow.eventually (Filter.eventually_ge_atTop (k : ℝ))).exists_forall_of_atTop
  set T := max T0 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hleR : (k : ℝ) ≤ (forestLeafCard 28 23 T (by omega) (by omega) : ℝ) :=
    (hT0 T (le_max_left _ _)).trans (forestLeafCard_ge_pow 28 23 T (by omega) (by omega) hlam1.le hpoly)
  have hle : k ≤ forestLeafCard 28 23 T (by omega) (by omega) := by exact_mod_cast hleR
  have hlb := forest28_beta_lower_bound T hT1
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) * ((926149646268 : ℝ) / 10 ^ 12) ^ (T - 1) := by
    positivity
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos hlb) (beta_antitone hle)

/-- **Amplification Theorem**:
From any uniform constant `C > 0` with `(k - 1) * (beta k)^(193/500) ≤ C` for all `k ≥ 2`,
supermultiplicativity `beta_pow_le_beta_pow` eliminates `C` to yield
`∀ k ≥ 2, beta k ≤ k ^ (-(500 / 193))`, existence of `ζ = lim_{k → ∞} zetaRatio k`,
`0.3554943 < ζ ≤ 193 / 500`, and `fgkEta < ζ` (disproving FGK Conjecture 1)! -/
theorem beta_upper_and_zeta_of_C
    (hC_ex : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ((k : ℝ) - 1) * (beta k) ^ ((193 : ℝ) / 500) ≤ C) :
    (∀ (k : ℕ), 2 ≤ k → beta k ≤ (k : ℝ) ^ (-(500 / 193 : ℝ))) ∧
    (∃ ζ : ℝ, Tendsto zetaRatio atTop (nhds ζ) ∧
      (3554943 : ℝ) / 10 ^ 7 < ζ ∧ ζ ≤ 193 / 500 ∧ fgkEta < ζ) := by
  obtain ⟨C, hCpos, hC⟩ := hC_ex
  have hbeta_ub : ∀ (k : ℕ), 2 ≤ k → beta k ≤ (k : ℝ) ^ (-(500 / 193 : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbp : 0 < beta k := beta_pos_of_ge_two hk
    -- Prove `(k : ℝ) * (beta k)^(193/500) ≤ 1` by contradiction via `j → ∞`!
    have hprod_le1 : (k : ℝ) * (beta k) ^ ((193 : ℝ) / 500) ≤ 1 := by
      by_contra hgt; push Not at hgt
      set α : ℝ := (k : ℝ) * (beta k) ^ ((193 : ℝ) / 500)
      have hα1 : 1 < α := hgt
      have hpow_atTop : Tendsto (fun j : ℕ => α ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hα1
      obtain ⟨j0, hj0⟩ := (hpow_atTop.eventually (Filter.eventually_gt_atTop (2 * C))).exists_forall_of_atTop
      set j := max j0 1
      have hj1 : 1 ≤ j := le_max_right _ _
      have hkj2 : 2 ≤ k ^ j := by
        calc 2 ≤ k := hk
          _ = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ j := Nat.pow_le_pow_right (by omega) hj1
      have h1 := hC (k ^ j) hkj2
      have h2 := beta_pow_le_beta_pow k j hj1
      have h3 : ((beta k) ^ j) ^ ((193 : ℝ) / 500) ≤ (beta (k ^ j)) ^ ((193 : ℝ) / 500) :=
        Real.rpow_le_rpow (pow_nonneg hbp.le j) h2 (by norm_num)
      have h4 : ((beta k) ^ j) ^ ((193 : ℝ) / 500) = ((beta k) ^ ((193 : ℝ) / 500)) ^ j := by
        rw [← Real.rpow_natCast (beta k), ← Real.rpow_mul hbp.le, mul_comm (j : ℝ),
            Real.rpow_mul hbp.le, Real.rpow_natCast]
      have hkj_half : ((k : ℝ) ^ j) / 2 ≤ ((k ^ j : ℕ) : ℝ) - 1 := by
        have h2j : (2 : ℝ) ≤ (k : ℝ) ^ j := by exact_mod_cast hkj2
        rw [Nat.cast_pow]; linarith
      have hαj_le : α ^ j / 2 ≤ C := by
        calc α ^ j / 2
            = ((k : ℝ) ^ j / 2) * ((beta k) ^ ((193 : ℝ) / 500)) ^ j := by
              dsimp only [α]; rw [mul_pow]; ring
          _ ≤ (((k ^ j : ℕ) : ℝ) - 1) * ((beta k) ^ ((193 : ℝ) / 500)) ^ j :=
              mul_le_mul_of_nonneg_right hkj_half (pow_nonneg (Real.rpow_pos_of_pos hbp _).le j)
          _ ≤ (((k ^ j : ℕ) : ℝ) - 1) * (beta (k ^ j)) ^ ((193 : ℝ) / 500) := by
              rw [← h4]
              have h2kj : (2 : ℝ) ≤ ((k ^ j : ℕ) : ℝ) := by exact_mod_cast hkj2
              exact mul_le_mul_of_nonneg_left h3 (by linarith)
          _ ≤ C := h1
      have hbig : 2 * C < α ^ j := hj0 j (le_max_left _ _)
      linarith
    have hpow_le : (beta k) ^ ((193 : ℝ) / 500) ≤ (k : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le, Real.rpow_one, ← one_div, le_div_iff₀ hk_pos]
      linarith
    calc beta k = ((beta k) ^ ((193 : ℝ) / 500)) ^ ((500 : ℝ) / 193) := by
          rw [← Real.rpow_mul hbp.le]; norm_num
      _ ≤ ((k : ℝ) ^ (-(1 : ℝ))) ^ ((500 : ℝ) / 193) :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos hbp _).le hpow_le (by norm_num)
      _ = (k : ℝ) ^ (-(500 / 193 : ℝ)) := by
          rw [← Real.rpow_mul hk_pos.le]; norm_num
  have hbeta_lt1 : ∀ k ≥ 2, beta k < 1 := by
    intro k hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlt : (k : ℝ) ^ (-(500 / 193 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
      right; exact Real.one_lt_rpow hk_gt1 (by norm_num)
    exact (hbeta_ub k hk).trans_lt hlt
  have hzeta_le : ∀ k ≥ 2, zetaRatio k ≤ 193 / 500 := by
    intro k hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hbp : 0 < beta k := beta_pos_of_ge_two hk
    have hblt1 : beta k < 1 := hbeta_lt1 k hk
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlogb_inv : (500 / 193 : ℝ) * Real.log (k : ℝ) ≤ Real.log (1 / beta k) := by
      have h1 : (k : ℝ) ^ ((500 : ℝ) / 193) ≤ 1 / beta k := by
        rw [le_div_iff₀ hbp]
        have h := hbeta_ub k hk
        rw [Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at h
        linarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) h1
      rwa [Real.log_rpow (by positivity)] at hlog
    have hlog_pos : 0 < Real.log (1 / beta k) := by
      exact Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hbp, hblt1⟩)
    unfold zetaRatio
    rw [div_le_iff₀ hlog_pos]
    linarith
  have hbdd : BddAbove (zetaRatio '' Set.Ici (2 : ℕ)) :=
    ⟨193 / 500, by rintro _ ⟨k, hk, rfl⟩; exact hzeta_le k hk⟩
  obtain ⟨htend, _, _⟩ := zeta_limit_exists (fun k hk => beta_pos_of_ge_two hk) hbeta_lt1 hbdd
  set ζ := sSup (zetaRatio '' Set.Ici (2 : ℕ))
  have hζ_le : ζ ≤ 193 / 500 :=
    csSup_le ⟨zetaRatio 2, 2, by simp, rfl⟩ (by rintro _ ⟨k, hk, rfl⟩; exact hzeta_le k hk)
  -- Strictly `0.3554943 < ζ` using `forest28_eventually_gt` + `forest28_exponent_gt`!
  -- Actually `forest28_exponent_gt` gives `3554943/10^7 < E28`, and `le_zetaLower_of_seq` gives
  -- `∀ ε > 0, ∀ᶠ k, E28 - ε ≤ zetaRatio k`, so `E28 ≤ ζ` and hence `3554943/10^7 < E28 ≤ ζ`!
  have hE28_le_ζ : Real.log ((10276486495415 : ℝ) / 10 ^ 13) /
      Real.log (1 / ((926149646268 : ℝ) / 10 ^ 12)) ≤ ζ := by
    by_contra hlt; push Not at hlt
    set E28 := Real.log ((10276486495415 : ℝ) / 10 ^ 13) / Real.log (1 / ((926149646268 : ℝ) / 10 ^ 12))
    set ε := (E28 - ζ) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hpoly28 : ((10276486495415 : ℝ) / 10 ^ 13) ^ 28 ≤
        1 + ((10276486495415 : ℝ) / 10 ^ 13) ^ (28 - 23) := by
      norm_num
    have hev := le_zetaLower_of_seq (kseq := fun T => forestLeafCard 28 23 T (by omega) (by omega))
      (lam := (10276486495415 : ℝ) / 10 ^ 13) (tau := (926149646268 : ℝ) / 10 ^ 12)
      (c0 := (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) / ((926149646268 : ℝ) / 10 ^ 12))
      (c1 := 1 / ((10276486495415 : ℝ) / 10 ^ 13) ^ 28)
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      (fun T _ => forestLeafCard_ge_pow 28 23 T (by omega) (by omega) (by norm_num) hpoly28)
      (fun T hT => by
        have h := forest28_beta_lower_bound T hT
        have hpow : ((926149646268 : ℝ) / 10 ^ 12) ^ T =
            ((926149646268 : ℝ) / 10 ^ 12) * ((926149646268 : ℝ) / 10 ^ 12) ^ (T - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hT]
        have heq : (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) / ((926149646268 : ℝ) / 10 ^ 12) *
            ((926149646268 : ℝ) / 10 ^ 12) ^ T =
            (1 / 16 : ℝ) ^ 27 * (1 / 100 : ℝ) * ((926149646268 : ℝ) / 10 ^ 12) ^ (T - 1) := by
          rw [hpow]; field_simp
        linarith)
      hbeta_lt1 ε hε
    have hev2 := htend.eventually (Metric.ball_mem_nhds ζ hε)
    obtain ⟨k, hk1, hk2⟩ := (hev.and hev2).exists
    rw [Real.dist_eq] at hk2
    have h1' : E28 - ε ≤ zetaRatio k := hk1
    have hlt_k : zetaRatio k < ζ + ε := by linarith [(abs_lt.mp hk2).2]
    have heps : ε = (E28 - ζ) / 2 := rfl
    linarith
  have hζ_gt : (3554943 : ℝ) / 10 ^ 7 < ζ := forest28_exponent_gt.trans_le hE28_le_ζ
  exact ⟨hbeta_ub, ζ, htend, hζ_gt, hζ_le, fgkEta_lt_forest28.trans hζ_gt⟩

end EqualSumsRandomSets
