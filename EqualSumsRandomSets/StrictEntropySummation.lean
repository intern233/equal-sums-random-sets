import EqualSumsRandomSets.StrictEntropyGap
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Geometric Summation, Nondegenerate Words, and Many Distinct Sum Classes

Second half of Section 3 of `04_条件概率修补.pdf`:
- `strict_entropy_moment_bound`: summing `complete_bin_moment_estimate` over unsaturated
  and saturated pairs yields `∫_{G(D)} ∑_x r_A(x)^{1 + ε} ≤ C₀ * D^{-ε * topEnergy S}`.
- `degenWordMass_integral_le`: for a full-support flag system, the expected mass of
  degenerate words decays polynomially in `D`.
- `many_distinct_nondegenerate_classes`: Markov + convex Jensen gives `≥ c * D^{topEnergy S}`
  distinct nondegenerate compatible sum classes modulo `⟨1⟩` with probability `≥ 1 - δ`.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## Elementary growth and geometric summation helpers -/

/-- For any `α > 0`, `m : ℕ`, and `K : ℝ`, `K * (log D + 2)^m ≤ D^α` for all sufficiently large `D`. -/
lemma exists_D_log_le_rpow {α : ℝ} (hα : 0 < α) (m : ℕ) (K : ℝ) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → K * (Real.log D + 2) ^ m ≤ D ^ α := by
  let M : ℝ := max 1 K * (4 / α) ^ m * (m.factorial : ℝ)
  let L₀ : ℝ := max 2 ((2 / α) * M)
  refine ⟨Real.exp L₀, by
    have hL : 0 < L₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact Real.one_lt_exp_iff.mpr hL, fun D hD => ?_⟩
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hlog_ge : L₀ ≤ Real.log D := by
    have h1 := Real.log_le_log (Real.exp_pos _) hD
    rwa [Real.log_exp] at h1
  have hlog2 : 2 ≤ Real.log D := le_trans (le_max_left _ _) hlog_ge
  have hlogM : (2 / α) * M ≤ Real.log D := le_trans (le_max_right _ _) hlog_ge
  set u := (α / 2) * Real.log D
  have hu0 : 0 ≤ u := by positivity
  have hlog_add : Real.log D + 2 ≤ (4 / α) * u := by
    have : (4 / α) * u = 2 * Real.log D := by dsimp [u]; field_simp [ne_of_gt hα]; ring
    linarith
  have hpow_le : (Real.log D + 2) ^ m ≤ (4 / α) ^ m * (m.factorial : ℝ) * Real.exp u := by
    calc (Real.log D + 2) ^ m
        ≤ ((4 / α) * u) ^ m := pow_le_pow_left₀ (by linarith) hlog_add m
      _ = (4 / α) ^ m * u ^ m := mul_pow _ _ _
      _ ≤ (4 / α) ^ m * ((m.factorial : ℝ) * Real.exp u) := by
          gcongr; exact pow_le_factorial_mul_exp hu0 m
      _ = (4 / α) ^ m * (m.factorial : ℝ) * Real.exp u := by ring
  have hM_le_exp : M ≤ Real.exp u := by
    have hM_le_u : M ≤ u := by
      have : (α / 2) * ((2 / α) * M) = M := by field_simp [ne_of_gt hα]
      have hmul := mul_le_mul_of_nonneg_left hlogM (by positivity : 0 ≤ α / 2)
      dsimp [u]; linarith
    linarith [Real.add_one_le_exp u]
  have hK_le : K ≤ max 1 K := le_max_right _ _
  have hKM : K * (Real.log D + 2) ^ m ≤ Real.exp u * Real.exp u := by
    calc K * (Real.log D + 2) ^ m
        ≤ max 1 K * (Real.log D + 2) ^ m := by
          apply mul_le_mul_of_nonneg_right hK_le (pow_nonneg (by linarith) m)
      _ ≤ max 1 K * ((4 / α) ^ m * (m.factorial : ℝ) * Real.exp u) := by
          apply mul_le_mul_of_nonneg_left hpow_le (le_trans (by norm_num) (le_max_left 1 K))
      _ = M * Real.exp u := by dsimp [M]; ring
      _ ≤ Real.exp u * Real.exp u := by
          apply mul_le_mul_of_nonneg_right hM_le_exp (le_of_lt (Real.exp_pos _))
  have hexp_sq : Real.exp u * Real.exp u = D ^ α := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hDpos]
    congr 1; dsimp [u]; ring
  linarith

/-- Uniform bound on finite sums `∑_{t < M} (t + 2)^d * exp(-α * t)` for `α > 0`. -/
lemma geom_poly_exp_sum_le {α : ℝ} (hα : 0 < α) (d M : ℕ) :
    ∑ t ∈ Finset.range M, ((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ)) ≤
      (2 / α) ^ d * (d.factorial : ℝ) * Real.exp α / (1 - Real.exp (-(α / 2))) := by
  set q := Real.exp (-(α / 2))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ t ∈ Finset.range M,
      ((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ)) ≤
        ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α) * q ^ t := by
    intro t _
    set u := (α / 2) * ((t + 2 : ℕ) : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have ht_eq : ((t + 2 : ℕ) : ℝ) = (2 / α) * u := by
      dsimp [u]; field_simp [ne_of_gt hα]
    have hpow : ((t + 2 : ℕ) : ℝ) ^ d ≤ (2 / α) ^ d * (d.factorial : ℝ) * Real.exp u := by
      rw [ht_eq, mul_pow]
      have := pow_le_factorial_mul_exp hu0 d
      have hpos : 0 ≤ (2 / α) ^ d := by positivity
      nlinarith
    have hexp_split : Real.exp u * Real.exp (-α * (t : ℝ)) = Real.exp α * q ^ t := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [u]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos (-α * (t : ℝ))))
    linarith [show (2 / α) ^ d * (d.factorial : ℝ) * Real.exp u * Real.exp (-α * (t : ℝ)) =
      (2 / α) ^ d * (d.factorial : ℝ) * (Real.exp α * q ^ t) by rw [mul_assoc, hexp_split]]
  calc ∑ t ∈ Finset.range M, ((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ))
      ≤ ∑ t ∈ Finset.range M, ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α) * q ^ t :=
        Finset.sum_le_sum hterm
    _ = ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α) * ∑ t ∈ Finset.range M, q ^ t := by
        rw [← Finset.mul_sum]
    _ = ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α) * ((q ^ M - 1) / (q - 1)) := by
        rw [geom_sum_eq (ne_of_lt hq1)]
    _ ≤ ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α) * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hrew : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
          field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
        rw [hrew]
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : 0 ≤ q ^ M := pow_nonneg hq0 M
        linarith
    _ = (2 / α) ^ d * (d.factorial : ℝ) * Real.exp α / (1 - q) := by ring

/-! ## Compatible-pair counting and geometric summation -/

/-- Every compatible pair `(W, pb)` satisfies `stagePivotCount S D pb j ≤ stageDim S j` for all `j`. -/
lemma stagePivotCount_le_stageDim {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) {h D : ℝ} (hD : 1 < D) (hh : 0 < h)
    {s : ℕ} {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)} {pb : Fin s → ℕ}
    (hcompat : isCompatibleChainBins S h D s W pb) (j : Fin r) :
    stagePivotCount S D pb j ≤ stageDim S j := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hW_spec := (mem_validChainsFinset_iff S s W).mp hcompat.1
  let C : DiffChain S s := ⟨W, hW_spec.1, hW_spec.2.1, hW_spec.2.2⟩
  set F := Finset.univ.filter (fun ℓ : Fin s => S.c j.succ < 1 - (pb ℓ : ℝ) / Real.log D)
  by_cases hF : F.card = 0
  · unfold stagePivotCount; change F.card ≤ stageDim S j; rw [hF]; exact Nat.zero_le _
  · -- Since `F` is downward-closed (as `pb` is monotone), `m - 1 ∈ F` where `m = F.card`!
    have hdown : ∀ ℓ₁ ℓ₂ : Fin s, ℓ₁ ≤ ℓ₂ → ℓ₂ ∈ F → ℓ₁ ∈ F := by
      intro ℓ₁ ℓ₂ hle h2
      have h2' := (Finset.mem_filter.mp h2).2
      have hpb_le : (pb ℓ₁ : ℝ) ≤ (pb ℓ₂ : ℝ) := by exact_mod_cast hcompat.2.2.1 hle
      have hdiv := div_le_div_of_nonneg_right hpb_le (le_of_lt hlogD)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hm_le_s : F.card ≤ s := le_trans (Finset.card_filter_le _ _) (by simp)
    set ℓm : Fin s := ⟨F.card - 1, by omega⟩
    have hℓm_mem : ℓm ∈ F := by
      by_contra hnot
      -- Then every `ℓ ∈ F` has `ℓ < ℓm` (if `ℓm ≤ ℓ`, `hdown` gives `ℓm ∈ F`)!
      have hsub : F ⊆ Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < F.card - 1) := by
        intro ℓ hℓ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        exact hnot (hdown ℓm ℓ (show ℓm.1 ≤ ℓ.1 by dsimp [ℓm]; omega) hℓ)
      have hcard_lt : (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < F.card - 1)).card ≤ F.card - 1 := by
        calc (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < F.card - 1)).card
            ≤ (Finset.range (F.card - 1)).card := by
              refine Finset.card_le_card_of_injOn (fun (ℓ : Fin s) => ℓ.1) ?_ ?_
              · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
              · intro _ _ _ _ heq; exact Fin.ext heq
          _ = F.card - 1 := Finset.card_range _
      have := Finset.card_le_card hsub; omega
    have hgt : S.c j.succ < 1 - (pb ℓm : ℝ) / Real.log D := (Finset.mem_filter.mp hℓm_mem).2
    have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hcompat.2.1 ℓm))
    have hhi : 1 - (pb ℓm : ℝ) / Real.log D ≤ S.c (binStage S h D (pb ℓm)).castSucc := by
      have h1 := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hsp.2
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h1
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogD]; linarith
    have hbst_le : binStage S h D (pb ℓm) ≤ j := by
      by_contra hgt'; push Not at hgt'
      have hc_le : S.c (binStage S h D (pb ℓm)).castSucc ≤ S.c j.succ :=
        flag_c_antitone S (by show j.1 + 1 ≤ (binStage S h D (pb ℓm)).1; omega)
      linarith
    have hW_le : W ℓm.succ ≤ S.V j.succ :=
      le_trans (hcompat.2.2.2 ℓm) (flag_V_monotone S (Nat.succ_le_succ hbst_le))
    have hfr := Submodule.finrank_mono hW_le
    rw [C.finrank_eq hk ℓm.succ] at hfr
    unfold stagePivotCount stageDim
    change F.card ≤ Module.finrank ℚ (S.V j.succ) - 1
    dsimp [ℓm] at hfr
    omega

/-- Counting box of width `t + 2` around each stage ceiling `(1 - c_j) * log D`. -/
noncomputable def satBox {k r : ℕ} (S : FlagSystem k r) (D : ℝ) (t : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun j : Fin r =>
    Finset.Icc (Nat.floor ((1 - S.c j.castSucc) * Real.log D))
      (Nat.floor ((1 - S.c j.castSucc) * Real.log D) + t + 1))

lemma card_satBox_le {k r : ℕ} (S : FlagSystem k r) (D : ℝ) (t : ℕ) :
    (satBox S D t).card ≤ r * (t + 2) := by
  unfold satBox
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ j : Fin r, (Finset.Icc (Nat.floor ((1 - S.c j.castSucc) * Real.log D))
          (Nat.floor ((1 - S.c j.castSucc) * Real.log D) + t + 1)).card
      ≤ ∑ _j : Fin r, (t + 2) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Nat.card_Icc]; omega
    _ = r * (t + 2) := by simp

/-- **Repair §3 Main Moment Theorem**: Under `StrictEntropyCondition S`, for small `h, ε > 0`,
there exist `C₀ > 0` and `D₀ > 1` such that for all `D ≥ D₀`,
`∫ ω in goodEvent S h D, sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure ≤ C₀ * D^{-ε * topEnergy S}`. -/
theorem strict_entropy_moment_bound {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) (hS : StrictEntropyCondition S) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ U : Subflag S, IsProperSubflag U → topEnergy S + g ≤ flagEnergy S U)
    {h ε : ℝ} (hh : 0 < h) (hh_width : ∀ j : Fin r, h < S.width j)
    (hh_small : (r : ℝ) * h * (k : ℝ) ≤ g / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_small : (r : ℝ) * (2 ^ k : ℝ) * ε ≤ g / 4) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      (∫ ω in goodEvent S h D,
        sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure) ≤
        C₀ * D ^ (-ε * topEnergy S) := by
  set d := Module.finrank ℚ (S.V (Fin.last r)) - 1
  obtain ⟨K_pref, hKpref_eq, hKpref_pos⟩ : ∃ K_pref : ℝ,
      K_pref = (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
        Real.exp (4 * (d : ℝ) + 2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ)) ∧ 0 < K_pref :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨N_ch, hNch_eq⟩ : ∃ N_ch : ℕ,
      N_ch = ∑ s ∈ Finset.range (d + 1), (validChainsFinset S s).card := ⟨_, rfl⟩
  set α : ℝ := g * ε / 2
  have hα : 0 < α := by positivity
  obtain ⟨K_sat, hKsat_eq, hKsat_nn⟩ : ∃ K_sat : ℝ,
      K_sat = ((N_ch : ℝ) * (r : ℝ) ^ d) *
        ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α / (1 - Real.exp (-(α / 2)))) ∧ 0 ≤ K_sat :=
    ⟨_, rfl, by
      have hq1 : Real.exp (-(α / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have : 0 < 1 - Real.exp (-(α / 2)) := by linarith
      positivity⟩
  -- Scale thresholds `D₁, D₂, D₃`:
  have hch_pos : 0 < S.c (Fin.last r) + h := by linarith [S.hc_nonneg]
  obtain ⟨D₁, hD₁, hD₁_spec⟩ := exists_D_log_le_rpow hch_pos 0 8
  obtain ⟨D₂, hD₂, hD₂_spec⟩ := exists_D_log_le_rpow hch_pos 1 1
  obtain ⟨D₃, hD₃, hD₃_spec⟩ := exists_D_log_le_rpow hα d (N_ch : ℝ)
  refine ⟨K_pref * (1 + K_sat), by positivity, max (max D₁ D₂) D₃,
    lt_of_lt_of_le hD₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun D hD_ge => ?_⟩
  have hD₁_le : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD_ge
  have hD₂_le : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD_ge
  have hD₃_le : D₃ ≤ D := le_trans (le_max_right _ _) hD_ge
  have hD : 1 < D := lt_of_lt_of_le hD₁ hD₁_le
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h) := by
    have h1 := hD₁_spec D hD₁_le
    rw [pow_zero, mul_one] at h1; exact h1
  have hD_log : ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ D ^ (S.c (Fin.last r) + h) := by
    have hfl : ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ Real.log D + 2 := by
      push_cast; linarith [Nat.floor_le (le_of_lt hlogD)]
    have h2 := hD₂_spec D hD₂_le
    rw [pow_one, one_mul] at h2; linarith
  have hcm := complete_bin_moment_estimate (S := S) (h := h) (D := D) hk hD hh hD_big hD_log hε0 hε1
  refine le_trans hcm ?_
  rw [← hKpref_eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hKpref_pos)
  -- Split each inner sum into unsaturated and saturated pairs!
  let isSat (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)) : Prop :=
    ∀ j : Fin r, stagePivotCount S D p.2 j = stageDim S j
  have hsplit : ∀ s ∈ Finset.range (d + 1),
      ∑ p ∈ compatiblePairs S h D s, D ^ (-momentExponent S h D ε p.1 p.2) =
      (∑ p ∈ (compatiblePairs S h D s).filter (fun p => ¬isSat s p),
        D ^ (-momentExponent S h D ε p.1 p.2)) +
      (∑ p ∈ (compatiblePairs S h D s).filter (fun p => isSat s p),
        D ^ (-momentExponent S h D ε p.1 p.2)) := by
    intro s _
    rw [← Finset.sum_filter_add_sum_filter_not (compatiblePairs S h D s) (fun p => isSat s p), add_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_mul, one_mul]
  apply add_le_add
  · -- PART A: Unsaturated sum ≤ `D ^ (-ε * topEnergy S)`
    have hunsat_s : ∀ s ∈ Finset.range (d + 1),
        ∑ p ∈ (compatiblePairs S h D s).filter (fun p => ¬isSat s p),
          D ^ (-momentExponent S h D ε p.1 p.2) ≤
        ((validChainsFinset S s).card : ℝ) * (Real.log D + 2) ^ d *
          D ^ (-α) * D ^ (-ε * topEnergy S) := by
      intro s hs
      have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hterm : ∀ p ∈ (compatiblePairs S h D s).filter (fun p => ¬isSat s p),
          D ^ (-momentExponent S h D ε p.1 p.2) ≤
            D ^ (-α) * D ^ (-ε * topEnergy S) := by
        intro p hp
        have hp_c : isCompatibleChainBins S h D s p.1 p.2 :=
          ((mem_compatiblePairs_iff S h D).mp (Finset.mem_filter.mp hp).1)
        have hnot : ¬∀ j : Fin r, stagePivotCount S D p.2 j = stageDim S j :=
          (Finset.mem_filter.mp hp).2
        push Not at hnot
        rcases hnot with ⟨j₀, hj₀_ne⟩
        have hj₀_le := stagePivotCount_le_stageDim hk hD hh hp_c j₀
        have hj₀_lt : stagePivotCount S D p.2 j₀ < stageDim S j₀ :=
          lt_of_le_of_ne hj₀_le hj₀_ne
        have hexp := momentExponent_lower_unsaturated hk hS hgap hD hh hε0 hh_small hε_small
          hh_width hp_c ⟨j₀, hj₀_lt⟩
        rw [← Real.rpow_add hDpos]
        apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hD)
        dsimp [α]; linarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard_p : ((compatiblePairs S h D s).filter (fun p => ¬isSat s p)).card ≤
          (validChainsFinset S s).card * (Nat.floor (Real.log D) + 2) ^ s := by
        refine le_trans (Finset.card_filter_le _ _) ?_
        have hsub : compatiblePairs S h D s ⊆
            (validChainsFinset S s) ×ˢ Fintype.piFinset (fun _ : Fin s => allBins S h D) := by
          intro p hp
          have hc := (mem_compatiblePairs_iff S h D).mp hp
          exact Finset.mem_product.mpr ⟨hc.1, Fintype.mem_piFinset.mpr hc.2.1⟩
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_product, Fintype.card_piFinset]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_allBins_le S h D) s)
      have hcast : (((compatiblePairs S h D s).filter (fun p => ¬isSat s p)).card : ℝ) ≤
          ((validChainsFinset S s).card : ℝ) * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ^ s := by
        exact_mod_cast hcard_p
      have hfl : ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ Real.log D + 2 := by
        push_cast; linarith [Nat.floor_le (le_of_lt hlogD)]
      have hpow_sd : (Real.log D + 2) ^ s ≤ (Real.log D + 2) ^ d :=
        pow_le_pow_right₀ (by linarith) hs_le
      calc (((compatiblePairs S h D s).filter (fun p => ¬isSat s p)).card : ℝ)
          ≤ ((validChainsFinset S s).card : ℝ) * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ^ s := hcast
        _ ≤ ((validChainsFinset S s).card : ℝ) * (Real.log D + 2) ^ s := by
            gcongr
        _ ≤ ((validChainsFinset S s).card : ℝ) * (Real.log D + 2) ^ d := by
            gcongr
    refine le_trans (Finset.sum_le_sum hunsat_s) ?_
    simp_rw [← Finset.sum_mul]
    have hN_cast : (∑ s ∈ Finset.range (d + 1), ((validChainsFinset S s).card : ℝ)) = (N_ch : ℝ) := by
      rw [hNch_eq]; push_cast; rfl
    rw [hN_cast]
    have hD₃_bd := hD₃_spec D hD₃_le
    have hprod_le : (N_ch : ℝ) * (Real.log D + 2) ^ d * D ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (le_of_lt hDpos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hDpos α)]
      linarith
    calc (N_ch : ℝ) * (Real.log D + 2) ^ d * D ^ (-α) * D ^ (-ε * topEnergy S)
        ≤ 1 * D ^ (-ε * topEnergy S) := by gcongr
      _ = D ^ (-ε * topEnergy S) := one_mul _
  · -- PART B: Saturated sum ≤ `K_sat * D ^ (-ε * topEnergy S)`
    let M : ℕ := Nat.floor (Real.log D) + 1
    have hsat_s : ∀ s ∈ Finset.range (d + 1),
        ∑ p ∈ (compatiblePairs S h D s).filter (fun p => isSat s p),
          D ^ (-momentExponent S h D ε p.1 p.2) ≤
        ((validChainsFinset S s).card : ℝ) * (r : ℝ) ^ d *
          (∑ t ∈ Finset.range M, ((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ))) *
          D ^ (-ε * topEnergy S) := by
      intro s hs
      have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      set SatS := (compatiblePairs S h D s).filter (fun p => isSat s p)
      let tOf (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)) : ℕ :=
        Nat.floor (saturatedDelta S D p.2 * Real.log D)
      -- Every `p ∈ SatS` has `tOf p ∈ Finset.range M` and `p.2 ℓ ∈ satBox S D (tOf p)`!
      have htOf_lt : ∀ p ∈ SatS, tOf p ∈ Finset.range M := by
        intro p hp
        have hc := (mem_compatiblePairs_iff S h D).mp (Finset.mem_filter.mp hp).1
        have hΔ_le1 : saturatedDelta S D p.2 ≤ 1 := by
          unfold saturatedDelta
          rw [Finset.sup'_le_iff]
          intro j _
          have hc1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
          have hb0 : 0 ≤ pivotExponent D p.2 ⟨min (stageDim S j) (s + 1), by omega⟩ := by
            unfold pivotExponent
            split_ifs with h0 hle
            · norm_num
            · simp only at h0 hle
              set ℓ : Fin s := ⟨min (stageDim S j) (s + 1) - 1, by omega⟩
              have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hc.2.1 ℓ))
              have hlo : (p.2 ℓ : ℝ) ≤ Real.log D := by
                have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hsp.1
                rw [Real.log_rpow hDpos, Real.log_mul (ne_of_gt hDpos) (ne_of_gt (Real.exp_pos _)),
                  Real.log_exp] at h1
                have hc0 : 0 ≤ S.c (binStage S h D (p.2 ℓ)).succ :=
                  le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
                have hnn : 0 ≤ (S.c (binStage S h D (p.2 ℓ)).succ + h) * Real.log D := by positivity
                push_cast at h1; linarith
              have : (p.2 ℓ : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD).mpr hlo
              linarith
            · exact le_rfl
          linarith
        rw [Finset.mem_range]
        have hfl_le : Nat.floor (saturatedDelta S D p.2 * Real.log D) ≤ Nat.floor (Real.log D) :=
          Nat.floor_mono (by nlinarith)
        dsimp only [tOf, M]; omega
      -- Group `SatS` by `t = tOf p ∈ Finset.range M`!
      rw [← Finset.sum_fiberwise_of_maps_to htOf_lt]
      have hfiber : ∀ t ∈ Finset.range M,
          ∑ p ∈ SatS.filter (fun p => tOf p = t), D ^ (-momentExponent S h D ε p.1 p.2) ≤
          ((validChainsFinset S s).card : ℝ) * (r : ℝ) ^ d *
            (((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ))) * D ^ (-ε * topEnergy S) := by
        intro t _
        have hterm : ∀ p ∈ SatS.filter (fun p => tOf p = t),
            D ^ (-momentExponent S h D ε p.1 p.2) ≤
              Real.exp (-α * (t : ℝ)) * D ^ (-ε * topEnergy S) := by
          intro p hp
          have hp_sat := Finset.mem_filter.mp hp
          have hc := (mem_compatiblePairs_iff S h D).mp (Finset.mem_filter.mp hp_sat.1).1
          have hsat_p : ∀ j : Fin r, stagePivotCount S D p.2 j = stageDim S j :=
            (Finset.mem_filter.mp hp_sat.1).2
          have hε_half : (r : ℝ) * (2 ^ k : ℝ) * ε ≤ g / 2 := by linarith
          have hexp := momentExponent_lower_saturated hk hS hgap hD hh hε0 hε_half hc hsat_p
          have hΔ_ge_t : (t : ℝ) ≤ saturatedDelta S D p.2 * Real.log D := by
            rw [← hp_sat.2]
            have hΔ_nn : 0 ≤ saturatedDelta S D p.2 := by
              -- Use `momentExponent_lower_saturated`? Even easier: show `0 ≤ saturatedDelta` directly for `j = 0`!
              set j0 : Fin r := ⟨0, NeZero.pos r⟩
              have hd0_pos : 1 ≤ stageDim S j0 := by
                unfold stageDim
                have h1 := Submodule.finrank_lt_finrank_of_lt (S.hV_mono j0)
                have h0 : 1 ≤ Module.finrank ℚ (S.V j0.castSucc) := by
                  have := Submodule.finrank_mono (show diagSubspace k ≤ S.V j0.castSucc by
                    rw [← S.hV0]; exact flag_V_monotone S (Fin.zero_le _))
                  rwa [finrank_diagSubspace hk] at this
                omega
              have hd0_le : stageDim S j0 ≤ s := by
                rw [← hsat_p j0]; unfold stagePivotCount
                exact le_trans (Finset.card_filter_le _ _) (by simp)
              refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin r =>
                S.c j.castSucc - pivotExponent D p.2 ⟨min (stageDim S j) (s + 1), by omega⟩)
                (Finset.mem_univ j0))
              have hmin : min (stageDim S j0) (s + 1) = stageDim S j0 := Nat.min_eq_left (by omega)
              have hEq : (⟨min (stageDim S j0) (s + 1), by omega⟩ : Fin (s + 2)) =
                  ⟨stageDim S j0, by omega⟩ := by ext; exact hmin
              rw [hEq]
              set ℓ0 : Fin s := ⟨stageDim S j0 - 1, by omega⟩
              have hb_eq : pivotExponent D p.2 ⟨stageDim S j0, by omega⟩ =
                  1 - (p.2 ℓ0 : ℝ) / Real.log D := by
                unfold pivotExponent; simp [show stageDim S j0 ≠ 0 by omega, hd0_le, ℓ0]
              rw [hb_eq]
              have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hc.2.1 ℓ0))
              have hhi : 1 - (p.2 ℓ0 : ℝ) / Real.log D ≤ S.c (binStage S h D (p.2 ℓ0)).castSucc := by
                have h1 := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hsp.2
                rw [Real.log_rpow hDpos, Real.log_mul (ne_of_gt hDpos) (ne_of_gt (Real.exp_pos _)),
                  Real.log_exp] at h1
                rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogD]; linarith
              have hc_le : S.c (binStage S h D (p.2 ℓ0)).castSucc ≤ S.c j0.castSucc :=
                flag_c_antitone S (by show j0.1 ≤ (binStage S h D (p.2 ℓ0)).1; dsimp [j0]; omega)
              linarith
            exact Nat.floor_le (mul_nonneg hΔ_nn (le_of_lt hlogD))
          rw [Real.rpow_def_of_pos hDpos, Real.rpow_def_of_pos hDpos, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : (ε * topEnergy S + α * saturatedDelta S D p.2) * Real.log D ≤
              momentExponent S h D ε p.1 p.2 * Real.log D :=
            mul_le_mul_of_nonneg_right hexp (le_of_lt hlogD)
          have h2 : α * (t : ℝ) ≤ α * (saturatedDelta S D p.2 * Real.log D) :=
            mul_le_mul_of_nonneg_left hΔ_ge_t (le_of_lt hα)
          linarith
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        -- Count fiber `(SatS.filter (fun p => tOf p = t)).card ≤ (validChainsFinset S s).card * (r * (t + 2))^s`!
        have hsub_fib : SatS.filter (fun p => tOf p = t) ⊆
            (validChainsFinset S s) ×ˢ Fintype.piFinset (fun _ : Fin s => satBox S D t) := by
          intro p hp
          have hp_sat := Finset.mem_filter.mp hp
          have hc := (mem_compatiblePairs_iff S h D).mp (Finset.mem_filter.mp hp_sat.1).1
          have hsat_p : ∀ j : Fin r, stagePivotCount S D p.2 j = stageDim S j :=
            (Finset.mem_filter.mp hp_sat.1).2
          refine Finset.mem_product.mpr ⟨hc.1, Fintype.mem_piFinset.mpr (fun ℓ => ?_)⟩
          set j := binStage S h D (p.2 ℓ)
          have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hc.2.1 ℓ))
          have hlo_ℓ : S.c j.succ + h < 1 - (p.2 ℓ : ℝ) / Real.log D := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hsp.1
            rw [Real.log_rpow hDpos, Real.log_mul (ne_of_gt hDpos) (ne_of_gt (Real.exp_pos _)),
              Real.log_exp] at h1
            push_cast at h1
            rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hlogD]; linarith
          have hhi_ℓ : 1 - (p.2 ℓ : ℝ) / Real.log D ≤ S.c j.castSucc := by
            have h1 := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hsp.2
            rw [Real.log_rpow hDpos, Real.log_mul (ne_of_gt hDpos) (ne_of_gt (Real.exp_pos _)),
              Real.log_exp] at h1
            rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogD]; linarith
          -- Since `ℓ ∈ F j` and `F j` is downward-closed of size `stageDim S j`, `ℓ.1 < stageDim S j`!
          have hd_le_s : stageDim S j ≤ s := by
            rw [← hsat_p j]; unfold stagePivotCount
            exact le_trans (Finset.card_filter_le _ _) (by simp)
          have hℓ_lt : ℓ.1 < stageDim S j := by
            set F := Finset.univ.filter (fun ℓ' : Fin s => S.c j.succ < 1 - (p.2 ℓ' : ℝ) / Real.log D)
            have hℓ_in : ℓ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have hsub_le : Finset.univ.filter (fun m : Fin s => m.1 ≤ ℓ.1) ⊆ F := by
              intro m hm
              have hpb_le : (p.2 m : ℝ) ≤ (p.2 ℓ : ℝ) := by
                exact_mod_cast hc.2.2.1 (Finset.mem_filter.mp hm).2
              have hdiv := div_le_div_of_nonneg_right hpb_le (le_of_lt hlogD)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have hcard_le : (Finset.univ.filter (fun m : Fin s => m.1 ≤ ℓ.1)).card = ℓ.1 + 1 := by
              trans (Finset.range (ℓ.1 + 1)).card
              · refine Finset.card_bij (fun (m : Fin s) _ => m.1) ?_ ?_ ?_
                · intro m hm; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2)
                · intro _ _ _ _ heq; exact Fin.ext heq
                · intro n hn
                  have hn' : n ≤ ℓ.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
                  exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
              · exact Finset.card_range _
            have hcle := Finset.card_le_card hsub_le
            have hcard_F : F.card = stageDim S j := hsat_p j
            omega
          -- Hence `pb ℓ ≤ pb ⟨stageDim S j - 1, _⟩`, so `S.c j.castSucc - (1 - pb ℓ / log D) ≤ saturatedDelta`!
          set ℓj : Fin s := ⟨stageDim S j - 1, by omega⟩
          have hpb_le_j : p.2 ℓ ≤ p.2 ℓj := hc.2.2.1 (show ℓ.1 ≤ ℓj.1 by dsimp [ℓj]; omega)
          have hb_j_eq : pivotExponent D p.2 ⟨min (stageDim S j) (s + 1), by omega⟩ =
              1 - (p.2 ℓj : ℝ) / Real.log D := by
            have hmin : min (stageDim S j) (s + 1) = stageDim S j := Nat.min_eq_left (by omega)
            have hEq : (⟨min (stageDim S j) (s + 1), by omega⟩ : Fin (s + 2)) =
                ⟨stageDim S j, by omega⟩ := by ext; exact hmin
            rw [hEq]; unfold pivotExponent
            simp [show stageDim S j ≠ 0 by omega, hd_le_s, ℓj]
          have hdiff_le_Δ : S.c j.castSucc - (1 - (p.2 ℓ : ℝ) / Real.log D) ≤ saturatedDelta S D p.2 := by
            have h1 : S.c j.castSucc - (1 - (p.2 ℓj : ℝ) / Real.log D) ≤ saturatedDelta S D p.2 := by
              rw [← hb_j_eq]
              exact Finset.le_sup' (f := fun j' : Fin r =>
                S.c j'.castSucc - pivotExponent D p.2 ⟨min (stageDim S j') (s + 1), by omega⟩)
                (Finset.mem_univ j)
            have h2 : (p.2 ℓ : ℝ) / Real.log D ≤ (p.2 ℓj : ℝ) / Real.log D :=
              div_le_div_of_nonneg_right (by exact_mod_cast hpb_le_j) (le_of_lt hlogD)
            linarith
          have hΔ_lt : saturatedDelta S D p.2 * Real.log D < (t : ℝ) + 1 := by
            rw [← hp_sat.2]; exact Nat.lt_floor_add_one _
          have hpb_ge : (1 - S.c j.castSucc) * Real.log D ≤ (p.2 ℓ : ℝ) := by
            have h1 : 1 - S.c j.castSucc ≤ (p.2 ℓ : ℝ) / Real.log D := by linarith
            exact (le_div_iff₀ hlogD).mp h1
          have hpb_lt : (p.2 ℓ : ℝ) < (1 - S.c j.castSucc) * Real.log D + ((t : ℝ) + 1) := by
            have h1 := mul_le_mul_of_nonneg_right hdiff_le_Δ (le_of_lt hlogD)
            have h2 : (S.c j.castSucc - (1 - (p.2 ℓ : ℝ) / Real.log D)) * Real.log D =
                (p.2 ℓ : ℝ) - (1 - S.c j.castSucc) * Real.log D := by
              field_simp [ne_of_gt hlogD]; ring
            linarith
          have hc1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
          have ha_le : (Nat.floor ((1 - S.c j.castSucc) * Real.log D) : ℝ) ≤ (p.2 ℓ : ℝ) :=
            le_trans (Nat.floor_le (mul_nonneg (by linarith) (le_of_lt hlogD))) hpb_ge
          have ha_lt : (p.2 ℓ : ℝ) < ((Nat.floor ((1 - S.c j.castSucc) * Real.log D) + t + 2 : ℕ) : ℝ) := by
            have hfl := Nat.lt_floor_add_one ((1 - S.c j.castSucc) * Real.log D)
            push_cast; linarith
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · exact_mod_cast ha_le
          · have : p.2 ℓ < Nat.floor ((1 - S.c j.castSucc) * Real.log D) + t + 2 := by exact_mod_cast ha_lt
            omega
        have hcard_fib : (SatS.filter (fun p => tOf p = t)).card ≤
            (validChainsFinset S s).card * (r * (t + 2)) ^ s := by
          refine le_trans (Finset.card_le_card hsub_fib) ?_
          rw [Finset.card_product, Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_satBox_le S D t) s)
        have hcard_d : (r * (t + 2)) ^ s ≤ (r * (t + 2)) ^ d := by
          have hr1 : 1 ≤ r * (t + 2) := by
            have := NeZero.pos r; nlinarith
          exact Nat.pow_le_pow_right hr1 hs_le
        have hcast : ((SatS.filter (fun p => tOf p = t)).card : ℝ) ≤
            ((validChainsFinset S s).card : ℝ) * (r : ℝ) ^ d * ((t + 2 : ℕ) : ℝ) ^ d := by
          have hnat := le_trans hcard_fib (Nat.mul_le_mul_left _ hcard_d)
          have hreal : ((SatS.filter (fun p => tOf p = t)).card : ℝ) ≤
              ((validChainsFinset S s).card : ℝ) * (((r * (t + 2)) ^ d : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hreal ⊢
          rw [mul_pow] at hreal
          linarith
        calc ((SatS.filter (fun p => tOf p = t)).card : ℝ) *
              (Real.exp (-α * (t : ℝ)) * D ^ (-ε * topEnergy S))
            ≤ (((validChainsFinset S s).card : ℝ) * (r : ℝ) ^ d * ((t + 2 : ℕ) : ℝ) ^ d) *
              (Real.exp (-α * (t : ℝ)) * D ^ (-ε * topEnergy S)) := by gcongr
          _ = ((validChainsFinset S s).card : ℝ) * (r : ℝ) ^ d *
              (((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ))) * D ^ (-ε * topEnergy S) := by ring
      refine le_trans (Finset.sum_le_sum hfiber) ?_
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact le_rfl
    refine le_trans (Finset.sum_le_sum hsat_s) ?_
    simp_rw [← Finset.sum_mul]
    have hN_cast : (∑ s ∈ Finset.range (d + 1), ((validChainsFinset S s).card : ℝ)) = (N_ch : ℝ) := by
      rw [hNch_eq]; push_cast; rfl
    rw [hN_cast]
    have hgeom := geom_poly_exp_sum_le hα d M
    calc (N_ch : ℝ) * (r : ℝ) ^ d *
          (∑ t ∈ Finset.range M, ((t + 2 : ℕ) : ℝ) ^ d * Real.exp (-α * (t : ℝ))) *
          D ^ (-ε * topEnergy S)
        ≤ (N_ch : ℝ) * (r : ℝ) ^ d *
          ((2 / α) ^ d * (d.factorial : ℝ) * Real.exp α / (1 - Real.exp (-(α / 2)))) *
          D ^ (-ε * topEnergy S) := by gcongr
      _ = K_sat * D ^ (-ε * topEnergy S) := by rw [hKsat_eq]

/-! ## Nondegenerate words and decay of degenerate mass -/

/-- A label assignment `θ : A → (Fin k → Bool)` is nondegenerate if its `k` coordinates
are pairwise distinct functions on `A`. -/
def IsNondegenerateWord {k : ℕ} (A : Finset ℕ) (θ : A → (Fin k → Bool)) : Prop :=
  ∀ x y : Fin k, x ≠ y → ∃ a : A, θ a x ≠ θ a y

/-- Total weight of degenerate words on `A`. -/
noncomputable def degenWordMass {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) : ℝ :=
  ∑ θ : A → (Fin k → Bool), if IsNondegenerateWord A θ then 0 else wordWeight S stageFn A θ

lemma degenWordMass_nonneg {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r) (A : Finset ℕ) :
    0 ≤ degenWordMass S stageFn A := by
  apply Finset.sum_nonneg; intro θ _
  split_ifs
  · exact le_rfl
  · exact wordWeight_nonneg S stageFn A θ

/-- Every pair `x ≠ y` in `Fin k` is separated by some Boolean vector in `S.V (Fin.last r)`. -/
lemma exists_sep_boolPoint {k r : ℕ} (S : FlagSystem k r) {x y : Fin k} (hxy : x ≠ y) :
    ∃ b : Fin k → Bool, boolToRat b ∈ S.V (Fin.last r) ∧ b x ≠ b y := by
  by_contra hall
  push Not at hall
  let H : Submodule ℚ (Fin k → ℚ) :=
    { carrier := {v | v x = v y}
      add_mem' := fun {u v} hu hv => by change u x + v x = u y + v y; rw [hu, hv]
      zero_mem' := rfl
      smul_mem' := fun c {v} hv => by change c * v x = c * v y; rw [hv] }
  have hle : S.V (Fin.last r) ≤ H := by
    rw [S.hV_bool (Fin.last r), Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hEq : b x = b y := hall b (mem_boolPoints.mp hb)
    show boolToRat b x = boolToRat b y
    simp [boolToRat, hEq]
  obtain ⟨v, hvV, hvne⟩ := S.hV_sep x y hxy
  exact hvne (hle hvV)

/-- Number of bins in `stageBins S h D j` is at least `(S.width j - h) * log D - 2`. -/
lemma stageBins_card_ge {k r : ℕ} (S : FlagSystem k r) {h D : ℝ}
    (hD : 1 < D) (hh : 0 < h) (j : Fin r) :
    (S.width j - h) * Real.log D - 2 ≤ ((stageBins S h D j).card : ℝ) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hDpos : 0 < D := by linarith
  let L : ℝ := (1 - S.c j.castSucc) * Real.log D
  let U : ℝ := (1 - (S.c j.succ + h)) * Real.log D - 1
  have hL_nn : 0 ≤ L := by
    have hc1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    exact mul_nonneg (by linarith) (le_of_lt hlogD)
  by_cases hLU : U < L
  · -- Then `(S.width j - h) * log D - 1 = U - L < 0`, so LHS < -1 ≤ 0 ≤ card!
    have hUL : U - L = (S.width j - h) * Real.log D - 1 := by
      dsimp [U, L, FlagSystem.width]; ring
    linarith [Nat.cast_nonneg (α := ℝ) (stageBins S h D j).card]
  · push Not at hLU
    let a : ℕ := Nat.ceil L
    let b : ℕ := Nat.floor U
    have hsub : Finset.Icc a b ⊆ stageBins S h D j := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hqa, hqb⟩
      have hqL : L ≤ (q : ℝ) := le_trans (Nat.le_ceil L) (by exact_mod_cast hqa)
      have hqU : (q : ℝ) ≤ U := le_trans (by exact_mod_cast hqb) (Nat.floor_le (le_trans hL_nn hLU))
      rw [mem_stageBins_iff hD (le_of_lt hh)]
      constructor
      · rw [Real.rpow_def_of_pos hDpos, show D * Real.exp (-((q + 1 : ℕ) : ℝ)) =
            Real.exp (Real.log D - ((q + 1 : ℕ) : ℝ)) by
          rw [Real.exp_sub, Real.exp_log hDpos, div_eq_mul_inv, ← Real.exp_neg]]
        apply Real.exp_le_exp.mpr
        dsimp [U] at hqU; push_cast; linarith
      · rw [Real.rpow_def_of_pos hDpos, show D * Real.exp (-(q : ℝ)) =
            Real.exp (Real.log D - (q : ℝ)) by
          rw [Real.exp_sub, Real.exp_log hDpos, div_eq_mul_inv, ← Real.exp_neg]]
        apply Real.exp_le_exp.mpr
        dsimp [L] at hqL; linarith
    have hcard_ge := Finset.card_le_card hsub
    have hIcc : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
    have ha_lt : (a : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nn
    have hb_gt : U - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one U]
    have hUL : U - L = (S.width j - h) * Real.log D - 1 := by
      dsimp [U, L, FlagSystem.width]; ring
    by_cases hab : a ≤ b + 1
    · have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub hab]; push_cast; ring
      have hcard_r : ((b + 1 - a : ℕ) : ℝ) ≤ ((stageBins S h D j).card : ℝ) := by
        rw [← hIcc]; exact_mod_cast hcard_ge
      linarith
    · have : (b : ℝ) + 1 < (a : ℝ) := by exact_mod_cast (show b + 1 < a by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (stageBins S h D j).card]

/-- For a full-support flag system, the expected degenerate word mass decays polynomially in `D`. -/
theorem degenWordMass_integral_le {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hfull : ∀ j : Fin r, ∀ b : Fin k → Bool, boolToRat b ∈ S.V j.succ → 0 < S.μ j b)
    {h : ℝ} (hh : 0 < h) (hh_width : ∀ j : Fin r, h < S.width j) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C_deg : ℝ, 0 ≤ C_deg ∧ ∀ D : ℝ, 1 < D →
      8 ≤ D ^ (S.c (Fin.last r) + h) →
      (∫ ω, degenWordMass S (elemStage S h D) (retainedSet S h D ω) ∂fgkMeasure) ≤
        C_deg * D ^ (-γ) := by
  let jLast : Fin r := ⟨r - 1, by have := NeZero.pos r; omega⟩
  have hjLast_succ : jLast.succ = Fin.last r := by
    ext; simp [jLast]; have := NeZero.pos r; omega
  -- For each distinct pair `(x, y)`, pick a separating Boolean point `b_xy` with positive probability!
  have hsep : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      ∃ b : Fin k → Bool, b p.1 ≠ b p.2 ∧ 0 < S.μ jLast b := by
    intro p hne
    obtain ⟨b, hbV, hbne⟩ := exists_sep_boolPoint S hne
    rw [← hjLast_succ] at hbV
    exact ⟨b, hbne, hfull jLast b hbV⟩
  let offDiag : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  by_cases hoff : offDiag.Nonempty
  · choose bSep hbSep_ne hbSep_pos using hsep
    have hpMin_ex : ∃ pMin : ℝ,
        0 < pMin ∧ pMin ≤ 1 ∧ ∀ (p : Fin k × Fin k) (hp : p.1 ≠ p.2), pMin ≤ S.μ jLast (bSep p hp) := by
      refine ⟨offDiag.inf' hoff (fun p => if hp : p.1 ≠ p.2 then S.μ jLast (bSep p hp) else 1), ?_, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [dif_pos hne]; exact hbSep_pos p hne
      · rcases hoff with ⟨p0, hp0⟩
        have hne : p0.1 ≠ p0.2 := (Finset.mem_filter.mp hp0).2
        have hle := Finset.inf'_le (f := fun p : Fin k × Fin k =>
          if hp : p.1 ≠ p.2 then S.μ jLast (bSep p hp) else 1) hp0
        rw [dif_pos hne] at hle
        have h1 : S.μ jLast (bSep p0 hne) ≤ 1 := by
          rw [← S.hμ_sum jLast]
          exact Finset.single_le_sum (fun b _ => S.hμ_nonneg jLast b) (Finset.mem_univ _)
        exact le_trans hle h1
      · intro p hne
        have hp : p ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hle := Finset.inf'_le (f := fun p' : Fin k × Fin k =>
          if hp' : p'.1 ≠ p'.2 then S.μ jLast (bSep p' hp') else 1) hp
        rwa [dif_pos hne] at hle
    rcases hpMin_ex with ⟨pMin, hpMin_pos, hpMin_le1, hpMin_le⟩
    let γ : ℝ := (3 / 4) * pMin * (S.width jLast - h)
    have hγ : 0 < γ := by
      have := hh_width jLast; positivity
    refine ⟨γ, hγ, (offDiag.card : ℝ) * Real.exp (3 / 2 * pMin), by positivity, fun D hD hD_big => ?_⟩
    have hDpos : 0 < D := by linarith
    -- Pointwise bound: `degenWordMass ≤ |offDiag| * (1 - pMin)^{binCount qSet ω}`!
    let qSet : Finset ℕ := (stageBins S h D jLast).biUnion (logBin D)
    let prodFn (ω : ℕ → Bool) : ℝ := (1 - pMin) ^ binCount qSet ω
    have hpt : ∀ ω : ℕ → Bool,
        degenWordMass S (elemStage S h D) (retainedSet S h D ω) ≤
          (offDiag.card : ℝ) * prodFn ω := by
      intro ω
      set A := retainedSet S h D ω
      -- First bound `degenWordMass ≤ ∑_{p ∈ offDiag} ∑_{θ : ∀ a, θ a p.1 = θ a p.2} wordWeight θ`!
      have h1 : degenWordMass S (elemStage S h D) A ≤
          ∑ p ∈ offDiag, ∑ θ : A → (Fin k → Bool),
            if (∀ a : A, θ a p.1 = θ a p.2) then wordWeight S (elemStage S h D) A θ else 0 := by
        unfold degenWordMass
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun θ _ => ?_)
        by_cases hnd : IsNondegenerateWord A θ
        · rw [if_pos hnd]
          exact Finset.sum_nonneg (fun p _ => by split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl])
        · rw [if_neg hnd]
          unfold IsNondegenerateWord at hnd; push Not at hnd
          rcases hnd with ⟨x, y, hxy, heq⟩
          have hp_mem : (x, y) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          have hge := Finset.single_le_sum
            (f := fun p : Fin k × Fin k =>
              if (∀ a : A, θ a p.1 = θ a p.2) then wordWeight S (elemStage S h D) A θ else 0)
            (fun p _ => by split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl]) hp_mem
          dsimp only at hge
          rwa [if_pos heq] at hge
      refine le_trans h1 ?_
      have hpair : ∀ p ∈ offDiag,
          (∑ θ : A → (Fin k → Bool),
            if (∀ a : A, θ a p.1 = θ a p.2) then wordWeight S (elemStage S h D) A θ else 0) ≤
          prodFn ω := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hfac : (∑ θ : A → (Fin k → Bool),
            if (∀ a : A, θ a p.1 = θ a p.2) then wordWeight S (elemStage S h D) A θ else 0) =
            ∏ a : A, (∑ b : Fin k → Bool, if b p.1 = b p.2 then S.μ (elemStage S h D a.1) b else 0) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl (fun θ _ => ?_)
          by_cases hall : ∀ a : A, θ a p.1 = θ a p.2
          · rw [if_pos hall]; unfold wordWeight
            exact (Finset.prod_congr rfl (fun a _ => if_pos (hall a))).symm
          · rw [if_neg hall]; push Not at hall
            rcases hall with ⟨a0, ha0⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ a0) (if_neg ha0)).symm
        rw [hfac]
        -- Split product over `A` into elements in `qSet` (factor ≤ 1 - pMin) and others (factor ≤ 1)!
        have hfactor_le : ∀ a : A,
            (∑ b : Fin k → Bool, if b p.1 = b p.2 then S.μ (elemStage S h D a.1) b else 0) ≤
              if a.1 ∈ qSet then 1 - pMin else 1 := by
          intro a
          by_cases haq : a.1 ∈ qSet
          · rw [if_pos haq]
            rcases Finset.mem_biUnion.mp haq with ⟨q, hq, ha_log⟩
            have hst : elemStage S h D a.1 = jLast := by
              have hq_all : q ∈ allBins S h D := mem_allBins_iff.mpr ⟨jLast, hq⟩
              rw [elemStage_eq_binStage hD hq_all ha_log, binStage_eq_of_mem hD hh hq]
            rw [hst]
            have h1_eq : (1 : ℝ) = ∑ b : Fin k → Bool, S.μ jLast b := (S.hμ_sum jLast).symm
            have hle_b : pMin ≤ S.μ jLast (bSep p hne) := hpMin_le p hne
            have hdiff : (∑ b : Fin k → Bool, if b p.1 = b p.2 then S.μ jLast b else 0) +
                S.μ jLast (bSep p hne) ≤ ∑ b : Fin k → Bool, S.μ jLast b := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (bSep p hne)),
                ← Finset.sum_erase_add _ _ (Finset.mem_univ (bSep p hne))]
              rw [if_neg (hbSep_ne p hne), add_zero]
              gcongr with b _
              split_ifs
              · exact le_rfl
              · exact S.hμ_nonneg jLast b
            linarith
          · rw [if_neg haq, ← S.hμ_sum (elemStage S h D a.1)]
            refine Finset.sum_le_sum (fun b _ => ?_)
            split_ifs
            · exact le_rfl
            · exact S.hμ_nonneg _ b
        have hnn_f : ∀ a : A,
            0 ≤ ∑ b : Fin k → Bool, if b p.1 = b p.2 then S.μ (elemStage S h D a.1) b else 0 :=
          fun a => Finset.sum_nonneg (fun b _ => by split_ifs <;> [exact S.hμ_nonneg _ b; exact le_rfl])
        have hprod1 : (∏ a : A, ∑ b : Fin k → Bool, if b p.1 = b p.2 then S.μ (elemStage S h D a.1) b else 0) ≤
            ∏ a : A, (if a.1 ∈ qSet then 1 - pMin else 1) :=
          Finset.prod_le_prod (fun a _ => hnn_f a) (fun a _ => hfactor_le a)
        refine le_trans hprod1 ?_
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hcard_eq : (Finset.univ.filter (fun a : A => a.1 ∈ qSet)).card = binCount qSet ω := by
          unfold binCount
          refine Finset.card_bij (fun (a : A) _ => a.1) ?_ ?_ ?_
          · intro a ha
            have haA := Finset.mem_filter.mp a.2
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, haA.2⟩
          · intro _ _ _ _ heq; exact Subtype.ext heq
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hx_dom : x ∈ retainedDomain S h D := by
              rcases Finset.mem_biUnion.mp hx'.1 with ⟨q, hq, hxq⟩
              exact Finset.mem_biUnion.mpr ⟨q, mem_allBins_iff.mpr ⟨jLast, hq⟩, hxq⟩
            exact ⟨⟨x, Finset.mem_filter.mpr ⟨hx_dom, hx'.2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1⟩, rfl⟩
        dsimp only [prodFn]; rw [hcard_eq]
      calc ∑ p ∈ offDiag, ∑ θ : A → (Fin k → Bool),
              (if (∀ a : A, θ a p.1 = θ a p.2) then wordWeight S (elemStage S h D) A θ else 0)
          ≤ ∑ _p ∈ offDiag, prodFn ω := Finset.sum_le_sum hpair
        _ = (offDiag.card : ℝ) * prodFn ω := by simp
    -- Now integrate both sides!
    have hint_deg : Integrable (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) fgkMeasure := by
      have hm : Measurable (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) := by
        let G : (retainedDomain S h D → Bool) → ℝ :=
          fun f => degenWordMass S (elemStage S h D)
            ((retainedDomain S h D).filter (fun a => if ha : a ∈ retainedDomain S h D then f ⟨a, ha⟩ else false))
        have hEq : (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) =
            G ∘ (fun ω (x : retainedDomain S h D) => ω x.1) := by
          ext ω; simp only [Function.comp_apply, G, retainedSet]
          congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, hω⟩; exact ⟨ha, by simp [ha, hω]⟩
          · rintro ⟨ha, hω⟩; simp [ha] at hω; exact ⟨ha, hω⟩
        rw [hEq]
        exact (measurable_of_finite G).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      have hbdd : ∀ ω, ‖degenWordMass S (elemStage S h D) (retainedSet S h D ω)‖ ≤ 1 := by
        intro ω
        rw [Real.norm_of_nonneg (degenWordMass_nonneg _ _ _)]
        calc degenWordMass S (elemStage S h D) (retainedSet S h D ω)
            ≤ ∑ θ : (retainedSet S h D ω) → (Fin k → Bool),
                wordWeight S (elemStage S h D) (retainedSet S h D ω) θ := by
              refine Finset.sum_le_sum (fun θ _ => ?_)
              split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl]
          _ = 1 := sum_wordWeight_eq_one _ _ _
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbdd)
    have hint_prod : Integrable (fun ω => (offDiag.card : ℝ) * prodFn ω) fgkMeasure := by
      have hm : Measurable (fun ω => (offDiag.card : ℝ) * prodFn ω) := by
        refine measurable_const.mul ?_
        have hEq : prodFn =
            (fun f : qSet → Bool =>
              (1 - pMin) ^ (Finset.univ.filter (fun x : qSet => f x)).card) ∘
            (fun ω (x : qSet) => ω x.1) := by
          ext ω; simp only [Function.comp_apply, prodFn, binCount]; congr 1
          refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
          · intro a ha; simp [(Finset.mem_filter.mp ha).2]
          · intro _ _ _ _ heq; exact congrArg Subtype.val heq
          · intro x hx; exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
        rw [hEq]
        exact (measurable_of_finite _).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      have hbdd : ∀ ω, ‖(offDiag.card : ℝ) * prodFn ω‖ ≤ (offDiag.card : ℝ) := by
        intro ω
        have hnn : 0 ≤ prodFn ω := pow_nonneg (by linarith) _
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn)]
        have hle1 : prodFn ω ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) offDiag.card]
      exact Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbdd)
    refine le_trans (integral_mono hint_deg hint_prod hpt) ?_
    rw [integral_const_mul]
    have ha1_qSet : ∀ a ∈ qSet, 1 ≤ a := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨q, hq, haq⟩
      have hqsp := (mem_stageBins_iff hD (le_of_lt hh)).mp hq
      have hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := by
        rw [← hjLast_succ] at hD_big; exact le_trans hD_big hqsp.1
      exact le_trans (by norm_num) ((logBin_bounds hlo).2.1 a haq)
    have hint_le : ∫ ω, prodFn ω ∂fgkMeasure ≤
        Real.exp (-pMin * ∑ a ∈ qSet, (a : ℝ)⁻¹) := by
      have h1 := fgk_integral_pow_binCount_le_exp ha1_qSet (by linarith : 0 ≤ 1 - pMin) (by linarith : 1 - pMin ≤ 1)
      have hrew : -(1 - (1 - pMin)) = -pMin := by ring
      rwa [hrew] at h1
    have hdisj_bins : (stageBins S h D jLast : Set ℕ).PairwiseDisjoint (logBin D) :=
      fun q₁ _ q₂ _ hne => logBin_disjoint (le_of_lt hDpos) hne
    have hharm_qSet : (3 / 4 : ℝ) * ((stageBins S h D jLast).card : ℝ) ≤ ∑ a ∈ qSet, (a : ℝ)⁻¹ := by
      dsimp only [qSet]
      rw [Finset.sum_biUnion hdisj_bins]
      calc (3 / 4 : ℝ) * ((stageBins S h D jLast).card : ℝ)
          = ∑ _q ∈ stageBins S h D jLast, (3 / 4 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ q ∈ stageBins S h D jLast, ∑ a ∈ logBin D q, (a : ℝ)⁻¹ := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            have hqsp := (mem_stageBins_iff hD (le_of_lt hh)).mp hq
            have hlo : 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := by
              rw [← hjLast_succ] at hD_big; exact le_trans hD_big hqsp.1
            have hg := logBin_harmonic_ge hlo
            have hdiv : 2 / (D * Real.exp (-((q + 1 : ℕ) : ℝ))) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            linarith
    have hcard_ge := stageBins_card_ge S hD hh jLast
    have hexp_le : ∫ ω, prodFn ω ∂fgkMeasure ≤ Real.exp (3 / 2 * pMin) * D ^ (-γ) := by
      refine le_trans hint_le ?_
      rw [Real.rpow_def_of_pos hDpos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [γ]; nlinarith
    calc (offDiag.card : ℝ) * (∫ ω, prodFn ω ∂fgkMeasure)
        ≤ (offDiag.card : ℝ) * (Real.exp (3 / 2 * pMin) * D ^ (-γ)) := by gcongr
      _ = (offDiag.card : ℝ) * Real.exp (3 / 2 * pMin) * D ^ (-γ) := by ring
  · -- Degenerate case `k ≤ 1`: `offDiag = ∅`, so EVERY word is nondegenerate and `degenWordMass = 0`!
    refine ⟨1, by norm_num, 0, le_rfl, fun D _ _ => ?_⟩
    have hzero : ∀ ω, degenWordMass S (elemStage S h D) (retainedSet S h D ω) = 0 := by
      intro ω; unfold degenWordMass
      refine Finset.sum_eq_zero (fun θ _ => ?_)
      rw [if_pos]; intro x y hxy
      exact absurd ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩ hoff
    simp [hzero]

/-! ## Distinct nondegenerate sum classes via Markov + convex Jensen -/

/-- The finset of distinct sum classes modulo `⟨1⟩` achieved by nondegenerate positive-weight words. -/
noncomputable def nondegSumClasses {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) : Finset ((Fin k → ℚ) ⧸ diagSubspace k) :=
  (Finset.univ.filter (fun θ : A → (Fin k → Bool) =>
    IsNondegenerateWord A θ ∧ 0 < wordWeight S stageFn A θ)).image (wordClass A)

/-- Deterministic convex Jensen lower bound: if `degenWordMass ≤ 1/2` and `sumMoment ≤ M`,
then `|nondegSumClasses| ≥ ((1/2)^{1+ε} / M)^{1/ε}`. -/
lemma card_nondegSumClasses_ge_of_bounds {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) {ε M : ℝ} (hε0 : 0 < ε) (hM : 0 < M)
    (hdeg : degenWordMass S stageFn A ≤ 1 / 2)
    (hmom : sumMoment S stageFn A ε ≤ M) :
    ((1 / 2 : ℝ) ^ (1 + ε) / M) ^ (1 / ε) ≤ ((nondegSumClasses S stageFn A).card : ℝ) := by
  set K := nondegSumClasses S stageFn A
  let ndPMF (x : (Fin k → ℚ) ⧸ diagSubspace k) : ℝ :=
    ∑ θ ∈ Finset.univ.filter (fun θ : A → (Fin k → Bool) =>
      IsNondegenerateWord A θ ∧ 0 < wordWeight S stageFn A θ),
      if wordClass A θ = x then wordWeight S stageFn A θ else 0
  have hnd_nn : ∀ x, 0 ≤ ndPMF x := fun x =>
    Finset.sum_nonneg (fun θ _ => by split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl])
  have hnd_le_pmf : ∀ x, ndPMF x ≤ sumClassPMF S stageFn A x := by
    intro x; unfold ndPMF sumClassPMF
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun θ _ _ => ?_)
    split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl]
  -- Total nondegenerate weight `∑ x ∈ K, ndPMF x = 1 - degenWordMass ≥ 1/2`!
  have hnd_sum : ∑ x ∈ K, ndPMF x = 1 - degenWordMass S stageFn A := by
    unfold ndPMF
    rw [Finset.sum_comm]
    have hinner : ∀ θ ∈ Finset.univ.filter (fun θ : A → (Fin k → Bool) =>
        IsNondegenerateWord A θ ∧ 0 < wordWeight S stageFn A θ),
        (∑ x ∈ K, if wordClass A θ = x then wordWeight S stageFn A θ else 0) =
          wordWeight S stageFn A θ := by
      intro θ hθ
      have hmem : wordClass A θ ∈ K := Finset.mem_image_of_mem _ hθ
      rw [Finset.sum_ite_eq, if_pos hmem]
    rw [Finset.sum_congr rfl hinner]
    have hsplit : (∑ θ ∈ Finset.univ.filter (fun θ : A → (Fin k → Bool) =>
          IsNondegenerateWord A θ ∧ 0 < wordWeight S stageFn A θ), wordWeight S stageFn A θ) =
        ∑ θ : A → (Fin k → Bool), if IsNondegenerateWord A θ then wordWeight S stageFn A θ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun θ _ => ?_)
      by_cases hnd : IsNondegenerateWord A θ
      · by_cases hpos : 0 < wordWeight S stageFn A θ
        · simp [hnd, hpos]
        · have h0 : wordWeight S stageFn A θ = 0 :=
            le_antisymm (not_lt.mp hpos) (wordWeight_nonneg _ _ _ _)
          simp [hnd, h0]
      · simp [hnd]
    rw [hsplit]
    have htot := sum_wordWeight_eq_one S stageFn A
    have hadd : (∑ θ : A → (Fin k → Bool),
          if IsNondegenerateWord A θ then wordWeight S stageFn A θ else 0) +
        degenWordMass S stageFn A = 1 := by
      unfold degenWordMass
      rw [← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl (fun θ _ => ?_)
      split_ifs <;> ring
    linarith
  have hnd_ge : (1 / 2 : ℝ) ≤ ∑ x ∈ K, ndPMF x := by linarith
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by
    by_contra h0
    have hKe : K = ∅ := Finset.card_eq_zero.mp (by
      have : K.card = 0 := by
        by_contra hne; have : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne); linarith
      exact this)
    rw [hKe, Finset.sum_empty] at hnd_ge; linarith
  -- Compare `∑ x ∈ K, (ndPMF x)^(1 + ε) ≤ sumMoment ≤ M`!
  have hsum_rpow_le : ∑ x ∈ K, (ndPMF x) ^ (1 + ε) ≤ M := by
    refine le_trans ?_ hmom
    rw [sumMoment_eq_sum_rpow S stageFn A hε0]
    have hK_sub : K ⊆ Finset.univ.image (wordClass A) :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    refine le_trans (Finset.sum_le_sum (fun x _ =>
      Real.rpow_le_rpow (hnd_nn x) (hnd_le_pmf x) (by linarith))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hK_sub (fun x _ _ =>
      Real.rpow_nonneg (sumClassPMF_nonneg _ _ _ x) _)
  -- Apply convex Jensen on `u ↦ u ^ (1 + ε)` with uniform weights `1 / K.card`!
  have hjensen := (convexOn_rpow (by linarith : 1 ≤ 1 + ε)).map_sum_le
    (t := K) (w := fun _ => ((K.card : ℝ))⁻¹) (p := ndPMF)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hK_pos))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hK_pos)])
    (fun x _ => Set.mem_Ici.mpr (hnd_nn x))
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hjensen
  -- `((K.card)⁻¹ * ∑ ndPMF)^{1 + ε} ≤ (K.card)⁻¹ * ∑ (ndPMF)^{1 + ε} ≤ (K.card)⁻¹ * M`!
  have h1 : ((K.card : ℝ)⁻¹ * (1 / 2 : ℝ)) ^ (1 + ε) ≤ (K.card : ℝ)⁻¹ * M := by
    calc ((K.card : ℝ)⁻¹ * (1 / 2 : ℝ)) ^ (1 + ε)
        ≤ ((K.card : ℝ)⁻¹ * ∑ x ∈ K, ndPMF x) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hnd_ge (by positivity)) (by linarith)
      _ ≤ (K.card : ℝ)⁻¹ * ∑ x ∈ K, (ndPMF x) ^ (1 + ε) := hjensen
      _ ≤ (K.card : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left hsum_rpow_le (by positivity)
  rw [Real.mul_rpow (by positivity) (by norm_num),
    Real.rpow_add (inv_pos.mpr hK_pos), Real.rpow_one] at h1
  have h2 : (K.card : ℝ)⁻¹ ^ ε * (1 / 2 : ℝ) ^ (1 + ε) ≤ M := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hK_pos)
    have hcancel : (K.card : ℝ) * ((K.card : ℝ)⁻¹ * (K.card : ℝ)⁻¹ ^ ε * (1 / 2 : ℝ) ^ (1 + ε)) =
        (K.card : ℝ)⁻¹ ^ ε * (1 / 2 : ℝ) ^ (1 + ε) := by
      field_simp [ne_of_gt hK_pos]
    have hcancel2 : (K.card : ℝ) * ((K.card : ℝ)⁻¹ * M) = M := by
      field_simp [ne_of_gt hK_pos]
    linarith
  have h3 : (1 / 2 : ℝ) ^ (1 + ε) / M ≤ (K.card : ℝ) ^ ε := by
    rw [Real.inv_rpow (le_of_lt hK_pos)] at h2
    rw [div_le_iff₀ hM]
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.rpow_pos_of_pos hK_pos ε))
    have hcancel : (K.card : ℝ) ^ ε * (((K.card : ℝ) ^ ε)⁻¹ * (1 / 2 : ℝ) ^ (1 + ε)) =
        (1 / 2 : ℝ) ^ (1 + ε) := by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hK_pos ε)]
    linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / ε)
  rwa [← Real.rpow_mul (le_of_lt hK_pos), mul_one_div_cancel (ne_of_gt hε0), Real.rpow_one] at h4

/-- **Repair §3 Main Theorem (Many Distinct Nondegenerate Classes)**:
For any full-support strict-entropy flag system `S`, small trim `h > 0`, and `0 < δ < 1`,
there exist `c_low > 0` and `D₀ > 1` such that for all `D ≥ D₀`, the event that
`retainedSet S h D ω` admits at least `c_low * D ^ (topEnergy S)` distinct nondegenerate
compatible sum classes modulo `⟨1⟩` is measurable and has `fgkMeasure` probability `≥ 1 - δ`. -/
theorem many_distinct_nondegenerate_classes {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) (hS : StrictEntropyCondition S)
    (hfull : ∀ j : Fin r, ∀ b : Fin k → Bool, boolToRat b ∈ S.V j.succ → 0 < S.μ j b)
    {h : ℝ} (hh : 0 < h) (hh_width : ∀ j : Fin r, h < S.width j)
    (hh_small : ∃ g : ℝ, 0 < g ∧
      (∀ U : Subflag S, IsProperSubflag U → topEnergy S + g ≤ flagEnergy S U) ∧
      (r : ℝ) * h * (k : ℝ) ≤ g / 4)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      MeasurableSet {ω | c_low * D ^ (topEnergy S) ≤
        ((nondegSumClasses S (elemStage S h D) (retainedSet S h D ω)).card : ℝ)} ∧
      1 - δ ≤ (fgkMeasure {ω | c_low * D ^ (topEnergy S) ≤
        ((nondegSumClasses S (elemStage S h D) (retainedSet S h D ω)).card : ℝ)}).toReal := by
  rcases hh_small with ⟨g, hg, hgap, hhs⟩
  -- Pick `ε := min 1 (g / (4 * r * 2^k)) > 0`!
  let ε : ℝ := min 1 (g / (4 * (r : ℝ) * (2 ^ k : ℝ)))
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_small : (r : ℝ) * (2 ^ k : ℝ) * ε ≤ g / 4 := by
    have hle : ε ≤ g / (4 * (r : ℝ) * (2 ^ k : ℝ)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (r : ℝ) * (2 ^ k : ℝ))
    have hsimp : (r : ℝ) * (2 ^ k : ℝ) * (g / (4 * (r : ℝ) * (2 ^ k : ℝ))) = g / 4 := by
      field_simp [ne_of_gt hr_pos, show (2 ^ k : ℝ) ≠ 0 by positivity]
    linarith
  obtain ⟨C₀, hC₀, D₁, hD₁, hmom_bd⟩ :=
    strict_entropy_moment_bound hk hS hg hgap hh hh_width hhs hε0 hε1 hε_small
  obtain ⟨γ, hγ, C_deg, hC_deg, hdeg_bd⟩ :=
    degenWordMass_integral_le hfull hh hh_width
  -- Scale thresholds for `goodEvent` complement `≤ δ/3`, `degen` `≤ δ/3`, and `hD_big`!
  have hch_pos : 0 < S.c (Fin.last r) + h := by linarith [S.hc_nonneg]
  obtain ⟨D₂, hD₂, hD₂_spec⟩ := exists_D_log_le_rpow hch_pos 0 8
  obtain ⟨D₃, hD₃, hD₃_spec⟩ := exists_D_log_le_rpow hch_pos 1 (48 / δ)
  obtain ⟨D₄, hD₄, hD₄_spec⟩ := exists_D_log_le_rpow hγ 0 (6 * C_deg / δ)
  let c_low : ℝ := ((1 / 2 : ℝ) ^ (1 + ε) * δ / (3 * C₀)) ^ (1 / ε)
  have hc_low : 0 < c_low := Real.rpow_pos_of_pos (by positivity) _
  let D₀ : ℝ := max (max D₁ D₂) (max D₃ D₄)
  have hD₀ : 1 < D₀ := lt_of_lt_of_le hD₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c_low, hc_low, D₀, hD₀, fun D hD_ge => ?_⟩
  have hD₁_le : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD_ge
  have hD₂_le : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD_ge
  have hD₃_le : D₃ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_ge
  have hD₄_le : D₄ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD_ge
  have hD : 1 < D := lt_of_lt_of_le hD₁ hD₁_le
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  set E : Set (ℕ → Bool) := {ω | c_low * D ^ (topEnergy S) ≤
    ((nondegSumClasses S (elemStage S h D) (retainedSet S h D ω)).card : ℝ)}
  -- Helper: any predicate on `retainedSet S h D ω` is measurable!
  have hmeas_ret : ∀ P : Finset ℕ → Prop, MeasurableSet {ω | P (retainedSet S h D ω)} := by
    intro P
    let Q : (retainedDomain S h D → Bool) → Prop :=
      fun f => P ((retainedDomain S h D).filter
        (fun a => if ha : a ∈ retainedDomain S h D then f ⟨a, ha⟩ else false))
    have hEq : {ω | P (retainedSet S h D ω)} = {ω | Q ((retainedDomain S h D).restrict ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Q, retainedSet, Finset.restrict]
      have hset : (retainedDomain S h D).filter (fun a => ω a) =
          (retainedDomain S h D).filter (fun a => if ha : a ∈ retainedDomain S h D then ω a else false) := by
        ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hω⟩; exact ⟨ha, by simp [ha, hω]⟩
        · rintro ⟨ha, hω⟩; simp [ha] at hω; exact ⟨ha, hω⟩
      rw [hset]
      exact Iff.rfl
    rw [hEq]; exact measurableSet_restrict_pred (retainedDomain S h D) Q
  have hEm : MeasurableSet E :=
    hmeas_ret (fun A => c_low * D ^ (topEnergy S) ≤ ((nondegSumClasses S (elemStage S h D) A).card : ℝ))
  refine ⟨hEm, ?_⟩
  -- Bound `(fgkMeasure Eᶜ).toReal ≤ δ` via the 3 bad events!
  set M : ℝ := (3 * C₀ / δ) * D ^ (-ε * topEnergy S)
  have hM_pos : 0 < M := by positivity
  set B₁ : Set (ℕ → Bool) := (goodEvent S h D)ᶜ
  set B₂ : Set (ℕ → Bool) := {ω | 1 / 2 < degenWordMass S (elemStage S h D) (retainedSet S h D ω)}
  set B₃ : Set (ℕ → Bool) := goodEvent S h D ∩
    {ω | M < sumMoment S (elemStage S h D) (retainedSet S h D ω) ε}
  have hsub_compl : Eᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro ω hω
    by_cases h1 : ω ∈ goodEvent S h D
    · by_cases h2 : degenWordMass S (elemStage S h D) (retainedSet S h D ω) ≤ 1 / 2
      · by_cases h3 : sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ≤ M
        · -- Contradiction: `ω ∈ E`!
          exfalso
          have hcard := card_nondegSumClasses_ge_of_bounds S (elemStage S h D) (retainedSet S h D ω)
            hε0 hM_pos h2 h3
          have hrew : ((1 / 2 : ℝ) ^ (1 + ε) / M) ^ (1 / ε) = c_low * D ^ (topEnergy S) := by
            have hdiv : (1 / 2 : ℝ) ^ (1 + ε) / M =
                ((1 / 2 : ℝ) ^ (1 + ε) * δ / (3 * C₀)) * D ^ (ε * topEnergy S) := by
              dsimp [M]
              rw [show -ε * topEnergy S = -(ε * topEnergy S) by ring, Real.rpow_neg (le_of_lt hDpos)]
              field_simp [ne_of_gt hδ0, ne_of_gt hC₀, ne_of_gt (Real.rpow_pos_of_pos hDpos (ε * topEnergy S))]
            rw [hdiv, Real.mul_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hDpos _)),
              ← Real.rpow_mul (le_of_lt hDpos),
              show ε * topEnergy S * (1 / ε) = topEnergy S by field_simp [ne_of_gt hε0]]
          exact hω (show c_low * D ^ (topEnergy S) ≤
            ((nondegSumClasses S (elemStage S h D) (retainedSet S h D ω)).card : ℝ) by linarith)
        · exact Or.inr ⟨h1, not_le.mp h3⟩
      · exact Or.inl (Or.inr (not_le.mp h2))
    · exact Or.inl (Or.inl h1)
  have hB₁_bd : (fgkMeasure B₁).toReal ≤ δ / 3 := by
    have hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h) := by
      have := hD₂_spec D hD₂_le; simpa using this
    have h1 := fgkMeasure_goodEvent_compl_le S hD (le_of_lt hh) hD_big
    have h3 := hD₃_spec D hD₃_le; simp at h3
    have hfl : ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ Real.log D + 2 := by
      push_cast; linarith [Nat.floor_le (le_of_lt hlogD)]
    refine le_trans h1 ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hDpos _)]
    have hmul : (48 / δ) * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ D ^ (S.c (Fin.last r) + h) :=
      le_trans (mul_le_mul_of_nonneg_left hfl (by positivity)) h3
    have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ δ / 3)
    have hsimp : (δ / 3) * ((48 / δ) * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ)) =
        16 * ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) := by field_simp [ne_of_gt hδ0]; ring
    linarith
  have hB₂_bd : (fgkMeasure B₂).toReal ≤ δ / 3 := by
    have hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h) := by
      have := hD₂_spec D hD₂_le; simpa using this
    have hB₂m : MeasurableSet B₂ := hmeas_ret (fun A => 1 / 2 < degenWordMass S (elemStage S h D) A)
    have hint_deg : Integrable (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) fgkMeasure := by
      have hm : Measurable (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) := by
        let G : (retainedDomain S h D → Bool) → ℝ :=
          fun f => degenWordMass S (elemStage S h D)
            ((retainedDomain S h D).filter (fun a => if ha : a ∈ retainedDomain S h D then f ⟨a, ha⟩ else false))
        have hEq : (fun ω => degenWordMass S (elemStage S h D) (retainedSet S h D ω)) =
            G ∘ (fun ω (x : retainedDomain S h D) => ω x.1) := by
          ext ω; simp only [Function.comp_apply, G, retainedSet]
          congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, hω⟩; exact ⟨ha, by simp [ha, hω]⟩
          · rintro ⟨ha, hω⟩; simp [ha] at hω; exact ⟨ha, hω⟩
        rw [hEq]
        exact (measurable_of_finite G).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun ω => ?_))
      rw [Real.norm_of_nonneg (degenWordMass_nonneg _ _ _)]
      calc degenWordMass S (elemStage S h D) (retainedSet S h D ω)
          ≤ ∑ θ : (retainedSet S h D ω) → (Fin k → Bool),
              wordWeight S (elemStage S h D) (retainedSet S h D ω) θ := by
            refine Finset.sum_le_sum (fun θ _ => ?_)
            split_ifs <;> [exact wordWeight_nonneg _ _ _ _; exact le_rfl]
        _ = 1 := sum_wordWeight_eq_one _ _ _
    have hle_int : ∫ ω, B₂.indicator (fun _ => (1 / 2 : ℝ)) ω ∂fgkMeasure ≤
        ∫ ω, degenWordMass S (elemStage S h D) (retainedSet S h D ω) ∂fgkMeasure := by
      refine integral_mono ((integrable_const _).indicator hB₂m) hint_deg (fun ω => ?_)
      by_cases hω : ω ∈ B₂
      · rw [Set.indicator_of_mem hω]; exact le_of_lt hω
      · rw [Set.indicator_of_notMem hω]; exact degenWordMass_nonneg _ _ _
    rw [integral_indicator hB₂m, setIntegral_const, smul_eq_mul, Measure.real] at hle_int
    have h4 := hD₄_spec D hD₄_le; simp at h4
    have hdeg' := hdeg_bd D hD hD_big
    have hCD : 2 * (C_deg * D ^ (-γ)) ≤ δ / 3 := by
      rw [Real.rpow_neg (le_of_lt hDpos)]
      have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ δ / 3)
      have hsimp : (δ / 3) * (6 * C_deg / δ) = 2 * C_deg := by field_simp [ne_of_gt hδ0]; ring
      rw [← div_eq_mul_inv, show 2 * (C_deg / D ^ γ) = 2 * C_deg / D ^ γ by ring,
        div_le_iff₀ (Real.rpow_pos_of_pos hDpos γ)]
      linarith
    linarith
  have hB₃_bd : (fgkMeasure B₃).toReal ≤ δ / 3 := by
    have hB₃m : MeasurableSet B₃ := (measurableSet_goodEvent S h D).inter (hmeas_ret (fun A => M < sumMoment S (elemStage S h D) A ε))
    have hint_mom : IntegrableOn (fun ω => sumMoment S (elemStage S h D) (retainedSet S h D ω) ε)
        (goodEvent S h D) fgkMeasure := by
      have hm : Measurable (fun ω => sumMoment S (elemStage S h D) (retainedSet S h D ω) ε) := by
        let G : (retainedDomain S h D → Bool) → ℝ :=
          fun f => sumMoment S (elemStage S h D)
            ((retainedDomain S h D).filter (fun a => if ha : a ∈ retainedDomain S h D then f ⟨a, ha⟩ else false)) ε
        have hEq : (fun ω => sumMoment S (elemStage S h D) (retainedSet S h D ω) ε) =
            G ∘ (fun ω (x : retainedDomain S h D) => ω x.1) := by
          ext ω; simp only [Function.comp_apply, G, retainedSet]
          congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, hω⟩; exact ⟨ha, by simp [ha, hω]⟩
          · rintro ⟨ha, hω⟩; simp [ha] at hω; exact ⟨ha, hω⟩
        rw [hEq]
        exact (measurable_of_finite G).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      have hbdd : ∀ ω, ‖sumMoment S (elemStage S h D) (retainedSet S h D ω) ε‖ ≤ 1 := by
        intro ω
        rw [Real.norm_of_nonneg (sumMoment_nonneg _ _ _ _)]
        calc sumMoment S (elemStage S h D) (retainedSet S h D ω) ε
            ≤ ∑ θ : (retainedSet S h D ω) → (Fin k → Bool),
                wordWeight S (elemStage S h D) (retainedSet S h D ω) θ * 1 := by
              refine Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg _ _ _ _))
              refine Real.rpow_le_one (sumClassPMF_nonneg _ _ _ _) ?_ (le_of_lt hε0)
              unfold sumClassPMF
              calc ∑ θ', (if wordClass _ θ' = wordClass _ θ then wordWeight _ _ _ θ' else 0)
                  ≤ ∑ θ', wordWeight _ _ _ θ' := Finset.sum_le_sum (fun θ' _ => by
                      split_ifs <;> [exact le_rfl; exact wordWeight_nonneg _ _ _ _])
                _ = 1 := sum_wordWeight_eq_one _ _ _
          _ = 1 := by simp [sum_wordWeight_eq_one]
      exact (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbdd)).integrableOn
    have hle_int : ∫ ω in goodEvent S h D, B₃.indicator (fun _ => M) ω ∂fgkMeasure ≤
        ∫ ω in goodEvent S h D, sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure := by
      refine setIntegral_mono_on ((integrable_const M).indicator hB₃m).integrableOn hint_mom
        (measurableSet_goodEvent S h D) (fun ω _ => ?_)
      by_cases hω : ω ∈ B₃
      · rw [Set.indicator_of_mem hω]; exact le_of_lt hω.2
      · rw [Set.indicator_of_notMem hω]; exact sumMoment_nonneg _ _ _ _
    have hind_eq : ∫ ω in goodEvent S h D, B₃.indicator (fun _ => M) ω ∂fgkMeasure =
        (fgkMeasure B₃).toReal * M := by
      rw [setIntegral_indicator hB₃m,
        show goodEvent S h D ∩ B₃ = B₃ by exact Set.inter_eq_right.mpr Set.inter_subset_left,
        setIntegral_const, smul_eq_mul, Measure.real]
    rw [hind_eq] at hle_int
    have hmom' := hmom_bd D hD₁_le
    have h1 : (fgkMeasure B₃).toReal * M ≤ (δ / 3) * M := by
      have hEq : (δ / 3) * M = C₀ * D ^ (-ε * topEnergy S) := by
        dsimp [M]; field_simp [ne_of_gt hδ0]
      linarith
    exact le_of_mul_le_mul_right h1 hM_pos
  -- Combine via union bound: `(fgkMeasure Eᶜ).toReal ≤ (fgkMeasure B₁).toReal + (fgkMeasure B₂).toReal + (fgkMeasure B₃).toReal ≤ δ`!
  have hcompl_le : (fgkMeasure Eᶜ).toReal ≤ δ := by
    have h1 : fgkMeasure Eᶜ ≤ fgkMeasure B₁ + fgkMeasure B₂ + fgkMeasure B₃ :=
      le_trans (measure_mono hsub_compl)
        (le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl))
    have h2 : (fgkMeasure Eᶜ).toReal ≤
        (fgkMeasure B₁).toReal + (fgkMeasure B₂).toReal + (fgkMeasure B₃).toReal := by
      have hnt : fgkMeasure B₁ + fgkMeasure B₂ + fgkMeasure B₃ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
          measure_ne_top _ _⟩
      calc (fgkMeasure Eᶜ).toReal
          ≤ (fgkMeasure B₁ + fgkMeasure B₂ + fgkMeasure B₃).toReal := ENNReal.toReal_mono hnt h1
        _ = (fgkMeasure B₁ + fgkMeasure B₂).toReal + (fgkMeasure B₃).toReal :=
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              (measure_ne_top _ _)
        _ = (fgkMeasure B₁).toReal + (fgkMeasure B₂).toReal + (fgkMeasure B₃).toReal := by
            rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  have hadd : (fgkMeasure E).toReal + (fgkMeasure Eᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hEm, measure_univ, ENNReal.toReal_one]
  linarith

end EqualSumsRandomSets
