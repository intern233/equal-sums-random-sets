import EqualSumsRandomSets.RandomModel
import Mathlib.Tactic

namespace EqualSumsRandomSets

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-!
# Monotonicity, Supermultiplicativity, and Limit Existence (Manuscript p. 7)

We prove directly for the logarithmic random set `𝒜`:
1. `beta_antitone`: `β_ℓ ≤ β_k` for `k ≤ ℓ`.
2. `beta_supermultiplicative`: `β_{kℓ} ≥ β_k β_ℓ` for all `k, ℓ ≥ 2`.
3. `zeta_limit_exists`: once `0 < β_k < 1` and `zetaRatio` is bounded above,
   `lim_{k → ∞} log k / log(1 / β_k) = sup_{k ≥ 2} log k / log(1 / β_k)` exists,
   so `ζ_- = ζ_+`.
4. `zetaLower_ge_of_subseq`: interpolation along any exponentially growing sequence `k_n ≍ λ^n`
   with `β_{k_n} ≥ c₀ τ^n` yields `log λ / log(1/τ) ≤ ζ_-`.
-/

lemma eqSumProb_anti_k {k l : ℕ} (hkl : k ≤ l) (D c : ℝ) :
    eqSumProb l D c ≤ eqSumProb k D c := by
  unfold eqSumProb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  exact hω.anti_k hkl

lemma isAchievableExponent_anti_k {k l : ℕ} (hkl : k ≤ l) {c : ℝ}
    (hl : IsAchievableExponent l c) : IsAchievableExponent k c := by
  refine ⟨hl.1, hl.2.1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl.2.2 tendsto_const_nhds
    (Eventually.of_forall fun D => eqSumProb_anti_k hkl D c)
    (Eventually.of_forall fun D => eqSumProb_le_one k D c)

/-- Monotonicity `β_ℓ ≤ β_k` for `k ≤ ℓ` (Manuscript pp. 4, 7). -/
theorem beta_antitone {k l : ℕ} (hkl : k ≤ l) : beta l ≤ beta k := by
  unfold beta
  by_cases hne : ({c : ℝ | IsAchievableExponent l c}).Nonempty
  · exact csSup_le hne fun c hc => le_csSup (bddAbove_achievable k) (isAchievableExponent_anti_k hkl hc)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact beta_nonneg k

/-- Combining equal-sum families on disjoint sets produces `k * l` distinct equal-sum subsets. -/
lemma hasKEqualSums_union_disjoint {A B : Set ℕ} (hdisj : Disjoint A B) {k l : ℕ}
    (hA : HasKEqualSums A k) (hB : HasKEqualSums B l) :
    HasKEqualSums (A ∪ B) (k * l) := by
  classical
  rcases hA with ⟨sA, FA, hFA_card, hFA⟩
  rcases hB with ⟨sB, FB, hFB_card, hFB⟩
  let f : Finset ℕ × Finset ℕ → Finset ℕ := fun p => p.1 ∪ p.2
  have hinj : Set.InjOn f (FA ×ˢ FB : Finset (Finset ℕ × Finset ℕ)) := by
    rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    have hS₁ : ∀ x ∈ S₁, x ∈ A := (hFA S₁ h1.1).1
    have hT₁ : ∀ x ∈ T₁, x ∈ B := (hFB T₁ h1.2).1
    have hS₂ : ∀ x ∈ S₂, x ∈ A := (hFA S₂ h2.1).1
    have hT₂ : ∀ x ∈ T₂, x ∈ B := (hFB T₂ h2.2).1
    have hS : S₁ = S₂ := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ S₂ ∪ T₂ := by change x ∈ f (S₂, T₂); rw [← heq]; exact Finset.mem_union_left T₁ hx
        rcases Finset.mem_union.mp hmem with hxS | hxT
        · exact hxS
        · exact absurd (hT₂ x hxT) (Set.disjoint_left.mp hdisj (hS₁ x hx))
      · intro hx
        have hmem : x ∈ S₁ ∪ T₁ := by change x ∈ f (S₁, T₁); rw [heq]; exact Finset.mem_union_left T₂ hx
        rcases Finset.mem_union.mp hmem with hxS | hxT
        · exact hxS
        · exact absurd (hT₁ x hxT) (Set.disjoint_left.mp hdisj (hS₂ x hx))
    have hT : T₁ = T₂ := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ S₂ ∪ T₂ := by change x ∈ f (S₂, T₂); rw [← heq]; exact Finset.mem_union_right S₁ hx
        rcases Finset.mem_union.mp hmem with hxS | hxT
        · exact absurd (hT₁ x hx) (Set.disjoint_left.mp hdisj (hS₂ x hxS))
        · exact hxT
      · intro hx
        have hmem : x ∈ S₁ ∪ T₁ := by change x ∈ f (S₁, T₁); rw [heq]; exact Finset.mem_union_right S₂ hx
        rcases Finset.mem_union.mp hmem with hxS | hxT
        · exact absurd (hT₂ x hx) (Set.disjoint_left.mp hdisj (hS₁ x hxS))
        · exact hxT
    exact Prod.ext hS hT
  refine ⟨sA + sB, (FA ×ˢ FB).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hFA_card, hFB_card]
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨⟨S, T⟩, hST, rfl⟩
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      exact Set.disjoint_left.mp hdisj ((hFA S hS).1 x hxS) ((hFB T hT).1 x hxT)
    constructor
    · intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxT
      · exact Or.inl ((hFA S hS).1 x hxS)
      · exact Or.inr ((hFB T hT).1 x hxT)
    · rw [Finset.sum_union hST_disj, (hFA S hS).2, (hFB T hT).2]

/-- Supermultiplicativity `β_k * β_ℓ ≤ β_{kℓ}` (Manuscript p. 7). -/
theorem beta_supermultiplicative (k l : ℕ) :
    beta k * beta l ≤ beta (k * l) := by
  by_cases hk : beta k = 0
  · rw [hk, zero_mul]; exact beta_nonneg _
  by_cases hl : beta l = 0
  · rw [hl, mul_zero]; exact beta_nonneg _
  have hk_pos : 0 < beta k := lt_of_le_of_ne (beta_nonneg k) (Ne.symm hk)
  have hl_pos : 0 < beta l := lt_of_le_of_ne (beta_nonneg l) (Ne.symm hl)
  -- Show a * b ≤ beta (k * l) for all 0 < a < beta k, 0 < b < beta l
  have hab_le : ∀ a b : ℝ, 0 < a → a < beta k → 0 < b → b < beta l → a * b ≤ beta (k * l) := by
    intro a b ha0 hab_k hb0 hbl
    have ha_ach := isAchievableExponent_of_lt_beta ha0 hab_k
    have hb_ach := isAchievableExponent_of_lt_beta hb0 hbl
    have ha1 : a < 1 := ha_ach.2.1
    have hb1 : b < 1 := hb_ach.2.1
    have hA_tend : Tendsto (fun D : ℝ => eqSumProbHalfOpen k D a) atTop (nhds 1) :=
      (tendsto_eqSumProb_iff_halfOpen k ha0).mp ha_ach.2.2
    have hB_tend : Tendsto (fun D : ℝ => eqSumProbHalfOpen l (D ^ a) b) atTop (nhds 1) := by
      have hpow : Tendsto (fun D : ℝ => D ^ a) atTop atTop := tendsto_rpow_atTop ha0
      exact ((tendsto_eqSumProb_iff_halfOpen l hb0).mp hb_ach.2.2).comp hpow
    have hAB_ach : IsAchievableExponent (k * l) (a * b) := by
      refine ⟨mul_pos ha0 hb0, by nlinarith, ?_⟩
      rw [tendsto_eqSumProb_iff_halfOpen (k * l) (mul_pos ha0 hb0)]
      have hlow : Tendsto (fun D : ℝ => eqSumProbHalfOpen k D a + eqSumProbHalfOpen l (D ^ a) b - 1)
          atTop (nhds 1) := by
        have h1 := (hA_tend.add hB_tend).sub (tendsto_const_nhds (x := (1 : ℝ))); norm_num at h1; exact h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
        (Eventually.of_forall fun D => le_trans (eqSumProbHalfOpen_le_eqSumProb _) (eqSumProb_le_one _ _ _))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      have hD0 : 0 ≤ D := by linarith
      -- Show: eqSumEventOn (halfOpenWindow D a) k ∩ eqSumEventOn (halfOpenWindow (D^a) b) l
      --       ⊆ eqSumEventOn (halfOpenWindow D (a * b)) (k * l)
      let W1 := halfOpenWindow D a
      let W2 := halfOpenWindow (D ^ a) b
      let W12 := halfOpenWindow D (a * b)
      have hdisjW : Disjoint (W1 : Set ℕ) (W2 : Set ℕ) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_coe, mem_halfOpenWindow_iff] at hx1 hx2
        linarith
      have hsubW : (W1 : Set ℕ) ∪ (W2 : Set ℕ) ⊆ (W12 : Set ℕ) := by
        intro x hx
        rw [Finset.mem_coe, mem_halfOpenWindow_iff]
        rcases hx with hx1 | hx2
        · rw [Finset.mem_coe, mem_halfOpenWindow_iff] at hx1
          have hpow : D ^ (a * b) ≤ D ^ a :=
            Real.rpow_le_rpow_of_exponent_le hD (by nlinarith)
          exact ⟨hx1.1, lt_of_le_of_lt hpow hx1.2.1, hx1.2.2⟩
        · rw [Finset.mem_coe, mem_halfOpenWindow_iff] at hx2
          have hpow1 : (D ^ a) ^ b = D ^ (a * b) := (Real.rpow_mul hD0 a b).symm
          have hpow2 : D ^ a ≤ D := by
            simpa using Real.rpow_le_rpow_of_exponent_le hD (le_of_lt ha1)
          exact ⟨hx2.1, hpow1 ▸ hx2.2.1, le_trans hx2.2.2 hpow2⟩
      have hsub_ev : eqSumEventOn W1 k ∩ eqSumEventOn W2 l ⊆ eqSumEventOn W12 (k * l) := by
        intro ω ⟨h1, h2⟩
        have hdisj' : Disjoint (randomSet ω ∩ (W1 : Set ℕ)) (randomSet ω ∩ (W2 : Set ℕ)) :=
          hdisjW.mono Set.inter_subset_right Set.inter_subset_right
        have hu := hasKEqualSums_union_disjoint hdisj' h1 h2
        refine hu.mono_set ?_
        intro x hx
        rcases hx with ⟨hωx, hx1⟩ | ⟨hωx, hx2⟩
        · exact ⟨hωx, hsubW (Or.inl hx1)⟩
        · exact ⟨hωx, hsubW (Or.inr hx2)⟩
      -- Union bound: P(E1 ∩ E2) ≥ P(E1) + P(E2) - 1
      let E1 := eqSumEventOn W1 k
      let E2 := eqSumEventOn W2 l
      have hmeas_union : fgkMeasure (E1 ∪ E2) + fgkMeasure (E1 ∩ E2) =
          fgkMeasure E1 + fgkMeasure E2 :=
        measure_union_add_inter E1 (measurableSet_eqSumEventOn W2 l)
      have hle_one : fgkMeasure (E1 ∪ E2) ≤ 1 := by
        calc fgkMeasure (E1 ∪ E2) ≤ fgkMeasure Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have htr_sum : (fgkMeasure (E1 ∪ E2)).toReal + (fgkMeasure (E1 ∩ E2)).toReal =
          (fgkMeasure E1).toReal + (fgkMeasure E2).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hmeas_union]
      have htr_one : (fgkMeasure (E1 ∪ E2)).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_one
      have htr_sub : (fgkMeasure (E1 ∩ E2)).toReal ≤ (fgkMeasure (eqSumEventOn W12 (k * l))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ev)
      unfold eqSumProbHalfOpen
      linarith
    exact le_beta_of_achievable hAB_ach
  -- Pass to suprema a ↑ beta k, b ↑ beta l
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (beta k * beta l - beta (k * l)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  -- Choose t ∈ (0, 1) close enough to 1 that t^2 * beta k * beta l > beta (k * l)
  let t : ℝ := max (1 / 2) (1 - ε / (2 * (beta k * beta l)))
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := by
    apply max_lt (by norm_num)
    have hden : 0 < 2 * (beta k * beta l) := by positivity
    have : 0 < ε / (2 * (beta k * beta l)) := div_pos hε hden
    linarith
  have ht_ge : 1 - ε / (2 * (beta k * beta l)) ≤ t := le_max_right _ _
  have h1mt : 1 - t ≤ ε / (2 * (beta k * beta l)) := by linarith
  have hprod_gt : beta (k * l) < (t * beta k) * (t * beta l) := by
    have hsq : 1 - 2 * (1 - t) ≤ t ^ 2 := by nlinarith
    have hmul : (1 - 2 * (1 - t)) * (beta k * beta l) ≤ t ^ 2 * (beta k * beta l) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have h2 : 2 * (1 - t) * (beta k * beta l) ≤ ε := by
      have hden : 0 < 2 * (beta k * beta l) := by positivity
      calc 2 * (1 - t) * (beta k * beta l)
          = (1 - t) * (2 * (beta k * beta l)) := by ring
        _ ≤ (ε / (2 * (beta k * beta l))) * (2 * (beta k * beta l)) :=
            mul_le_mul_of_nonneg_right h1mt hden.le
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hden)
    have heq : (t * beta k) * (t * beta l) = t ^ 2 * (beta k * beta l) := by ring
    dsimp [ε] at h2
    linarith
  have hle := hab_le (t * beta k) (t * beta l) (mul_pos ht0 hk_pos)
    (by nlinarith) (mul_pos ht0 hl_pos) (by nlinarith)
  linarith

lemma beta_pow_le_beta_pow (k : ℕ) : ∀ j : ℕ, 1 ≤ j → (beta k) ^ j ≤ beta (k ^ j) := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have ihm := ih (by omega)
      rw [pow_succ, pow_succ]
      calc (beta k) ^ (r + 1) * beta k
          ≤ beta (k ^ (r + 1)) * beta k :=
            mul_le_mul_of_nonneg_right ihm (beta_nonneg k)
        _ ≤ beta (k ^ (r + 1) * k) := beta_supermultiplicative (k ^ (r + 1)) k

/-- Existence of the limit `ζ = lim_{k→∞} log k / log(1/β_k) = sup_{k≥2} log k / log(1/β_k)`
(Manuscript p. 7), given `0 < β_k < 1` and an upper bound on `zetaRatio`. -/
theorem zeta_limit_exists
    (hbeta_pos : ∀ k ≥ 2, 0 < beta k)
    (hbeta_lt_one : ∀ k ≥ 2, beta k < 1)
    (hbdd : BddAbove (zetaRatio '' Set.Ici (2 : ℕ))) :
    let ζ := sSup (zetaRatio '' Set.Ici (2 : ℕ))
    Tendsto zetaRatio atTop (nhds ζ) ∧ zetaLower = ζ ∧ zetaUpper = ζ := by
  intro ζ
  have hne : (zetaRatio '' Set.Ici (2 : ℕ)).Nonempty := ⟨zetaRatio 2, 2, by simp, rfl⟩
  have hle_sup : ∀ n ≥ 2, zetaRatio n ≤ ζ := fun n hn =>
    le_csSup hbdd ⟨n, hn, rfl⟩
  -- For every fixed k ≥ 2 and every ε > 0, eventually zetaRatio n ≥ zetaRatio k - ε
  have hlow : ∀ k ≥ 2, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, zetaRatio k - ε ≤ zetaRatio n := by
    intro k hk ε hε
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hbk_pos : 0 < beta k := hbeta_pos k hk
    have hbk_lt1 : beta k < 1 := hbeta_lt_one k hk
    have hlogbk_pos : 0 < Real.log (1 / beta k) := Real.log_pos (one_lt_one_div hbk_pos hbk_lt1)
    have hzk_pos : 0 < zetaRatio k := div_pos hlogk_pos hlogbk_pos
    -- Choose J large enough that (J - 1) / J * zetaRatio k ≥ zetaRatio k - ε
    obtain ⟨J, hJ⟩ := exists_nat_gt (zetaRatio k / ε + 2)
    have hJ2 : 2 ≤ J := by
      have : (2 : ℝ) < (J : ℝ) := by linarith [div_pos hzk_pos hε]
      exact_mod_cast le_of_lt this
    filter_upwards [eventually_ge_atTop (k ^ J)] with n hn
    -- Choose j ≥ J such that k^(j-1) < n ≤ k^j
    have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by omega) J) hn
    have hlog_ex : ∃ j : ℕ, J ≤ j ∧ n ≤ k ^ j := by
      obtain ⟨j, hj⟩ := exists_nat_gt (Real.log (n : ℝ) / Real.log (k : ℝ) + (J : ℝ))
      refine ⟨j, ?_, ?_⟩
      · have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
        have : (J : ℝ) < (j : ℝ) := by linarith [div_nonneg hlogn_nn hlogk_pos.le]
        exact_mod_cast le_of_lt this
      · have hmul : Real.log (n : ℝ) < (j : ℝ) * Real.log (k : ℝ) := by
          have : Real.log (n : ℝ) / Real.log (k : ℝ) < (j : ℝ) := by linarith
          exact (div_lt_iff₀ hlogk_pos).mp this
        have hlt_pow : (n : ℝ) < ((k ^ j : ℕ) : ℝ) := by
          rw [← Real.exp_log (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
          have hexp : Real.exp ((j : ℝ) * Real.log (k : ℝ)) = ((k ^ j : ℕ) : ℝ) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
            push_cast; rfl
          rw [← hexp]
          exact Real.exp_lt_exp.mpr hmul
        exact_mod_cast le_of_lt hlt_pow
    -- Take the least j with n ≤ k^j
    classical
    let j := Nat.find (⟨hlog_ex.choose, hlog_ex.choose_spec.2⟩ : ∃ m, n ≤ k ^ m)
    have hj_le : n ≤ k ^ j := Nat.find_spec (⟨hlog_ex.choose, hlog_ex.choose_spec.2⟩ : ∃ m, n ≤ k ^ m)
    have hj_ge_J : J ≤ j := by
      by_contra hlt
      push Not at hlt
      have hkj_lt : k ^ j < k ^ J := Nat.pow_lt_pow_right (by omega) hlt
      omega
    have hj1 : 1 ≤ j := by omega
    have hlt_prev : k ^ (j - 1) < n := by
      have hmin := Nat.find_min (⟨hlog_ex.choose, hlog_ex.choose_spec.2⟩ : ∃ m, n ≤ k ^ m)
        (show j - 1 < j by omega)
      omega
    have hn2 : 2 ≤ n := by
      have h2k : 2 ≤ k ^ J := le_trans hk (Nat.le_self_pow (by omega) k)
      omega
    have hbn_pos : 0 < beta n := hbeta_pos n hn2
    have hbn_lt1 : beta n < 1 := hbeta_lt_one n hn2
    have hlogbn_pos : 0 < Real.log (1 / beta n) := Real.log_pos (one_lt_one_div hbn_pos hbn_lt1)
    -- β_n ≥ β_{k^j} ≥ β_k^j
    have hbn_ge : (beta k) ^ j ≤ beta n :=
      le_trans (beta_pow_le_beta_pow k j hj1) (beta_antitone hj_le)
    have hinv_le : 1 / beta n ≤ (1 / beta k) ^ j := by
      rw [one_div_pow, one_div_le_one_div hbn_pos (pow_pos hbk_pos j)]
      exact hbn_ge
    have hlog_den_le : Real.log (1 / beta n) ≤ (j : ℝ) * Real.log (1 / beta k) := by
      calc Real.log (1 / beta n)
          ≤ Real.log ((1 / beta k) ^ j) := Real.log_le_log (one_div_pos.mpr hbn_pos) hinv_le
        _ = (j : ℝ) * Real.log (1 / beta k) := Real.log_pow _ j
    have hlog_num_ge : ((j - 1 : ℕ) : ℝ) * Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
      calc ((j - 1 : ℕ) : ℝ) * Real.log (k : ℝ)
          = Real.log ((k : ℝ) ^ (j - 1)) := (Real.log_pow _ _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hlt_prev)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hratio_ge : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * zetaRatio k ≤ zetaRatio n := by
      unfold zetaRatio
      calc (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (Real.log (k : ℝ) / Real.log (1 / beta k))
          = (((j - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) / ((j : ℝ) * Real.log (1 / beta k)) := by ring
        _ ≤ Real.log (n : ℝ) / ((j : ℝ) * Real.log (1 / beta k)) :=
            div_le_div_of_nonneg_right hlog_num_ge (by positivity)
        _ ≤ Real.log (n : ℝ) / Real.log (1 / beta n) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
              hlogbn_pos hlog_den_le
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub hj1
    have hgap : zetaRatio k / (j : ℝ) ≤ ε := by
      rw [div_le_iff₀ hj_pos]
      have hjJ : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_J
      have h1 : zetaRatio k / ε < (j : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hrew : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * zetaRatio k =
        zetaRatio k - zetaRatio k / (j : ℝ) := by
      rw [hj_sub]; field_simp [ne_of_gt hj_pos]
    linarith
  have htend : Tendsto zetaRatio atTop (nhds ζ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨k, hk, rfl⟩, hk_close⟩ := exists_lt_of_lt_csSup hne (show ζ - ε / 2 < ζ by linarith)
    have hev := hlow k hk (ε / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N 2, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : zetaRatio k - ε / 2 ≤ zetaRatio n := hN n (le_trans (le_max_left _ _) hn)
    have h2 : zetaRatio n ≤ ζ := hle_sup n (le_trans (le_max_right _ _) hn)
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨htend, htend.liminf_eq, htend.limsup_eq⟩

/-- Interpolation lemma: if a sequence `k_n` grows exponentially (`c₁ λ^n ≤ k_n ≤ c₂ λ^n`)
and `β_{k_n} ≥ c₀ τ^n` (with `λ > 1`, `0 < τ < 1`, `c₀, c₁, c₂ > 0`), and `β_k < 1` for all `k ≥ 2`,
then `log λ / log(1/τ) ≤ liminf_{k→∞} zetaRatio k`. -/
theorem le_zetaLower_of_seq {kseq : ℕ → ℕ} {lam tau c0 c1 : ℝ}
    (hlam : 1 < lam) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hc0 : 0 < c0) (hc1 : 0 < c1)
    (hk_lo : ∀ n ≥ 1, c1 * lam ^ n ≤ (kseq n : ℝ))
    (hbeta_lo : ∀ n ≥ 1, c0 * tau ^ n ≤ beta (kseq n))
    (hbeta_lt1 : ∀ k ≥ 2, beta k < 1) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, Real.log lam / Real.log (1 / tau) - ε ≤ zetaRatio k := by
  intro ε hε
  have hloglam : 0 < Real.log lam := Real.log_pos hlam
  have hlogtau : 0 < Real.log (1 / tau) := Real.log_pos (one_lt_one_div htau0 htau1)
  have htarget_pos : 0 < Real.log lam / Real.log (1 / tau) := div_pos hloglam hlogtau
  -- Choose M₀ large enough so that for all n ≥ M₀:
  --   log(c₁) + n log λ > 0,  log(1/c₀) + (n+1) log(1/τ) > 0,  and
  --   (n log λ + log c₁) / ((n+1) log(1/τ) + log(1/c₀)) ≥ log λ / log(1/τ) - ε.
  have hlim_seq : Tendsto
      (fun n : ℕ => ((n : ℝ) * Real.log lam + Real.log c1) /
        (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0)))
      atTop (nhds (Real.log lam / Real.log (1 / tau))) := by
    have hinv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ => Real.log lam + Real.log c1 * ((1 : ℝ) / (n : ℝ)))
        atTop (nhds (Real.log lam)) := by
      have h := (tendsto_const_nhds (x := Real.log lam)).add
        ((tendsto_const_nhds (x := Real.log c1)).mul hinv_nat)
      simpa using h
    have hden : Tendsto (fun n : ℕ => (1 + (1 : ℝ) / (n : ℝ)) * Real.log (1 / tau) +
        Real.log (1 / c0) * ((1 : ℝ) / (n : ℝ))) atTop (nhds (Real.log (1 / tau))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv_nat
        simpa using h
      have h2 := (h1.mul (tendsto_const_nhds (x := Real.log (1 / tau)))).add
        ((tendsto_const_nhds (x := Real.log (1 / c0))).mul hinv_nat)
      simpa using h2
    have hdiv := hnum.div hden (ne_of_gt hlogtau)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [Pi.div_apply]
    field_simp [hn_ne]
  have hev_n : ∀ᶠ n : ℕ in atTop,
      Real.log lam / Real.log (1 / tau) - ε ≤
        ((n : ℝ) * Real.log lam + Real.log c1) /
        (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0)) ∧
      0 < ((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0) ∧
      0 ≤ (n : ℝ) * Real.log lam + Real.log c1 := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        Real.log lam / Real.log (1 / tau) - ε ≤
          ((n : ℝ) * Real.log lam + Real.log c1) /
          (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0)) :=
      (hlim_seq.eventually (Ici_mem_nhds (by linarith)))
    have h2 : ∀ᶠ n : ℕ in atTop,
        0 < ((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0) := by
      have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0))
          atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hlogtau).atTop_add
          tendsto_const_nhds
      exact ht.eventually (Ioi_mem_atTop 0)
    have h3 : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * Real.log lam + Real.log c1 := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.log lam + Real.log c1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hloglam).atTop_add tendsto_const_nhds
      exact ht.eventually (Ici_mem_atTop 0)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1, hn2, hn3⟩
  rw [Filter.eventually_atTop] at hev_n
  obtain ⟨N0, hN0⟩ := hev_n
  let N1 := max N0 1
  -- For any k ≥ max (kseq N1) 2, find the largest n ≥ N1 with kseq n ≤ k; then k < kseq (n+1)
  have hgrow : Tendsto (fun n : ℕ => (kseq n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_atTop_atTop_of_one_lt hlam).const_mul_atTop hc1)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn using hk_lo n hn
  refine Filter.eventually_atTop.mpr ⟨max (kseq N1) 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hk_ge_N1 : kseq N1 ≤ k := le_trans (le_max_left _ _) hk
  -- There exists m > N1 with k < kseq m
  have hex_gt : ∃ m : ℕ, N1 < m ∧ k < kseq m := by
    have hev := (hgrow.eventually (Ioi_mem_atTop (k : ℝ)))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨max M (N1 + 1), by omega, ?_⟩
    exact_mod_cast hM (max M (N1 + 1)) (le_max_left _ _)
  classical
  -- Take the least m > N1 with k < kseq m; then n := m - 1 ≥ N1 satisfies kseq n ≤ k < kseq (n + 1)
  let m := Nat.find hex_gt
  have hm_spec : N1 < m ∧ k < kseq m := Nat.find_spec hex_gt
  let n := m - 1
  have hn_ge_N1 : N1 ≤ n := by omega
  have hn_succ : n + 1 = m := by omega
  have hk_lt_next : k < kseq (n + 1) := hn_succ ▸ hm_spec.2
  have hk_ge_cur : kseq n ≤ k := by
    by_cases heq : n = N1
    · rw [heq]; exact hk_ge_N1
    · have hmin := Nat.find_min hex_gt (show n < m by omega)
      have hn_gt : N1 < n := by omega
      push Not at hmin
      exact hmin hn_gt
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge_N1
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn_ge_N1
  obtain ⟨hbound_n, hden_pos_n, hnum_nn_n⟩ := hN0 n hn0
  -- β_k ≥ β_{kseq (n+1)} ≥ c₀ τ^(n+1)
  have hbk_ge : c0 * tau ^ (n + 1) ≤ beta k :=
    le_trans (hbeta_lo (n + 1) (by omega)) (beta_antitone (le_of_lt hk_lt_next))
  have hbk_pos : 0 < beta k := lt_of_lt_of_le (by positivity) hbk_ge
  have hbk_lt1 : beta k < 1 := hbeta_lt1 k hk2
  have hlogbk_pos : 0 < Real.log (1 / beta k) := Real.log_pos (one_lt_one_div hbk_pos hbk_lt1)
  have hden_le : Real.log (1 / beta k) ≤ ((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0) := by
    have hinv : 1 / beta k ≤ (1 / c0) * (1 / tau) ^ (n + 1) := by
      rw [one_div_pow, div_mul_div_comm, one_mul, one_div_le_one_div hbk_pos (by positivity)]
      exact hbk_ge
    calc Real.log (1 / beta k)
        ≤ Real.log ((1 / c0) * (1 / tau) ^ (n + 1)) :=
          Real.log_le_log (one_div_pos.mpr hbk_pos) hinv
      _ = Real.log (1 / c0) + Real.log ((1 / tau) ^ (n + 1)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (1 / c0) + ((n + 1 : ℕ) : ℝ) * Real.log (1 / tau) := by rw [Real.log_pow]
      _ = ((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0) := by push_cast; ring
  have hnum_ge : (n : ℝ) * Real.log lam + Real.log c1 ≤ Real.log (k : ℝ) := by
    have hk_real : c1 * lam ^ n ≤ (k : ℝ) :=
      le_trans (hk_lo n hn1) (by exact_mod_cast hk_ge_cur)
    calc (n : ℝ) * Real.log lam + Real.log c1
        = Real.log c1 + Real.log (lam ^ n) := by rw [Real.log_pow]; ring
      _ = Real.log (c1 * lam ^ n) := (Real.log_mul (ne_of_gt hc1) (by positivity)).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hk_real
  have hratio : ((n : ℝ) * Real.log lam + Real.log c1) /
      (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0)) ≤ zetaRatio k := by
    unfold zetaRatio
    calc ((n : ℝ) * Real.log lam + Real.log c1) /
          (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0))
        ≤ Real.log (k : ℝ) / (((n : ℝ) + 1) * Real.log (1 / tau) + Real.log (1 / c0)) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos_n.le
      _ ≤ Real.log (k : ℝ) / Real.log (1 / beta k) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
            hlogbk_pos hden_le
  exact le_trans hbound_n hratio

end EqualSumsRandomSets
