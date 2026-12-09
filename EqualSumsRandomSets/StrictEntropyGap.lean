import EqualSumsRandomSets.CompleteBinMoment
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Strict Entropy Gap, Full-Support Mixing, and Random-Threshold Exponent Bounds

First half of Section 3 of `04_条件概率修补.pdf`:
- `exists_strict_entropy_gap`: finite-signature uniformity gives a gap `g > 0`.
- `exists_fullSupport_strictEntropy`: small mixing with the uniform law on `boolPoints (V_j)`
  gives full support while preserving `StrictEntropyCondition`, `V`, and `c`.
- `cosetMoment_taylor_lower`: elementary bound `1 - cosetMoment ≥ ε * quotientEntropy - 2^k * ε^2`.
- `random_threshold_energy_bound`: finite-distribution version of the random threshold subflag
  `U_j = W_{#{ℓ : b_ℓ > t_j}}` proving both the unsaturated (`∃ j, m_j < d_j`) and saturated
  (`∀ j, m_j = d_j`) lower bounds on `momentExponent`.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## 1. Uniform strict-entropy gap via finite signatures -/

/-- Finite signature of a `Subflag S`: stage dimension increments and induced
equivalence relations on `{0, 1}^k`. -/
noncomputable def subflagSig {k r : ℕ} (S : FlagSystem k r) (W : Subflag S) :
    (Fin r → Fin (k + 1)) × (Fin r → (Fin k → Bool) → (Fin k → Bool) → Bool) :=
  (fun j => ⟨W.dimInc j, by
      have hle : Module.finrank ℚ (W.W j.succ) ≤ k := by
        have := Submodule.finrank_le (W.W j.succ)
        simpa [Module.finrank_pi] using this
      unfold Subflag.dimInc; omega⟩,
   fun j b b' => decide (boolToRat b' - boolToRat b ∈ W.W j.succ))

lemma quotientEntropy_eq_of_rel_eq {k : ℕ} (μ : (Fin k → Bool) → ℝ)
    {W₁ W₂ : Submodule ℚ (Fin k → ℚ)}
    (hrel : ∀ b b' : Fin k → Bool,
      (boolToRat b' - boolToRat b ∈ W₁) ↔ (boolToRat b' - boolToRat b ∈ W₂)) :
    quotientEntropy μ W₁ = quotientEntropy μ W₂ := by
  -- Express `quotientEntropy` purely in terms of equivalence classes on `Fin k → Bool`.
  have hcoset_eq : ∀ b : Fin k → Bool,
      cosetMass μ W₁ (Submodule.Quotient.mk (boolToRat b)) =
        cosetMass μ W₂ (Submodule.Quotient.mk (boolToRat b)) := by
    intro b; unfold cosetMass
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    have hiff : Submodule.Quotient.mk (p := W₁) (boolToRat b') = Submodule.Quotient.mk (boolToRat b) ↔
        Submodule.Quotient.mk (p := W₂) (boolToRat b') = Submodule.Quotient.mk (boolToRat b) := by
      rw [Submodule.Quotient.eq, Submodule.Quotient.eq]; exact hrel b b'
    simp only [hiff]
  -- Bijection between `boolCosets W₁` and `boolCosets W₂` induced by sending `[b]_{W₁} ↦ [b]_{W₂}`!
  have hrep : ∀ C ∈ boolCosets W₁, ∃ b : Fin k → Bool, Submodule.Quotient.mk (p := W₁) (boolToRat b) = C :=
    fun C hC => by rcases Finset.mem_image.mp hC with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
  let f : (Fin k → ℚ) ⧸ W₁ → (Fin k → ℚ) ⧸ W₂ := fun C =>
    if hC : C ∈ boolCosets W₁ then
      Submodule.Quotient.mk (p := W₂) (boolToRat (Classical.choose (hrep C hC)))
    else 0
  unfold quotientEntropy
  refine Finset.sum_bij (fun C _ => f C) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [f, dif_pos hC]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro C₁ hC₁ C₂ hC₂ hEq
    simp only [f, dif_pos hC₁, dif_pos hC₂] at hEq
    set b₁ := Classical.choose (hrep C₁ hC₁)
    set b₂ := Classical.choose (hrep C₂ hC₂)
    have hb₁ : Submodule.Quotient.mk (p := W₁) (boolToRat b₁) = C₁ := Classical.choose_spec (hrep C₁ hC₁)
    have hb₂ : Submodule.Quotient.mk (p := W₁) (boolToRat b₂) = C₂ := Classical.choose_spec (hrep C₂ hC₂)
    rw [Submodule.Quotient.eq] at hEq
    have h1 : boolToRat b₁ - boolToRat b₂ ∈ W₁ := (hrel b₂ b₁).mpr hEq
    rw [← hb₁, ← hb₂, Submodule.Quotient.eq]; exact h1
  · intro C₂ hC₂
    rcases Finset.mem_image.mp hC₂ with ⟨b, _, rfl⟩
    have hC₁ : Submodule.Quotient.mk (p := W₁) (boolToRat b) ∈ boolCosets W₁ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ b)
    refine ⟨Submodule.Quotient.mk (p := W₁) (boolToRat b), hC₁, ?_⟩
    simp only [f, dif_pos hC₁]
    have hspec := Classical.choose_spec (hrep _ hC₁)
    rw [Submodule.Quotient.eq] at hspec ⊢
    exact (hrel b _).mp hspec
  · intro C hC
    simp only [f, dif_pos hC]
    set b := Classical.choose (hrep C hC)
    have hspec : Submodule.Quotient.mk (p := W₁) (boolToRat b) = C :=
      Classical.choose_spec (hrep C hC)
    conv_lhs => rw [← hspec]
    rw [hcoset_eq]

lemma flagEnergy_eq_of_sig_eq {k r : ℕ} (S : FlagSystem k r) {W₁ W₂ : Subflag S}
    (hsig : subflagSig S W₁ = subflagSig S W₂) :
    flagEnergy S W₁ = flagEnergy S W₂ := by
  have h1 := congrArg Prod.fst hsig
  have h2 := congrArg Prod.snd hsig
  unfold flagEnergy
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    apply quotientEntropy_eq_of_rel_eq
    intro b b'
    have hEq := congrFun (congrFun (congrFun h2 j) b) b'
    simpa [subflagSig] using hEq
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hEq := congrArg Fin.val (congrFun h1 j)
    dsimp [subflagSig] at hEq
    rw [hEq]

/-- Uniform positive strict-entropy gap over all proper subflags. -/
theorem exists_strict_entropy_gap {k r : ℕ} {S : FlagSystem k r} (hS : StrictEntropyCondition S) :
    ∃ g : ℝ, 0 < g ∧ ∀ W : Subflag S, IsProperSubflag W → topEnergy S + g ≤ flagEnergy S W := by
  let Sig := (Fin r → Fin (k + 1)) × (Fin r → (Fin k → Bool) → (Fin k → Bool) → Bool)
  let realized : Finset Sig :=
    Finset.univ.filter (fun σ => ∃ W : Subflag S, IsProperSubflag W ∧ subflagSig S W = σ)
  by_cases hne : realized.Nonempty
  · let val (σ : Sig) : ℝ :=
      if hσ : σ ∈ realized then
        flagEnergy S (Classical.choose (Finset.mem_filter.mp hσ).2) - topEnergy S
      else 1
    have hval_pos : ∀ σ ∈ realized, 0 < val σ := by
      intro σ hσ
      simp only [val, dif_pos hσ]
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hσ).2
      linarith [hS.2.2 _ hspec.1]
    rcases Finset.exists_min_image realized val hne with ⟨σ₀, hσ₀, hmin⟩
    refine ⟨val σ₀, hval_pos σ₀ hσ₀, fun W hW => ?_⟩
    have hmem : subflagSig S W ∈ realized := Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hW, rfl⟩
    have hle := hmin (subflagSig S W) hmem
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hmem).2
    have heq := flagEnergy_eq_of_sig_eq S hspec.2
    simp only [val, dif_pos hmem] at hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, by norm_num, fun W hW => ?_⟩
    exfalso
    have hmem : subflagSig S W ∈ realized := Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hW, rfl⟩
    rw [hne] at hmem; simp at hmem

/-! ## 2. Full-support mixing preserving `StrictEntropyCondition` -/

lemma boolPoints_nonempty {k : ℕ} (V : Submodule ℚ (Fin k → ℚ)) :
    (boolPoints V).Nonempty := by
  refine ⟨fun _ => false, ?_⟩
  rw [mem_boolPoints]
  have h0 : boolToRat (fun _ : Fin k => false) = 0 := by funext i; simp [boolToRat]
  rw [h0]; exact Submodule.zero_mem V

/-- Uniform probability distribution on `boolPoints (S.V j.succ)`. -/
noncomputable def unifStageMeasure {k r : ℕ} (S : FlagSystem k r) (j : Fin r)
    (b : Fin k → Bool) : ℝ :=
  if b ∈ boolPoints (S.V j.succ) then ((boolPoints (S.V j.succ)).card : ℝ)⁻¹ else 0

lemma unifStageMeasure_nonneg {k r : ℕ} (S : FlagSystem k r) (j : Fin r) (b : Fin k → Bool) :
    0 ≤ unifStageMeasure S j b := by
  unfold unifStageMeasure; split_ifs <;> positivity

lemma unifStageMeasure_sum {k r : ℕ} (S : FlagSystem k r) (j : Fin r) :
    ∑ b : Fin k → Bool, unifStageMeasure S j b = 1 := by
  unfold unifStageMeasure
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((boolPoints (S.V j.succ)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (boolPoints_nonempty _))
  exact mul_inv_cancel₀ (ne_of_gt hpos)

/-- Convex mixture `(1 - t) μ + t unif` on each stage, preserving `V` and `c`. -/
noncomputable def mixFlagSystem {k r : ℕ} (S : FlagSystem k r) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : FlagSystem k r where
  V := S.V
  hV0 := S.hV0
  hV_mono := S.hV_mono
  hV_bool := S.hV_bool
  hV_sep := S.hV_sep
  c := S.c
  hc_le_one := S.hc_le_one
  hc_anti := S.hc_anti
  hc_nonneg := S.hc_nonneg
  μ := fun j b => (1 - t) * S.μ j b + t * unifStageMeasure S j b
  hμ_nonneg := fun j b =>
    add_nonneg (mul_nonneg (by linarith) (S.hμ_nonneg j b))
      (mul_nonneg ht0 (unifStageMeasure_nonneg S j b))
  hμ_supp := fun j b hne => by
    by_cases hb : boolToRat b ∈ S.V j.succ
    · exact hb
    · exfalso; apply hne
      have h1 : S.μ j b = 0 := by by_contra h0; exact hb (S.hμ_supp j b h0)
      have h2 : unifStageMeasure S j b = 0 := by
        unfold unifStageMeasure; rw [if_neg (by rwa [mem_boolPoints])]
      rw [h1, h2]; ring
  hμ_sum := fun j => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      S.hμ_sum j, unifStageMeasure_sum S j]
    ring

lemma continuous_shannonTerm : Continuous shannonTerm := by
  have hEq : shannonTerm = fun p : ℝ => Real.negMulLog (max p 0) := by
    funext p
    unfold shannonTerm Real.negMulLog
    by_cases hp : p ≤ 0
    · rw [if_pos hp, max_eq_right hp]; simp
    · rw [if_neg hp, max_eq_left (le_of_not_ge hp)]
  rw [hEq]
  exact Real.continuous_negMulLog.comp (continuous_id.max continuous_const)

/-- Small mixing with the uniform law on each stage's Boolean points gives full support
while preserving `StrictEntropyCondition`, `V`, and `c`. -/
theorem exists_fullSupport_strictEntropy {k r : ℕ} {S : FlagSystem k r}
    (hS : StrictEntropyCondition S) :
    ∃ t : ℝ, ∃ ht0 : 0 < t, ∃ ht1 : t < 1,
      let S' := mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)
      StrictEntropyCondition S' ∧
      (∀ j : Fin r, ∀ b : Fin k → Bool, boolToRat b ∈ S.V j.succ → 0 < S'.μ j b) := by
  obtain ⟨g, hg, hgap⟩ := exists_strict_entropy_gap hS
  let Sig := (Fin r → Fin (k + 1)) × (Fin r → (Fin k → Bool) → (Fin k → Bool) → Bool)
  let realized : Finset Sig :=
    Finset.univ.filter (fun σ => ∃ W : Subflag S, IsProperSubflag W ∧ subflagSig S W = σ)
  -- For each realized signature `σ`, pick a representative `W_σ : Subflag S` and show
  -- `t ↦ ∑ j, width j * quotientEntropy (μ_t j) (W_σ.W j.succ)` is continuous at `t = 0`!
  have hcont_W : ∀ W : Subflag S,
      Continuous (fun t : ℝ =>
        ∑ j : Fin r, S.width j *
          quotientEntropy (fun b => (1 - t) * S.μ j b + t * unifStageMeasure S j b) (W.W j.succ)) := by
    intro W
    refine continuous_finsetSum _ (fun j _ => continuous_const.mul ?_)
    unfold quotientEntropy
    refine continuous_finsetSum _ (fun C _ => continuous_shannonTerm.comp ?_)
    unfold cosetMass
    refine continuous_finsetSum _ (fun b _ => ?_)
    split_ifs
    · exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    · exact continuous_const
  -- For each `σ ∈ realized`, choose `δ_σ > 0` such that `|f_σ(t) - f_σ(0)| < g / 2` for `|t| < δ_σ`.
  have hball : ∀ σ (hσ : σ ∈ realized), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      let W := Classical.choose (Finset.mem_filter.mp hσ).2
      |∑ j : Fin r, S.width j *
          quotientEntropy (fun b => (1 - t) * S.μ j b + t * unifStageMeasure S j b) (W.W j.succ) -
       ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W.W j.succ)| < g / 2 := by
    intro σ hσ
    set W := Classical.choose (Finset.mem_filter.mp hσ).2
    have hc := Metric.continuousAt_iff.mp ((hcont_W W).continuousAt (x := (0 : ℝ))) (g / 2) (by linarith)
    rcases hc with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h0 := hdist (show dist t 0 < δ by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq] using h0
  choose δ hδ_pos hδ_spec using hball
  -- Take `t = min (1/2) (min_{σ ∈ realized} (δ σ / 2))`!
  let t : ℝ := if hne : realized.Nonempty then
      min (1 / 2) (realized.inf' hne (fun σ => if hσ : σ ∈ realized then δ σ hσ / 2 else 1))
    else 1 / 2
  have ht0 : 0 < t := by
    dsimp only [t]
    split_ifs with hne
    · refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro σ hσ; simp only [dif_pos hσ]; linarith [hδ_pos σ hσ]
    · norm_num
  have ht1 : t < 1 := by
    dsimp only [t]
    split_ifs with hne
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · norm_num
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · refine ⟨hS.1, hS.2.1, fun W hW => ?_⟩
    -- Note `Subflag (mixFlagSystem ...)` is literally `Subflag S`!
    let WS : Subflag S := ⟨W.W, W.hW0, W.hW_mono, W.hW_le⟩
    have hWS_prop : IsProperSubflag WS := hW
    have hmem : subflagSig S WS ∈ realized :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, WS, hWS_prop, rfl⟩
    have hne : realized.Nonempty := ⟨_, hmem⟩
    have ht_lt : |t| < δ (subflagSig S WS) hmem := by
      rw [abs_of_pos ht0]
      have h1 : t ≤ δ (subflagSig S WS) hmem / 2 := by
        dsimp only [t]; rw [dif_pos hne]
        refine le_trans (min_le_right _ _) ?_
        have hle := Finset.inf'_le (f := fun σ => if hσ : σ ∈ realized then δ σ hσ / 2 else 1) hmem
        rw [dif_pos hmem] at hle
        exact hle
      linarith [hδ_pos (subflagSig S WS) hmem]
    set W0 := Classical.choose (Finset.mem_filter.mp hmem).2
    have hW0_spec := Classical.choose_spec (Finset.mem_filter.mp hmem).2
    have hdiff := hδ_spec (subflagSig S WS) hmem t ht_lt
    have hgap0 := hgap W0 hW0_spec.1
    -- `W` and `W0` have the SAME signature, hence the SAME energy under `mixFlagSystem`!
    have hsig_eq : subflagSig (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)) W =
        subflagSig (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1))
          ⟨W0.W, W0.hW0, W0.hW_mono, W0.hW_le⟩ := hW0_spec.2.symm
    have hE_eq := flagEnergy_eq_of_sig_eq (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)) hsig_eq
    rw [hE_eq]
    have htop_eq : topEnergy (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)) = topEnergy S := rfl
    rw [htop_eq]
    have hdim_eq : ∑ j : Fin r, (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)).c j.castSucc *
        ((⟨W0.W, W0.hW0, W0.hW_mono, W0.hW_le⟩ : Subflag (mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1))).dimInc j : ℝ) =
        ∑ j : Fin r, S.c j.castSucc * (W0.dimInc j : ℝ) := rfl
    unfold flagEnergy at hgap0 ⊢
    rw [hdim_eq]
    have habs := (abs_lt.mp hdiff).1
    dsimp only [mixFlagSystem, FlagSystem.width] at hgap0 ⊢
    change -(g / 2) < _ - _ at habs
    dsimp only [FlagSystem.width] at habs
    linarith
  · intro j b hb
    dsimp only [mixFlagSystem, unifStageMeasure]
    have hb_mem : b ∈ boolPoints (S.V j.succ) := mem_boolPoints.mpr hb
    rw [if_pos hb_mem]
    have h1 : 0 ≤ (1 - t) * S.μ j b := mul_nonneg (by linarith) (S.hμ_nonneg j b)
    have h2 : 0 < t * ((boolPoints (S.V j.succ)).card : ℝ)⁻¹ :=
      mul_pos ht0 (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (boolPoints_nonempty _))))
    linarith

/-! ## 3. Universal elementary lower bound on `1 - cosetMoment` -/

lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hq : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
    have h1 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
    have h2 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) ≤ (1 - x + x ^ 2 / 2) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt hq)
    nlinarith [sq_nonneg (x ^ 2)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  linarith

lemma mul_log_sq_le_two {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (Real.log p) ^ 2 ≤ 2 := by
  set t := -Real.log p
  have ht0 : 0 ≤ t := by
    have : Real.log p ≤ 0 := Real.log_nonpos (le_of_lt hp0) hp1
    linarith
  have hp_eq : p = (Real.exp t)⁻¹ := by
    dsimp [t]; rw [Real.exp_neg, Real.exp_log hp0, inv_inv]
  have hexp_ge : t ^ 2 / 2 ≤ Real.exp t := by
    have := Real.sum_le_exp_of_nonneg ht0 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rw [show (Real.log p) ^ 2 = t ^ 2 by dsimp [t]; ring, hp_eq, inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos t)]
  linarith

/-- Universal lower bound `1 - cosetMoment S ε j W ≥ ε * quotientEntropy (S.μ j) W - 2^k * ε^2`. -/
theorem cosetMoment_taylor_lower {k r : ℕ} (S : FlagSystem k r) {ε : ℝ} (hε : 0 ≤ ε)
    (j : Fin r) (W : Submodule ℚ (Fin k → ℚ)) :
    ε * quotientEntropy (S.μ j) W - (2 ^ k : ℝ) * ε ^ 2 ≤
      1 - cosetMoment S ε j W := by
  have hsum1 : ∑ C ∈ boolCosets W, cosetMass (S.μ j) W C = 1 := by
    rw [sum_cosetMass_eq, S.hμ_sum j]
  have hrew : 1 - cosetMoment S ε j W =
      ∑ C ∈ boolCosets W, (cosetMass (S.μ j) W C - (cosetMass (S.μ j) W C) ^ (1 + ε)) := by
    unfold cosetMoment; rw [Finset.sum_sub_distrib, hsum1]
  rw [hrew]
  have hterm : ∀ C ∈ boolCosets W,
      ε * shannonTerm (cosetMass (S.μ j) W C) - ε ^ 2 ≤
        cosetMass (S.μ j) W C - (cosetMass (S.μ j) W C) ^ (1 + ε) := by
    intro C _
    set p := cosetMass (S.μ j) W C
    have hp0 : 0 ≤ p := cosetMass_nonneg (S.hμ_nonneg j) W C
    have hp1 : p ≤ 1 := cosetMass_le_one (S.hμ_nonneg j) (S.hμ_sum j) W C
    by_cases h0 : p = 0
    · rw [h0, shannonTerm_zero, Real.zero_rpow (by linarith)]
      nlinarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      set u := -ε * Real.log p
      have hu0 : 0 ≤ u := by
        have : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
        dsimp [u]; nlinarith
      have hp_rpow : p ^ (1 + ε) = p * Real.exp (-u) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_def_of_pos hp_pos]
        congr 2; dsimp [u]; ring
      rw [hp_rpow]
      have hexp := exp_neg_le_quadratic hu0
      have hml := mul_log_sq_le_two hp_pos hp1
      have h1 : p - p * Real.exp (-u) ≥ p * u - p * (u ^ 2 / 2) := by
        have := mul_le_mul_of_nonneg_left hexp hp0
        linarith
      have hu2 : p * (u ^ 2 / 2) = (ε ^ 2 / 2) * (p * (Real.log p) ^ 2) := by
        dsimp [u]; ring
      have hsh : p * u = ε * shannonTerm p := by
        dsimp [u, shannonTerm]; rw [if_neg (not_le.mpr hp_pos)]; ring
      nlinarith
  calc ε * quotientEntropy (S.μ j) W - (2 ^ k : ℝ) * ε ^ 2
      ≤ ε * quotientEntropy (S.μ j) W - ((boolCosets W).card : ℝ) * ε ^ 2 := by
        have hcard : (boolCosets W).card ≤ 2 ^ k := by
          unfold boolCosets
          refine le_trans Finset.card_image_le ?_
          simp [Fintype.card_fin]
        have hcast : ((boolCosets W).card : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hcard
        nlinarith
    _ = ∑ C ∈ boolCosets W, (ε * shannonTerm (cosetMass (S.μ j) W C) - ε ^ 2) := by
        unfold quotientEntropy
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ boolCosets W, (cosetMass (S.μ j) W C - (cosetMass (S.μ j) W C) ^ (1 + ε)) :=
        Finset.sum_le_sum hterm

lemma cosetMoment_eq_one_of_le {k r : ℕ} (S : FlagSystem k r) {ε : ℝ} (hε : 0 ≤ ε)
    {j : Fin r} {W : Submodule ℚ (Fin k → ℚ)} (hVW : S.V j.succ ≤ W) :
    cosetMoment S ε j W = 1 := by
  have hzero_mass : ∀ C ∈ boolCosets W, C ≠ 0 → cosetMass (S.μ j) W C = 0 := by
    intro C _ hne
    unfold cosetMass
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs with hb
    · by_contra hμ
      have hmem : boolToRat b ∈ W := hVW (S.hμ_supp j b hμ)
      have hC0 : C = 0 := by rw [← hb, Submodule.Quotient.mk_eq_zero]; exact hmem
      exact hne hC0
    · rfl
  have h0_mem : (0 : (Fin k → ℚ) ⧸ W) ∈ boolCosets W := by
    unfold boolCosets
    refine Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have h0 : boolToRat (fun _ : Fin k => false) = 0 := by funext i; simp [boolToRat]
    rw [h0]; exact Submodule.zero_mem W
  have hmass0 : cosetMass (S.μ j) W 0 = 1 := by
    have hsum := sum_cosetMass_eq (S.μ j) W
    rw [S.hμ_sum j] at hsum
    rw [← Finset.add_sum_erase _ _ h0_mem] at hsum
    have her : ∑ C ∈ (boolCosets W).erase 0, cosetMass (S.μ j) W C = 0 :=
      Finset.sum_eq_zero (fun C hC =>
        hzero_mass C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC))
    linarith
  unfold cosetMoment
  rw [← Finset.add_sum_erase _ _ h0_mem, hmass0, Real.one_rpow]
  have her : ∑ C ∈ (boolCosets W).erase 0, (cosetMass (S.μ j) W C) ^ (1 + ε) = 0 := by
    refine Finset.sum_eq_zero (fun C hC => ?_)
    rw [hzero_mass C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC),
      Real.zero_rpow (by linarith)]
  linarith

/-! ## 4. Finite-distribution random threshold subflag and both exponent bounds -/

lemma pivotExponent_antitone {D : ℝ} (hD : 1 < D) {s : ℕ} {pb : Fin s → ℕ}
    (hpb : Monotone pb) (hpb_nn : ∀ i : Fin s, (pb i : ℝ) ≤ Real.log D) :
    Antitone (pivotExponent D pb) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  intro a b hab
  unfold pivotExponent
  by_cases ha0 : a.1 = 0
  · rw [dif_pos ha0]
    split_ifs with hb0 hbs
    · exact le_rfl
    · have : 0 ≤ (pb ⟨b.1 - 1, by omega⟩ : ℝ) / Real.log D := by positivity
      linarith
    · norm_num
  · rw [dif_neg ha0]
    have hb0 : b.1 ≠ 0 := by omega
    rw [dif_neg hb0]
    by_cases hbs : b.1 ≤ s
    · have has : a.1 ≤ s := by omega
      rw [dif_pos has, dif_pos hbs]
      have hle : pb ⟨a.1 - 1, by omega⟩ ≤ pb ⟨b.1 - 1, by omega⟩ :=
        hpb (show (⟨a.1 - 1, by omega⟩ : Fin s) ≤ ⟨b.1 - 1, by omega⟩ by show a.1 - 1 ≤ b.1 - 1; omega)
      have hcast : (pb ⟨a.1 - 1, by omega⟩ : ℝ) ≤ (pb ⟨b.1 - 1, by omega⟩ : ℝ) := by exact_mod_cast hle
      have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hlogD)
      linarith
    · rw [dif_neg hbs]
      split_ifs with has
      · have hle := hpb_nn ⟨a.1 - 1, by omega⟩
        have : (pb ⟨a.1 - 1, by omega⟩ : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD).mpr hle
        linarith
      · exact le_rfl

/-- Clamping `t` to `[a, b]`: `clamp a b t = max a (min b t)`. -/
def clamp (a b t : ℝ) : ℝ := max a (min b t)

lemma intervalInterLen_eq_clamp_sub {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    intervalInterLen a b u v = clamp a b v - clamp a b u := by
  unfold intervalInterLen clamp
  rcases le_total v a with hva | hav
  · have hua : u ≤ a := le_trans huv hva
    have hvb : v ≤ b := le_trans hva hab
    have hub : u ≤ b := le_trans hua hab
    rw [min_eq_right hvb, min_eq_right hub, max_eq_left hva, max_eq_left hua, max_eq_left (by linarith)]
    ring
  · rcases le_total b u with hbu | hub
    · have hbv : b ≤ v := le_trans hbu huv
      have hau : a ≤ u := le_trans hab hbu
      rw [min_eq_left hbv, min_eq_left hbu, max_eq_right hab, max_eq_right hau, max_eq_left (by linarith)]
      ring
    · have hmin_v : min b v ≥ a := le_min hab hav
      have hmax_u : max a u ≤ b := max_le hab hub
      rw [max_eq_right hmin_v, min_eq_right hub]
      rcases le_total a u with hau | hua <;> rcases le_total v b with hvb | hbv
      · rw [min_eq_right hvb, max_eq_right hau, max_eq_right (by linarith)]
      · rw [min_eq_left hbv, max_eq_right hau, max_eq_right (by linarith)]
      · rw [min_eq_right hvb, max_eq_left hua, max_eq_right (by linarith)]
      · rw [min_eq_left hbv, max_eq_left hua, max_eq_right (by linarith)]

lemma sum_intervalInterLen_Ico {a b : ℝ} (hab : a ≤ b) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hanti : Antitone x) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => m₁ ≤ i.1 ∧ i.1 < m₂),
      intervalInterLen a b (x i.succ) (x i.castSucc) =
      clamp a b (x ⟨m₁, by omega⟩) - clamp a b (x ⟨m₂, by omega⟩) := by
  have hterm : ∀ i : Fin n,
      intervalInterLen a b (x i.succ) (x i.castSucc) =
        clamp a b (x i.castSucc) - clamp a b (x i.succ) := fun i =>
    intervalInterLen_eq_clamp_sub hab (hanti (show i.castSucc ≤ i.succ by show i.1 ≤ i.1 + 1; omega))
  simp_rw [hterm]
  -- Induction on `d = m₂ - m₁`!
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  revert hm₂
  induction d with
  | zero =>
    intro hm₂
    have hemp : Finset.univ.filter (fun i : Fin n => m₁ ≤ i.1 ∧ i.1 < m₁ + 0) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty]
    have hEq : (⟨m₁ + 0, by omega⟩ : Fin (n + 1)) = ⟨m₁, by omega⟩ := by ext; simp
    rw [hEq, sub_self]
  | succ d ih =>
    intro hm₂
    have hsplit : Finset.univ.filter (fun i : Fin n => m₁ ≤ i.1 ∧ i.1 < m₁ + (d + 1)) =
        insert ⟨m₁ + d, by omega⟩
          (Finset.univ.filter (fun i : Fin n => m₁ ≤ i.1 ∧ i.1 < m₁ + d)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m₁ + d, by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n => m₁ ≤ i.1 ∧ i.1 < m₁ + d) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, ih (by omega) (by omega)]
    have h1 : (⟨m₁ + d, by omega⟩ : Fin n).castSucc = ⟨m₁ + d, by omega⟩ := by ext; simp
    have h2 : (⟨m₁ + d, by omega⟩ : Fin n).succ = ⟨m₁ + (d + 1), by omega⟩ := by ext; simp; omega
    rw [h1, h2]; ring

lemma sum_intervalInterLen_all {a b : ℝ} (hab : a ≤ b) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hanti : Antitone x) (hlast : x (Fin.last n) ≤ a) (h0 : b ≤ x 0) :
    ∑ i : Fin n, intervalInterLen a b (x i.succ) (x i.castSucc) = b - a := by
  have hall : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i : Fin n => 0 ≤ i.1 ∧ i.1 < n) := by
    ext i; simp
  rw [hall, sum_intervalInterLen_Ico hab x hanti (Nat.zero_le n) le_rfl]
  have hc0 : clamp a b (x ⟨0, by omega⟩) = b := by
    change clamp a b (x 0) = b
    unfold clamp; rw [min_eq_left h0, max_eq_right hab]
  have hcl : clamp a b (x ⟨n, by omega⟩) = a := by
    change clamp a b (x (Fin.last n)) = a
    unfold clamp; rw [min_eq_right (le_trans hlast hab), max_eq_left hlast]
  rw [hc0, hcl]

lemma intervalInterLen_nonneg (a₁ b₁ a₂ b₂ : ℝ) : 0 ≤ intervalInterLen a₁ b₁ a₂ b₂ :=
  le_max_left _ _

lemma intervalInterLen_mono_left {a₁ a₁' b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₁') :
    intervalInterLen a₁' b₁ a₂ b₂ ≤ intervalInterLen a₁ b₁ a₂ b₂ := by
  unfold intervalInterLen
  apply max_le_max_left 0
  linarith [max_le_max_right a₂ ha]

lemma intervalInterLen_eq_of_le_left {a₁ a₁' b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₁') (ha₂ : a₁' ≤ a₂) :
    intervalInterLen a₁' b₁ a₂ b₂ = intervalInterLen a₁ b₁ a₂ b₂ := by
  unfold intervalInterLen
  rw [max_eq_right ha₂, max_eq_right (le_trans ha ha₂)]

lemma quotientEntropy_le_k {k : ℕ} {μ : (Fin k → Bool) → ℝ}
    (hμ0 : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1) (W : Submodule ℚ (Fin k → ℚ)) :
    quotientEntropy μ W ≤ (k : ℝ) := by
  -- Use `log x ≤ x - 1` applied to `1 / (|boolCosets W| * p_C)`:
  -- actually `shannonTerm p ≤ p * log(2^k)` via concavity of `log`, or even simpler:
  -- `∑ p_C (-log p_C) ≤ log |boolCosets W| ≤ k * log 2 ≤ k`!
  have hsum1 : ∑ C ∈ boolCosets W, cosetMass μ W C = 1 := by rw [sum_cosetMass_eq, hμ1]
  have hcard_le : (boolCosets W).card ≤ 2 ^ k := by
    unfold boolCosets; refine le_trans Finset.card_image_le ?_; simp [Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < ((boolCosets W).card : ℝ) := by
    apply Nat.cast_pos.mpr; apply Finset.card_pos.mpr
    exact ⟨Submodule.Quotient.mk (boolToRat (fun _ => false)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  -- For every `p ≥ 0` and `M > 0`: `shannonTerm p - p * log M = p * log(1 / (M * p)) ≤ p * (1/(M*p) - 1) = 1/M - p`!
  have hterm : ∀ C ∈ boolCosets W,
      shannonTerm (cosetMass μ W C) - cosetMass μ W C * Real.log ((boolCosets W).card : ℝ) ≤
        ((boolCosets W).card : ℝ)⁻¹ - cosetMass μ W C := by
    intro C _
    set p := cosetMass μ W C
    set M := ((boolCosets W).card : ℝ)
    have hp0 : 0 ≤ p := cosetMass_nonneg hμ0 W C
    by_cases h0 : p = 0
    · rw [h0, shannonTerm_zero]; simp; positivity
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (x := (M * p)⁻¹) (by positivity)
      rw [Real.log_inv, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hp_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp0
      have hsimp : p * ((M * p)⁻¹ - 1) = M⁻¹ - p := by
        field_simp [ne_of_gt hcard_pos, ne_of_gt hp_pos]
      unfold shannonTerm
      rw [if_neg (not_le.mpr hp_pos)]
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos), hsum1, sub_self] at hsum
  have hlog_le : Real.log ((boolCosets W).card : ℝ) ≤ (k : ℝ) := by
    have h1 : Real.log ((boolCosets W).card : ℝ) ≤ Real.log ((2 : ℝ) ^ k) :=
      Real.log_le_log hcard_pos (by exact_mod_cast hcard_le)
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num); linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  unfold quotientEntropy
  linarith

/-- Key random-threshold subflag energy comparison (Repair §3):
For any compatible `(W, pb)` of length `s`, let `λ_{i, j} = intervalInterLen (S.c j.succ) (S.c j.castSucc) (b_{i+1}) (b_i)`
and `P(α) = ∏_j (λ_{α j, j} / S.width j)`. Then every `α` with `P(α) > 0` defines a valid
`Subflag S`, and the expected flag energy satisfies:
`∑_α P(α) * flagEnergy S (U α) ≤ ∑_{i, j} λ_{i, j} H_{μ_j}(W_i) + ∑_{ℓ : Fin s} (1 - pb ℓ / log D)`. -/
theorem random_threshold_energy_bound {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) (hS : StrictEntropyCondition S) {h D : ℝ} (hD : 1 < D) (hh : 0 < h)
    {s : ℕ} {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)} {pb : Fin s → ℕ}
    (hcompat : isCompatibleChainBins S h D s W pb) :
    let b := pivotExponent D pb
    let lam (i : Fin (s + 1)) (j : Fin r) : ℝ :=
      intervalInterLen (S.c j.succ) (S.c j.castSucc) (b i.succ) (b i.castSucc)
    let P (α : Fin r → Fin (s + 1)) : ℝ := ∏ j : Fin r, (lam (α j) j / S.width j)
    (∀ α, 0 ≤ P α) ∧
    (∑ α : Fin r → Fin (s + 1), P α = 1) ∧
    (∀ α, 0 < P α →
      ∃ U : Subflag S,
        (∀ j : Fin r, U.W j.succ = W (α j)) ∧
        flagEnergy S U =
          ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W (α j)) +
          ∑ j : Fin r, S.c j.castSucc * (U.dimInc j : ℝ)) ∧
    (∀ f : (Fin r → Fin (s + 1)) → ℝ,
      (∀ α, 0 < P α → ∀ U : Subflag S, (∀ j : Fin r, U.W j.succ = W (α j)) → f α ≤ flagEnergy S U) →
      (∀ α, P α = 0 → f α = 0) →
      ∑ α : Fin r → Fin (s + 1), P α * f α ≤
        ∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i) +
        ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D)) := by
  intro b lam P
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hw_pos : ∀ j : Fin r, 0 < S.width j := fun j => sub_pos.mpr (hS.1 j)
  have hW_spec := (mem_validChainsFinset_iff S s W).mp hcompat.1
  let C : DiffChain S s := ⟨W, hW_spec.1, hW_spec.2.1, hW_spec.2.2⟩
  -- Every pivot `pb ℓ` lies in `stageBins (binStage (pb ℓ))`, so `b (ℓ + 1) ∈ (c_{j+1}+h, c_j] ⊆ (0, 1]`.
  have hpb_bounds : ∀ ℓ : Fin s,
      S.c (binStage S h D (pb ℓ)).succ + h < 1 - (pb ℓ : ℝ) / Real.log D ∧
      1 - (pb ℓ : ℝ) / Real.log D ≤ S.c (binStage S h D (pb ℓ)).castSucc := by
    intro ℓ
    have hmem := mem_stageBins_binStage (hcompat.2.1 ℓ)
    have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp hmem
    have hlo : (S.c (binStage S h D (pb ℓ)).succ + h) * Real.log D ≤ Real.log D - ((pb ℓ : ℝ) + 1) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsp.1
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h1
      push_cast at h1; linarith
    have hhi : Real.log D - (pb ℓ : ℝ) ≤ S.c (binStage S h D (pb ℓ)).castSucc * Real.log D := by
      have h1 := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hsp.2
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h1
      linarith
    constructor
    · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hlogD]; linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogD]; linarith
  have hpb_le_log : ∀ ℓ : Fin s, (pb ℓ : ℝ) ≤ Real.log D := by
    intro ℓ
    have h1 := (hpb_bounds ℓ).1
    have hc0 : 0 ≤ S.c (binStage S h D (pb ℓ)).succ :=
      le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have : (pb ℓ : ℝ) / Real.log D < 1 := by linarith
    exact le_of_lt ((div_lt_one hlogD).mp this)
  have hb_anti : Antitone b := pivotExponent_antitone hD hcompat.2.2.1 hpb_le_log
  have hlam_nn : ∀ i j, 0 ≤ lam i j := fun i j => intervalInterLen_nonneg _ _ _ _
  have hlam_sum : ∀ j : Fin r, ∑ i : Fin (s + 1), lam i j = S.width j := by
    intro j
    have hb0 : S.c j.castSucc ≤ b 0 := by
      have : b 0 = 1 := by unfold b pivotExponent; simp
      rw [this]; exact le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    have hblast : b (Fin.last (s + 1)) ≤ S.c j.succ := by
      have : b (Fin.last (s + 1)) = 0 := by unfold b pivotExponent; simp
      rw [this]; exact le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    exact sum_intervalInterLen_all (le_of_lt (hS.1 j)) b hb_anti hblast hb0
  have hP_nn : ∀ α, 0 ≤ P α := fun α =>
    Finset.prod_nonneg (fun j _ => div_nonneg (hlam_nn (α j) j) (le_of_lt (hw_pos j)))
  have hP_sum : ∑ α : Fin r → Fin (s + 1), P α = 1 := by
    unfold P
    rw [← Fintype.prod_sum (fun (j : Fin r) (i : Fin (s + 1)) => lam i j / S.width j)]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [← Finset.sum_div, hlam_sum j, div_self (ne_of_gt (hw_pos j))]
  -- Show any `α` with `P α > 0` defines a valid `Subflag S`!
  have hlam_pos_imp : ∀ α, 0 < P α → ∀ j : Fin r, 0 < lam (α j) j := by
    intro α hPpos j
    by_contra hle; push Not at hle
    have h0 : lam (α j) j = 0 := le_antisymm hle (hlam_nn _ _)
    have hP0 : P α = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_div])
    linarith
  have hbuild_U : ∀ α, 0 < P α →
      ∃ U : Subflag S, ∀ j : Fin r, U.W j.succ = W (α j) := by
    intro α hPpos
    have hlpos := hlam_pos_imp α hPpos
    have hα_mono : Monotone α := by
      intro j₁ j₂ hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hl1 := hlpos j₁
        have hl2 := hlpos j₂
        have h1 : S.c j₁.succ < b (α j₁).castSucc := by
          unfold lam intervalInterLen at hl1
          have : 0 < min (S.c j₁.castSucc) (b (α j₁).castSucc) - max (S.c j₁.succ) (b (α j₁).succ) := by
            by_contra hle'; push Not at hle'; rw [max_eq_left hle'] at hl1; linarith
          linarith [min_le_right (S.c j₁.castSucc) (b (α j₁).castSucc),
            le_max_left (S.c j₁.succ) (b (α j₁).succ)]
        have h2 : b (α j₂).succ < S.c j₂.castSucc := by
          unfold lam intervalInterLen at hl2
          have : 0 < min (S.c j₂.castSucc) (b (α j₂).castSucc) - max (S.c j₂.succ) (b (α j₂).succ) := by
            by_contra hle'; push Not at hle'; rw [max_eq_left hle'] at hl2; linarith
          linarith [min_le_left (S.c j₂.castSucc) (b (α j₂).castSucc),
            le_max_right (S.c j₂.succ) (b (α j₂).succ)]
        have hc_le : S.c j₂.castSucc ≤ S.c j₁.succ :=
          flag_c_antitone S (by show j₁.1 + 1 ≤ j₂.1; omega)
        have hblt : b (α j₂).succ < b (α j₁).castSucc := by linarith
        by_contra hgt; push Not at hgt
        have hle_b := hb_anti (show (α j₁).castSucc ≥ (α j₂).succ by show (α j₂).1 + 1 ≤ (α j₁).1; omega)
        linarith
    have hW_le_V : ∀ j : Fin r, W (α j) ≤ S.V j.succ := by
      intro j
      by_cases h0 : (α j).1 = 0
      · have hEq : α j = 0 := Fin.ext h0
        rw [hEq]
        change C.W 0 ≤ S.V j.succ
        rw [C.hW0, ← S.hV0]; exact flag_V_monotone S (Fin.zero_le _)
      · have hlt : (α j).1 - 1 < s := by omega
        set ℓ : Fin s := ⟨(α j).1 - 1, hlt⟩
        have hEq : α j = ℓ.succ := by ext; simp [ℓ]; omega
        rw [hEq]
        refine le_trans (hcompat.2.2.2 ℓ) (flag_V_monotone S (Nat.succ_le_succ ?_))
        -- Show `binStage S h D (pb ℓ) ≤ j`!
        have hl := hlpos j
        have h1 : S.c j.succ < b (α j).castSucc := by
          unfold lam intervalInterLen at hl
          have : 0 < min (S.c j.castSucc) (b (α j).castSucc) - max (S.c j.succ) (b (α j).succ) := by
            by_contra hle'; push Not at hle'; rw [max_eq_left hle'] at hl; linarith
          linarith [min_le_right (S.c j.castSucc) (b (α j).castSucc),
            le_max_left (S.c j.succ) (b (α j).succ)]
        have hb_eq : b (α j).castSucc = 1 - (pb ℓ : ℝ) / Real.log D := by
          unfold b pivotExponent; simp [h0, show (α j).1 ≤ s by omega, ℓ]
        rw [hb_eq] at h1
        have h2 := (hpb_bounds ℓ).2
        by_contra hgt; push Not at hgt
        change j.1 < (binStage S h D (pb ℓ)).1 at hgt
        have hc_le : S.c (binStage S h D (pb ℓ)).castSucc ≤ S.c j.succ :=
          flag_c_antitone S (by show j.1 + 1 ≤ (binStage S h D (pb ℓ)).1; omega)
        linarith
    let U : Subflag S :=
      { W := fun m => if hm : m.1 = 0 then diagSubspace k else W (α ⟨m.1 - 1, by omega⟩)
        hW0 := by simp
        hW_mono := fun j => by
          by_cases hj0 : j.1 = 0
          · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
              Nat.add_sub_cancel]
            rw [← C.hW0]; exact C.mono (Fin.zero_le _)
          · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
              Nat.add_sub_cancel]
            exact C.mono (hα_mono (show (⟨j.1 - 1, by omega⟩ : Fin r) ≤ j by show j.1 - 1 ≤ j.1; omega))
        hW_le := fun m => by
          by_cases hm : m.1 = 0
          · simp only [hm, ↓reduceDIte]
            have hEq : m = 0 := Fin.ext hm
            rw [hEq, S.hV0]
          · simp only [hm, ↓reduceDIte]
            have hEq : m = (⟨m.1 - 1, by omega⟩ : Fin r).succ := by ext; simp; omega
            conv_rhs => rw [hEq]
            exact hW_le_V ⟨m.1 - 1, by omega⟩ }
    exact ⟨U, fun j => by simp [U]⟩
  -- Compute expected dimension term `∑_α P α * (∑_j c_j * U.dimInc j) ≤ ∑_ℓ (1 - pb ℓ / log D)`!
  have hdim_exp : ∀ (α : Fin r → Fin (s + 1)) (U : Subflag S),
      (∀ j : Fin r, U.W j.succ = W (α j)) →
      ∑ j : Fin r, S.c j.castSucc * (U.dimInc j : ℝ) =
        ∑ j : Fin r, S.width j * ((α j).1 : ℝ) + S.c (Fin.last r) * ((α ⟨r - 1, by have := NeZero.pos r; omega⟩).1 : ℝ) := by
    intro α U hUW
    let g : Fin (r + 1) → ℝ := fun m => ((Module.finrank ℚ (U.W m) - 1 : ℕ) : ℝ)
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [U.hW0, finrank_diagSubspace hk]
      simp
    have hdiff : ∀ j : Fin r, (U.dimInc j : ℝ) = g j.succ - g j.castSucc := by
      intro j
      unfold Subflag.dimInc g
      have h1 : 1 ≤ Module.finrank ℚ (U.W j.castSucc) := by
        have := Submodule.finrank_mono (show diagSubspace k ≤ U.W j.castSucc by
          rw [← U.hW0]
          have hUm : Monotone U.W := by
            intro a b hab
            have aux : ∀ d : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + d < r + 1) → U.W x ≤ U.W ⟨x.1 + d, hx⟩ := by
              intro d; induction d with
              | zero => intro x _; exact le_rfl
              | succ d ih =>
                intro x hx; have hx' : x.1 + d < r + 1 := by omega
                exact le_trans (ih x hx') (U.hW_mono ⟨x.1 + d, by omega⟩)
            have hres := aux (b.1 - a.1) a (by omega)
            have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (r + 1)) = b := by
              ext; change a.1 + (b.1 - a.1) = b.1; exact Nat.add_sub_cancel' hab
            rwa [hEq] at hres
          exact hUm (Fin.zero_le _))
        rwa [finrank_diagSubspace hk] at this
      have h2 : Module.finrank ℚ (U.W j.castSucc) ≤ Module.finrank ℚ (U.W j.succ) :=
        Submodule.finrank_mono (U.hW_mono j)
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_sub (le_trans h1 h2)]; ring
    simp_rw [hdiff]
    rw [abel_summation_fin r S.c g hg0]
    have hg_succ : ∀ j : Fin r, g j.succ = ((α j).1 : ℝ) := by
      intro j
      dsimp only [g]
      rw [hUW j, C.finrank_eq hk]
      simp
    have hlast_eq : Fin.last r = (⟨r - 1, by have := NeZero.pos r; omega⟩ : Fin r).succ := by
      ext; simp; have := NeZero.pos r; omega
    rw [hlast_eq, hg_succ]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => by rw [hg_succ j]; rfl)
  -- Expected value of `∑_j S.width j * (α j).1 + c_r * (α (r-1)).1` under `P`!
  have hmarg : ∀ (j : Fin r) (φ : Fin (s + 1) → ℝ),
      ∑ α : Fin r → Fin (s + 1), P α * φ (α j) =
        ∑ i : Fin (s + 1), (lam i j / S.width j) * φ i := by
    intro j φ
    have hterm : ∀ α : Fin r → Fin (s + 1),
        P α * φ (α j) = ∏ j' : Fin r, (if j' = j then (lam (α j') j' / S.width j') * φ (α j')
          else lam (α j') j' / S.width j') := by
      intro α; unfold P
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      rw [if_pos rfl]
      have her : ∏ j' ∈ Finset.univ.erase j,
          (if j' = j then (lam (α j') j' / S.width j') * φ (α j') else lam (α j') j' / S.width j') =
          ∏ j' ∈ Finset.univ.erase j, (lam (α j') j' / S.width j') :=
        Finset.prod_congr rfl (fun j' hj' => if_neg (Finset.ne_of_mem_erase hj'))
      rw [her]; ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j' : Fin r) (i : Fin (s + 1)) =>
      if j' = j then (lam i j' / S.width j') * φ i else lam i j' / S.width j')]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h1 : ∏ j' ∈ Finset.univ.erase j,
        ∑ i : Fin (s + 1), (if j' = j then (lam i j' / S.width j') * φ i else lam i j' / S.width j') = 1 := by
      refine Finset.prod_eq_one (fun j' hj' => ?_)
      simp only [if_neg (Finset.ne_of_mem_erase hj'), ← Finset.sum_div, hlam_sum j',
        div_self (ne_of_gt (hw_pos j'))]
    rw [h1, mul_one]
    simp only [↓reduceIte]
  -- Compute `∑_j ∑_i lam i j * i + c_r * ∑_i (lam i j_last / width j_last) * i ≤ ∑_ℓ (1 - pb ℓ / log D)`!
  set jLast : Fin r := ⟨r - 1, by have := NeZero.pos r; omega⟩
  have hcharge_le :
      (∑ j : Fin r, ∑ i : Fin (s + 1), lam i j * (i.1 : ℝ)) +
      S.c (Fin.last r) * ∑ i : Fin (s + 1), (lam i jLast / S.width jLast) * (i.1 : ℝ) ≤
      ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) := by
    have hidx_sum : ∀ i : Fin (s + 1), (i.1 : ℝ) = ∑ ℓ : Fin s, if ℓ.1 < i.1 then (1 : ℝ) else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < i.1)).card = i.1 := by
        trans (Finset.range i.1).card
        · refine Finset.card_bij (fun (ℓ : Fin s) _ => ℓ.1) ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
          · intro _ _ _ _ heq; exact Fin.ext heq
          · intro n hn
            have hn' : n < i.1 := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        · exact Finset.card_range i.1
      exact_mod_cast hcard.symm
    have htail_lam : ∀ (j : Fin r) (ℓ : Fin s),
        ∑ i : Fin (s + 1), lam i j * (if ℓ.1 < i.1 then (1 : ℝ) else 0) =
          clamp (S.c j.succ) (S.c j.castSucc) (1 - (pb ℓ : ℝ) / Real.log D) - S.c j.succ := by
      intro j ℓ
      have hfilt : (∑ i : Fin (s + 1), lam i j * (if ℓ.1 < i.1 then (1 : ℝ) else 0)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) => ℓ.1 + 1 ≤ i.1 ∧ i.1 < s + 1), lam i j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hiff : ℓ.1 < i.1 ↔ ℓ.1 + 1 ≤ i.1 ∧ i.1 < s + 1 := by omega
        by_cases h' : ℓ.1 < i.1
        · rw [if_pos h', if_pos (hiff.mp h'), mul_one]
        · rw [if_neg h', if_neg (fun hh' => h' (hiff.mpr hh')), mul_zero]
      rw [hfilt, sum_intervalInterLen_Ico (le_of_lt (hS.1 j)) b hb_anti (by omega) le_rfl]
      have h1 : b ⟨ℓ.1 + 1, by omega⟩ = 1 - (pb ℓ : ℝ) / Real.log D := by
        unfold b pivotExponent; simp [show ℓ.1 + 1 ≤ s by omega]
      have h2 : clamp (S.c j.succ) (S.c j.castSucc) (b ⟨s + 1, by omega⟩) = S.c j.succ := by
        have hb0 : b ⟨s + 1, by omega⟩ = 0 := by unfold b pivotExponent; simp
        rw [hb0]; unfold clamp
        have hc0 : 0 ≤ S.c j.succ := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
        rw [min_eq_right (le_trans hc0 (le_of_lt (hS.1 j))), max_eq_left hc0]
      rw [h1, h2]
    -- Swap sums so `ℓ : Fin s` is outermost!
    have hlhs1' : (∑ j : Fin r, ∑ i : Fin (s + 1), lam i j * (i.1 : ℝ)) =
        ∑ ℓ : Fin s, ∑ j : Fin r,
          (clamp (S.c j.succ) (S.c j.castSucc) (1 - (pb ℓ : ℝ) / Real.log D) - S.c j.succ) := by
      calc (∑ j : Fin r, ∑ i : Fin (s + 1), lam i j * (i.1 : ℝ))
          = ∑ j : Fin r, ∑ ℓ : Fin s, ∑ i : Fin (s + 1), lam i j * (if ℓ.1 < i.1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp_rw [hidx_sum, Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ ℓ : Fin s, ∑ j : Fin r, ∑ i : Fin (s + 1), lam i j * (if ℓ.1 < i.1 then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun j _ => htail_lam j ℓ))
    have hlhs2 : S.c (Fin.last r) * ∑ i : Fin (s + 1), (lam i jLast / S.width jLast) * (i.1 : ℝ) =
        ∑ ℓ : Fin s, S.c (Fin.last r) *
          ((clamp (S.c jLast.succ) (S.c jLast.castSucc) (1 - (pb ℓ : ℝ) / Real.log D) - S.c jLast.succ) /
            S.width jLast) := by
      have h1 : (∑ i : Fin (s + 1), (lam i jLast / S.width jLast) * (i.1 : ℝ)) =
          (∑ i : Fin (s + 1), lam i jLast * (i.1 : ℝ)) / S.width jLast := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1]
      have h2 : (∑ i : Fin (s + 1), lam i jLast * (i.1 : ℝ)) =
          ∑ ℓ : Fin s, (clamp (S.c jLast.succ) (S.c jLast.castSucc) (1 - (pb ℓ : ℝ) / Real.log D) - S.c jLast.succ) := by
        simp_rw [hidx_sum, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun ℓ _ => htail_lam jLast ℓ)
      rw [h2, Finset.sum_div, Finset.mul_sum]
    rw [hlhs1', hlhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun ℓ _ => ?_)
    -- Now check a single pivot `ℓ` in stage `j0 := binStage S h D (pb ℓ)`!
    set x := 1 - (pb ℓ : ℝ) / Real.log D
    set j0 := binStage S h D (pb ℓ)
    have hx_gt : S.c j0.succ < x := by linarith [(hpb_bounds ℓ).1]
    have hx_le : x ≤ S.c j0.castSucc := (hpb_bounds ℓ).2
    -- Split `∑ j : Fin r, (clamp (c_{j+1}) (c_j) x - c_{j+1})`:
    -- for `j < j0`: `x ≤ c_{j0} ≤ c_{j+1}`, so `clamp - c_{j+1} = 0`!
    -- for `j = j0`: `clamp - c_{j0+1} = x - c_{j0+1}`!
    -- for `j > j0`: `c_j ≤ c_{j0+1} < x`, so `clamp - c_{j+1} = c_j - c_{j+1}`!
    have hsum_j : ∑ j : Fin r, (clamp (S.c j.succ) (S.c j.castSucc) x - S.c j.succ) =
        x - S.c (Fin.last r) := by
      have hclamp_j : ∀ j : Fin r,
          clamp (S.c j.succ) (S.c j.castSucc) x - S.c j.succ =
          min x (S.c j.castSucc) - min x (S.c j.succ) := by
        intro j
        unfold clamp
        rcases le_total x (S.c j.succ) with h1 | h1
        · have h2 : x ≤ S.c j.castSucc := le_trans h1 (le_of_lt (hS.1 j))
          rw [min_eq_right h2, max_eq_left h1, min_eq_left h2, min_eq_left h1]; ring
        · rcases le_total x (S.c j.castSucc) with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, min_eq_left h2, min_eq_right h1]
          · rw [min_eq_left h2, max_eq_right (le_of_lt (hS.1 j)), min_eq_right h2, min_eq_right h1]
      simp_rw [hclamp_j]
      -- Telescope `∑_{j : Fin r} (f j.castSucc - f j.succ) = f 0 - f (Fin.last r)`!
      have htel : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
          ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
        intro n
        induction n with
        | zero => intro f; simp
        | succ n ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          simp_rw [Fin.succ_castSucc]
          rw [ih (fun i => f i.castSucc), Fin.castSucc_zero]
          have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [h2]; ring
      rw [htel r (fun m => min x (S.c m))]
      have hmin0 : min x (S.c 0) = x :=
        min_eq_left (le_trans hx_le (flag_c_antitone S (Fin.zero_le _)))
      have hminlast : min x (S.c (Fin.last r)) = S.c (Fin.last r) :=
        min_eq_right (le_of_lt (lt_of_le_of_lt (flag_c_antitone S (Fin.le_last _)) hx_gt))
      rw [hmin0, hminlast]
    rw [hsum_j]
    -- Show `x - c_r + c_r * ((clamp c_r c_{r-1} x - c_r) / (c_{r-1} - c_r)) ≤ x`!
    -- Wait: `(clamp c_r c_{r-1} x - c_r) ≤ c_{r-1} - c_r = width jLast`, so the ratio is `≤ 1`!!
    have hcl_le : clamp (S.c jLast.succ) (S.c jLast.castSucc) x ≤ S.c jLast.castSucc := by
      unfold clamp; exact max_le (le_of_lt (hS.1 jLast)) (min_le_left _ _)
    have hrat_le : (clamp (S.c jLast.succ) (S.c jLast.castSucc) x - S.c jLast.succ) / S.width jLast ≤ 1 := by
      rw [div_le_one (hw_pos jLast)]; unfold FlagSystem.width; linarith
    have hcr_nn : 0 ≤ S.c (Fin.last r) := S.hc_nonneg
    nlinarith
  -- Assemble all four conjuncts!
  refine ⟨hP_nn, hP_sum, ?_, ?_⟩
  · intro α hPpos
    rcases hbuild_U α hPpos with ⟨U, hUW⟩
    refine ⟨U, hUW, ?_⟩
    unfold flagEnergy
    congr 1; exact Finset.sum_congr rfl (fun j _ => by rw [hUW j])
  · intro f hf hf0
    have hbound_α : ∀ α : Fin r → Fin (s + 1),
        P α * f α ≤
          P α * (∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W (α j)) +
            ∑ j : Fin r, S.width j * ((α j).1 : ℝ) +
            S.c (Fin.last r) * ((α jLast).1 : ℝ)) := by
      intro α
      by_cases hP0 : P α = 0
      · rw [hP0, zero_mul, zero_mul]
      · have hPpos : 0 < P α := lt_of_le_of_ne (hP_nn α) (Ne.symm hP0)
        rcases hbuild_U α hPpos with ⟨U, hUW⟩
        have hfU := hf α hPpos U hUW
        have hdimU := hdim_exp α U hUW
        have hEU : flagEnergy S U =
            ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W (α j)) +
            ∑ j : Fin r, S.width j * ((α j).1 : ℝ) +
            S.c (Fin.last r) * ((α jLast).1 : ℝ) := by
          unfold flagEnergy
          have hent : ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (U.W j.succ) =
              ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W (α j)) :=
            Finset.sum_congr rfl (fun j _ => by rw [hUW j])
          rw [hent, hdimU]; ring
        rw [← hEU]; exact mul_le_mul_of_nonneg_left hfU (le_of_lt hPpos)
    calc ∑ α : Fin r → Fin (s + 1), P α * f α
        ≤ ∑ α : Fin r → Fin (s + 1),
            P α * (∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W (α j)) +
              ∑ j : Fin r, S.width j * ((α j).1 : ℝ) +
              S.c (Fin.last r) * ((α jLast).1 : ℝ)) := Finset.sum_le_sum (fun α _ => hbound_α α)
      _ = (∑ j : Fin r, ∑ α : Fin r → Fin (s + 1), P α * (S.width j * quotientEntropy (S.μ j) (W (α j)))) +
          (∑ j : Fin r, ∑ α : Fin r → Fin (s + 1), P α * (S.width j * ((α j).1 : ℝ))) +
          S.c (Fin.last r) * (∑ α : Fin r → Fin (s + 1), P α * ((α jLast).1 : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · congr 1 <;> rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl (fun α _ => by ring)
      _ = (∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i)) +
          ((∑ j : Fin r, ∑ i : Fin (s + 1), lam i j * (i.1 : ℝ)) +
            S.c (Fin.last r) * ∑ i : Fin (s + 1), (lam i jLast / S.width jLast) * (i.1 : ℝ)) := by
            have h1 : ∀ j : Fin r,
                (∑ α : Fin r → Fin (s + 1), P α * (S.width j * quotientEntropy (S.μ j) (W (α j)))) =
                ∑ i : Fin (s + 1), lam i j * quotientEntropy (S.μ j) (W i) := by
              intro j
              rw [hmarg j (fun i => S.width j * quotientEntropy (S.μ j) (W i))]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              field_simp [ne_of_gt (hw_pos j)]
            have h2 : ∀ j : Fin r,
                (∑ α : Fin r → Fin (s + 1), P α * (S.width j * ((α j).1 : ℝ))) =
                ∑ i : Fin (s + 1), lam i j * (i.1 : ℝ) := by
              intro j
              rw [hmarg j (fun i => S.width j * (i.1 : ℝ))]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              field_simp [ne_of_gt (hw_pos j)]
            have h3 := hmarg jLast (fun i => (i.1 : ℝ))
            simp_rw [h1, h2, h3]
            rw [Finset.sum_comm, add_assoc]
      _ ≤ ∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i) +
          ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) := by
            linarith [hcharge_le]

/-- Stage dimension target `d_j = finrank (S.V j.succ) - 1`. -/
noncomputable def stageDim {k r : ℕ} (S : FlagSystem k r) (j : Fin r) : ℕ :=
  Module.finrank ℚ (S.V j.succ) - 1

/-- Number of pivots strictly above `S.c j.succ`: `m_j = #{ℓ : 1 - pb ℓ / log D > c_{j+1}}`. -/
noncomputable def stagePivotCount {k r : ℕ} (S : FlagSystem k r) (D : ℝ) {s : ℕ}
    (pb : Fin s → ℕ) (j : Fin r) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin s => S.c j.succ < 1 - (pb ℓ : ℝ) / Real.log D)).card

/-- **Unsaturated Regime Lower Bound (Repair §3)**:
If `∃ j, stagePivotCount S D pb j < stageDim S j`, then for small `h` and `ε`,
`momentExponent S h D ε W pb ≥ ε * (topEnergy S + g / 2)`. -/
theorem momentExponent_lower_unsaturated {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) (hS : StrictEntropyCondition S) {g : ℝ}
    (hgap : ∀ U : Subflag S, IsProperSubflag U → topEnergy S + g ≤ flagEnergy S U)
    {h D ε : ℝ} (hD : 1 < D) (hh : 0 < h) (hε0 : 0 < ε)
    (hh_small : (r : ℝ) * h * (k : ℝ) ≤ g / 4)
    (hε_small : (r : ℝ) * (2 ^ k : ℝ) * ε ≤ g / 4)
    (hh_width : ∀ j : Fin r, h < S.width j)
    {s : ℕ} {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)} {pb : Fin s → ℕ}
    (hcompat : isCompatibleChainBins S h D s W pb)
    (hunsat : ∃ j₀ : Fin r, stagePivotCount S D pb j₀ < stageDim S j₀) :
    ε * (topEnergy S + g / 2) ≤ momentExponent S h D ε W pb := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hW_spec := (mem_validChainsFinset_iff S s W).mp hcompat.1
  let C : DiffChain S s := ⟨W, hW_spec.1, hW_spec.2.1, hW_spec.2.2⟩
  obtain ⟨hP_nn, hP_sum, hU_ex, hE_bound⟩ := random_threshold_energy_bound hk hS hD hh hcompat
  set b := pivotExponent D pb
  let lam (i : Fin (s + 1)) (j : Fin r) : ℝ :=
    intervalInterLen (S.c j.succ) (S.c j.castSucc) (b i.succ) (b i.castSucc)
  let P (α : Fin r → Fin (s + 1)) : ℝ := ∏ j : Fin r, (lam (α j) j / S.width j)
  rcases hunsat with ⟨j₀, hj₀⟩
  -- For EVERY `α` with `P α > 0`, `U α` is PROPER because `(α j₀).1 ≤ stagePivotCount j₀ < stageDim j₀`!
  have hproper : ∀ α, 0 < P α → ∀ U : Subflag S, (∀ j : Fin r, U.W j.succ = W (α j)) →
      IsProperSubflag U := by
    intro α hPpos U hUW
    refine ⟨j₀.succ, lt_of_le_of_ne (U.hW_le j₀.succ) ?_⟩
    intro hEq
    have hfr_U : Module.finrank ℚ (U.W j₀.succ) = 1 + (α j₀).1 := by
      rw [hUW j₀]; exact C.finrank_eq hk (α j₀)
    have hfr_V : Module.finrank ℚ (S.V j₀.succ) = 1 + stageDim S j₀ := by
      unfold stageDim
      have h1 : 1 ≤ Module.finrank ℚ (S.V j₀.succ) := by
        have := Submodule.finrank_mono (show diagSubspace k ≤ S.V j₀.succ by
          rw [← S.hV0]; exact flag_V_monotone S (Fin.zero_le _))
        rwa [finrank_diagSubspace hk] at this
      omega
    have hα_eq : (α j₀).1 = stageDim S j₀ := by rw [hEq] at hfr_U; omega
    -- Show `(α j₀).1 ≤ stagePivotCount S D pb j₀`!
    have hlam_pos : 0 < lam (α j₀) j₀ := by
      by_contra hle; push Not at hle
      have h0 : lam (α j₀) j₀ = 0 := le_antisymm hle (intervalInterLen_nonneg _ _ _ _)
      have hP0 : P α = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [h0, zero_div])
      linarith
    have hle_cnt : (α j₀).1 ≤ stagePivotCount S D pb j₀ := by
      unfold stagePivotCount
      -- Every `ℓ : Fin s` with `ℓ.1 < (α j₀).1` has `1 - pb ℓ / log D ≥ b (α j₀).castSucc > S.c j₀.succ`!
      have hbc : S.c j₀.succ < b (α j₀).castSucc := by
        unfold lam intervalInterLen at hlam_pos
        have : 0 < min (S.c j₀.castSucc) (b (α j₀).castSucc) - max (S.c j₀.succ) (b (α j₀).succ) := by
          by_contra hle'; push Not at hle'; rw [max_eq_left hle'] at hlam_pos; linarith
        linarith [min_le_right (S.c j₀.castSucc) (b (α j₀).castSucc),
          le_max_left (S.c j₀.succ) (b (α j₀).succ)]
      have hpb_le_log : ∀ ℓ : Fin s, (pb ℓ : ℝ) ≤ Real.log D := by
        intro ℓ
        have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hcompat.2.1 ℓ))
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsp.1
        rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
          Real.log_exp] at h1
        have hc0 : 0 ≤ S.c (binStage S h D (pb ℓ)).succ :=
          le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
        have : 0 ≤ (S.c (binStage S h D (pb ℓ)).succ + h) * Real.log D := by positivity
        push_cast at h1; linarith
      have hb_anti : Antitone b := pivotExponent_antitone hD hcompat.2.2.1 hpb_le_log
      have hsub : Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < (α j₀).1) ⊆
          Finset.univ.filter (fun ℓ : Fin s => S.c j₀.succ < 1 - (pb ℓ : ℝ) / Real.log D) := by
        intro ℓ hℓ
        have hlt : ℓ.1 < (α j₀).1 := (Finset.mem_filter.mp hℓ).2
        have hle1 : (⟨ℓ.1 + 1, by omega⟩ : Fin (s + 2)) ≤ (α j₀).castSucc := by
          show ℓ.1 + 1 ≤ (α j₀).1; omega
        have hb1 : b (α j₀).castSucc ≤ b ⟨ℓ.1 + 1, by omega⟩ := hb_anti hle1
        have hbeq : b ⟨ℓ.1 + 1, by omega⟩ = 1 - (pb ℓ : ℝ) / Real.log D := by
          unfold b pivotExponent; simp [show ℓ.1 + 1 ≤ s by omega]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      have hcard_lt : (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < (α j₀).1)).card = (α j₀).1 := by
        trans (Finset.range (α j₀).1).card
        · refine Finset.card_bij (fun (ℓ : Fin s) _ => ℓ.1) ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
          · intro _ _ _ _ heq; exact Fin.ext heq
          · intro n hn
            have hn' : n < (α j₀).1 := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        · exact Finset.card_range (α j₀).1
      rw [← hcard_lt]; exact Finset.card_le_card hsub
    omega
  -- Apply `hE_bound` to `f α := if P α = 0 then 0 else topEnergy S + g`!
  have hsum_top : topEnergy S + g ≤
      ∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i) +
      ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) := by
    have h1 := hE_bound (fun α => if P α = 0 then 0 else topEnergy S + g)
      (fun α hPpos U hUW => by
        rw [if_neg (ne_of_gt hPpos)]
        exact hgap U (hproper α hPpos U hUW))
      (fun α hP0 => if_pos hP0)
    have h2 : ∑ α : Fin r → Fin (s + 1), P α * (if P α = 0 then 0 else topEnergy S + g) =
        topEnergy S + g := by
      have hterm : ∀ α, P α * (if P α = 0 then 0 else topEnergy S + g) = P α * (topEnergy S + g) := by
        intro α; by_cases h0 : P α = 0 <;> simp [h0]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hP_sum, one_mul]
    linarith
  -- Compare `lam` (untrimmed) vs `lam'` (trimmed by `h`), and `1 - cosetMoment` vs `ε * quotientEntropy`!
  let lam' (i : Fin (s + 1)) (j : Fin r) : ℝ :=
    intervalInterLen (S.c j.succ + h) (S.c j.castSucc) (b i.succ) (b i.castSucc)
  have hpb_le_log : ∀ ℓ : Fin s, (pb ℓ : ℝ) ≤ Real.log D := by
    intro ℓ
    have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hcompat.2.1 ℓ))
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsp.1
    rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at h1
    have hc0 : 0 ≤ S.c (binStage S h D (pb ℓ)).succ :=
      le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have : 0 ≤ (S.c (binStage S h D (pb ℓ)).succ + h) * Real.log D := by positivity
    push_cast at h1; linarith
  have hb_anti : Antitone b := pivotExponent_antitone hD hcompat.2.2.1 hpb_le_log
  have hlam_sum : ∀ j : Fin r, ∑ i : Fin (s + 1), lam i j = S.width j := by
    intro j
    have hb0 : S.c j.castSucc ≤ b 0 := by
      have : b 0 = 1 := by unfold b pivotExponent; simp
      rw [this]; exact le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    have hblast : b (Fin.last (s + 1)) ≤ S.c j.succ := by
      have : b (Fin.last (s + 1)) = 0 := by unfold b pivotExponent; simp
      rw [this]; exact le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    exact sum_intervalInterLen_all (le_of_lt (hS.1 j)) b hb_anti hblast hb0
  have hlam'_sum : ∀ j : Fin r, ∑ i : Fin (s + 1), lam' i j = S.width j - h := by
    intro j
    have hb0 : S.c j.castSucc ≤ b 0 := by
      have : b 0 = 1 := by unfold b pivotExponent; simp
      rw [this]; exact le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    have hblast : b (Fin.last (s + 1)) ≤ S.c j.succ + h := by
      have : b (Fin.last (s + 1)) = 0 := by unfold b pivotExponent; simp
      rw [this]; linarith [le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last j.succ))]
    have hle : S.c j.succ + h ≤ S.c j.castSucc := by unfold FlagSystem.width at hh_width; linarith [hh_width j]
    have hs1 := sum_intervalInterLen_all hle b hb_anti hblast hb0
    unfold FlagSystem.width; linarith
  -- Trimming loss: `∑_{i, j} (lam i j - lam' i j) * H_{μ_j}(W i) ≤ r * h * k`!
  have htrim_loss : (∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i)) -
      (∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * quotientEntropy (S.μ j) (W i)) ≤
      (r : ℝ) * h * (k : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin (s + 1), ((∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i)) -
            ∑ j : Fin r, lam' i j * quotientEntropy (S.μ j) (W i))
        = ∑ j : Fin r, ∑ i : Fin (s + 1), (lam i j - lam' i j) * quotientEntropy (S.μ j) (W i) := by
          simp_rw [← Finset.sum_sub_distrib, ← sub_mul]; exact Finset.sum_comm
      _ ≤ ∑ j : Fin r, ∑ i : Fin (s + 1), (lam i j - lam' i j) * (k : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => ?_))
          have hdiff_nn : 0 ≤ lam i j - lam' i j :=
            sub_nonneg.mpr (intervalInterLen_mono_left (by linarith))
          exact mul_le_mul_of_nonneg_left (quotientEntropy_le_k (S.hμ_nonneg j) (S.hμ_sum j) (W i)) hdiff_nn
      _ = ∑ j : Fin r, h * (k : ℝ) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hlam_sum j, hlam'_sum j]; ring
      _ = (r : ℝ) * h * (k : ℝ) := by simp [mul_assoc]
  -- Taylor bound on `1 - cosetMoment`:
  have htaylor : ε * (∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * quotientEntropy (S.μ j) (W i)) -
      (r : ℝ) * (2 ^ k : ℝ) * ε ^ 2 ≤
      ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * (1 - cosetMoment S ε j (W i)) := by
    have hsum_lam' : ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j ≤ (r : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin r, ∑ i : Fin (s + 1), lam' i j
          = ∑ j : Fin r, (S.width j - h) := Finset.sum_congr rfl (fun j _ => hlam'_sum j)
        _ ≤ ∑ _j : Fin r, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have h1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
            have h2 : 0 ≤ S.c j.succ := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
            unfold FlagSystem.width; linarith
        _ = (r : ℝ) := by simp
    calc ε * (∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * quotientEntropy (S.μ j) (W i)) -
          (r : ℝ) * (2 ^ k : ℝ) * ε ^ 2
        ≤ ε * (∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * quotientEntropy (S.μ j) (W i)) -
          (∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j) * ((2 ^ k : ℝ) * ε ^ 2) := by
          have : 0 ≤ (2 ^ k : ℝ) * ε ^ 2 := by positivity
          nlinarith
      _ = ∑ i : Fin (s + 1), ∑ j : Fin r,
            lam' i j * (ε * quotientEntropy (S.μ j) (W i) - (2 ^ k : ℝ) * ε ^ 2) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ ≤ ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * (1 - cosetMoment S ε j (W i)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (cosetMoment_taylor_lower S (le_of_lt hε0) j (W i))
              (intervalInterLen_nonneg _ _ _ _)))
  unfold momentExponent
  change ε * (topEnergy S + g / 2) ≤
    ε * ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) +
    ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * (1 - cosetMoment S ε j (W i))
  nlinarith

/-- Saturated-regime defect `Δ(pb) = max_j (c_j - b_{d_j})` (when `∀ j, stagePivotCount j = stageDim j`). -/
noncomputable def saturatedDelta {k r : ℕ} [NeZero r] (S : FlagSystem k r) (D : ℝ) {s : ℕ}
    (pb : Fin s → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin r =>
    S.c j.castSucc - pivotExponent D pb ⟨min (stageDim S j) (s + 1), by omega⟩)

/-- **Saturated Regime Lower Bound (Repair §3)**:
If `∀ j, stagePivotCount S D pb j = stageDim S j` (so `s = d = stageDim (r-1)`),
then for `r * 2^k * ε ≤ g / 2`:
`momentExponent S h D ε W pb ≥ ε * topEnergy S + (g * ε / 2) * saturatedDelta S D pb`. -/
theorem momentExponent_lower_saturated {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    (hk : 0 < k) (hS : StrictEntropyCondition S) {g : ℝ}
    (hgap : ∀ U : Subflag S, IsProperSubflag U → topEnergy S + g ≤ flagEnergy S U)
    {h D ε : ℝ} (hD : 1 < D) (hh : 0 < h) (hε0 : 0 < ε)
    (hε_small : (r : ℝ) * (2 ^ k : ℝ) * ε ≤ g / 2)
    {s : ℕ} {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)} {pb : Fin s → ℕ}
    (hcompat : isCompatibleChainBins S h D s W pb)
    (hsat : ∀ j : Fin r, stagePivotCount S D pb j = stageDim S j) :
    ε * topEnergy S + (g * ε / 2) * saturatedDelta S D pb ≤ momentExponent S h D ε W pb := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hW_spec := (mem_validChainsFinset_iff S s W).mp hcompat.1
  let C : DiffChain S s := ⟨W, hW_spec.1, hW_spec.2.1, hW_spec.2.2⟩
  obtain ⟨hP_nn, hP_sum, hU_ex, hE_bound⟩ := random_threshold_energy_bound hk hS hD hh hcompat
  set b := pivotExponent D pb
  let lam (i : Fin (s + 1)) (j : Fin r) : ℝ :=
    intervalInterLen (S.c j.succ) (S.c j.castSucc) (b i.succ) (b i.castSucc)
  let lam' (i : Fin (s + 1)) (j : Fin r) : ℝ :=
    intervalInterLen (S.c j.succ + h) (S.c j.castSucc) (b i.succ) (b i.castSucc)
  let P (α : Fin r → Fin (s + 1)) : ℝ := ∏ j : Fin r, (lam (α j) j / S.width j)
  have hw_pos : ∀ j : Fin r, 0 < S.width j := fun j => sub_pos.mpr (hS.1 j)
  have hpb_bounds : ∀ ℓ : Fin s,
      S.c (binStage S h D (pb ℓ)).succ + h < 1 - (pb ℓ : ℝ) / Real.log D ∧
      1 - (pb ℓ : ℝ) / Real.log D ≤ S.c (binStage S h D (pb ℓ)).castSucc := by
    intro ℓ
    have hsp := (mem_stageBins_iff hD (le_of_lt hh)).mp (mem_stageBins_binStage (hcompat.2.1 ℓ))
    have hlo : (S.c (binStage S h D (pb ℓ)).succ + h) * Real.log D ≤ Real.log D - ((pb ℓ : ℝ) + 1) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hsp.1
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h1
      push_cast at h1; linarith
    have hhi : Real.log D - (pb ℓ : ℝ) ≤ S.c (binStage S h D (pb ℓ)).castSucc * Real.log D := by
      have h1 := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hsp.2
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h1
      linarith
    exact ⟨by rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hlogD]; linarith,
      by rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogD]; linarith⟩
  have hpb_le_log : ∀ ℓ : Fin s, (pb ℓ : ℝ) ≤ Real.log D := by
    intro ℓ
    have hc0 : 0 ≤ S.c (binStage S h D (pb ℓ)).succ :=
      le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have : (pb ℓ : ℝ) / Real.log D < 1 := by linarith [(hpb_bounds ℓ).1]
    exact le_of_lt ((div_lt_one hlogD).mp this)
  have hb_anti : Antitone b := pivotExponent_antitone hD hcompat.2.2.1 hpb_le_log
  -- Key saturated structural facts for EVERY stage `j : Fin r`:
  -- (a) `1 ≤ stageDim S j ≤ s`,
  -- (b) `S.c j.succ + h < b ⟨stageDim S j, _⟩ ≤ S.c j.castSucc`,
  -- (c) `W ⟨stageDim S j, _⟩ = S.V j.succ`!
  have hdj_pos : ∀ j : Fin r, 1 ≤ stageDim S j := by
    intro j; unfold stageDim
    have h1 : Module.finrank ℚ (S.V j.castSucc) < Module.finrank ℚ (S.V j.succ) :=
      Submodule.finrank_lt_finrank_of_lt (S.hV_mono j)
    have h0 : 1 ≤ Module.finrank ℚ (S.V j.castSucc) := by
      have := Submodule.finrank_mono (show diagSubspace k ≤ S.V j.castSucc by
        rw [← S.hV0]; exact flag_V_monotone S (Fin.zero_le _))
      rwa [finrank_diagSubspace hk] at this
    omega
  have hdj_le_s : ∀ j : Fin r, stageDim S j ≤ s := by
    intro j; rw [← hsat j]; unfold stagePivotCount
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  -- Since `1 - pb ℓ / log D` is antitone in `ℓ`, the filter `{ℓ | c_{j+1} < 1 - pb ℓ / log D}`
  -- of cardinality `stageDim S j` MUST be the exact initial segment `{ℓ | ℓ.1 < stageDim S j}`!
  have hfilt_init : ∀ j : Fin r,
      Finset.univ.filter (fun ℓ : Fin s => S.c j.succ < 1 - (pb ℓ : ℝ) / Real.log D) =
        Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < stageDim S j) := by
    intro j
    set F := Finset.univ.filter (fun ℓ : Fin s => S.c j.succ < 1 - (pb ℓ : ℝ) / Real.log D)
    have hdown : ∀ ℓ₁ ℓ₂ : Fin s, ℓ₁ ≤ ℓ₂ → ℓ₂ ∈ F → ℓ₁ ∈ F := by
      intro ℓ₁ ℓ₂ hle h2
      have h2' := (Finset.mem_filter.mp h2).2
      have hpb_le : (pb ℓ₁ : ℝ) ≤ (pb ℓ₂ : ℝ) := by exact_mod_cast hcompat.2.2.1 hle
      have hdiv := div_le_div_of_nonneg_right hpb_le (le_of_lt hlogD)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hcard_F : F.card = stageDim S j := hsat j
    have hcard_I : (Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < stageDim S j)).card = stageDim S j := by
      trans (Finset.range (stageDim S j)).card
      · refine Finset.card_bij (fun (ℓ : Fin s) _ => ℓ.1) ?_ ?_ ?_
        · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
        · intro _ _ _ _ heq; exact Fin.ext heq
        · intro n hn
          have hn' : n < stageDim S j := Finset.mem_range.mp hn
          have hle := hdj_le_s j
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      · exact Finset.card_range _
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro ℓ hℓ
    by_contra hnot
    have hge : stageDim S j ≤ ℓ.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    -- Then ALL `m ≤ ℓ` (at least `stageDim S j + 1` elements!) lie in `F`, contradiction!
    have hsub : Finset.univ.filter (fun m : Fin s => m.1 ≤ ℓ.1) ⊆ F :=
      fun m hm => hdown m ℓ (Finset.mem_filter.mp hm).2 hℓ
    have hcard_le_ℓ : (Finset.univ.filter (fun m : Fin s => m.1 ≤ ℓ.1)).card = ℓ.1 + 1 := by
      trans (Finset.range (ℓ.1 + 1)).card
      · refine Finset.card_bij (fun (m : Fin s) _ => m.1) ?_ ?_ ?_
        · intro m hm; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2)
        · intro _ _ _ _ heq; exact Fin.ext heq
        · intro n hn
          have hn' : n ≤ ℓ.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      · exact Finset.card_range _
    have := Finset.card_le_card hsub; omega
  -- Hence pivot `ℓ_j := ⟨stageDim S j - 1, _⟩` satisfies `binStage (pb ℓ_j) ≤ j`,
  -- `S.c j.succ + h < b ⟨stageDim S j, _⟩ ≤ S.c j.castSucc`, and `W ⟨stageDim S j, _⟩ = S.V j.succ`!
  have hdj_props : ∀ j : Fin r,
      S.c j.succ + h < b ⟨stageDim S j, by have := hdj_le_s j; omega⟩ ∧
      b ⟨stageDim S j, by have := hdj_le_s j; omega⟩ ≤ S.c j.castSucc ∧
      W ⟨stageDim S j, by have := hdj_le_s j; omega⟩ = S.V j.succ := by
    intro j
    have hdpos := hdj_pos j
    have hdle := hdj_le_s j
    set ℓj : Fin s := ⟨stageDim S j - 1, by omega⟩
    have hℓj_in : ℓj ∈ Finset.univ.filter (fun ℓ : Fin s => S.c j.succ < 1 - (pb ℓ : ℝ) / Real.log D) := by
      rw [hfilt_init j]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ℓj]; omega⟩
    have hgt : S.c j.succ < 1 - (pb ℓj : ℝ) / Real.log D := (Finset.mem_filter.mp hℓj_in).2
    have hbst_le : binStage S h D (pb ℓj) ≤ j := by
      by_contra hgt'; push Not at hgt'
      have hc_le : S.c (binStage S h D (pb ℓj)).castSucc ≤ S.c j.succ :=
        flag_c_antitone S (by show j.1 + 1 ≤ (binStage S h D (pb ℓj)).1; omega)
      linarith [(hpb_bounds ℓj).2]
    have hb_eq : b ⟨stageDim S j, by omega⟩ = 1 - (pb ℓj : ℝ) / Real.log D := by
      unfold b pivotExponent; simp [show stageDim S j ≠ 0 by omega, hdle, ℓj]
    have hlo_h : S.c j.succ + h < b ⟨stageDim S j, by omega⟩ := by
      rw [hb_eq]
      have hc_le : S.c j.succ ≤ S.c (binStage S h D (pb ℓj)).succ :=
        flag_c_antitone S (Nat.succ_le_succ hbst_le)
      linarith [(hpb_bounds ℓj).1]
    have hhi_c : b ⟨stageDim S j, by omega⟩ ≤ S.c j.castSucc := by
      -- Either `j = 0` (trivial since `b ≤ c 0`? Wait: `b ℓj ≤ c (binStage ℓj) ≤ c 0`, and for `j > 0`,
      -- `stageDim (j-1) < stageDim j` so `ℓj` is NOT in `F (j-1)`, hence `1 - pb ℓj / log D ≤ S.c j.castSucc`!)
      by_cases hj0 : j.1 = 0
      · have hEq : j = ⟨0, NeZero.pos r⟩ := Fin.ext hj0
        have hbst0 : binStage S h D (pb ℓj) = j := le_antisymm hbst_le (by rw [hEq]; exact Fin.zero_le _)
        rw [hb_eq, ← hbst0]; exact (hpb_bounds ℓj).2
      · set jp : Fin r := ⟨j.1 - 1, by omega⟩
        have hjp_succ : jp.succ = j.castSucc := by ext; simp [jp]; omega
        have hlt_dim : stageDim S jp < stageDim S j := by
          unfold stageDim
          have hltV := Submodule.finrank_lt_finrank_of_lt (S.hV_mono j)
          rw [← hjp_succ] at hltV
          have := hdj_pos jp; unfold stageDim at this; omega
        have hnot_in : ℓj ∉ Finset.univ.filter (fun ℓ : Fin s => S.c jp.succ < 1 - (pb ℓ : ℝ) / Real.log D) := by
          rw [hfilt_init jp]; simp [ℓj]; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_in
        rw [hb_eq, ← hjp_succ]; exact hnot_in
    have hW_eq_V : W ⟨stageDim S j, by omega⟩ = S.V j.succ := by
      have hle_W : W ⟨stageDim S j, by omega⟩ ≤ S.V j.succ := by
        have hEq : (⟨stageDim S j, by omega⟩ : Fin (s + 1)) = ℓj.succ := by ext; simp [ℓj]; omega
        rw [hEq]
        exact le_trans (hcompat.2.2.2 ℓj) (flag_V_monotone S (Nat.succ_le_succ hbst_le))
      have hfr_eq : Module.finrank ℚ (W ⟨stageDim S j, by omega⟩) = Module.finrank ℚ (S.V j.succ) := by
        rw [C.finrank_eq hk]
        unfold stageDim
        have h1 : 1 ≤ Module.finrank ℚ (S.V j.succ) := by
          have := Submodule.finrank_mono (show diagSubspace k ≤ S.V j.succ by
            rw [← S.hV0]; exact flag_V_monotone S (Fin.zero_le _))
          rwa [finrank_diagSubspace hk] at this
        simp; omega
      exact Submodule.eq_of_le_of_finrank_eq hle_W hfr_eq
    exact ⟨hlo_h, hhi_c, hW_eq_V⟩
  -- Pick `j* : Fin r` achieving `Δ := saturatedDelta S D pb`!
  set Δ := saturatedDelta S D pb
  have hΔ_ex : ∃ jStar : Fin r,
      Δ = S.c jStar.castSucc - b ⟨stageDim S jStar, by have := hdj_le_s jStar; omega⟩ := by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin r => S.c j.castSucc - b ⟨min (stageDim S j) (s + 1), by omega⟩) with ⟨jStar, _, hEq⟩
    refine ⟨jStar, ?_⟩
    rw [show Δ = _ from hEq]
    congr 2; ext; simp [min_eq_left (by have := hdj_le_s jStar; omega : stageDim S jStar ≤ s + 1)]
  rcases hΔ_ex with ⟨jStar, hΔ_eq⟩
  have hΔ_ge : ∀ j : Fin r, S.c j.castSucc - b ⟨stageDim S j, by have := hdj_le_s j; omega⟩ ≤ Δ := by
    intro j
    have hle := Finset.le_sup' (f := fun j : Fin r =>
      S.c j.castSucc - b ⟨min (stageDim S j) (s + 1), by omega⟩) (Finset.mem_univ j)
    have heq_min : (⟨min (stageDim S j) (s + 1), by omega⟩ : Fin (s + 2)) =
        ⟨stageDim S j, by have := hdj_le_s j; omega⟩ := by
      ext; simp [min_eq_left (by have := hdj_le_s j; omega : stageDim S j ≤ s + 1)]
    rwa [heq_min] at hle
  -- 1. Probability of a proper `U(α)` is at least `Δ` (via `(α jStar).1 < stageDim S jStar`)!
  have hprob_proper : Δ ≤ ∑ α : Fin r → Fin (s + 1),
      if (α jStar).1 < stageDim S jStar then P α else 0 := by
    have hmarg_lt : (∑ α : Fin r → Fin (s + 1), if (α jStar).1 < stageDim S jStar then P α else 0) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) => 0 ≤ i.1 ∧ i.1 < stageDim S jStar),
          lam i jStar) / S.width jStar := by
      -- Factor via `Fintype.prod_sum`!
      have hterm : ∀ α : Fin r → Fin (s + 1),
          (if (α jStar).1 < stageDim S jStar then P α else 0) =
          ∏ j : Fin r, (if j = jStar then
            (if (α j).1 < stageDim S jStar then lam (α j) j / S.width j else 0)
            else lam (α j) j / S.width j) := by
        intro α
        by_cases hlt : (α jStar).1 < stageDim S jStar
        · rw [if_pos hlt]; unfold P
          refine Finset.prod_congr rfl (fun j _ => by by_cases hj : j = jStar <;> simp [hj, hlt])
        · rw [if_neg hlt]; symm
          exact Finset.prod_eq_zero (Finset.mem_univ jStar) (by simp [hlt])
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (j : Fin r) (i : Fin (s + 1)) =>
        if j = jStar then (if i.1 < stageDim S jStar then lam i j / S.width j else 0)
        else lam i j / S.width j)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jStar)]
      have hlam_sum : ∀ j : Fin r, ∑ i : Fin (s + 1), lam i j = S.width j := by
        intro j
        have hb0 : S.c j.castSucc ≤ b 0 := by
          have : b 0 = 1 := by unfold b pivotExponent; simp
          rw [this]; exact le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
        have hblast : b (Fin.last (s + 1)) ≤ S.c j.succ := by
          have : b (Fin.last (s + 1)) = 0 := by unfold b pivotExponent; simp
          rw [this]; exact le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
        exact sum_intervalInterLen_all (le_of_lt (hS.1 j)) b hb_anti hblast hb0
      have hrest : ∏ j ∈ Finset.univ.erase jStar,
          ∑ i : Fin (s + 1), (if j = jStar then (if i.1 < stageDim S jStar then lam i j / S.width j else 0)
            else lam i j / S.width j) = 1 := by
        refine Finset.prod_eq_one (fun j hj => ?_)
        simp only [if_neg (Finset.ne_of_mem_erase hj), ← Finset.sum_div, hlam_sum j,
          div_self (ne_of_gt (hw_pos j))]
      rw [hrest, mul_one]
      simp only [↓reduceIte]
      rw [Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => by simp)
    rw [hmarg_lt, sum_intervalInterLen_Ico (le_of_lt (hS.1 jStar)) b hb_anti (Nat.zero_le _)
      (Nat.le_succ_of_le (hdj_le_s jStar))]
    have hc0 : clamp (S.c jStar.succ) (S.c jStar.castSucc) (b ⟨0, by omega⟩) = S.c jStar.castSucc := by
      have hb0 : b ⟨0, by omega⟩ = 1 := by unfold b pivotExponent; simp
      rw [hb0]; unfold clamp
      rw [min_eq_left (le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one),
        max_eq_right (le_of_lt (hS.1 jStar))]
    have hcd : clamp (S.c jStar.succ) (S.c jStar.castSucc)
        (b ⟨stageDim S jStar, by have := hdj_le_s jStar; omega⟩) =
        b ⟨stageDim S jStar, by have := hdj_le_s jStar; omega⟩ := by
      have ⟨hlo, hhi, _⟩ := hdj_props jStar
      unfold clamp; rw [min_eq_right hhi, max_eq_right (by linarith)]
    rw [hc0, hcd, ← hΔ_eq]
    have hΔ_nn : 0 ≤ Δ := by rw [hΔ_eq]; linarith [(hdj_props jStar).2.1]
    have hw_le1 : S.width jStar ≤ 1 := by
      have h1 : S.c jStar.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
      have h2 : 0 ≤ S.c jStar.succ := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
      unfold FlagSystem.width; linarith
    exact le_div_iff₀ (hw_pos jStar) |>.mpr (by nlinarith)
  have hg_nn : 0 ≤ g := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast NeZero.pos r
    have hpos : 0 < (r : ℝ) * (2 ^ k : ℝ) * ε := by positivity
    linarith
  -- Apply `hE_bound` with `f α := if P α = 0 then 0 else topEnergy S + if (α jStar).1 < stageDim S jStar then g else 0`!
  have hsum_top : topEnergy S + g * Δ ≤
      ∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i) +
      ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) := by
    have h1 := hE_bound
      (fun α => if P α = 0 then 0 else topEnergy S + if (α jStar).1 < stageDim S jStar then g else 0)
      (fun α hPpos U hUW => by
        rw [if_neg (ne_of_gt hPpos)]
        by_cases hlt : (α jStar).1 < stageDim S jStar
        · rw [if_pos hlt]
          apply hgap U
          refine ⟨jStar.succ, lt_of_le_of_ne (U.hW_le jStar.succ) ?_⟩
          intro hEq
          have hfr_U : Module.finrank ℚ (U.W jStar.succ) = 1 + (α jStar).1 := by
            rw [hUW jStar]; exact C.finrank_eq hk (α jStar)
          have hfr_V : Module.finrank ℚ (S.V jStar.succ) = 1 + stageDim S jStar := by
            unfold stageDim
            have h1' : 1 ≤ Module.finrank ℚ (S.V jStar.succ) := by
              have := Submodule.finrank_mono (show diagSubspace k ≤ S.V jStar.succ by
                rw [← S.hV0]; exact flag_V_monotone S (Fin.zero_le _))
              rwa [finrank_diagSubspace hk] at this
            omega
          rw [hEq] at hfr_U; omega
        · rw [if_neg hlt, add_zero]
          by_cases hpU : IsProperSubflag U
          · linarith [hgap U hpU]
          · have hU_eq : ∀ m : Fin (r + 1), U.W m = S.V m := by
              intro m; by_contra hne
              exact hpU ⟨m, lt_of_le_of_ne (U.hW_le m) hne⟩
            have hU_eq_top : U = S.topSubflag := by
              cases U; simp only [FlagSystem.topSubflag]; congr; funext m; exact hU_eq m
            rw [hU_eq_top, flagEnergy_top])
      (fun α hP0 => if_pos hP0)
    have h2 : ∑ α : Fin r → Fin (s + 1),
        P α * (if P α = 0 then 0 else topEnergy S + if (α jStar).1 < stageDim S jStar then g else 0) =
        topEnergy S + g * (∑ α : Fin r → Fin (s + 1), if (α jStar).1 < stageDim S jStar then P α else 0) := by
      have hterm : ∀ α,
          P α * (if P α = 0 then 0 else topEnergy S + if (α jStar).1 < stageDim S jStar then g else 0) =
          P α * topEnergy S + g * (if (α jStar).1 < stageDim S jStar then P α else 0) := by
        intro α
        by_cases h0 : P α = 0
        · simp [h0]
        · rw [if_neg h0]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum, one_mul, ← Finset.mul_sum]
    rw [h2] at h1
    nlinarith
  -- 2. For every `j : Fin r`:
  --   - if `i.1 ≥ stageDim S j`, `S.V j.succ ≤ W i`, so `quotientEntropy = 0` AND `1 - cosetMoment = 0`!
  --   - if `i.1 < stageDim S j`, `b i.succ ≥ b ⟨stageDim S j, _⟩ > S.c j.succ + h`, so `lam' i j = lam i j`,
  --     AND `∑_{i < stageDim S j} lam' i j = S.c j.castSucc - b ⟨stageDim S j, _⟩ ≤ Δ`!
  have hzero_ge : ∀ (j : Fin r) (i : Fin (s + 1)), stageDim S j ≤ i.1 →
      quotientEntropy (S.μ j) (W i) = 0 ∧ 1 - cosetMoment S ε j (W i) = 0 := by
    intro j i hi
    have hVW : S.V j.succ ≤ W i := by
      rw [← (hdj_props j).2.2]
      exact C.mono (show (⟨stageDim S j, by have := hdj_le_s j; omega⟩ : Fin (s + 1)) ≤ i from hi)
    exact ⟨quotientEntropy_eq_zero_of_le hVW (S.hμ_supp j) (S.hμ_sum j),
      by rw [cosetMoment_eq_one_of_le S (le_of_lt hε0) hVW, sub_self]⟩
  have hlam_eq_lt : ∀ (j : Fin r) (i : Fin (s + 1)), i.1 < stageDim S j →
      lam' i j = lam i j := by
    intro j i hi
    have hle_b : b ⟨stageDim S j, by have := hdj_le_s j; omega⟩ ≤ b i.succ :=
      hb_anti (show i.succ ≤ ⟨stageDim S j, by have := hdj_le_s j; omega⟩ by
        show i.1 + 1 ≤ stageDim S j; omega)
    exact intervalInterLen_eq_of_le_left (by linarith) (le_trans (le_of_lt (hdj_props j).1) hle_b)
  have hsum_active : ∀ j : Fin r,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) => i.1 < stageDim S j), lam i j ≤ Δ := by
    intro j
    have hrew : Finset.univ.filter (fun i : Fin (s + 1) => i.1 < stageDim S j) =
        Finset.univ.filter (fun i : Fin (s + 1) => 0 ≤ i.1 ∧ i.1 < stageDim S j) := by
      ext i; simp
    rw [hrew, sum_intervalInterLen_Ico (le_of_lt (hS.1 j)) b hb_anti (Nat.zero_le _)
      (Nat.le_succ_of_le (hdj_le_s j))]
    have hc0 : clamp (S.c j.succ) (S.c j.castSucc) (b ⟨0, by omega⟩) = S.c j.castSucc := by
      have hb0 : b ⟨0, by omega⟩ = 1 := by unfold b pivotExponent; simp
      rw [hb0]; unfold clamp
      rw [min_eq_left (le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one),
        max_eq_right (le_of_lt (hS.1 j))]
    have hcd : clamp (S.c j.succ) (S.c j.castSucc)
        (b ⟨stageDim S j, by have := hdj_le_s j; omega⟩) =
        b ⟨stageDim S j, by have := hdj_le_s j; omega⟩ := by
      have ⟨hlo, hhi, _⟩ := hdj_props j
      unfold clamp; rw [min_eq_right hhi, max_eq_right (by linarith)]
    rw [hc0, hcd]; exact hΔ_ge j
  -- Now compare `∑_{i, j} lam' i j * (1 - cosetMoment)` with `ε * ∑_{i, j} lam i j * H - r * 2^k * ε^2 * Δ`!
  have htaylor_sat :
      ε * (∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i)) -
        (r : ℝ) * (2 ^ k : ℝ) * ε ^ 2 * Δ ≤
      ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * (1 - cosetMoment S ε j (W i)) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => lam' i j * (1 - cosetMoment S ε j (W i)))]
    have hper_j : ∀ j : Fin r,
        ε * (∑ i : Fin (s + 1), lam i j * quotientEntropy (S.μ j) (W i)) -
          (2 ^ k : ℝ) * ε ^ 2 * Δ ≤
        ∑ i : Fin (s + 1), lam' i j * (1 - cosetMoment S ε j (W i)) := by
      intro j
      have hterm : ∀ i : Fin (s + 1),
          ε * (lam i j * quotientEntropy (S.μ j) (W i)) -
            (if i.1 < stageDim S j then lam i j * ((2 ^ k : ℝ) * ε ^ 2) else 0) ≤
          lam' i j * (1 - cosetMoment S ε j (W i)) := by
        intro i
        by_cases hi : i.1 < stageDim S j
        · rw [if_pos hi, hlam_eq_lt j i hi]
          have ht := cosetMoment_taylor_lower S (le_of_lt hε0) j (W i)
          have hnn := intervalInterLen_nonneg (S.c j.succ) (S.c j.castSucc) (b i.succ) (b i.castSucc)
          nlinarith
        · rw [if_neg hi, sub_zero]
          have ⟨hH0, hM0⟩ := hzero_ge j i (Nat.le_of_not_lt hi)
          rw [hH0, hM0]; ring_nf; exact le_rfl
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_mul] at hsum
      have hact := hsum_active j
      have hc0 : 0 ≤ (2 ^ k : ℝ) * ε ^ 2 := by positivity
      nlinarith
    have hsum_j := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hper_j j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_j
    linarith
  have hΔ_nn : 0 ≤ Δ := by rw [hΔ_eq]; linarith [(hdj_props jStar).2.1]
  have hmul_top : ε * (topEnergy S + g * Δ) ≤
      ε * (∑ i : Fin (s + 1), ∑ j : Fin r, lam i j * quotientEntropy (S.μ j) (W i) +
        ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D)) :=
    mul_le_mul_of_nonneg_left hsum_top (le_of_lt hε0)
  have hquad : (r : ℝ) * (2 ^ k : ℝ) * ε ^ 2 * Δ ≤ (g * ε / 2) * Δ := by
    have h1 : (r : ℝ) * (2 ^ k : ℝ) * ε ^ 2 ≤ g * ε / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hΔ_nn
  unfold momentExponent
  change ε * topEnergy S + (g * ε / 2) * Δ ≤
    ε * ∑ ℓ : Fin s, (1 - (pb ℓ : ℝ) / Real.log D) +
    ∑ i : Fin (s + 1), ∑ j : Fin r, lam' i j * (1 - cosetMoment S ε j (W i))
  linarith

end EqualSumsRandomSets
