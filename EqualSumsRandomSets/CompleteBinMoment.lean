import EqualSumsRandomSets.CompleteBinCondMoment

/-!
# Complete-Bin Moment Estimate (Repair §2 of `04_条件概率修补.pdf`, Equation (1))

Averages `cond_moment_bound` independently across complete bins under `fgkMeasure`
to prove `complete_bin_moment_estimate`:

`∫ ω in goodEvent S h D, sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure`
`  ≤ C(d, r) * ∑_{s ≤ d} ∑_{(W, pb) ∈ compatiblePairs S h D s} D ^ (-momentExponent S h D ε W pb)`.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

section MomentEstimate

variable {k r : ℕ} (S : FlagSystem k r) (h D : ℝ)

/-- Interval intersection length `|(a₁, b₁] ∩ (a₂, b₂]| = max 0 (min b₁ b₂ - max a₁ a₂)`. -/
def intervalInterLen (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  max 0 (min b₁ b₂ - max a₁ a₂)

/-- Exterior pivot log-scales `b_0 = 1, b_1, ..., b_s, b_{s+1} = 0` from `pb : Fin s → ℕ`. -/
noncomputable def pivotExponent (D : ℝ) {s : ℕ} (pb : Fin s → ℕ) (i : Fin (s + 2)) : ℝ :=
  if h0 : i.1 = 0 then 1
  else if hs : i.1 ≤ s then 1 - (pb ⟨i.1 - 1, by omega⟩ : ℝ) / Real.log D
  else 0

/-- The exact exponent `E(1 + ε, W, b)` from `04_条件概率修补.pdf` §2 eq. (1). -/
noncomputable def momentExponent {k r : ℕ} (S : FlagSystem k r) (h D ε : ℝ) {s : ℕ}
    (W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) (pb : Fin s → ℕ) : ℝ :=
  ε * (∑ i : Fin s, (1 - (pb i : ℝ) / Real.log D)) +
  ∑ i : Fin (s + 1), ∑ j : Fin r,
    intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
      (pivotExponent D pb i.succ) (pivotExponent D pb i.castSucc) *
      (1 - cosetMoment S ε j (W i))

/-- Count of non-pivot bins in `stageBins j` with active index `i`:
at least `|I_j ∩ G_i| * log D - 3`. -/
lemma nonpivot_bin_count_ge (hD : 1 < D) (hh : 0 < h) {s : ℕ}
    {pb : Fin s → ℕ} (hpb_mono : Monotone pb)
    (j : Fin r) (i : Fin (s + 1)) :
    intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
        (pivotExponent D pb i.succ) (pivotExponent D pb i.castSucc) * Real.log D - 3 ≤
      (((stageBins S h D j \ pivotBinSet pb).filter
        (fun q => activeSubspaceIdx pb q = i)).card : ℝ) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  set L := max (1 - S.c j.castSucc) (1 - pivotExponent D pb i.castSucc)
  set R := min (1 - (S.c j.succ + h)) (1 - pivotExponent D pb i.succ)
  have hlen_eq : intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
      (pivotExponent D pb i.succ) (pivotExponent D pb i.castSucc) = max 0 (R - L) := by
    unfold intervalInterLen; congr 1
    have h1 : 1 - max (S.c j.succ + h) (pivotExponent D pb i.succ) = R := by
      dsimp [R]
      rcases le_total (S.c j.succ + h) (pivotExponent D pb i.succ) with hle | hle
      · rw [max_eq_right hle, min_eq_right (by linarith)]
      · rw [max_eq_left hle, min_eq_left (by linarith)]
    have h2 : 1 - min (S.c j.castSucc) (pivotExponent D pb i.castSucc) = L := by
      dsimp [L]
      rcases le_total (S.c j.castSucc) (pivotExponent D pb i.castSucc) with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith)]
      · rw [min_eq_right hle, max_eq_right (by linarith)]
    linarith
  rw [hlen_eq]
  by_cases hRL : (R - L) * Real.log D ≤ 3
  · have hlhs : max 0 (R - L) * Real.log D - 3 ≤ 0 := by
      by_cases h0 : R - L ≤ 0
      · rw [max_eq_left h0]; linarith
      · push Not at h0; rw [max_eq_right (le_of_lt h0)]; linarith
    exact le_trans hlhs (Nat.cast_nonneg _)
  · push Not at hRL
    have hRLpos : 0 < R - L := by nlinarith
    rw [max_eq_right (le_of_lt hRLpos)]
    have hL_nn : 0 ≤ L := by
      have h1 : 0 ≤ 1 - S.c j.castSucc := by
        have := flag_c_antitone S (Fin.zero_le j.castSucc); linarith [S.hc_le_one]
      exact le_trans h1 (le_max_left _ _)
    have hR1_pos : 0 ≤ R * Real.log D - 1 := by
      have : 0 ≤ L * Real.log D := mul_nonneg hL_nn (le_of_lt hlogD); linarith
    let a := Nat.floor (L * Real.log D) + 1
    let b := Nat.floor (R * Real.log D - 1)
    have hsub : Finset.Ico a b ⊆
        (stageBins S h D j \ pivotBinSet pb).filter (fun q => activeSubspaceIdx pb q = i) := by
      intro q hq; rw [Finset.mem_Ico] at hq
      have hq_gt : L * Real.log D < (q : ℝ) := by
        have := Nat.lt_floor_add_one (L * Real.log D)
        have h1 : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
        dsimp [a] at h1; push_cast at h1; linarith
      have hq_lt : (q : ℝ) + 1 < R * Real.log D := by
        have h1 : (q : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hq.2
        have h2 : (b : ℝ) ≤ R * Real.log D - 1 := Nat.floor_le hR1_pos
        linarith
      have hq_stage : q ∈ stageBins S h D j := by
        rw [mem_stageBins_iff hD (le_of_lt hh)]
        have h1 : (1 - S.c j.castSucc) * Real.log D < (q : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hlogD)) hq_gt
        have h2 : (q : ℝ) + 1 < (1 - (S.c j.succ + h)) * Real.log D :=
          lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogD))
        constructor
        · rw [Real.rpow_def_of_pos (by linarith),
            show D * Real.exp (-((q + 1 : ℕ) : ℝ)) = Real.exp (Real.log D - ((q + 1 : ℕ) : ℝ)) by
              rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_neg, div_eq_mul_inv]]
          apply Real.exp_le_exp.mpr; push_cast; linarith
        · rw [Real.rpow_def_of_pos (by linarith),
            show D * Real.exp (-(q : ℝ)) = Real.exp (Real.log D - (q : ℝ)) by
              rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_neg, div_eq_mul_inv]]
          apply Real.exp_le_exp.mpr; linarith
      have hlt_pb : ∀ ℓ : Fin s, ℓ.1 < i.1 → pb ℓ < q := by
        intro ℓ hℓ
        have hi0 : i.1 ≠ 0 := by omega
        have hi_le : i.1 ≤ s := by omega
        have hpi : pivotExponent D pb i.castSucc = 1 - (pb ⟨i.1 - 1, by omega⟩ : ℝ) / Real.log D := by
          unfold pivotExponent; simp [hi0, hi_le]
        have h1 : (1 - pivotExponent D pb i.castSucc) * Real.log D < (q : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hlogD)) hq_gt
        rw [hpi] at h1
        have h2 : (pb ⟨i.1 - 1, by omega⟩ : ℝ) < (q : ℝ) := by
          have : (1 - (1 - (pb ⟨i.1 - 1, by omega⟩ : ℝ) / Real.log D)) * Real.log D =
              (pb ⟨i.1 - 1, by omega⟩ : ℝ) := by field_simp [ne_of_gt hlogD]; ring
          linarith
        have h3 : pb ⟨i.1 - 1, by omega⟩ < q := by exact_mod_cast h2
        exact lt_of_le_of_lt (hpb_mono (show ℓ ≤ ⟨i.1 - 1, by omega⟩ by show ℓ.1 ≤ i.1 - 1; omega)) h3
      have hgt_pb : ∀ ℓ : Fin s, i.1 ≤ ℓ.1 → q < pb ℓ := by
        intro ℓ hℓ
        have hpi : pivotExponent D pb i.succ = 1 - (pb ⟨i.1, by omega⟩ : ℝ) / Real.log D := by
          unfold pivotExponent; simp [show i.1 < s by omega]
        have h1 : (q : ℝ) + 1 < (1 - pivotExponent D pb i.succ) * Real.log D :=
          lt_of_lt_of_le hq_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogD))
        rw [hpi] at h1
        have h2 : (q : ℝ) + 1 < (pb ⟨i.1, by omega⟩ : ℝ) := by
          have : (1 - (1 - (pb ⟨i.1, by omega⟩ : ℝ) / Real.log D)) * Real.log D =
              (pb ⟨i.1, by omega⟩ : ℝ) := by field_simp [ne_of_gt hlogD]; ring
          linarith
        have hq_lt' : (q : ℝ) < (pb ⟨i.1, by omega⟩ : ℝ) := by linarith
        have h3 : q < pb ⟨i.1, by omega⟩ := by exact_mod_cast hq_lt'
        exact lt_of_lt_of_le h3 (hpb_mono (show ⟨i.1, by omega⟩ ≤ ℓ from hℓ))
      have hq_not_piv : q ∉ pivotBinSet pb := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨ℓ, _, hEq⟩
        by_cases hℓ : ℓ.1 < i.1
        · have := hlt_pb ℓ hℓ; omega
        · have := hgt_pb ℓ (by omega); omega
      have hidx : activeSubspaceIdx pb q = i := by
        unfold activeSubspaceIdx; ext; simp only
        have hset : Finset.univ.filter (fun ℓ : Fin s => pb ℓ < q) =
            Finset.univ.filter (fun ℓ : Fin s => ℓ.1 < i.1) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; by_contra hge; have := hgt_pb ℓ (by omega); omega
          · exact hlt_pb ℓ
        rw [hset]
        trans (Finset.range i.1).card
        · refine Finset.card_bij (fun (ℓ : Fin s) _ => ℓ.1) ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2
          · intro _ _ _ _ heq; exact Fin.ext heq
          · intro n hn
            have hn' : n < i.1 := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        · exact Finset.card_range i.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq_stage, hq_not_piv⟩, hidx⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard_le
    have hab : a ≤ b := by
      have h2 : (Nat.floor (L * Real.log D) : ℝ) + 1 ≤ R * Real.log D - 1 := by
        have := Nat.floor_le (mul_nonneg hL_nn (le_of_lt hlogD)); linarith
      exact Nat.le_floor (by push_cast [a]; exact h2)
    have hcast : ((b - a : ℕ) : ℝ) ≤
        (((stageBins S h D j \ pivotBinSet pb).filter
          (fun q => activeSubspaceIdx pb q = i)).card : ℝ) := by exact_mod_cast hcard_le
    rw [Nat.cast_sub hab] at hcast
    have hb_gt : R * Real.log D - 2 < (b : ℝ) := by
      have := Nat.sub_one_lt_floor (R * Real.log D - 1); dsimp [b]; linarith
    have ha_le : (a : ℝ) ≤ L * Real.log D + 1 := by
      have := Nat.floor_le (mul_nonneg hL_nn (le_of_lt hlogD)); dsimp [a]; push_cast; linarith
    linarith

/-- Single-bin probability weight identity: for any `J ⊆ {2, 3, ...}` and any `B ⊆ J`,
`∏_{a ∈ J} fgkCoordProbR a (decide (a ∈ B)) = (∏_{a ∈ J} (1 - 1/a)) * subsetOdds B`. -/
lemma prod_fgkCoordProbR_eq_empty_mul_odds {J B : Finset ℕ}
    (hJ : ∀ a ∈ J, 2 ≤ a) (hBJ : B ⊆ J) :
    (∏ a : J, fgkCoordProbR a.1 (decide (a.1 ∈ B))) =
      (∏ a ∈ J, (1 - (a : ℝ)⁻¹)) * subsetOdds B := by
  have h1 : ∀ a ∈ J, fgkCoordProbR a (decide (a ∈ B)) =
      (1 - (a : ℝ)⁻¹) * (if a ∈ B then oddsWeight a else 1) := by
    intro a ha
    have ha2 := hJ a ha
    have ha0 : a ≠ 0 := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have ha_sub_pos : (0 : ℝ) < (a : ℝ) - 1 := by
      have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
      linarith
    by_cases hmem : a ∈ B
    · simp only [hmem, decide_true, ite_true, fgkCoordProbR, ha0, ite_false, oddsWeight]
      field_simp [ne_of_gt ha_pos, ne_of_gt ha_sub_pos]
    · simp [hmem, fgkCoordProbR, ha0]
  calc (∏ a : J, fgkCoordProbR a.1 (decide (a.1 ∈ B)))
      = ∏ a ∈ J, fgkCoordProbR a (decide (a ∈ B)) :=
        Finset.prod_coe_sort J (fun a => fgkCoordProbR a (decide (a ∈ B)))
    _ = ∏ a ∈ J, ((1 - (a : ℝ)⁻¹) * (if a ∈ B then oddsWeight a else 1)) :=
        Finset.prod_congr rfl h1
    _ = (∏ a ∈ J, (1 - (a : ℝ)⁻¹)) * ∏ a ∈ J, (if a ∈ B then oddsWeight a else 1) :=
        Finset.prod_mul_distrib
    _ = (∏ a ∈ J, (1 - (a : ℝ)⁻¹)) * subsetOdds B := by
        congr 1; unfold subsetOdds
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBJ]

/-- Bijection between subsets of `J` grouped by cardinality and Boolean functions `J → Bool`. -/
noncomputable def singleBinEquiv (J : Finset ℕ) :
    (Σ m : Fin (J.card + 1), {B : Finset ℕ // B ∈ J.powersetCard m.1}) ≃ (J → Bool) :=
  Equiv.ofBijective (fun p a => decide (a.1 ∈ p.2.1))
    ⟨by
      rintro ⟨m₁, ⟨B₁, hB₁⟩⟩ ⟨m₂, ⟨B₂, hB₂⟩⟩ hEq
      have hBJ₁ : B₁ ⊆ J := (Finset.mem_powersetCard.mp hB₁).1
      have hBJ₂ : B₂ ⊆ J := (Finset.mem_powersetCard.mp hB₂).1
      have hB : B₁ = B₂ := by
        ext a
        by_cases ha : a ∈ J
        · have h := congrFun hEq ⟨a, ha⟩
          simpa using h
        · exact ⟨fun h1 => absurd (hBJ₁ h1) ha, fun h2 => absurd (hBJ₂ h2) ha⟩
      have hm : m₁ = m₂ := by
        ext
        rw [← (Finset.mem_powersetCard.mp hB₁).2, ← (Finset.mem_powersetCard.mp hB₂).2, hB]
      subst hm
      congr 1; exact Subtype.ext hB,
    by
      intro f
      let B := J.filter (fun a => if ha : a ∈ J then f ⟨a, ha⟩ else false)
      refine ⟨⟨⟨B.card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
        ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩⟩, ?_⟩
      funext a; simp [B, a.2]⟩

/-- Single-bin `binZ`-weighted sum equals `fgkMeasure` integral of any function of `binCount J`. -/
lemma sum_binZ_mul_eq_integral {J : Finset ℕ} (hJ : ∀ a ∈ J, 2 ≤ a) (φ : ℕ → ℝ) :
    (∑ m : Fin (J.card + 1), (∏ a ∈ J, (1 - (a : ℝ)⁻¹)) * binZ J m.1 * φ m.1) =
      ∫ ω, φ (binCount J ω) ∂fgkMeasure := by
  have hLHS_int := fgk_integral_restrict J
    (fun f => φ (Finset.univ.filter (fun a : J => f a)).card)
  have hfun_eq : (fun ω : ℕ → Bool => φ (binCount J ω)) =
      (fun ω => φ (Finset.univ.filter (fun a : J => J.restrict ω a)).card) := by
    ext ω; congr 1; unfold binCount
    refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro _ _ _ _ heq; exact congrArg Subtype.val heq
    · intro x hx; exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  rw [hfun_eq, hLHS_int, ← Equiv.sum_comp (singleBinEquiv J), Fintype.sum_sigma]
  symm
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hterm : ∀ B : {B : Finset ℕ // B ∈ J.powersetCard m.1},
      (∏ a : J, fgkCoordProbR a.1 (singleBinEquiv J ⟨m, B⟩ a)) *
        φ (Finset.univ.filter (fun a : J => singleBinEquiv J ⟨m, B⟩ a)).card =
      ((∏ a ∈ J, (1 - (a : ℝ)⁻¹)) * subsetOdds B.1) * φ m.1 := by
    intro B
    have hBJ : B.1 ⊆ J := (Finset.mem_powersetCard.mp B.2).1
    have hBcard : B.1.card = m.1 := (Finset.mem_powersetCard.mp B.2).2
    have hcard : (Finset.univ.filter (fun a : J => decide (a.1 ∈ B.1))).card = m.1 := by
      trans B.1.card
      · refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha; exact of_decide_eq_true (Finset.mem_filter.mp ha).2
        · intro _ _ _ _ heq; exact Subtype.ext heq
        · intro a ha
          exact ⟨⟨a, hBJ ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ha⟩, rfl⟩
      · exact hBcard
    change (∏ a : J, fgkCoordProbR a.1 (decide (a.1 ∈ B.1))) *
        φ (Finset.univ.filter (fun a : J => decide (a.1 ∈ B.1))).card = _
    rw [prod_fgkCoordProbR_eq_empty_mul_odds hJ hBJ, hcard]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2; unfold binZ
  exact Finset.sum_coe_sort (J.powersetCard m.1) subsetOdds

/-- Bounded bin counts `hc : allBins → Fin (|J_q| + 1)`. -/
abbrev BoundedCounts {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) :=
  ∀ q : {q : ℕ // q ∈ allBins S h D}, Fin ((logBin D q.1).card + 1)

/-- View a `BoundedCounts` as a `BinCounts`. -/
def hcNat {k r : ℕ} {S : FlagSystem k r} {h D : ℝ} (hc : BoundedCounts S h D) : BinCounts S h D :=
  fun q => (hc q).1

/-- Bijection between `(Σ hc, BinConfig hc)` and `retainedDomain S h D → Bool`. -/
noncomputable def allBinsEquiv (hD : 0 ≤ D) :
    (Σ hc : BoundedCounts S h D, BinConfig S h D (hcNat hc)) ≃ (retainedDomain S h D → Bool) :=
  Equiv.ofBijective (fun ⟨_, B⟩ a => decide (a.1 ∈ configUnion S h D B))
    ⟨by
      rintro ⟨hc₁, B₁⟩ ⟨hc₂, B₂⟩ hEq
      have hB_eq : ∀ q : {q : ℕ // q ∈ allBins S h D}, (B₁ q).1 = (B₂ q).1 := by
        intro q; ext a
        by_cases ha : a ∈ logBin D q.1
        · have haI : a ∈ retainedDomain S h D := Finset.mem_biUnion.mpr ⟨q.1, q.2, ha⟩
          have hfun := congrFun hEq ⟨a, haI⟩
          have hiff : a ∈ configUnion S h D B₁ ↔ a ∈ configUnion S h D B₂ := by simpa using hfun
          have hmem : ∀ {hc : BinCounts S h D} (B : BinConfig S h D hc),
              a ∈ configUnion S h D B ↔ a ∈ (B q).1 := by
            intro hc B
            constructor
            · intro haU
              rcases Finset.mem_biUnion.mp haU with ⟨q', _, haq'⟩
              have hqEq : q' = q := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (logBin_disjoint hD (fun h0 => hne (Subtype.ext h0)))
                  (binConfig_subset B q' haq') ha
              rwa [hqEq] at haq'
            · exact fun haB => Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, haB⟩
          rwa [← hmem B₁, ← hmem B₂]
        · exact ⟨fun h1 => absurd (binConfig_subset B₁ q h1) ha,
            fun h2 => absurd (binConfig_subset B₂ q h2) ha⟩
      have hhc : hc₁ = hc₂ := by
        funext q; ext
        change (hcNat hc₁ q) = (hcNat hc₂ q)
        rw [← binConfig_card_eq B₁ q, ← binConfig_card_eq B₂ q, hB_eq q]
      subst hhc
      congr 1; funext q; exact Subtype.ext (hB_eq q),
    by
      intro f
      let Bq (q : {q : ℕ // q ∈ allBins S h D}) : Finset ℕ :=
        (logBin D q.1).filter (fun a => if ha : a ∈ retainedDomain S h D then f ⟨a, ha⟩ else false)
      refine ⟨⟨fun q => ⟨(Bq q).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
        fun q => ⟨Bq q, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩⟩, ?_⟩
      funext ⟨a, ha⟩
      rcases Finset.mem_biUnion.mp ha with ⟨q, hq, haq⟩
      change decide (a ∈ configUnion S h D _) = f ⟨a, ha⟩
      by_cases hfa : f ⟨a, ha⟩ = true
      · rw [hfa, decide_eq_true_iff]
        exact Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨haq, by rw [dif_pos ha]; exact hfa⟩⟩
      · have hfa' : f ⟨a, ha⟩ = false := Bool.eq_false_iff.mpr hfa
        rw [hfa', decide_eq_false_iff_not]
        intro haU
        rcases Finset.mem_biUnion.mp haU with ⟨q', _, haq'⟩
        have htr := (Finset.mem_filter.mp haq').2
        rw [dif_pos ha] at htr
        exact hfa htr⟩

set_option maxHeartbeats 800000 in
/-- **Main Moment Estimate of Repair §2 (`04_条件概率修补.pdf`, eq. (1))**:
For `0 < ε ≤ 1`, `0 < h`, `1 < D` sufficiently large (`8 ≤ D^{c_{r+1}+h}` and
`⌊log D⌋ + 2 ≤ D^{c_{r+1}+h}`),
`∫ ω in G(D), sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure`
is bounded by `C(d, r) * ∑_{s ≤ d} ∑_{(W, pb)} D^{-E(1 + ε, W, pb)}`. -/
theorem complete_bin_moment_estimate [NeZero r] (hk : 0 < k) (hD : 1 < D) (hh : 0 < h)
    (hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h))
    (hD_log : ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) ≤ D ^ (S.c (Fin.last r) + h))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let d := Module.finrank ℚ (S.V (Fin.last r)) - 1
    (∫ ω in goodEvent S h D,
      sumMoment S (elemStage S h D) (retainedSet S h D ω) ε ∂fgkMeasure) ≤
      (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
        Real.exp (4 * (d : ℝ) + 2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ)) *
      ∑ s ∈ Finset.range (d + 1),
        ∑ p ∈ compatiblePairs S h D s,
          D ^ (-momentExponent S h D ε p.1 p.2) := by
  intro d
  have hlo : ∀ q ∈ allBins S h D, 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := by
    intro q hq
    rcases mem_allBins_iff.mp hq with ⟨j, hj⟩
    have hq_spec := (mem_stageBins_iff hD (le_of_lt hh)).mp hj
    have hc_le : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
    have hpow_le : D ^ (S.c (Fin.last r) + h) ≤ D ^ (S.c j.succ + h) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) (by linarith)
    exact le_trans hD_big (le_trans hpow_le hq_spec.1)
  have h2 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 2 ≤ a :=
    fun q hq => (logBin_bounds (hlo q hq)).2.1
  have h1 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 1 ≤ a :=
    fun q hq a ha => le_trans (by norm_num) (h2 q hq a ha)
  let I := retainedDomain S h D
  let goodPred (f : I → Bool) : Prop :=
    ∀ q ∈ allBins S h D,
      2 * ((logBin D q).filter (fun a => if ha : a ∈ I then f ⟨a, ha⟩ else false)).card ≤
        (logBin D q).card
  let setOfFun (f : I → Bool) : Finset ℕ :=
    I.filter (fun a => if ha : a ∈ I then f ⟨a, ha⟩ else false)
  have hind_eq : (goodEvent S h D).indicator
      (fun ω => sumMoment S (elemStage S h D) (retainedSet S h D ω) ε) =
      fun ω => (fun f : I → Bool =>
        if goodPred f then sumMoment S (elemStage S h D) (setOfFun f) ε else 0) (I.restrict ω) := by
    ext ω
    have hset_eq : retainedSet S h D ω = setOfFun (I.restrict ω) := by
      unfold retainedSet
      exact Finset.filter_congr (fun a ha => by simp [Finset.restrict, show a ∈ I from ha])
    have hgood_iff : ω ∈ goodEvent S h D ↔ goodPred (I.restrict ω) := by
      simp only [goodEvent, Set.mem_ofPred_eq, goodPred, binCount, Finset.restrict]
      refine forall₂_congr (fun q hq => ?_)
      have hfilt : (logBin D q).filter (fun a => ω a) =
          (logBin D q).filter (fun a => if ha : a ∈ I then ω a else false) := by
        refine Finset.filter_congr (fun a ha => ?_)
        have haI : a ∈ I := Finset.mem_biUnion.mpr ⟨q, hq, ha⟩
        simp [haI]
      rw [hfilt]; rfl
    dsimp only
    by_cases hω : ω ∈ goodEvent S h D
    · rw [Set.indicator_of_mem hω, if_pos (hgood_iff.mp hω), hset_eq]
    · rw [Set.indicator_of_notMem hω, if_neg (fun h' => hω (hgood_iff.mpr h'))]
  rw [← integral_indicator (measurableSet_goodEvent S h D), hind_eq, fgk_integral_restrict I]
  have hD0 : 0 ≤ D := by linarith
  rw [← Equiv.sum_comp (allBinsEquiv S h D hD0), Fintype.sum_sigma]
  let binEmptyProb (q : {q : ℕ // q ∈ allBins S h D}) : ℝ := ∏ a ∈ logBin D q.1, (1 - (a : ℝ)⁻¹)
  have hbinEmpty_nn : ∀ q, 0 ≤ binEmptyProb q := fun q =>
    Finset.prod_nonneg (fun a ha => by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1 q.1 q.2 a ha
      have : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith)
  have hterm_eq : ∀ (hc : BoundedCounts S h D) (B : BinConfig S h D (hcNat hc)),
      (∏ a : I, fgkCoordProbR a.1 (allBinsEquiv S h D hD0 ⟨hc, B⟩ a)) *
        (if goodPred (allBinsEquiv S h D hD0 ⟨hc, B⟩) then
          sumMoment S (elemStage S h D) (setOfFun (allBinsEquiv S h D hD0 ⟨hc, B⟩)) ε else 0) =
      (if ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card then
        (∏ q, binEmptyProb q * binZ (logBin D q.1) (hc q).1) *
          ((configOdds S h D B / countsNorm S h D (hcNat hc)) *
            sumMoment S (elemStage S h D) (configUnion S h D B) ε)
      else 0) := by
    intro hc B
    have hev : allBinsEquiv S h D hD0 ⟨hc, B⟩ =
        fun a : I => decide (a.1 ∈ configUnion S h D B) := rfl
    rw [hev]
    have hset_eq : setOfFun (fun a : I => decide (a.1 ∈ configUnion S h D B)) = configUnion S h D B := by
      ext a; simp only [setOfFun, Finset.mem_filter]
      constructor
      · intro ⟨haI, hdec⟩; rw [dif_pos haI] at hdec; exact of_decide_eq_true hdec
      · intro haU
        rcases Finset.mem_biUnion.mp haU with ⟨q, _, haB⟩
        have haI : a ∈ I := Finset.mem_biUnion.mpr ⟨q.1, q.2, binConfig_subset B q haB⟩
        exact ⟨haI, by rw [dif_pos haI]; exact decide_eq_true haU⟩
    have hgood_iff : goodPred (fun a : I => decide (a.1 ∈ configUnion S h D B)) ↔
        ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card := by
      simp only [goodPred, Subtype.forall]
      refine forall₂_congr (fun q hq => ?_)
      have hfilt : (logBin D q).filter (fun a => if ha : a ∈ I then
          decide (a ∈ configUnion S h D B) else false) = (B ⟨q, hq⟩).1 := by
        ext a; simp only [Finset.mem_filter]
        constructor
        · intro ⟨haq, hdec⟩
          have haI : a ∈ I := Finset.mem_biUnion.mpr ⟨q, hq, haq⟩
          rw [dif_pos haI, decide_eq_true_iff] at hdec
          rcases Finset.mem_biUnion.mp hdec with ⟨q', _, haq'⟩
          have hEq : q' = ⟨q, hq⟩ := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (logBin_disjoint (by linarith) (fun h0 => hne (Subtype.ext h0)))
              (binConfig_subset B q' haq') haq
          rwa [hEq] at haq'
        · intro haB
          have haq : a ∈ logBin D q := binConfig_subset B ⟨q, hq⟩ haB
          have haI : a ∈ I := Finset.mem_biUnion.mpr ⟨q, hq, haq⟩
          refine ⟨haq, ?_⟩
          rw [dif_pos haI, decide_eq_true_iff]
          exact Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, haB⟩
      rw [hfilt, binConfig_card_eq B ⟨q, hq⟩]; rfl
    have hprod_eq : (∏ a : I, fgkCoordProbR a.1 (decide (a.1 ∈ configUnion S h D B))) =
        (∏ q, binEmptyProb q) * configOdds S h D B := by
      have hdisj : Set.PairwiseDisjoint (allBins S h D : Set ℕ) (logBin D) :=
        fun _ _ _ _ hne => logBin_disjoint (by linarith) hne
      calc (∏ a : I, fgkCoordProbR a.1 (decide (a.1 ∈ configUnion S h D B)))
          = ∏ a ∈ I, fgkCoordProbR a (decide (a ∈ configUnion S h D B)) :=
            Finset.prod_coe_sort I (fun a => fgkCoordProbR a (decide (a ∈ configUnion S h D B)))
        _ = ∏ q ∈ allBins S h D, ∏ a ∈ logBin D q,
              fgkCoordProbR a (decide (a ∈ configUnion S h D B)) :=
            Finset.prod_biUnion hdisj
        _ = ∏ q : {q : ℕ // q ∈ allBins S h D},
              ∏ a ∈ logBin D q.1, fgkCoordProbR a (decide (a ∈ (B q).1)) := by
            rw [← Finset.prod_coe_sort (allBins S h D)]
            refine Finset.prod_congr rfl (fun q _ => Finset.prod_congr rfl (fun a ha => ?_))
            have hiff : a ∈ configUnion S h D B ↔ a ∈ (B q).1 := by
              constructor
              · intro haU
                rcases Finset.mem_biUnion.mp haU with ⟨q', _, haq'⟩
                have hEq : q' = q := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (logBin_disjoint (by linarith) (fun h0 => hne (Subtype.ext h0)))
                    (binConfig_subset B q' haq') ha
                rwa [hEq] at haq'
              · exact fun haB => Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, haB⟩
            simp only [hiff]
        _ = ∏ q : {q : ℕ // q ∈ allBins S h D}, binEmptyProb q * subsetOdds (B q).1 := by
            refine Finset.prod_congr rfl (fun q _ => ?_)
            rw [← Finset.prod_coe_sort (logBin D q.1) (fun a => fgkCoordProbR a (decide (a ∈ (B q).1)))]
            exact prod_fgkCoordProbR_eq_empty_mul_odds (h2 q.1 q.2) (binConfig_subset B q)
        _ = (∏ q, binEmptyProb q) * configOdds S h D B := Finset.prod_mul_distrib
    rw [hset_eq, hprod_eq]
    by_cases hgood : ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card
    · rw [if_pos (hgood_iff.mpr hgood), if_pos hgood]
      have hnp := countsNorm_pos S h D h2 (hc := hcNat hc) (fun q => Nat.lt_succ_iff.mp (hc q).2)
      rw [Finset.prod_mul_distrib]
      unfold countsNorm hcNat at hnp ⊢
      field_simp [ne_of_gt hnp]
    · rw [if_neg (fun h' => hgood (hgood_iff.mp h')), if_neg hgood, mul_zero]
  have hrew_hc : ∀ hc : BoundedCounts S h D,
      (∑ B : BinConfig S h D (hcNat hc),
        (∏ a : I, fgkCoordProbR a.1 (allBinsEquiv S h D hD0 ⟨hc, B⟩ a)) *
          (if goodPred (allBinsEquiv S h D hD0 ⟨hc, B⟩) then
            sumMoment S (elemStage S h D) (setOfFun (allBinsEquiv S h D hD0 ⟨hc, B⟩)) ε else 0)) =
      ∑ B : BinConfig S h D (hcNat hc),
        if ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card then
          (∏ q, binEmptyProb q * binZ (logBin D q.1) (hc q).1) *
            ((configOdds S h D B / countsNorm S h D (hcNat hc)) *
              sumMoment S (elemStage S h D) (configUnion S h D B) ε)
        else 0 := fun hc => Finset.sum_congr rfl (fun B _ => hterm_eq hc B)
  have hstep_hc : ∀ hc : BoundedCounts S h D,
      (∑ B : BinConfig S h D (hcNat hc),
        if ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card then
          (∏ q, binEmptyProb q * binZ (logBin D q.1) (hc q).1) *
            ((configOdds S h D B / countsNorm S h D (hcNat hc)) *
              sumMoment S (elemStage S h D) (configUnion S h D B) ε)
        else 0) ≤
      (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
        ∑ s ∈ Finset.range (d + 1),
          ∑ p ∈ compatiblePairs S h D s,
            (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
            ∏ q : {q : ℕ // q ∈ allBins S h D},
              (binEmptyProb q * binZ (logBin D q.1) (hc q).1 *
                if q.1 ∈ pivotBinSet p.2 then Real.exp ((hc q).1 : ℝ)
                else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^ (hc q).1) := by
    intro hc
    have hcoeff_nn : 0 ≤ ∏ q, binEmptyProb q * binZ (logBin D q.1) (hc q).1 :=
      Finset.prod_nonneg (fun q _ => mul_nonneg (hbinEmpty_nn q)
        (le_of_lt (binZ_pos (h2 q.1 q.2) (Nat.lt_succ_iff.mp (hc q).2))))
    by_cases hgood : ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * (hc q).1 ≤ (logBin D q.1).card
    · simp_rw [if_pos hgood]
      rw [← Finset.mul_sum]
      have hcb := cond_moment_bound S h D hk hD hh hD_big hε0 hε1 (hc := hcNat hc) hgood
      refine le_trans (mul_le_mul_of_nonneg_left hcb hcoeff_nn) ?_
      rw [mul_left_comm, Finset.mul_sum]
      apply le_of_eq; congr 1
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hp_sub : pivotBinSet p.2 ⊆ allBins S h D := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        exact ((mem_compatiblePairs_iff S h D).mp hp).2.1 i
      have hprod_split : (∏ q : {q : ℕ // q ∈ allBins S h D},
          if q.1 ∈ pivotBinSet p.2 then Real.exp ((hc q).1 : ℝ)
          else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^ (hc q).1) =
        (∏ q ∈ pivotBinSet p.2,
          Real.exp (if hq : q ∈ allBins S h D then ((hc ⟨q, hq⟩).1 : ℝ) else 0)) *
        (∏ q ∈ allBins S h D \ pivotBinSet p.2,
          (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
            (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩).1 else 0)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun q : {q : ℕ // q ∈ allBins S h D} => q.1 ∈ pivotBinSet p.2)]
        congr 1
        · refine Finset.prod_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
          · intro q hq; exact (Finset.mem_filter.mp hq).2
          · intro _ _ _ _ heq; exact Subtype.ext heq
          · intro q hq; exact ⟨⟨q, hp_sub hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
          · intro q hq; simp [(Finset.mem_filter.mp hq).2, q.2]
        · refine Finset.prod_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
          · intro q hq; exact Finset.mem_sdiff.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩
          · intro _ _ _ _ heq; exact Subtype.ext heq
          · intro q hq; rcases Finset.mem_sdiff.mp hq with ⟨hq1, hq2⟩
            exact ⟨⟨q, hq1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2⟩, rfl⟩
          · intro q hq; simp [(Finset.mem_filter.mp hq).2, q.2]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_split]; simp only [hcNat]; ring
    · simp only [if_neg hgood, Finset.sum_const_zero]
      apply mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _))
      refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        mul_nonneg (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
          (Finset.prod_nonneg (fun q _ => mul_nonneg (mul_nonneg (hbinEmpty_nn q)
            (le_of_lt (binZ_pos (h2 q.1 q.2) (Nat.lt_succ_iff.mp (hc q).2))))
            (by split_ifs
                · exact le_of_lt (Real.exp_pos _)
                · exact pow_nonneg (cosetMoment_nonneg S ε _ _) _)))))
  refine le_trans (Finset.sum_le_sum (fun hc _ => (hrew_hc hc).le.trans (hstep_hc hc))) ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc ((36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s hs => ?_)
  have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp_compat := (mem_compatiblePairs_iff S h D).mp hp
  rw [← Finset.mul_sum]
  have hprod_avg : (∑ hc : BoundedCounts S h D,
      ∏ q : {q : ℕ // q ∈ allBins S h D},
        (binEmptyProb q * binZ (logBin D q.1) (hc q).1 *
          if q.1 ∈ pivotBinSet p.2 then Real.exp ((hc q).1 : ℝ)
          else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^ (hc q).1)) =
      ∏ q : {q : ℕ // q ∈ allBins S h D},
        ∫ ω, (if q.1 ∈ pivotBinSet p.2 then Real.exp (binCount (logBin D q.1) ω : ℝ)
          else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^
            (binCount (logBin D q.1) ω)) ∂fgkMeasure := by
    rw [← Fintype.prod_sum (fun (q : {q : ℕ // q ∈ allBins S h D}) (m : Fin ((logBin D q.1).card + 1)) =>
      binEmptyProb q * binZ (logBin D q.1) m.1 *
        if q.1 ∈ pivotBinSet p.2 then Real.exp (m.1 : ℝ)
        else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^ m.1)]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    exact sum_binZ_mul_eq_integral (h2 q.1 q.2) (fun m =>
      if q.1 ∈ pivotBinSet p.2 then Real.exp (m : ℝ)
      else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^ m)
  rw [hprod_avg]
  have hbin_int_le : ∀ q : {q : ℕ // q ∈ allBins S h D},
      (∫ ω, (if q.1 ∈ pivotBinSet p.2 then Real.exp (binCount (logBin D q.1) ω : ℝ)
        else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^
          (binCount (logBin D q.1) ω)) ∂fgkMeasure) ≤
      if q.1 ∈ pivotBinSet p.2 then Real.exp 4
      else Real.exp (-(1 - cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) *
        (1 - 2 / D ^ (S.c (Fin.last r) + h))) := by
    intro q
    by_cases hqp : q.1 ∈ pivotBinSet p.2
    · simp only [if_pos hqp]
      have hexp1 := fgk_integral_exp_binCount_le (J := logBin D q.1) (h1 q.1 q.2) (t := 1) (by norm_num)
      simp only [one_mul] at hexp1
      refine le_trans hexp1 (Real.exp_le_exp.mpr ?_)
      have hharm := logBin_harmonic_le (hlo q.1 q.2)
      have he3 := exp_one_lt_three
      have h0 : 0 ≤ ∑ a ∈ logBin D q.1, (a : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
      nlinarith
    · simp only [if_neg hqp]
      set η := cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))
      have hη0 : 0 ≤ η := cosetMoment_nonneg S ε _ _
      have hη1 : η ≤ 1 := cosetMoment_le_one S (le_of_lt hε0) _ _
      have hpow1 := fgk_integral_pow_binCount_le_exp (J := logBin D q.1) (h1 q.1 q.2) hη0 hη1
      refine le_trans hpow1 (Real.exp_le_exp.mpr ?_)
      have hge := logBin_harmonic_ge (hlo q.1 q.2)
      have hpow_le : D ^ (S.c (Fin.last r) + h) ≤ D * Real.exp (-((q.1 + 1 : ℕ) : ℝ)) := by
        rcases mem_allBins_iff.mp q.2 with ⟨j, hj⟩
        have hq_spec := (mem_stageBins_iff hD (le_of_lt hh)).mp hj
        have hc_le : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) (by linarith)) hq_spec.1
      have hinv_le : 2 / (D * Real.exp (-((q.1 + 1 : ℕ) : ℝ))) ≤ 2 / D ^ (S.c (Fin.last r) + h) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by linarith) _) hpow_le
      nlinarith
  have hprod_int_le : (∏ q : {q : ℕ // q ∈ allBins S h D},
      ∫ ω, (if q.1 ∈ pivotBinSet p.2 then Real.exp (binCount (logBin D q.1) ω : ℝ)
        else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^
          (binCount (logBin D q.1) ω)) ∂fgkMeasure) ≤
      Real.exp (4 * (d : ℝ) + 2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ)) *
      Real.exp (-(∑ i : Fin (s + 1), ∑ j : Fin r,
        intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
          (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
          (1 - cosetMoment S ε j (p.1 i))) * Real.log D) := by
    have hprod1 : (∏ q : {q : ℕ // q ∈ allBins S h D},
        ∫ ω, (if q.1 ∈ pivotBinSet p.2 then Real.exp (binCount (logBin D q.1) ω : ℝ)
          else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^
            (binCount (logBin D q.1) ω)) ∂fgkMeasure) ≤
      ∏ q : {q : ℕ // q ∈ allBins S h D},
        (if q.1 ∈ pivotBinSet p.2 then Real.exp 4
         else Real.exp (-(1 - cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) *
           (1 - 2 / D ^ (S.c (Fin.last r) + h)))) := by
      refine Finset.prod_le_prod (fun q _ => ?_) (fun q _ => hbin_int_le q)
      exact integral_nonneg (fun ω => by
        split_ifs; exact le_of_lt (Real.exp_pos _); exact pow_nonneg (cosetMoment_nonneg S ε _ _) _)
    refine le_trans hprod1 ?_
    rw [← Real.exp_add]
    have hexp_prod : (∏ q : {q : ℕ // q ∈ allBins S h D},
        (if q.1 ∈ pivotBinSet p.2 then Real.exp 4
         else Real.exp (-(1 - cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) *
           (1 - 2 / D ^ (S.c (Fin.last r) + h))))) =
      Real.exp (∑ q ∈ allBins S h D,
        if q ∈ pivotBinSet p.2 then (4 : ℝ)
        else -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
          (1 - 2 / D ^ (S.c (Fin.last r) + h))) := by
      rw [Real.exp_sum, ← Finset.prod_coe_sort (allBins S h D)]
      refine Finset.prod_congr rfl (fun q _ => by split_ifs <;> rfl)
    rw [hexp_prod]
    apply Real.exp_le_exp.mpr
    rw [← Finset.sum_filter_add_sum_filter_not (allBins S h D) (fun q => q ∈ pivotBinSet p.2)]
    have hpiv_sum : (∑ q ∈ (allBins S h D).filter (fun q => q ∈ pivotBinSet p.2),
        if q ∈ pivotBinSet p.2 then (4 : ℝ)
        else -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
          (1 - 2 / D ^ (S.c (Fin.last r) + h))) ≤ 4 * (d : ℝ) := by
      have h1' : (∑ q ∈ (allBins S h D).filter (fun q => q ∈ pivotBinSet p.2),
          if q ∈ pivotBinSet p.2 then (4 : ℝ)
          else -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
            (1 - 2 / D ^ (S.c (Fin.last r) + h))) =
          (((allBins S h D).filter (fun q => q ∈ pivotBinSet p.2)).card : ℝ) * 4 := by
        rw [Finset.sum_congr rfl (fun q hq => if_pos (Finset.mem_filter.mp hq).2), Finset.sum_const, nsmul_eq_mul]
      rw [h1']
      have hcard_le : ((allBins S h D).filter (fun q => q ∈ pivotBinSet p.2)).card ≤ d := by
        have hsub : (allBins S h D).filter (fun q => q ∈ pivotBinSet p.2) ⊆ pivotBinSet p.2 :=
          fun q hq => (Finset.mem_filter.mp hq).2
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simpa using hs_le))
      have hcast : (((allBins S h D).filter (fun q => q ∈ pivotBinSet p.2)).card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hnonpiv_sum : (∑ q ∈ (allBins S h D).filter (fun q => q ∉ pivotBinSet p.2),
        if q ∈ pivotBinSet p.2 then (4 : ℝ)
        else -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
          (1 - 2 / D ^ (S.c (Fin.last r) + h))) ≤
      2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ) +
      -(∑ i : Fin (s + 1), ∑ j : Fin r,
        intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
          (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
          (1 - cosetMoment S ε j (p.1 i))) * Real.log D := by
      have hsdiff : (allBins S h D).filter (fun q => q ∉ pivotBinSet p.2) =
          allBins S h D \ pivotBinSet p.2 := by ext q; simp [Finset.mem_sdiff]
      rw [hsdiff]
      have hrew : (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          if q ∈ pivotBinSet p.2 then (4 : ℝ)
          else -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
            (1 - 2 / D ^ (S.c (Fin.last r) + h))) =
        (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q)))) +
        (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          (1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
            (2 / D ^ (S.c (Fin.last r) + h))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [if_neg (Finset.mem_sdiff.mp hq).2]; ring
      rw [hrew]
      have herr : (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          (1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
            (2 / D ^ (S.c (Fin.last r) + h))) ≤ 2 := by
        calc (∑ q ∈ allBins S h D \ pivotBinSet p.2,
              (1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) *
                (2 / D ^ (S.c (Fin.last r) + h)))
            ≤ ∑ _q ∈ allBins S h D \ pivotBinSet p.2, (2 / D ^ (S.c (Fin.last r) + h)) := by
              refine Finset.sum_le_sum (fun q _ => ?_)
              have hnn := cosetMoment_nonneg S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))
              have hpos : 0 ≤ 2 / D ^ (S.c (Fin.last r) + h) := by positivity
              nlinarith
          _ = ((allBins S h D \ pivotBinSet p.2).card : ℝ) * (2 / D ^ (S.c (Fin.last r) + h)) := by simp
          _ ≤ ((Nat.floor (Real.log D) + 2 : ℕ) : ℝ) * (2 / D ^ (S.c (Fin.last r) + h)) := by
              gcongr
              exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (card_allBins_le S h D)
          _ ≤ 2 := by
              rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]; linarith
      have hmain_eq : (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q)))) =
        ∑ i : Fin (s + 1), ∑ j : Fin r,
          -(1 - cosetMoment S ε j (p.1 i)) *
            (((stageBins S h D j \ pivotBinSet p.2).filter
              (fun q => activeSubspaceIdx p.2 q = i)).card : ℝ) := by
        have hpart : allBins S h D \ pivotBinSet p.2 =
            Finset.univ.biUnion (fun j : Fin r => stageBins S h D j \ pivotBinSet p.2) := by
          ext q; simp [allBins, Finset.mem_sdiff, Finset.mem_biUnion]
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r))
            (fun j => stageBins S h D j \ pivotBinSet p.2) := fun j₁ _ j₂ _ hne =>
          (stageBins_disjoint S hD hh hne).mono Finset.sdiff_subset Finset.sdiff_subset
        rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_fiberwise_of_maps_to (g := activeSubspaceIdx p.2) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hconst : ∀ q ∈ (stageBins S h D j \ pivotBinSet p.2).filter
            (fun q => activeSubspaceIdx p.2 q = i),
            -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) =
            -(1 - cosetMoment S ε j (p.1 i)) := by
          intro q hq; rw [Finset.mem_filter] at hq
          rw [hq.2, binStage_eq_of_mem hD hh (Finset.mem_sdiff.mp hq.1).1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hmain_le : (∑ q ∈ allBins S h D \ pivotBinSet p.2,
          -(1 - cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q)))) ≤
        3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ) +
        -(∑ i : Fin (s + 1), ∑ j : Fin r,
          intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
            (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
            (1 - cosetMoment S ε j (p.1 i))) * Real.log D := by
        rw [hmain_eq]
        have hterm_le : ∀ (i : Fin (s + 1)) (j : Fin r),
            -(1 - cosetMoment S ε j (p.1 i)) *
              (((stageBins S h D j \ pivotBinSet p.2).filter
                (fun q => activeSubspaceIdx p.2 q = i)).card : ℝ) ≤
            3 - (intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
              (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
              (1 - cosetMoment S ε j (p.1 i))) * Real.log D := by
          intro i j
          have hcnt := nonpivot_bin_count_ge S h D hD hh hp_compat.2.2.1 j i
          have hη0 := cosetMoment_nonneg S ε j (p.1 i)
          have hη1 := cosetMoment_le_one S (le_of_lt hε0) j (p.1 i)
          nlinarith
        calc (∑ i : Fin (s + 1), ∑ j : Fin r,
              -(1 - cosetMoment S ε j (p.1 i)) *
                (((stageBins S h D j \ pivotBinSet p.2).filter
                  (fun q => activeSubspaceIdx p.2 q = i)).card : ℝ))
            ≤ ∑ i : Fin (s + 1), ∑ j : Fin r,
                (3 - (intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
                  (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
                  (1 - cosetMoment S ε j (p.1 i))) * Real.log D) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm_le i j))
          _ = 3 * ((s + 1 : ℕ) : ℝ) * (r : ℝ) +
              -(∑ i : Fin (s + 1), ∑ j : Fin r,
                intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
                  (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
                  (1 - cosetMoment S ε j (p.1 i))) * Real.log D := by
              simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.sum_mul]
              ring
          _ ≤ 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ) +
              -(∑ i : Fin (s + 1), ∑ j : Fin r,
                intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
                  (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
                  (1 - cosetMoment S ε j (p.1 i))) * Real.log D := by
              have hsd : ((s + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hs_le
              have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              nlinarith
      linarith
    linarith
  have hpiv_prod_eq : (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) =
      Real.exp (-(ε * ∑ i : Fin s, (1 - (p.2 i : ℝ) / Real.log D)) * Real.log D) := by
    have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
    have hfac : ∀ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε) =
        Real.exp ((-ε) * ((1 - (p.2 i : ℝ) / Real.log D) * Real.log D)) := by
      intro i
      have hEq : D * Real.exp (-(p.2 i : ℝ)) = Real.exp ((1 - (p.2 i : ℝ) / Real.log D) * Real.log D) := by
        have harg : (1 - (p.2 i : ℝ) / Real.log D) * Real.log D = Real.log D + -(p.2 i : ℝ) := by
          field_simp [hlogD]; ring
        rw [harg, Real.exp_add, Real.exp_log (by linarith)]
      rw [hEq, ← Real.exp_mul]; ring_nf
    simp_rw [hfac, ← Real.exp_sum]
    congr 1; rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  calc (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
        (∏ q : {q : ℕ // q ∈ allBins S h D},
          ∫ ω, (if q.1 ∈ pivotBinSet p.2 then Real.exp (binCount (logBin D q.1) ω : ℝ)
            else (cosetMoment S ε (binStage S h D q.1) (p.1 (activeSubspaceIdx p.2 q.1))) ^
              (binCount (logBin D q.1) ω)) ∂fgkMeasure)
      ≤ (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
          (Real.exp (4 * (d : ℝ) + 2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ)) *
            Real.exp (-(∑ i : Fin (s + 1), ∑ j : Fin r,
              intervalInterLen (S.c j.succ + h) (S.c j.castSucc)
                (pivotExponent D p.2 i.succ) (pivotExponent D p.2 i.castSucc) *
                (1 - cosetMoment S ε j (p.1 i))) * Real.log D)) :=
        mul_le_mul_of_nonneg_left hprod_int_le (Finset.prod_nonneg (fun _ _ => by positivity))
    _ = Real.exp (4 * (d : ℝ) + 2 + 3 * ((d + 1 : ℕ) : ℝ) * (r : ℝ)) *
          D ^ (-momentExponent S h D ε p.1 p.2) := by
        rw [hpiv_prod_eq, mul_left_comm, ← Real.exp_add, Real.rpow_def_of_pos (by linarith)]
        congr 2; unfold momentExponent; ring

end MomentEstimate

end EqualSumsRandomSets
