import EqualSumsRandomSets.RandomModel
import EqualSumsRandomSets.FlagDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace EqualSumsRandomSets

open MeasureTheory Finset Filter Topology
open scoped ENNReal BigOperators

/-!
# Complete-Bin Deletion, Bernoulli MGFs, and Harmonic-Sum Tools (`04_条件概率修补.pdf` §2)

This file proves the self-contained probabilistic and combinatorial tools needed for the
complete-bin moment estimate:
1. Elementary symmetric weight identity `h * Z_h ≥ (N - h + 1) * (min w) * Z_{h-1}` and
   the iterated deletion ratio `(max w)^q * Z_{h-q} / Z_h ≤ (C₀ * h / Y)^q`.
2. Linear-independence uniqueness of pivot restoration modulo `⟨1⟩`.
3. Exact finite-set Bernoulli product expectations:
   - `𝔼[∏_{a ∈ J} f(a, ω a)] = ∏_{a ∈ J} ((1/a) f(a, true) + (1 - 1/a) f(a, false))`
   - `𝔼[η^{|𝒜 ∩ J|}] ≤ exp(-(1 - η) ∑_{a ∈ J} 1/a)` for `0 ≤ η ≤ 1`
   - `𝔼[exp(t |𝒜 ∩ J|)] ≤ exp((e^t - 1) ∑_{a ∈ J} 1/a)` for `t ≥ 0`
   - `𝔼[|𝒜 ∩ J|] = ∑_{a ∈ J} 1/a`.
4. Harmonic sum estimates on logarithmic bins `J_q = (D e^{-q-1}, D e^{-q}] ∩ ℤ`.
-/

/-! ### 1. Elementary symmetric weight identity and deletion ratio -/

/-- Odds weight `w(a) = (a - 1)⁻¹` for `a ≥ 2`. -/
noncomputable def oddsWeight (a : ℕ) : ℝ :=
  ((a : ℝ) - 1)⁻¹

lemma oddsWeight_pos {a : ℕ} (ha : 2 ≤ a) : 0 < oddsWeight a := by
  unfold oddsWeight
  have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  exact inv_pos.mpr (by linarith)

lemma oddsWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    oddsWeight b ≤ oddsWeight a := by
  unfold oddsWeight
  have ha' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact inv_anti₀ (by linarith) (by linarith)

/-- Product of odds weights on a finite set `B`. -/
noncomputable def subsetOdds (B : Finset ℕ) : ℝ :=
  ∏ a ∈ B, oddsWeight a

lemma subsetOdds_nonneg {B : Finset ℕ} (hB : ∀ a ∈ B, 2 ≤ a) : 0 ≤ subsetOdds B :=
  Finset.prod_nonneg fun a ha => (oddsWeight_pos (hB a ha)).le

lemma subsetOdds_pos {B : Finset ℕ} (hB : ∀ a ∈ B, 2 ≤ a) : 0 < subsetOdds B :=
  Finset.prod_pos fun a ha => oddsWeight_pos (hB a ha)

/-- Partition function `Z_h(J) = ∑_{|B| = h, B ⊆ J} ∏_{a ∈ B} w(a)`. -/
noncomputable def binZ (J : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ B ∈ J.powersetCard h, subsetOdds B

lemma binZ_pos {J : Finset ℕ} (hJ : ∀ a ∈ J, 2 ≤ a) {h : ℕ} (hh : h ≤ J.card) :
    0 < binZ J h := by
  unfold binZ
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hh
  have hmem : B₀ ∈ J.powersetCard h := Finset.mem_powersetCard.mpr ⟨hB₀_sub, hB₀_card⟩
  exact Finset.sum_pos' (fun B hB => subsetOdds_nonneg fun a ha => hJ a ((Finset.mem_powersetCard.mp hB).1 ha))
    ⟨B₀, hmem, subsetOdds_pos fun a ha => hJ a (hB₀_sub ha)⟩

/-- Exact elementary-symmetric-function identity (`04_条件概率修补.pdf` §2):
`h * Z_h(J) = ∑_{T ∈ powersetCard (h-1) J} w(T) * ∑_{a ∈ J \ T} w(a)`. -/
theorem mul_binZ_eq (J : Finset ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) * binZ J h =
      ∑ T ∈ J.powersetCard (h - 1), subsetOdds T * ∑ a ∈ J \ T, oddsWeight a := by
  classical
  -- Double count pairs (B, a) with B ∈ powersetCard h J and a ∈ B via bijection (B, a) ↔ (B.erase a, a)
  have hLHS : (h : ℝ) * binZ J h =
      ∑ B ∈ J.powersetCard h, ∑ _a ∈ B, subsetOdds B := by
    unfold binZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hB).2]
  have hRHS : (∑ T ∈ J.powersetCard (h - 1), subsetOdds T * ∑ a ∈ J \ T, oddsWeight a) =
      ∑ T ∈ J.powersetCard (h - 1), ∑ a ∈ J \ T, subsetOdds (insert a T) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
    unfold subsetOdds
    rw [Finset.prod_insert haT, mul_comm]
  rw [hLHS, hRHS, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.1.erase p.2, p.2⟩)
    (fun q => ⟨insert q.2 q.1, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
    refine ⟨⟨(Finset.erase_subset a B).trans hp.1.1, ?_⟩, hp.1.1 hp.2, Finset.notMem_erase a B⟩
    rw [Finset.card_erase_of_mem hp.2, hp.1.2]
  · rintro ⟨T, a⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
    refine ⟨⟨Finset.insert_subset hq.2.1 hq.1.1, ?_⟩, Finset.mem_insert_self a T⟩
    rw [Finset.card_insert_of_notMem hq.2.2, hq.1.2, Nat.sub_add_cancel hh]
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma] at hp
    exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
  · rintro ⟨T, a⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at hq
    exact Sigma.ext (Finset.erase_insert hq.2.2) (heq_of_eq rfl)
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma] at hp
    rw [Finset.insert_erase hp.2]

/-- Single-step lower bound `h * Z_h(J) ≥ (|J| - h + 1) * w_min * Z_{h-1}(J)`. -/
lemma mul_binZ_ge {J : Finset ℕ} (hJ : ∀ a ∈ J, 2 ≤ a) {h : ℕ} (hh1 : 1 ≤ h) (hhN : h ≤ J.card)
    {wmin : ℝ} (hwmin : ∀ a ∈ J, wmin ≤ oddsWeight a) :
    ((J.card - h + 1 : ℕ) : ℝ) * wmin * binZ J (h - 1) ≤ (h : ℝ) * binZ J h := by
  rw [mul_binZ_eq J hh1]
  unfold binZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hT_sub : T ⊆ J := (Finset.mem_powersetCard.mp hT).1
  have hT_card : T.card = h - 1 := (Finset.mem_powersetCard.mp hT).2
  have hcard_sdiff : (J \ T).card = J.card - h + 1 := by
    rw [Finset.card_sdiff_of_subset hT_sub, hT_card]
    omega
  have hsum_ge : ((J.card - h + 1 : ℕ) : ℝ) * wmin ≤ ∑ a ∈ J \ T, oddsWeight a := by
    calc ((J.card - h + 1 : ℕ) : ℝ) * wmin
        = ∑ _a ∈ J \ T, wmin := by rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
      _ ≤ ∑ a ∈ J \ T, oddsWeight a :=
          Finset.sum_le_sum fun a ha => hwmin a (Finset.mem_sdiff.mp ha).1
  have hT_nn : 0 ≤ subsetOdds T := subsetOdds_nonneg fun a ha => hJ a (hT_sub ha)
  calc ((J.card - h + 1 : ℕ) : ℝ) * wmin * subsetOdds T
      = subsetOdds T * (((J.card - h + 1 : ℕ) : ℝ) * wmin) := by ring
    _ ≤ subsetOdds T * ∑ a ∈ J \ T, oddsWeight a := mul_le_mul_of_nonneg_left hsum_ge hT_nn

/-- Iterated deletion ratio on a single bin `J` when `q ≤ h` and `2 * h ≤ |J|`:
`wmax^q * Z_{h-q}(J) / Z_h(J) ≤ (2 * (wmax / wmin) * h / |J|)^q`. -/
theorem bin_deletion_ratio {J : Finset ℕ} (hJ : ∀ a ∈ J, 2 ≤ a)
    {wmin wmax : ℝ} (hwmin_pos : 0 < wmin) (hwmin : ∀ a ∈ J, wmin ≤ oddsWeight a)
    (hwmax : ∀ a ∈ J, oddsWeight a ≤ wmax)
    {h q : ℕ} (hqh : q ≤ h) (hh_half : 2 * h ≤ J.card) :
    wmax ^ q * (binZ J (h - q) / binZ J h) ≤
      (2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ)) ^ q := by
  induction q generalizing h with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, one_mul]
    exact div_self_le_one _
  | succ q ih =>
    have hh1 : 1 ≤ h := by omega
    have hNpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
    have hZh_pos : 0 < binZ J h := binZ_pos hJ (by omega)
    have hZh1_pos : 0 < binZ J (h - 1) := binZ_pos hJ (by omega)
    have hstep := mul_binZ_ge hJ hh1 (by omega) hwmin
    have hN_half : (J.card : ℝ) / 2 ≤ ((J.card - h + 1 : ℕ) : ℝ) := by
      have hnat : J.card ≤ 2 * (J.card - h + 1) := by omega
      have hreal : (J.card : ℝ) ≤ 2 * ((J.card - h + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hstep_div : binZ J (h - 1) / binZ J h ≤ 2 * (h : ℝ) / (wmin * (J.card : ℝ)) := by
      rw [div_le_div_iff₀ hZh_pos (by positivity)]
      have h1 : (J.card : ℝ) / 2 * wmin * binZ J (h - 1) ≤ (h : ℝ) * binZ J h := by
        have hposZ : 0 ≤ binZ J (h - 1) := hZh1_pos.le
        have : (J.card : ℝ) / 2 * wmin ≤ ((J.card - h + 1 : ℕ) : ℝ) * wmin :=
          mul_le_mul_of_nonneg_right hN_half hwmin_pos.le
        calc (J.card : ℝ) / 2 * wmin * binZ J (h - 1)
            ≤ ((J.card - h + 1 : ℕ) : ℝ) * wmin * binZ J (h - 1) :=
              mul_le_mul_of_nonneg_right this hposZ
          _ ≤ (h : ℝ) * binZ J h := hstep
      linarith
    have hih := ih (h := h - 1) (by omega) (by omega)
    have hsub_eq : h - (q + 1) = (h - 1) - q := by omega
    have hmono_base : 2 * (wmax / wmin) * ((h - 1 : ℕ) : ℝ) / (J.card : ℝ) ≤
        2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ) := by
      have hh_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
      have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := hNpos.le
      have hratio_nn : 0 ≤ 2 * (wmax / wmin) := by
        have hne : J.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hne
        have hw0 : 0 ≤ wmax := le_trans hwmin_pos.le (le_trans (hwmin a ha) (hwmax a ha))
        positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le hratio_nn) hJ_nn
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hne
    have hwmax0 : 0 ≤ wmax := le_trans hwmin_pos.le (le_trans (hwmin a₀ ha₀) (hwmax a₀ ha₀))
    have hbase_nn : 0 ≤ 2 * (wmax / wmin) * ((h - 1 : ℕ) : ℝ) / (J.card : ℝ) := by positivity
    have hpow_le : (2 * (wmax / wmin) * ((h - 1 : ℕ) : ℝ) / (J.card : ℝ)) ^ q ≤
        (2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ)) ^ q :=
      pow_le_pow_left₀ hbase_nn hmono_base q
    have hih' : wmax ^ q * (binZ J (h - (q + 1)) / binZ J (h - 1)) ≤
        (2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ)) ^ q := by
      rw [hsub_eq]; exact le_trans hih hpow_le
    have hsplit : wmax ^ (q + 1) * (binZ J (h - (q + 1)) / binZ J h) =
        (wmax ^ q * (binZ J (h - (q + 1)) / binZ J (h - 1))) * (wmax * (binZ J (h - 1) / binZ J h)) := by
      rw [pow_succ]
      field_simp [ne_of_gt hZh_pos, ne_of_gt hZh1_pos]
    rw [hsplit, pow_succ]
    have h1_nn : 0 ≤ wmax ^ q * (binZ J (h - (q + 1)) / binZ J (h - 1)) := by
      have hZ_nn : 0 ≤ binZ J (h - (q + 1)) := (binZ_pos hJ (by omega)).le
      positivity
    have h2_nn : 0 ≤ wmax * (binZ J (h - 1) / binZ J h) := by positivity
    have h2_le : wmax * (binZ J (h - 1) / binZ J h) ≤ 2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ) := by
      calc wmax * (binZ J (h - 1) / binZ J h)
          ≤ wmax * (2 * (h : ℝ) / (wmin * (J.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep_div hwmax0
        _ = 2 * (wmax / wmin) * (h : ℝ) / (J.card : ℝ) := by ring
    exact mul_le_mul hih' h2_le h2_nn (by positivity)

/-! ### 2. Linear-independence uniqueness of pivot restoration modulo `⟨1⟩` -/

/-- If `v : Fin s → (Fin k → ℚ)` is linearly independent modulo `diagSubspace k`, then
for any remainder `R : Fin k → ℚ`, there is at most one tuple `x : Fin s → ℕ` satisfying
`∑ i, (x i : ℚ) • v i + R ∈ diagSubspace k`. -/
theorem pivot_solution_unique {k s : ℕ} {v : Fin s → (Fin k → ℚ)}
    (hind : LinearIndependent ℚ (fun i : Fin s => (Submodule.Quotient.mk (v i) : (Fin k → ℚ) ⧸ diagSubspace k)))
    (R : Fin k → ℚ) {x y : Fin s → ℕ}
    (hx : (∑ i : Fin s, (x i : ℚ) • v i) + R ∈ diagSubspace k)
    (hy : (∑ i : Fin s, (y i : ℚ) • v i) + R ∈ diagSubspace k) :
    x = y := by
  have hdiff : ∑ i : Fin s, ((x i : ℚ) - (y i : ℚ)) • v i ∈ diagSubspace k := by
    have hsub := (diagSubspace k).sub_mem hx hy
    have heq : ((∑ i : Fin s, (x i : ℚ) • v i) + R) - ((∑ i : Fin s, (y i : ℚ) • v i) + R) =
        ∑ i : Fin s, ((x i : ℚ) - (y i : ℚ)) • v i := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul]
    exact heq ▸ hsub
  have hq : ∑ i : Fin s, ((x i : ℚ) - (y i : ℚ)) •
      (Submodule.Quotient.mk (v i) : (Fin k → ℚ) ⧸ diagSubspace k) = 0 := by
    have h0 : (Submodule.mkQ (diagSubspace k)) (∑ i : Fin s, ((x i : ℚ) - (y i : ℚ)) • v i) = 0 :=
      (Submodule.Quotient.mk_eq_zero (diagSubspace k)).mpr hdiff
    simpa [map_sum, map_smul] using h0
  have hzero := Fintype.linearIndependent_iff.mp hind (fun i => (x i : ℚ) - (y i : ℚ)) hq
  funext i
  have hi : (x i : ℚ) = (y i : ℚ) := sub_eq_zero.mp (hzero i)
  exact_mod_cast hi

/-! ### 3. Exact finite-set Bernoulli product expectations and MGF bounds -/

/-- For any finite set `I : Finset ℕ` and any function `g : (I → Bool) → ℝ`, the integral of
`fun ω => g (I.restrict ω)` against `fgkMeasure` equals the exact finite product sum. -/
theorem fgk_integral_restrict (I : Finset ℕ) (g : (I → Bool) → ℝ) :
    ∫ ω, g (I.restrict ω) ∂fgkMeasure =
      ∑ f : I → Bool, (∏ a : I, fgkCoordProbR a.1 (f a)) * g f := by
  classical
  have hmeas_res : Measurable (I.restrict : (ℕ → Bool) → (I → Bool)) := Finset.measurable_restrict I
  have hmap : ∫ ω, g (I.restrict ω) ∂fgkMeasure =
      ∫ f, g f ∂(fgkMeasure.map I.restrict) := by
    rw [integral_map hmeas_res.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
  rw [hmap]
  change ∫ f, g f ∂((Measure.infinitePi fgkCoordMeasure).map I.restrict) = _
  rw [Measure.infinitePi_map_restrict]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_mul]
  congr 1
  have hpi : ({f} : Set (I → Bool)) = Set.univ.pi (fun a : I => ({f a} : Set Bool)) := by
    ext g'; simp [funext_iff]
  rw [Measure.real_def, hpi, Measure.pi_pi]
  have hprod_eq : (∏ a : I, fgkCoordMeasure a.1 {f a}) = ∏ a : I, fgkCoordProb a.1 (f a) :=
    Finset.prod_congr rfl fun a _ => fgkCoordMeasure_singleton a.1 (f a)
  rw [hprod_eq, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun a _ => fgkCoordProb_toReal a.1 (f a)

/-- Product factorization of expectation of a product over `I : Finset ℕ`. -/
theorem fgk_integral_prod (I : Finset ℕ) (φ : ℕ → Bool → ℝ) :
    ∫ ω, (∏ a ∈ I, φ a (ω a)) ∂fgkMeasure =
      ∏ a ∈ I, (fgkCoordProbR a true * φ a true + fgkCoordProbR a false * φ a false) := by
  classical
  have hrew : (fun ω : ℕ → Bool => ∏ a ∈ I, φ a (ω a)) =
      (fun ω : ℕ → Bool => ∏ a : I, φ a.1 (I.restrict ω a)) := by
    ext ω
    exact (Finset.prod_coe_sort I (fun a => φ a (ω a))).symm
  rw [hrew, fgk_integral_restrict I (fun f => ∏ a : I, φ a.1 (f a))]
  have hcomb : ∀ f : I → Bool,
      (∏ a : I, fgkCoordProbR a.1 (f a)) * (∏ a : I, φ a.1 (f a)) =
        ∏ a : I, (fgkCoordProbR a.1 (f a) * φ a.1 (f a)) := fun f =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hcomb]
  rw [← Fintype.prod_sum (fun (a : I) (b : Bool) => fgkCoordProbR a.1 b * φ a.1 b)]
  rw [Finset.prod_coe_sort I (fun a => ∑ b : Bool, fgkCoordProbR a b * φ a b)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]

/-- Number of selected elements `H_J(ω) = |𝒜(ω) ∩ J|`. -/
def binCount (J : Finset ℕ) (ω : ℕ → Bool) : ℕ :=
  (J.filter (fun a => ω a = true)).card

/-- Exact expectation of `x^(binCount J ω)` for any `x : ℝ` and `J ⊆ ℕ_{≥ 1}`. -/
theorem fgk_integral_pow_binCount {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a) (x : ℝ) :
    ∫ ω, x ^ (binCount J ω) ∂fgkMeasure =
      ∏ a ∈ J, (1 + (x - 1) / (a : ℝ)) := by
  have hpow : ∀ ω : ℕ → Bool, x ^ (binCount J ω) = ∏ a ∈ J, (if ω a = true then x else 1) := by
    intro ω
    unfold binCount
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hpow]
  rw [fgk_integral_prod J (fun _ b => if b = true then x else 1)]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := by have := hJ a ha; omega
  simp only [fgkCoordProbR, ha0, ↓reduceIte, Bool.false_eq_true, mul_one]
  ring

/-- Geometric MGF upper bound `𝔼[η^{|𝒜 ∩ J|}] ≤ exp(-(1 - η) ∑_{a ∈ J} 1/a)` for `0 ≤ η ≤ 1`. -/
theorem fgk_integral_pow_binCount_le_exp {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a)
    {η : ℝ} (hη0 : 0 ≤ η) (_hη1 : η ≤ 1) :
    ∫ ω, η ^ (binCount J ω) ∂fgkMeasure ≤
      Real.exp (-(1 - η) * ∑ a ∈ J, (a : ℝ)⁻¹) := by
  rw [fgk_integral_pow_binCount hJ η]
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro a ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hJ a ha
    have h1 : (1 - η) / (a : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith [show 1 + (η - 1) / (a : ℝ) = 1 - (1 - η) / (a : ℝ) by ring]
  · intro a _
    have h := Real.add_one_le_exp ((η - 1) / (a : ℝ))
    have heq2 : (η - 1) / (a : ℝ) = -(1 - η) * (a : ℝ)⁻¹ := by ring
    rw [add_comm] at h
    simpa [heq2] using h

/-- Exponential MGF upper bound `𝔼[exp(t |𝒜 ∩ J|)] ≤ exp((e^t - 1) ∑_{a ∈ J} 1/a)` for `t ≥ 0`. -/
theorem fgk_integral_exp_binCount_le {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * (binCount J ω : ℝ)) ∂fgkMeasure ≤
      Real.exp ((Real.exp t - 1) * ∑ a ∈ J, (a : ℝ)⁻¹) := by
  have hrew : ∀ ω : ℕ → Bool, Real.exp (t * (binCount J ω : ℝ)) = (Real.exp t) ^ (binCount J ω) := by
    intro ω
    rw [← Real.exp_nat_mul, mul_comm]
  simp_rw [hrew]
  rw [fgk_integral_pow_binCount hJ (Real.exp t), Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro a ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hJ a ha
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
    have : 0 ≤ (Real.exp t - 1) / (a : ℝ) := div_nonneg (by linarith) (by linarith)
    linarith
  · intro a _
    have h := Real.add_one_le_exp ((Real.exp t - 1) / (a : ℝ))
    have heq1 : (Real.exp t - 1) / (a : ℝ) + 1 = 1 + (Real.exp t - 1) / (a : ℝ) := by ring
    have heq2 : (Real.exp t - 1) / (a : ℝ) = (Real.exp t - 1) * (a : ℝ)⁻¹ := by ring
    rw [heq1, heq2] at h
    exact h

/-- Exact expected count `𝔼[|𝒜 ∩ J|] = ∑_{a ∈ J} 1/a`. -/
theorem fgk_integral_binCount {J : Finset ℕ} (hJ : ∀ a ∈ J, 1 ≤ a) :
    ∫ ω, (binCount J ω : ℝ) ∂fgkMeasure = ∑ a ∈ J, (a : ℝ)⁻¹ := by
  have hsum : ∀ ω : ℕ → Bool, (binCount J ω : ℝ) = ∑ a ∈ J, (if ω a = true then (1 : ℝ) else 0) := by
    intro ω
    unfold binCount
    rw [Finset.sum_boole]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun a _ => by
    -- each indicator is bounded and measurable, hence integrable on a probability space
    have hmeas : Measurable (fun ω : ℕ → Bool => if ω a = true then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply a) measurable_const)
        measurable_const measurable_const
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      split_ifs <;> norm_num))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : (fun ω : ℕ → Bool => if ω a = true then (1 : ℝ) else 0) =
      (fun ω : ℕ → Bool => ∏ x ∈ ({a} : Finset ℕ), (if ω x = true then (1 : ℝ) else 0)) := by
    ext ω; simp
  rw [h1, fgk_integral_prod {a} (fun _ b => if b = true then (1 : ℝ) else 0)]
  have ha0 : a ≠ 0 := by have := hJ a ha; omega
  simp [fgkCoordProbR, ha0]

/-! ### 4. Harmonic sum comparisons on integer intervals `(A, B] ∩ ℤ` -/

/-- Upper bound on the harmonic sum over `(A, B] ∩ ℤ`: for `1 ≤ A ≤ B`,
`∑_{a ∈ (A, B] ∩ ℤ} 1/a ≤ log(B / A) + 1 / A`. -/
theorem harmonic_sum_Ioc_le {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ a ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun a : ℕ => A < (a : ℝ) ∧ (a : ℝ) ≤ B), (a : ℝ)⁻¹ ≤
      Real.log (B / A) + 1 / A := by
  set S := (Finset.Icc 1 ⌊B⌋₊).filter (fun a : ℕ => A < (a : ℝ) ∧ (a : ℝ) ≤ B)
  by_cases hne : S.Nonempty
  · -- Each a ∈ S except the smallest satisfies 1/a ≤ log(a / (a - 1)); the smallest satisfies 1/a ≤ 1/A
    let m := S.min' hne
    have hm_in : m ∈ S := Finset.min'_mem S hne
    have hm_gt : A < (m : ℝ) := (Finset.mem_filter.mp hm_in).2.1
    have hM_le : ∀ a ∈ S, (a : ℝ) ≤ B := fun a ha => (Finset.mem_filter.mp ha).2.2
    have hS_eq : S = Finset.Icc m ⌊B⌋₊ := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ha1, haB⟩, hlo, hhi⟩
        exact ⟨Finset.min'_le S a (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haB⟩, hlo, hhi⟩), haB⟩
      · rintro ⟨ham, haB⟩
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_in).1).1
        have ha_real : (a : ℝ) ≤ B := le_trans (by exact_mod_cast haB) (Nat.floor_le (by linarith))
        have hm_real : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ham
        exact ⟨⟨le_trans hm1 ham, haB⟩, lt_of_lt_of_le hm_gt hm_real, ha_real⟩
    have hm_le_B : m ≤ ⌊B⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_in).1).2
    -- Split off m and bound ∑_{a ∈ Ioc m ⌊B⌋₊} 1/a ≤ ∑ log(a / (a - 1)) = log(⌊B⌋₊ / m) ≤ log(B / A)
    have hsplit : ∑ a ∈ S, (a : ℝ)⁻¹ = (m : ℝ)⁻¹ + ∑ a ∈ Finset.Ioc m ⌊B⌋₊, (a : ℝ)⁻¹ := by
      rw [hS_eq]
      have hunion : Finset.Icc m ⌊B⌋₊ = insert m (Finset.Ioc m ⌊B⌋₊) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hunion, Finset.sum_insert (by simp)]
    rw [hsplit]
    have hm_inv : (m : ℝ)⁻¹ ≤ 1 / A := by
      rw [one_div]; exact inv_anti₀ (by linarith) hm_gt.le
    have hstep_log : ∀ a ∈ Finset.Ioc m ⌊B⌋₊,
        (a : ℝ)⁻¹ ≤ Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
      intro a ha
      have ham : m < a := (Finset.mem_Ioc.mp ha).1
      have ha2 : 2 ≤ a := by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_in).1).1
        omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
      -- Use 1 - 1/x ≤ log x at x = a / (a - 1) > 0, i.e., 1/a = 1 - (a-1)/a ≤ log(a/(a-1))
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos ha_pos ha1_pos)
      rw [inv_div, Real.log_div (ne_of_gt ha_pos) (ne_of_gt ha1_pos)] at hlog
      have hlhs : 1 - ((a - 1 : ℕ) : ℝ) / (a : ℝ) = (a : ℝ)⁻¹ := by
        rw [hcast]; field_simp [ne_of_gt ha_pos]; ring
      linarith
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_in).1).1
    have htelescope : ∀ M : ℕ, m ≤ M →
        ∑ a ∈ Finset.Ioc m M, (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) =
        Real.log (M : ℝ) - Real.log (m : ℝ) := by
      intro M hM
      induction hM with
      | refl => simp
      | @step k hk ih =>
        have hIoc : Finset.Ioc m (k + 1) = insert (k + 1) (Finset.Ioc m k) := by
          ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; have hmk : m ≤ k := hk; omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have htail : ∑ a ∈ Finset.Ioc m ⌊B⌋₊, (a : ℝ)⁻¹ ≤ Real.log (B / A) := by
      calc ∑ a ∈ Finset.Ioc m ⌊B⌋₊, (a : ℝ)⁻¹
          ≤ ∑ a ∈ Finset.Ioc m ⌊B⌋₊, (Real.log (a : ℝ) - Real.log ((a - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep_log
        _ = Real.log (⌊B⌋₊ : ℝ) - Real.log (m : ℝ) := htelescope ⌊B⌋₊ hm_le_B
        _ ≤ Real.log B - Real.log A := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
            have hf_pos : (0 : ℝ) < (⌊B⌋₊ : ℝ) := by
              have : (1 : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast (le_trans hm1 hm_le_B)
              linarith
            have h1 : Real.log (⌊B⌋₊ : ℝ) ≤ Real.log B := Real.log_le_log hf_pos (Nat.floor_le (by linarith))
            have h2 : Real.log A ≤ Real.log (m : ℝ) := Real.log_le_log (by linarith) hm_gt.le
            linarith
        _ = Real.log (B / A) := (Real.log_div (by linarith) (by linarith)).symm
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div (by linarith)).mpr hAB)
    positivity

/-- Lower bound on the harmonic sum over `(A, B] ∩ ℤ`: for `1 ≤ A ≤ B`,
`log(B / A) - 2 / A ≤ ∑_{a ∈ (A, B] ∩ ℤ} 1/a`. -/
theorem harmonic_sum_Ioc_ge {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log (B / A) - 2 / A ≤
      ∑ a ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun a : ℕ => A < (a : ℝ) ∧ (a : ℝ) ≤ B), (a : ℝ)⁻¹ := by
  set S := (Finset.Icc 1 ⌊B⌋₊).filter (fun a : ℕ => A < (a : ℝ) ∧ (a : ℝ) ≤ B)
  set m := ⌊A⌋₊ + 1
  set M := ⌊B⌋₊
  have hm_gt : A < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one A
  have hm_le : (m : ℝ) ≤ A + 1 := by
    push_cast [m]; linarith [Nat.floor_le (by linarith : 0 ≤ A)]
  have hM_le : (M : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hM_gt : B - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one B]
  by_cases hlt : M < m
  · -- Then B < M + 1 ≤ m ≤ A + 1, so B / A ≤ 1 + 1 / A and log(B/A) ≤ 1 / A ≤ 2 / A!
    have hBM : B < (m : ℝ) := by
      have : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith
    have hBA : B / A ≤ 1 + 1 / A := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 + 1 / A) * A = A + 1 := by field_simp [show A ≠ 0 by linarith]
      linarith
    have hlog : Real.log (B / A) ≤ 1 / A := by
      calc Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
        _ ≤ 1 / A := by linarith
    have hsum_nn : 0 ≤ ∑ a ∈ S, (a : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have hA_inv : 0 ≤ 1 / A := by positivity
    have h2A : 2 / A = 2 * (1 / A) := by ring
    linarith
  · push Not at hlt
    have hS_eq : S = Finset.Icc m M := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, haM⟩, hlo, _⟩
        have hfl : ⌊A⌋₊ < a := by
          have : (⌊A⌋₊ : ℝ) < (a : ℝ) := lt_of_le_of_lt (Nat.floor_le (by linarith)) hlo
          exact_mod_cast this
        exact ⟨by omega, haM⟩
      · rintro ⟨ham, haM⟩
        have ha_real : (a : ℝ) ≤ B := le_trans (by exact_mod_cast haM) hM_le
        have hm_real : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast ham
        exact ⟨⟨by omega, haM⟩, lt_of_lt_of_le hm_gt hm_real, ha_real⟩
    rw [hS_eq]
    -- Each a ∈ [m, M] satisfies log((a+1)/a) ≤ 1/a!
    have hstep : ∀ a ∈ Finset.Icc m M,
        Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ (a : ℝ)⁻¹ := by
      intro a ha
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      rw [← Real.log_div (by positivity) (ne_of_gt ha_pos)]
      calc Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ))
          ≤ ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = (a : ℝ)⁻¹ := by push_cast; field_simp [ne_of_gt ha_pos]; ring
    have htelescope : ∀ K : ℕ, m ≤ K →
        ∑ a ∈ Finset.Icc m K, (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) =
        Real.log ((K + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      intro K hK
      induction hK with
      | refl => simp
      | @step k hk ih =>
        have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; have hmk : m ≤ k := hk; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        ring
    have hsum_ge : Real.log ((M + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ ∑ a ∈ Finset.Icc m M, (a : ℝ)⁻¹ :=
      (htelescope M hlt) ▸ Finset.sum_le_sum hstep
    have hlogM : Real.log B ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hlogm : Real.log (m : ℝ) - Real.log A ≤ 1 / A := by
      rw [← Real.log_div (by linarith) (by linarith)]
      calc Real.log ((m : ℝ) / A) ≤ (m : ℝ) / A - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ (A + 1) / A - 1 := by gcongr
        _ = 1 / A := by field_simp [show A ≠ 0 by linarith]; ring
    rw [Real.log_div (by linarith) (by linarith)]
    have hA_inv : 0 ≤ 1 / A := by positivity
    have h2A : 2 / A = 2 * (1 / A) := by ring
    linarith

end EqualSumsRandomSets
