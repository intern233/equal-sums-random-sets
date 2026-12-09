import EqualSumsRandomSets.EmpiricalPivotBridge
import EqualSumsRandomSets.PrimeEstimates
import EqualSumsRandomSets.RandomModel
import EqualSumsRandomSets.RenewalPathCerts

/-!
# Empirical Pivot Lemma, Concrete `AtomModel` Instances, and Disproof of FGK Conjecture 1

Instantiates `AtomModel` for the three fundamental random models:
1. `fgkAtomModel`: independent integer atoms `n ≥ 2` with weight `n` and probability `1 / n`,
2. `permPoissonAtomModel`: independent cycle-length atoms `n ≥ 2` with weight `n` and
   Poisson-presence probability `1 - exp(-1 / n)`,
3. `primeAtomModel`: independent prime atoms `p ≥ 3` with weight `log p` and probability `1 / p`.

Then bridges `fgkMeasure` to `bernoulliWeight fgkAtomModel.prob`, applies `allGoodBins_exp_tail`
and `PrefixTree.card_bound_of_local_slack` directly to `[D^c, D]` to prove:
* `beta_bound_C`: `∃ C > 0, ∀ k ≥ 2, (k - 1) * β_k^(193/500) ≤ C`,
* `beta_le_pow_neg`: `∀ k ≥ 2, β_k ≤ k^(-500/193)`,
* `zeta_exists_and_disproves_FGK_conjecture1`: `∃ ζ, lim_{k → ∞} log k / log(1/β_k) = ζ`,
  `0.3554943 < ζ ≤ 193/500`, and `η < ζ` (disproving Ford–Green–Koukoulopoulos Conjecture 1).
-/

namespace EqualSumsRandomSets

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 1. Helper Bounds for Exponentials, Floors, and Intervals -/

private lemma exp_one_lt_three' : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  exact exp_one_lt_three'

private lemma floor_exp_sq_ge_one (j : ℕ) : 1 ≤ ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ := by
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_exp (sq_nonneg _)

private lemma log_floor_exp_bounds (x : ℝ) (hx : 0 ≤ x) :
    x - Real.log 2 ≤ Real.log (⌊Real.exp x⌋₊ : ℝ) ∧ Real.log (⌊Real.exp x⌋₊ : ℝ) ≤ x := by
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hA1 : 1 ≤ ⌊Real.exp x⌋₊ := Nat.le_floor (by simpa using hexp1)
  have hApos : (0 : ℝ) < (⌊Real.exp x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Real.exp x⌋₊)
  have hAle : (⌊Real.exp x⌋₊ : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hAlt : Real.exp x < (⌊Real.exp x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp x)
  have hA1R : (1 : ℝ) ≤ (⌊Real.exp x⌋₊ : ℝ) := by exact_mod_cast hA1
  have h2A : Real.exp x ≤ 2 * (⌊Real.exp x⌋₊ : ℝ) := by linarith
  constructor
  · have hdiv : Real.exp x / 2 ≤ (⌊Real.exp x⌋₊ : ℝ) := by linarith
    have hlog := Real.log_le_log (by positivity) hdiv
    rw [Real.log_div (Real.exp_pos x).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hlog
    exact hlog
  · exact (Real.log_le_log hApos hAle).trans (by rw [Real.log_exp])

private lemma card_nat_interval_le {y W : ℝ} (hy : 0 ≤ y) (hW : 0 < W) :
    ((Finset.Icc ⌈y⌉₊ ⌊y + W⌋₊).card : ℝ) ≤ W + 1 := by
  rw [Nat.card_Icc]
  by_cases hle : ⌈y⌉₊ ≤ ⌊y + W⌋₊
  · have hsub : ((⌊y + W⌋₊ + 1 - ⌈y⌉₊ : ℕ) : ℝ) =
        (⌊y + W⌋₊ : ℝ) + 1 - (⌈y⌉₊ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hsub]
    have h1 : (⌊y + W⌋₊ : ℝ) ≤ y + W := Nat.floor_le (by linarith)
    have h2 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    linarith
  · have h0 : ⌊y + W⌋₊ + 1 - ⌈y⌉₊ = 0 := by omega
    rw [h0, Nat.cast_zero]
    linarith

private lemma sum_inv_sq_Ioc_le_one {A B : ℕ} (hA : 1 ≤ A) :
    ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by
  have htele : ∀ n ∈ Finset.Ioc A B,
      ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hAn : A < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by omega
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hnm1, div_sub_div _ _ (by linarith : (n : ℝ) - 1 ≠ 0) hnR.ne']
    have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum, one_div, sq, ← mul_inv]
    rw [one_div]
    exact inv_anti₀ (by nlinarith : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ)) (by nlinarith)
  calc ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) ^ 2
      ≤ ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum htele
    _ ≤ 1 := by
        by_cases hAB : A ≤ B
        · have htel_eq : ∀ M : ℕ, A ≤ M →
              ∑ n ∈ Finset.Ioc A M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
                (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (M : ℝ) := by
            intro M hAM
            induction M, hAM using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              rw [show Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp), ih]
              simp only [Nat.add_sub_cancel]
              ring
          rw [htel_eq B hAB]
          have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
          have hdiv1 : (1 : ℝ) / (A : ℝ) ≤ 1 := div_le_one_of_le₀ hA1 (by positivity)
          have hBnn : (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) := by positivity
          linarith
        · rw [Finset.Ioc_eq_empty (by omega)]; simp

/-! ## 2. Concrete `AtomModel` Instances -/

/-- The Ford–Green–Koukoulopoulos integer atom model: weight `n`, probability `1 / n` for `n ≥ 2`. -/
noncomputable def fgkAtomModel : AtomModel where
  weight := fun n => (n : ℝ)
  prob := fun n => if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0
  shellAtoms := fun j => Finset.Ioc ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ ⌊Real.exp (((j + 1 : ℕ) : ℝ) ^ 2)⌋₊
  C_od := 2
  C_sh := 5
  hCod_pos := by norm_num
  hCsh_pos := by norm_num
  weight_nonneg := fun n => Nat.cast_nonneg n
  prob_nonneg := fun n => by split_ifs <;> positivity
  prob_lt_one := fun n => by
    split_ifs with h
    · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [div_lt_one (by linarith)]; linarith
    · norm_num
  weight_gt_one := fun n hp => by
    by_cases h : 2 ≤ n
    · exact_mod_cast (by omega : 1 < n)
    · simp [h] at hp
  weight_strictMono := fun n₁ n₂ _ _ hlt => by exact_mod_cast hlt
  shellAtoms_spec := fun j n => by
    simp only [Finset.mem_Ioc]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hA1 : 1 ≤ ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ := floor_exp_sq_ge_one j
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      refine ⟨by rw [if_pos hn2]; positivity, ?_, ?_⟩
      · rw [Real.lt_log_iff_exp_lt hn_pos]
        exact (Nat.floor_lt (Real.exp_pos _).le).mp hlo
      · rw [Real.log_le_iff_le_exp hn_pos]
        exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi
    · rintro ⟨hp, hlo, hhi⟩
      have hn2 : 2 ≤ n := by
        by_contra hlt; simp [hlt] at hp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      exact ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt hn_pos).mp hlo),
        (Nat.le_floor_iff (Real.exp_pos _).le).mpr ((Real.log_le_iff_le_exp hn_pos).mp hhi)⟩
  interval_odds_le := fun T b y W hb hy hW => by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (b : ℝ) := two_le_exp_one.trans (Real.exp_le_exp.mpr hb1)
    have hy_ge2 : (2 : ℝ) ≤ y := hexp_ge2.trans hy
    let U := (Finset.range (T + 1)).biUnion
      (fun j => Finset.Ioc ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ ⌊Real.exp (((j + 1 : ℕ) : ℝ) ^ 2)⌋₊)
    let F := U.filter (fun n : ℕ => y ≤ (n : ℝ) ∧ (n : ℝ) ≤ y + W)
    rw [← Finset.sum_filter]
    have hFsub : F ⊆ Finset.Icc ⌈y⌉₊ ⌊y + W⌋₊ := by
      intro n hn
      have ⟨_, hyn, hnyW⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hyn, Nat.le_floor hnyW⟩
    have hterm : ∀ n ∈ F,
        (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0) /
          (1 - if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0) ≤ 2 * Real.exp (-(b : ℝ)) := by
      intro n hn
      have ⟨_, hyn, _⟩ := Finset.mem_filter.mp hn
      have hn2 : 2 ≤ n := by exact_mod_cast (hy_ge2.trans hyn)
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [if_pos hn2]
      have hsimp : ((1 : ℝ) / (n : ℝ)) / (1 - (1 : ℝ) / (n : ℝ)) = 1 / ((n : ℝ) - 1) := by
        field_simp
      rw [hsimp, Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
      have hnm1 : Real.exp (b : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have h1 : (1 : ℝ) / ((n : ℝ) - 1) ≤ 2 / Real.exp (b : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
        linarith
      calc (1 : ℝ) / ((n : ℝ) - 1) * Real.exp (b : ℝ)
          ≤ (2 / Real.exp (b : ℝ)) * Real.exp (b : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 := div_mul_cancel₀ 2 (Real.exp_pos _).ne'
    calc ∑ n ∈ F, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0) /
            (1 - if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0)
        ≤ ∑ _n ∈ F, (2 * Real.exp (-(b : ℝ))) := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * (2 * Real.exp (-(b : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc ⌈y⌉₊ ⌊y + W⌋₊).card : ℝ) * (2 * Real.exp (-(b : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hFsub) (by positivity)
      _ ≤ (W + 1) * (2 * Real.exp (-(b : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_nat_interval_le (by linarith) hW) (by positivity)
      _ = 2 * (W + 1) * Real.exp (-(b : ℝ)) := by ring
  shell_mean_abs_le := fun j => by
    let A := ⌊Real.exp ((j : ℝ) ^ 2)⌋₊
    let B := ⌊Real.exp (((j + 1 : ℕ) : ℝ) ^ 2)⌋₊
    have hA1 : 1 ≤ A := floor_exp_sq_ge_one j
    have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr (by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]))
    have hsum_eq : ∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0) =
        ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_congr rfl fun n hn => by
        have : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        rw [if_pos this]
    rw [hsum_eq]
    have hharm := harmonic_shell_diff hA1 hAB
    have h2A : (2 : ℝ) / (A : ℝ) ≤ 2 := by
      have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      exact div_le_self (by norm_num) hA1R
    have hlogA := log_floor_exp_bounds ((j : ℝ) ^ 2) (sq_nonneg _)
    have hlogB := log_floor_exp_bounds (((j + 1 : ℕ) : ℝ) ^ 2) (sq_nonneg _)
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; exact two_le_exp_one
    have hsq_diff : ((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 = 2 * (j : ℝ) + 1 := by
      push_cast; ring
    have hdiff_log : |(Real.log (B : ℝ) - Real.log (A : ℝ)) - (2 * (j : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have htri : |(∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ)) - (2 * (j : ℝ) + 1)| ≤
        |(∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ)) - (Real.log (B : ℝ) - Real.log (A : ℝ))| +
        |(Real.log (B : ℝ) - Real.log (A : ℝ)) - (2 * (j : ℝ) + 1)| := by
      have h := abs_add_le
        ((∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (n : ℝ)) - (Real.log (B : ℝ) - Real.log (A : ℝ)))
        ((Real.log (B : ℝ) - Real.log (A : ℝ)) - (2 * (j : ℝ) + 1))
      simpa using h
    linarith

/-- The Poisson cycle-presence atom model for permutations and finite-field polynomials:
weight `n`, inclusion probability `1 - exp(-1 / n)` for `n ≥ 2`. -/
noncomputable def permPoissonAtomModel : AtomModel where
  weight := fun n => (n : ℝ)
  prob := fun n => if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0
  shellAtoms := fgkAtomModel.shellAtoms
  C_od := 4
  C_sh := 7
  hCod_pos := by norm_num
  hCsh_pos := by norm_num
  weight_nonneg := fun n => Nat.cast_nonneg n
  prob_nonneg := fun n => by
    split_ifs with h
    · have : Real.exp (-(1 : ℝ) / (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      linarith
    · exact le_rfl
  prob_lt_one := fun n => by
    split_ifs with h
    · linarith [Real.exp_pos (-(1 : ℝ) / (n : ℝ))]
    · norm_num
  weight_gt_one := fun n hp => by
    by_cases h : 2 ≤ n
    · exact_mod_cast (by omega : 1 < n)
    · simp [h] at hp
  weight_strictMono := fun n₁ n₂ _ _ hlt => by exact_mod_cast hlt
  shellAtoms_spec := fun j n => by
    have hiff : (0 < if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) ↔
        0 < fgkAtomModel.prob n := by
      change (0 < if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) ↔
        0 < if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0
      by_cases h : 2 ≤ n
      · rw [if_pos h, if_pos h]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hlt1 : Real.exp (-(1 : ℝ) / (n : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
        exact ⟨fun _ => by positivity, fun _ => by linarith⟩
      · simp [h]
    rw [hiff]
    exact fgkAtomModel.shellAtoms_spec j n
  interval_odds_le := fun T b y W hb hy hW => by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (b : ℝ) := two_le_exp_one.trans (Real.exp_le_exp.mpr hb1)
    have hy_ge2 : (2 : ℝ) ≤ y := hexp_ge2.trans hy
    let U := (Finset.range (T + 1)).biUnion fgkAtomModel.shellAtoms
    let F := U.filter (fun n : ℕ => y ≤ (n : ℝ) ∧ (n : ℝ) ≤ y + W)
    rw [← Finset.sum_filter]
    have hFsub : F ⊆ Finset.Icc ⌈y⌉₊ ⌊y + W⌋₊ := by
      intro n hn
      have ⟨_, hyn, hnyW⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hyn, Nat.le_floor hnyW⟩
    have hterm : ∀ n ∈ F,
        (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) /
          (1 - if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) ≤
          4 * Real.exp (-(b : ℝ)) := by
      intro n hn
      have ⟨_, hyn, _⟩ := Finset.mem_filter.mp hn
      have hn2 : 2 ≤ n := by exact_mod_cast (hy_ge2.trans hyn)
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [if_pos hn2]
      have hsimp : (1 - Real.exp (-(1 : ℝ) / (n : ℝ))) /
            (1 - (1 - Real.exp (-(1 : ℝ) / (n : ℝ)))) =
          Real.exp ((1 : ℝ) / (n : ℝ)) - 1 := by
        have hpos := Real.exp_pos (-(1 : ℝ) / (n : ℝ))
        have heq : 1 - (1 - Real.exp (-(1 : ℝ) / (n : ℝ))) = Real.exp (-(1 : ℝ) / (n : ℝ)) := by ring
        have hneg : -(-(1 : ℝ) / (n : ℝ)) = (1 : ℝ) / (n : ℝ) := by ring
        rw [heq, sub_div, div_self hpos.ne', one_div, ← Real.exp_neg, hneg]
      rw [hsimp]
      -- `exp(1/n) ≤ 1 / (1 - 1/n) = 1 + 1/(n - 1) ≤ 1 + 2/n`
      have h1 : 1 - (1 : ℝ) / (n : ℝ) ≤ Real.exp (-(1 : ℝ) / (n : ℝ)) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / (n : ℝ)); rw [neg_div] at this ⊢; linarith
      have hpos_lhs : 0 < 1 - (1 : ℝ) / (n : ℝ) := by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
        linarith
      have hexp_le : Real.exp ((1 : ℝ) / (n : ℝ)) ≤ (1 - (1 : ℝ) / (n : ℝ))⁻¹ := by
        have hinv := inv_anti₀ hpos_lhs h1
        rwa [← Real.exp_neg, neg_div, neg_neg] at hinv
      have hinv_le : (1 - (1 : ℝ) / (n : ℝ))⁻¹ - 1 ≤ 2 / (n : ℝ) := by
        have heq : (1 - (1 : ℝ) / (n : ℝ))⁻¹ - 1 = (1 : ℝ) / ((n : ℝ) - 1) := by
          have h1n : (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
          rw [h1n, inv_div]; have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [heq, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hdiv_exp : 2 / (n : ℝ) ≤ 4 * Real.exp (-(b : ℝ)) := by
        rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
        have hbn : Real.exp (b : ℝ) ≤ (n : ℝ) := hy.trans hyn
        calc (2 / (n : ℝ)) * Real.exp (b : ℝ)
            ≤ (2 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hbn (by positivity)
          _ = 2 := div_mul_cancel₀ 2 (by linarith)
          _ ≤ 4 := by norm_num
      linarith
    calc ∑ n ∈ F, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) /
            (1 - if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0)
        ≤ ∑ _n ∈ F, (4 * Real.exp (-(b : ℝ))) := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * (4 * Real.exp (-(b : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc ⌈y⌉₊ ⌊y + W⌋₊).card : ℝ) * (4 * Real.exp (-(b : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hFsub) (by positivity)
      _ ≤ (W + 1) * (4 * Real.exp (-(b : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_nat_interval_le (by linarith) hW) (by positivity)
      _ = 4 * (W + 1) * Real.exp (-(b : ℝ)) := by ring
  shell_mean_abs_le := fun j => by
    let A := ⌊Real.exp ((j : ℝ) ^ 2)⌋₊
    let B := ⌊Real.exp (((j + 1 : ℕ) : ℝ) ^ 2)⌋₊
    have hA1 : 1 ≤ A := floor_exp_sq_ge_one j
    have hfgk := fgkAtomModel.shell_mean_abs_le j
    change |∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0) - (2 * (j : ℝ) + 1)| ≤ 5 at hfgk
    change |∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) - (2 * (j : ℝ) + 1)| ≤ 7
    have hdiff : |(∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0)) -
        (∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0))| ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Ioc A B,
              |(if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0) -
                (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0)|
          ≤ ∑ n ∈ Finset.Ioc A B, ((1 : ℝ) / (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [if_pos hn2, if_pos hn2]
            have hx_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
            -- `1/n - (1/n)^2 ≤ 1 - exp(-1/n) ≤ 1/n`
            have hup : 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := by
              have := Real.add_one_le_exp (-(1 : ℝ) / (n : ℝ)); rw [neg_div] at this ⊢; linarith
            have hlo : (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 2 ≤
                1 - Real.exp (-(1 : ℝ) / (n : ℝ)) := by
              have hexp1 : 1 + (1 : ℝ) / (n : ℝ) ≤ Real.exp ((1 : ℝ) / (n : ℝ)) := by
                linarith [Real.add_one_le_exp ((1 : ℝ) / (n : ℝ))]
              have hinv : Real.exp (-(1 : ℝ) / (n : ℝ)) ≤ (1 + (1 : ℝ) / (n : ℝ))⁻¹ := by
                have := inv_anti₀ (by positivity : 0 < 1 + (1 : ℝ) / (n : ℝ)) hexp1
                rwa [← Real.exp_neg, ← neg_div] at this
              have halg : (1 : ℝ) / (n : ℝ) - ((1 : ℝ) / (n : ℝ)) ^ 2 ≤
                  1 - (1 + (1 : ℝ) / (n : ℝ))⁻¹ := by
                have hpos1 : 0 < 1 + (1 : ℝ) / (n : ℝ) := by positivity
                have h1 : 1 - (1 + (1 : ℝ) / (n : ℝ))⁻¹ =
                    ((1 : ℝ) / (n : ℝ)) / (1 + (1 : ℝ) / (n : ℝ)) := by
                  field_simp; ring
                rw [h1, le_div_iff₀ hpos1]
                nlinarith [sq_nonneg ((1 : ℝ) / (n : ℝ))]
              linarith
            rw [abs_le]; constructor <;> linarith
        _ ≤ 1 := sum_inv_sq_Ioc_le_one hA1
    have htri : |(∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0)) -
          (2 * (j : ℝ) + 1)| ≤
        |(∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0)) -
          (∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0))| +
        |(∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0)) - (2 * (j : ℝ) + 1)| := by
      have h := abs_add_le
        ((∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then 1 - Real.exp (-(1 : ℝ) / (n : ℝ)) else 0)) -
          (∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0)))
        ((∑ n ∈ Finset.Ioc A B, (if 2 ≤ n then (1 : ℝ) / (n : ℝ) else 0)) - (2 * (j : ℝ) + 1))
      simpa using h
    linarith

/-- The odd-prime atom model for Hooley's `Δ(n)`: weight `log p`, probability `1 / p`
for primes `p ≥ 3`. -/
noncomputable def primeAtomModel : AtomModel where
  weight := fun n => Real.log (n : ℝ)
  prob := fun n => if n.Prime ∧ 3 ≤ n then (1 : ℝ) / (n : ℝ) else 0
  shellAtoms := fun j =>
    (Finset.Ioc ⌊Real.exp (Real.exp ((j : ℝ) ^ 2))⌋₊ ⌊Real.exp (Real.exp (((j + 1 : ℕ) : ℝ) ^ 2))⌋₊).filter
      (fun n => n.Prime ∧ 3 ≤ n)
  C_od := 20
  C_sh := mertens_prime_square_shell.choose + 5
  hCod_pos := by norm_num
  hCsh_pos := by linarith [mertens_prime_square_shell.choose_spec.1]
  weight_nonneg := fun n => Real.log_natCast_nonneg n
  prob_nonneg := fun n => by split_ifs <;> positivity
  prob_lt_one := fun n => by
    split_ifs with h
    · have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.2
      rw [div_lt_one (by linarith)]; linarith
    · norm_num
  weight_gt_one := fun n hp => by
    by_cases h : n.Prime ∧ 3 ≤ n
    · have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.2
      exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3n)
    · simp [h] at hp
  weight_strictMono := fun n₁ n₂ hp1 _ hlt => by
    have hn1 : 3 ≤ n₁ := by
      by_contra h; simp [h] at hp1
    exact Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
  shellAtoms_spec := fun j n => by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp, h3⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
        one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h3))
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      refine ⟨by rw [if_pos ⟨hp, h3⟩]; positivity, ?_, ?_⟩
      · rw [Real.lt_log_iff_exp_lt hlogn_pos, Real.lt_log_iff_exp_lt hn_pos]
        exact (Nat.floor_lt (Real.exp_pos _).le).mp hlo
      · rw [Real.log_le_iff_le_exp hlogn_pos, Real.log_le_iff_le_exp hn_pos]
        exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi
    · rintro ⟨hprob, hlo, hhi⟩
      have ⟨hp, h3⟩ : n.Prime ∧ 3 ≤ n := by
        by_contra h; simp [h] at hprob
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        lt_trans (by norm_num) (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h3)))
      exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).mpr
            ((Real.lt_log_iff_exp_lt hn_pos).mp ((Real.lt_log_iff_exp_lt hlogn_pos).mp hlo)),
          (Nat.le_floor_iff (Real.exp_pos _).le).mpr
            ((Real.log_le_iff_le_exp hn_pos).mp ((Real.log_le_iff_le_exp hlogn_pos).mp hhi))⟩, hp, h3⟩
  interval_odds_le := fun T b y W hb hy hW => by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (b : ℝ) := two_le_exp_one.trans (Real.exp_le_exp.mpr hb1)
    have hy1 : (1 : ℝ) ≤ y := by linarith
    let K : ℕ := ⌊W⌋₊ + 1
    have hK_le : (K : ℝ) ≤ W + 1 := by
      have := Nat.floor_le hW.le; push_cast [K]; linarith
    let U := (Finset.range (T + 1)).biUnion fun j =>
      (Finset.Ioc ⌊Real.exp (Real.exp ((j : ℝ) ^ 2))⌋₊ ⌊Real.exp (Real.exp (((j + 1 : ℕ) : ℝ) ^ 2))⌋₊).filter
        (fun n => n.Prime ∧ 3 ≤ n)
    let F := U.filter (fun n : ℕ => y ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ y + W)
    rw [← Finset.sum_filter]
    let Bsub : ℕ → Finset ℕ := fun m =>
      (Finset.Icc 1 ⌊Real.exp (y + (m : ℝ) + 1)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ y + (m : ℝ) ≤ Real.log (p : ℝ))
    have hFcov : F ⊆ (Finset.range K).biUnion Bsub := by
      intro p hp
      have ⟨hpU, hylo, hyhi⟩ := Finset.mem_filter.mp hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hpU
      have ⟨hp_prime, hp3⟩ := (Finset.mem_filter.mp hpj).2
      let m : ℕ := ⌊Real.log (p : ℝ) - y⌋₊
      have hm_lt : m < K := by
        have hle_m : m ≤ ⌊W⌋₊ := Nat.floor_mono (by linarith)
        omega
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hp_prime, ?_⟩
      · have hlt1 : Real.log (p : ℝ) - y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hple : (p : ℝ) ≤ Real.exp (y + (m : ℝ) + 1) :=
          (Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < (p : ℝ))).mp (by linarith : Real.log (p : ℝ) ≤ y + (m : ℝ) + 1)
        exact Nat.le_floor hple
      · have hle_fl : (m : ℝ) ≤ Real.log (p : ℝ) - y := Nat.floor_le (by linarith)
        linarith
    have hterm_eq : ∀ p ∈ F,
        (if p.Prime ∧ 3 ≤ p then (1 : ℝ) / (p : ℝ) else 0) /
          (1 - if p.Prime ∧ 3 ≤ p then (1 : ℝ) / (p : ℝ) else 0) =
          (1 : ℝ) / ((p : ℝ) - 1) := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
      have hcond := (Finset.mem_filter.mp hpj).2
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.2
      rw [if_pos hcond]
      field_simp
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4, hexp2]; nlinarith [two_le_exp_one]
    have hconst : 2 * Real.log 4 * Real.exp 1 ≤ 20 := by
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), exp_one_lt_three', Real.exp_pos 1]
    have hBbound : ∀ m ∈ Finset.range K,
        ∑ p ∈ Bsub m, (1 : ℝ) / ((p : ℝ) - 1) ≤ 20 * Real.exp (-(b : ℝ)) := by
      intro m _
      have hym1 : (1 : ℝ) ≤ y + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 := prime_log_interval_odds_sum_le (y := y + (m : ℝ)) (L := 1) hym1 (by norm_num)
      have hden : Real.exp (b : ℝ) ≤ y + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : 2 * Real.log 4 * Real.exp 1 / (y + (m : ℝ)) ≤ 20 / Real.exp (b : ℝ) := by
        calc 2 * Real.log 4 * Real.exp 1 / (y + (m : ℝ))
            ≤ 20 / (y + (m : ℝ)) := div_le_div_of_nonneg_right hconst (by linarith)
          _ ≤ 20 / Real.exp (b : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hden
      rw [show (20 : ℝ) * Real.exp (-(b : ℝ)) = 20 / Real.exp (b : ℝ) by rw [Real.exp_neg, div_eq_mul_inv]]
      exact h1.trans h2
    calc ∑ n ∈ F, (if n.Prime ∧ 3 ≤ n then (1 : ℝ) / (n : ℝ) else 0) /
            (1 - if n.Prime ∧ 3 ≤ n then (1 : ℝ) / (n : ℝ) else 0)
        = ∑ p ∈ F, (1 : ℝ) / ((p : ℝ) - 1) := Finset.sum_congr rfl hterm_eq
      _ ≤ ∑ p ∈ (Finset.range K).biUnion Bsub, (1 : ℝ) / ((p : ℝ) - 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hFcov fun p hp _ => ?_
          obtain ⟨m, _, hpm⟩ := Finset.mem_biUnion.mp hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.1.two_le
          exact div_nonneg (by norm_num) (by linarith)
      _ ≤ ∑ m ∈ Finset.range K, ∑ p ∈ Bsub m, (1 : ℝ) / ((p : ℝ) - 1) := by
          have hnn_B : ∀ (m : ℕ), ∀ p ∈ Bsub m, (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
            intro m p hpm
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.1.two_le
            exact div_nonneg (by norm_num) (by linarith)
          clear hFcov hterm_eq hBbound hK_le
          induction K with
          | zero => simp
          | succ k ih =>
            rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert (by simp)]
            have hle_u : ∑ p ∈ Bsub k ∪ (Finset.range k).biUnion Bsub, (1 : ℝ) / ((p : ℝ) - 1) ≤
                (∑ p ∈ Bsub k, (1 : ℝ) / ((p : ℝ) - 1)) +
                ∑ p ∈ (Finset.range k).biUnion Bsub, (1 : ℝ) / ((p : ℝ) - 1) := by
              rw [← Finset.sum_union_inter]
              have hnn_int : 0 ≤ ∑ p ∈ Bsub k ∩ (Finset.range k).biUnion Bsub, (1 : ℝ) / ((p : ℝ) - 1) :=
                Finset.sum_nonneg fun p hp => hnn_B k p (Finset.mem_inter.mp hp).1
              linarith
            linarith
      _ ≤ ∑ _m ∈ Finset.range K, (20 * Real.exp (-(b : ℝ))) := Finset.sum_le_sum hBbound
      _ = (K : ℝ) * (20 * Real.exp (-(b : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (W + 1) * (20 * Real.exp (-(b : ℝ))) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 20 * (W + 1) * Real.exp (-(b : ℝ)) := by ring
  shell_mean_abs_le := fun j => by
    let C_mert := mertens_prime_square_shell.choose
    have hCmert_pos : 0 < C_mert := mertens_prime_square_shell.choose_spec.1
    have hCmert := mertens_prime_square_shell.choose_spec.2
    let A := ⌊Real.exp (Real.exp ((j : ℝ) ^ 2))⌋₊
    let B := ⌊Real.exp (Real.exp (((j + 1 : ℕ) : ℝ) ^ 2))⌋₊
    have hsum_eq :
        ∑ n ∈ (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n),
          (if n.Prime ∧ 3 ≤ n then (1 : ℝ) / (n : ℝ) else 0) =
        ∑ p ∈ (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
    rw [hsum_eq]
    by_cases hj : 1 ≤ j
    · have hA3 : 3 ≤ A := by
        apply Nat.le_floor
        push_cast
        have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          nlinarith
        have h2 : (2 : ℝ) ≤ Real.exp ((j : ℝ) ^ 2) := two_le_exp_one.trans (Real.exp_le_exp.mpr hj1)
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [two_le_exp_one]
        exact h3.trans (Real.exp_le_exp.mpr h2)
      have hfil_eq : (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n) =
          (Finset.Ioc A B).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hI, hp, _⟩; exact ⟨hI, hp⟩
        · rintro ⟨hI, hp⟩; exact ⟨hI, hp, by omega⟩
      rw [hfil_eq]
      have hm := hCmert j hj
      have hexp_le1 : Real.exp (-((j : ℝ) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      have h1 : C_mert * Real.exp (-((j : ℝ) ^ 2)) ≤ C_mert :=
        mul_le_of_le_one_right hCmert_pos.le hexp_le1
      linarith
    · have hj0 : j = 0 := by omega
      subst hj0
      have hB1 : 1 ≤ B := by
        dsimp only [B]; rw [Nat.one_le_floor_iff]; exact Real.one_le_exp (Real.exp_pos _).le
      have hnn : 0 ≤ ∑ p ∈ (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hle_Icc : ∑ p ∈ (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n), (1 : ℝ) / (p : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 B, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
        have ⟨hI, _, hp3⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ioc.mp hI).2⟩
      have hle_log : ∑ n ∈ Finset.Icc 1 B, (1 : ℝ) / (n : ℝ) ≤ Real.log (B : ℝ) + 1 :=
        sum_inv_Icc_le_log_add_one hB1
      have hlogB : Real.log (B : ℝ) ≤ Real.exp 1 := by
        have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        have hBle : (B : ℝ) ≤ Real.exp (Real.exp 1) := by
          dsimp only [B]; simpa using Nat.floor_le (Real.exp_pos (Real.exp 1)).le
        calc Real.log (B : ℝ) ≤ Real.log (Real.exp (Real.exp 1)) := Real.log_le_log hBpos hBle
          _ = Real.exp 1 := Real.log_exp _
      have hsum_le4 : ∑ p ∈ (Finset.Ioc A B).filter (fun n => n.Prime ∧ 3 ≤ n), (1 : ℝ) / (p : ℝ) ≤ 4 := by
        linarith [exp_one_lt_three']
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [abs_le]; constructor <;> linarith

/-! ## 3. Bridge from `fgkMeasure` to `bernoulliWeight fgkAtomModel.prob` -/

/-- Exact finite-window identity equating `fgkMeasure` probabilities on any finite set `U`
of integers `≥ 2` to `bernoulliWeight fgkAtomModel.prob U`. -/
theorem fgkMeasure_eq_bernoulliWeight_sum {U : Finset ℕ} (hU2 : ∀ a ∈ U, 2 ≤ a)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    (fgkMeasure {ω : ℕ → Bool | P (U.filter fun a => ω a = true)}).toReal =
      ∑ S ∈ U.powerset.filter P, bernoulliWeight fgkAtomModel.prob U S := by
  let S_of : (U → Bool) → Finset ℕ := fun f =>
    (Finset.univ.filter fun a : U => f a = true).image Subtype.val
  have hS_eq : ∀ ω : ℕ → Bool, S_of (U.restrict ω) = U.filter (fun a => ω a = true) := by
    intro ω; ext a
    simp only [S_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, hb⟩, htrue, rfl⟩; exact ⟨hb, htrue⟩
    · rintro ⟨haU, htrue⟩; exact ⟨⟨a, haU⟩, htrue, rfl⟩
  have hset_eq : {ω : ℕ → Bool | P (U.filter fun a => ω a = true)} =
      {ω : ℕ → Bool | P (S_of (U.restrict ω))} := by
    ext ω; simp [hS_eq ω]
  rw [hset_eq, fgkMeasure_restrict_eq_sum U (fun f => P (S_of f))]
  have hne_top : ∀ f : U → Bool,
      (if P (S_of f) then ∏ a : U, fgkCoordProb a.1 (f a) else 0) ≠ ⊤ := by
    intro f; split_ifs
    · exact ENNReal.prod_ne_top fun a _ => fgkCoordProb_ne_top a.1 (f a)
    · simp
  rw [ENNReal.toReal_sum (fun f _ => hne_top f)]
  have hterm_real : ∀ f : U → Bool,
      (if P (S_of f) then ∏ a : U, fgkCoordProb a.1 (f a) else 0).toReal =
        if P (S_of f) then bernoulliWeight fgkAtomModel.prob U (S_of f) else 0 := by
    intro f
    split_ifs with hPf
    · rw [ENNReal.toReal_prod]
      unfold bernoulliWeight
      rw [← Finset.prod_coe_sort U]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [fgkCoordProb_toReal]
      have ha2 : 2 ≤ a.1 := hU2 a.1 a.2
      have ha0 : a.1 ≠ 0 := by omega
      have hmem_iff : a.1 ∈ S_of f ↔ f a = true := by
        simp only [S_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, hval⟩
          have : b = a := Subtype.ext hval
          rwa [← this]
        · intro hfa; exact ⟨a, hfa, rfl⟩
      cases hfa : f a with
      | true =>
        have hmem : a.1 ∈ S_of f := hmem_iff.mpr hfa
        simp only [fgkCoordProbR, fgkAtomModel, if_neg ha0, if_pos ha2, if_pos hmem, ↓reduceIte, one_div]
      | false =>
        have hnmem : a.1 ∉ S_of f := fun h => by rw [hmem_iff.mp h] at hfa; exact Bool.noConfusion hfa
        simp only [fgkCoordProbR, fgkAtomModel, if_neg ha0, if_pos ha2, if_neg hnmem, Bool.false_eq_true, ↓reduceIte, one_div]
    · simp
  simp_rw [hterm_real]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f _ => S_of f) ?_ ?_ ?_ ?_
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha => ?_, (Finset.mem_filter.mp hf).2⟩
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.2
  · intro f₁ _ f₂ _ heq
    funext a
    have h1 : a.1 ∈ S_of f₁ ↔ f₁ a = true := by
      simp only [S_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨b, hb, hv⟩ => Subtype.ext hv ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    have h2 : a.1 ∈ S_of f₂ ↔ f₂ a = true := by
      simp only [S_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨b, hb, hv⟩ => Subtype.ext hv ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    rw [heq] at h1
    cases hf1 : f₁ a <;> cases hf2 : f₂ a
    · rfl
    · exfalso; have := h1.mp (h2.mpr hf2); rw [hf1] at this; exact Bool.noConfusion this
    · exfalso; have := h2.mp (h1.mpr hf1); rw [hf2] at this; exact Bool.noConfusion this
    · rfl
  · intro S hS
    have ⟨hSp, hPS⟩ := Finset.mem_filter.mp hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp hSp
    let f : U → Bool := fun a => decide (a.1 ∈ S)
    have hSf : S_of f = S := by
      ext a
      simp only [S_of, f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      exact ⟨fun ⟨b, hb, hv⟩ => hv ▸ hb, fun ha => ⟨⟨a, hSU ha⟩, ha, rfl⟩⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSf.symm ▸ hPS⟩, hSf⟩
  · intro _ _; rfl

/-! ## 4. Unconditional Upper Bound on `β_k` and Disproof of FGK Conjecture 1 -/

private lemma followRev_allRows_sub {L : ℕ} {scale : Fin L → ℝ} :
    ∀ {T sub : PrefixTree L} {w : List Bool},
      T.Valid scale → T.followRev w = some sub → sub.allRows ⊆ T.allRows := by
  intro T sub w hV hw
  induction w generalizing T sub with
  | nil =>
    simp only [PrefixTree.followRev, Option.some.injEq] at hw
    subst hw; exact Subset.rfl
  | cons b w' ih =>
    simp only [PrefixTree.followRev, Option.bind_eq_some_iff] at hw
    obtain ⟨mid, hmid, hch⟩ := hw
    have hmidV := PrefixTree.followRev_valid hV w' hmid
    have hsub_mid : sub.allRows ⊆ mid.allRows := by
      cases mid with
      | leaf _ => simp [PrefixTree.child] at hch
      | node i rows l r =>
        cases b with
        | false =>
          simp only [PrefixTree.child, Option.some.injEq] at hch
          subst hch; rw [PrefixTree.allRows, hmidV.1]; exact Finset.subset_union_left
        | true =>
          simp only [PrefixTree.child, Option.some.injEq] at hch
          subst hch; rw [PrefixTree.allRows, hmidV.1]; exact Finset.subset_union_right
    exact hsub_mid.trans (ih hV hmid)

private lemma mem_fgkAtomSet_of_log_lt {a J : ℕ} (ha2 : 2 ≤ a)
    (hloga_lt : Real.log (a : ℝ) < (J : ℝ) ^ 2) :
    a ∈ fgkAtomModel.atomSet J := by
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  let r := Real.sqrt (Real.log (a : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hloga_pos
  have hr_sq : r ^ 2 = Real.log (a : ℝ) := Real.sq_sqrt hloga_pos.le
  have hr_lt_J : r < (J : ℝ) := by
    by_contra hge; push Not at hge
    have : (J : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
    linarith
  let m := Nat.floor r
  have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr_pos.le
  have hm_lt : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have hmem_ex : ∃ j < J, (j : ℝ) ^ 2 < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
    by_cases heq : (m : ℝ) = r
    · have hm1 : 1 ≤ m := by
        by_contra hm0; have hm_eq0 : m = 0 := by omega
        rw [hm_eq0, Nat.cast_zero] at heq; linarith
      refine ⟨m - 1, ?_, ?_, ?_⟩
      · have : (m : ℝ) < (J : ℝ) := heq.symm ▸ hr_lt_J
        have hmJ : m < J := by exact_mod_cast this
        omega
      · have hm1_lt : ((m - 1 : ℕ) : ℝ) < r := by
          rw [Nat.cast_sub hm1, Nat.cast_one, heq]; linarith
        have : ((m - 1 : ℕ) : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
        linarith
      · have hsucc : m - 1 + 1 = m := by omega
        rw [hsucc, heq, hr_sq]
    · have hm_lt_r : (m : ℝ) < r := lt_of_le_of_ne hm_le heq
      refine ⟨m, ?_, ?_, ?_⟩
      · have : (m : ℝ) < (J : ℝ) := hm_lt_r.trans hr_lt_J
        exact_mod_cast this
      · have : (m : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      · have : r ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [hr_pos]
        linarith
  obtain ⟨j, hjJ, hlo_j, hhi_j⟩ := hmem_ex
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩
  exact (fgkAtomModel.shellAtoms_spec j a).mpr ⟨by simp [fgkAtomModel, ha2]; positivity, hlo_j, hhi_j⟩

private lemma fgk_good_implies_k_bound
    {C_tree : ℝ} (hCtree : 0 < C_tree)
    (htree_card : ∀ {L : ℕ} {scale : Fin L → ℝ} (_ : ∀ i, 0 < scale i) (_ : StrictMono scale)
      {Y : Finset (Fin L → Bool)} (hY : Y.Nonempty) {t_lo : ℝ} (_ : 0 ≤ t_lo),
      let T := PrefixTree.build scale Y hY
      (∀ (w : List Bool) (sub : PrefixTree L), T.followRev w = some sub →
        0 < sub.splitScale scale → t_lo ≤ sub.splitScale scale) →
      (∀ (w : List Bool) (sub : PrefixTree L), T.followRev w = some sub →
        0 < sub.splitScale scale →
        ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
          epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale scale (vecToWord s) ≤
        sub.splitScale scale) →
      ((Y.card : ℝ) - 1) * t_lo ^ ((193 : ℝ) / 500) ≤
        C_tree * (T.splitScale scale) ^ ((193 : ℝ) / 500))
    {k T_cut B_top J_max : ℕ} {D c : ℝ}
    (hk : 2 ≤ k) (hc0 : 0 < c) (hD_gt1 : 1 < D)
    (hT_ge : B_loc ≤ T_cut) (hT_le : (T_cut : ℝ) ≤ c * Real.log D)
    (hBtop_ge : Real.log D ≤ (B_top : ℝ))
    {S : Finset ℕ} (hSU : S ⊆ fgkAtomModel.atomSet J_max)
    (hall_good : AllGoodBins fgkAtomModel T_cut B_top S)
    (heq : HasKEqualSums ((S ∩ closedWindow D c : Finset ℕ) : Set ℕ) k) :
    ((k : ℝ) - 1) * c ^ ((193 : ℝ) / 500) ≤ C_tree := by
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  rcases heq with ⟨s_sum, F, hFcard, hF⟩
  let indOf : Finset ℕ → (Fin S.card → Bool) := fun A idx => decide (atomOf S idx ∈ A)
  let Y : Finset (Fin S.card → Bool) := F.image indOf
  have hind_inj : Set.InjOn indOf ↑F := by
    intro A₁ hA₁ A₂ hA₂ hEq
    have hA1S : A₁ ⊆ S := fun a ha =>
      (Finset.mem_inter.mp (Finset.mem_coe.mp ((hF A₁ (Finset.mem_coe.mp hA₁)).1 a ha))).1
    have hA2S : A₂ ⊆ S := fun a ha =>
      (Finset.mem_inter.mp (Finset.mem_coe.mp ((hF A₂ (Finset.mem_coe.mp hA₂)).1 a ha))).1
    ext a
    constructor
    · intro ha
      have haS := hA1S ha
      have hbit := congrFun hEq (idxOfAtom S a haS)
      simp only [indOf, atomOf_idxOfAtom S haS, decide_eq_decide] at hbit
      exact hbit.mp ha
    · intro ha
      have haS := hA2S ha
      have hbit := congrFun hEq (idxOfAtom S a haS)
      simp only [indOf, atomOf_idxOfAtom S haS, decide_eq_decide] at hbit
      exact hbit.mpr ha
  have hYcard : Y.card = k := by rw [Finset.card_image_of_injOn hind_inj, hFcard]
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_ind : ∀ A ∈ F,
      (∑ idx : Fin S.card, if indOf A idx then fgkAtomModel.weight (atomOf S idx) else 0) =
        (s_sum : ℝ) := by
    intro A hA
    have hAS : A ⊆ S := fun a ha =>
      (Finset.mem_inter.mp (Finset.mem_coe.mp ((hF A hA).1 a ha))).1
    have hsumA : A.sum id = s_sum := (hF A hA).2
    have h1 : (∑ idx : Fin S.card, if indOf A idx then fgkAtomModel.weight (atomOf S idx) else 0) =
        ∑ a ∈ S, if a ∈ A then (a : ℝ) else 0 := by
      refine Finset.sum_bij (fun idx _ => atomOf S idx)
        (fun idx _ => atomOf_mem S idx)
        (fun _ _ _ _ h => (atomOf_strictMono S).injective h)
        (fun a ha => ⟨idxOfAtom S a ha, Finset.mem_univ _, atomOf_idxOfAtom S ha⟩)
        (fun idx _ => by simp [indOf, fgkAtomModel])
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAS]
    rw [← hsumA]; simp [Nat.cast_sum]
  have hYnear : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      |(∑ idx : Fin S.card, if y₁ idx then fgkAtomModel.weight (atomOf S idx) else 0) -
       (∑ idx : Fin S.card, if y₂ idx then fgkAtomModel.weight (atomOf S idx) else 0)| ≤ 1 := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hy₂
    rw [hsum_ind A₁ hA₁, hsum_ind A₂ hA₂, sub_self, abs_zero]
    norm_num
  let T := PrefixTree.build (scaleOf fgkAtomModel S) Y hYne
  obtain ⟨hT_rows, hT_V, _⟩ :=
    PrefixTree.build_spec (scaleOf_pos fgkAtomModel hSU) (scaleOf_strictMono fgkAtomModel hSU) Y hYne
  have hsub_window : ∀ (w : List Bool) (sub : PrefixTree S.card), T.followRev w = some sub →
      0 < sub.splitScale (scaleOf fgkAtomModel S) →
      c * Real.log D ≤ sub.splitScale (scaleOf fgkAtomModel S) ∧
        sub.splitScale (scaleOf fgkAtomModel S) ≤ Real.log D := by
    intro w sub hw hpos_sub
    have hsubV := PrefixTree.followRev_valid hT_V w hw
    have hsub_rows : sub.allRows ⊆ Y := by
      rw [← hT_rows]; exact followRev_allRows_sub hT_V hw
    cases sub with
    | leaf _ => simp [PrefixTree.splitScale] at hpos_sub
    | node idx rows l r =>
      rcases hsubV with ⟨hrows, _, ⟨val, hlval, hrval⟩, _, _, _, _, hlV, hrV⟩
      have hyL : l.pickRep ∈ Y :=
        hsub_rows (by rw [PrefixTree.allRows, hrows]; exact Finset.mem_union_left _ (PrefixTree.pickRep_mem hlV))
      have hyR : r.pickRep ∈ Y :=
        hsub_rows (by rw [PrefixTree.allRows, hrows]; exact Finset.mem_union_right _ (PrefixTree.pickRep_mem hrV))
      obtain ⟨A₁, hA₁, hE1⟩ := Finset.mem_image.mp hyL
      obtain ⟨A₂, hA₂, hE2⟩ := Finset.mem_image.mp hyR
      have hdiff : indOf A₁ idx ≠ indOf A₂ idx := by
        rw [hE1, hE2, hlval _ (PrefixTree.pickRep_mem hlV), hrval _ (PrefixTree.pickRep_mem hrV)]
        cases val <;> simp
      have ha_win : atomOf S idx ∈ closedWindow D c := by
        by_contra hnot
        have h1 : atomOf S idx ∉ A₁ := fun h =>
          hnot (Finset.mem_inter.mp (Finset.mem_coe.mp ((hF A₁ hA₁).1 _ h))).2
        have h2 : atomOf S idx ∉ A₂ := fun h =>
          hnot (Finset.mem_inter.mp (Finset.mem_coe.mp ((hF A₂ hA₂).1 _ h))).2
        apply hdiff; simp [indOf, h1, h2]
      have ⟨ha1, hlo, hhi⟩ := mem_closedWindow_iff.mp ha_win
      have ha_pos : (0 : ℝ) < (atomOf S idx : ℝ) := by positivity
      have hD_pos : 0 < D := by linarith
      have hsc_lo : c * Real.log D ≤ Real.log (atomOf S idx : ℝ) := by
        calc c * Real.log D = Real.log (D ^ c) := (Real.log_rpow hD_pos c).symm
          _ ≤ Real.log (atomOf S idx : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hD_pos c) hlo
      have hsc_hi : Real.log (atomOf S idx : ℝ) ≤ Real.log D := Real.log_le_log ha_pos hhi
      exact ⟨by simpa [PrefixTree.splitScale, scaleOf, fgkAtomModel] using hsc_lo,
        by simpa [PrefixTree.splitScale, scaleOf, fgkAtomModel] using hsc_hi⟩
  have hT_split_le : T.splitScale (scaleOf fgkAtomModel S) ≤ Real.log D := by
    by_cases hpos : 0 < T.splitScale (scaleOf fgkAtomModel S)
    · exact (hsub_window [] T rfl hpos).2
    · linarith
  have hloc : ∀ (w : List Bool) (sub : PrefixTree S.card), T.followRev w = some sub →
      0 < sub.splitScale (scaleOf fgkAtomModel S) →
      ∑ k' ∈ Finset.Icc 1 6, ∑ s : Fin k' → Bool,
        epsSlack * priceCoeff k' (bitsRev (vecToWord s)) *
          sub.nodeScale (scaleOf fgkAtomModel S) (vecToWord s) ≤
      sub.splitScale (scaleOf fgkAtomModel S) := by
    intro w sub hw hpos_sub
    have hsubV := PrefixTree.followRev_valid hT_V w hw
    have ⟨hlo, hhi⟩ := hsub_window w sub hw hpos_sub
    let b_sub := Nat.floor (sub.splitScale (scaleOf fgkAtomModel S))
    have hb_ge_T : T_cut ≤ b_sub := Nat.le_floor (hT_le.trans hlo)
    have hb_le_top : b_sub ≤ B_top := by
      have := Nat.floor_le (PrefixTree.splitScale_nonneg (scaleOf_pos fgkAtomModel hSU) sub)
      exact_mod_cast (this.trans (hhi.trans hBtop_ge))
    have hsub_near : ∀ y₁ ∈ sub.allRows, ∀ y₂ ∈ sub.allRows,
        |(∑ idx : Fin S.card, if y₁ idx then fgkAtomModel.weight (atomOf S idx) else 0) -
         (∑ idx : Fin S.card, if y₂ idx then fgkAtomModel.weight (atomOf S idx) else 0)| ≤ 1 := by
      intro y₁ hy₁ y₂ hy₂
      have hsub_rows : sub.allRows ⊆ Y := by rw [← hT_rows]; exact followRev_allRows_sub hT_V hw
      exact hYnear y₁ (hsub_rows hy₁) y₂ (hsub_rows hy₂)
    exact local_slack_of_good_bin_inter fgkAtomModel (hT_ge.trans hb_ge_T) hSU
      (hall_good b_sub (Finset.mem_Icc.mpr ⟨hb_ge_T, hb_le_top⟩))
      hsubV hsub_near
      (Nat.floor_le (PrefixTree.splitScale_nonneg (scaleOf_pos fgkAtomModel hSU) sub))
      (Nat.lt_floor_add_one _)
  have hcard := htree_card (scaleOf_pos fgkAtomModel hSU) (scaleOf_strictMono fgkAtomModel hSU)
    hYne (by positivity : (0 : ℝ) ≤ c * Real.log D)
    (fun w sub hw hpos => (hsub_window w sub hw hpos).1) hloc
  rw [hYcard] at hcard
  have hT_rpow : (T.splitScale (scaleOf fgkAtomModel S)) ^ ((193 : ℝ) / 500) ≤
      (Real.log D) ^ ((193 : ℝ) / 500) :=
    Real.rpow_le_rpow (PrefixTree.splitScale_nonneg (scaleOf_pos fgkAtomModel hSU) T)
      hT_split_le (by norm_num)
  have hC_nn : 0 ≤ C_tree := hCtree.le
  have h1 : ((k : ℝ) - 1) * c ^ ((193 : ℝ) / 500) * (Real.log D) ^ ((193 : ℝ) / 500) ≤
      C_tree * (Real.log D) ^ ((193 : ℝ) / 500) := by
    calc ((k : ℝ) - 1) * c ^ ((193 : ℝ) / 500) * (Real.log D) ^ ((193 : ℝ) / 500)
        = ((k : ℝ) - 1) * (c * Real.log D) ^ ((193 : ℝ) / 500) := by
          rw [Real.mul_rpow hc0.le hlogD_pos.le]; ring
      _ ≤ C_tree * (T.splitScale (scaleOf fgkAtomModel S)) ^ ((193 : ℝ) / 500) := hcard
      _ ≤ C_tree * (Real.log D) ^ ((193 : ℝ) / 500) := mul_le_mul_of_nonneg_left hT_rpow hC_nn
  exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hlogD_pos _)

/-- **Uniform Prefix-Tree Bound on `β_k`**:
There exists an absolute constant `C > 0` such that `(k - 1) * β_k^(193/500) ≤ C` for all `k ≥ 2`. -/
theorem beta_bound_C :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ((k : ℝ) - 1) * (beta k) ^ ((193 : ℝ) / 500) ≤ C := by
  obtain ⟨C_tree, hCtree, htree_card⟩ := PrefixTree.card_bound_of_local_slack
  obtain ⟨C_all, hCall, c_all, hcall, hall⟩ := allGoodBins_exp_tail fgkAtomModel
  refine ⟨C_tree, hCtree, fun k hk => ?_⟩
  by_contra hgt; push Not at hgt
  have hbk_pos : 0 < beta k := beta_pos_of_ge_two hk
  -- Choose `c ∈ (0, beta k)` still satisfying `C_tree < (k - 1) * c^(193/500)`.
  have hcont : ContinuousAt (fun x : ℝ => ((k : ℝ) - 1) * x ^ ((193 : ℝ) / 500)) (beta k) :=
    continuousAt_const.mul (Real.continuousAt_rpow_const (beta k) _ (Or.inl hbk_pos.ne'))
  have hev_c : ∀ᶠ x in 𝓝 (beta k), C_tree < ((k : ℝ) - 1) * x ^ ((193 : ℝ) / 500) :=
    hcont.eventually (Ioi_mem_nhds hgt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_c
  let c : ℝ := beta k - min (beta k / 2) (δ / 2)
  have hc0 : 0 < c := by dsimp only [c]; linarith [min_le_left (beta k / 2) (δ / 2)]
  have hcb : c < beta k := by
    dsimp only [c]
    have hmin_pos : 0 < min (beta k / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hc_gt : C_tree < ((k : ℝ) - 1) * c ^ ((193 : ℝ) / 500) := by
    apply hδ
    rw [Real.dist_eq]
    have hmin_pos : 0 < min (beta k / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have hmin_le : min (beta k / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    dsimp only [c]
    rw [show beta k - min (beta k / 2) (δ / 2) - beta k = -min (beta k / 2) (δ / 2) by ring,
      abs_neg, abs_of_pos hmin_pos]
    linarith
  -- By definition of `beta k`, `eqSumProb k D c → 1` as `D → ∞`.
  have hach : Tendsto (fun D => eqSumProb k D c) atTop (nhds 1) :=
    (isAchievableExponent_of_lt_beta hc0 hcb).2.2
  obtain ⟨D₁, hD₁⟩ := (hach.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).exists_forall_of_atTop
  -- Choose `D ≥ max D₁ ...` so that `c * log D` is huge enough for the tail `< 1 / 2`.
  let T_need : ℝ := max ((B_loc : ℝ) + 10) (Real.log (4 * C_all) / c_all + 10)
  let D : ℝ := max (max D₁ 2) (Real.exp (T_need / c))
  have hD_ge1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD_ge2 : (2 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD_gt1 : 1 < D := by linarith
  have hD_ge_exp : Real.exp (T_need / c) ≤ D := le_max_right _ _
  have hclogD_ge : T_need ≤ c * Real.log D := by
    have h1 : T_need / c ≤ Real.log D := by
      calc T_need / c = Real.log (Real.exp (T_need / c)) := (Real.log_exp _).symm
        _ ≤ Real.log D := Real.log_le_log (Real.exp_pos _) hD_ge_exp
    linarith [(div_le_iff₀ hc0).mp h1]
  have hprob_gt : (1 : ℝ) / 2 < eqSumProb k D c := hD₁ D hD_ge1
  let T_cut : ℕ := Nat.floor (c * Real.log D)
  let B_top : ℕ := Nat.ceil (Real.log D) + 2
  let J_max : ℕ := Nat.sqrt B_top + 2
  let U_max : Finset ℕ := fgkAtomModel.atomSet J_max
  have hclogD_B : (B_loc : ℝ) + 10 ≤ c * Real.log D :=
    (le_max_left ((B_loc : ℝ) + 10) (Real.log (4 * C_all) / c_all + 10)).trans hclogD_ge
  have hT_ge : B_loc ≤ T_cut := Nat.le_floor (by linarith)
  have hT_ge1 : 1 ≤ T_cut := Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) B_loc])
  have hT_le : (T_cut : ℝ) ≤ c * Real.log D := Nat.floor_le (by
    have := Real.log_pos hD_gt1; positivity)
  have hBtop_ge : Real.log D ≤ (B_top : ℝ) := by
    dsimp only [B_top]; push_cast; linarith [Nat.le_ceil (Real.log D)]
  have hT_le_Btop : T_cut ≤ B_top := by
    have hcb1 : c ≤ 1 := hcb.le.trans (beta_le_one k)
    have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have h1 : (T_cut : ℝ) ≤ (B_top : ℝ) := by nlinarith
    exact_mod_cast h1
  -- Show `closedWindow D c ⊆ U_max` and `∀ a ∈ U_max, 2 ≤ a`.
  have hU_ge2 : ∀ a ∈ U_max, 2 ≤ a := by
    intro a ha
    obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp ha
    have h1 : 1 ≤ ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ := floor_exp_sq_ge_one j
    have h2 : ⌊Real.exp ((j : ℝ) ^ 2)⌋₊ < a := (Finset.mem_Ioc.mp haj).1
    omega
  have hwin_sub : closedWindow D c ⊆ U_max := by
    intro a ha
    have ⟨_, hlo, hhi⟩ := mem_closedWindow_iff.mp ha
    have hc_logD_ge2 : (2 : ℝ) ≤ c * Real.log D := by linarith [Nat.cast_nonneg (α := ℝ) B_loc]
    have hDc_ge2 : (2 : ℝ) ≤ D ^ c := by
      have h1 : (2 : ℝ) ≤ Real.exp (c * Real.log D) :=
        two_le_exp_one.trans (Real.exp_le_exp.mpr (by linarith))
      rwa [Real.rpow_def_of_pos (by linarith : 0 < D), mul_comm]
    have ha2 : 2 ≤ a := by exact_mod_cast (hDc_ge2.trans hlo)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hloga_le : Real.log (a : ℝ) ≤ (B_top : ℝ) :=
      (Real.log_le_log ha_pos hhi).trans hBtop_ge
    have hsq_lt : (B_top : ℝ) < (J_max : ℝ) ^ 2 := by
      have := Nat.lt_succ_sqrt B_top
      have h1 : B_top < J_max ^ 2 := by dsimp only [J_max]; nlinarith
      exact_mod_cast h1
    exact mem_fgkAtomSet_of_log_lt ha2 (hloga_le.trans_lt hsq_lt)
  -- Rewrite `eqSumProb k D c` as a `bernoulliWeight` sum over `U_max`.
  have hprob_eq : eqSumProb k D c =
      ∑ S ∈ U_max.powerset.filter
        (fun S => HasKEqualSums ((S ∩ closedWindow D c : Finset ℕ) : Set ℕ) k),
        bernoulliWeight fgkAtomModel.prob U_max S := by
    unfold eqSumProb eqSumEventOn
    have hset : {ω : ℕ → Bool | HasKEqualSums (randomSet ω ∩ (closedWindow D c : Set ℕ)) k} =
        {ω : ℕ → Bool | HasKEqualSums (((U_max.filter fun a => ω a = true) ∩ closedWindow D c : Finset ℕ) : Set ℕ) k} := by
      ext ω
      have hA : randomSet ω ∩ (closedWindow D c : Set ℕ) =
          (((U_max.filter fun a => ω a = true) ∩ closedWindow D c : Finset ℕ) : Set ℕ) := by
        ext a
        simp only [Set.mem_inter_iff, randomSet, Set.mem_ofPred_eq, Finset.mem_coe,
          Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨hω, hwin⟩ => ⟨⟨hwin_sub hwin, hω⟩, hwin⟩, fun ⟨⟨_, hω⟩, hwin⟩ => ⟨hω, hwin⟩⟩
      simp [hA]
    rw [hset]
    exact fgkMeasure_eq_bernoulliWeight_sum hU_ge2 (fun S => HasKEqualSums ((S ∩ closedWindow D c : Finset ℕ) : Set ℕ) k)
  -- Every `S ∈ U_max.powerset` satisfying `HasKEqualSums` MUST violate `AllGoodBins`.
  have hsub_bad :
      U_max.powerset.filter (fun S => HasKEqualSums ((S ∩ closedWindow D c : Finset ℕ) : Set ℕ) k) ⊆
      U_max.powerset.filter (fun S => ¬ AllGoodBins fgkAtomModel T_cut B_top S) := by
    intro S hS
    have ⟨hSp, heq⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨hSp, fun hgood => ?_⟩
    have hle := fgk_good_implies_k_bound hCtree htree_card hk hc0 hD_gt1 hT_ge hT_le hBtop_ge
      (Finset.mem_powerset.mp hSp) hgood heq
    linarith
  have hprob_le_tail : eqSumProb k D c ≤ C_all * Real.exp (-c_all * (T_cut : ℝ)) := by
    rw [hprob_eq]
    calc ∑ S ∈ U_max.powerset.filter
            (fun S => HasKEqualSums ((S ∩ closedWindow D c : Finset ℕ) : Set ℕ) k),
            bernoulliWeight fgkAtomModel.prob U_max S
        ≤ ∑ S ∈ U_max.powerset.filter (fun S => ¬ AllGoodBins fgkAtomModel T_cut B_top S),
            bernoulliWeight fgkAtomModel.prob U_max S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun S _ _ =>
            bernoulliWeight_nonneg fgkAtomModel.prob_nonneg (fun a => (fgkAtomModel.prob_lt_one a).le) U_max S
      _ ≤ C_all * Real.exp (-c_all * (T_cut : ℝ)) :=
          hall T_cut B_top J_max hT_ge1 le_rfl
  -- Show `C_all * exp(-c_all * T_cut) < 1 / 2`, contradicting `1 / 2 < eqSumProb k D c`!
  have hT_big : Real.log (4 * C_all) / c_all + 1 < (T_cut : ℝ) := by
    have h1 : Real.log (4 * C_all) / c_all + 10 ≤ c * Real.log D :=
      (le_max_right ((B_loc : ℝ) + 10) (Real.log (4 * C_all) / c_all + 10)).trans hclogD_ge
    have h2 : c * Real.log D < (T_cut : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have htail_lt : C_all * Real.exp (-c_all * (T_cut : ℝ)) < 1 / 2 := by
    have harg : -c_all * (T_cut : ℝ) < -Real.log (4 * C_all) := by
      have : Real.log (4 * C_all) < c_all * (T_cut : ℝ) := by
        have := (div_lt_iff₀ hcall).mp (by linarith : Real.log (4 * C_all) / c_all < (T_cut : ℝ))
        linarith
      linarith
    calc C_all * Real.exp (-c_all * (T_cut : ℝ))
        < C_all * Real.exp (-Real.log (4 * C_all)) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hCall
      _ = C_all * (4 * C_all)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = 1 / 4 := by field_simp
      _ < 1 / 2 := by norm_num
  linarith

/-- **Unconditional Upper Bound on `β_k`**:
For every `k ≥ 2`, `β_k ≤ k^(-500/193)`. -/
theorem beta_le_pow_neg : ∀ (k : ℕ), 2 ≤ k → beta k ≤ (k : ℝ) ^ (-(500 / 193 : ℝ)) :=
  (beta_upper_and_zeta_of_C beta_bound_C).1

/-- For every `k ≥ 2`, `β_k < 1` (unconditional). -/
theorem beta_lt_one_of_ge_two : ∀ (k : ℕ), 2 ≤ k → beta k < 1 := by
  intro k hk
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlt1 : (k : ℝ) ^ (-(500 / 193 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hk_gt1 (by norm_num)
  exact (beta_le_pow_neg k hk).trans_lt hlt1

/-- **Main Theorem (Existence of `ζ`, Tight Bounds, and Disproof of FGK Conjecture 1)**:
The limit `ζ = lim_{k → ∞} log k / log(1 / β_k)` exists and satisfies
`0.3554943 < ζ ≤ 193 / 500 = 0.386` and `η < ζ`, unconditionally disproving
Ford–Green–Koukoulopoulos (Invent. Math. 2023) Conjecture 1. -/
theorem zeta_exists_and_disproves_FGK_conjecture1 :
    ∃ ζ : ℝ, Tendsto zetaRatio atTop (nhds ζ) ∧
      (3554943 : ℝ) / 10 ^ 7 < ζ ∧ ζ ≤ 193 / 500 ∧ fgkEta < ζ :=
  (beta_upper_and_zeta_of_C beta_bound_C).2

/-- **Standalone 4-State Disproof of FGK Conjecture 1**:
Already the 4-state renewal path gives `η < log k / log(1 / β_k)` for all sufficiently large `k`. -/
theorem fgk_conjecture1_disproved_fourState :
    ∀ᶠ k : ℕ in atTop, fgkEta < zetaRatio k :=
  (fourState_eventually_gt_fgkEta beta_lt_one_of_ge_two).mono fun _ hk =>
    lt_of_lt_of_le (by linarith [fgkEta_lt]) hk

end EqualSumsRandomSets
