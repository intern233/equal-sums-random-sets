import EqualSumsRandomSets.PrefixTreeCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Empirical Pivot-Deletion Core (`EmpiricalPivotCore`)

Self-contained probabilistic and linear-algebraic engine for the uniform Empirical Pivot-Deletion Lemma
across arbitrary independent-Bernoulli `AtomModel`s (integer `1/a`, prime `1/p`, permutation-Poisson
`1 - e^{-1/j}`, and finite-field distinct-degree models):

1. `AtomModel`: axiomatized independent-Bernoulli atom system with strictly increasing weights,
   interval odds bound, and square-shell mean bound.
2. Finite-horizon `bernoulliWeight`, exact product-sum identity, 6-line Bernstein MGF bound, and
   exponential-tail square-shell concentration (`shell_concentration_exp_tail`).
3. 12-line multinomial entropy counting bound (`card_assignments_le_exp_entropy`) via `Fintype.prod_sum`.
4. Greedy decreasing-order pivots (`pivots Y`), rank-nullity affine-form characterization of non-pivots,
   telescoping `boolAffineRank (Y.image (projGt scale s)) = #{k ∈ pivots Y : s < scale k}`, and the
   invertible `r × r` `{-1, 0, 1}` difference minor confining every pivot weight to a deterministic
   interval of width `2 * r!` determined purely by the non-pivot atoms and difference assignments.
5. `pivot_entropy_exp_tail`: exponential tail `≤ C * exp(-c * b)` on the simultaneous existence of ANY
   `2 ≤ m ≤ Mmax` unit-interval near-equal-sum family violating the empirical shell entropy lower bound.
-/

namespace EqualSumsRandomSets

open scoped BigOperators Matrix Classical
open Finset

/-! ## 1. `AtomModel` and Finite-Horizon Bernoulli Weights -/

/-- An indexed independent-Bernoulli atom model with strictly increasing positive weights `weight n`,
inclusion probabilities `prob n ∈ [0, 1)`, finite square-shells `shellAtoms j`, an interval odds bound,
and a square-shell mean bound. -/
structure AtomModel where
  weight : ℕ → ℝ
  prob : ℕ → ℝ
  shellAtoms : ℕ → Finset ℕ
  C_od : ℝ
  C_sh : ℝ
  hCod_pos : 0 < C_od
  hCsh_pos : 0 < C_sh
  weight_nonneg : ∀ n, 0 ≤ weight n
  prob_nonneg : ∀ n, 0 ≤ prob n
  prob_lt_one : ∀ n, prob n < 1
  weight_gt_one : ∀ n, 0 < prob n → 1 < weight n
  weight_strictMono : ∀ n₁ n₂, 0 < prob n₁ → 0 < prob n₂ → n₁ < n₂ → weight n₁ < weight n₂
  shellAtoms_spec : ∀ j n, n ∈ shellAtoms j ↔
    0 < prob n ∧ ((j : ℝ) ^ 2 < Real.log (weight n) ∧ Real.log (weight n) ≤ ((j + 1 : ℕ) : ℝ) ^ 2)
  interval_odds_le : ∀ (T b : ℕ) (y W : ℝ),
    1 ≤ b → Real.exp (b : ℝ) ≤ y → 0 < W →
    ∑ n ∈ (Finset.range (T + 1)).biUnion shellAtoms,
      (if y ≤ weight n ∧ weight n ≤ y + W then prob n / (1 - prob n) else 0) ≤
    C_od * (W + 1) * Real.exp (-(b : ℝ))
  shell_mean_abs_le : ∀ j : ℕ, |∑ n ∈ shellAtoms j, prob n - (2 * (j : ℝ) + 1)| ≤ C_sh

namespace AtomModel

/-- Finite universe of active atoms in shells `0, 1, ..., J - 1` (scales `∈ (0, J^2]`). -/
def atomSet (M : AtomModel) (J : ℕ) : Finset ℕ :=
  (Finset.range J).biUnion M.shellAtoms

lemma shellAtoms_disjoint (M : AtomModel) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (M.shellAtoms j₁) (M.shellAtoms j₂) := by
  refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
  have ⟨_, lo1, hi1⟩ := (M.shellAtoms_spec j₁ n).mp h1
  have ⟨_, lo2, hi2⟩ := (M.shellAtoms_spec j₂ n).mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have hsq : ((j₁ + 1 : ℕ) : ℝ) ^ 2 ≤ (j₂ : ℝ) ^ 2 := by nlinarith
    linarith
  · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    have hsq : ((j₂ + 1 : ℕ) : ℝ) ^ 2 ≤ (j₁ : ℝ) ^ 2 := by nlinarith
    linarith

lemma prob_pos_of_mem_atomSet (M : AtomModel) {J n : ℕ} (hn : n ∈ M.atomSet J) :
    0 < M.prob n := by
  obtain ⟨j, _, hnj⟩ := Finset.mem_biUnion.mp hn
  exact ((M.shellAtoms_spec j n).mp hnj).1

lemma log_weight_pos_of_mem_atomSet (M : AtomModel) {J n : ℕ} (hn : n ∈ M.atomSet J) :
    0 < Real.log (M.weight n) :=
  Real.log_pos (M.weight_gt_one n (M.prob_pos_of_mem_atomSet hn))

lemma log_weight_le_sq_of_mem_atomSet (M : AtomModel) {J n : ℕ} (hn : n ∈ M.atomSet J) :
    Real.log (M.weight n) ≤ (J : ℝ) ^ 2 := by
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  have hlt : j + 1 ≤ J := Finset.mem_range.mp hj
  have hle : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hlt
  have hhi := ((M.shellAtoms_spec j n).mp hnj).2.2
  nlinarith

/-- Unified odds bound for ALL integer floor scales `b : ℕ` (including `b = 0`) and interval `[y, y + W]`. -/
noncomputable def C_od0 (M : AtomModel) : ℝ :=
  max M.C_od (∑ n ∈ M.shellAtoms 0, M.prob n / (1 - M.prob n)) + 1

lemma C_od0_pos (M : AtomModel) : 0 < M.C_od0 := by
  unfold C_od0
  have h1 : M.C_od ≤ max M.C_od (∑ n ∈ M.shellAtoms 0, M.prob n / (1 - M.prob n)) := le_max_left _ _
  linarith [M.hCod_pos]

lemma floor_interval_odds_le (M : AtomModel) (J b : ℕ) (y W : ℝ) (hW : 0 < W) :
    ∑ n ∈ M.atomSet J,
      (if (b : ℝ) ≤ Real.log (M.weight n) ∧ Real.log (M.weight n) < (b : ℝ) + 1 ∧
          y ≤ M.weight n ∧ M.weight n ≤ y + W then M.prob n / (1 - M.prob n) else 0) ≤
    M.C_od0 * (W + 1) * Real.exp (-(b : ℝ)) := by
  have hodds_nn : ∀ n, 0 ≤ M.prob n / (1 - M.prob n) := fun n =>
    div_nonneg (M.prob_nonneg n) (sub_pos.mpr (M.prob_lt_one n)).le
  by_cases hb0 : b = 0
  · subst hb0
    have hsub : (M.atomSet J).filter (fun n => (0 : ℝ) ≤ Real.log (M.weight n) ∧
        Real.log (M.weight n) < (0 : ℝ) + 1 ∧ y ≤ M.weight n ∧ M.weight n ≤ y + W) ⊆ M.shellAtoms 0 := by
      intro n hn
      have ⟨hnU, _, hlt1, _, _⟩ := Finset.mem_filter.mp hn
      exact (M.shellAtoms_spec 0 n).mpr ⟨M.prob_pos_of_mem_atomSet hnU,
        by simpa using M.log_weight_pos_of_mem_atomSet hnU, by simp; linarith⟩
    simp only [Nat.cast_zero]
    rw [← Finset.sum_filter]
    calc ∑ n ∈ (M.atomSet J).filter _, M.prob n / (1 - M.prob n)
        ≤ ∑ n ∈ M.shellAtoms 0, M.prob n / (1 - M.prob n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hodds_nn n
      _ ≤ M.C_od0 := by
          unfold C_od0; linarith [le_max_right M.C_od (∑ n ∈ M.shellAtoms 0, M.prob n / (1 - M.prob n))]
      _ ≤ M.C_od0 * (W + 1) * Real.exp (-0) := by
          simp only [neg_zero, Real.exp_zero, mul_one]
          nlinarith [M.C_od0_pos]
  · have hb1 : 1 ≤ b := by omega
    set y' := max y (Real.exp (b : ℝ))
    have hy' : Real.exp (b : ℝ) ≤ y' := le_max_right _ _
    have hterm_le : ∀ n ∈ M.atomSet J,
        (if (b : ℝ) ≤ Real.log (M.weight n) ∧ Real.log (M.weight n) < (b : ℝ) + 1 ∧
            y ≤ M.weight n ∧ M.weight n ≤ y + W then M.prob n / (1 - M.prob n) else 0) ≤
        (if y' ≤ M.weight n ∧ M.weight n ≤ y' + W then M.prob n / (1 - M.prob n) else 0) := by
      intro n hn
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hw_pos : 0 < M.weight n := lt_trans zero_lt_one (M.weight_gt_one n (M.prob_pos_of_mem_atomSet hn))
        have hexp_le : Real.exp (b : ℝ) ≤ M.weight n := by
          rw [← Real.exp_log hw_pos]; exact Real.exp_le_exp.mpr h1.1
        have hlo : y' ≤ M.weight n := max_le h1.2.2.1 hexp_le
        have hhi : M.weight n ≤ y' + W := by linarith [h1.2.2.2, le_max_left y (Real.exp (b : ℝ))]
        exact h2 ⟨hlo, hhi⟩
      · exact hodds_nn n
      · exact le_rfl
    have hUsub : M.atomSet J ⊆ (Finset.range (J + 1)).biUnion M.shellAtoms :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
    calc ∑ n ∈ M.atomSet J, _
        ≤ ∑ n ∈ M.atomSet J,
            (if y' ≤ M.weight n ∧ M.weight n ≤ y' + W then M.prob n / (1 - M.prob n) else 0) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ (Finset.range (J + 1)).biUnion M.shellAtoms,
            (if y' ≤ M.weight n ∧ M.weight n ≤ y' + W then M.prob n / (1 - M.prob n) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun n _ _ => by split_ifs <;> [exact hodds_nn n; exact le_rfl]
      _ ≤ M.C_od * (W + 1) * Real.exp (-(b : ℝ)) := M.interval_odds_le J b y' W hb1 hy' hW
      _ ≤ M.C_od0 * (W + 1) * Real.exp (-(b : ℝ)) := by
          have hC : M.C_od ≤ M.C_od0 := by
            unfold C_od0; linarith [le_max_left M.C_od (∑ n ∈ M.shellAtoms 0, M.prob n / (1 - M.prob n))]
          have hfac : 0 ≤ (W + 1) * Real.exp (-(b : ℝ)) := by positivity
          nlinarith

end AtomModel

/-! ## 2. Finite Bernoulli Product Weights & Square-Shell Concentration -/

/-- Exact product probability weight of a sample subset `S ⊆ U` under independent `Bernoulli(q n)`. -/
noncomputable def bernoulliWeight (q : ℕ → ℝ) (U S : Finset ℕ) : ℝ :=
  ∏ n ∈ U, if n ∈ S then q n else 1 - q n

lemma bernoulliWeight_nonneg {q : ℕ → ℝ} (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (U S : Finset ℕ) : 0 ≤ bernoulliWeight q U S :=
  Finset.prod_nonneg fun n _ => by split_ifs <;> linarith [hq0 n, hq1 n]

/-- Exact expectation of a product observable `∏_{n ∈ U} f n (n ∈ S)` under `bernoulliWeight q U`. -/
lemma sum_bernoulliWeight_mul_prod (q : ℕ → ℝ) (U : Finset ℕ) (f : ℕ → Bool → ℝ) :
    ∑ S ∈ U.powerset, bernoulliWeight q U S * (∏ n ∈ U, f n (decide (n ∈ S))) =
      ∏ n ∈ U, (q n * f n true + (1 - q n) * f n false) := by
  induction U using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ U.powerset, bernoulliWeight q (insert a U) S * ∏ n ∈ insert a U, f n (decide (n ∈ S)) =
          ((1 - q a) * f a false) * ∑ S ∈ U.powerset, bernoulliWeight q U S * ∏ n ∈ U, f n (decide (n ∈ S)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        unfold bernoulliWeight
        rw [Finset.prod_insert ha, Finset.prod_insert ha, if_neg haS, decide_eq_false haS]; ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), bernoulliWeight q (insert a U) S * ∏ n ∈ insert a U, f n (decide (n ∈ S)) =
          (q a * f a true) * ∑ S ∈ U.powerset, bernoulliWeight q U S * ∏ n ∈ U, f n (decide (n ∈ S)) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          unfold bernoulliWeight
          rw [Finset.prod_insert ha, Finset.prod_insert ha, if_pos (Finset.mem_insert_self a S),
              decide_eq_true (Finset.mem_insert_self a S)]
          have hprod1 : (∏ n ∈ U, if n ∈ insert a S then q n else 1 - q n) =
              ∏ n ∈ U, if n ∈ S then q n else 1 - q n :=
            Finset.prod_congr rfl fun n hn => by
              have hna : n ≠ a := fun h => ha (h ▸ hn)
              simp [hna]
          have hprod2 : (∏ n ∈ U, f n (decide (n ∈ insert a S))) = ∏ n ∈ U, f n (decide (n ∈ S)) :=
            Finset.prod_congr rfl fun n hn => by
              have hna : n ≠ a := fun h => ha (h ▸ hn)
              simp [hna]
          rw [hprod1, hprod2]; ring
        · intro S1 hS1 S2 hS2 heq
          have ha1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp hS1 h)
          have ha2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp hS2 h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ← add_mul, ih, Finset.prod_insert ha]; ring
    · refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
      have ha1 : a ∉ S := fun h => ha (Finset.mem_powerset.mp h1 h)
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact ha1 (Finset.mem_insert_self a T)

lemma sum_bernoulliWeight_eq_one (q : ℕ → ℝ) (U : Finset ℕ) :
    ∑ S ∈ U.powerset, bernoulliWeight q U S = 1 := by
  have h := sum_bernoulliWeight_mul_prod q U (fun _ _ => 1)
  simpa using h

/-- Exact odds insertion identity: inserting disjoint pivot atoms `P ⊆ U` into `S ⊆ U \ P` multiplies
`bernoulliWeight` by `∏ p ∈ P, q p / (1 - q p)`. -/
lemma bernoulliWeight_union_disjoint {q : ℕ → ℝ} (hq1 : ∀ n, q n < 1) {U S P : Finset ℕ}
    (hPU : P ⊆ U) (hSP : Disjoint S P) :
    bernoulliWeight q U (S ∪ P) = bernoulliWeight q U S * ∏ p ∈ P, (q p / (1 - q p)) := by
  unfold bernoulliWeight
  have hsplit : ∏ n ∈ U, (if n ∈ S ∪ P then q n else 1 - q n) =
      (∏ n ∈ P, if n ∈ S ∪ P then q n else 1 - q n) *
      (∏ n ∈ U \ P, if n ∈ S ∪ P then q n else 1 - q n) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hPU]
  have hsplitS : ∏ n ∈ U, (if n ∈ S then q n else 1 - q n) =
      (∏ n ∈ P, if n ∈ S then q n else 1 - q n) *
      (∏ n ∈ U \ P, if n ∈ S then q n else 1 - q n) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hPU]
  have hP1 : (∏ n ∈ P, if n ∈ S ∪ P then q n else 1 - q n) = ∏ p ∈ P, q p :=
    Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_union_right S hp)
  have hP2 : (∏ n ∈ P, if n ∈ S then q n else 1 - q n) = ∏ p ∈ P, (1 - q p) :=
    Finset.prod_congr rfl fun p hp => if_neg (Finset.disjoint_right.mp hSP hp)
  have hrest : (∏ n ∈ U \ P, if n ∈ S ∪ P then q n else 1 - q n) =
      ∏ n ∈ U \ P, if n ∈ S then q n else 1 - q n :=
    Finset.prod_congr rfl fun n hn => by
      have hnP : n ∉ P := (Finset.mem_sdiff.mp hn).2
      simp [hnP]
  have hden_ne : (∏ p ∈ P, (1 - q p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => (sub_pos.mpr (hq1 p)).ne'
  rw [hsplit, hsplitS, hP1, hP2, hrest, Finset.prod_div_distrib]
  field_simp [hden_ne]

/-- 6-line Bernstein MGF bound for `Bernoulli(q)`: `q e^{t(1-q)} + (1-q) e^{-tq} ≤ e^{t^2 q}` for `|t| ≤ 1`. -/
lemma bernoulli_mgf_le {q t : ℝ} (hq0 : 0 ≤ q) (ht : |t| ≤ 1) :
    q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (-q)) ≤ Real.exp (t ^ 2 * q) := by
  have hexp_le : Real.exp t ≤ 1 + t + t ^ 2 := by
    have hb := Real.exp_bound ht (n := 2) (by omega)
    have hsum : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) = 1 + t := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    rw [hsum] at hb
    have h34 : |t| ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ))) = (3 / 4 : ℝ) * t ^ 2 := by
      rw [sq_abs]; norm_num [Nat.factorial]; ring
    rw [h34] at hb
    have hle := (abs_le.mp hb).2
    nlinarith [sq_nonneg t]
  have hfac : q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (-q)) =
      Real.exp (-(t * q)) * (1 + q * (Real.exp t - 1)) := by
    have h1 : Real.exp (t * (1 - q)) = Real.exp (-(t * q)) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (t * (-q)) = Real.exp (-(t * q)) := by congr 1; ring
    rw [h1, h2]; ring
  rw [hfac]
  calc Real.exp (-(t * q)) * (1 + q * (Real.exp t - 1))
      ≤ Real.exp (-(t * q)) * Real.exp (q * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]) (Real.exp_pos _).le
    _ = Real.exp (q * (Real.exp t - 1 - t)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t ^ 2 * q) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Square-Shell Concentration Exponential Tail**:
For every `AtomModel` `M` and every `δ > 0`, there exist `C_c > 0, c_c > 0` such that for all `b ≥ 1`,
with `J = Nat.sqrt b + 2` and `U = M.atomSet J`,
`ℙ(∑_{j < J} |N_j - (2j + 1)| > δ b) ≤ C_c * exp(-c_c * b)`. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun b _ => hf b)]
    linarith

theorem shell_concentration_exp_tail (M : AtomModel) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_c > 0, ∃ c_c > 0, ∀ b : ℕ, 1 ≤ b →
      let J := Nat.sqrt b + 2
      let U := M.atomSet J
      ∑ S ∈ U.powerset.filter (fun S =>
          δ * (b : ℝ) < ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|),
        bernoulliWeight M.prob U S ≤ C_c * Real.exp (-c_c * (b : ℝ)) := by
  set lam : ℝ := min 1 (δ / 40)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (by linarith)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hlam_leδ : lam ≤ δ / 40 := min_le_right _ _
  set c0 : ℝ := lam * δ / 4
  have hc0_pos : 0 < c0 := by positivity
  -- Find `B0` so that for all `b ≥ B0`, `(C_sh + 1) * J + ...` is absorbed in `(δ/2) b` and `J log 2 ≤ (c0/2) b`.
  have hsqrt_le : ∀ b : ℕ, 1 ≤ b → ((Nat.sqrt b + 2 : ℕ) : ℝ) ≤ 3 * Real.sqrt (b : ℝ) := by
    intro b hb
    have h1 : (Nat.sqrt b : ℝ) ≤ Real.sqrt (b : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le b
    have h2 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hb
    push_cast; linarith
  -- Choose `B0 : ℕ` big enough that for `b ≥ B0`, `√b` terms are strictly dominated by `b` terms.
  set K : ℝ := max (12 * M.C_sh / δ + 1) (max (36 * Real.log 2 / c0 + 1) (36 * (M.C_sh + 1) + 100))
  have hK_pos : 0 < K := lt_of_lt_of_le (by have := M.hCsh_pos; positivity) (le_max_left _ _)
  set B0 : ℕ := Nat.ceil (K ^ 2) + 100
  set c_c : ℝ := c0 / 2
  have hcc_pos : 0 < c_c := by positivity
  refine ⟨Real.exp (c_c * (B0 : ℝ)) + 1, by positivity, c_c, hcc_pos, fun b hb => ?_⟩
  intro J U
  by_cases hsmall : b < B0
  · have hle1 : ∑ S ∈ U.powerset.filter (fun S =>
          δ * (b : ℝ) < ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|),
          bernoulliWeight M.prob U S ≤ 1 := by
      calc _ ≤ ∑ S ∈ U.powerset, bernoulliWeight M.prob U S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S _ _ => bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ = 1 := sum_bernoulliWeight_eq_one M.prob U
    have hexp_ge1 : 1 ≤ (Real.exp (c_c * (B0 : ℝ)) + 1) * Real.exp (-c_c * (b : ℝ)) := by
      have h1 : Real.exp (c_c * (B0 : ℝ)) * Real.exp (-c_c * (b : ℝ)) ≥ 1 := by
        rw [← Real.exp_add]
        have hbB : (b : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast hsmall.le
        exact Real.one_le_exp (by nlinarith)
      nlinarith [Real.exp_pos (-c_c * (b : ℝ))]
    exact hle1.trans hexp_ge1
  · have hbig : B0 ≤ b := not_lt.mp hsmall
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hsb_geK : K ≤ Real.sqrt (b : ℝ) := by
      rw [Real.le_sqrt hK_pos.le hb_pos.le]
      have h1 : K ^ 2 ≤ (Nat.ceil (K ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (B0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbig
      have h3 : (Nat.ceil (K ^ 2) : ℝ) ≤ (B0 : ℝ) := by dsimp only [B0]; push_cast; linarith
      linarith
    have hJ_le : (J : ℝ) ≤ 3 * Real.sqrt (b : ℝ) := hsqrt_le b hb
    have hJ2_le : (J : ℝ) ^ 2 ≤ 9 * (b : ℝ) := by
      have : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
      nlinarith
    -- Triangle inequality: `∑ |N_j - (2j+1)| ≤ ∑ |N_j - μ_j| + C_sh * J`, and `C_sh * J ≤ (δ/2) b`!
    let μ : ℕ → ℝ := fun j => ∑ n ∈ M.shellAtoms j, M.prob n
    have hCshJ : M.C_sh * (J : ℝ) ≤ (δ / 2) * (b : ℝ) := by
      have h1 : 12 * M.C_sh / δ ≤ K := by
        have := le_max_left (12 * M.C_sh / δ + 1) (max (36 * Real.log 2 / c0 + 1) (36 * (M.C_sh + 1) + 100))
        linarith
      have h2 : 12 * M.C_sh ≤ δ * Real.sqrt (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left (h1.trans hsb_geK) hδ.le
        rw [mul_div_cancel₀ _ hδ.ne'] at this; linarith
      have hsb_sq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
      have hsb_ge1 : 1 ≤ Real.sqrt (b : ℝ) := by rw [Real.le_sqrt (by norm_num) hb_pos.le]; exact_mod_cast hb
      nlinarith [M.hCsh_pos]
    -- On any `S` in the bad filter, `∃ ε : Fin J → Bool`, `∑_{j < J} sgn(ε j) * (N_j - μ_j) > (δ/2) b`!
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    let BadSign : (Fin J → Bool) → Finset (Finset ℕ) := fun ε =>
      U.powerset.filter fun S =>
        (δ / 2) * (b : ℝ) < ∑ j : Fin J, sgn (ε j) * (((S ∩ M.shellAtoms j.1).card : ℝ) - μ j.1)
    have hsub_union : U.powerset.filter (fun S =>
          δ * (b : ℝ) < ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) ⊆
        Finset.univ.biUnion BadSign := by
      intro S hS
      have ⟨hSU, hgt⟩ := Finset.mem_filter.mp hS
      let ε : Fin J → Bool := fun j => decide (μ j.1 ≤ ((S ∩ M.shellAtoms j.1).card : ℝ))
      refine Finset.mem_biUnion.mpr ⟨ε, Finset.mem_univ ε, Finset.mem_filter.mpr ⟨hSU, ?_⟩⟩
      have htri : ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| ≤
          (∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - μ j|) + M.C_sh * (J : ℝ) := by
        have h1 : ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| ≤
            ∑ j ∈ Finset.range J, (|((S ∩ M.shellAtoms j).card : ℝ) - μ j| + M.C_sh) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hm := M.shell_mean_abs_le j
          have := abs_add_le (((S ∩ M.shellAtoms j).card : ℝ) - μ j) (μ j - (2 * (j : ℝ) + 1))
          have hring : (((S ∩ M.shellAtoms j).card : ℝ) - μ j) + (μ j - (2 * (j : ℝ) + 1)) =
              ((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1) := by ring
          rw [hring] at this; linarith
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (J : ℝ)] at h1
        exact h1
      have hsign_eq : ∑ j : Fin J, sgn (ε j) * (((S ∩ M.shellAtoms j.1).card : ℝ) - μ j.1) =
          ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - μ j| := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => |((S ∩ M.shellAtoms j).card : ℝ) - μ j|) J]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [ε, sgn]
        by_cases hle : μ j.1 ≤ ((S ∩ M.shellAtoms j.1).card : ℝ)
        · rw [if_pos (decide_eq_true hle), one_mul, abs_of_nonneg (by linarith)]
        · rw [if_neg (by simp [hle]), neg_one_mul, abs_of_neg (by linarith)]
      rw [hsign_eq]; linarith
    -- For each FIXED sign pattern `ε : Fin J → Bool`, apply exponential Markov + `bernoulli_mgf_le`!
    have hsingle : ∀ ε : Fin J → Bool,
        ∑ S ∈ BadSign ε, bernoulliWeight M.prob U S ≤
          Real.exp (-lam * ((δ / 2) * (b : ℝ)) + lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
      intro ε
      -- Assign `t_n := lam * sgn(ε j)` for the unique `j < J` with `n ∈ M.shellAtoms j`!
      let shellOf : ℕ → ℝ := fun n =>
        ∑ j : Fin J, if n ∈ M.shellAtoms j.1 then lam * sgn (ε j) else 0
      have hshellOf : ∀ (j : Fin J) (n : ℕ), n ∈ M.shellAtoms j.1 → shellOf n = lam * sgn (ε j) := by
        intro j n hnj
        unfold shellOf
        rw [Finset.sum_eq_single j]
        · rw [if_pos hnj]
        · intro j' _ hne
          rw [if_neg (Finset.disjoint_left.mp (M.shellAtoms_disjoint (Fin.val_ne_of_ne hne.symm)) hnj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hlin : ∀ S ∈ U.powerset,
          lam * (∑ j : Fin J, sgn (ε j) * (((S ∩ M.shellAtoms j.1).card : ℝ) - μ j.1)) =
          ∑ n ∈ U, shellOf n * ((if n ∈ S then (1 : ℝ) else 0) - M.prob n) := by
        intro S _
        have hpart : ∀ g : ℕ → ℝ, ∑ n ∈ U, g n = ∑ j : Fin J, ∑ n ∈ M.shellAtoms j.1, g n := by
          intro g
          rw [Fin.sum_univ_eq_sum_range (fun j => ∑ n ∈ M.shellAtoms j, g n) J]
          exact Finset.sum_biUnion fun j1 _ j2 _ hne => M.shellAtoms_disjoint hne
        rw [hpart, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hin : ∑ n ∈ M.shellAtoms j.1, shellOf n * ((if n ∈ S then (1 : ℝ) else 0) - M.prob n) =
            (lam * sgn (ε j)) * ∑ n ∈ M.shellAtoms j.1, ((if n ∈ S then (1 : ℝ) else 0) - M.prob n) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n hn => by rw [hshellOf j n hn]
        rw [hin, Finset.sum_sub_distrib]
        have hcard : (∑ n ∈ M.shellAtoms j.1, if n ∈ S then (1 : ℝ) else 0) =
            ((S ∩ M.shellAtoms j.1).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext n; simp [Finset.mem_inter, and_comm]
        rw [hcard]; dsimp only [μ]; ring
      -- Markov inequality with `exp(lam * X_ε)`:
      have hmarkov : Real.exp (lam * ((δ / 2) * (b : ℝ))) * (∑ S ∈ BadSign ε, bernoulliWeight M.prob U S) ≤
          ∑ S ∈ U.powerset, bernoulliWeight M.prob U S *
            ∏ n ∈ U, Real.exp (shellOf n * ((if decide (n ∈ S) then (1 : ℝ) else 0) - M.prob n)) := by
        rw [Finset.mul_sum]
        calc ∑ S ∈ BadSign ε, Real.exp (lam * ((δ / 2) * (b : ℝ))) * bernoulliWeight M.prob U S
            ≤ ∑ S ∈ BadSign ε, bernoulliWeight M.prob U S *
                ∏ n ∈ U, Real.exp (shellOf n * ((if decide (n ∈ S) then (1 : ℝ) else 0) - M.prob n)) := by
              refine Finset.sum_le_sum fun S hS => ?_
              have ⟨hSU, hgt⟩ := Finset.mem_filter.mp hS
              rw [← Real.exp_sum]
              have hrew : (∑ n ∈ U, shellOf n * ((if decide (n ∈ S) then (1 : ℝ) else 0) - M.prob n)) =
                  lam * ∑ j : Fin J, sgn (ε j) * (((S ∩ M.shellAtoms j.1).card : ℝ) - μ j.1) := by
                rw [hlin S hSU]; refine Finset.sum_congr rfl fun n _ => by simp
              rw [hrew, mul_comm (bernoulliWeight M.prob U S)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le hlam_pos.le))
                (bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S)
          _ ≤ ∑ S ∈ U.powerset, bernoulliWeight M.prob U S *
                ∏ n ∈ U, Real.exp (shellOf n * ((if decide (n ∈ S) then (1 : ℝ) else 0) - M.prob n)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
                mul_nonneg (bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S)
                  (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      rw [sum_bernoulliWeight_mul_prod (f := fun n b => Real.exp (shellOf n * ((if b then (1 : ℝ) else 0) - M.prob n)))] at hmarkov
      have hprod_le : ∏ n ∈ U, (M.prob n * Real.exp (shellOf n * ((if true then (1 : ℝ) else 0) - M.prob n)) +
            (1 - M.prob n) * Real.exp (shellOf n * ((if false then (1 : ℝ) else 0) - M.prob n))) ≤
          Real.exp (lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
        have hterm : ∀ n ∈ U, M.prob n * Real.exp (shellOf n * (1 - M.prob n)) +
            (1 - M.prob n) * Real.exp (shellOf n * (-M.prob n)) ≤ Real.exp (lam ^ 2 * M.prob n) := by
          intro n hn
          obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
          have hsh := hshellOf ⟨j, Finset.mem_range.mp hj⟩ n hnj
          have habs : |shellOf n| ≤ 1 := by
            rw [hsh, abs_mul, abs_of_pos hlam_pos]
            have : |sgn (ε ⟨j, Finset.mem_range.mp hj⟩)| = 1 := by
              dsimp only [sgn]; cases ε ⟨j, Finset.mem_range.mp hj⟩ <;> norm_num
            rw [this, mul_one]; exact hlam_le1
          have hsq : (shellOf n) ^ 2 = lam ^ 2 := by
            rw [hsh, mul_pow]
            have : (sgn (ε ⟨j, Finset.mem_range.mp hj⟩)) ^ 2 = 1 := by
              dsimp only [sgn]; cases ε ⟨j, Finset.mem_range.mp hj⟩ <;> norm_num
            rw [this, mul_one]
          have hmgf := bernoulli_mgf_le (M.prob_nonneg n) habs
          rwa [hsq] at hmgf
        calc ∏ n ∈ U, _
            ≤ ∏ n ∈ U, Real.exp (lam ^ 2 * M.prob n) :=
              Finset.prod_le_prod (fun n _ => by
                have h1 := M.prob_nonneg n; have h2 := (M.prob_lt_one n).le
                exact add_nonneg (mul_nonneg h1 (Real.exp_pos _).le) (mul_nonneg (by linarith) (Real.exp_pos _).le))
                (fun n hn => by simpa using hterm n hn)
          _ = Real.exp (lam ^ 2 * ∑ n ∈ U, M.prob n) := by rw [← Real.exp_sum, Finset.mul_sum]
          _ ≤ Real.exp (lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
              apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam)
              have hsumU : ∑ n ∈ U, M.prob n = ∑ j ∈ Finset.range J, μ j :=
                Finset.sum_biUnion fun j1 _ j2 _ hne => M.shellAtoms_disjoint hne
              rw [hsumU]
              have hsum_odd : ∑ j ∈ Finset.range J, (2 * (j : ℝ) + 1) = (J : ℝ) ^ 2 := by
                induction J with
                | zero => simp
                | succ k ihk => rw [Finset.sum_range_succ, ihk]; push_cast; ring
              calc ∑ j ∈ Finset.range J, μ j
                  ≤ ∑ j ∈ Finset.range J, ((2 * (j : ℝ) + 1) + M.C_sh) :=
                    Finset.sum_le_sum fun j _ => by linarith [(abs_le.mp (M.shell_mean_abs_le j)).2]
                _ = (J : ℝ) ^ 2 + M.C_sh * (J : ℝ) := by
                    rw [Finset.sum_add_distrib, hsum_odd, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have hdiv := hmarkov.trans hprod_le
      have hpos_e : 0 < Real.exp (lam * ((δ / 2) * (b : ℝ))) := Real.exp_pos _
      calc ∑ S ∈ BadSign ε, bernoulliWeight M.prob U S
          ≤ Real.exp (lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) / Real.exp (lam * ((δ / 2) * (b : ℝ))) :=
            (le_div_iff₀' hpos_e).mpr hdiv
        _ = Real.exp (-lam * ((δ / 2) * (b : ℝ)) + lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
            rw [← Real.exp_sub]; congr 1; ring
    -- Union bound over all `2^J` sign patterns `ε : Fin J → Bool`:
    have hunion : ∑ S ∈ U.powerset.filter (fun S =>
          δ * (b : ℝ) < ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|),
          bernoulliWeight M.prob U S ≤
        (2 : ℝ) ^ J * Real.exp (-lam * ((δ / 2) * (b : ℝ)) + lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
      calc ∑ S ∈ U.powerset.filter _, bernoulliWeight M.prob U S
          ≤ ∑ S ∈ Finset.univ.biUnion BadSign, bernoulliWeight M.prob U S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun S _ _ =>
              bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ ≤ ∑ ε : Fin J → Bool, ∑ S ∈ BadSign ε, bernoulliWeight M.prob U S :=
            sum_biUnion_le_of_nonneg fun S =>
              bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ ≤ ∑ _ε : Fin J → Bool,
              Real.exp (-lam * ((δ / 2) * (b : ℝ)) + lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) :=
            Finset.sum_le_sum fun ε _ => hsingle ε
        _ = (2 : ℝ) ^ J * Real.exp (-lam * ((δ / 2) * (b : ℝ)) + lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) := by
            simp [Finset.sum_const, Fintype.card_bool]
    -- Check exponent: `J * log 2 - lam * (δ/2) b + lam^2 * (9 b + (δ/2) b) ≤ -c_c * b`!
    have h2pow : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2pow, ← Real.exp_add] at hunion
    have hJlog2 : (J : ℝ) * Real.log 2 ≤ c_c * (b : ℝ) := by
      have h1 : 36 * Real.log 2 / c0 ≤ K := by
        have := le_trans (le_max_left (36 * Real.log 2 / c0 + 1) (36 * (M.C_sh + 1) + 100))
          (le_max_right (12 * M.C_sh / δ + 1) _)
        linarith
      have h2 : 36 * Real.log 2 ≤ c0 * Real.sqrt (b : ℝ) := by
        have := mul_le_mul_of_nonneg_left (h1.trans hsb_geK) hc0_pos.le
        rw [mul_div_cancel₀ _ hc0_pos.ne'] at this; linarith
      have hsb_sq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
      have hsb_ge1 : 1 ≤ Real.sqrt (b : ℝ) := by rw [Real.le_sqrt (by norm_num) hb_pos.le]; exact_mod_cast hb
      dsimp only [c_c]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hvar_le : lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ)) ≤ lam * (δ / 4) * (b : ℝ) := by
      have hsum_le : (J : ℝ) ^ 2 + M.C_sh * (J : ℝ) ≤ 10 * (b : ℝ) := by
        have hCsh_b : M.C_sh * (J : ℝ) ≤ (b : ℝ) := by
          have h1 : 36 * (M.C_sh + 1) ≤ K := by
            have := le_trans (le_max_right (36 * Real.log 2 / c0 + 1) (36 * (M.C_sh + 1) + 100))
              (le_max_right (12 * M.C_sh / δ + 1) _)
            linarith
          have hsb_sq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
          have hsb_ge1 : 1 ≤ Real.sqrt (b : ℝ) := by rw [Real.le_sqrt (by norm_num) hb_pos.le]; exact_mod_cast hb
          nlinarith [M.hCsh_pos]
        linarith
      have h1 : lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ)) ≤ lam ^ 2 * (10 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg lam)
      have h2 : lam * 10 ≤ δ / 4 := by linarith
      calc lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))
          ≤ lam ^ 2 * (10 * (b : ℝ)) := h1
        _ = (lam * 10) * (lam * (b : ℝ)) := by ring
        _ ≤ (δ / 4) * (lam * (b : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = lam * (δ / 4) * (b : ℝ) := by ring
    have hexp_bound : (J : ℝ) * Real.log 2 + (-lam * ((δ / 2) * (b : ℝ)) +
        lam ^ 2 * ((J : ℝ) ^ 2 + M.C_sh * (J : ℝ))) ≤ -c_c * (b : ℝ) := by
      have h1 : lam * ((δ / 2) * (b : ℝ)) = 2 * c0 * (b : ℝ) := by dsimp only [c0]; ring
      have h2 : lam * (δ / 4) * (b : ℝ) = c0 * (b : ℝ) := by dsimp only [c0]; ring
      have h3 : c0 * (b : ℝ) = 2 * c_c * (b : ℝ) := by dsimp only [c_c]; ring
      linarith
    calc _ ≤ Real.exp (-c_c * (b : ℝ)) := hunion.trans (Real.exp_le_exp.mpr hexp_bound)
      _ ≤ (Real.exp (c_c * (B0 : ℝ)) + 1) * Real.exp (-c_c * (b : ℝ)) := by
          nlinarith [Real.exp_pos (c_c * (B0 : ℝ)), Real.exp_pos (-c_c * (b : ℝ))]

/-! ## 3. 12-Line Multinomial Entropy Counting Bound -/

/-- The number of assignments `φ : A → τ` having exact type-count histogram `c : τ → ℕ`
is bounded by `exp(|A| * finEntropy (c / |A|))`. -/
theorem card_assignments_le_exp_entropy {α τ : Type*} [DecidableEq α] [Fintype τ] [DecidableEq τ]
    (A : Finset α) (c : τ → ℕ) (hsum : ∑ t : τ, c t = A.card) :
    ((Finset.univ.filter (fun φ : A → τ =>
        ∀ t : τ, (Finset.univ.filter (fun a : A => φ a = t)).card = c t)).card : ℝ) ≤
      Real.exp ((A.card : ℝ) * finEntropy (fun t : τ => (c t : ℝ) / (A.card : ℝ))) := by
  by_cases hA0 : A.card = 0
  · have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hAempty
    have hle1 : ((Finset.univ.filter (fun φ : (∅ : Finset α) → τ =>
        ∀ t : τ, (Finset.univ.filter (fun a : (∅ : Finset α) => φ a = t)).card = c t)).card : ℝ) ≤ 1 := by
      have hsub : (Finset.univ.filter (fun φ : (∅ : Finset α) → τ =>
          ∀ t : τ, (Finset.univ.filter (fun a : (∅ : Finset α) => φ a = t)).card = c t)).card ≤
          Fintype.card ((∅ : Finset α) → τ) := Finset.card_le_univ _
      have h1 : Fintype.card ((∅ : Finset α) → τ) = 1 := by simp
      exact_mod_cast hsub.trans h1.le
    simpa using hle1
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hA0)
    let p : τ → ℝ := fun t => (c t : ℝ) / (A.card : ℝ)
    have hp_nn : ∀ t, 0 ≤ p t := fun t => by positivity
    have hp_sum : ∑ t : τ, p t = 1 := by
      dsimp only [p]; rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hApos.ne']
    let F := Finset.univ.filter (fun φ : A → τ =>
      ∀ t : τ, (Finset.univ.filter (fun a : A => φ a = t)).card = c t)
    -- `∑_{φ : A → τ} ∏_{a : A} p (φ a) = (∑_t p t)^|A| = 1`!
    have htot : ∑ φ : A → τ, ∏ a : A, p (φ a) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hp_sum]
    have hsub_le : ∑ φ ∈ F, ∏ a : A, p (φ a) ≤ 1 := by
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun φ _ _ => Finset.prod_nonneg fun a _ => hp_nn (φ a)
    -- For every `φ ∈ F`, `∏ a : A, p (φ a) = exp(-|A| * finEntropy p)`!
    have hval : ∀ φ ∈ F, ∏ a : A, p (φ a) = Real.exp (-((A.card : ℝ) * finEntropy p)) := by
      intro φ hφ
      have hcnt := (Finset.mem_filter.mp hφ).2
      have hfib : ∏ a : A, p (φ a) = ∏ t : τ, (p t) ^ (c t) := by
        rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun t _ => ?_
        calc ∏ a ∈ Finset.univ.filter (fun a : A => φ a = t), p (φ a)
            = ∏ _a ∈ Finset.univ.filter (fun a : A => φ a = t), p t :=
              Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
          _ = (p t) ^ (Finset.univ.filter (fun a : A => φ a = t)).card := by rw [Finset.prod_const]
          _ = (p t) ^ (c t) := by rw [hcnt t]
      rw [hfib, finEntropy, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hct : c t = 0
      · have hpt : p t = 0 := by dsimp only [p]; simp [hct]
        simp [hct, hpt, shannonTerm]
      · have hpt_pos : 0 < p t := by
          dsimp only [p]; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hct) hApos
        have hst : shannonTerm (p t) = -(p t) * Real.log (p t) := by
          rw [shannonTerm_eq_negMulLog hpt_pos.le, Real.negMulLog]
        rw [hst]
        have harg : -((A.card : ℝ) * (-(p t) * Real.log (p t))) = (c t : ℝ) * Real.log (p t) := by
          dsimp only [p]; field_simp [hApos.ne']
        rw [harg, mul_comm, Real.exp_mul, Real.exp_log hpt_pos, Real.rpow_natCast]
    have hF : (F.card : ℝ) * Real.exp (-((A.card : ℝ) * finEntropy p)) ≤ 1 := by
      have hrew : ∑ φ ∈ F, ∏ a : A, p (φ a) = (F.card : ℝ) * Real.exp (-((A.card : ℝ) * finEntropy p)) := by
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      linarith
    calc (F.card : ℝ)
        = ((F.card : ℝ) * Real.exp (-((A.card : ℝ) * finEntropy p))) * Real.exp ((A.card : ℝ) * finEntropy p) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((A.card : ℝ) * finEntropy p) :=
          mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
      _ = Real.exp ((A.card : ℝ) * finEntropy p) := one_mul _

/-! ## 4. Greedy Decreasing-Order Pivots, Non-Pivot Affine Forms, & `r × r` Difference Minor -/

/-- Projection keeping coordinates strictly greater than `k : Fin L`. -/
def projGtIdx {L : ℕ} (k : Fin L) (y : Fin L → Bool) : Fin L → Bool :=
  fun j => if k < j then y j else false

/-- Projection keeping coordinates `≥ k : Fin L`. -/
def projGeIdx {L : ℕ} (k : Fin L) (y : Fin L → Bool) : Fin L → Bool :=
  fun j => if k ≤ j then y j else false

/-- Coordinate `k` is a greedy decreasing-order pivot of `Y` iff adding `k` strictly increases `boolAffineRank`. -/
def isPivot {L : ℕ} (Y : Finset (Fin L → Bool)) (k : Fin L) : Prop :=
  boolAffineRank (Y.image (projGtIdx k)) < boolAffineRank (Y.image (projGeIdx k))

/-- Set of greedy decreasing-order pivot coordinates of `Y`. -/
noncomputable def pivots {L : ℕ} (Y : Finset (Fin L → Bool)) : Finset (Fin L) :=
  Finset.univ.filter (isPivot Y)

/-- Coordinate-zeroing linear map `π_k : ℝ^L →ₗ ℝ^L` killing coordinate `k`. -/
private noncomputable def zeroCoordMap {L : ℕ} (k : Fin L) :
    EuclideanSpace ℝ (Fin L) →ₗ[ℝ] EuclideanSpace ℝ (Fin L) where
  toFun v := WithLp.toLp 2 (fun j => if j = k then 0 else v j)
  map_add' u v := by ext j; by_cases h : j = k <;> simp [h]
  map_smul' c v := by ext j; by_cases h : j = k <;> simp [h]

private lemma zeroCoordMap_projGe {L : ℕ} (k : Fin L) (y : Fin L → Bool) :
    zeroCoordMap k (boolToReal (projGeIdx k y)) = boolToReal (projGtIdx k y) := by
  ext j
  simp only [zeroCoordMap, LinearMap.coe_mk, AddHom.coe_mk, boolToReal_apply, projGeIdx, projGtIdx]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, lt_irrefl, Bool.false_eq_true]
  · simp only [hjk, ↓reduceIte]
    have hiff : (k ≤ j) ↔ (k < j) := ⟨fun h => lt_of_le_of_ne h (Ne.symm hjk), le_of_lt⟩
    simp only [hiff]; rfl

private lemma linearMap_map_vectorSpan {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (s : Set E) :
    Submodule.map f (vectorSpan ℝ s) = vectorSpan ℝ (f '' s) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (map_sub f x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub f x y⟩

private lemma finrank_ker_zeroCoordMap {L : ℕ} (k : Fin L) :
    Module.finrank ℝ (LinearMap.ker (zeroCoordMap k)) = 1 := by
  have hker : LinearMap.ker (zeroCoordMap k) = Submodule.span ℝ {EuclideanSpace.single k (1 : ℝ)} := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v k, ?_⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hj0 : zeroCoordMap k v j = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin L) => w j) hv
        simp only [zeroCoordMap, LinearMap.coe_mk, AddHom.coe_mk, if_neg hjk] at hj0
        simp [hj0, Ne.symm hjk]
    · rintro ⟨c, rfl⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [zeroCoordMap]
      · simp [zeroCoordMap, hjk, PiLp.single_apply]
  rw [hker, finrank_span_singleton]
  intro h0
  have := congrArg (fun w : EuclideanSpace ℝ (Fin L) => w k) h0
  simp at this

/-- Rank-nullity comparison between `projGtIdx k` and `projGeIdx k`:
`rank(projGtIdx k) ≤ rank(projGeIdx k) ≤ rank(projGtIdx k) + 1`, AND equality holds iff
`y ↦ y k` is an affine function of `projGtIdx k y` on `Y`! -/
theorem rank_projGe_bounds_and_nonpivot_affine {L : ℕ} (Y : Finset (Fin L → Bool)) (k : Fin L) :
    boolAffineRank (Y.image (projGtIdx k)) ≤ boolAffineRank (Y.image (projGeIdx k)) ∧
    boolAffineRank (Y.image (projGeIdx k)) ≤ boolAffineRank (Y.image (projGtIdx k)) + 1 ∧
    (¬ isPivot Y k →
      ∃ (φ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ) (c : ℝ),
        ∀ y ∈ Y, φ (boolToReal (projGtIdx k y)) + c = if y k then (1 : ℝ) else 0) := by
  let Sge : Set (EuclideanSpace ℝ (Fin L)) := ↑((Y.image (projGeIdx k)).image boolToReal)
  let Sgt : Set (EuclideanSpace ℝ (Fin L)) := ↑((Y.image (projGtIdx k)).image boolToReal)
  let Vge : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sge
  let Vgt : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sgt
  have hImg : zeroCoordMap k '' Sge = Sgt := by
    ext v
    simp only [Sge, Sgt, Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨projGtIdx k y, ⟨y, hy, rfl⟩, (zeroCoordMap_projGe k y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨boolToReal (projGeIdx k y), ⟨projGeIdx k y, ⟨y, hy, rfl⟩, rfl⟩, zeroCoordMap_projGe k y⟩
  have hmap : Submodule.map (zeroCoordMap k) Vge = Vgt := by
    dsimp only [Vge, Vgt]
    rw [linearMap_map_vectorSpan (zeroCoordMap k), hImg]
  let f : Vge →ₗ[ℝ] EuclideanSpace ℝ (Fin L) := (zeroCoordMap k).domRestrict Vge
  have hrange : LinearMap.range f = Vgt := by
    rw [← hmap]; ext v; simp [f, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hrn
  have hker_le : Module.finrank ℝ (LinearMap.ker f) ≤ 1 := by
    have hinj : Function.Injective (Submodule.subtype Vge) := Submodule.subtype_injective Vge
    have hsub : Submodule.map (Submodule.subtype Vge) (LinearMap.ker f) ≤ LinearMap.ker (zeroCoordMap k) := by
      rintro v ⟨⟨x, hx⟩, hxf, rfl⟩
      exact hxf
    calc Module.finrank ℝ (LinearMap.ker f)
        = Module.finrank ℝ (Submodule.map (Submodule.subtype Vge) (LinearMap.ker f)) :=
          (Submodule.equivMapOfInjective (Submodule.subtype Vge) hinj (LinearMap.ker f)).finrank_eq
      _ ≤ Module.finrank ℝ (LinearMap.ker (zeroCoordMap k)) := Submodule.finrank_mono hsub
      _ = 1 := finrank_ker_zeroCoordMap k
  have hrGe : boolAffineRank (Y.image (projGeIdx k)) = Module.finrank ℝ Vge := rfl
  have hrGt : boolAffineRank (Y.image (projGtIdx k)) = Module.finrank ℝ Vgt := rfl
  refine ⟨by omega, by omega, fun hnot => ?_⟩
  unfold isPivot at hnot
  have hker0 : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hker_bot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  by_cases hYne : Y.Nonempty
  · obtain ⟨y0, hy0⟩ := hYne
    -- Since `ker f = ⊥`, `f` induces a linear equiv `e : Vge ≃ₗ[ℝ] Vgt`!
    let e : Vge ≃ₗ[ℝ] Vgt :=
      (LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker_bot)).trans (LinearEquiv.ofEq _ _ hrange)
    -- Functional `g : Vgt →ₗ ℝ`, `v ↦ (e.symm v).1 k`!
    let coordK : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v k
        map_add' := fun u v => rfl
        map_smul' := fun c v => rfl }
    let gVgt : Vgt →ₗ[ℝ] ℝ := (coordK.comp (Submodule.subtype Vge)).comp e.symm.toLinearMap
    -- Extend `gVgt` from `Vgt` to all of `EuclideanSpace ℝ (Fin L)` via a linear projection `Vgt.exists_isCompl`!
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Vgt
    let projVgt : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] Vgt := Submodule.projectionOnto Vgt W hW
    let φ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ := gVgt.comp projVgt
    refine ⟨φ, (if y0 k then (1 : ℝ) else 0) - φ (boolToReal (projGtIdx k y0)), fun y hy => ?_⟩
    have hdiff_ge : boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0) ∈ Vge := by
      have h1 : boolToReal (projGeIdx k y) ∈ Sge :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨projGeIdx k y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩)
      have h2 : boolToReal (projGeIdx k y0) ∈ Sge :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨projGeIdx k y0, Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩)
      exact vsub_mem_vectorSpan ℝ h1 h2
    have hf_eq : (e ⟨boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0), hdiff_ge⟩ : EuclideanSpace ℝ (Fin L)) =
        boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0) := by
      change zeroCoordMap k (boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0)) = _
      rw [map_sub, zeroCoordMap_projGe, zeroCoordMap_projGe]
    have hdiff_gt : boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0) ∈ Vgt := by
      rw [← hf_eq]; exact (e ⟨_, hdiff_ge⟩).2
    have he_symm : e.symm ⟨boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0), hdiff_gt⟩ =
        ⟨boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0), hdiff_ge⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hf_eq.symm
    have hφ_diff : φ (boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0)) =
        (if y k then (1 : ℝ) else 0) - (if y0 k then (1 : ℝ) else 0) := by
      have hproj : projVgt (boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0)) =
          ⟨boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0), hdiff_gt⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨_, hdiff_gt⟩
      change gVgt (projVgt _) = _
      rw [hproj]
      change ((e.symm ⟨boolToReal (projGtIdx k y) - boolToReal (projGtIdx k y0), hdiff_gt⟩).1) k = _
      rw [he_symm]
      simp [boolToReal_apply, projGeIdx]
    rw [map_sub] at hφ_diff
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hYne]
    exact ⟨0, 0, fun _ h => by simp at h⟩

/-- Monotonicity of pivot sets: `Z ⊆ Y → pivots Z ⊆ pivots Y`. -/
lemma pivots_subset_of_subset {L : ℕ} {Z Y : Finset (Fin L → Bool)} (hZY : Z ⊆ Y) :
    pivots Z ⊆ pivots Y := by
  intro k hk
  simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  by_contra hnotY
  obtain ⟨φ, c, hφ⟩ := (rank_projGe_bounds_and_nonpivot_affine Y k).2.2 hnotY
  -- On `Z`, `y k` is already an affine function of `projGtIdx k y`, so `ker (zeroCoordMap k |_{Vge(Z)}) = ⊥`!
  let Sge : Set (EuclideanSpace ℝ (Fin L)) := ↑((Z.image (projGeIdx k)).image boolToReal)
  let Sgt : Set (EuclideanSpace ℝ (Fin L)) := ↑((Z.image (projGtIdx k)).image boolToReal)
  let Vge : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sge
  let Vgt : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sgt
  have hImg : zeroCoordMap k '' Sge = Sgt := by
    ext v; simp only [Sge, Sgt, Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨projGtIdx k y, ⟨y, hy, rfl⟩, (zeroCoordMap_projGe k y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨boolToReal (projGeIdx k y), ⟨projGeIdx k y, ⟨y, hy, rfl⟩, rfl⟩, zeroCoordMap_projGe k y⟩
  have hmap : Submodule.map (zeroCoordMap k) Vge = Vgt := by
    dsimp only [Vge, Vgt]; rw [linearMap_map_vectorSpan, hImg]
  let f : Vge →ₗ[ℝ] EuclideanSpace ℝ (Fin L) := (zeroCoordMap k).domRestrict Vge
  have hrange : LinearMap.range f = Vgt := by
    rw [← hmap]; ext v; simp [f, Submodule.mem_map]
  -- Show `∀ v ∈ Vge, v k = φ (zeroCoordMap k v)`!
  have hv_eq : ∀ v ∈ Vge, v k = φ (zeroCoordMap k v) := by
    intro v hv
    let ψ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ :=
      { toFun := fun w => w k - φ (zeroCoordMap k w)
        map_add' := fun u w => by simp [map_add]; ring
        map_smul' := fun r w => by simp [map_smul]; ring }
    have hmem : v ∈ LinearMap.ker ψ := by
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨u, hu, w, hw, rfl⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp hw'
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub,
        map_sub, zeroCoordMap_projGe]
      have e1 := hφ y1 (hZY hy1)
      have e2 := hφ y2 (hZY hy2)
      simp only [boolToReal_apply, projGeIdx, le_refl, ↓reduceIte]
      linarith
    simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk] at hmem
    linarith
  have hker_bot : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hvf
    ext j
    have h0 : zeroCoordMap k v = 0 := hvf
    by_cases hjk : j = k
    · subst hjk
      have := hv_eq v hv; rw [h0, map_zero] at this; exact this
    · have := congrArg (fun w : EuclideanSpace ℝ (Fin L) => w j) h0
      simpa [zeroCoordMap, hjk] using this
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_bot, finrank_bot, add_zero] at hrn
  exact (ne_of_lt hk) hrn

/-- Exact telescoping rank identity for any `k : Fin L`:
`boolAffineRank (Y.image (projGtIdx k)) = #{j ∈ pivots Y : k < j}` and
`boolAffineRank (Y.image (projGeIdx k)) = #{j ∈ pivots Y : k ≤ j}`! -/
lemma boolAffineRank_projGtIdx_eq {L : ℕ} (Y : Finset (Fin L → Bool)) :
    ∀ (m : ℕ) (_hm : m ≤ L),
      boolAffineRank (Y.image (fun y j => if L - m ≤ j.1 then y j else false)) =
        ((pivots Y).filter (fun j : Fin L => L - m ≤ j.1)).card := by
  intro m
  induction m with
  | zero =>
    intro _
    have hconst : (Y.image (fun (y : Fin L → Bool) (j : Fin L) => if L - 0 ≤ j.1 then y j else false)).card ≤ 1 := by
      have hsub : Y.image (fun (y : Fin L → Bool) (j : Fin L) => if L - 0 ≤ j.1 then y j else false) ⊆ {fun _ => false} := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_singleton]; funext j; simp [not_le.mpr j.2]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hr0 : boolAffineRank (Y.image (fun (y : Fin L → Bool) (j : Fin L) => if L - 0 ≤ j.1 then y j else false)) = 0 := by
      by_cases hne : (Y.image (fun (y : Fin L → Bool) (j : Fin L) => if L - 0 ≤ j.1 then y j else false)).Nonempty
      · have := boolAffineRank_le_card_sub_one hne; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        unfold boolAffineRank affineDim
        rw [Finset.image_empty, Finset.coe_empty, vectorSpan_empty, finrank_bot]
    have hflt : (pivots Y).filter (fun j : Fin L => L - 0 ≤ j.1) = ∅ := by
      ext j; simp [not_le.mpr j.2]
    rw [hr0, hflt, Finset.card_empty]
  | succ m ih =>
    intro _hm
    let k : Fin L := ⟨L - (m + 1), by omega⟩
    have hgt_eq : (fun (y : Fin L → Bool) (j : Fin L) => if L - m ≤ j.1 then y j else false) = projGtIdx k := by
      funext y j; unfold projGtIdx; dsimp only [k]
      have : (L - m ≤ j.1) ↔ (⟨L - (m + 1), by omega⟩ : Fin L) < j := by simp [Fin.lt_def]; omega
      simp [this]
    have hge_eq : (fun (y : Fin L → Bool) (j : Fin L) => if L - (m + 1) ≤ j.1 then y j else false) = projGeIdx k := by
      funext y j; unfold projGeIdx; dsimp only [k]; simp [Fin.le_def]
    rw [hge_eq]
    have hih := ih (by omega)
    rw [hgt_eq] at hih
    have hflt_gt : (pivots Y).filter (fun j : Fin L => L - m ≤ j.1) =
        (pivots Y).filter (fun j : Fin L => k < j) := by
      ext j; simp [k, Fin.lt_def]; omega
    have hflt_ge : (pivots Y).filter (fun j : Fin L => L - (m + 1) ≤ j.1) =
        (pivots Y).filter (fun j : Fin L => k ≤ j) := by
      ext j; simp [k, Fin.le_def]
    rw [hflt_gt] at hih
    rw [hflt_ge]
    have ⟨hle1, hle2, _⟩ := rank_projGe_bounds_and_nonpivot_affine Y k
    by_cases hp : isPivot Y k
    · have hr_step : boolAffineRank (Y.image (projGeIdx k)) = boolAffineRank (Y.image (projGtIdx k)) + 1 := by
        unfold isPivot at hp; omega
      have hset : (pivots Y).filter (fun j : Fin L => k ≤ j) =
          insert k ((pivots Y).filter (fun j : Fin L => k < j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, pivots, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hkj⟩
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hj, hlt⟩
        · rintro (rfl | ⟨hj, hlt⟩)
          · exact ⟨hp, le_rfl⟩
          · exact ⟨hj, hlt.le⟩
      rw [hr_step, hih, hset, Finset.card_insert_of_notMem (by simp)]
    · have hr_step : boolAffineRank (Y.image (projGeIdx k)) = boolAffineRank (Y.image (projGtIdx k)) := by
        unfold isPivot at hp; omega
      have hset : (pivots Y).filter (fun j : Fin L => k ≤ j) =
          (pivots Y).filter (fun j : Fin L => k < j) := by
        ext j; simp only [Finset.mem_filter, pivots, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hkj⟩
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact absurd hj hp
          · exact ⟨hj, hlt⟩
        · rintro ⟨hj, hlt⟩; exact ⟨hj, hlt.le⟩
      rw [hr_step, hih, hset]

/-- Exact rank identity for ANY strictly increasing `scale : Fin L → ℝ` and ANY threshold `s : ℝ`:
`boolAffineRank (Y.image (PrefixTree.projGt scale s)) = #{j ∈ pivots Y : s < scale j}`! -/
theorem boolAffineRank_projGt_eq_card_pivots {L : ℕ} {scale : Fin L → ℝ} (hmono : StrictMono scale)
    (Y : Finset (Fin L → Bool)) (s : ℝ) :
    boolAffineRank (Y.image (PrefixTree.projGt scale s)) =
      ((pivots Y).filter (fun j : Fin L => s < scale j)).card := by
  let S := Finset.univ.filter (fun j : Fin L => s < scale j)
  by_cases hSne : S.Nonempty
  · let j0 := S.min' hSne
    have hj0_mem : s < scale j0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hiff : ∀ j : Fin L, s < scale j ↔ j0.1 ≤ j.1 := by
      intro j; constructor
      · intro hs
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs⟩
        exact Finset.min'_le S j hjS
      · intro hle
        exact lt_of_lt_of_le hj0_mem (hmono.monotone hle)
    have hproj_eq : PrefixTree.projGt scale s = fun y j => if L - (L - j0.1) ≤ j.1 then y j else false := by
      funext y j; unfold PrefixTree.projGt
      have : L - (L - j0.1) = j0.1 := by omega
      rw [this]; simp [hiff j]
    have hflt_eq : (pivots Y).filter (fun j : Fin L => s < scale j) =
        (pivots Y).filter (fun j : Fin L => L - (L - j0.1) ≤ j.1) := by
      ext j; simp only [Finset.mem_filter]
      have : L - (L - j0.1) = j0.1 := by omega
      rw [this, hiff j]
    rw [hproj_eq, hflt_eq]
    exact boolAffineRank_projGtIdx_eq Y (L - j0.1) (by omega)
  · have hno : ∀ j : Fin L, ¬ s < scale j := by
      intro j hj; exact hSne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hproj_eq : PrefixTree.projGt scale s = fun y j => if L - 0 ≤ j.1 then y j else false := by
      funext y j; unfold PrefixTree.projGt
      simp [hno j, not_le.mpr j.2]
    have hflt_eq : (pivots Y).filter (fun j : Fin L => s < scale j) =
        (pivots Y).filter (fun j : Fin L => L - 0 ≤ j.1) := by
      ext j; simp [hno j, not_le.mpr j.2]
    rw [hproj_eq, hflt_eq]
    exact boolAffineRank_projGtIdx_eq Y 0 (Nat.zero_le L)

theorem pivots_card_eq_rank {L : ℕ} (Y : Finset (Fin L → Bool)) :
    (pivots Y).card = boolAffineRank Y := by
  have h := boolAffineRank_projGtIdx_eq Y L le_rfl
  have h1 : (fun (y : Fin L → Bool) (j : Fin L) => if L - L ≤ j.1 then y j else false) = id := by
    funext y j; simp
  have h2 : (pivots Y).filter (fun j : Fin L => L - L ≤ j.1) = pivots Y := by
    ext j; simp
  rw [h1, Finset.image_id, h2] at h
  exact h.symm

/-- Determinant of any `r × r` matrix with entries in `[-1, 1]` has `|det B| ≤ r!`. -/
lemma abs_det_le_factorial {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) : |B.det| ≤ (Nat.factorial r : ℝ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, B (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin r), |Equiv.Perm.sign σ • ∏ i : Fin r, B (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hB (σ i) i)
    _ = (Nat.factorial r : ℝ) := by simp [Fintype.card_perm]

/-- Every adjugate entry of an `r × r` `{-1, 0, 1}` matrix has `|adjugate A b a| ≤ (r - 1)!`. -/
lemma abs_adjugate_le_factorial {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ 1) (b a : Fin r) :
    |((A.adjugate b a : ℤ) : ℝ)| ≤ (Nat.factorial (r - 1) : ℝ) := by
  cases r with
  | zero => exact Fin.elim0 b
  | succ r' =>
    -- Wait: `A.adjugate b a = (A.updateRow a (Pi.single b 1)).det`!
    -- Even better: `Matrix.adjugate_apply` IS `(A.updateRow a (Pi.single b 1)).det`!
    -- Actually let's check `|((A.updateRow a (Pi.single b 1)).det : ℝ)|`:
    -- expanding along row `a` (`Matrix.det_succ_row`), ONLY entry `b` is nonzero (= 1),
    -- so its determinant is `± det(submatrix of size r')`, which by `abs_det_le_factorial` is `≤ r'!`!
    have hdet : ((A.adjugate b a : ℤ) : ℝ) =
        ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) *
          ((A.submatrix a.succAbove b.succAbove).map (Int.cast : ℤ → ℝ)).det := by
      rw [Matrix.adjugate_apply]
      change (Int.castRingHom ℝ) (A.updateRow a (Pi.single b 1)).det = _
      rw [RingHom.map_det]
      have hmap : (A.updateRow a (Pi.single b 1)).map (Int.castRingHom ℝ) =
          (A.map (Int.castRingHom ℝ)).updateRow a (Pi.single b 1) := by
        ext i j; by_cases hi : i = a
        · subst hi; by_cases hj : j = b <;> simp [hj]
        · simp [hi]
      change ((A.updateRow a (Pi.single b 1)).map (Int.castRingHom ℝ)).det = _
      rw [hmap, Matrix.det_succ_row _ a]
      rw [Finset.sum_eq_single b]
      · simp [Matrix.updateRow_self]; rfl
      · intro j _ hjb
        simp [Matrix.updateRow_self, hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hdet, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa using abs_det_le_factorial ((A.submatrix a.succAbove b.succAbove).map (Int.cast : ℤ → ℝ))
      (fun i j => by simpa using hA (a.succAbove i) (b.succAbove j))

/-- **Invertible `r × r` Pivot Minor Theorem**:
Given `m` distinct rows `f : Fin m ↪ (Fin L → Bool)` (`m ≥ 1`), let `Y = Finset.univ.image f` and
let `p : Fin r ↪ Fin L` enumerate `pivots Y`. Then there exist `r` row indices `rowIdx : Fin r ↪ Fin m`
such that the `r × r` `{-1, 0, 1}` integer difference matrix `A a b = f (rowIdx a) (p b) - f 0 (p b)`
satisfies `A.det ≠ 0`, and for ANY weights `w : Fin L → ℝ` and `B ≥ 0` such that every row sum
difference has `|∑ k, (f (rowIdx a) k - f 0 k) * w k| ≤ B`:
every pivot weight `w (p b)` lies within `(r! : ℝ) * B` of a deterministic center depending ONLY on
`A` and the non-pivot remainder sums! -/
private lemma matrix_det_ne_zero_of_row_indep {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (hindep : LinearIndependent ℝ (fun a : Fin r => M a)) : M.det ≠ 0 := by
  have hinj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : ∑ a : Fin r, v a • M a = 0 := by
      funext j
      have hj := congrFun hv j
      have hj' : ∑ a : Fin r, v a * M a j = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj'
    exact funext (Fintype.linearIndependent_iff.mp hindep v h0)
  have hbij : Function.Bijective Mᵀ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eM : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) := LinearEquiv.ofBijective Mᵀ.mulVecLin hbij
  let N : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' eM.symm.toLinearMap
  have hmul1 : Mᵀ * N = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have happly : Mᵀ.mulVecLin (N.mulVecLin v) = v := by
      change eM (Matrix.toLin' N v) = v
      have hN : Matrix.toLin' N = eM.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      rw [hN]
      exact eM.apply_symm_apply v
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact happly
  intro h0
  have hdet1 := congrArg Matrix.det hmul1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, zero_mul] at hdet1
  exact zero_ne_one hdet1

theorem exists_invertible_pivot_minor {L m r : ℕ} (hm : 1 ≤ m)
    (f : Fin m ↪ (Fin L → Bool)) (p : Fin r ↪ Fin L)
    (hp_img : Finset.univ.image p = pivots (Finset.univ.image f)) :
    ∃ (rowIdx : Fin r ↪ Fin m),
      let A : Matrix (Fin r) (Fin r) ℤ :=
        fun a b => (if f (rowIdx a) (p b) then 1 else 0) - (if f ⟨0, hm⟩ (p b) then 1 else 0)
      A.det ≠ 0 ∧
      ∀ (w : Fin L → ℝ) (B : ℝ), 0 ≤ B →
        (∀ a : Fin r, |∑ k : Fin L, (((if f (rowIdx a) k then (1 : ℝ) else 0) -
            (if f ⟨0, hm⟩ k then 1 else 0)) * w k)| ≤ B) →
        ∀ b : Fin r,
          let R : Fin r → ℝ := fun a =>
            ∑ k ∈ Finset.univ \ pivots (Finset.univ.image f),
              (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)
          let center : ℝ := -((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a
          |w (p b) - center| ≤ (Nat.factorial r : ℝ) * B := by
  let Y := Finset.univ.image f
  let y0 := f ⟨0, hm⟩
  -- Define the `m × r` difference matrix `D` over `ℝ`.
  let D : Matrix (Fin m) (Fin r) ℝ :=
    fun i b => (if f i (p b) then (1 : ℝ) else 0) - (if y0 (p b) then 1 else 0)
  -- Step 1: The `r` columns of `D` are linearly independent over `ℝ`!
  have hcol_indep : LinearIndependent ℝ (fun b : Fin r => fun i : Fin m => D i b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter (fun b : Fin r => c b ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; intro b
      by_contra hcb
      have : b ∈ (Finset.univ.filter (fun b : Fin r => c b ≠ 0)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
      rw [hempty] at this; simp at this
    -- Pick `b0` with the SMALLEST pivot coordinate `p b0` having `c b0 ≠ 0`!
    let S_piv := (Finset.univ.filter (fun b : Fin r => c b ≠ 0)).image p
    have hSpiv_ne : S_piv.Nonempty := hsupp.image p
    let k0 := S_piv.min' hSpiv_ne
    obtain ⟨b0, hb0_mem, hpb0⟩ := Finset.mem_image.mp (Finset.min'_mem S_piv hSpiv_ne)
    have hcb0 : c b0 ≠ 0 := (Finset.mem_filter.mp hb0_mem).2
    -- Express `y (p b0) - y0 (p b0)` as a linear combination of `{y (p b) - y0 (p b) : p b > p b0}` on ALL of `Y`!
    have hrel : ∀ y ∈ Y,
        (if y (p b0) then (1 : ℝ) else 0) - (if y0 (p b0) then 1 else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b),
          (-(c b / c b0)) * ((if y (p b) then (1 : ℝ) else 0) - (if y0 (p b) then 1 else 0)) := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      have hi0 : ∑ b : Fin r, c b * D i b = 0 := by
        have := congrFun hc i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hsplit : ∑ b : Fin r, c b * D i b =
          c b0 * D i b0 + ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), c b * D i b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
        congr 1
        refine (Finset.sum_subset (fun b hb => Finset.mem_erase.mpr
            ⟨fun h => by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hb).2, Finset.mem_univ b⟩)
          fun b hb hnot => ?_).symm
        have hnotgt : ¬ p b0 < p b := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        have hneb0 : b ≠ b0 := (Finset.mem_erase.mp hb).1
        by_cases hcb : c b = 0
        · simp [hcb]
        · exfalso
          have hmem : p b ∈ S_piv := Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩, rfl⟩
          have hle : p b0 ≤ p b := hpb0 ▸ Finset.min'_le S_piv (p b) hmem
          have hne_p : p b0 ≠ p b := fun h => hneb0 (p.injective h.symm)
          exact hnotgt (lt_of_le_of_ne hle hne_p)
      rw [hsplit] at hi0
      have hsolve : D i b0 = ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), (-(c b / c b0)) * D i b := by
        have : ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), (-(c b / c b0)) * D i b =
            -(1 / c b0) * ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), c b * D i b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [this]
        have h1 : c b0 * D i b0 = -(∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), c b * D i b) := by
          linarith
        field_simp [hcb0]; linarith
      exact hsolve
    -- That contradicts `p b0 ∈ pivots Y` (just as in `pivots_subset_of_subset`!)
    have hpb0_piv : isPivot Y (p b0) := by
      have hmem : p b0 ∈ pivots Y := hp_img ▸ Finset.mem_image.mpr ⟨b0, Finset.mem_univ b0, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
    let φ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b), (-(c b / c b0)) * v (p b)
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
    -- Check `∀ v ∈ Vge(Y, p b0), v (p b0) = φ (zeroCoordMap (p b0) v)`!
    let Sge : Set (EuclideanSpace ℝ (Fin L)) := ↑((Y.image (projGeIdx (p b0))).image boolToReal)
    let Sgt : Set (EuclideanSpace ℝ (Fin L)) := ↑((Y.image (projGtIdx (p b0))).image boolToReal)
    let Vge : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sge
    let Vgt : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := vectorSpan ℝ Sgt
    have hImg : zeroCoordMap (p b0) '' Sge = Sgt := by
      ext v; simp only [Sge, Sgt, Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨projGtIdx (p b0) y, ⟨y, hy, rfl⟩, (zeroCoordMap_projGe (p b0) y).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨boolToReal (projGeIdx (p b0) y), ⟨projGeIdx (p b0) y, ⟨y, hy, rfl⟩, rfl⟩, zeroCoordMap_projGe (p b0) y⟩
    have hmap : Submodule.map (zeroCoordMap (p b0)) Vge = Vgt := by
      dsimp only [Vge, Vgt]; rw [linearMap_map_vectorSpan, hImg]
    let fz : Vge →ₗ[ℝ] EuclideanSpace ℝ (Fin L) := (zeroCoordMap (p b0)).domRestrict Vge
    have hrange : LinearMap.range fz = Vgt := by
      rw [← hmap]; ext v; simp [fz, Submodule.mem_map]
    have hv_eq : ∀ v ∈ Vge, v (p b0) = φ (zeroCoordMap (p b0) v) := by
      intro v hv
      let ψ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ :=
        { toFun := fun w => w (p b0) - φ (zeroCoordMap (p b0) w)
          map_add' := fun u w => by simp [map_add]; ring
          map_smul' := fun r w => by simp [map_smul]; ring }
      have hmem : v ∈ LinearMap.ker ψ := by
        refine Submodule.span_le.mpr ?_ hv
        rintro _ ⟨u, hu, w, hw, rfl⟩
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp hw'
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub,
          map_sub, zeroCoordMap_projGe, boolToReal_apply, projGeIdx, le_refl, ↓reduceIte]
        have e1 := hrel y1 hy1
        have e2 := hrel y2 hy2
        have hφ1 : φ (boolToReal (projGtIdx (p b0) y1)) - φ (boolToReal (projGtIdx (p b0) y2)) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b),
              (-(c b / c b0)) * ((if y1 (p b) then (1 : ℝ) else 0) - (if y2 (p b) then 1 else 0)) := by
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hlt := (Finset.mem_filter.mp hb).2
          simp only [boolToReal_apply, projGtIdx, if_pos hlt]; ring
        have hdiff_rel : (if y1 (p b0) then (1 : ℝ) else 0) - (if y2 (p b0) then 1 else 0) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin r => p b0 < p b),
              (-(c b / c b0)) * ((if y1 (p b) then (1 : ℝ) else 0) - (if y2 (p b) then 1 else 0)) := by
          have hsub := congrArg₂ (· - ·) e1 e2
          rw [← Finset.sum_sub_distrib] at hsub
          have hL : ((if y1 (p b0) then (1 : ℝ) else 0) - (if y0 (p b0) then 1 else 0)) -
              ((if y2 (p b0) then (1 : ℝ) else 0) - (if y0 (p b0) then 1 else 0)) =
              (if y1 (p b0) then (1 : ℝ) else 0) - (if y2 (p b0) then 1 else 0) := by ring
          rw [hL] at hsub; rw [hsub]
          refine Finset.sum_congr rfl fun b _ => by ring
        linarith
      simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk] at hmem
      linarith
    have hker_bot : LinearMap.ker fz = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hvf
      ext j
      have h0 : zeroCoordMap (p b0) v = 0 := hvf
      by_cases hjk : j = p b0
      · subst hjk; have := hv_eq v hv; rw [h0, map_zero] at this; exact this
      · have := congrArg (fun w : EuclideanSpace ℝ (Fin L) => w j) h0
        simpa [zeroCoordMap, hjk] using this
    have hrn := LinearMap.finrank_range_add_finrank_ker fz
    rw [hrange, hker_bot, finrank_bot, add_zero] at hrn
    exact (ne_of_lt hpb0_piv) hrn
  -- Step 2: Since `D` has `r` linearly independent columns, its row span equals `⊤ : Submodule ℝ (Fin r → ℝ)`!
  have hrow_span : Submodule.span ℝ (Set.range (fun i : Fin m => D i)) = ⊤ := by
    have hmulVec_inj : Function.Injective D.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have h0 : ∑ b : Fin r, v b • (fun i : Fin m => D i b) = 0 := by
        funext i
        have hi := congrFun hv i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      exact funext (Fintype.linearIndependent_iff.mp hcol_indep v h0)
    have hrank : D.rank = r := by
      unfold Matrix.rank
      rw [LinearMap.finrank_range_of_inj hmulVec_inj, Module.finrank_fin_fun]
    have hrow_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : Fin m => D i))) = r := by
      have h := D.rank_transpose
      rw [hrank] at h
      have hrange_eq : LinearMap.range Dᵀ.mulVecLin = Submodule.span ℝ (Set.range (fun i : Fin m => D i)) := by
        rw [Matrix.range_mulVecLin]; rfl
      rw [← hrange_eq]; exact h
    exact Submodule.eq_top_of_finrank_eq (by rw [hrow_rank, Module.finrank_fin_fun])
  -- Extract a basis of `Fin r → ℝ` of size `r` from the rows `{D i : i ∈ Fin m}`!
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ (Set.range (fun i : Fin m => D i))
  have hs_top : Submodule.span ℝ s = ⊤ := hs_span.trans hrow_span
  have hscard : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset (Fin r → ℝ) := hscard.toFinset
  have hsFin_card : sFin.card = r := by
    have h1 := finrank_span_eq_card
      (hs_indep.comp (fun x : sFin => (⟨x.1, hscard.mem_toFinset.mp x.2⟩ : s))
        (fun x y h => Subtype.ext (congrArg (Subtype.val : s → Fin r → ℝ) h)))
    have hset : Set.range ((Subtype.val : s → Fin r → ℝ) ∘ fun x : sFin => (⟨x.1, hscard.mem_toFinset.mp x.2⟩ : s)) = s := by
      ext v; simp [sFin, hscard.mem_toFinset]
    rw [hset, hs_top, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  let eBasis : Fin r ≃ sFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsFin_card])).symm
  -- For each `a : Fin r`, pick `idx a : Fin m` such that `D (idx a) = (eBasis a).1`!
  have hex_row : ∀ a : Fin r, ∃ i : Fin m, D i = (eBasis a).1 := fun a =>
    hs_sub (hscard.mem_toFinset.mp (eBasis a).2)
  let rowFun : Fin r → Fin m := fun a => (hex_row a).choose
  have hrowFun_spec : ∀ a : Fin r, D (rowFun a) = (eBasis a).1 := fun a => (hex_row a).choose_spec
  have hrowFun_inj : Function.Injective rowFun := by
    intro a1 a2 heq
    have h1 : (eBasis a1).1 = (eBasis a2).1 := by rw [← hrowFun_spec a1, ← hrowFun_spec a2, heq]
    exact eBasis.injective (Subtype.ext h1)
  let rowIdx : Fin r ↪ Fin m := ⟨rowFun, hrowFun_inj⟩
  refine ⟨rowIdx, ?_, ?_⟩
  · -- Prove `A.det ≠ 0` because the rows of `A.map (Int.cast : ℤ → ℝ)` are `eBasis` (linearly independent)!
    let A : Matrix (Fin r) (Fin r) ℤ :=
      fun a b => (if f (rowIdx a) (p b) then 1 else 0) - (if f ⟨0, hm⟩ (p b) then 1 else 0)
    have hAR : A.map (Int.castRingHom ℝ) = fun a b => D (rowIdx a) b := by
      ext a b
      change ((A a b : ℤ) : ℝ) = D (rowIdx a) b
      dsimp only [A, D, y0]
      split_ifs <;> norm_num
    have hindep_rows : LinearIndependent ℝ (fun a : Fin r => (A.map (Int.castRingHom ℝ)) a) := by
      rw [hAR]
      have hrew : (fun a : Fin r => D (rowIdx a)) = (fun a : Fin r => (eBasis a).1) := funext hrowFun_spec
      rw [hrew]
      exact hs_indep.comp (fun a => (⟨(eBasis a).1, hscard.mem_toFinset.mp (eBasis a).2⟩ : s))
        (fun a1 a2 h => eBasis.injective (Subtype.ext (congrArg (Subtype.val : s → Fin r → ℝ) h)))
    have hdetR_ne : (A.map (Int.castRingHom ℝ)).det ≠ 0 :=
      matrix_det_ne_zero_of_row_indep _ hindep_rows
    intro hdet0
    apply hdetR_ne
    have hmd := RingHom.map_det (Int.castRingHom ℝ) A
    rw [hdet0, map_zero] at hmd
    exact hmd.symm
  · -- Solve `A * w_piv = b_vec - R` using `Matrix.adjugate_mul`!
    intro w B hB hdiff b
    let A : Matrix (Fin r) (Fin r) ℤ :=
      fun a b => (if f (rowIdx a) (p b) then 1 else 0) - (if f ⟨0, hm⟩ (p b) then 1 else 0)
    let AR : Matrix (Fin r) (Fin r) ℝ := A.map (Int.castRingHom ℝ)
    let R : Fin r → ℝ := fun a =>
      ∑ k ∈ Finset.univ \ pivots Y,
        (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)
    let diffVec : Fin r → ℝ := fun a =>
      ∑ k : Fin L, (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)
    -- Split `diffVec a = (AR.mulVec (w ∘ p)) a + R a`!
    have hsplit_a : ∀ a : Fin r, AR.mulVec (w ∘ p) a = diffVec a - R a := by
      intro a
      dsimp only [diffVec, R]
      have hpart : ∑ k : Fin L, (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k) =
          (∑ k ∈ pivots Y, (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)) +
          (∑ k ∈ Finset.univ \ pivots Y, (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hpiv_sum : (∑ k ∈ pivots Y, (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ k then 1 else 0)) * w k)) =
          AR.mulVec (w ∘ p) a := by
        rw [← hp_img, Finset.sum_image (fun x _ y _ h => p.injective h)]
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (((if f (rowIdx a) (p j) then (1 : ℝ) else 0) - (if f ⟨0, hm⟩ (p j) then 1 else 0)) * w (p j)) =
          ((A a j : ℤ) : ℝ) * w (p j)
        dsimp only [A]
        split_ifs <;> norm_num
      linarith
    -- Multiply by `AR.adjugate`: `(det A) * w(p b) = ∑ a, adj(A)_{b, a} * (diffVec a - R a)`!
    have hdetA_ne : (A.det : ℝ) ≠ 0 := by
      have hAR_eq : AR = fun a b => D (rowIdx a) b := by
        ext a b
        change ((A a b : ℤ) : ℝ) = D (rowIdx a) b
        dsimp only [A, D, y0]
        split_ifs <;> norm_num
      have hindep_rows : LinearIndependent ℝ (fun a : Fin r => AR a) := by
        rw [hAR_eq]
        have hrew : (fun a : Fin r => D (rowIdx a)) = (fun a : Fin r => (eBasis a).1) := funext hrowFun_spec
        rw [hrew]
        exact hs_indep.comp (fun a => (⟨(eBasis a).1, hscard.mem_toFinset.mp (eBasis a).2⟩ : s))
          (fun a1 a2 h => eBasis.injective (Subtype.ext (congrArg (Subtype.val : s → Fin r → ℝ) h)))
      have hdetR_ne : AR.det ≠ 0 := matrix_det_ne_zero_of_row_indep AR hindep_rows
      intro h0; apply hdetR_ne
      have hmd := RingHom.map_det (Int.castRingHom ℝ) A
      change (A.det : ℝ) = AR.det at hmd
      rw [← hmd, h0]
    have hdet_ge1 : (1 : ℝ) ≤ |(A.det : ℝ)| := by
      have hneZ : A.det ≠ 0 := fun h => hdetA_ne (by simp [h])
      have h1Z : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hneZ
      exact_mod_cast h1Z
    have hmul_adj : (A.det : ℝ) * w (p b) =
        ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * (diffVec a - R a) := by
      have h1 := congrFun (congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M.mulVec (w ∘ p)) (Matrix.adjugate_mul AR)) b
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      have hdet_eq : AR.det = (A.det : ℝ) := by
        simpa [AR] using (RingHom.map_det (Int.castRingHom ℝ) A).symm
      have hadj_eq : AR.adjugate = A.adjugate.map (Int.castRingHom ℝ) := by
        simpa [AR] using (RingHom.map_adjugate (Int.castRingHom ℝ) A).symm
      rw [hdet_eq, hadj_eq] at h1
      have h1' : ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * (AR.mulVec (w ∘ p) a) = (A.det : ℝ) * w (p b) := by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using h1
      rw [← h1']
      exact Finset.sum_congr rfl fun a _ => by rw [hsplit_a a]
    have hsolve : w (p b) - (-((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a) =
        ((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a := by
      have h2 : (A.det : ℝ) * (w (p b) - (-((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a)) =
          ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a := by
        have hsum_sub : ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * (diffVec a - R a) =
            (∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a) -
            (∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum_sub] at hmul_adj
        have hcancel : (A.det : ℝ) * ((A.det : ℝ)⁻¹) = 1 := mul_inv_cancel₀ hdetA_ne
        calc (A.det : ℝ) * (w (p b) - (-((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a))
            = (A.det : ℝ) * w (p b) + ((A.det : ℝ) * (A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * R a := by ring
          _ = ∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a := by rw [hcancel, one_mul, hmul_adj]; ring
      rw [← h2, inv_mul_cancel_left₀ hdetA_ne]
    dsimp only
    rw [hsolve, abs_mul, abs_inv]
    have hA_bd : ∀ i j : Fin r, |(A i j : ℝ)| ≤ 1 := fun i j => by
      dsimp only [A]; split_ifs <;> norm_num
    have hinv_le1 : |(A.det : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdet_ge1
    have hsum_bd : |∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a| ≤ (Nat.factorial r : ℝ) * B := by
      cases r with
      | zero => exact Fin.elim0 b
      | succ r' =>
        calc |∑ a : Fin (r' + 1), ((A.adjugate b a : ℤ) : ℝ) * diffVec a|
            ≤ ∑ a : Fin (r' + 1), |((A.adjugate b a : ℤ) : ℝ) * diffVec a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin (r' + 1), (Nat.factorial r' : ℝ) * B := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              exact mul_le_mul (by simpa using abs_adjugate_le_factorial A hA_bd b a) (hdiff a)
                (abs_nonneg _) (by positivity)
          _ = (Nat.factorial (r' + 1) : ℝ) * B := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
              push_cast; ring
    calc |(A.det : ℝ)|⁻¹ * |∑ a : Fin r, ((A.adjugate b a : ℤ) : ℝ) * diffVec a|
        ≤ 1 * ((Nat.factorial r : ℝ) * B) :=
          mul_le_mul hinv_le1 hsum_bd (abs_nonneg _) zero_le_one
      _ = (Nat.factorial r : ℝ) * B := one_mul _

/-! ## 5. Difference Encoding & Pivot-Deletion Exponential-Tail Theorem -/

/-- Canonical difference-column type for `m` rows relative to row `0`: maps `-1 ↦ 0, 0 ↦ 1, 1 ↦ 2`. -/
def diffColOf {m : ℕ} (hm : 1 ≤ m) (col : Fin m → Bool) : Fin m → Fin 3 :=
  fun i =>
    match col i, col ⟨0, hm⟩ with
    | false, true => 0
    | true, false => 2
    | _, _ => 1

/-- Integer value `{-1, 0, 1}` corresponding to a `Fin 3` code `0 ↦ -1, 1 ↦ 0, 2 ↦ 1`. -/
def fin3ToInt : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

lemma fin3ToInt_diffColOf {m : ℕ} (hm : 1 ≤ m) (col : Fin m → Bool) (i : Fin m) :
    (fin3ToInt (diffColOf hm col i) : ℝ) = (if col i then (1 : ℝ) else 0) - (if col ⟨0, hm⟩ then 1 else 0) := by
  unfold diffColOf fin3ToInt
  cases col i <;> cases col ⟨0, hm⟩ <;> norm_num

/-- Bijection between `diffColOf` and `canonForm`: two columns on `m` rows have the same
`diffColOf` iff they have the same `canonForm` (collapsing `all-false` and `all-true` ONLY)! -/
lemma diffColOf_eq_iff_canon {m : ℕ} (hm : 1 ≤ m) (c1 c2 : Fin m → Bool) :
    diffColOf hm c1 = diffColOf hm c2 ↔
      (if ∀ i, c1 i = true then (fun _ => false) else c1) =
      (if ∀ i, c2 i = true then (fun _ => false) else c2) := by
  have hconst_iff : ∀ c : Fin m → Bool, diffColOf hm c = (fun _ => (1 : Fin 3)) ↔ ∀ i, c i = c ⟨0, hm⟩ := by
    intro c; constructor
    · intro h i
      have hi := congrFun h i
      unfold diffColOf at hi
      cases hci : c i <;> cases hc0 : c ⟨0, hm⟩ <;> simp [hci, hc0] at hi ⊢
    · intro h; funext i; unfold diffColOf; rw [h i]; cases c ⟨0, hm⟩ <;> rfl
  constructor
  · intro heq
    by_cases hc1 : ∀ i, c1 i = c1 ⟨0, hm⟩
    · have h1eq : diffColOf hm c1 = fun _ => 1 := (hconst_iff c1).mpr hc1
      have hc2 : ∀ i, c2 i = c2 ⟨0, hm⟩ := (hconst_iff c2).mp (heq.symm.trans h1eq)
      have hL : (if ∀ i, c1 i = true then (fun _ => false) else c1) = fun _ => false := by
        cases h0 : c1 ⟨0, hm⟩
        · rw [if_neg (fun h => by have := h ⟨0, hm⟩; rw [h0] at this; exact Bool.false_ne_true this)]
          funext i; exact (hc1 i).trans h0
        · rw [if_pos (fun i => (hc1 i).trans h0)]
      have hR : (if ∀ i, c2 i = true then (fun _ => false) else c2) = fun _ => false := by
        cases h0 : c2 ⟨0, hm⟩
        · rw [if_neg (fun h => by have := h ⟨0, hm⟩; rw [h0] at this; exact Bool.false_ne_true this)]
          funext i; exact (hc2 i).trans h0
        · rw [if_pos (fun i => (hc2 i).trans h0)]
      rw [hL, hR]
    · push Not at hc1
      obtain ⟨j, hj⟩ := hc1
      have h1_notall : ¬ ∀ i, c1 i = true := by
        intro hall; exact hj ((hall j).trans (hall ⟨0, hm⟩).symm)
      cases h10 : c1 ⟨0, hm⟩
      · have h1j : c1 j = true := by cases h : c1 j <;> simp_all
        have hdj : diffColOf hm c2 j = 2 := by
          rw [← congrFun heq j]; unfold diffColOf; rw [h1j, h10]
        have h20 : c2 ⟨0, hm⟩ = false := by
          unfold diffColOf at hdj; cases h2j : c2 j <;> cases h20' : c2 ⟨0, hm⟩ <;> simp [h2j, h20'] at hdj ⊢
        have h2_notall : ¬ ∀ i, c2 i = true := fun hall => by
          have := hall ⟨0, hm⟩; rw [h20] at this; exact Bool.false_ne_true this
        rw [if_neg h1_notall, if_neg h2_notall]
        funext i
        have hdi := congrFun heq i
        unfold diffColOf at hdi; rw [h10, h20] at hdi
        cases h1i : c1 i <;> cases h2i : c2 i <;> simp [h1i, h2i] at hdi ⊢
      · have h1j : c1 j = false := by cases h : c1 j <;> simp_all
        have hdj : diffColOf hm c2 j = 0 := by
          rw [← congrFun heq j]; unfold diffColOf; rw [h1j, h10]
        have h20 : c2 ⟨0, hm⟩ = true := by
          unfold diffColOf at hdj; cases h2j : c2 j <;> cases h20' : c2 ⟨0, hm⟩ <;> simp [h2j, h20'] at hdj ⊢
        have h2j : c2 j = false := by
          unfold diffColOf at hdj; cases h2j' : c2 j <;> simp [h2j', h20] at hdj ⊢
        have h2_notall : ¬ ∀ i, c2 i = true := fun hall => by
          have := hall j; rw [h2j] at this; exact Bool.false_ne_true this
        rw [if_neg h1_notall, if_neg h2_notall]
        funext i
        have hdi := congrFun heq i
        unfold diffColOf at hdi; rw [h10, h20] at hdi
        cases h1i : c1 i <;> cases h2i : c2 i <;> simp [h1i, h2i] at hdi ⊢
  · intro hcan
    by_cases h1 : ∀ i, c1 i = true
    · rw [if_pos h1] at hcan
      have h1eq : diffColOf hm c1 = fun _ => 1 := (hconst_iff c1).mpr fun i => by rw [h1 i, h1 ⟨0, hm⟩]
      by_cases h2 : ∀ i, c2 i = true
      · rw [h1eq, (hconst_iff c2).mpr fun i => by rw [h2 i, h2 ⟨0, hm⟩]]
      · rw [if_neg h2] at hcan
        have hc2f : ∀ i, c2 i = false := fun i => (congrFun hcan i).symm
        rw [h1eq, (hconst_iff c2).mpr fun i => by rw [hc2f i, hc2f ⟨0, hm⟩]]
    · rw [if_neg h1] at hcan
      by_cases h2 : ∀ i, c2 i = true
      · rw [if_pos h2] at hcan
        have hc1f : ∀ i, c1 i = false := fun i => congrFun hcan i
        rw [(hconst_iff c1).mpr fun i => by rw [hc1f i, hc1f ⟨0, hm⟩],
            (hconst_iff c2).mpr fun i => by rw [h2 i, h2 ⟨0, hm⟩]]
      · rw [if_neg h2] at hcan; rw [hcan]

/-- Canonical sorted atom index `atomOf S : Fin S.card → ℕ`. -/
def atomOf (S : Finset ℕ) (k : Fin S.card) : ℕ :=
  (S.orderEmbOfFin rfl) k

lemma atomOf_mem (S : Finset ℕ) (k : Fin S.card) : atomOf S k ∈ S :=
  Finset.orderEmbOfFin_mem S rfl k

lemma atomOf_strictMono (S : Finset ℕ) : StrictMono (atomOf S) :=
  (S.orderEmbOfFin rfl).strictMono

/-- Canonical inverse lookup from `a ∈ S` to `Fin S.card`. -/
noncomputable def idxOfAtom (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) : Fin S.card :=
  ((S.orderIsoOfFin rfl).symm ⟨a, ha⟩)

lemma atomOf_idxOfAtom (S : Finset ℕ) {a : ℕ} (ha : a ∈ S) : atomOf S (idxOfAtom S a ha) = a := by
  unfold atomOf idxOfAtom
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)

lemma idxOfAtom_atomOf (S : Finset ℕ) (k : Fin S.card) : idxOfAtom S (atomOf S k) (atomOf_mem S k) = k := by
  apply (S.orderIsoOfFin rfl).injective
  apply Subtype.ext
  exact atomOf_idxOfAtom S (atomOf_mem S k)

/-- Empirical shell entropy (in nats) of a labeling `φ : A → τ` on a finite set `A`. -/
noncomputable def empEntropy {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) : ℝ :=
  if A.card = 0 then 0
  else finEntropy (fun t : τ => ((Finset.univ.filter (fun a : A => φ a = t)).card : ℝ) / (A.card : ℝ))

/-- Near-equal-sum (unit-interval) condition for `m` subsets of `S` represented by `f : Fin m ↪ (Fin S.card → Bool)`. -/
def NearUnitSums (M : AtomModel) (S : Finset ℕ) {m : ℕ} (f : Fin m ↪ (Fin S.card → Bool)) : Prop :=
  ∀ i j : Fin m,
    |(∑ k : Fin S.card, if f i k then M.weight (atomOf S k) else 0) -
     (∑ k : Fin S.card, if f j k then M.weight (atomOf S k) else 0)| ≤ 1

/-- Bad pivot-entropy event at integer bin `b` (`J = Nat.sqrt b + 2`, `U = M.atomSet J`)
for families of `2 ≤ m ≤ Mmax` subsets of `S ⊆ U`. -/
def BadPivotEvent (M : AtomModel) (Mmax : ℕ) (δ : ℝ) (b : ℕ) (S : Finset ℕ) : Prop :=
  let J := Nat.sqrt b + 2
  S.card ≤ 2 * J ^ 2 ∧
  ∃ (m : ℕ) (hm2 : 2 ≤ m) (_hmM : m ≤ Mmax) (f : Fin m ↪ (Fin S.card → Bool)),
    NearUnitSums M S f ∧
    let P := pivots (Finset.univ.image f)
    let Pnat := P.image (atomOf S)
    ∑ j ∈ Finset.range J,
      ((((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) *
        empEntropy ((S \ Pnat) ∩ M.shellAtoms j)
          (fun a => diffColOf (by omega : 1 ≤ m)
            (fun i => f i (idxOfAtom S a.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1)))) <
      (∑ k ∈ P, ((Nat.floor (Real.log (M.weight (atomOf S k))) : ℕ) : ℝ)) - δ * (b : ℝ)

/-- Helper: `log(20 * x) ≤ 4 * x^(1/4)` for all `x ≥ 1`. -/
private lemma log_20_mul_le (x : ℝ) (hx : 1 ≤ x) : Real.log (20 * x) ≤ 16 * x ^ ((1 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (20 * x) = 4 * Real.log ((20 * x) ^ ((1 : ℝ) / 4)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have h2 : Real.log ((20 * x) ^ ((1 : ℝ) / 4)) ≤ (20 * x) ^ ((1 : ℝ) / 4) := by
    linarith [Real.add_one_le_exp (Real.log ((20 * x) ^ ((1 : ℝ) / 4))),
              Real.exp_log (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 20 * x) ((1 : ℝ) / 4))]
  have h20 : (20 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
    have h4 : (20 : ℝ) ≤ (4 : ℝ) ^ (4 : ℕ) := by norm_num
    have hpow := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  rw [h1, Real.mul_rpow (by norm_num) hx_pos.le]
  rw [Real.mul_rpow (by norm_num) hx_pos.le] at h2
  nlinarith [Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4)]

/-- **Empirical Pivot-Deletion Exponential-Tail Theorem**:
For every `AtomModel` `M`, maximum row count `Mmax ≥ 2`, and slack `δ > 0`, there exist constants
`C_piv > 0, c_piv > 0` such that for all `b ≥ 1`, with `J = Nat.sqrt b + 2` and `U = M.atomSet J`,
`∑_{S ∈ U.powerset, BadPivotEvent M Mmax δ b S} bernoulliWeight M.prob U S ≤ C_piv * exp(-c_piv * b)`. -/
private lemma pivot_entropy_single_cert (M : AtomModel) {Mmax : ℕ} {δ : ℝ}
    (b : ℕ) (_hb : 1 ≤ b)
    (m r : ℕ) (hm2 : 2 ≤ m) (hmM : m ≤ Mmax) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (rowIdx : Fin r ↪ Fin m)
    (pivMat : Fin m → Fin r → Bool)
    (pivFloors : Fin r → Fin ((Nat.sqrt b + 2) ^ 2 + 1))
    (hist : Fin (Nat.sqrt b + 2) → (Fin m → Fin 3) → Fin (2 * (Nat.sqrt b + 2) ^ 2 + 1))
    (hdet : Matrix.det (fun a t => (if pivMat (rowIdx a) t then (1 : ℤ) else 0) -
      (if pivMat ⟨0, by omega⟩ t then 1 else 0) : Matrix (Fin r) (Fin r) ℤ) ≠ 0)
    (hHlt : (∑ j : Fin (Nat.sqrt b + 2),
      let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
      (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) <
      (∑ t : Fin r, ((pivFloors t).1 : ℝ)) - δ * (b : ℝ)) :
    let J := Nat.sqrt b + 2
    let U := M.atomSet J
    let K_od : ℝ := M.C_od0 * (2 * (Nat.factorial Mmax : ℝ) + 2) + 1
    ∑ S ∈ U.powerset.filter (fun S =>
        ∃ (f : Fin m ↪ (Fin S.card → Bool)) (p : Fin r ↪ Fin S.card),
          NearUnitSums M S f ∧
          Finset.univ.image p = pivots (Finset.univ.image f) ∧
          (∀ i t, f i (p t) = pivMat i t) ∧
          (∀ t, Nat.floor (Real.log (M.weight (atomOf S (p t)))) = (pivFloors t).1) ∧
          (∀ (j : Fin J) (τ : Fin m → Fin 3),
            let Pnat := (Finset.univ.image p).image (atomOf S)
            (((S \ Pnat) ∩ M.shellAtoms j.1).filter (fun a =>
              ∃ ha : a ∈ S, diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a ha)) = τ)).card =
              (hist j τ).1)),
      bernoulliWeight M.prob U S ≤
      K_od ^ Mmax * Real.exp (-δ * (b : ℝ)) := by
  intro J U K_od
  have hKod_ge1 : 1 ≤ K_od := by
    have : 0 ≤ M.C_od0 * (2 * (Nat.factorial Mmax : ℝ) + 2) := by positivity [M.C_od0_pos]
    dsimp only [K_od]; linarith
  let A : Matrix (Fin r) (Fin r) ℤ :=
    fun a t => (if pivMat (rowIdx a) t then (1 : ℤ) else 0) - (if pivMat ⟨0, by omega⟩ t then 1 else 0)
  have hdetA : A.det ≠ 0 := hdet
  by_cases hdummy : True
  ·
    set E_cert := U.powerset.filter (fun S =>
      ∃ (f : Fin m ↪ (Fin S.card → Bool)) (p : Fin r ↪ Fin S.card),
        NearUnitSums M S f ∧
        Finset.univ.image p = pivots (Finset.univ.image f) ∧
        (∀ i t, f i (p t) = pivMat i t) ∧
        (∀ t, Nat.floor (Real.log (M.weight (atomOf S (p t)))) = (pivFloors t).1) ∧
        (∀ (j : Fin J) (τ : Fin m → Fin 3),
          let Pnat := (Finset.univ.image p).image (atomOf S)
          (((S \ Pnat) ∩ M.shellAtoms j.1).filter (fun a =>
            ∃ ha : a ∈ S, diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a ha)) = τ)).card =
            (hist j τ).1))
    -- For any `S_rem ∈ U.powerset` and `φ_rem : S_rem → (Fin m → Fin 3)`, define the deterministic
    -- interval center `centerOf S_rem φ_rem t` and admissible pivot set `AdmissPivots S_rem φ_rem t`!
    let centerOf : ∀ (S_rem : Finset ℕ), (S_rem → (Fin m → Fin 3)) → Fin r → ℝ :=
      fun S_rem φ_rem t =>
        let R : Fin r → ℝ := fun a =>
          ∑ x : S_rem, (fin3ToInt (φ_rem x (rowIdx a)) : ℝ) * M.weight x.1;
        -((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * R a
    let validRem : ∀ (S_rem : Finset ℕ), Finset (S_rem → (Fin m → Fin 3)) :=
      fun S_rem => Finset.univ.filter fun φ_rem =>
        ∀ (j : Fin J) (τ : Fin m → Fin 3),
          (Finset.univ.filter (fun x : S_rem => x.1 ∈ M.shellAtoms j.1 ∧ φ_rem x = τ)).card = (hist j τ).1
    let admissPiv : ∀ (S_rem : Finset ℕ), (S_rem → (Fin m → Fin 3)) → Fin r → Finset ℕ :=
      fun S_rem φ_rem t =>
        U.filter fun q =>
          ((pivFloors t).1 : ℝ) ≤ Real.log (M.weight q) ∧
          Real.log (M.weight q) < ((pivFloors t).1 : ℝ) + 1 ∧
          centerOf S_rem φ_rem t - (Nat.factorial r : ℝ) ≤ M.weight q ∧
          M.weight q ≤ centerOf S_rem φ_rem t + (Nat.factorial r : ℝ)
    -- Step A: Every `S ∈ E_cert` has a witness `(S_rem, φ_rem, q)` with `S = S_rem ∪ image q`, `Disjoint S_rem (image q)`!
    -- Even better: for each `S ∈ E_cert`, pick a canonical witness `(S_rem, φ_rem, q)` via `Classical.choose`,
    -- and note that `S` is uniquely recovered as `S_rem ∪ Finset.univ.image q`, so the map
    -- `S ↦ ⟨S_rem, φ_rem, q⟩` is INJECTIVE on `E_cert`!!
    let WType := Σ (S_rem : U.powerset), Σ (φ_rem : validRem S_rem.1), (Fin r → U)
    have hex_wit : ∀ S ∈ E_cert,
        ∃ (S_rem : U.powerset) (φ_rem : validRem S_rem.1) (q : Fin r → U),
          S = S_rem.1 ∪ Finset.univ.image (fun t => (q t).1) ∧
          Disjoint S_rem.1 (Finset.univ.image (fun t => (q t).1)) ∧
          (∀ t, (q t).1 ∈ admissPiv S_rem.1 φ_rem.1 t) ∧
          Function.Injective (fun t => (q t).1) := by
      intro S hS
      have ⟨hSU_mem, f, p, hnear, hp_img, hpiv_eq, hfl_eq, hhist_eq⟩ := Finset.mem_filter.mp hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hSU_mem
      let Pnat := (Finset.univ.image p).image (atomOf S)
      let S_rem := S \ Pnat
      have hPnat_sub : Pnat ⊆ S := by
        intro a ha; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; exact atomOf_mem S k
      have hSrem_sub : S_rem ⊆ U := Finset.sdiff_subset.trans hSU
      let φ_rem : S_rem → (Fin m → Fin 3) := fun x =>
        diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S x.1 (Finset.mem_sdiff.mp x.2).1))
      have hφ_valid : φ_rem ∈ validRem S_rem := by
        simp only [validRem, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j τ
        have hEq := hhist_eq j τ
        dsimp only at hEq
        rw [← hEq]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have ⟨hsh, hφ⟩ := (Finset.mem_filter.mp hx).2
          have hxS : x.1 ∈ S := (Finset.mem_sdiff.mp x.2).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨x.2, hsh⟩, ⟨hxS, hφ⟩⟩
        · intro x1 _ x2 _ h; exact Subtype.ext h
        · intro a ha
          have ⟨ha_int, haS, hφa⟩ := Finset.mem_filter.mp ha
          have ⟨ha_rem, ha_sh⟩ := Finset.mem_inter.mp ha_int
          exact ⟨⟨a, ha_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_sh, hφa⟩, rfl⟩
      let q : Fin r → U := fun t => ⟨atomOf S (p t), hSU (atomOf_mem S (p t))⟩
      have hq_inj : Function.Injective (fun t => (q t).1) :=
        fun t1 t2 h => p.injective ((atomOf_strictMono S).injective h)
      have hPnat_eq : Pnat = Finset.univ.image (fun t => (q t).1) := by
        ext a; simp [Pnat, q]
      have hSunion : S = S_rem ∪ Finset.univ.image (fun t => (q t).1) := by
        rw [← hPnat_eq, Finset.sdiff_union_of_subset hPnat_sub]
      have hSdisj : Disjoint S_rem (Finset.univ.image (fun t => (q t).1)) := by
        rw [← hPnat_eq]; exact Finset.sdiff_disjoint
      -- Verify `q t ∈ admissPiv S_rem φ_rem t` via `Matrix.adjugate_mul`!
      have hq_admiss : ∀ t : Fin r, (q t).1 ∈ admissPiv S_rem φ_rem t := by
        intro t
        simp only [admissPiv, Finset.mem_filter]
        refine ⟨(q t).2, ?_, ?_, ?_⟩
        · have hlog_nn : 0 ≤ Real.log (M.weight (q t).1) :=
            (M.log_weight_pos_of_mem_atomSet (q t).2).le
          rw [← hfl_eq t]; exact Nat.floor_le hlog_nn
        · rw [← hfl_eq t]; exact Nat.lt_floor_add_one _
        · -- Solve `A * w_piv = diffVec - R` directly (same 15 lines as in `exists_invertible_pivot_minor`!)
          let AR : Matrix (Fin r) (Fin r) ℝ := A.map (Int.castRingHom ℝ)
          let wVec : Fin r → ℝ := fun s => M.weight (atomOf S (p s))
          let R : Fin r → ℝ := fun a =>
            ∑ x : S_rem, (fin3ToInt (φ_rem x (rowIdx a)) : ℝ) * M.weight x.1
          let diffVec : Fin r → ℝ := fun a =>
            (∑ k : Fin S.card, if f (rowIdx a) k then M.weight (atomOf S k) else 0) -
            (∑ k : Fin S.card, if f ⟨0, by omega⟩ k then M.weight (atomOf S k) else 0)
          have hR_eq : ∀ a : Fin r, R a =
              ∑ k ∈ Finset.univ \ pivots (Finset.univ.image f),
                (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                  M.weight (atomOf S k)) := by
            intro a
            dsimp only [R]
            refine Finset.sum_bij (fun x _ => idxOfAtom S x.1 (Finset.mem_sdiff.mp x.2).1) ?_ ?_ ?_ ?_
            · intro x _
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hk => ?_⟩
              have hnotP : x.1 ∉ Pnat := (Finset.mem_sdiff.mp x.2).2
              apply hnotP
              rw [← atomOf_idxOfAtom S (Finset.mem_sdiff.mp x.2).1]
              exact Finset.mem_image.mpr ⟨idxOfAtom S x.1 (Finset.mem_sdiff.mp x.2).1, hp_img.symm ▸ hk, rfl⟩
            · intro x1 _ x2 _ h
              apply Subtype.ext
              rw [← atomOf_idxOfAtom S (Finset.mem_sdiff.mp x1.2).1,
                  ← atomOf_idxOfAtom S (Finset.mem_sdiff.mp x2.2).1, h]
            · intro k hk
              have hnotpiv : k ∉ pivots (Finset.univ.image f) := (Finset.mem_sdiff.mp hk).2
              have hmem_rem : atomOf S k ∈ S_rem := by
                refine Finset.mem_sdiff.mpr ⟨atomOf_mem S k, fun hmemP => ?_⟩
                obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hmemP
                have hkk' : k' = k := (atomOf_strictMono S).injective heq
                subst hkk'; exact hnotpiv (hp_img ▸ hk')
              exact ⟨⟨atomOf S k, hmem_rem⟩, Finset.mem_univ _, idxOfAtom_atomOf S k⟩
            · intro x _
              rw [atomOf_idxOfAtom S (Finset.mem_sdiff.mp x.2).1]
              dsimp only [φ_rem]
              rw [fin3ToInt_diffColOf]
          have hsplit_a : ∀ a : Fin r, AR.mulVec wVec a = diffVec a - R a := by
            intro a
            rw [hR_eq a]
            have hdiff_rew : diffVec a = ∑ k : Fin S.card,
                (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                  M.weight (atomOf S k)) := by
              dsimp only [diffVec]; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            rw [hdiff_rew]
            have hpart : ∑ k : Fin S.card,
                (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                  M.weight (atomOf S k)) =
                (∑ k ∈ pivots (Finset.univ.image f),
                  (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                    M.weight (atomOf S k))) +
                (∑ k ∈ Finset.univ \ pivots (Finset.univ.image f),
                  (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                    M.weight (atomOf S k))) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            have hpiv_sum : (∑ k ∈ pivots (Finset.univ.image f),
                (((if f (rowIdx a) k then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ k then 1 else 0)) *
                  M.weight (atomOf S k))) = AR.mulVec wVec a := by
              rw [← hp_img, Finset.sum_image (fun x _ y _ h => p.injective h)]
              simp only [Matrix.mulVec, dotProduct, wVec]
              refine Finset.sum_congr rfl fun s _ => ?_
              change (((if f (rowIdx a) (p s) then (1 : ℝ) else 0) - (if f ⟨0, by omega⟩ (p s) then 1 else 0)) *
                  M.weight (atomOf S (p s))) = ((A a s : ℤ) : ℝ) * M.weight (atomOf S (p s))
              dsimp only [A]
              rw [hpiv_eq (rowIdx a) s, hpiv_eq ⟨0, by omega⟩ s]
              split_ifs <;> norm_num
            linarith
          have hdetR_ne : (A.det : ℝ) ≠ 0 := by exact_mod_cast hdetA
          have hdet_ge1 : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast Int.one_le_abs hdetA
          have hmul_adj : (A.det : ℝ) * wVec t =
              ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * (diffVec a - R a) := by
            have h1 := congrFun (congrArg (fun M' : Matrix (Fin r) (Fin r) ℝ => M'.mulVec wVec) (Matrix.adjugate_mul AR)) t
            rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
            have hdet_eq : AR.det = (A.det : ℝ) := by
              simpa [AR] using (RingHom.map_det (Int.castRingHom ℝ) A).symm
            have hadj_eq : AR.adjugate = A.adjugate.map (Int.castRingHom ℝ) := by
              simpa [AR] using (RingHom.map_adjugate (Int.castRingHom ℝ) A).symm
            rw [hdet_eq, hadj_eq] at h1
            have h1' : ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * (AR.mulVec wVec a) = (A.det : ℝ) * wVec t := by
              simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h1
            rw [← h1']
            exact Finset.sum_congr rfl fun a _ => by rw [hsplit_a a]
          have hsolve : M.weight (q t).1 - centerOf S_rem φ_rem t =
              ((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a := by
            have h2 : (A.det : ℝ) * (wVec t - centerOf S_rem φ_rem t) =
                ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a := by
              dsimp only [centerOf]
              have hsum_sub : ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * (diffVec a - R a) =
                  (∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a) -
                  (∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * R a) := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
              rw [hsum_sub] at hmul_adj
              have hcancel : (A.det : ℝ) * ((A.det : ℝ)⁻¹) = 1 := mul_inv_cancel₀ hdetR_ne
              calc (A.det : ℝ) * (wVec t - (-((A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * R a))
                  = (A.det : ℝ) * wVec t + ((A.det : ℝ) * (A.det : ℝ)⁻¹) * ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * R a := by ring
                _ = ∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a := by rw [hcancel, one_mul, hmul_adj]; ring
            change wVec t - centerOf S_rem φ_rem t = _
            rw [← h2, inv_mul_cancel_left₀ hdetR_ne]
          have habs_le : |M.weight (q t).1 - centerOf S_rem φ_rem t| ≤ (Nat.factorial r : ℝ) := by
            rw [hsolve, abs_mul, abs_inv]
            have hA_bd : ∀ i j : Fin r, |(A i j : ℝ)| ≤ 1 := fun i j => by
              dsimp only [A]; split_ifs <;> norm_num
            have hinv_le1 : |(A.det : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdet_ge1
            have hsum_bd : |∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a| ≤ (Nat.factorial r : ℝ) := by
              cases r with
              | zero => omega
              | succ r' =>
                calc |∑ a : Fin (r' + 1), ((A.adjugate t a : ℤ) : ℝ) * diffVec a|
                    ≤ ∑ a : Fin (r' + 1), |((A.adjugate t a : ℤ) : ℝ) * diffVec a| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _a : Fin (r' + 1), (Nat.factorial r' : ℝ) := by
                      refine Finset.sum_le_sum fun a _ => ?_
                      rw [abs_mul]
                      have hna := hnear (rowIdx a) ⟨0, by omega⟩
                      have hadj := abs_adjugate_le_factorial A hA_bd t a
                      calc |((A.adjugate t a : ℤ) : ℝ)| * |diffVec a|
                          ≤ (Nat.factorial r' : ℝ) * 1 :=
                            mul_le_mul (by simpa using hadj) hna (abs_nonneg _) (by positivity)
                        _ = (Nat.factorial r' : ℝ) := mul_one _
                  _ = (Nat.factorial (r' + 1) : ℝ) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
                      push_cast; ring
            calc |(A.det : ℝ)|⁻¹ * |∑ a : Fin r, ((A.adjugate t a : ℤ) : ℝ) * diffVec a|
                ≤ 1 * (Nat.factorial r : ℝ) := mul_le_mul hinv_le1 hsum_bd (abs_nonneg _) zero_le_one
              _ = (Nat.factorial r : ℝ) := one_mul _
          exact ⟨by linarith [(abs_le.mp habs_le).1], by linarith [(abs_le.mp habs_le).2]⟩
      exact ⟨⟨S_rem, Finset.mem_powerset.mpr hSrem_sub⟩, ⟨φ_rem, hφ_valid⟩, q, hSunion, hSdisj, hq_admiss, hq_inj⟩
    -- Step B: Bound `∑_{S ∈ E_cert} bernoulliWeight(S)` by summing over `(S_rem, φ_rem, q)`!
    let GoodTuples : Finset (Σ (S_rem : U.powerset), Σ (φ_rem : validRem S_rem.1), Fin r → U) :=
      Finset.univ.filter fun ⟨S_rem, φ_rem, q⟩ => ∀ t : Fin r, (q t).1 ∈ admissPiv S_rem.1 φ_rem.1 t
    let weightOfTuple : (Σ (S_rem : U.powerset), Σ (φ_rem : validRem S_rem.1), Fin r → U) → ℝ :=
      fun ⟨S_rem, _, q⟩ => bernoulliWeight M.prob U S_rem.1 * ∏ t : Fin r, (M.prob (q t).1 / (1 - M.prob (q t).1))
    have hE_le_tuples : ∑ S ∈ E_cert, bernoulliWeight M.prob U S ≤
        ∑ w ∈ GoodTuples, weightOfTuple w := by
      -- Map each `S ∈ E_cert` injectively into `GoodTuples` via `hex_wit`!
      let witFn : E_cert → (Σ (S_rem : U.powerset), Σ (φ_rem : validRem S_rem.1), Fin r → U) :=
        fun x =>
          let h := hex_wit x.1 x.2
          ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
      have hwit_mem : ∀ x : E_cert, witFn x ∈ GoodTuples := by
        intro x
        have h := (hex_wit x.1 x.2).choose_spec.choose_spec.choose_spec
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.1⟩
      have hwit_inj : Function.Injective witFn := by
        intro x1 x2 heq
        have h1 := (hex_wit x1.1 x1.2).choose_spec.choose_spec.choose_spec.1
        have h2 := (hex_wit x2.1 x2.2).choose_spec.choose_spec.choose_spec.1
        let recS : (Σ (S_rem : U.powerset), Σ (φ_rem : validRem S_rem.1), Fin r → U) → Finset ℕ :=
          fun ⟨S_rem, _, q⟩ => S_rem.1 ∪ Finset.univ.image (fun t => (q t).1)
        apply Subtype.ext
        calc x1.1 = recS (witFn x1) := h1
          _ = recS (witFn x2) := congrArg recS heq
          _ = x2.1 := h2.symm
      have hwit_wt : ∀ x : E_cert, bernoulliWeight M.prob U x.1 = weightOfTuple (witFn x) := by
        intro x
        have h := (hex_wit x.1 x.2).choose_spec.choose_spec.choose_spec
        rcases h with ⟨hSunion, hSdisj, _, hq_inj⟩
        have hPU : Finset.univ.image (fun t => ((witFn x).2.2 t).1) ⊆ U := by
          intro a ha; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha; exact ((witFn x).2.2 t).2
        conv_lhs => rw [hSunion]
        change bernoulliWeight M.prob U ((witFn x).1.1 ∪ Finset.univ.image (fun t => ((witFn x).2.2 t).1)) = _
        rw [bernoulliWeight_union_disjoint M.prob_lt_one hPU hSdisj]
        unfold weightOfTuple
        congr 1
        exact Finset.prod_image fun t1 _ t2 _ heq => hq_inj heq
      have hsub_gt : Finset.univ.image witFn ⊆ GoodTuples := by
        intro w hw; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact hwit_mem x
      calc ∑ S ∈ E_cert, bernoulliWeight M.prob U S
          = ∑ x : E_cert, bernoulliWeight M.prob U x.1 := (Finset.sum_attach E_cert _).symm
        _ = ∑ x : E_cert, weightOfTuple (witFn x) := Finset.sum_congr rfl fun x _ => hwit_wt x
        _ = ∑ w ∈ Finset.univ.image witFn, weightOfTuple w :=
            (Finset.sum_image fun x1 _ x2 _ h => hwit_inj h).symm
        _ ≤ ∑ w ∈ GoodTuples, weightOfTuple w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_gt fun ⟨S_rem, _, q⟩ _ _ =>
              mul_nonneg (bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S_rem.1)
                (Finset.prod_nonneg fun t _ => div_nonneg (M.prob_nonneg _) (sub_pos.mpr (M.prob_lt_one _)).le)
    -- Step C: Evaluate `∑ w ∈ GoodTuples, weightOfTuple w` by factoring `q` and counting `validRem`!
    have hgt_bound : ∑ w ∈ GoodTuples, weightOfTuple w ≤ K_od ^ Mmax * Real.exp (-δ * (b : ℝ)) := by
      have hfactor : ∑ w ∈ GoodTuples, weightOfTuple w =
          ∑ S_rem : U.powerset, bernoulliWeight M.prob U S_rem.1 *
            ∑ φ_rem : validRem S_rem.1,
              ∏ t : Fin r, ∑ u : U,
                if u.1 ∈ admissPiv S_rem.1 φ_rem.1 t then M.prob u.1 / (1 - M.prob u.1) else 0 := by
        unfold GoodTuples weightOfTuple
        rw [Finset.sum_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun S_rem _ => ?_
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ_rem _ => ?_
        dsimp only
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hall : ∀ t : Fin r, (q t).1 ∈ admissPiv S_rem.1 φ_rem.1 t
        · rw [if_pos hall]
          congr 1
          exact (Finset.prod_congr rfl fun t _ => if_pos (hall t)).symm
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨t0, ht0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0), mul_zero]
      rw [hfactor]
      have hinner : ∀ (S_rem : U.powerset) (φ_rem : validRem S_rem.1),
          (∏ t : Fin r, ∑ u : U,
            if u.1 ∈ admissPiv S_rem.1 φ_rem.1 t then M.prob u.1 / (1 - M.prob u.1) else 0) ≤
          K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))) := by
        intro S_rem φ_rem
        have hterm : ∀ t : Fin r,
            (∑ u : U, if u.1 ∈ admissPiv S_rem.1 φ_rem.1 t then M.prob u.1 / (1 - M.prob u.1) else 0) ≤
            K_od * Real.exp (-((pivFloors t).1 : ℝ)) := by
          intro t
          have hWpos : (0 : ℝ) < 2 * (Nat.factorial r : ℝ) := by positivity [Nat.factorial_pos r]
          have hrew : (∑ u : U, if u.1 ∈ admissPiv S_rem.1 φ_rem.1 t then M.prob u.1 / (1 - M.prob u.1) else 0) =
              ∑ n ∈ U, if ((pivFloors t).1 : ℝ) ≤ Real.log (M.weight n) ∧
                  Real.log (M.weight n) < ((pivFloors t).1 : ℝ) + 1 ∧
                  centerOf S_rem.1 φ_rem.1 t - (Nat.factorial r : ℝ) ≤ M.weight n ∧
                  M.weight n ≤ (centerOf S_rem.1 φ_rem.1 t - (Nat.factorial r : ℝ)) + 2 * (Nat.factorial r : ℝ)
                then M.prob n / (1 - M.prob n) else 0 := by
            rw [← Finset.sum_attach U]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hu : u.1 ∈ U := u.2
            simp only [admissPiv, Finset.mem_filter, hu, true_and]
            have hadd : (centerOf S_rem.1 φ_rem.1 t - (Nat.factorial r : ℝ)) + 2 * (Nat.factorial r : ℝ) =
                centerOf S_rem.1 φ_rem.1 t + (Nat.factorial r : ℝ) := by ring
            rw [hadd]
          rw [hrew]
          have hfl := M.floor_interval_odds_le J (pivFloors t).1
            (centerOf S_rem.1 φ_rem.1 t - (Nat.factorial r : ℝ)) (2 * (Nat.factorial r : ℝ)) hWpos
          have hrfac : (Nat.factorial r : ℝ) ≤ (Nat.factorial Mmax : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hK : M.C_od0 * (2 * (Nat.factorial r : ℝ) + 1) ≤ K_od := by
            dsimp only [K_od]; nlinarith [M.C_od0_pos]
          exact hfl.trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
        calc ∏ t : Fin r, _
            ≤ ∏ t : Fin r, (K_od * Real.exp (-((pivFloors t).1 : ℝ))) :=
              Finset.prod_le_prod (fun t _ => Finset.sum_nonneg fun u _ => by
                split_ifs <;> [exact div_nonneg (M.prob_nonneg _) (sub_pos.mpr (M.prob_lt_one _)).le; exact le_rfl])
                (fun t _ => hterm t)
          _ = K_od ^ r * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← Real.exp_sum, Finset.sum_neg_distrib]
          _ ≤ K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKod_ge1 (by omega)) (Real.exp_pos _).le
      -- Bound `(validRem S_rem.1).card` by `exp(∑ j, nj * H_j)` via shell decomposition + `card_assignments_le_exp_entropy`!
      have hcard_rem : ∀ S_rem : U.powerset,
          ((validRem S_rem.1).card : ℝ) ≤
            Real.exp (∑ j : Fin J,
              let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
              (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) := by
        intro S_rem
        by_cases hmatch : ∀ j : Fin J, (S_rem.1 ∩ M.shellAtoms j.1).card = ∑ τ : Fin m → Fin 3, (hist j τ).1
        · -- Biject `validRem S_rem.1` into `Π j : Fin J, ValidShell j`!
          let shSet : Fin J → Finset ℕ := fun j => S_rem.1 ∩ M.shellAtoms j.1
          let validSh : ∀ j : Fin J, Finset (shSet j → (Fin m → Fin 3)) := fun j =>
            Finset.univ.filter fun ψ =>
              ∀ τ : Fin m → Fin 3, (Finset.univ.filter (fun x : shSet j => ψ x = τ)).card = (hist j τ).1
          let splitMap : validRem S_rem.1 → (∀ j : Fin J, validSh j) := fun φ j =>
            ⟨fun x => φ.1 ⟨x.1, (Finset.mem_inter.mp x.2).1⟩, by
              have hφ := (Finset.mem_filter.mp φ.2).2 j
              simp only [validSh, Finset.mem_filter, Finset.mem_univ, true_and]
              intro τ
              rw [← hφ τ]
              refine Finset.card_bij (fun x _ => ⟨x.1, (Finset.mem_inter.mp x.2).1⟩) ?_ ?_ ?_
              · intro x hx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp x.2).2, (Finset.mem_filter.mp hx).2⟩
              · intro x1 _ x2 _ heq; exact Subtype.ext (congrArg (Subtype.val : S_rem.1 → ℕ) heq)
              · intro x hx
                have ⟨hsh, hτ⟩ := (Finset.mem_filter.mp hx).2
                exact ⟨⟨x.1, Finset.mem_inter.mpr ⟨x.2, hsh⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩⟩
          have hsplit_inj : Function.Injective splitMap := by
            intro φ1 φ2 heq
            apply Subtype.ext; funext x
            have hxU : x.1 ∈ U := Finset.mem_powerset.mp S_rem.2 x.2
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxU
            have hfj := congrFun (congrArg Subtype.val (congrFun heq ⟨j, Finset.mem_range.mp hj⟩))
              ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hxj⟩⟩
            exact hfj
          have hcard_le : (validRem S_rem.1).card ≤ ∏ j : Fin J, (validSh j).card := by
            have h1 := Fintype.card_le_of_injective splitMap hsplit_inj
            simpa [Fintype.card_pi] using h1
          calc ((validRem S_rem.1).card : ℝ)
              ≤ ∏ j : Fin J, ((validSh j).card : ℝ) := by exact_mod_cast hcard_le
            _ ≤ ∏ j : Fin J, Real.exp (let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
                  (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) := by
                refine Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
                have hce := card_assignments_le_exp_entropy (shSet j) (fun τ => (hist j τ).1) (hmatch j).symm
                rw [hmatch j] at hce
                by_cases hnj0 : (∑ τ : Fin m → Fin 3, (hist j τ).1) = 0
                · simp only [hnj0, Nat.cast_zero, zero_mul, ↓reduceIte, Real.exp_zero] at hce ⊢
                  exact hce
                · simp only [hnj0, ↓reduceIte]; exact hce
            _ = Real.exp (∑ j : Fin J, let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
                  (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) :=
                (Real.exp_sum _ _).symm
        · -- If shell sizes don't match `hist`, `validRem S_rem.1` is empty!
          have hempty : validRem S_rem.1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro φ hφ
            apply hmatch; intro j
            have hφj := (Finset.mem_filter.mp hφ).2 j
            have hsum_fib : (S_rem.1 ∩ M.shellAtoms j.1).card =
                ∑ τ : Fin m → Fin 3, (Finset.univ.filter (fun x : S_rem.1 => x.1 ∈ M.shellAtoms j.1 ∧ φ x = τ)).card := by
              have hcard_sh : (S_rem.1 ∩ M.shellAtoms j.1).card =
                  (Finset.univ.filter (fun x : S_rem.1 => x.1 ∈ M.shellAtoms j.1)).card :=
                Finset.card_bij (fun a ha => ⟨a, (Finset.mem_inter.mp ha).1⟩)
                  (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp ha).2⟩)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun x hx => ⟨x.1, Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
              rw [hcard_sh, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun τ _ => ?_
              congr 1; ext x; simp
            rw [hsum_fib]; exact Finset.sum_congr rfl fun τ _ => hφj τ
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact (Real.exp_pos _).le
      -- Put `hinner`, `hcard_rem`, `hHlt`, and `sum_bernoulliWeight_eq_one` together!
      calc ∑ S_rem : U.powerset, bernoulliWeight M.prob U S_rem.1 *
              ∑ φ_rem : validRem S_rem.1,
                ∏ t : Fin r, ∑ u : U, (if u.1 ∈ admissPiv S_rem.1 φ_rem.1 t then M.prob u.1 / (1 - M.prob u.1) else 0)
          ≤ ∑ S_rem : U.powerset, bernoulliWeight M.prob U S_rem.1 *
              ∑ _φ_rem : validRem S_rem.1, K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))) := by
            refine Finset.sum_le_sum fun S_rem _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun φ_rem _ => hinner S_rem φ_rem)
              (bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S_rem.1)
        _ = ∑ S_rem : U.powerset, bernoulliWeight M.prob U S_rem.1 *
              (((validRem S_rem.1).card : ℝ) * (K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))))) := by
            refine Finset.sum_congr rfl fun S_rem _ => ?_
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S_rem : U.powerset, bernoulliWeight M.prob U S_rem.1 * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
            have hKpow_nn : 0 ≤ K_od ^ Mmax := pow_nonneg (by linarith) _
            have hKexp_nn : 0 ≤ K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ))) :=
              mul_nonneg hKpow_nn (Real.exp_pos _).le
            refine Finset.sum_le_sum fun S_rem _ => mul_le_mul_of_nonneg_left ?_
              (bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S_rem.1)
            have hstep1 := mul_le_mul_of_nonneg_right (hcard_rem S_rem) hKexp_nn
            have hstep2 : Real.exp (∑ j : Fin J, let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
                (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) *
                (K_od ^ Mmax * Real.exp (-(∑ t : Fin r, ((pivFloors t).1 : ℝ)))) ≤
                K_od ^ Mmax * Real.exp (-δ * (b : ℝ)) := by
              rw [mul_left_comm, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hKpow_nn
            exact hstep1.trans hstep2
        _ = (∑ S_rem ∈ U.powerset, bernoulliWeight M.prob U S_rem) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
            rw [← Finset.sum_mul, Finset.sum_coe_sort U.powerset (fun S_rem => bernoulliWeight M.prob U S_rem)]
        _ = K_od ^ Mmax * Real.exp (-δ * (b : ℝ)) := by rw [sum_bernoulliWeight_eq_one, one_mul]
    exact hE_le_tuples.trans hgt_bound
  · exact absurd trivial hdummy

set_option maxHeartbeats 400000 in
theorem pivot_entropy_exp_tail (M : AtomModel) {Mmax : ℕ} (hMmax : 2 ≤ Mmax) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_piv > 0, ∃ c_piv > 0, ∀ b : ℕ, 1 ≤ b →
      let J := Nat.sqrt b + 2
      let U := M.atomSet J
      ∑ S ∈ U.powerset.filter (BadPivotEvent M Mmax δ b), bernoulliWeight M.prob U S ≤
        C_piv * Real.exp (-c_piv * (b : ℝ)) := by
  set K_od : ℝ := M.C_od0 * (2 * (Nat.factorial Mmax : ℝ) + 2) + 1
  have hKod_ge1 : 1 ≤ K_od := by
    have : 0 ≤ M.C_od0 * (2 * (Nat.factorial Mmax : ℝ) + 2) := by positivity [M.C_od0_pos]
    dsimp only [K_od]; linarith
  have hsingle_cert := fun b hb m r hm2 hmM hr1 hrm rowIdx pivMat pivFloors hist hdet hHlt =>
    pivot_entropy_single_cert M (Mmax := Mmax) (δ := δ) b hb m r hm2 hmM hr1 hrm rowIdx pivMat pivFloors hist hdet hHlt
  -- Union bound over all certificates for bin `b`:
  -- Total prefactor `≤ Mmax^2 * Mmax^Mmax * 2^(Mmax^2) * K_od^Mmax * (20 b)^(Mmax + 3 * 3^Mmax * √b)`!
  set C_const : ℝ := (Mmax : ℝ) ^ 2 * (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * K_od ^ Mmax + 1
  have hCconst_pos : 0 < C_const := by positivity
  set K_exp : ℝ := 16 * ((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) + Real.log C_const + 1
  have hKexp_pos : 0 < K_exp := by
    have : 0 ≤ Real.log C_const := Real.log_nonneg (by dsimp only [C_const]; linarith [show (0 : ℝ) ≤ (Mmax : ℝ) ^ 2 * (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * K_od ^ Mmax by positivity])
    dsimp only [K_exp]; positivity
  set B0 : ℕ := Nat.ceil ((2 * K_exp / δ) ^ 4) + 100
  set c_piv : ℝ := δ / 2
  have hcpiv_pos : 0 < c_piv := by positivity
  refine ⟨Real.exp (c_piv * (B0 : ℝ)) + 1, by positivity, c_piv, hcpiv_pos, fun b hb => ?_⟩
  intro J U
  by_cases hsmall : b < B0
  · have hle1 : ∑ S ∈ U.powerset.filter (BadPivotEvent M Mmax δ b), bernoulliWeight M.prob U S ≤ 1 := by
      calc _ ≤ ∑ S ∈ U.powerset, bernoulliWeight M.prob U S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S _ _ => bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ = 1 := sum_bernoulliWeight_eq_one M.prob U
    have hexp_ge1 : 1 ≤ (Real.exp (c_piv * (B0 : ℝ)) + 1) * Real.exp (-c_piv * (b : ℝ)) := by
      have h1 : 1 ≤ Real.exp (c_piv * (B0 : ℝ)) * Real.exp (-c_piv * (b : ℝ)) := by
        rw [← Real.exp_add]
        have hbB : (b : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast hsmall.le
        exact Real.one_le_exp (by nlinarith)
      nlinarith [Real.exp_pos (-c_piv * (b : ℝ))]
    exact hle1.trans hexp_ge1
  · have hbig : B0 ≤ b := not_lt.mp hsmall
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    -- Cover `U.powerset.filter (BadPivotEvent M Mmax δ b)` by the finite union over `m ∈ Icc 2 Mmax`, `r ∈ Icc 1 m`,
    -- and valid certificates `(rowIdx, pivMat, pivFloors, hist)`!
    let CertFor (m r : ℕ) :=
      (Fin r ↪ Fin m) × (Fin m → Fin r → Bool) × (Fin r → Fin (J ^ 2 + 1)) ×
        (Fin J → (Fin m → Fin 3) → Fin (2 * J ^ 2 + 1))
    let isValidCert (m r : ℕ) (hm2 : 2 ≤ m) (c : CertFor m r) : Prop :=
      let (rowIdx, pivMat, pivFloors, hist) := c
      let A : Matrix (Fin r) (Fin r) ℤ :=
        fun a t => (if pivMat (rowIdx a) t then 1 else 0) - (if pivMat ⟨0, by omega⟩ t then 1 else 0)
      A.det ≠ 0 ∧
      (∑ j : Fin J,
        let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
        (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) <
        (∑ t : Fin r, ((pivFloors t).1 : ℝ)) - δ * (b : ℝ)
    let eventOfCert (m r : ℕ) (hm2 : 2 ≤ m) (c : CertFor m r) : Finset (Finset ℕ) :=
      let (rowIdx, pivMat, pivFloors, hist) := c
      U.powerset.filter fun S =>
        ∃ (f : Fin m ↪ (Fin S.card → Bool)) (p : Fin r ↪ Fin S.card),
          NearUnitSums M S f ∧
          Finset.univ.image p = pivots (Finset.univ.image f) ∧
          (∀ i t, f i (p t) = pivMat i t) ∧
          (∀ t, Nat.floor (Real.log (M.weight (atomOf S (p t)))) = (pivFloors t).1) ∧
          (∀ (j : Fin J) (τ : Fin m → Fin 3),
            let Pnat := (Finset.univ.image p).image (atomOf S)
            (((S \ Pnat) ∩ M.shellAtoms j.1).filter (fun a =>
              ∃ ha : a ∈ S, diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a ha)) = τ)).card =
              (hist j τ).1)
    -- Every `S` in `BadPivotEvent` belongs to `eventOfCert m r hm2 c` for some `2 ≤ m ≤ Mmax`, `1 ≤ r ≤ m`, valid `c`!
    have hcover : ∀ S ∈ U.powerset.filter (BadPivotEvent M Mmax δ b),
        ∃ (m : ℕ) (hm2 : 2 ≤ m) (hmM : m ≤ Mmax) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) (c : CertFor m r),
          isValidCert m r hm2 c ∧ S ∈ eventOfCert m r hm2 c := by
      intro S hS
      have ⟨hSU_mem, hScard, m, hm2, hmM, f, hnear, hHlt_S⟩ := Finset.mem_filter.mp hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hSU_mem
      let Y := Finset.univ.image f
      let P := pivots Y
      let r := P.card
      have hYcard : Y.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hr1 : 1 ≤ r := by
        have hr_eq : r = boolAffineRank Y := pivots_card_eq_rank Y
        rw [hr_eq]
        by_contra h0
        have hr0 : boolAffineRank Y = 0 := by omega
        have hle := card_le_two_pow_boolAffineRank Y
        rw [hr0, pow_zero, hYcard] at hle; omega
      have hrm : r ≤ m := by
        have hr_eq : r = boolAffineRank Y := pivots_card_eq_rank Y
        have hle := boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega : 0 < Y.card))
        omega
      let p : Fin r ↪ Fin S.card := (P.orderEmbOfFin rfl).toEmbedding
      have hp_img : Finset.univ.image p = P := by
        ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, p, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨t, rfl⟩; exact Finset.orderEmbOfFin_mem P rfl t
        · intro hk; exact ⟨(P.orderIsoOfFin rfl).symm ⟨k, hk⟩,
            congrArg Subtype.val ((P.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)⟩
      obtain ⟨rowIdx, hdet, _⟩ := exists_invertible_pivot_minor (by omega : 1 ≤ m) f p hp_img
      let pivMat : Fin m → Fin r → Bool := fun i t => f i (p t)
      let pivFloors : Fin r → Fin (J ^ 2 + 1) := fun t =>
        ⟨Nat.floor (Real.log (M.weight (atomOf S (p t)))), by
          have hle : Real.log (M.weight (atomOf S (p t))) ≤ (J : ℝ) ^ 2 :=
            M.log_weight_le_sq_of_mem_atomSet (hSU (atomOf_mem S (p t)))
          have hfl : Nat.floor (Real.log (M.weight (atomOf S (p t)))) ≤ J ^ 2 :=
            Nat.floor_le_of_le (by exact_mod_cast hle)
          omega⟩
      let Pnat := P.image (atomOf S)
      let hist : Fin J → (Fin m → Fin 3) → Fin (2 * J ^ 2 + 1) := fun j τ =>
        ⟨(((S \ Pnat) ∩ M.shellAtoms j.1).filter (fun a =>
          ∃ ha : a ∈ S, diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a ha)) = τ)).card, by
          have h1 : (((S \ Pnat) ∩ M.shellAtoms j.1).filter (fun a =>
              ∃ ha : a ∈ S, diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a ha)) = τ)).card ≤
              ((S \ Pnat) ∩ M.shellAtoms j.1).card :=
            Finset.card_filter_le _ _
          have h2 : ((S \ Pnat) ∩ M.shellAtoms j.1).card ≤ S.card :=
            Finset.card_le_card (Finset.inter_subset_left.trans Finset.sdiff_subset)
          dsimp only [J] at *; omega⟩
      refine ⟨m, hm2, hmM, r, hr1, hrm, (rowIdx, pivMat, pivFloors, hist), ⟨hdet, ?_⟩, ?_⟩
      · -- Match the entropy sum and floor sum with `hHlt_S`!
        have hfl_sum : ∑ t : Fin r, ((pivFloors t).1 : ℝ) =
            ∑ k ∈ P, ((Nat.floor (Real.log (M.weight (atomOf S k))) : ℕ) : ℝ) := by
          rw [← hp_img, Finset.sum_image (fun x _ y _ h => p.injective h)]
        have hH_sum : (∑ j : Fin J,
            let nj := ∑ τ : Fin m → Fin 3, (hist j τ).1
            (nj : ℝ) * (if nj = 0 then 0 else finEntropy (fun τ => ((hist j τ).1 : ℝ) / (nj : ℝ)))) =
            ∑ j ∈ Finset.range J,
              ((((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) *
                empEntropy ((S \ Pnat) ∩ M.shellAtoms j)
                  (fun a => diffColOf (by omega : 1 ≤ m)
                    (fun i => f i (idxOfAtom S a.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1)))) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j =>
            (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) *
              empEntropy ((S \ Pnat) ∩ M.shellAtoms j)
                (fun a => diffColOf (by omega : 1 ≤ m)
                  (fun i => f i (idxOfAtom S a.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1)))) J]
          refine Finset.sum_congr rfl fun j _ => ?_
          let A_j := (S \ Pnat) ∩ M.shellAtoms j.1
          let φ_j : A_j → (Fin m → Fin 3) := fun a =>
            diffColOf (by omega : 1 ≤ m) (fun i => f i (idxOfAtom S a.1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1))
          have hcnt : ∀ τ : Fin m → Fin 3,
              (hist j τ).1 = (Finset.univ.filter (fun a : A_j => φ_j a = τ)).card := by
            intro τ
            dsimp only [hist]
            refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
            · intro a ha
              have ⟨haA, haS, hdiff⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
            · intro a1 _ a2 _ h; exact congrArg Subtype.val h
            · intro a ha
              exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1,
                (Finset.mem_filter.mp ha).2⟩, rfl⟩
          have hnj : (∑ τ : Fin m → Fin 3, (hist j τ).1) = A_j.card := by
            simp_rw [hcnt]
            have hfib := Finset.card_eq_sum_card_fiberwise (f := φ_j) (s := Finset.univ) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)
            simpa using hfib.symm
          change ((∑ τ : Fin m → Fin 3, (hist j τ).1 : ℕ) : ℝ) *
              (if (∑ τ : Fin m → Fin 3, (hist j τ).1) = 0 then 0 else
                finEntropy (fun τ => ((hist j τ).1 : ℝ) / ((∑ τ : Fin m → Fin 3, (hist j τ).1 : ℕ) : ℝ))) =
              (A_j.card : ℝ) * empEntropy A_j φ_j
          unfold empEntropy
          rw [hnj]
          simp only [hcnt]
        rw [hfl_sum, hH_sum]; exact hHlt_S
      · refine Finset.mem_filter.mpr ⟨hSU_mem, f, p, hnear, hp_img, fun _ _ => rfl, fun _ => rfl, fun j τ => ?_⟩
        simp only [hist, Pnat, hp_img]
    -- Apply union bound over `m ∈ Icc 2 Mmax`, `r ∈ Icc 1 m`, and `c ∈ univ.filter (isValidCert m r)`!
    have hsum_mr : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hmM : m ≤ Mmax) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m),
        ∑ c ∈ Finset.univ.filter (isValidCert m r hm2),
          ∑ S ∈ eventOfCert m r hm2 c, bernoulliWeight M.prob U S ≤
        ((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) *
          (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
      intro m hm2 hmM r hr1 hrm
      have hcard_cert : ((Finset.univ.filter (isValidCert m r hm2)).card : ℝ) ≤
          (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) := by
        have h1 : (Finset.univ.filter (isValidCert m r hm2)).card ≤ Fintype.card (CertFor m r) :=
          Finset.card_filter_le _ _
        have hemb : Fintype.card (Fin r ↪ Fin m) ≤ m ^ r := by
          have hinj : Function.Injective (fun e : Fin r ↪ Fin m => (e : Fin r → Fin m)) := DFunLike.coe_injective
          simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj
        have hcard_prod : Fintype.card (CertFor m r) =
            Fintype.card (Fin r ↪ Fin m) * 2 ^ (m * r) * (J ^ 2 + 1) ^ r * (2 * J ^ 2 + 1) ^ (J * 3 ^ m) := by
          dsimp only [CertFor]
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          rw [← pow_mul, mul_comm r m, ← pow_mul, mul_comm (3 ^ m) J]
          ring
        have hm_pow : m ^ r ≤ Mmax ^ Mmax :=
          (Nat.pow_le_pow_left hmM r).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h2_pow : 2 ^ (m * r) ≤ 2 ^ (Mmax ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_le_mul hmM (by omega))
        have hJ1 : (J ^ 2 + 1) ^ r ≤ (2 * J ^ 2 + 1) ^ Mmax :=
          (Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hJ2 : (2 * J ^ 2 + 1) ^ (J * 3 ^ m) ≤ (2 * J ^ 2 + 1) ^ (J * 3 ^ Mmax) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left J (Nat.pow_le_pow_right (by omega) hmM))
        have htot : Fintype.card (CertFor m r) ≤
            Mmax ^ Mmax * 2 ^ (Mmax ^ 2) * (2 * J ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) := by
          rw [hcard_prod, pow_add]
          have h12 : Fintype.card (Fin r ↪ Fin m) * 2 ^ (m * r) ≤ Mmax ^ Mmax * 2 ^ (Mmax ^ 2) :=
            Nat.mul_le_mul (hemb.trans hm_pow) h2_pow
          have h34 : (J ^ 2 + 1) ^ r * (2 * J ^ 2 + 1) ^ (J * 3 ^ m) ≤
              (2 * J ^ 2 + 1) ^ Mmax * (2 * J ^ 2 + 1) ^ (J * 3 ^ Mmax) :=
            Nat.mul_le_mul hJ1 hJ2
          have := Nat.mul_le_mul h12 h34
          linarith
        exact_mod_cast h1.trans htot
      calc ∑ c ∈ Finset.univ.filter (isValidCert m r hm2), ∑ S ∈ eventOfCert m r hm2 c, bernoulliWeight M.prob U S
          ≤ ∑ _c ∈ Finset.univ.filter (isValidCert m r hm2), (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rcases c with ⟨rowIdx, pivMat, pivFloors, hist⟩
            have ⟨hdet, hHlt⟩ := (Finset.mem_filter.mp hc).2
            exact hsingle_cert b hb m r hm2 hmM hr1 hrm rowIdx pivMat pivFloors hist hdet hHlt
        _ = ((Finset.univ.filter (isValidCert m r hm2)).card : ℝ) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_cert (by positivity)
    -- Total union bound over all `m ∈ Icc 2 Mmax` and `r ∈ Icc 1 m`:
    let allEv : Finset (Finset ℕ) :=
      (Finset.Icc 2 Mmax).attach.biUnion fun m =>
        (Finset.Icc 1 m.1).attach.biUnion fun r =>
          (Finset.univ.filter (isValidCert m.1 r.1 (Finset.mem_Icc.mp m.2).1)).biUnion
            (eventOfCert m.1 r.1 (Finset.mem_Icc.mp m.2).1)
    have hsub_all : U.powerset.filter (BadPivotEvent M Mmax δ b) ⊆ allEv := by
      intro S hS
      obtain ⟨m, hm2, hmM, r, hr1, hrm, c, hvc, hSc⟩ := hcover S hS
      refine Finset.mem_biUnion.mpr ⟨⟨m, Finset.mem_Icc.mpr ⟨hm2, hmM⟩⟩, Finset.mem_attach _ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨⟨r, Finset.mem_Icc.mpr ⟨hr1, hrm⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvc⟩, hSc⟩
    have hbw_nn : ∀ S ∈ allEv, 0 ≤ bernoulliWeight M.prob U S := fun S _ =>
      bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
    have htot_sum : ∑ S ∈ U.powerset.filter (BadPivotEvent M Mmax δ b), bernoulliWeight M.prob U S ≤
        C_const * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) * Real.exp (-δ * (b : ℝ)) := by
      calc ∑ S ∈ U.powerset.filter (BadPivotEvent M Mmax δ b), bernoulliWeight M.prob U S
          ≤ ∑ S ∈ allEv, bernoulliWeight M.prob U S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun S hS _ => hbw_nn S hS
        _ ≤ ∑ m ∈ (Finset.Icc 2 Mmax).attach, ∑ r ∈ (Finset.Icc 1 m.1).attach,
              ∑ c ∈ Finset.univ.filter (isValidCert m.1 r.1 (Finset.mem_Icc.mp m.2).1),
                ∑ S ∈ eventOfCert m.1 r.1 (Finset.mem_Icc.mp m.2).1 c, bernoulliWeight M.prob U S := by
            refine (sum_biUnion_le_of_nonneg fun S => bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S).trans ?_
            refine Finset.sum_le_sum fun m _ => ?_
            refine (sum_biUnion_le_of_nonneg fun S => bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S).trans ?_
            refine Finset.sum_le_sum fun r _ => ?_
            exact sum_biUnion_le_of_nonneg fun S => bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ ≤ ∑ m ∈ (Finset.Icc 2 Mmax).attach, ∑ _r ∈ (Finset.Icc 1 m.1).attach,
              ((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) *
                (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ => ?_
            exact hsum_mr m.1 (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2
              r.1 (Finset.mem_Icc.mp r.2).1 (Finset.mem_Icc.mp r.2).2
        _ ≤ (Mmax : ℝ) * ((Mmax : ℝ) * (((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) *
              (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))))) := by
            have hterm_nn : 0 ≤ ((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) *
                (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))) := by positivity
            have hinner_m : ∀ m ∈ (Finset.Icc 2 Mmax).attach,
                (∑ _r ∈ (Finset.Icc 1 m.1).attach,
                  ((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) *
                    (K_od ^ Mmax * Real.exp (-δ * (b : ℝ)))) ≤
                (Mmax : ℝ) * (((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) *
                  (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ)))) := by
              intro m _
              rw [Finset.sum_const, Finset.card_attach, Nat.card_Icc, nsmul_eq_mul]
              have hle : ((m.1 + 1 - 1 : ℕ) : ℝ) ≤ (Mmax : ℝ) := by
                have := (Finset.mem_Icc.mp m.2).2; exact_mod_cast (by omega : m.1 + 1 - 1 ≤ Mmax)
              exact mul_le_mul_of_nonneg_right hle hterm_nn
            refine (Finset.sum_le_sum hinner_m).trans ?_
            rw [Finset.sum_const, Finset.card_attach, Nat.card_Icc, nsmul_eq_mul]
            have hle : ((Mmax + 1 - 2 : ℕ) : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast (by omega : Mmax + 1 - 2 ≤ Mmax)
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ C_const * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) * Real.exp (-δ * (b : ℝ)) := by
            have hC : (Mmax : ℝ) ^ 2 * (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * K_od ^ Mmax ≤ C_const := by
              dsimp only [C_const]; linarith
            have hfac : 0 ≤ (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) * Real.exp (-δ * (b : ℝ)) := by positivity
            have heq : (Mmax : ℝ) * ((Mmax : ℝ) * (((Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) *
                (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax)) * (K_od ^ Mmax * Real.exp (-δ * (b : ℝ))))) =
                ((Mmax : ℝ) ^ 2 * (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * K_od ^ Mmax) *
                ((2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) * Real.exp (-δ * (b : ℝ))) := by ring
            rw [heq, mul_assoc C_const]; exact mul_le_mul_of_nonneg_right hC hfac
    -- Final asymptotic comparison: `C_const * (2 J^2 + 1)^(Mmax + J * 3^Mmax) * exp(-δ b) ≤ exp(-c_piv * b)`!
    have hJ_le : (J : ℝ) ≤ 3 * Real.sqrt (b : ℝ) := by
      have h1 : (Nat.sqrt b : ℝ) ≤ Real.sqrt (b : ℝ) := by
        rw [Real.le_sqrt (by positivity) hb_pos.le, sq]; exact_mod_cast Nat.sqrt_le b
      have h2 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by rw [Real.le_sqrt (by norm_num) hb_pos.le]; norm_num; exact hb
      dsimp only [J]; push_cast; linarith
    have h2J2 : 2 * (J : ℝ) ^ 2 + 1 ≤ 20 * (b : ℝ) := by
      have hsq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
      nlinarith
    have hlog_bd : Real.log (2 * (J : ℝ) ^ 2 + 1) ≤ 16 * (b : ℝ) ^ ((1 : ℝ) / 4) :=
      (Real.log_le_log (by positivity) h2J2).trans (log_20_mul_le (b : ℝ) hb1)
    have hpow_exp : C_const * (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) * Real.exp (-δ * (b : ℝ)) =
        Real.exp (Real.log C_const + ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1) - δ * (b : ℝ)) := by
      have h2 : (2 * (J : ℝ) ^ 2 + 1) ^ (Mmax + J * 3 ^ Mmax) =
          Real.exp (((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      conv_lhs => rw [← Real.exp_log hCconst_pos, h2]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hpow_exp] at htot_sum
    have hb14_ge : 2 * K_exp / δ ≤ (b : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (2 * K_exp / δ) ^ 4 ≤ (b : ℝ) := by
        have hceil : (2 * K_exp / δ) ^ 4 ≤ (Nat.ceil ((2 * K_exp / δ) ^ 4) : ℝ) := Nat.le_ceil _
        have hB0 : (Nat.ceil ((2 * K_exp / δ) ^ 4) : ℝ) ≤ (B0 : ℝ) := by dsimp only [B0]; push_cast; linarith
        have hbb : (B0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbig
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hL : ((2 * K_exp / δ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 2 * K_exp / δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hL] at hpow
    have hK_b34 : K_exp * (b : ℝ) ^ ((3 : ℝ) / 4) ≤ (δ / 2) * (b : ℝ) := by
      have hmul : 2 * K_exp ≤ δ * (b : ℝ) ^ ((1 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left hb14_ge hδ.le
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have hb_split : (b : ℝ) ^ ((1 : ℝ) / 4) * (b : ℝ) ^ ((3 : ℝ) / 4) = (b : ℝ) := by
        rw [← Real.rpow_add hb_pos]; norm_num
      have hnn : 0 ≤ (b : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hb_pos.le _
      nlinarith
    have hlog_main : Real.log C_const + ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1) ≤
        K_exp * (b : ℝ) ^ ((3 : ℝ) / 4) := by
      have hb34_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hb1 (by norm_num)
      have hb12_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hb1 (by norm_num)
      have hsqrt_eq : Real.sqrt (b : ℝ) = (b : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (b : ℝ)
      have hcoef : ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) ≤ ((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) * (b : ℝ) ^ ((1 : ℝ) / 2) := by
        push_cast
        rw [hsqrt_eq] at hJ_le
        have h1 : (Mmax : ℝ) ≤ (Mmax : ℝ) * (b : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
        have h2 : (J : ℝ) * (3 : ℝ) ^ Mmax ≤ 3 * (3 : ℝ) ^ Mmax * (b : ℝ) ^ ((1 : ℝ) / 2) := by
          have : 0 ≤ (3 : ℝ) ^ Mmax := by positivity
          nlinarith
        linarith
      have hprod_b : (b : ℝ) ^ ((1 : ℝ) / 2) * (b : ℝ) ^ ((1 : ℝ) / 4) = (b : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hb_pos]; norm_num
      have hprod_le : ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1) ≤
          16 * ((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) * (b : ℝ) ^ ((3 : ℝ) / 4) := by
        have hlog_nn : 0 ≤ Real.log (2 * (J : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
        calc ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1)
            ≤ (((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) * (b : ℝ) ^ ((1 : ℝ) / 2)) * (16 * (b : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul hcoef hlog_bd hlog_nn (by positivity)
          _ = 16 * ((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) * ((b : ℝ) ^ ((1 : ℝ) / 2) * (b : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = 16 * ((Mmax : ℝ) + 3 * (3 : ℝ) ^ Mmax) * (b : ℝ) ^ ((3 : ℝ) / 4) := by rw [hprod_b]
      have hlogC_nn : 0 ≤ Real.log C_const :=
        Real.log_nonneg (by dsimp only [C_const]; linarith [show (0 : ℝ) ≤ (Mmax : ℝ) ^ 2 * (Mmax : ℝ) ^ Mmax * (2 : ℝ) ^ (Mmax ^ 2) * K_od ^ Mmax by positivity])
      have hlogC_le : Real.log C_const ≤ Real.log C_const * (b : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
      dsimp only [K_exp]; nlinarith
    have hexp_final : Real.log C_const + ((Mmax + J * 3 ^ Mmax : ℕ) : ℝ) * Real.log (2 * (J : ℝ) ^ 2 + 1) - δ * (b : ℝ) ≤
        -c_piv * (b : ℝ) := by
      have hc : c_piv = δ / 2 := rfl; rw [hc]; linarith
    calc _ ≤ Real.exp (-c_piv * (b : ℝ)) := htot_sum.trans (Real.exp_le_exp.mpr hexp_final)
      _ ≤ (Real.exp (c_piv * (B0 : ℝ)) + 1) * Real.exp (-c_piv * (b : ℝ)) := by
          nlinarith [Real.exp_pos (c_piv * (B0 : ℝ)), Real.exp_pos (-c_piv * (b : ℝ))]

end EqualSumsRandomSets
