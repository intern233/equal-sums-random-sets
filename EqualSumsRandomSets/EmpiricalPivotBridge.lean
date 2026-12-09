import EqualSumsRandomSets.EmpiricalPivotCore
import EqualSumsRandomSets.PrefixTreeBounds

/-!
# Bridge from Empirical Pivot Concentration to Prefix-Tree Local Slack and Concentration Tail

Connects `EmpiricalPivotCore` (Bernoulli shell concentration + pivot-deletion entropy tail)
with `PrefixTreeBounds` (unconditional 15-projection depth-6 prefix-tree budget) to prove:
1. Bernoulli marginalization (`sum_bernoulliWeight_inter`).
2. Empirical entropy pushforward and bounds (`empEntropy_eq_of_fiber_iff`,
   `empEntropy_const_zero`, `empEntropy_le_log_card`).
3. Non-pivot clean-shell affine forms (`nonpivot_shell_affine`, `nonpivot_shell_form_spec`).
4. `PrefixTree` scale-cutoff restriction (`restrictTree`, `restrictTree_spec`).
5. `local_slack_of_good_bin` and `local_slack_of_good_bin_inter`: on any good bin `b ≥ B_loc`,
   every valid near-unit-sum subtree with `splitScale ∈ [b, b + 1)` satisfies the `epsSlack`
   depth-6 local budget.
6. `goodBin_exp_tail` and `allGoodBins_exp_tail`.
7. `unitIntervalConcentration` and `model_concentration_exp_tail`: universal exponential tail
   `ℙ(Δ(S) > e^t (1 + B)^(193/500)) ≤ C_Δ e^{-c_Δ t}` for every `AtomModel`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators Classical
open Finset

/-! ## 1. Bernoulli Marginalization and Empirical Entropy Helpers -/

/-- Marginalization of `bernoulliWeight`: for `U₀ ⊆ U`, summing `bernoulliWeight q U S` over
all `S ⊆ U` whose intersection `S ∩ U₀` satisfies a predicate `P` equals the `bernoulliWeight q U₀`
sum over `S₀ ⊆ U₀` satisfying `P`. -/
lemma sum_bernoulliWeight_inter (q : ℕ → ℝ) {U₀ U : Finset ℕ} (hsub : U₀ ⊆ U)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    ∑ S ∈ U.powerset.filter (fun S => P (S ∩ U₀)), bernoulliWeight q U S =
      ∑ S₀ ∈ U₀.powerset.filter P, bernoulliWeight q U₀ S₀ := by
  let U₁ := U \ U₀
  have hdisj : Disjoint U₀ U₁ := Finset.disjoint_sdiff
  have hunion : U₀ ∪ U₁ = U := Finset.union_sdiff_of_subset hsub
  have hfactor : ∀ S₀ ∈ U₀.powerset, ∀ S₁ ∈ U₁.powerset,
      bernoulliWeight q U (S₀ ∪ S₁) = bernoulliWeight q U₀ S₀ * bernoulliWeight q U₁ S₁ := by
    intro S₀ hS₀ S₁ hS₁
    have hS₀sub : S₀ ⊆ U₀ := Finset.mem_powerset.mp hS₀
    have hS₁sub : S₁ ⊆ U₁ := Finset.mem_powerset.mp hS₁
    unfold bernoulliWeight
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 : n ∉ S₁ := fun h => Finset.disjoint_left.mp hdisj hn (hS₁sub h)
      simp [Finset.mem_union, hn1]
    · refine Finset.prod_congr rfl fun n hn => ?_
      have hn0 : n ∉ S₀ := fun h => Finset.disjoint_right.mp hdisj hn (hS₀sub h)
      simp [Finset.mem_union, hn0]
  have hbij : ∑ S ∈ U.powerset.filter (fun S => P (S ∩ U₀)), bernoulliWeight q U S =
      ∑ x ∈ (U₀.powerset.filter P) ×ˢ U₁.powerset, bernoulliWeight q U (x.1 ∪ x.2) := by
    refine Finset.sum_bij (fun S _ => (S ∩ U₀, S ∩ U₁)) ?_ ?_ ?_ ?_
    · intro S hS
      have ⟨_, hP⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hP⟩,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have h2 : S₂ ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      have e0 : S₁ ∩ U₀ = S₂ ∩ U₀ := congrArg Prod.fst heq
      have e1 : S₁ ∩ U₁ = S₂ ∩ U₁ := congrArg Prod.snd heq
      calc S₁ = S₁ ∩ U := (Finset.inter_eq_left.mpr h1).symm
        _ = (S₁ ∩ U₀) ∪ (S₁ ∩ U₁) := by rw [← hunion, Finset.inter_union_distrib_left]
        _ = (S₂ ∩ U₀) ∪ (S₂ ∩ U₁) := by rw [e0, e1]
        _ = S₂ ∩ U := by rw [← Finset.inter_union_distrib_left, hunion]
        _ = S₂ := Finset.inter_eq_left.mpr h2
    · intro ⟨S₀, S₁⟩ hx
      have ⟨hS₀f, hS₁p⟩ := Finset.mem_product.mp hx
      have ⟨hS₀p, hP⟩ := Finset.mem_filter.mp hS₀f
      have hS₀sub : S₀ ⊆ U₀ := Finset.mem_powerset.mp hS₀p
      have hS₁sub : S₁ ⊆ U₁ := Finset.mem_powerset.mp hS₁p
      have hinter0 : (S₀ ∪ S₁) ∩ U₀ = S₀ := by
        ext n; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hn0⟩
          · exact h
          · exact absurd hn0 (Finset.disjoint_right.mp hdisj (hS₁sub h))
        · intro hn; exact ⟨Or.inl hn, hS₀sub hn⟩
      have hinter1 : (S₀ ∪ S₁) ∩ U₁ = S₁ := by
        ext n; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hn1⟩
          · exact absurd hn1 (Finset.disjoint_left.mp hdisj (hS₀sub h))
          · exact h
        · intro hn; exact ⟨Or.inr hn, hS₁sub hn⟩
      refine ⟨S₀ ∪ S₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [hinter0]⟩, ?_⟩
      · rw [← hunion]; exact Finset.union_subset_union hS₀sub hS₁sub
      · exact Prod.ext hinter0 hinter1
    · intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      congr 1
      calc S = S ∩ U := (Finset.inter_eq_left.mpr hSU).symm
        _ = (S ∩ U₀) ∪ (S ∩ U₁) := by rw [← hunion, Finset.inter_union_distrib_left]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₀ hS₀ => ?_
  have hS₀p : S₀ ∈ U₀.powerset := (Finset.mem_filter.mp hS₀).1
  calc ∑ S₁ ∈ U₁.powerset, bernoulliWeight q U (S₀ ∪ S₁)
      = ∑ S₁ ∈ U₁.powerset, bernoulliWeight q U₀ S₀ * bernoulliWeight q U₁ S₁ :=
        Finset.sum_congr rfl fun S₁ hS₁ => hfactor S₀ hS₀p S₁ hS₁
    _ = bernoulliWeight q U₀ S₀ * ∑ S₁ ∈ U₁.powerset, bernoulliWeight q U₁ S₁ :=
        (Finset.mul_sum _ _ _).symm
    _ = bernoulliWeight q U₀ S₀ := by rw [sum_bernoulliWeight_eq_one, mul_one]

/-- `empEntropy A φ ≥ 0` for any finite set `A` and function `φ : A → τ`. -/
lemma empEntropy_nonneg {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) : 0 ≤ empEntropy A φ := by
  unfold empEntropy
  split_ifs with h0
  · exact le_rfl
  · exact finEntropy_nonneg (fun t => by positivity) (by
      have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      have hsum : (∑ t : τ, (Finset.univ.filter fun a : A => φ a = t).card) = A.card := by
        simpa using hfib.symm
      rw [hsum, div_self hpos.ne'])

/-- `empEntropy A φ = 0` when `φ` is constant on `A`. -/
lemma empEntropy_const_zero {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) (c : τ) (hconst : ∀ a : A, φ a = c) :
    empEntropy A φ = 0 := by
  unfold empEntropy
  split_ifs with h0
  · rfl
  · unfold finEntropy
    refine Finset.sum_eq_zero fun t _ => ?_
    dsimp only
    by_cases htc : t = c
    · subst htc
      have hall : (Finset.univ.filter fun a : A => φ a = t) = Finset.univ := by
        ext a; simp [hconst a]
      rw [hall, Finset.card_univ, Fintype.card_coe]
      have hpos : (A.card : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [div_self hpos]; simp [shannonTerm]
    · have hemp : (Finset.univ.filter fun a : A => φ a = t) = ∅ := by
        ext a; simp [hconst a, Ne.symm htc]
      rw [hemp, Finset.card_empty]; simp [shannonTerm]

/-- `empEntropy A φ ≤ Real.log (Fintype.card τ)` whenever `τ` is nonempty. -/
lemma empEntropy_le_log_card {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) (hne : Nonempty τ) :
    empEntropy A φ ≤ Real.log (Fintype.card τ : ℝ) := by
  unfold empEntropy
  split_ifs with h0
  · have h1 : (1 : ℝ) ≤ (Fintype.card τ : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hne
    exact Real.log_nonneg h1
  · have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hsum : ∑ t : τ, ((Finset.univ.filter fun a : A => φ a = t).card : ℝ) / (A.card : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      have hs : (∑ t : τ, (Finset.univ.filter fun a : A => φ a = t).card) = A.card := by
        simpa using hfib.symm
      rw [hs, div_self hpos.ne']
    exact finEntropy_le_log_card (fun t => by positivity) hsum

/-- Empirical distribution `empLaw A φ` on a finite set `A`. -/
noncomputable def empLaw {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) : τ → ℝ :=
  fun t => ((Finset.univ.filter fun a : A => φ a = t).card : ℝ) / (A.card : ℝ)

lemma empLaw_nonneg {α τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Finset α) (φ : A → τ) (t : τ) : 0 ≤ empLaw A φ t := by
  unfold empLaw; positivity

lemma empLaw_sum_eq_one {α τ : Type*} [Fintype τ] [DecidableEq τ]
    {A : Finset α} (hA : A.Nonempty) (φ : A → τ) : ∑ t : τ, empLaw A φ t = 1 := by
  unfold empLaw
  have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hs : (∑ t : τ, (Finset.univ.filter fun a : A => φ a = t).card) = A.card := by
    simpa using hfib.symm
  rw [hs, div_self hpos.ne']

lemma pushforwardLaw_empLaw {α τ₁ τ₂ : Type*} [Fintype τ₁] [DecidableEq τ₁]
    [Fintype τ₂] [DecidableEq τ₂]
    (A : Finset α) (φ : A → τ₁) (g : τ₁ → τ₂) :
    pushforwardLaw (empLaw A φ) g = empLaw A (g ∘ φ) := by
  funext u
  unfold pushforwardLaw empLaw
  rw [← Finset.sum_filter, ← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have hfib := Finset.card_eq_sum_card_fiberwise (f := φ)
    (s := Finset.univ.filter (fun a : A => (g ∘ φ) a = u))
    (t := Finset.univ.filter (fun t : τ₁ => g t = u))
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hgt : g t = u := (Finset.mem_filter.mp ht).2
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨by simp [h, hgt], h⟩
  · exact And.right

/-- Two maps `φ₁ : A → τ₁`, `φ₂ : A → τ₂` with identical fibers have identical empirical entropy. -/
lemma empEntropy_eq_of_fiber_iff {α τ₁ τ₂ : Type*} [Fintype τ₁] [DecidableEq τ₁]
    [Fintype τ₂] [DecidableEq τ₂]
    (A : Finset α) (φ₁ : A → τ₁) (φ₂ : A → τ₂)
    (hiff : ∀ a b : A, φ₁ a = φ₁ b ↔ φ₂ a = φ₂ b) :
    empEntropy A φ₁ = empEntropy A φ₂ := by
  unfold empEntropy
  split_ifs with h0
  · rfl
  · unfold finEntropy
    have h1 : ∑ t : τ₁, shannonTerm (((Finset.univ.filter fun a : A => φ₁ a = t).card : ℝ) / (A.card : ℝ)) =
        ∑ t ∈ Finset.univ.image φ₁,
          shannonTerm (((Finset.univ.filter fun a : A => φ₁ a = t).card : ℝ) / (A.card : ℝ)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
      have hemp : (Finset.univ.filter fun a : A => φ₁ a = t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact ht (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
      rw [hemp, Finset.card_empty]; simp [shannonTerm]
    have h2 : ∑ t : τ₂, shannonTerm (((Finset.univ.filter fun a : A => φ₂ a = t).card : ℝ) / (A.card : ℝ)) =
        ∑ t ∈ Finset.univ.image φ₂,
          shannonTerm (((Finset.univ.filter fun a : A => φ₂ a = t).card : ℝ) / (A.card : ℝ)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
      have hemp : (Finset.univ.filter fun a : A => φ₂ a = t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha; exact ht (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
      rw [hemp, Finset.card_empty]; simp [shannonTerm]
    rw [h1, h2]
    refine Finset.sum_bij (fun t ht => φ₂ (Finset.mem_image.mp ht).choose) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hspec1 := (Finset.mem_image.mp ht₁).choose_spec.2
      have hspec2 := (Finset.mem_image.mp ht₂).choose_spec.2
      rw [← hspec1, ← hspec2]
      exact (hiff _ _).mpr heq
    · intro u hu
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      have hmem1 : φ₁ a ∈ Finset.univ.image φ₁ := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      refine ⟨φ₁ a, hmem1, ?_⟩
      have hspec := (Finset.mem_image.mp hmem1).choose_spec.2
      exact (hiff _ a).mp hspec
    · intro t ht
      congr 2; congr 1; congr 1
      ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      have hspec := (Finset.mem_image.mp ht).choose_spec.2
      exact ⟨fun ⟨_, h1⟩ => ⟨Finset.mem_univ a, (hiff a _).mp (h1.trans hspec.symm)⟩,
        fun ⟨_, h2⟩ => ⟨Finset.mem_univ a, ((hiff a _).mpr h2).trans hspec⟩⟩

/-- Changing the ambient `Finset` along an equality preserves `empEntropy`. -/
lemma empEntropy_set_eq {α τ : Type*} [Fintype τ] [DecidableEq τ]
    {A B : Finset α} (hAB : A = B) (φ₁ : A → τ) (φ₂ : B → τ)
    (hφ : ∀ (a : α) (hA : a ∈ A) (hB : a ∈ B), φ₁ ⟨a, hA⟩ = φ₂ ⟨a, hB⟩) :
    empEntropy A φ₁ = empEntropy B φ₂ := by
  subst hAB
  congr 1
  funext ⟨a, ha⟩
  exact hφ a ha ha

/-- `finEntropy (empLaw A φ) = empEntropy A φ` for nonempty `A`. -/
lemma finEntropy_empLaw {α τ : Type*} [Fintype τ] [DecidableEq τ]
    {A : Finset α} (hA : A.Nonempty) (φ : A → τ) :
    finEntropy (empLaw A φ) = empEntropy A φ := by
  unfold empEntropy empLaw
  rw [if_neg hA.card_pos.ne']

/-! ## 2. Scale Map and Non-Pivot Clean-Shell Affine Evaluation -/

/-- Logarithmic scale of the `k`-th atom of `S`: `log (M.weight (atomOf S k))`. -/
noncomputable def scaleOf (M : AtomModel) (S : Finset ℕ) : Fin S.card → ℝ :=
  fun k => Real.log (M.weight (atomOf S k))

lemma scaleOf_pos (M : AtomModel) {J : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (k : Fin S.card) : 0 < scaleOf M S k :=
  M.log_weight_pos_of_mem_atomSet (hSU (atomOf_mem S k))

lemma scaleOf_strictMono (M : AtomModel) {J : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J) :
    StrictMono (scaleOf M S) := by
  intro k₁ k₂ hlt
  have h1 := M.prob_pos_of_mem_atomSet (hSU (atomOf_mem S k₁))
  have h2 := M.prob_pos_of_mem_atomSet (hSU (atomOf_mem S k₂))
  have hw1 : 0 < M.weight (atomOf S k₁) := lt_trans zero_lt_one (M.weight_gt_one _ h1)
  have hwlt : M.weight (atomOf S k₁) < M.weight (atomOf S k₂) :=
    M.weight_strictMono _ _ h1 h2 (atomOf_strictMono S hlt)
  exact Real.log_lt_log hw1 hwlt

private lemma linearMap_map_vectorSpan' {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (s : Set E) :
    Submodule.map f (vectorSpan ℝ s) = vectorSpan ℝ (f '' s) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (map_sub f x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub f x y⟩

/-- **Non-Pivot Clean-Shell Affine Evaluation**:
If shell `j` contains NO pivot of `R_root`, then for every atom `a ∈ S ∩ M.shellAtoms j`,
evaluating `y ↦ y k` on `R_root` is an affine function of `projGt (scaleOf M S) ((j + 1)^2) y`. -/
lemma nonpivot_shell_affine (M : AtomModel) {J : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (R_root : Finset (Fin S.card → Bool)) (j : ℕ)
    (hdisj : Disjoint (M.shellAtoms j) ((pivots R_root).image (atomOf S)))
    {a : ℕ} (haS : a ∈ S) (haj : a ∈ M.shellAtoms j) :
    let scale := scaleOf M S
    let s_j : ℝ := ((j + 1 : ℕ) : ℝ) ^ 2
    let k : Fin S.card := idxOfAtom S a haS
    ∃ (φ : EuclideanSpace ℝ (Fin S.card) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ y ∈ R_root, φ (boolToReal (PrefixTree.projGt scale s_j y)) + c = if y k then (1 : ℝ) else 0 := by
  intro scale s_j k
  have hmono : StrictMono scale := scaleOf_strictMono M hSU
  have hak : atomOf S k = a := atomOf_idxOfAtom S haS
  have hspec_a := (M.shellAtoms_spec j a).mp haj
  have hsk_lo : (j : ℝ) ^ 2 < scale k := by dsimp only [scale, scaleOf]; rw [hak]; exact hspec_a.2.1
  have hsk_hi : scale k ≤ s_j := by dsimp only [scale, scaleOf, s_j]; rw [hak]; exact hspec_a.2.2
  let zeroLe : EuclideanSpace ℝ (Fin S.card) →ₗ[ℝ] EuclideanSpace ℝ (Fin S.card) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => if s_j < scale i then v i else 0)
      map_add' := fun u v => by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun r v => by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hzeroLe_projGe : ∀ y : Fin S.card → Bool,
      zeroLe (boolToReal (projGeIdx k y)) = boolToReal (PrefixTree.projGt scale s_j y) := by
    intro y; ext i
    simp only [zeroLe, LinearMap.coe_mk, AddHom.coe_mk, boolToReal_apply, projGeIdx, PrefixTree.projGt]
    by_cases hi : s_j < scale i
    · have hki : k ≤ i := le_of_lt (hmono.lt_iff_lt.mp (lt_of_le_of_lt hsk_hi hi))
      simp [hi, hki]
    · simp [hi]
  let Sge : Set (EuclideanSpace ℝ (Fin S.card)) := ↑((R_root.image (projGeIdx k)).image boolToReal)
  let Sgt : Set (EuclideanSpace ℝ (Fin S.card)) := ↑((R_root.image (PrefixTree.projGt scale s_j)).image boolToReal)
  let Vge : Submodule ℝ (EuclideanSpace ℝ (Fin S.card)) := vectorSpan ℝ Sge
  let Vgt : Submodule ℝ (EuclideanSpace ℝ (Fin S.card)) := vectorSpan ℝ Sgt
  have hImg : zeroLe '' Sge = Sgt := by
    ext v; simp only [Sge, Sgt, Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨PrefixTree.projGt scale s_j y, ⟨y, hy, rfl⟩, (hzeroLe_projGe y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨boolToReal (projGeIdx k y), ⟨projGeIdx k y, ⟨y, hy, rfl⟩, rfl⟩, hzeroLe_projGe y⟩
  have hmap : Submodule.map zeroLe Vge = Vgt := by
    dsimp only [Vge, Vgt]; rw [linearMap_map_vectorSpan', hImg]
  have hrGe : Module.finrank ℝ Vge = ((pivots R_root).filter (fun i : Fin S.card => k ≤ i)).card := by
    have h1 := boolAffineRank_projGtIdx_eq R_root (S.card - k.1) (Nat.sub_le _ _)
    have hsub_eq : S.card - (S.card - k.1) = k.1 := Nat.sub_sub_self (le_of_lt k.2)
    have hfn : (fun (y : Fin S.card → Bool) (i : Fin S.card) => if S.card - (S.card - k.1) ≤ i.1 then y i else false) =
        projGeIdx k := by
      funext y i; unfold projGeIdx; rw [hsub_eq]; rfl
    rw [hfn] at h1
    have hflt : (pivots R_root).filter (fun i : Fin S.card => S.card - (S.card - k.1) ≤ i.1) =
        (pivots R_root).filter (fun i : Fin S.card => k ≤ i) := by
      ext i; simp [hsub_eq]
    rw [hflt] at h1
    exact h1
  have hrGt : Module.finrank ℝ Vgt = ((pivots R_root).filter (fun i : Fin S.card => s_j < scale i)).card :=
    boolAffineRank_projGt_eq_card_pivots hmono R_root s_j
  have hflt_eq : (pivots R_root).filter (fun i : Fin S.card => k ≤ i) =
      (pivots R_root).filter (fun i : Fin S.card => s_j < scale i) := by
    ext i; simp only [Finset.mem_filter]
    refine and_congr_right fun hi_piv => ⟨fun hki => ?_, fun hsj => ?_⟩
    · by_contra hle
      push Not at hle
      have hsi_lo : (j : ℝ) ^ 2 < scale i := lt_of_lt_of_le hsk_lo (hmono.monotone hki)
      have hprob_i : 0 < M.prob (atomOf S i) := M.prob_pos_of_mem_atomSet (hSU (atomOf_mem S i))
      have hi_sh : atomOf S i ∈ M.shellAtoms j :=
        (M.shellAtoms_spec j (atomOf S i)).mpr ⟨hprob_i, hsi_lo, hle⟩
      exact Finset.disjoint_left.mp hdisj hi_sh (Finset.mem_image.mpr ⟨i, hi_piv, rfl⟩)
    · exact le_of_lt (hmono.lt_iff_lt.mp (lt_of_le_of_lt hsk_hi hsj))
  have hfin_eq : Module.finrank ℝ Vgt = Module.finrank ℝ Vge := by rw [hrGe, hrGt, hflt_eq]
  let f : Vge →ₗ[ℝ] EuclideanSpace ℝ (Fin S.card) := zeroLe.domRestrict Vge
  have hrange : LinearMap.range f = Vgt := by
    rw [← hmap]; ext v; simp [f, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hrn
  have hker0 : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hker_bot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  by_cases hRne : R_root.Nonempty
  · obtain ⟨y0, hy0⟩ := hRne
    let e : Vge ≃ₗ[ℝ] Vgt :=
      (LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker_bot)).trans (LinearEquiv.ofEq _ _ hrange)
    let coordK : EuclideanSpace ℝ (Fin S.card) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let gVgt : Vgt →ₗ[ℝ] ℝ := (coordK.comp (Submodule.subtype Vge)).comp e.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Vgt
    let projVgt : EuclideanSpace ℝ (Fin S.card) →ₗ[ℝ] Vgt := Submodule.projectionOnto Vgt W hW
    let φ : EuclideanSpace ℝ (Fin S.card) →ₗ[ℝ] ℝ := gVgt.comp projVgt
    refine ⟨φ, (if y0 k then (1 : ℝ) else 0) - φ (boolToReal (PrefixTree.projGt scale s_j y0)), fun y hy => ?_⟩
    have hdiff_ge : boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0) ∈ Vge := by
      have h1 : boolToReal (projGeIdx k y) ∈ Sge :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨projGeIdx k y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩)
      have h2 : boolToReal (projGeIdx k y0) ∈ Sge :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨projGeIdx k y0, Finset.mem_image.mpr ⟨y0, hy0, rfl⟩, rfl⟩)
      exact vsub_mem_vectorSpan ℝ h1 h2
    have hf_eq : (e ⟨boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0), hdiff_ge⟩ :
        EuclideanSpace ℝ (Fin S.card)) =
        boolToReal (PrefixTree.projGt scale s_j y) - boolToReal (PrefixTree.projGt scale s_j y0) := by
      change zeroLe (boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0)) = _
      rw [map_sub, hzeroLe_projGe, hzeroLe_projGe]
    have hdiff_gt : boolToReal (PrefixTree.projGt scale s_j y) -
        boolToReal (PrefixTree.projGt scale s_j y0) ∈ Vgt := by
      rw [← hf_eq]; exact (e ⟨_, hdiff_ge⟩).2
    have he_symm : e.symm ⟨boolToReal (PrefixTree.projGt scale s_j y) -
        boolToReal (PrefixTree.projGt scale s_j y0), hdiff_gt⟩ =
        ⟨boolToReal (projGeIdx k y) - boolToReal (projGeIdx k y0), hdiff_ge⟩ := by
      apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext hf_eq.symm
    have hφ_diff : φ (boolToReal (PrefixTree.projGt scale s_j y) -
        boolToReal (PrefixTree.projGt scale s_j y0)) =
        (if y k then (1 : ℝ) else 0) - (if y0 k then (1 : ℝ) else 0) := by
      have hproj : projVgt (boolToReal (PrefixTree.projGt scale s_j y) -
          boolToReal (PrefixTree.projGt scale s_j y0)) =
          ⟨boolToReal (PrefixTree.projGt scale s_j y) -
           boolToReal (PrefixTree.projGt scale s_j y0), hdiff_gt⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨_, hdiff_gt⟩
      change gVgt (projVgt _) = _
      rw [hproj]
      change ((e.symm ⟨boolToReal (PrefixTree.projGt scale s_j y) -
        boolToReal (PrefixTree.projGt scale s_j y0), hdiff_gt⟩).1) k = _
      rw [he_symm]
      simp [boolToReal_apply, projGeIdx]
    rw [map_sub] at hφ_diff; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hRne]
    exact ⟨0, 0, fun _ h => by simp at h⟩

/-- Concrete `boolAffineForm` on `X_j = R_root.image (projGt scale ((j+1)^2))` for each atom
in a clean shell `j`, with exact canonical restriction on every `Z ⊆ R_root`. -/
lemma nonpivot_shell_form_spec (M : AtomModel) {J : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (R_root : Finset (Fin S.card → Bool)) (j : ℕ)
    (hdisj : Disjoint (M.shellAtoms j) ((pivots R_root).image (atomOf S))) :
    let scale := scaleOf M S
    let s_j : ℝ := ((j + 1 : ℕ) : ℝ) ^ 2
    let X_j := R_root.image (PrefixTree.projGt scale s_j)
    ∃ formOf : ↥(S ∩ M.shellAtoms j) → {f // f ∈ boolAffineForms X_j},
      ∀ (Z : Finset (Fin S.card → Bool)) (hZR : Z ⊆ R_root)
        (a : ↥(S ∩ M.shellAtoms j)),
        let hsub : Z.image (PrefixTree.projGt scale s_j) ⊆ X_j := Finset.image_subset_image hZR
        let k := idxOfAtom S a.1 (Finset.mem_inter.mp a.2).1
        ∀ y ∈ Z,
          (restrictForm hsub (formOf a)).1 (PrefixTree.projGt scale s_j y) =
            if (∀ z ∈ Z, z k = true) then false else y k := by
  intro scale s_j X_j
  have hbuild : ∀ a : ↥(S ∩ M.shellAtoms j),
      let k := idxOfAtom S a.1 (Finset.mem_inter.mp a.2).1
      ∃ g : (Fin S.card → Bool) → Bool,
        IsBoolAffineForm X_j g ∧ ∀ y ∈ R_root, g (PrefixTree.projGt scale s_j y) = y k := by
    intro a k
    have ⟨haS, haj⟩ := Finset.mem_inter.mp a.2
    obtain ⟨φ, c, hφ⟩ := nonpivot_shell_affine M hSU R_root j hdisj haS haj
    have hwd : ∀ y₁ ∈ R_root, ∀ y₂ ∈ R_root,
        PrefixTree.projGt scale s_j y₁ = PrefixTree.projGt scale s_j y₂ → y₁ k = y₂ k := by
      intro y₁ hy₁ y₂ hy₂ heq
      have e1 := hφ y₁ hy₁; have e2 := hφ y₂ hy₂; rw [heq] at e1
      have e3 : (if y₁ k then (1 : ℝ) else 0) = if y₂ k then 1 else 0 := by linarith
      cases h1 : y₁ k <;> cases h2 : y₂ k <;> simp_all
    let g : (Fin S.card → Bool) → Bool := fun x =>
      if hx : ∃ y ∈ R_root, PrefixTree.projGt scale s_j y = x then hx.choose k else false
    have hagree : ∀ y ∈ R_root, g (PrefixTree.projGt scale s_j y) = y k := by
      intro y hy
      have hex : ∃ y' ∈ R_root, PrefixTree.projGt scale s_j y' = PrefixTree.projGt scale s_j y := ⟨y, hy, rfl⟩
      dsimp only [g]; rw [dif_pos hex]
      exact hwd hex.choose hex.choose_spec.1 y hy hex.choose_spec.2
    have haff : IsBoolAffineForm X_j g := by
      refine ⟨φ, c, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hagree y hy]; exact hφ y hy
    exact ⟨g, haff, hagree⟩
  refine ⟨fun a => ⟨canonForm X_j (hbuild a).choose,
      canonForm_mem_boolAffineForms (hbuild a).choose_spec.1⟩, fun Z hZR a => ?_⟩
  intro hsub k y hyZ
  have hagree := (hbuild a).choose_spec.2
  have hres : (restrictForm hsub ⟨canonForm X_j (hbuild a).choose,
      canonForm_mem_boolAffineForms (hbuild a).choose_spec.1⟩).1 =
      canonForm (Z.image (PrefixTree.projGt scale s_j)) (hbuild a).choose := by
    unfold restrictForm
    exact canonForm_of_subset hsub _
  rw [hres]
  have hyX : PrefixTree.projGt scale s_j y ∈ Z.image (PrefixTree.projGt scale s_j) :=
    Finset.mem_image.mpr ⟨y, hyZ, rfl⟩
  unfold canonForm
  rw [if_pos hyX]
  have hall_iff : (∀ x ∈ Z.image (PrefixTree.projGt scale s_j), (hbuild a).choose x = true) ↔
      (∀ z ∈ Z, z k = true) := by
    constructor
    · intro h z hz
      have := h (PrefixTree.projGt scale s_j z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      rwa [hagree z (hZR hz)] at this
    · intro h x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [hagree z (hZR hz)]; exact h z hz
  by_cases hall : ∀ z ∈ Z, z k = true
  · rw [if_pos (hall_iff.mpr hall), if_pos hall]
  · rw [if_neg (fun h => hall (hall_iff.mp h)), if_neg hall, hagree y (hZR hyZ)]

/-! ## 3. Good-Bin Definition and Local Slack Proof -/

/-- Total sum of the 126 depth-1..6 price coefficients. -/
noncomputable def totalPriceCoeff : ℝ :=
  ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool, priceCoeff k (bitsRev (vecToWord v))

lemma totalPriceCoeff_nonneg : 0 ≤ totalPriceCoeff :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _v _ => priceCoeff_nonneg k _

/-- Explicit positive tolerances and concrete bin threshold ensuring all shell/pivot/boundary
errors fit inside `gBudget * (1 / 10^6) * sub.splitScale`. -/
noncomputable def deltaShell : ℝ :=
  gBudget / (100000000 * (gBudget * (totalPriceCoeff + 1) + 4000))

noncomputable def deltaPivot : ℝ :=
  gBudget / 2000000000

noncomputable def B_loc : ℕ :=
  let E_sqrt := gBudget * 129 * (totalPriceCoeff + 1) + 250000
  Nat.ceil (((7 * E_sqrt + 2000) / (gBudget / 10000000)) ^ 2) + 100

lemma deltaShell_pos : 0 < deltaShell := by
  unfold deltaShell
  have hg := gBudget_pos; have hp := totalPriceCoeff_nonneg; positivity

lemma deltaPivot_pos : 0 < deltaPivot := by
  unfold deltaPivot; have hg := gBudget_pos; positivity

lemma deltaShell_lt_one : deltaShell < 1 := by
  unfold deltaShell
  have hg := gBudget_pos; have hp := totalPriceCoeff_nonneg
  rw [div_lt_one (by positivity)]; nlinarith

/-- A sample `S ⊆ M.atomSet (Nat.sqrt b + 2)` is good at bin `b` if shell counts concentrate
within `deltaShell * b` and `¬ BadPivotEvent M 128 deltaPivot b S`. -/
def GoodBin (M : AtomModel) (b : ℕ) (S : Finset ℕ) : Prop :=
  let J := Nat.sqrt b + 2
  (∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) ≤ deltaShell * (b : ℝ) ∧
  ¬ BadPivotEvent M 128 deltaPivot b S

lemma sum_odd_eq_sq (m : ℕ) : ∑ j ∈ Finset.range m, (2 * (j : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma card_le_two_sq_of_goodBin {M : AtomModel} {b : ℕ} (_hb : 1 ≤ b) {S : Finset ℕ}
    (hSU : S ⊆ M.atomSet (Nat.sqrt b + 2)) (hgood : GoodBin M b S) :
    S.card ≤ 2 * (Nat.sqrt b + 2) ^ 2 := by
  let J := Nat.sqrt b + 2
  have hpart : S = (Finset.range J).biUnion (fun j => S ∩ M.shellAtoms j) := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    constructor
    · intro ha
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp (hSU ha)
      exact ⟨j, Finset.mem_range.mp hj, ha, haj⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => S ∩ M.shellAtoms j) := by
    intro j₁ _ j₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (M.shellAtoms_disjoint hne)
  have hcard_eq : (S.card : ℝ) = ∑ j ∈ Finset.range J, ((S ∩ M.shellAtoms j).card : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  have hle_R : (S.card : ℝ) ≤ (J : ℝ) ^ 2 + deltaShell * (b : ℝ) := by
    rw [hcard_eq, ← sum_odd_eq_sq J]
    have hdiff : ∑ j ∈ Finset.range J, (((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)) ≤
        deltaShell * (b : ℝ) :=
      (Finset.sum_le_sum fun j _ => le_abs_self _).trans hgood.1
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  have hb_lt : (b : ℝ) ≤ (J : ℝ) ^ 2 := by
    have h1 : b < (Nat.sqrt b + 1) ^ 2 := by have := Nat.lt_succ_sqrt b; nlinarith
    have h2 : (Nat.sqrt b + 1) ^ 2 ≤ J ^ 2 := Nat.pow_le_pow_left (by dsimp only [J]; omega) 2
    exact_mod_cast (le_of_lt h1).trans h2
  have h2R : (S.card : ℝ) ≤ 2 * (J : ℝ) ^ 2 := by
    have hds := deltaShell_lt_one
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
    nlinarith
  exact_mod_cast h2R

lemma sum_odd_lt_bounds {J : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htJ : t ≤ (J : ℝ) ^ 2) :
    t - (2 * (J : ℝ) + 1) ≤
      ∑ j ∈ (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < t), (2 * (j : ℝ) + 1) ∧
    (∑ j ∈ (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < t), (2 * (j : ℝ) + 1)) ≤ t := by
  let F := (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < t)
  have hinit : ∃ m ≤ J, F = Finset.range m := by
    by_cases hne : F.Nonempty
    · let m := F.max' hne + 1
      have hmJ : m ≤ J := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem F hne)).1
        omega
      refine ⟨m, hmJ, ?_⟩
      ext j; simp only [F, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hjJ, hjt⟩
        have hle := Finset.le_max' F j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjJ, hjt⟩)
        omega
      · intro hjm
        have hmax_t := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
        have hle : ((j + 1 : ℕ) : ℝ) ≤ ((F.max' hne + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ F.max' hne + 1)
        refine ⟨by omega, lt_of_le_of_lt (by nlinarith) hmax_t⟩
    · refine ⟨0, Nat.zero_le J, ?_⟩
      rw [Finset.range_zero]; exact Finset.not_nonempty_iff_eq_empty.mp hne
  obtain ⟨m, hmJ, hFm⟩ := hinit
  have hsum_eq : ∑ j ∈ F, (2 * (j : ℝ) + 1) = (m : ℝ) ^ 2 := by rw [hFm, sum_odd_eq_sq]
  rw [hsum_eq]
  constructor
  · have ht_le : t ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      by_cases hm_eq : m = J
      · subst hm_eq
        have : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      · have hm_lt : m < J := lt_of_le_of_ne hmJ hm_eq
        by_contra hgt; push Not at hgt
        have hmem : m ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hgt⟩
        rw [hFm, Finset.mem_range] at hmem; omega
    have hmR : (m : ℝ) ≤ (J : ℝ) := by exact_mod_cast hmJ
    push_cast at ht_le
    nlinarith
  · cases m with
    | zero => simpa using ht0
    | succ m' =>
      have hmem : m' ∈ F := by rw [hFm]; exact Finset.mem_range.mpr (Nat.lt_succ_self m')
      exact le_of_lt (Finset.mem_filter.mp hmem).2

private lemma single_node_clean_deficit_lower (M : AtomModel) {b : ℕ} (hb : 1 ≤ b)
    {S : Finset ℕ} (hSU : S ⊆ M.atomSet (Nat.sqrt b + 2)) (hgood : GoodBin M b S)
    {sub : PrefixTree S.card} (hV : sub.Valid (scaleOf M S))
    (hnear : ∀ y₁ ∈ sub.allRows, ∀ y₂ ∈ sub.allRows,
      |(∑ k : Fin S.card, if y₁ k then M.weight (atomOf S k) else 0) -
       (∑ k : Fin S.card, if y₂ k then M.weight (atomOf S k) else 0)| ≤ 1)
    {Z : Finset (Fin S.card → Bool)} (hZR : Z ⊆ PrefixTree.boundaryReps 7 sub)
    (CleanShells : Finset ℕ)
    (hClean_sub : CleanShells ⊆ (Finset.range (Nat.sqrt b + 2)).filter
      (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < sub.splitScale (scaleOf M S) ∧
        0 < (S ∩ M.shellAtoms j).card ∧
        Disjoint (M.shellAtoms j) ((pivots (PrefixTree.boundaryReps 7 sub)).image (atomOf S))))
    (hNonClean_odd : ∑ j ∈ (Finset.range (Nat.sqrt b + 2)).filter
        (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale (scaleOf M S) ∧ j ∉ CleanShells), (2 * (j : ℝ) + 1) ≤
      128 * (2 * ((Nat.sqrt b + 2 : ℕ) : ℝ) + 1) + deltaShell * (b : ℝ))
    (formOf : ∀ j ∈ CleanShells, ↥(S ∩ M.shellAtoms j) →
      {f // f ∈ boolAffineForms ((PrefixTree.boundaryReps 7 sub).image (PrefixTree.projGt (scaleOf M S) (((j + 1 : ℕ) : ℝ) ^ 2)))})
    (hform_spec : ∀ j (hj : j ∈ CleanShells) (a : ↥(S ∩ M.shellAtoms j)),
      let s_j := ((j + 1 : ℕ) : ℝ) ^ 2
      let hsub : Z.image (PrefixTree.projGt (scaleOf M S) s_j) ⊆
        (PrefixTree.boundaryReps 7 sub).image (PrefixTree.projGt (scaleOf M S) s_j) :=
        Finset.image_subset_image hZR
      let k := idxOfAtom S a.1 (Finset.mem_inter.mp a.2).1
      ∀ y ∈ Z, (restrictForm hsub (formOf j hj a)).1 (PrefixTree.projGt (scaleOf M S) s_j y) =
        if (∀ z ∈ Z, z k = true) then false else y k) :
    let J := Nat.sqrt b + 2;
    let scale := scaleOf M S;
    -(150 * (128 * (2 * (J : ℝ) + 1) + 2 * deltaShell * (b : ℝ)) + deltaPivot * (b : ℝ) + 127) ≤
      ∑ j ∈ CleanShells.attach,
        (2 * (j.1 : ℝ) + 1) *
          nodeDeficit (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR)
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) := by
  intro J scale
  have hmono : StrictMono scale := scaleOf_strictMono M hSU
  have hRsub : PrefixTree.boundaryReps 7 sub ⊆ sub.allRows := PrefixTree.boundaryReps_subset 7 hV
  have hZsub : Z ⊆ sub.allRows := hZR.trans hRsub
  have hZ128 : Z.card ≤ 128 :=
    (Finset.card_le_card hZR).trans (PrefixTree.boundaryReps_card_le 7 sub)
  by_cases hZ1 : Z.card ≤ 1
  · have hzero : ∀ j : CleanShells,
        nodeDeficit (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR)
          (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) = 0 := by
      intro j
      have hcard_im : (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))).card ≤ 1 :=
        Finset.card_image_le.trans hZ1
      exact nodeDeficit_eq_zero_of_le_one _ hcard_im _
    have hsum0 : (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
        nodeDeficit (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR)
          (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hzero j, mul_zero]
    rw [hsum0]
    have hds := deltaShell_pos; have hdp := deltaPivot_pos
    have : (0 : ℝ) ≤ 150 * (128 * (2 * (J : ℝ) + 1) + 2 * deltaShell * (b : ℝ)) + deltaPivot * (b : ℝ) + 127 := by
      positivity
    linarith
  · have hZ2 : 2 ≤ Z.card := by omega
    have hZ1' : 1 ≤ Z.card := by omega
    let m := Z.card
    let eZ : Fin m ≃ Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
    let fZ : Fin m ↪ (Fin S.card → Bool) :=
      ⟨fun i => (eZ i).1, fun i₁ i₂ h => eZ.injective (Subtype.ext h)⟩
    have hfZ_img : Finset.univ.image fZ = Z := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, fZ]
      constructor
      · rintro ⟨i, rfl⟩; exact (eZ i).2
      · intro hy; exact ⟨eZ.symm ⟨y, hy⟩, congrArg Subtype.val (eZ.apply_symm_apply ⟨y, hy⟩)⟩
    have hnear_fZ : NearUnitSums M S fZ := fun i₁ i₂ =>
      hnear (fZ i₁) (hZsub (eZ i₁).2) (fZ i₂) (hZsub (eZ i₂).2)
    let P := pivots (Finset.univ.image fZ)
    have hP_eq : P = pivots Z := by dsimp only [P]; rw [hfZ_img]
    let Pnat := P.image (atomOf S)
    have hPcard : P.card ≤ 127 := by
      have h1 : P.card = boolAffineRank Z := by rw [hP_eq]; exact pivots_card_eq_rank Z
      have h2 := boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega : 0 < Z.card))
      omega
    have hScard := card_le_two_sq_of_goodBin hb hSU hgood
    have hpiv_lb : (∑ k ∈ P, ((Nat.floor (scale k) : ℕ) : ℝ)) - deltaPivot * (b : ℝ) ≤
        ∑ j ∈ Finset.range J,
          ((((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) *
            empEntropy ((S \ Pnat) ∩ M.shellAtoms j)
              (fun a => diffColOf hZ1' (fun i => fZ i (idxOfAtom S a.1
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1)))) := by
      by_contra hlt; push Not at hlt
      apply hgood.2
      exact ⟨hScard, m, hZ2, hZ128, fZ, hnear_fZ, hlt⟩
    have hdim_ub : ∑ j ∈ CleanShells.attach,
        (2 * (j.1 : ℝ) + 1) * (boolAffineRank (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))) : ℝ) ≤
        (∑ k ∈ P, ((Nat.floor (scale k) : ℕ) : ℝ)) + 127 := by
      have hterm : ∀ j : CleanShells,
          (boolAffineRank (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))) : ℝ) =
            ∑ k ∈ P, if ((j.1 + 1 : ℕ) : ℝ) ^ 2 < scale k then (1 : ℝ) else 0 := by
        intro j
        rw [boolAffineRank_projGt_eq_card_pivots hmono Z (((j.1 + 1 : ℕ) : ℝ) ^ 2)]
        simp [hP_eq]
      calc ∑ j ∈ CleanShells.attach,
              (2 * (j.1 : ℝ) + 1) * (boolAffineRank (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))) : ℝ)
          = ∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) * ∑ k ∈ P, (if ((j + 1 : ℕ) : ℝ) ^ 2 < scale k then (1 : ℝ) else 0) := by
            rw [← Finset.sum_attach CleanShells]
            exact Finset.sum_congr rfl fun j _ => by rw [hterm j]
        _ = ∑ k ∈ P, ∑ j ∈ CleanShells, if ((j + 1 : ℕ) : ℝ) ^ 2 < scale k then (2 * (j : ℝ) + 1) else 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ ≤ ∑ k ∈ P, ∑ j ∈ (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < scale k), (2 * (j : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
            have ⟨hjC, hlt⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hClean_sub hjC)).1, hlt⟩
        _ ≤ ∑ k ∈ P, scale k := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact (sum_odd_lt_bounds (scaleOf_pos M hSU k).le
              (M.log_weight_le_sq_of_mem_atomSet (hSU (atomOf_mem S k)))).2
        _ ≤ ∑ k ∈ P, (((Nat.floor (scale k) : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum fun k _ => le_of_lt (Nat.lt_floor_add_one (scale k))
        _ = (∑ k ∈ P, ((Nat.floor (scale k) : ℕ) : ℝ)) + (P.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (∑ k ∈ P, ((Nat.floor (scale k) : ℕ) : ℝ)) + 127 := by
            have : (P.card : ℝ) ≤ 127 := by exact_mod_cast hPcard
            linarith
    let H_emp : ℕ → ℝ := fun j =>
      empEntropy ((S \ Pnat) ∩ M.shellAtoms j)
        (fun a => diffColOf hZ1' (fun i => fZ i (idxOfAtom S a.1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1)))
    have hH_nn : ∀ j, 0 ≤ H_emp j := fun j => empEntropy_nonneg _ _
    have hH_le150 : ∀ j, H_emp j ≤ 150 := by
      intro j
      have h1 := empEntropy_le_log_card ((S \ Pnat) ∩ M.shellAtoms j)
        (fun a => diffColOf hZ1' (fun i => fZ i (idxOfAtom S a.1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1))) ⟨fun _ => 0⟩
      have hcard3 : (Fintype.card (Fin m → Fin 3) : ℝ) = (3 : ℝ) ^ m := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
      rw [hcard3, Real.log_pow] at h1
      have hlog3 : Real.log 3 ≤ 115 / 100 := by
        have h3 : (3 : ℝ) ≤ Real.exp (115 / 100) := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 115 / 100 by norm_num) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        calc Real.log 3 ≤ Real.log (Real.exp (115 / 100)) := Real.log_le_log (by norm_num) h3
          _ = 115 / 100 := Real.log_exp _
      have hmR : (m : ℝ) ≤ 128 := by exact_mod_cast hZ128
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    have hH_match : ∀ j : CleanShells,
        finEntropy (pushforwardLaw (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))
          (restrictForm (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR))) =
          H_emp j.1 := by
      intro j
      have hj_clean := (Finset.mem_filter.mp (hClean_sub j.2)).2
      have hA_ne : (S ∩ M.shellAtoms j.1).Nonempty := Finset.card_pos.mp hj_clean.2.1
      have hP_sub : P ⊆ pivots (PrefixTree.boundaryReps 7 sub) := hP_eq ▸ pivots_subset_of_subset hZR
      have hdisj_P : Disjoint (M.shellAtoms j.1) Pnat :=
        Disjoint.mono_right (Finset.image_subset_image hP_sub) hj_clean.2.2
      have hset_eq : (S \ Pnat) ∩ M.shellAtoms j.1 = S ∩ M.shellAtoms j.1 := by
        ext a; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨haS, _⟩, haj⟩; exact ⟨haS, haj⟩
        · rintro ⟨haS, haj⟩; exact ⟨⟨haS, fun hp => Finset.disjoint_left.mp hdisj_P haj hp⟩, haj⟩
      rw [pushforwardLaw_empLaw, finEntropy_empLaw hA_ne]
      dsimp only [H_emp]
      have heq_ent : empEntropy ((S \ Pnat) ∩ M.shellAtoms j.1)
            (fun a => diffColOf hZ1' (fun i => fZ i (idxOfAtom S a.1
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1))) =
          empEntropy (S ∩ M.shellAtoms j.1)
            (fun a => diffColOf hZ1' (fun i => fZ i (idxOfAtom S a.1 (Finset.mem_inter.mp a.2).1))) :=
        empEntropy_set_eq hset_eq _ _ (fun _ _ _ => rfl)
      rw [heq_ent]
      refine empEntropy_eq_of_fiber_iff (S ∩ M.shellAtoms j.1) _ _ fun a₁ a₂ => ?_
      let s_j := ((j.1 + 1 : ℕ) : ℝ) ^ 2
      let hsub := Finset.image_subset_image (f := PrefixTree.projGt scale s_j) hZR
      let k₁ := idxOfAtom S a₁.1 (Finset.mem_inter.mp a₁.2).1
      let k₂ := idxOfAtom S a₂.1 (Finset.mem_inter.mp a₂.2).1
      rw [diffColOf_eq_iff_canon hZ1']
      have hfZ_apply : ∀ i : Fin m, fZ i = (eZ i).1 := fun _ => rfl
      have hall_iff1 : (∀ z ∈ Z, z k₁ = true) ↔ (∀ i' : Fin m, fZ i' k₁ = true) :=
        ⟨fun h i' => h (fZ i') (eZ i').2, fun h z hz => by
          have := h (eZ.symm ⟨z, hz⟩); rw [hfZ_apply] at this; simpa using this⟩
      have hall_iff2 : (∀ z ∈ Z, z k₂ = true) ↔ (∀ i' : Fin m, fZ i' k₂ = true) :=
        ⟨fun h i' => h (fZ i') (eZ i').2, fun h z hz => by
          have := h (eZ.symm ⟨z, hz⟩); rw [hfZ_apply] at this; simpa using this⟩
      constructor
      · intro heq
        funext i
        have hi := congrFun (congrArg Subtype.val heq) (PrefixTree.projGt scale s_j (fZ i))
        simp only [Function.comp_apply] at hi
        rw [hform_spec j.1 j.2 a₁ (fZ i) (eZ i).2, hform_spec j.1 j.2 a₂ (fZ i) (eZ i).2] at hi
        by_cases h1 : ∀ i' : Fin m, fZ i' k₁ = true <;> by_cases h2 : ∀ i' : Fin m, fZ i' k₂ = true
        · rw [if_pos h1, if_pos h2]
        · rw [if_pos (hall_iff1.mpr h1), if_neg (fun h => h2 (hall_iff2.mp h))] at hi
          rw [if_pos h1, if_neg h2]; exact hi
        · rw [if_neg (fun h => h1 (hall_iff1.mp h)), if_pos (hall_iff2.mpr h2)] at hi
          rw [if_neg h1, if_pos h2]; exact hi
        · rw [if_neg (fun h => h1 (hall_iff1.mp h)), if_neg (fun h => h2 (hall_iff2.mp h))] at hi
          rw [if_neg h1, if_neg h2]; exact hi
      · intro hcan
        apply Subtype.ext; funext x
        by_cases hx : x ∈ Z.image (PrefixTree.projGt scale s_j)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          let i : Fin m := eZ.symm ⟨y, hy⟩
          have hfZi : fZ i = y := congrArg Subtype.val (eZ.apply_symm_apply ⟨y, hy⟩)
          have hci := congrFun hcan i
          simp only [Function.comp_apply]
          rw [hform_spec j.1 j.2 a₁ y hy, hform_spec j.1 j.2 a₂ y hy, ← hfZi]
          by_cases h1 : ∀ i' : Fin m, fZ i' k₁ = true <;> by_cases h2 : ∀ i' : Fin m, fZ i' k₂ = true
          · rw [if_pos (hall_iff1.mpr h1), if_pos (hall_iff2.mpr h2)]
          · rw [if_pos h1, if_neg h2] at hci
            rw [if_pos (hall_iff1.mpr h1), if_neg (fun h => h2 (hall_iff2.mp h))]; exact hci
          · rw [if_neg h1, if_pos h2] at hci
            rw [if_neg (fun h => h1 (hall_iff1.mp h)), if_pos (hall_iff2.mpr h2)]; exact hci
          · rw [if_neg h1, if_neg h2] at hci
            rw [if_neg (fun h => h1 (hall_iff1.mp h)), if_neg (fun h => h2 (hall_iff2.mp h))]; exact hci
        · have h1 := (mem_boolAffineForms.mp (restrictForm hsub (formOf j.1 j.2 a₁)).2).1 x hx
          have h2 := (mem_boolAffineForms.mp (restrictForm hsub (formOf j.1 j.2 a₂)).2).1 x hx
          exact h1.trans h2.symm
    have hH_above_zero : ∀ j < J, sub.splitScale scale ≤ (j : ℝ) ^ 2 → H_emp j = 0 := by
      intro j _ hge
      refine empEntropy_const_zero _ _ (fun _ => (1 : Fin 3)) fun a => ?_
      funext i
      have haS : a.1 ∈ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp a.2).1).1
      have haj : a.1 ∈ M.shellAtoms j := (Finset.mem_inter.mp a.2).2
      have hsc_gt : sub.splitScale scale < scale (idxOfAtom S a.1 haS) := by
        have hlo := ((M.shellAtoms_spec j a.1).mp haj).2.1
        have heq : scale (idxOfAtom S a.1 haS) = Real.log (M.weight a.1) := by
          dsimp only [scale, scaleOf]; rw [atomOf_idxOfAtom S haS]
        linarith
      have hagree : fZ i (idxOfAtom S a.1 haS) = fZ ⟨0, hZ1'⟩ (idxOfAtom S a.1 haS) := by
        cases sub with
        | leaf y =>
          have h1 : fZ i = y := Finset.mem_singleton.mp (hZsub (eZ i).2)
          have h2 : fZ ⟨0, hZ1'⟩ = y := Finset.mem_singleton.mp (hZsub (eZ ⟨0, hZ1'⟩).2)
          rw [h1, h2]
        | node idx rows l r =>
          have hlt_idx : idx < idxOfAtom S a.1 haS := hmono.lt_iff_lt.mp hsc_gt
          exact hV.2.2.2.1 (fZ i) (hZsub (eZ i).2) (fZ ⟨0, hZ1'⟩) (hZsub (eZ ⟨0, hZ1'⟩).2) _ hlt_idx
      unfold diffColOf; dsimp only; rw [hagree]; cases fZ ⟨0, hZ1'⟩ (idxOfAtom S a.1 haS) <;> rfl
    have hent_lb : (∑ j ∈ Finset.range J, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j) -
        150 * (128 * (2 * (J : ℝ) + 1) + 2 * deltaShell * (b : ℝ)) ≤
        ∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) * H_emp j := by
      have hClean_range : CleanShells ⊆ Finset.range J := fun j hj => (Finset.mem_filter.mp (hClean_sub hj)).1
      have hsplit : ∑ j ∈ Finset.range J, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j =
          (∑ j ∈ CleanShells, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j) +
          (∑ j ∈ Finset.range J \ CleanShells, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j) := by
        rw [← Finset.sum_sdiff hClean_range, add_comm]
      let BadLow := (Finset.range J).filter (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale scale ∧ j ∉ CleanShells)
      have hdisj_CB : Disjoint CleanShells BadLow :=
        Finset.disjoint_right.mpr fun j hj => (Finset.mem_filter.mp hj).2.2
      have hsum_abs_CB :
          (∑ j ∈ CleanShells, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) +
          (∑ j ∈ BadLow, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) ≤ deltaShell * (b : ℝ) := by
        rw [← Finset.sum_union hdisj_CB]
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _).trans hgood.1
        exact Finset.union_subset hClean_range (Finset.filter_subset _ _)
      have hstep_clean : (∑ j ∈ CleanShells, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j) -
          (∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) * H_emp j) ≤
          150 * ∑ j ∈ CleanShells, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hle : (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) ≤ ((S ∩ M.shellAtoms j).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
        have hsub_le : (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1) ≤
            |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| := by
          linarith [le_abs_self (((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1))]
        have h1 : ((((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)) * H_emp j ≤
            |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| * 150 := by
          calc ((((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)) * H_emp j
              ≤ |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| * H_emp j :=
                mul_le_mul_of_nonneg_right hsub_le (hH_nn j)
            _ ≤ |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| * 150 :=
                mul_le_mul_of_nonneg_left (hH_le150 j) (abs_nonneg _)
        linarith
      have hstep_bad : ∑ j ∈ Finset.range J \ CleanShells, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j ≤
          150 * ((128 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ)) +
            ∑ j ∈ BadLow, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) := by
        have hbad_eq : ∑ j ∈ Finset.range J \ CleanShells, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j =
            ∑ j ∈ BadLow, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j := by
          refine (Finset.sum_subset (fun j hj => ?_) fun j hj hjnot => ?_).symm
          · have ⟨hjR, _, hnotC⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_sdiff.mpr ⟨hjR, hnotC⟩
          · have ⟨hjR, hnotC⟩ := Finset.mem_sdiff.mp hj
            have hge : sub.splitScale scale ≤ (j : ℝ) ^ 2 := by
              by_contra hlt; push Not at hlt
              exact hjnot (Finset.mem_filter.mpr ⟨hjR, hlt, hnotC⟩)
            rw [hH_above_zero j (Finset.mem_range.mp hjR) hge, mul_zero]
        rw [hbad_eq]
        calc ∑ j ∈ BadLow, (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) * H_emp j
            ≤ ∑ j ∈ BadLow, ((2 * (j : ℝ) + 1) + |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) * 150 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hle : (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) ≤
                  (2 * (j : ℝ) + 1) + |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| := by
                have h1 : (((S \ Pnat) ∩ M.shellAtoms j).card : ℝ) ≤ ((S ∩ M.shellAtoms j).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
                linarith [le_abs_self (((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1))]
              exact mul_le_mul hle (hH_le150 j) (hH_nn j) (by positivity)
          _ = 150 * ((∑ j ∈ BadLow, (2 * (j : ℝ) + 1)) +
                ∑ j ∈ BadLow, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|) := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hNonClean_odd le_rfl) (by norm_num)
      linarith
    have hsum_def :
        ∑ j ∈ CleanShells.attach,
          (2 * (j.1 : ℝ) + 1) *
            nodeDeficit (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR)
              (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) =
        (∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) * H_emp j) -
        (∑ j ∈ CleanShells.attach,
          (2 * (j.1 : ℝ) + 1) * (boolAffineRank (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))) : ℝ)) := by
      have hrew : ∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) * H_emp j =
          ∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * H_emp j.1 :=
        (Finset.sum_attach CleanShells _).symm
      rw [hrew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold nodeDeficit
      split_ifs with hle1
      · have hrank0 : boolAffineRank (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))) = 0 := by
          have hne_im : (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))).Nonempty :=
            (Finset.card_pos.mp (by omega : 0 < Z.card)).image _
          have := boolAffineRank_le_card_sub_one hne_im
          omega
        have hH0 : H_emp j.1 = 0 := by
          rw [← hH_match j]
          have hA_ne : (S ∩ M.shellAtoms j.1).Nonempty :=
            Finset.card_pos.mp (Finset.mem_filter.mp (hClean_sub j.2)).2.2.1
          rw [pushforwardLaw_empLaw, finEntropy_empLaw hA_ne]
          have hall_eq : ∀ a₁ a₂ : ↥(S ∩ M.shellAtoms j.1),
              (restrictForm (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR) ∘
                formOf j.1 j.2) a₁ =
              (restrictForm (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)) hZR) ∘
                formOf j.1 j.2) a₂ := by
            intro a₁ a₂
            have hconst0 : ∀ (g : {f // f ∈ boolAffineForms (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)))}),
                g.1 = fun _ => false := by
              intro ⟨g, hg⟩
              have hmg := mem_boolAffineForms.mp hg
              funext x
              by_cases hx : x ∈ Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))
              · cases hgx : g x with
                | false => exact hgx
                | true =>
                  exfalso
                  have hallT : ∀ y ∈ Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2)), g y = true := by
                    intro y hy
                    have hyx : y = x := Finset.card_le_one.mp hle1 y hy x hx
                    rwa [hyx]
                  have hne_im : (Z.image (PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))).Nonempty := ⟨x, hx⟩
                  have hnotT := hmg.2.1 hne_im
                  exact hnotT hallT
              · exact hmg.1 x hx
            apply Subtype.ext
            rw [hconst0, hconst0]
          obtain ⟨a₀, ha₀⟩ := hA_ne
          exact empEntropy_const_zero _ _ _ fun a => hall_eq a ⟨a₀, ha₀⟩
        rw [hrank0, hH0]; ring
      · rw [hH_match j]; ring
    rw [hsum_def]; linarith

/-- **Good-Bin Local Slack Theorem**:
If `b ≥ B_loc`, `S ⊆ M.atomSet (Nat.sqrt b + 2)`, `GoodBin M b S`, and `sub : PrefixTree S.card`
is a valid near-unit-sum subtree with `b ≤ sub.splitScale < b + 1`, then `sub` satisfies the
`epsSlack` depth-6 local budget inequality. -/
theorem local_slack_of_good_bin (M : AtomModel) {b : ℕ} (hb : B_loc ≤ b)
    {S : Finset ℕ} (hSU : S ⊆ M.atomSet (Nat.sqrt b + 2)) (hgood : GoodBin M b S)
    {sub : PrefixTree S.card} (hV : sub.Valid (scaleOf M S))
    (hnear : ∀ y₁ ∈ sub.allRows, ∀ y₂ ∈ sub.allRows,
      |(∑ k : Fin S.card, if y₁ k then M.weight (atomOf S k) else 0) -
       (∑ k : Fin S.card, if y₂ k then M.weight (atomOf S k) else 0)| ≤ 1)
    (ht_lo : (b : ℝ) ≤ sub.splitScale (scaleOf M S))
    (ht_hi : sub.splitScale (scaleOf M S) < (b : ℝ) + 1) :
    ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
      epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale (scaleOf M S) (vecToWord s) ≤
      sub.splitScale (scaleOf M S) := by
  have hb1 : 1 ≤ b := by have : 100 ≤ B_loc := Nat.le_add_left _ _; omega
  let J := Nat.sqrt b + 2
  let scale := scaleOf M S
  have hpos : ∀ i, 0 < scale i := scaleOf_pos M hSU
  have hmono : StrictMono scale := scaleOf_strictMono M hSU
  let R_root := PrefixTree.boundaryReps 7 sub
  let P_root := pivots R_root
  let CleanShells := (Finset.range J).filter fun j =>
    ((j + 1 : ℕ) : ℝ) ^ 2 < sub.splitScale scale ∧
    0 < (S ∩ M.shellAtoms j).card ∧
    Disjoint (M.shellAtoms j) (P_root.image (atomOf S))
  have hClean_sub : CleanShells ⊆ (Finset.range J).filter fun j =>
      ((j + 1 : ℕ) : ℝ) ^ 2 < sub.splitScale scale ∧
      0 < (S ∩ M.shellAtoms j).card ∧
      Disjoint (M.shellAtoms j) (P_root.image (atomOf S)) := Subset.rfl
  have hNonClean_odd : ∑ j ∈ (Finset.range J).filter
      (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale scale ∧ j ∉ CleanShells), (2 * (j : ℝ) + 1) ≤
      128 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ) := by
    let B1 := (Finset.range J).filter (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale scale ∧ sub.splitScale scale ≤ ((j + 1 : ℕ) : ℝ) ^ 2)
    let B2 := (Finset.range J).filter (fun j => ¬ Disjoint (M.shellAtoms j) (P_root.image (atomOf S)))
    let B3 := (Finset.range J).filter (fun j => (S ∩ M.shellAtoms j).card = 0)
    have hcov : (Finset.range J).filter (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale scale ∧ j ∉ CleanShells) ⊆
        (B1 ∪ B2) ∪ B3 := by
      intro j hj
      have ⟨hjR, hj_lo, hjnotC⟩ := Finset.mem_filter.mp hj
      by_cases h1 : sub.splitScale scale ≤ ((j + 1 : ℕ) : ℝ) ^ 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjR, hj_lo, h1⟩))
      · push Not at h1
        by_cases h2 : Disjoint (M.shellAtoms j) (P_root.image (atomOf S))
        · have h3 : (S ∩ M.shellAtoms j).card = 0 := by
            by_contra hne
            exact hjnotC (Finset.mem_filter.mpr ⟨hjR, h1, Nat.pos_of_ne_zero hne, h2⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, h3⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjR, h2⟩))
    have hB1_card : B1.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have ⟨_, lo1, hi1⟩ := Finset.mem_filter.mp hj₁
      have ⟨_, lo2, hi2⟩ := Finset.mem_filter.mp hj₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        have : ((j₁ + 1 : ℕ) : ℝ) ^ 2 ≤ (j₂ : ℝ) ^ 2 := by nlinarith
        linarith
      · have : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
        have : ((j₂ + 1 : ℕ) : ℝ) ^ 2 ≤ (j₁ : ℝ) ^ 2 := by nlinarith
        linarith
    have hB2_card : B2.card ≤ 127 := by
      have hPcard : P_root.card ≤ 127 := by
        have h1 : P_root.card = boolAffineRank (PrefixTree.boundaryReps 7 sub) := pivots_card_eq_rank R_root
        have h2 := boolAffineRank_le_card_sub_one (PrefixTree.boundaryReps_nonempty 7 sub)
        have h3 := PrefixTree.boundaryReps_card_le 7 sub
        omega
      have hex : ∀ j ∈ B2, ∃ a ∈ P_root.image (atomOf S), a ∈ M.shellAtoms j := by
        intro j hj
        have hnd := (Finset.mem_filter.mp hj).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨a, ha1, ha2⟩ := hnd
        exact ⟨a, ha2, ha1⟩
      let pick : B2 → P_root.image (atomOf S) := fun j => ⟨(hex j.1 j.2).choose, (hex j.1 j.2).choose_spec.1⟩
      have hpick_inj : Function.Injective pick := by
        intro j₁ j₂ heq
        apply Subtype.ext
        by_contra hne
        have ha1 : (pick j₁).1 ∈ M.shellAtoms j₁.1 := (hex j₁.1 j₁.2).choose_spec.2
        have ha2 : (pick j₂).1 ∈ M.shellAtoms j₂.1 := (hex j₂.1 j₂.2).choose_spec.2
        rw [congrArg Subtype.val heq] at ha1
        exact Finset.disjoint_left.mp (M.shellAtoms_disjoint hne) ha1 ha2
      have hle := Fintype.card_le_of_injective pick hpick_inj
      simp only [Fintype.card_coe] at hle
      exact hle.trans (Finset.card_image_le.trans hPcard)
    have hB12_sum : ∑ j ∈ B1 ∪ B2, (2 * (j : ℝ) + 1) ≤ 128 * (2 * (J : ℝ) + 1) := by
      have hcard12 : (B1 ∪ B2).card ≤ 128 := (Finset.card_union_le B1 B2).trans (by omega)
      calc ∑ j ∈ B1 ∪ B2, (2 * (j : ℝ) + 1)
          ≤ ∑ _j ∈ B1 ∪ B2, (2 * (J : ℝ) + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjR : j < J := by
              rcases Finset.mem_union.mp hj with h | h
              · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
              · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
            have : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt hjR
            linarith
        _ = ((B1 ∪ B2).card : ℝ) * (2 * (J : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 128 * (2 * (J : ℝ) + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard12) (by positivity)
    have hB3_sum : ∑ j ∈ B3, (2 * (j : ℝ) + 1) ≤ deltaShell * (b : ℝ) := by
      calc ∑ j ∈ B3, (2 * (j : ℝ) + 1)
          = ∑ j ∈ B3, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have h0 := (Finset.mem_filter.mp hj).2
            rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
        _ ≤ ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
        _ ≤ deltaShell * (b : ℝ) := hgood.1
    calc ∑ j ∈ (Finset.range J).filter (fun j : ℕ => (j : ℝ) ^ 2 < sub.splitScale scale ∧ j ∉ CleanShells), (2 * (j : ℝ) + 1)
        ≤ ∑ j ∈ (B1 ∪ B2) ∪ B3, (2 * (j : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ (∑ j ∈ B1 ∪ B2, (2 * (j : ℝ) + 1)) + ∑ j ∈ B3, (2 * (j : ℝ) + 1) := by
          rw [← Finset.sum_union_inter]
          have hnn_int : 0 ≤ ∑ j ∈ (B1 ∪ B2) ∩ B3, (2 * (j : ℝ) + 1) := Finset.sum_nonneg fun j _ => by positivity
          linarith
      _ ≤ 128 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ) := add_le_add hB12_sum hB3_sum
  have hform_all := fun j (hj : j ∈ CleanShells) =>
    nonpivot_shell_form_spec M hSU R_root j (Finset.mem_filter.mp hj).2.2.2
  let formOf := fun j (hj : j ∈ CleanShells) => (hform_all j hj).choose
  have hsum_budget :
      gBudget * (∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) *
          ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
            if ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
      (1 / 5 : ℝ) * (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
          PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) ≤
      gBudget * sub.splitScale scale := by
    have hpt : ∀ j : CleanShells,
        (2 * (j.1 : ℝ) + 1) * (gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
            if ((j.1 + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
          (1 / 5 : ℝ) * PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) ≤
        (2 * (j.1 : ℝ) + 1) * gBudget := by
      intro j
      have hjc := (Finset.mem_filter.mp j.2).2
      have hA_ne : (S ∩ M.shellAtoms j.1).Nonempty := Finset.card_pos.mp hjc.2.1
      exact mul_le_mul_of_nonneg_left
        (prefixTree_pointwise_budget hpos hmono hV (by positivity) hjc.1
          (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))
          (empLaw_nonneg _ _) (empLaw_sum_eq_one hA_ne _))
        (by positivity)
    have hsum_le := Finset.sum_le_sum (s := CleanShells.attach) fun j _ => hpt j
    have hLHS : ∑ j ∈ CleanShells.attach,
        (2 * (j.1 : ℝ) + 1) * (gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
            if ((j.1 + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
          (1 / 5 : ℝ) * PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) =
        gBudget * (∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) *
            ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
              if ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
        (1 / 5 : ℝ) * (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
            PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
              (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_attach CleanShells, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hRHS : ∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * gBudget ≤ gBudget * sub.splitScale scale := by
      rw [Finset.sum_attach CleanShells (fun j => (2 * (j : ℝ) + 1) * gBudget), ← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ gBudget_pos.le
      have hsub_t : CleanShells ⊆ (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < sub.splitScale scale) :=
        fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩
      have htJ : sub.splitScale scale ≤ (J : ℝ) ^ 2 := by
        have h1 : b + 1 ≤ J ^ 2 := by have := Nat.lt_succ_sqrt b; dsimp only [J]; nlinarith
        have h1R : (b : ℝ) + 1 ≤ (J : ℝ) ^ 2 := by exact_mod_cast h1
        linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ => by positivity).trans
        (sum_odd_lt_bounds (PrefixTree.splitScale_nonneg hpos sub) htJ).2
    linarith
  have hprice_lb :
      (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          priceCoeff k (bitsRev (vecToWord v)) * sub.nodeScale scale (vecToWord v)) -
        totalPriceCoeff * (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ)) ≤
      ∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) *
        ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          if ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0 := by
    have hswap : ∑ j ∈ CleanShells, (2 * (j : ℝ) + 1) *
        ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          (if ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) =
        ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          priceCoeff k (bitsRev (vecToWord v)) *
            ∑ j ∈ CleanShells.filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v)),
              (2 * (j : ℝ) + 1) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter (s := CleanShells)]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hswap]
    have hword : ∀ (k : ℕ) (v : Fin k → Bool),
        sub.nodeScale scale (vecToWord v) - (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ)) ≤
          ∑ j ∈ CleanShells.filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v)),
            (2 * (j : ℝ) + 1) := by
      intro k v
      set t_v := sub.nodeScale scale (vecToWord v)
      have htv_nn : 0 ≤ t_v := PrefixTree.nodeScale_nonneg hpos sub _
      have htv_le_sub : t_v ≤ sub.splitScale scale := PrefixTree.nodeScale_le_splitScale hpos hV _
      have htv_le_J2 : t_v ≤ (J : ℝ) ^ 2 := by
        have h1 : b + 1 ≤ J ^ 2 := by have := Nat.lt_succ_sqrt b; dsimp only [J]; nlinarith
        have h1R : (b : ℝ) + 1 ≤ (J : ℝ) ^ 2 := by exact_mod_cast h1
        linarith
      have hfull_lb := (sum_odd_lt_bounds htv_nn htv_le_J2).1
      let F_all := (Finset.range J).filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < t_v)
      let F_clean := CleanShells.filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < t_v)
      have hsub_Fc : F_clean ⊆ F_all := fun j hj => by
        have ⟨hjC, hlt⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjC).1, hlt⟩
      have hdiff_sub : F_all \ F_clean ⊆
          (Finset.range J).filter (fun j => (j : ℝ) ^ 2 < sub.splitScale scale ∧ j ∉ CleanShells) := by
        intro j hj
        have ⟨hjA, hnotC⟩ := Finset.mem_sdiff.mp hj
        have ⟨hjR, hlt⟩ := Finset.mem_filter.mp hjA
        have hj_lo : (j : ℝ) ^ 2 < sub.splitScale scale := by
          have : (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          linarith
        have hnotC' : j ∉ CleanShells := fun hC => hnotC (Finset.mem_filter.mpr ⟨hC, hlt⟩)
        exact Finset.mem_filter.mpr ⟨hjR, hj_lo, hnotC'⟩
      have hsplit_F : ∑ j ∈ F_all, (2 * (j : ℝ) + 1) =
          (∑ j ∈ F_clean, (2 * (j : ℝ) + 1)) + ∑ j ∈ F_all \ F_clean, (2 * (j : ℝ) + 1) := by
        rw [← Finset.sum_sdiff hsub_Fc, add_comm]
      have hrem_le : ∑ j ∈ F_all \ F_clean, (2 * (j : ℝ) + 1) ≤
          128 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun _ _ _ => by positivity).trans hNonClean_odd
      linarith
    have hcalc : ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        priceCoeff k (bitsRev (vecToWord v)) *
          (sub.nodeScale scale (vecToWord v) - (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          priceCoeff k (bitsRev (vecToWord v)) *
            ∑ j ∈ CleanShells.filter (fun j => ((j + 1 : ℕ) : ℝ) ^ 2 < sub.nodeScale scale (vecToWord v)),
              (2 * (j : ℝ) + 1) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hword k v) (priceCoeff_nonneg _ _)
    have hexp : ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        priceCoeff k (bitsRev (vecToWord v)) *
          (sub.nodeScale scale (vecToWord v) - (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ))) =
        (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
          priceCoeff k (bitsRev (vecToWord v)) * sub.nodeScale scale (vecToWord v)) -
        totalPriceCoeff * (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    linarith
  let E_node : ℝ := 150 * (128 * (2 * (J : ℝ) + 1) + 2 * deltaShell * (b : ℝ)) + deltaPivot * (b : ℝ) + 127
  have h15_lb : -((59 : ℝ) * E_node) ≤
      ∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
        PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
          (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) := by
    have hnode : ∀ (w : List Bool) (hw : w.length ≤ 7),
        -E_node ≤ ∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
          nodeDeficit (Finset.image_subset_image (f := PrefixTree.projGt scale (((j.1 + 1 : ℕ) : ℝ) ^ 2))
            (PrefixTree.subReps_subset_root sub w hw))
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) := fun w hw =>
      single_node_clean_deficit_lower M hb1 hSU hgood hV hnear
        (PrefixTree.subReps_subset_root sub w hw) CleanShells hClean_sub hNonClean_odd
        formOf (fun j hj a => (hform_all j hj).choose_spec _ (PrefixTree.subReps_subset_root sub w hw) a)
    have h0 := hnode [] (by decide)
    have h1 := hnode [false] (by decide); have h2 := hnode [true] (by decide)
    have h3 := hnode [false, false] (by decide); have h4 := hnode [true, false] (by decide)
    have h5 := hnode [false, true] (by decide); have h6 := hnode [true, true] (by decide)
    have h7 := hnode [false, false, false] (by decide); have h8 := hnode [true, false, false] (by decide)
    have h9 := hnode [false, true, false] (by decide); have h10 := hnode [true, true, false] (by decide)
    have h11 := hnode [false, false, true] (by decide); have h12 := hnode [true, false, true] (by decide)
    have h13 := hnode [false, true, true] (by decide); have h14 := hnode [true, true, true] (by decide)
    have hlin : ∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) *
          PrefixTree.subFifteenDeficit5 scale sub (((j.1 + 1 : ℕ) : ℝ) ^ 2)
            (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)) =
        5 * ((∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)))) +
        3 * ((∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, false, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, false, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, true, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, true, false] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, false, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, false, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [false, true, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2))) +
             (∑ j ∈ CleanShells.attach, (2 * (j.1 : ℝ) + 1) * nodeDeficit (Finset.image_subset_image (PrefixTree.subReps_subset_root sub [true, true, true] (by decide))) (empLaw (S ∩ M.shellAtoms j.1) (formOf j.1 j.2)))) := by
      unfold PrefixTree.subFifteenDeficit5
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hcomb : gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        priceCoeff k (bitsRev (vecToWord v)) * sub.nodeScale scale (vecToWord v)) ≤
      gBudget * sub.splitScale scale +
      gBudget * (totalPriceCoeff * (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ))) +
      (59 / 5 : ℝ) * E_node := by
    have hmulA := mul_le_mul_of_nonneg_left hprice_lb gBudget_pos.le
    linarith
  have herr_le : gBudget * (totalPriceCoeff * (129 * (2 * (J : ℝ) + 1) + deltaShell * (b : ℝ))) +
      (59 / 5 : ℝ) * E_node ≤ (gBudget / 1000000) * (b : ℝ) := by
    have hg := gBudget_pos
    have hp := totalPriceCoeff_nonneg
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hJ_le : (J : ℝ) ≤ 3 * Real.sqrt (b : ℝ) := by
      have h1 : (Nat.sqrt b : ℝ) ≤ Real.sqrt (b : ℝ) := by
        rw [Real.le_sqrt (by positivity) hb_pos.le, sq]; exact_mod_cast Nat.sqrt_le b
      have h2 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hb_pos.le]; norm_num; exact hb1
      dsimp only [J]; push_cast; linarith
    have hsb_ge1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hb_pos.le]; norm_num; exact hb1
    set E_sqrt : ℝ := gBudget * 129 * (totalPriceCoeff + 1) + 250000
    have hEsqrt_pos : 0 < E_sqrt := by dsimp only [E_sqrt]; positivity
    have hsb_ge : (7 * E_sqrt + 2000) / (gBudget / 10000000) ≤ Real.sqrt (b : ℝ) := by
      rw [Real.le_sqrt (by positivity) hb_pos.le]
      have h1 : ((7 * E_sqrt + 2000) / (gBudget / 10000000)) ^ 2 ≤ (B_loc : ℝ) := by
        dsimp only [B_loc]; push_cast; linarith [Nat.le_ceil (((7 * E_sqrt + 2000) / (gBudget / 10000000)) ^ 2)]
      have h2 : (B_loc : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have hsqrt_abs : (7 * E_sqrt + 2000) * Real.sqrt (b : ℝ) ≤ (gBudget / 10000000) * (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsb_ge (Real.sqrt_nonneg (b : ℝ))
      have h2 : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      nlinarith
    have hlin_sh : (gBudget * totalPriceCoeff + (59 / 5 : ℝ) * 300) * deltaShell ≤ gBudget / 100000000 := by
      unfold deltaShell
      have hden_pos : 0 < 100000000 * (gBudget * (totalPriceCoeff + 1) + 4000) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 100000000)]
      nlinarith
    have hlin_piv : (59 / 5 : ℝ) * deltaPivot ≤ gBudget / 100000000 := by
      unfold deltaPivot; linarith
    have h2J1 : 2 * (J : ℝ) + 1 ≤ 7 * Real.sqrt (b : ℝ) := by linarith
    have hsqrt_part : (gBudget * totalPriceCoeff * 129 + (59 / 5 : ℝ) * (150 * 128)) * (2 * (J : ℝ) + 1) +
        (59 / 5 : ℝ) * 127 ≤ (7 * E_sqrt + 2000) * Real.sqrt (b : ℝ) := by
      have hcoef : gBudget * totalPriceCoeff * 129 + (59 / 5 : ℝ) * (150 * 128) ≤ E_sqrt := by
        dsimp only [E_sqrt]; nlinarith
      have hprod : (gBudget * totalPriceCoeff * 129 + (59 / 5 : ℝ) * (150 * 128)) * (2 * (J : ℝ) + 1) ≤
          E_sqrt * (7 * Real.sqrt (b : ℝ)) :=
        mul_le_mul hcoef h2J1 (by positivity) hEsqrt_pos.le
      nlinarith
    have hlin_part : ((gBudget * totalPriceCoeff + (59 / 5 : ℝ) * 300) * deltaShell + (59 / 5 : ℝ) * deltaPivot) * (b : ℝ) ≤
        (gBudget / 50000000) * (b : ℝ) := by
      nlinarith
    dsimp only [E_node]
    nlinarith
  have hmain : gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
        priceCoeff k (bitsRev (vecToWord v)) * sub.nodeScale scale (vecToWord v)) ≤
      gBudget * (1 + 1 / 1000000) * sub.splitScale scale := by
    have h1 : (gBudget / 1000000) * (b : ℝ) ≤ (gBudget / 1000000) * sub.splitScale scale :=
      mul_le_mul_of_nonneg_left ht_lo (by have := gBudget_pos; positivity)
    linarith
  have hrew_eps : ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
      epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale scale (vecToWord s) =
      epsSlack * ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
        priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale scale (vecToWord s) := by
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hrew_eps]
  have hcancel : gBudget * (1 + 1 / 1000000) * epsSlack = gBudget := by unfold epsSlack; ring
  have hmul_eps := mul_le_mul_of_nonneg_right hmain epsSlack_pos.le
  have hL : gBudget * (epsSlack * ∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
      priceCoeff k (bitsRev (vecToWord v)) * sub.nodeScale scale (vecToWord v)) ≤
      gBudget * sub.splitScale scale := by
    have hR : gBudget * (1 + 1 / 1000000) * sub.splitScale scale * epsSlack = gBudget * sub.splitScale scale := by
      calc gBudget * (1 + 1 / 1000000) * sub.splitScale scale * epsSlack
          = (gBudget * (1 + 1 / 1000000) * epsSlack) * sub.splitScale scale := by ring
        _ = gBudget * sub.splitScale scale := by rw [hcancel]
    linarith
  exact le_of_mul_le_mul_left hL gBudget_pos

/-! ## 4. Subtree Restriction to `S_b = S ∩ M.atomSet (Nat.sqrt b + 2)` -/

/-- Restrict a row `y : Fin S.card → Bool` along an inclusion `S₀ ⊆ S`. -/
noncomputable def restrictRow {S₀ S : Finset ℕ} (hsub : S₀ ⊆ S) (y : Fin S.card → Bool) :
    Fin S₀.card → Bool :=
  fun k => y (idxOfAtom S (atomOf S₀ k) (hsub (atomOf_mem S₀ k)))

/-- Restrict a `PrefixTree S.card` whose split scale is `≤ J₀^2` to `S ∩ M.atomSet J₀`. -/
noncomputable def restrictTree (M : AtomModel) {J J₀ : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (T : PrefixTree S.card) (hV : T.Valid (scaleOf M S))
    (hbound : T.splitScale (scaleOf M S) ≤ (J₀ : ℝ) ^ 2) :
    PrefixTree (S ∩ M.atomSet J₀).card :=
  match T, hV, hbound with
  | .leaf y, _, _ => .leaf (restrictRow Finset.inter_subset_left y)
  | .node i rows l r, hV, hbound =>
    have hai : atomOf S i ∈ S ∩ M.atomSet J₀ := by
      refine Finset.mem_inter.mpr ⟨atomOf_mem S i, ?_⟩
      obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp (hSU (atomOf_mem S i))
      have hj_lt : j < J₀ := by
        by_contra hge; push Not at hge
        have hlo := ((M.shellAtoms_spec j (atomOf S i)).mp haj).2.1
        have hsq : (J₀ : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
          nlinarith
        dsimp only [PrefixTree.splitScale, scaleOf] at hbound; linarith
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, haj⟩
    let i₀ : Fin (S ∩ M.atomSet J₀).card := idxOfAtom (S ∩ M.atomSet J₀) (atomOf S i) hai
    let l₀ := restrictTree M hSU l hV.2.2.2.2.2.2.2.1 (le_trans (le_of_lt hV.2.2.2.2.2.1) hbound)
    let r₀ := restrictTree M hSU r hV.2.2.2.2.2.2.2.2 (le_trans (le_of_lt hV.2.2.2.2.2.2.1) hbound)
    .node i₀ (rows.image (restrictRow Finset.inter_subset_left)) l₀ r₀

lemma restrictTree_spec (M : AtomModel) {J J₀ : ℕ} {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (T : PrefixTree S.card) (hV : T.Valid (scaleOf M S))
    (hbound : T.splitScale (scaleOf M S) ≤ (J₀ : ℝ) ^ 2) :
    let S₀ := S ∩ M.atomSet J₀
    let T₀ := restrictTree M hSU T hV hbound
    T₀.allRows = T.allRows.image (restrictRow Finset.inter_subset_left) ∧
    T₀.splitScale (scaleOf M S₀) = T.splitScale (scaleOf M S) ∧
    T₀.Valid (scaleOf M S₀) ∧
    (∀ w : List Bool, T₀.nodeScale (scaleOf M S₀) w = T.nodeScale (scaleOf M S) w) := by
  induction T with
  | leaf y =>
    refine ⟨by simp [restrictTree, PrefixTree.allRows], rfl, trivial, fun w => ?_⟩
    have hfl : ∀ (u : List Bool) (x : Fin S.card → Bool),
        (PrefixTree.leaf x).followRev u = if u = [] then some (.leaf x) else none := by
      intro u x; induction u with
      | nil => rfl
      | cons b u' ih => simp [PrefixTree.followRev, PrefixTree.child, ih]
    have hfl₀ : ∀ (u : List Bool) (x : Fin (S ∩ M.atomSet J₀).card → Bool),
        (PrefixTree.leaf x).followRev u = if u = [] then some (.leaf x) else none := by
      intro u x; induction u with
      | nil => rfl
      | cons b u' ih => simp [PrefixTree.followRev, PrefixTree.child, ih]
    simp only [restrictTree, PrefixTree.nodeScale, hfl, hfl₀]
    split_ifs <;> rfl
  | node i rows l r ihl ihr =>
    rcases hV with ⟨hrows, hdisj, ⟨val, hlval, hrval⟩, hagree, hlr, hlsc, hrsc, hlV, hrV⟩
    obtain ⟨hl_rows, hl_sc, hl_V, hl_ns⟩ := ihl hlV (le_trans (le_of_lt hlsc) hbound)
    obtain ⟨hr_rows, hr_sc, hr_V, hr_ns⟩ := ihr hrV (le_trans (le_of_lt hrsc) hbound)
    set S₀ := S ∩ M.atomSet J₀
    have hai : atomOf S i ∈ S₀ := by
      refine Finset.mem_inter.mpr ⟨atomOf_mem S i, ?_⟩
      obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp (hSU (atomOf_mem S i))
      have hj_lt : j < J₀ := by
        by_contra hge; push Not at hge
        have hlo := ((M.shellAtoms_spec j (atomOf S i)).mp haj).2.1
        have hsq : (J₀ : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
          nlinarith
        dsimp only [PrefixTree.splitScale, scaleOf] at hbound; linarith
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, haj⟩
    let i₀ : Fin S₀.card := idxOfAtom S₀ (atomOf S i) hai
    have hi₀_at : atomOf S₀ i₀ = atomOf S i := atomOf_idxOfAtom S₀ hai
    have hidx_i₀ : idxOfAtom S (atomOf S₀ i₀) (Finset.inter_subset_left (atomOf_mem S₀ i₀)) = i :=
      (atomOf_strictMono S).injective (by rw [atomOf_idxOfAtom S, hi₀_at])
    have hsc_eq : scaleOf M S₀ i₀ = scaleOf M S i := by unfold scaleOf; rw [hi₀_at]
    have hrows_eq : (restrictTree M hSU (.node i rows l r) ⟨hrows, hdisj, ⟨val, hlval, hrval⟩, hagree, hlr, hlsc, hrsc, hlV, hrV⟩ hbound).allRows =
        rows.image (restrictRow Finset.inter_subset_left) := rfl
    have hsp_eq : (restrictTree M hSU (.node i rows l r) ⟨hrows, hdisj, ⟨val, hlval, hrval⟩, hagree, hlr, hlsc, hrsc, hlV, hrV⟩ hbound).splitScale (scaleOf M S₀) =
        scaleOf M S i := by simpa [restrictTree, PrefixTree.splitScale] using hsc_eq
    have hV₀ : (restrictTree M hSU (.node i rows l r) ⟨hrows, hdisj, ⟨val, hlval, hrval⟩, hagree, hlr, hlsc, hrsc, hlV, hrV⟩ hbound).Valid (scaleOf M S₀) := by
      dsimp only [restrictTree, PrefixTree.Valid]
      refine ⟨by rw [hl_rows, hr_rows, hrows, Finset.image_union], ?_, ⟨val, ?_, ?_⟩, ?_, ?_, ?_, ?_, hl_V, hr_V⟩
      · rw [hl_rows, hr_rows, Finset.disjoint_left]
        intro x hxL hxR
        obtain ⟨yL, hyL, rfl⟩ := Finset.mem_image.mp hxL
        obtain ⟨yR, hyR, heq⟩ := Finset.mem_image.mp hxR
        have h1 : restrictRow Finset.inter_subset_left yL i₀ = val := by
          unfold restrictRow; rw [hidx_i₀]; exact hlval yL hyL
        have h2 : restrictRow Finset.inter_subset_left yR i₀ = !val := by
          unfold restrictRow; rw [hidx_i₀]; exact hrval yR hyR
        have h3 : restrictRow Finset.inter_subset_left yR i₀ = restrictRow Finset.inter_subset_left yL i₀ :=
          congrFun heq i₀
        rw [h1, h2] at h3; cases val <;> simp at h3
      · intro x hx; rw [hl_rows] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        unfold restrictRow; rw [hidx_i₀]; exact hlval y hy
      · intro x hx; rw [hr_rows] at hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        unfold restrictRow; rw [hidx_i₀]; exact hrval y hy
      · intro x₁ hx₁ x₂ hx₂ k₀ hk₀
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
        have hlt_atom : atomOf S i < atomOf S₀ k₀ := by
          rw [← hi₀_at]; exact atomOf_strictMono S₀ hk₀
        have hlt_idx : i < idxOfAtom S (atomOf S₀ k₀) (Finset.inter_subset_left (atomOf_mem S₀ k₀)) :=
          (atomOf_strictMono S).lt_iff_lt.mp (by rwa [atomOf_idxOfAtom S])
        exact hagree y₁ hy₁ y₂ hy₂ _ hlt_idx
      · rw [hl_sc, hr_sc]; exact hlr
      · rw [hl_sc, hsc_eq]; exact hlsc
      · rw [hr_sc, hsc_eq]; exact hrsc
    refine ⟨hrows_eq, hsp_eq, hV₀, fun w => ?_⟩
    induction w using List.reverseRecOn with
    | nil => simpa [PrefixTree.nodeScale, PrefixTree.followRev, PrefixTree.splitScale, S₀] using hsp_eq
    | append_singleton w' b _ =>
      have hrewL : ∀ (L' : ℕ) (T' : PrefixTree L') (u : List Bool) (c : Bool),
          T'.followRev (u ++ [c]) = (T'.child c).bind (fun sub' => sub'.followRev u) := by
        intro L' T' u c
        rw [PrefixTree.followRev_append]
        cases hch : T'.child c <;> simp [PrefixTree.followRev, hch]
      dsimp only [PrefixTree.nodeScale]
      rw [hrewL, hrewL]
      cases b with
      | false => simpa [restrictTree, PrefixTree.child, PrefixTree.nodeScale] using hl_ns w'
      | true => simpa [restrictTree, PrefixTree.child, PrefixTree.nodeScale] using hr_ns w'

/-- Local slack for ANY valid subtree `sub` of `PrefixTree S.card` (`S ⊆ M.atomSet J`) whose
split scale lies in `[b, b + 1)` with `b ≥ B_loc`, assuming only `GoodBin M b (S ∩ M.atomSet (Nat.sqrt b + 2))`. -/
theorem local_slack_of_good_bin_inter (M : AtomModel) {J b : ℕ} (hb : B_loc ≤ b)
    {S : Finset ℕ} (hSU : S ⊆ M.atomSet J)
    (hgood : GoodBin M b (S ∩ M.atomSet (Nat.sqrt b + 2)))
    {sub : PrefixTree S.card} (hV : sub.Valid (scaleOf M S))
    (hnear : ∀ y₁ ∈ sub.allRows, ∀ y₂ ∈ sub.allRows,
      |(∑ k : Fin S.card, if y₁ k then M.weight (atomOf S k) else 0) -
       (∑ k : Fin S.card, if y₂ k then M.weight (atomOf S k) else 0)| ≤ 1)
    (ht_lo : (b : ℝ) ≤ sub.splitScale (scaleOf M S))
    (ht_hi : sub.splitScale (scaleOf M S) < (b : ℝ) + 1) :
    ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
      epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale (scaleOf M S) (vecToWord s) ≤
      sub.splitScale (scaleOf M S) := by
  let J₀ := Nat.sqrt b + 2
  have hbound : sub.splitScale (scaleOf M S) ≤ (J₀ : ℝ) ^ 2 := by
    have h1 : b + 1 ≤ J₀ ^ 2 := by have := Nat.lt_succ_sqrt b; dsimp only [J₀]; nlinarith
    have h1R : (b : ℝ) + 1 ≤ (J₀ : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  let S₀ := S ∩ M.atomSet J₀
  let sub₀ := restrictTree M hSU sub hV hbound
  obtain ⟨hrows₀, hsp₀, hV₀, hns₀⟩ := restrictTree_spec M hSU sub hV hbound
  have hnear₀ : ∀ x₁ ∈ sub₀.allRows, ∀ x₂ ∈ sub₀.allRows,
      |(∑ k : Fin S₀.card, if x₁ k then M.weight (atomOf S₀ k) else 0) -
       (∑ k : Fin S₀.card, if x₂ k then M.weight (atomOf S₀ k) else 0)| ≤ 1 := by
    intro x₁ hx₁ x₂ hx₂
    rw [hrows₀] at hx₁ hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
    have hdiff_eq :
        (∑ k : Fin S₀.card, if restrictRow Finset.inter_subset_left y₁ k then M.weight (atomOf S₀ k) else 0) -
        (∑ k : Fin S₀.card, if restrictRow Finset.inter_subset_left y₂ k then M.weight (atomOf S₀ k) else 0) =
        (∑ k : Fin S.card, if y₁ k then M.weight (atomOf S k) else 0) -
        (∑ k : Fin S.card, if y₂ k then M.weight (atomOf S k) else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      let emb : Fin S₀.card ↪ Fin S.card :=
        ⟨fun k => idxOfAtom S (atomOf S₀ k) (Finset.inter_subset_left (atomOf_mem S₀ k)),
         fun k₁ k₂ heq => by
           have := congrArg (atomOf S) heq
           rw [atomOf_idxOfAtom S, atomOf_idxOfAtom S] at this
           exact (atomOf_strictMono (S ∩ M.atomSet J₀)).injective this⟩
      have hemb : ∀ k : Fin S₀.card,
          emb k = idxOfAtom S (atomOf S₀ k) (Finset.inter_subset_left (atomOf_mem S₀ k)) := fun _ => rfl
      have h1 : ∑ k : Fin S₀.card,
            ((if restrictRow Finset.inter_subset_left y₁ k then M.weight (atomOf S₀ k) else 0) -
             (if restrictRow Finset.inter_subset_left y₂ k then M.weight (atomOf S₀ k) else 0)) =
          ∑ k ∈ Finset.univ.image emb,
            ((if y₁ k then M.weight (atomOf S k) else 0) - (if y₂ k then M.weight (atomOf S k) else 0)) := by
        rw [Finset.sum_image (fun x _ y _ h => emb.injective h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hemb k, atomOf_idxOfAtom S]; rfl
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
      have hak_not : atomOf S k ∉ M.atomSet J₀ := by
        intro hmem
        have hS0 : atomOf S k ∈ S₀ := Finset.mem_inter.mpr ⟨atomOf_mem S k, hmem⟩
        apply hk_not
        refine Finset.mem_image.mpr ⟨idxOfAtom S₀ (atomOf S k) hS0, Finset.mem_univ _, ?_⟩
        rw [hemb]
        exact (atomOf_strictMono S).injective (by rw [atomOf_idxOfAtom S, atomOf_idxOfAtom S₀])
      have hsc_gt : sub.splitScale (scaleOf M S) < scaleOf M S k := by
        obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp (hSU (atomOf_mem S k))
        have hj_ge : J₀ ≤ j := by
          by_contra hlt; push Not at hlt
          exact hak_not (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hlt, haj⟩)
        have hlo := ((M.shellAtoms_spec j (atomOf S k)).mp haj).2.1
        have hsq : (J₀ : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
          nlinarith
        dsimp only [scaleOf]; linarith
      have hy_eq : y₁ k = y₂ k := by
        cases sub with
        | leaf y =>
          have e1 : y₁ = y := Finset.mem_singleton.mp hy₁
          have e2 : y₂ = y := Finset.mem_singleton.mp hy₂
          rw [e1, e2]
        | node idx rows l r =>
          have hlt_idx : idx < k := (scaleOf_strictMono M hSU).lt_iff_lt.mp hsc_gt
          exact hV.2.2.2.1 y₁ hy₁ y₂ hy₂ k hlt_idx
      rw [hy_eq, sub_self]
    rw [hdiff_eq]; exact hnear y₁ hy₁ y₂ hy₂
  have hloc := local_slack_of_good_bin M hb Finset.inter_subset_right hgood hV₀ hnear₀
    (by rwa [hsp₀]) (by rwa [hsp₀])
  rw [hsp₀] at hloc
  dsimp only [sub₀, S₀, J₀] at hloc hns₀
  simpa only [hns₀] using hloc

/-! ## 5. Universal Concentration Exponential Tail for Any `AtomModel` -/

/-- Good-bin exponential tail: `ℙ(¬ GoodBin M b S) ≤ C_gb * exp(-c_gb * b)` for all `b ≥ 1`. -/
theorem goodBin_exp_tail (M : AtomModel) :
    ∃ C_gb > 0, ∃ c_gb > 0, ∀ b : ℕ, 1 ≤ b →
      let J := Nat.sqrt b + 2
      let U := M.atomSet J
      ∑ S ∈ U.powerset.filter (fun S => ¬ GoodBin M b S), bernoulliWeight M.prob U S ≤
        C_gb * Real.exp (-c_gb * (b : ℝ)) := by
  obtain ⟨C1, hC1, c1, hc1, h1⟩ := shell_concentration_exp_tail M deltaShell_pos
  obtain ⟨C2, hC2, c2, hc2, h2⟩ := pivot_entropy_exp_tail M (Mmax := 128) (by omega) deltaPivot_pos
  refine ⟨C1 + C2, by positivity, min c1 c2, lt_min hc1 hc2, fun b hb => ?_⟩
  intro J U
  let E1 := U.powerset.filter (fun S =>
    deltaShell * (b : ℝ) < ∑ j ∈ Finset.range J, |((S ∩ M.shellAtoms j).card : ℝ) - (2 * (j : ℝ) + 1)|)
  let E2 := U.powerset.filter (BadPivotEvent M 128 deltaPivot b)
  have hsub : U.powerset.filter (fun S => ¬ GoodBin M b S) ⊆ E1 ∪ E2 := by
    intro S hS
    have ⟨hSU, hng⟩ := Finset.mem_filter.mp hS
    unfold GoodBin at hng
    rw [not_and_or, not_le, not_not] at hng
    rcases hng with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSU, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSU, h⟩)
  have hnn : ∀ S, 0 ≤ bernoulliWeight M.prob U S := fun S =>
    bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
  calc ∑ S ∈ U.powerset.filter (fun S => ¬ GoodBin M b S), bernoulliWeight M.prob U S
      ≤ ∑ S ∈ E1 ∪ E2, bernoulliWeight M.prob U S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hnn S
    _ ≤ (∑ S ∈ E1, bernoulliWeight M.prob U S) + ∑ S ∈ E2, bernoulliWeight M.prob U S := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := E1 ∩ E2) (fun S _ => hnn S)]
    _ ≤ C1 * Real.exp (-c1 * (b : ℝ)) + C2 * Real.exp (-c2 * (b : ℝ)) := add_le_add (h1 b hb) (h2 b hb)
    _ ≤ C1 * Real.exp (-min c1 c2 * (b : ℝ)) + C2 * Real.exp (-min c1 c2 * (b : ℝ)) := by
        have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
        refine add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_left c1 c2])) hC1.le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right c1 c2])) hC2.le)
    _ = (C1 + C2) * Real.exp (-min c1 c2 * (b : ℝ)) := by ring

/-- Multi-bin good event `AllGoodBins M T_cut B_top S`: every bin `b ∈ [T_cut, B_top]` is good
for `S ∩ M.atomSet (Nat.sqrt b + 2)`. -/
def AllGoodBins (M : AtomModel) (T_cut B_top : ℕ) (S : Finset ℕ) : Prop :=
  ∀ b ∈ Finset.Icc T_cut B_top, GoodBin M b (S ∩ M.atomSet (Nat.sqrt b + 2))

/-- Exponential tail of `¬ AllGoodBins M T_cut B_top S` on `U = M.atomSet J`. -/
theorem allGoodBins_exp_tail (M : AtomModel) :
    ∃ C_all > 0, ∃ c_all > 0, ∀ (T_cut B_top J : ℕ), 1 ≤ T_cut → Nat.sqrt B_top + 2 ≤ J →
      let U := M.atomSet J
      ∑ S ∈ U.powerset.filter (fun S => ¬ AllGoodBins M T_cut B_top S), bernoulliWeight M.prob U S ≤
        C_all * Real.exp (-c_all * (T_cut : ℝ)) := by
  obtain ⟨C_gb, hCgb, c_gb, hcgb, hgb⟩ := goodBin_exp_tail M
  have h1sub : 0 < 1 - Real.exp (-c_gb) := by
    have : Real.exp (-c_gb) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hcgb)
    linarith
  refine ⟨C_gb / (1 - Real.exp (-c_gb)), div_pos hCgb h1sub, c_gb, hcgb, fun T_cut B_top J hT hJ => ?_⟩
  intro U
  have hnn : ∀ S, 0 ≤ bernoulliWeight M.prob U S := fun S =>
    bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
  have hcov : U.powerset.filter (fun S => ¬ AllGoodBins M T_cut B_top S) ⊆
      (Finset.Icc T_cut B_top).biUnion fun b =>
        U.powerset.filter (fun S => ¬ GoodBin M b (S ∩ M.atomSet (Nat.sqrt b + 2))) := by
    intro S hS
    have ⟨hSU, hna⟩ := Finset.mem_filter.mp hS
    unfold AllGoodBins at hna; push Not at hna
    obtain ⟨b, hb, hnb⟩ := hna
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hSU, hnb⟩⟩
  have hbi : ∀ (s : Finset ℕ) (t : ℕ → Finset (Finset ℕ)),
      ∑ S ∈ s.biUnion t, bernoulliWeight M.prob U S ≤
        ∑ b ∈ s, ∑ S ∈ t b, bernoulliWeight M.prob U S := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun : ∑ S ∈ t a ∪ s.biUnion t, bernoulliWeight M.prob U S ≤
          (∑ S ∈ t a, bernoulliWeight M.prob U S) + ∑ S ∈ s.biUnion t, bernoulliWeight M.prob U S := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (fun S _ => hnn S)]
      linarith
  have hgeom : ∑ b ∈ Finset.Icc T_cut B_top, Real.exp (-c_gb * (b : ℝ)) ≤
      Real.exp (-c_gb * (T_cut : ℝ)) / (1 - Real.exp (-c_gb)) := by
    by_cases hTB : T_cut ≤ B_top
    · let r := Real.exp (-c_gb)
      have hr_nn : 0 ≤ r := (Real.exp_pos _).le
      have hr_lt1 : r < 1 := by simpa [r] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hcgb)
      have hrew : ∑ b ∈ Finset.Icc T_cut B_top, Real.exp (-c_gb * (b : ℝ)) =
          Real.exp (-c_gb * (T_cut : ℝ)) * ∑ k ∈ Finset.range (B_top - T_cut + 1), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => b - T_cut) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc] at hb; exact Finset.mem_range.mpr (by omega)
        · intro b₁ hb₁ b₂ hb₂ heq; simp only [Finset.mem_Icc] at hb₁ hb₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨T_cut + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb; simp only [Finset.mem_Icc] at hb
          have hpow : r ^ (b - T_cut) = Real.exp (-c_gb * ((b - T_cut : ℕ) : ℝ)) := by
            dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hpow, ← Real.exp_add]; congr 1
          rw [Nat.cast_sub hb.1]; ring
      rw [hrew, geom_sum_eq (ne_of_lt hr_lt1)]
      have hfrac : (r ^ (B_top - T_cut + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
        have h1 : (r ^ (B_top - T_cut + 1) - 1) / (r - 1) = (1 - r ^ (B_top - T_cut + 1)) / (1 - r) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (B_top - T_cut + 1)]) (by linarith)
      calc Real.exp (-c_gb * (T_cut : ℝ)) * ((r ^ (B_top - T_cut + 1) - 1) / (r - 1))
          ≤ Real.exp (-c_gb * (T_cut : ℝ)) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
        _ = Real.exp (-c_gb * (T_cut : ℝ)) / (1 - Real.exp (-c_gb)) := by ring
    · have hemp : Finset.Icc T_cut B_top = ∅ := Finset.Icc_eq_empty hTB
      rw [hemp, Finset.sum_empty]
      exact div_nonneg (Real.exp_pos _).le h1sub.le
  calc ∑ S ∈ U.powerset.filter (fun S => ¬ AllGoodBins M T_cut B_top S), bernoulliWeight M.prob U S
      ≤ ∑ b ∈ Finset.Icc T_cut B_top,
          ∑ S ∈ U.powerset.filter (fun S => ¬ GoodBin M b (S ∩ M.atomSet (Nat.sqrt b + 2))),
            bernoulliWeight M.prob U S :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun S _ _ => hnn S).trans (hbi _ _)
    _ = ∑ b ∈ Finset.Icc T_cut B_top,
          ∑ S₀ ∈ (M.atomSet (Nat.sqrt b + 2)).powerset.filter (fun S₀ => ¬ GoodBin M b S₀),
            bernoulliWeight M.prob (M.atomSet (Nat.sqrt b + 2)) S₀ := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hJb : Nat.sqrt b + 2 ≤ J := by
          have := Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hb).2; omega
        have hsubU : M.atomSet (Nat.sqrt b + 2) ⊆ U :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hJb)
        exact sum_bernoulliWeight_inter M.prob hsubU (fun S₀ => ¬ GoodBin M b S₀)
    _ ≤ ∑ b ∈ Finset.Icc T_cut B_top, C_gb * Real.exp (-c_gb * (b : ℝ)) :=
        Finset.sum_le_sum fun b hb => hgb b (le_trans hT (Finset.mem_Icc.mp hb).1)
    _ = C_gb * ∑ b ∈ Finset.Icc T_cut B_top, Real.exp (-c_gb * (b : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C_gb * (Real.exp (-c_gb * (T_cut : ℝ)) / (1 - Real.exp (-c_gb))) :=
        mul_le_mul_of_nonneg_left hgeom hCgb.le
    _ = (C_gb / (1 - Real.exp (-c_gb))) * Real.exp (-c_gb * (T_cut : ℝ)) := by ring

/-- Maximum cardinality of a family `Y ⊆ S.powerset` whose subset weights all lie within
distance `1` of one another (`|sum A - sum B| ≤ 1`). -/
def NearUnitFamily (M : AtomModel) (Y : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ Y, ∀ B ∈ Y, |(∑ a ∈ A, M.weight a) - (∑ b ∈ B, M.weight b)| ≤ 1

noncomputable def unitIntervalConcentration (M : AtomModel) (S : Finset ℕ) : ℕ :=
  (S.powerset.powerset.filter (NearUnitFamily M)).sup Finset.card

lemma unitIntervalConcentration_ge_one (M : AtomModel) (S : Finset ℕ) :
    1 ≤ unitIntervalConcentration M S := by
  have hmem : ({∅} : Finset (Finset ℕ)) ∈ S.powerset.powerset.filter (NearUnitFamily M) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun A hA B hB => ?_⟩
    · intro A hA; rw [Finset.mem_singleton.mp hA]; exact Finset.empty_mem_powerset S
    · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]; norm_num
  simpa [unitIntervalConcentration] using Finset.le_sup (f := Finset.card) hmem

lemma exists_max_unitInterval_family (M : AtomModel) (S : Finset ℕ) :
    ∃ Y ⊆ S.powerset, NearUnitFamily M Y ∧ Y.card = unitIntervalConcentration M S := by
  let F := S.powerset.powerset.filter (NearUnitFamily M)
  have hne : F.Nonempty := by
    refine ⟨{∅}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun A hA B hB => ?_⟩⟩
    · intro A hA; rw [Finset.mem_singleton.mp hA]; exact Finset.empty_mem_powerset S
    · rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]; norm_num
  obtain ⟨Y, hYF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  have ⟨hYp, hnear⟩ := Finset.mem_filter.mp hYF
  exact ⟨Y, Finset.mem_powerset.mp hYp, hnear, hmax.symm⟩

private lemma followRev_allRows_subset {L : ℕ} {scale : Fin L → ℝ} :
    ∀ (w : List Bool) (T sub : PrefixTree L),
      T.Valid scale → T.followRev w = some sub → sub.allRows ⊆ T.allRows := by
  intro w
  induction w with
  | nil => intro T sub _ h; simp [PrefixTree.followRev] at h; subst h; exact Subset.rfl
  | cons b w' ih =>
    intro T sub hVT h
    simp only [PrefixTree.followRev, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hmid, hch⟩ := h
    have hmidV := PrefixTree.followRev_valid hVT w' hmid
    have hsub_mid : sub.allRows ⊆ mid.allRows := by
      cases mid with
      | leaf _ => simp [PrefixTree.child] at hch
      | node _ _ l r =>
        cases b with
        | false =>
          simp [PrefixTree.child] at hch; subst hch
          rw [PrefixTree.allRows, hmidV.1]; exact Finset.subset_union_left
        | true =>
          simp [PrefixTree.child] at hch; subst hch
          rw [PrefixTree.allRows, hmidV.1]; exact Finset.subset_union_right
    exact hsub_mid.trans (ih T mid hVT hmid)

set_option maxHeartbeats 400000 in
/-- Deterministic pruning + prefix-tree bound on the good event `AllGoodBins M T_cut B_top S_max`. -/
private lemma model_concentration_good_bound (M : AtomModel)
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
    {B T_cut B_top J_max : ℕ} (hB : 1 ≤ B) (hT_ge : B_loc ≤ T_cut) (hT1 : 1 ≤ T_cut)
    (hBtop_J : (Nat.sqrt B + 2) ^ 2 ≤ B_top) (hBtop_T : T_cut ≤ B_top)
    {t : ℝ} (hTcut_le : (T_cut : ℝ) ≤ t / 20) (hlogC : Real.log (1 + 9 * C_tree) ≤ t / 10)
    {S_max : Finset ℕ} (hSmax_U : S_max ⊆ M.atomSet J_max)
    (hall_good : AllGoodBins M T_cut B_top S_max) :
    (unitIntervalConcentration M (S_max ∩ M.atomSet (Nat.sqrt B + 2)) : ℝ) ≤
      Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by
  let J := Nat.sqrt B + 2
  let U := M.atomSet J
  let C_fac : ℝ := 1 + 9 * C_tree
  have hCfac_gt1 : 1 < C_fac := by dsimp only [C_fac]; linarith
  set S := S_max ∩ U
  have hSSmax : S ⊆ S_max := Finset.inter_subset_left
  have hSU : S ⊆ U := Finset.inter_subset_right
  obtain ⟨Y_set, hYsub, hYnear, hYcard⟩ := exists_max_unitInterval_family M S
  rw [← hYcard]
  let J_cut := Nat.sqrt T_cut + 2
  let S_low := S ∩ M.atomSet J_cut
  let S_hi := S \ S_low
  have hT_in : T_cut ∈ Finset.Icc T_cut B_top := Finset.mem_Icc.mpr ⟨le_rfl, hBtop_T⟩
  have hSlow_card : S_low.card ≤ 2 * J_cut ^ 2 := by
    have hsub_low : S_low ⊆ S_max ∩ M.atomSet J_cut := fun x hx => Finset.mem_inter.mpr ⟨hSSmax (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
    exact (Finset.card_le_card hsub_low).trans
      (card_le_two_sq_of_goodBin hT1 Finset.inter_subset_right (hall_good T_cut hT_in))
  let Y_hi := Y_set.image (fun A => A ∩ S_hi)
  have hY_le_fib : Y_set.card ≤ Y_hi.card * 2 ^ S_low.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun A => A ∩ S_hi) (t := Y_hi)
      (fun A hA => Finset.mem_image.mpr ⟨A, hA, rfl⟩)]
    calc ∑ H ∈ Y_hi, (Y_set.filter fun A => A ∩ S_hi = H).card
        ≤ ∑ _H ∈ Y_hi, 2 ^ S_low.card := by
          refine Finset.sum_le_sum fun H _ => ?_
          have hinj : Set.InjOn (fun A => A ∩ S_low) ↑(Y_set.filter fun A => A ∩ S_hi = H) := by
            intro A₁ hA₁ A₂ hA₂ heq
            have ⟨hA1Y, hH1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)
            have ⟨hA2Y, hH2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)
            have hA1S : A₁ ⊆ S := Finset.mem_powerset.mp (hYsub hA1Y)
            have hA2S : A₂ ⊆ S := Finset.mem_powerset.mp (hYsub hA2Y)
            have hS_un : S_low ∪ S_hi = S := Finset.union_sdiff_of_subset Finset.inter_subset_left
            calc A₁ = A₁ ∩ S := (Finset.inter_eq_left.mpr hA1S).symm
              _ = (A₁ ∩ S_low) ∪ (A₁ ∩ S_hi) := by rw [← hS_un, Finset.inter_union_distrib_left]
              _ = (A₂ ∩ S_low) ∪ (A₂ ∩ S_hi) := by dsimp only at heq; rw [heq, hH1, hH2]
              _ = A₂ ∩ S := by rw [← Finset.inter_union_distrib_left, hS_un]
              _ = A₂ := Finset.inter_eq_left.mpr hA2S
          have hmap : (Y_set.filter fun A => A ∩ S_hi = H).image (fun A => A ∩ S_low) ⊆ S_low.powerset := by
            intro X hX; obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hX
            exact Finset.mem_powerset.mpr Finset.inter_subset_right
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hmap).trans (by rw [Finset.card_powerset])
      _ = Y_hi.card * 2 ^ S_low.card := by rw [Finset.sum_const, smul_eq_mul]
  have hYhi_bound : (Y_hi.card : ℝ) ≤ C_fac * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by
    by_cases hYhi1 : Y_hi.card ≤ 1
    · have h1 : (Y_hi.card : ℝ) ≤ 1 := by exact_mod_cast hYhi1
      have h2 : (1 : ℝ) ≤ (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) :=
        Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB]) (by norm_num)
      nlinarith
    · have hex_rep : ∀ H ∈ Y_hi, ∃ A ∈ Y_set, A ∩ S_hi = H := fun H hH => Finset.mem_image.mp hH
      let repA : Y_hi → Finset ℕ := fun H => (hex_rep H.1 H.2).choose
      let indOf : Finset ℕ → (Fin S_max.card → Bool) := fun A k => decide (atomOf S_max k ∈ A)
      let Y_rep : Finset (Fin S_max.card → Bool) := Y_hi.attach.image (fun H => indOf (repA H))
      have hrep_inj : Function.Injective (fun H : Y_hi => indOf (repA H)) := by
        intro H₁ H₂ heq
        apply Subtype.ext
        rw [← (hex_rep H₁.1 H₁.2).choose_spec.2, ← (hex_rep H₂.1 H₂.2).choose_spec.2]
        ext a; simp only [Finset.mem_inter]
        refine and_congr_left fun ha_hi => ?_
        have haSmax : a ∈ S_max := hSSmax (Finset.mem_sdiff.mp ha_hi).1
        have hk := congrFun heq (idxOfAtom S_max a haSmax)
        dsimp only [indOf] at hk; rw [atomOf_idxOfAtom S_max haSmax] at hk
        simpa using hk
      have hYrep_card : Y_rep.card = Y_hi.card := by
        rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
      have hYrep_ne : Y_rep.Nonempty := Finset.card_pos.mp (by omega)
      have hYrep_near : ∀ y₁ ∈ Y_rep, ∀ y₂ ∈ Y_rep,
          |(∑ k : Fin S_max.card, if y₁ k then M.weight (atomOf S_max k) else 0) -
           (∑ k : Fin S_max.card, if y₂ k then M.weight (atomOf S_max k) else 0)| ≤ 1 := by
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨H₁, _, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨H₂, _, rfl⟩ := Finset.mem_image.mp hy₂
        have hsum_ind : ∀ (A : Finset ℕ), A ⊆ S_max →
            (∑ k : Fin S_max.card, if indOf A k then M.weight (atomOf S_max k) else 0) = ∑ a ∈ A, M.weight a := by
          intro A hAS
          have h1 : ∑ k : Fin S_max.card, (if decide (atomOf S_max k ∈ A) = true then M.weight (atomOf S_max k) else 0) =
              ∑ a ∈ S_max, if a ∈ A then M.weight a else 0 := by
            refine Finset.sum_bij (fun k _ => atomOf S_max k) (fun k _ => atomOf_mem S_max k)
              (fun _ _ _ _ h => (atomOf_strictMono S_max).injective h)
              (fun a ha => ⟨idxOfAtom S_max a ha, Finset.mem_univ _, atomOf_idxOfAtom S_max ha⟩)
              (fun k _ => by simp)
          rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAS]
        have hA1 := (hex_rep H₁.1 H₁.2).choose_spec.1
        have hA2 := (hex_rep H₂.1 H₂.2).choose_spec.1
        rw [hsum_ind _ ((Finset.mem_powerset.mp (hYsub hA1)).trans hSSmax),
            hsum_ind _ ((Finset.mem_powerset.mp (hYsub hA2)).trans hSSmax)]
        exact hYnear _ hA1 _ hA2
      let T := PrefixTree.build (scaleOf M S_max) Y_rep hYrep_ne
      obtain ⟨hT_rows, hT_V, _⟩ := PrefixTree.build_spec (scaleOf_pos M hSmax_U) (scaleOf_strictMono M hSmax_U) Y_rep hYrep_ne
      have hT_split_le : T.splitScale (scaleOf M S_max) ≤ (J : ℝ) ^ 2 := by
        cases hT : T with
        | leaf _ => simp [PrefixTree.splitScale]
        | node idx rows l r =>
          have hVT' : (PrefixTree.node idx rows l r).Valid (scaleOf M S_max) := hT ▸ hT_V
          have hT_rows' : (PrefixTree.node idx rows l r).allRows = Y_rep := hT ▸ hT_rows
          rcases hVT' with ⟨hrows, _, ⟨val, hlval, hrval⟩, _, _, _, _, hlV, hrV⟩
          have hyL_rows : l.pickRep ∈ Y_rep := by
            rw [← hT_rows', PrefixTree.allRows, hrows]; exact Finset.mem_union_left _ (PrefixTree.pickRep_mem hlV)
          have hyR_rows : r.pickRep ∈ Y_rep := by
            rw [← hT_rows', PrefixTree.allRows, hrows]; exact Finset.mem_union_right _ (PrefixTree.pickRep_mem hrV)
          obtain ⟨H₁, _, hE1⟩ := Finset.mem_image.mp hyL_rows
          obtain ⟨H₂, _, hE2⟩ := Finset.mem_image.mp hyR_rows
          have hdiff_idx : indOf (repA H₁) idx ≠ indOf (repA H₂) idx := by
            rw [hE1, hE2, hlval _ (PrefixTree.pickRep_mem hlV), hrval _ (PrefixTree.pickRep_mem hrV)]
            cases val <;> simp
          have ha_in_S : atomOf S_max idx ∈ S := by
            by_contra hnotS
            have h1 : atomOf S_max idx ∉ repA H₁ := fun h => hnotS (Finset.mem_powerset.mp (hYsub (hex_rep H₁.1 H₁.2).choose_spec.1) h)
            have h2 : atomOf S_max idx ∉ repA H₂ := fun h => hnotS (Finset.mem_powerset.mp (hYsub (hex_rep H₂.1 H₂.2).choose_spec.1) h)
            apply hdiff_idx; simp [indOf, h1, h2]
          simpa [PrefixTree.splitScale, scaleOf] using M.log_weight_le_sq_of_mem_atomSet (hSU ha_in_S)
      have hT_min : ∀ (w : List Bool) (sub : PrefixTree S_max.card), T.followRev w = some sub →
          0 < sub.splitScale (scaleOf M S_max) → (T_cut : ℝ) ≤ sub.splitScale (scaleOf M S_max) := by
        intro w sub hw hpos_sub
        have hsubV := PrefixTree.followRev_valid hT_V w hw
        cases sub with
        | leaf _ => simp [PrefixTree.splitScale] at hpos_sub
        | node idx rows l r =>
          rcases hsubV with ⟨hrows, hdisj, ⟨_, _, _⟩, hagree, _, _, _, hlV, hrV⟩
          have hyL := PrefixTree.pickRep_mem hlV
          have hyR := PrefixTree.pickRep_mem hrV
          have hyL_rows : l.pickRep ∈ rows := by rw [hrows]; exact Finset.mem_union_left _ hyL
          have hyR_rows : r.pickRep ∈ rows := by rw [hrows]; exact Finset.mem_union_right _ hyR
          have hsub_rows : rows ⊆ Y_rep := by
            rw [← hT_rows]; exact followRev_allRows_subset w T (.node idx rows l r) hT_V hw
          obtain ⟨H₁, _, hE1⟩ := Finset.mem_image.mp (hsub_rows hyL_rows)
          obtain ⟨H₂, _, hE2⟩ := Finset.mem_image.mp (hsub_rows hyR_rows)
          have hne_y : l.pickRep ≠ r.pickRep := fun heq => Finset.disjoint_left.mp hdisj hyL (heq ▸ hyR)
          have hne_H : H₁.1 ≠ H₂.1 := fun h => hne_y (by rw [← hE1, ← hE2, Subtype.ext h])
          have hex_diff : ∃ a ∈ S_hi, (a ∈ repA H₁) ≠ (a ∈ repA H₂) := by
            by_contra hall_eq; push Not at hall_eq
            apply hne_H
            rw [← (hex_rep H₁.1 H₁.2).choose_spec.2, ← (hex_rep H₂.1 H₂.2).choose_spec.2]
            ext a; simp only [Finset.mem_inter]
            exact and_congr_left fun ha => by rw [hall_eq a ha]
          obtain ⟨a, ha_hi, hdiff⟩ := hex_diff
          have haS : a ∈ S := (Finset.mem_sdiff.mp ha_hi).1
          have haSmax : a ∈ S_max := hSSmax haS
          have ha_notlow : a ∉ M.atomSet J_cut := fun hm =>
            (Finset.mem_sdiff.mp ha_hi).2 (Finset.mem_inter.mpr ⟨haS, hm⟩)
          let k_a := idxOfAtom S_max a haSmax
          have hka_le : k_a ≤ idx := by
            by_contra hgt; push Not at hgt
            have heq_a := hagree l.pickRep hyL_rows r.pickRep hyR_rows k_a hgt
            rw [← hE1, ← hE2] at heq_a
            dsimp only [indOf] at heq_a; rw [atomOf_idxOfAtom S_max haSmax] at heq_a
            exact hdiff (by simpa using heq_a)
          have hsc_a : (T_cut : ℝ) ≤ scaleOf M S_max k_a := by
            obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp (hSmax_U haSmax)
            have hj_ge : J_cut ≤ j := by
              by_contra hlt; push Not at hlt
              exact ha_notlow (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hlt, haj⟩)
            have hlo := ((M.shellAtoms_spec j a).mp haj).2.1
            have hT_le : (T_cut : ℝ) ≤ (J_cut : ℝ) ^ 2 := by
              have h1 : T_cut < J_cut ^ 2 := by have := Nat.lt_succ_sqrt T_cut; dsimp only [J_cut]; nlinarith
              exact_mod_cast le_of_lt h1
            have hj_sq : (J_cut : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
              have : (J_cut : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
              nlinarith
            dsimp only [scaleOf]; rw [atomOf_idxOfAtom S_max haSmax]; linarith
          exact hsc_a.trans ((scaleOf_strictMono M hSmax_U).monotone hka_le)
      have hT_loc : ∀ (w : List Bool) (sub : PrefixTree S_max.card), T.followRev w = some sub →
          0 < sub.splitScale (scaleOf M S_max) →
          ∑ k ∈ Finset.Icc 1 6, ∑ s : Fin k → Bool,
            epsSlack * priceCoeff k (bitsRev (vecToWord s)) * sub.nodeScale (scaleOf M S_max) (vecToWord s) ≤
          sub.splitScale (scaleOf M S_max) := by
        intro w sub hw hpos_sub
        have hsubV := PrefixTree.followRev_valid hT_V w hw
        have hlo_T := hT_min w sub hw hpos_sub
        let b_sub := Nat.floor (sub.splitScale (scaleOf M S_max))
        have hb_ge : T_cut ≤ b_sub := Nat.le_floor hlo_T
        have hb_le_top : b_sub ≤ B_top := by
          have hsc_le : sub.splitScale (scaleOf M S_max) ≤ T.splitScale (scaleOf M S_max) := by
            have := PrefixTree.nodeScale_le_splitScale (scaleOf_pos M hSmax_U) hT_V w
            dsimp only [T] at hw ⊢; simpa [PrefixTree.nodeScale, hw] using this
          have h1 : b_sub ≤ J ^ 2 := by
            have := Nat.floor_le (PrefixTree.splitScale_nonneg (scaleOf_pos M hSmax_U) sub)
            exact_mod_cast (this.trans (hsc_le.trans hT_split_le))
          exact h1.trans hBtop_J
        have hsub_near : ∀ y₁ ∈ sub.allRows, ∀ y₂ ∈ sub.allRows,
            |(∑ k : Fin S_max.card, if y₁ k then M.weight (atomOf S_max k) else 0) -
             (∑ k : Fin S_max.card, if y₂ k then M.weight (atomOf S_max k) else 0)| ≤ 1 := by
          intro y₁ hy₁ y₂ hy₂
          have hsub_Y : sub.allRows ⊆ Y_rep := by
            rw [← hT_rows]; exact followRev_allRows_subset w T sub hT_V hw
          exact hYrep_near y₁ (hsub_Y hy₁) y₂ (hsub_Y hy₂)
        exact local_slack_of_good_bin_inter M (hT_ge.trans hb_ge) hSmax_U
          (hall_good b_sub (Finset.mem_Icc.mpr ⟨hb_ge, hb_le_top⟩)) hsubV hsub_near
          (Nat.floor_le (PrefixTree.splitScale_nonneg (scaleOf_pos M hSmax_U) sub))
          (Nat.lt_floor_add_one _)
      have hcard_bd := htree_card (scaleOf_pos M hSmax_U) (scaleOf_strictMono M hSmax_U)
        hYrep_ne (by positivity : (0 : ℝ) ≤ (T_cut : ℝ)) hT_min hT_loc
      have hTcut_rpow : (1 : ℝ) ≤ (T_cut : ℝ) ^ ((193 : ℝ) / 500) :=
        Real.one_le_rpow (by exact_mod_cast hT1) (by norm_num)
      have hJ2_le : (J : ℝ) ^ 2 ≤ 9 * (1 + (B : ℝ)) := by
        have h1 : (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast Nat.sqrt_le B
        have h2 : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hB
        have h3 : (J : ℝ) ≤ 3 * Real.sqrt (B : ℝ) := by dsimp only [J]; push_cast; linarith
        have hsq : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hTsp_rpow : (T.splitScale (scaleOf M S_max)) ^ ((193 : ℝ) / 500) ≤
          9 * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by
        have h1 : (T.splitScale (scaleOf M S_max)) ^ ((193 : ℝ) / 500) ≤
            (9 * (1 + (B : ℝ))) ^ ((193 : ℝ) / 500) :=
          Real.rpow_le_rpow (PrefixTree.splitScale_nonneg (scaleOf_pos M hSmax_U) T)
            (hT_split_le.trans hJ2_le) (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
        have h9 : (9 : ℝ) ^ ((193 : ℝ) / 500) ≤ 9 := by
          calc (9 : ℝ) ^ ((193 : ℝ) / 500) ≤ (9 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 9 := Real.rpow_one 9
        exact h1.trans (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg (by positivity) _))
      have hY1 : (Y_rep.card : ℝ) - 1 ≤ C_tree * (9 * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)) := by
        have hnn : 0 ≤ (Y_rep.card : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (Y_rep.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y_rep.card)
          linarith
        calc (Y_rep.card : ℝ) - 1 = ((Y_rep.card : ℝ) - 1) * 1 := (mul_one _).symm
          _ ≤ ((Y_rep.card : ℝ) - 1) * (T_cut : ℝ) ^ ((193 : ℝ) / 500) := mul_le_mul_of_nonneg_left hTcut_rpow hnn
          _ ≤ C_tree * (T.splitScale (scaleOf M S_max)) ^ ((193 : ℝ) / 500) := hcard_bd
          _ ≤ C_tree * (9 * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)) := mul_le_mul_of_nonneg_left hTsp_rpow hCtree.le
      have hBpow_ge1 : (1 : ℝ) ≤ (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) :=
        Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB]) (by norm_num)
      rw [hYrep_card] at hY1
      dsimp only [C_fac]; linarith
  have h2pow_le : C_fac * (2 : ℝ) ^ S_low.card ≤ Real.exp t := by
    have hJcut_sq : (J_cut : ℝ) ^ 2 ≤ 9 * (T_cut : ℝ) := by
      have h1 : (Nat.sqrt T_cut : ℝ) ≤ Real.sqrt (T_cut : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast Nat.sqrt_le T_cut
      have h2 : (1 : ℝ) ≤ Real.sqrt (T_cut : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hT1
      have h3 : (J_cut : ℝ) ≤ 3 * Real.sqrt (T_cut : ℝ) := by dsimp only [J_cut]; push_cast; linarith
      have hsq : (Real.sqrt (T_cut : ℝ)) ^ 2 = (T_cut : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hlog2 : Real.log 2 ≤ 7 / 10 := by
      have h2 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      calc Real.log 2 ≤ Real.log (Real.exp (7 / 10)) := Real.log_le_log (by norm_num) h2
        _ = 7 / 10 := Real.log_exp _
    have hexp_pow : (2 : ℝ) ^ S_low.card = Real.exp ((S_low.card : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hSlowR : (S_low.card : ℝ) ≤ 18 * (T_cut : ℝ) := by
      have h1 : (S_low.card : ℝ) ≤ 2 * (J_cut : ℝ) ^ 2 := by exact_mod_cast hSlow_card
      linarith
    calc C_fac * (2 : ℝ) ^ S_low.card
        = Real.exp (Real.log C_fac) * Real.exp ((S_low.card : ℝ) * Real.log 2) := by
          rw [Real.exp_log (by linarith), hexp_pow]
      _ = Real.exp (Real.log C_fac + (S_low.card : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  calc (Y_set.card : ℝ) ≤ (Y_hi.card : ℝ) * (2 : ℝ) ^ S_low.card := by exact_mod_cast hY_le_fib
    _ ≤ (C_fac * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)) * (2 : ℝ) ^ S_low.card :=
        mul_le_mul_of_nonneg_right hYhi_bound (by positivity)
    _ = (C_fac * (2 : ℝ) ^ S_low.card) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by ring
    _ ≤ Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) :=
        mul_le_mul_of_nonneg_right h2pow_le (Real.rpow_nonneg (by positivity) _)

/-- **Universal `AtomModel` Concentration Exponential Tail**:
For every `AtomModel` `M`, there exist `C_Δ > 0, c_Δ > 0` such that for all `B ≥ 1` and `t ≥ 0`,
with `J = Nat.sqrt B + 2` and `U = M.atomSet J`:
`ℙ(unitIntervalConcentration M S > e^t * (1 + B)^(193/500)) ≤ C_Δ * exp(-c_Δ * t)`. -/
theorem model_concentration_exp_tail (M : AtomModel) :
    ∃ C_Δ > 0, ∃ c_Δ > 0, ∀ (B : ℕ), 1 ≤ B → ∀ (t : ℝ), 0 ≤ t →
      let J := Nat.sqrt B + 2
      let U := M.atomSet J
      ∑ S ∈ U.powerset.filter (fun S =>
          Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) < (unitIntervalConcentration M S : ℝ)),
        bernoulliWeight M.prob U S ≤ C_Δ * Real.exp (-c_Δ * t) := by
  obtain ⟨C_tree, hCtree, htree_card⟩ := PrefixTree.card_bound_of_local_slack
  obtain ⟨C_all, hCall, c_all, hcall, hall⟩ := allGoodBins_exp_tail M
  let C_fac : ℝ := 1 + 9 * C_tree
  have hCfac_gt1 : 1 < C_fac := by dsimp only [C_fac]; linarith
  let T0 : ℝ := max (20 * ((B_loc : ℝ) + 10)) (10 * Real.log C_fac + 200)
  let c_Δ : ℝ := c_all / 20
  have hcΔ_pos : 0 < c_Δ := by dsimp only [c_Δ]; positivity
  let C_Δ : ℝ := C_all * Real.exp c_all + Real.exp (c_Δ * T0) + 1
  refine ⟨C_Δ, by positivity, c_Δ, hcΔ_pos, fun B hB t _ht => ?_⟩
  intro J U
  by_cases hsmall : t < T0
  · have hle1 : ∑ S ∈ U.powerset.filter (fun S =>
        Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) < (unitIntervalConcentration M S : ℝ)),
        bernoulliWeight M.prob U S ≤ 1 := by
      calc _ ≤ ∑ S ∈ U.powerset, bernoulliWeight M.prob U S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
              bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U S
        _ = 1 := sum_bernoulliWeight_eq_one M.prob U
    have h1 : 1 ≤ Real.exp (c_Δ * T0) * Real.exp (-c_Δ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h2 : Real.exp (c_Δ * T0) ≤ C_Δ := by dsimp only [C_Δ]; linarith [mul_pos hCall (Real.exp_pos c_all)]
    calc _ ≤ 1 := hle1
      _ ≤ Real.exp (c_Δ * T0) * Real.exp (-c_Δ * t) := h1
      _ ≤ C_Δ * Real.exp (-c_Δ * t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · push Not at hsmall
    let T_cut : ℕ := Nat.floor (t / 20)
    have hT_ge : B_loc ≤ T_cut := by
      have h1 : (B_loc : ℝ) + 10 ≤ t / 20 := by
        have := le_trans (le_max_left (20 * ((B_loc : ℝ) + 10)) _) hsmall; linarith
      have h2 : (B_loc : ℝ) ≤ (T_cut : ℝ) := by
        have := Nat.lt_floor_add_one (t / 20); dsimp only [T_cut]; linarith
      exact_mod_cast h2
    have hT1 : 1 ≤ T_cut := by have : 100 ≤ B_loc := Nat.le_add_left _ _; omega
    let B_top : ℕ := max (J ^ 2) T_cut
    let J_max : ℕ := max J (Nat.sqrt B_top + 2)
    let U_max := M.atomSet J_max
    have hU_sub : U ⊆ U_max := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (le_max_left _ _))
    rw [← sum_bernoulliWeight_inter M.prob hU_sub (fun S =>
      Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) < (unitIntervalConcentration M S : ℝ))]
    have hTcut_le : (T_cut : ℝ) ≤ t / 20 := Nat.floor_le (by
      linarith [le_max_right (20 * ((B_loc : ℝ) + 10)) (10 * Real.log C_fac + 200), Real.log_pos hCfac_gt1])
    have hlogC : Real.log (1 + 9 * C_tree) ≤ t / 10 := by
      have := le_trans (le_max_right (20 * ((B_loc : ℝ) + 10)) (10 * Real.log C_fac + 200)) hsmall
      dsimp only [C_fac] at this; linarith
    have hgood_bound : ∀ S_max ∈ U_max.powerset, AllGoodBins M T_cut B_top S_max →
        (unitIntervalConcentration M (S_max ∩ U) : ℝ) ≤ Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) :=
      fun S_max hSmax_p hall_good =>
        model_concentration_good_bound M hCtree htree_card
          hB hT_ge hT1 (le_max_left _ _) (le_max_right _ _) hTcut_le hlogC
          (Finset.mem_powerset.mp hSmax_p) hall_good
    -- Therefore `{S_max : Δ(S_max ∩ U) > e^t (1+B)^(193/500)} ⊆ {S_max : ¬ AllGoodBins M T_cut B_top S_max}`!
    have hsub_bad : U_max.powerset.filter (fun S_max =>
        Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) < (unitIntervalConcentration M (S_max ∩ U) : ℝ)) ⊆
        U_max.powerset.filter (fun S_max => ¬ AllGoodBins M T_cut B_top S_max) := by
      intro S_max hSmax
      have ⟨hSp, hgt⟩ := Finset.mem_filter.mp hSmax
      refine Finset.mem_filter.mpr ⟨hSp, fun hg => ?_⟩
      linarith [hgood_bound S_max hSp hg]
    have hnn : ∀ S_max, 0 ≤ bernoulliWeight M.prob U_max S_max := fun S_max =>
      bernoulliWeight_nonneg M.prob_nonneg (fun n => (M.prob_lt_one n).le) U_max S_max
    have htail := hall T_cut B_top J_max hT1 (le_max_right _ _)
    have hexp_t : Real.exp (-c_all * (T_cut : ℝ)) ≤ Real.exp c_all * Real.exp (-c_Δ * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hfl : t / 20 - 1 < (T_cut : ℝ) := by linarith [Nat.lt_floor_add_one (t / 20)]
      dsimp only [c_Δ]; nlinarith
    have hC_le : C_all * Real.exp c_all ≤ C_Δ := by dsimp only [C_Δ]; linarith [Real.exp_pos (c_Δ * T0)]
    calc ∑ S_max ∈ U_max.powerset.filter (fun S_max =>
            Real.exp t * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) < (unitIntervalConcentration M (S_max ∩ U) : ℝ)),
          bernoulliWeight M.prob U_max S_max
        ≤ ∑ S_max ∈ U_max.powerset.filter (fun S_max => ¬ AllGoodBins M T_cut B_top S_max),
          bernoulliWeight M.prob U_max S_max :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun S_max _ _ => hnn S_max
      _ ≤ C_all * Real.exp (-c_all * (T_cut : ℝ)) := htail
      _ ≤ C_all * (Real.exp c_all * Real.exp (-c_Δ * t)) := mul_le_mul_of_nonneg_left hexp_t hCall.le
      _ = (C_all * Real.exp c_all) * Real.exp (-c_Δ * t) := by ring
      _ ≤ C_Δ * Real.exp (-c_Δ * t) := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le

end EqualSumsRandomSets
