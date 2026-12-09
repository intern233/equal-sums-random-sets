import EqualSumsRandomSets.FlagDefs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite Shannon Entropy and Conditional Entropy Tools

Self-contained Shannon entropy calculus on finite probability spaces `(Ω, ν)`:
- `pushforwardLaw`, `rvEntropy`, `rvCondLaw`, `rvCondEntropy`
- `shannonTerm_sum_le`: subadditivity `shannonTerm (∑ p) ≤ ∑ shannonTerm p`
- `rvEntropy_pair_eq_add_cond`: chain rule `H(X, Y) = H(Y) + H(X | Y)`
- `rvCondEntropy_le_of_factor`: conditioning reduces entropy `H(X | Y) ≤ H(X | Z)`
  (via concavity of `Real.negMulLog`)
- `rvCondEntropy_ge_of_determined`: data processing `H(Z | Y) ≤ H(X | Y)`
- `rvCondEntropy_indep_subset`: for conditionally independent coordinates `(A t)_{t ∈ B}`
  given `Z`, `H(A|_R | (Z, A|_U)) = ∑_{t ∈ R} H(A_t | Z)`.
-/

open Finset
open scoped BigOperators Classical

namespace EqualSumsRandomSets

/-! ## Elementary identities for `shannonTerm` -/

lemma shannonTerm_eq_negMulLog {p : ℝ} (hp : 0 ≤ p) :
    shannonTerm p = Real.negMulLog p := by
  unfold shannonTerm Real.negMulLog
  by_cases h0 : p = 0
  · subst h0; simp
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
    rw [if_neg (not_le.mpr hpos)]

lemma shannonTerm_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    shannonTerm (p * q) = q * shannonTerm p + p * shannonTerm q := by
  rw [shannonTerm_eq_negMulLog (mul_nonneg hp hq), shannonTerm_eq_negMulLog hp,
    shannonTerm_eq_negMulLog hq, Real.negMulLog_mul]

lemma shannonTerm_sum_le {ι : Type*} (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) :
    shannonTerm (∑ i ∈ s, p i) ≤ ∑ i ∈ s, shannonTerm (p i) := by
  set S := ∑ i ∈ s, p i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hp
  by_cases hS : S = 0
  · rw [hS, shannonTerm_zero]
    have hall0 : ∀ i ∈ s, p i = 0 := fun i hi =>
      le_antisymm (hS ▸ Finset.single_le_sum hp hi) (hp i hi)
    refine le_of_eq (Finset.sum_eq_zero (fun i hi => by rw [hall0 i hi, shannonTerm_zero])).symm
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    rw [shannonTerm_eq_negMulLog hS0, Real.negMulLog]
    have hrew : -S * Real.log S = ∑ i ∈ s, (-p i * Real.log S) := by
      dsimp only [S]; rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hrew]
    refine Finset.sum_le_sum (fun i hi => ?_)
    by_cases hpi : p i = 0
    · rw [hpi, shannonTerm_zero]; simp
    · have hpipos : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi)
      have hle : p i ≤ S := Finset.single_le_sum hp hi
      have hlog : Real.log (p i) ≤ Real.log S := Real.log_le_log hpipos hle
      rw [shannonTerm_eq_negMulLog (hp i hi), Real.negMulLog]
      nlinarith

lemma finEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a ≤ 1) :
    0 ≤ finEntropy p := by
  unfold finEntropy
  refine Finset.sum_nonneg (fun a _ => ?_)
  have hle1 : p a ≤ 1 := le_trans (Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ a)) hp1
  rw [shannonTerm_eq_negMulLog (hp0 a)]
  exact Real.negMulLog_nonneg (hp0 a) hle1

/-! ## Pushforward laws, random-variable entropy, and conditional entropy -/

noncomputable def pushforwardLaw {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (ν : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω : Ω, if X ω = a then ν ω else 0

lemma pushforwardLaw_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω) (X : Ω → α) (a : α) :
    0 ≤ pushforwardLaw ν X a :=
  Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact hν0 ω; exact le_rfl])

lemma sum_pushforwardLaw {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (ν : Ω → ℝ) (X : Ω → α) :
    ∑ a : α, pushforwardLaw ν X a = ∑ ω : Ω, ν ω := by
  unfold pushforwardLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

noncomputable def rvEntropy {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (ν : Ω → ℝ) (X : Ω → α) : ℝ :=
  finEntropy (pushforwardLaw ν X)

noncomputable def rvCondLaw {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (ν : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) : ℝ :=
  if pushforwardLaw ν Y b = 0 then 0
  else (∑ ω : Ω, if X ω = a ∧ Y ω = b then ν ω else 0) / pushforwardLaw ν Y b

lemma rvCondLaw_nonneg {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω) (X : Ω → α) (Y : Ω → β) (b : β) (a : α) :
    0 ≤ rvCondLaw ν X Y b a := by
  unfold rvCondLaw
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact hν0 ω; exact le_rfl]))
      (pushforwardLaw_nonneg hν0 Y b)

lemma sum_rvCondLaw {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    (ν : Ω → ℝ) (X : Ω → α) (Y : Ω → β) {b : β} (hb : pushforwardLaw ν Y b ≠ 0) :
    ∑ a : α, rvCondLaw ν X Y b a = 1 := by
  unfold rvCondLaw
  simp only [if_neg hb, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ ω : Ω, (∑ a : α, if X ω = a ∧ Y ω = b then ν ω else 0) =
      if Y ω = b then ν ω else 0 := by
    intro ω
    by_cases hy : Y ω = b
    · simp only [hy, and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp [hy]
  rw [Finset.sum_congr rfl (fun ω _ => hinner ω)]
  exact div_self hb

lemma mul_rvCondLaw_eq_joint {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    pushforwardLaw ν Y b * rvCondLaw ν X Y b a =
      pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b) := by
  unfold rvCondLaw pushforwardLaw
  by_cases hb : (∑ ω : Ω, if Y ω = b then ν ω else 0) = 0
  · rw [if_pos hb, hb, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    split_ifs with hpair
    · have hYb : Y ω = b := congrArg Prod.snd hpair
      have hle : (if Y ω = b then ν ω else 0) ≤ ∑ ω' : Ω, if Y ω' = b then ν ω' else 0 :=
        Finset.single_le_sum (f := fun ω' => if Y ω' = b then ν ω' else 0)
          (fun ω' _ => by split_ifs <;> [exact hν0 ω'; exact le_rfl]) (Finset.mem_univ ω)
      rw [if_pos hYb, hb] at hle
      exact le_antisymm hle (hν0 ω)
    · rfl
  · rw [if_neg hb, mul_div_cancel₀ _ hb]
    refine Finset.sum_congr rfl (fun ω _ => by simp [Prod.ext_iff])

noncomputable def rvCondEntropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ν : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ b : β, pushforwardLaw ν Y b * finEntropy (rvCondLaw ν X Y b)

/-- Chain rule: `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem rvEntropy_pair_eq_add_cond {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β) :
    rvEntropy ν (fun ω => (X ω, Y ω)) = rvEntropy ν Y + rvCondEntropy ν X Y := by
  unfold rvEntropy rvCondEntropy finEntropy
  rw [Fintype.sum_prod_type_right]
  have hper_b : ∀ b : β,
      (∑ a : α, shannonTerm (pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b))) =
        shannonTerm (pushforwardLaw ν Y b) +
        pushforwardLaw ν Y b * ∑ a : α, shannonTerm (rvCondLaw ν X Y b a) := by
    intro b
    have hpb_nn : 0 ≤ pushforwardLaw ν Y b := pushforwardLaw_nonneg hν0 Y b
    by_cases hpb : pushforwardLaw ν Y b = 0
    · rw [hpb, shannonTerm_zero, zero_mul, add_zero]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [← mul_rvCondLaw_eq_joint hν0 X Y a b, hpb, zero_mul, shannonTerm_zero]
    · simp_rw [← mul_rvCondLaw_eq_joint hν0 X Y _ b,
        shannonTerm_mul hpb_nn (rvCondLaw_nonneg hν0 X Y b _)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_rvCondLaw ν X Y hpb, one_mul,
        ← Finset.mul_sum]
  simp_rw [hper_b, Finset.sum_add_distrib]

lemma rvCondEntropy_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β) :
    0 ≤ rvCondEntropy ν X Y := by
  unfold rvCondEntropy
  refine Finset.sum_nonneg (fun b _ => ?_)
  by_cases hb : pushforwardLaw ν Y b = 0
  · rw [hb, zero_mul]
  · refine mul_nonneg (pushforwardLaw_nonneg hν0 Y b) ?_
    exact finEntropy_nonneg (rvCondLaw_nonneg hν0 X Y b) (le_of_eq (sum_rvCondLaw ν X Y hb))

/-- If `X` determines `Y` on the support of `ν`, then `H(X, Y) = H(X)` and `H(Y) ≤ H(X)`. -/
lemma rvEntropy_pair_eq_left_of_det {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β)
    (hdet : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂) :
    rvEntropy ν (fun ω => (X ω, Y ω)) = rvEntropy ν X := by
  unfold rvEntropy finEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hex : ∃ ω : Ω, 0 < ν ω ∧ X ω = a
  · rcases hex with ⟨ω₀, hω₀_pos, hω₀_X⟩
    have hzero : ∀ b : β, b ≠ Y ω₀ → pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b) = 0 := by
      intro b hb; unfold pushforwardLaw
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      split_ifs with hpair
      · by_contra hνne
        have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνne)
        have hX : X ω = X ω₀ := (congrArg Prod.fst hpair).trans hω₀_X.symm
        exact hb ((congrArg Prod.snd hpair).symm.trans (hdet ω ω₀ hpos hω₀_pos hX))
      · rfl
    rw [Finset.sum_eq_single (Y ω₀) (fun b _ hne => by rw [hzero b hne, shannonTerm_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    congr 1; unfold pushforwardLaw
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hX : X ω = a
    · by_cases hνz : ν ω = 0
      · simp [hνz]
      · have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνz)
        have hY : Y ω = Y ω₀ := hdet ω ω₀ hpos hω₀_pos (hX.trans hω₀_X.symm)
        simp [hX, hY]
    · simp [hX]
  · push Not at hex
    have hpa0 : pushforwardLaw ν X a = 0 := by
      unfold pushforwardLaw
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      split_ifs with hX
      · exact le_antisymm (not_lt.mp (fun hpos => hex ω hpos hX)) (hν0 ω)
      · rfl
    rw [hpa0, shannonTerm_zero]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    have hpab0 : pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b) = 0 := by
      unfold pushforwardLaw
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      split_ifs with hpair
      · exact le_antisymm (not_lt.mp (fun hpos => hex ω hpos (congrArg Prod.fst hpair))) (hν0 ω)
      · rfl
    rw [hpab0, shannonTerm_zero]

/-- If `X` determines `Y` on support, `H(X) = H(Y) + H(X | Y)`. -/
theorem rvEntropy_eq_add_cond_of_det {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β)
    (hdet : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂) :
    rvEntropy ν X = rvEntropy ν Y + rvCondEntropy ν X Y := by
  rw [← rvEntropy_pair_eq_left_of_det hν0 X Y hdet]
  exact rvEntropy_pair_eq_add_cond hν0 X Y

/-- Data processing for conditional entropy: if `(X, Y)` determines `Z` on support,
then `H(Z | Y) ≤ H(X | Y)`. -/
theorem rvCondEntropy_ge_of_determined {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hdet : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂ → Z ω₁ = Z ω₂) :
    rvCondEntropy ν Z Y ≤ rvCondEntropy ν X Y := by
  unfold rvCondEntropy
  refine Finset.sum_le_sum (fun b _ => ?_)
  by_cases hpb : pushforwardLaw ν Y b = 0
  · rw [hpb, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (pushforwardLaw_nonneg hν0 Y b)
    -- For fixed `b`, `rvCondLaw ν Z Y b c = ∑ a with fiber c, rvCondLaw ν X Y b a`!
    let fiber (c : γ) : Finset α :=
      Finset.univ.filter (fun a : α => ∃ ω : Ω, 0 < ν ω ∧ X ω = a ∧ Y ω = b ∧ Z ω = c)
    have hdisj : ((Finset.univ : Finset γ) : Set γ).PairwiseDisjoint fiber := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨ω₁, hp₁, hX₁, hY₁, hZ₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨ω₂, hp₂, hX₂, hY₂, hZ₂⟩
      exact hne (hZ₁.symm.trans ((hdet ω₁ ω₂ hp₁ hp₂ (hX₁.trans hX₂.symm) (hY₁.trans hY₂.symm)).trans hZ₂))
    have hlaw_c : ∀ c : γ, rvCondLaw ν Z Y b c = ∑ a ∈ fiber c, rvCondLaw ν X Y b a := by
      intro c
      unfold rvCondLaw; simp only [if_neg hpb, ← Finset.sum_div]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      by_cases hνz : ν ω = 0
      · simp [hνz]
      · have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνz)
        by_cases hZb : Z ω = c ∧ Y ω = b
        · rw [if_pos hZb]
          have ha_mem : X ω ∈ fiber c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hpos, rfl, hZb.2, hZb.1⟩
          rw [Finset.sum_eq_single (X ω) (fun a _ hne => by simp [hne.symm])
            (fun h => absurd ha_mem h)]
          simp [hZb.2]
        · rw [if_neg hZb]
          symm; refine Finset.sum_eq_zero (fun a ha => ?_)
          split_ifs with hXY
          · exfalso; apply hZb
            rcases (Finset.mem_filter.mp ha).2 with ⟨ω', hp', hX', hY', hZ'⟩
            exact ⟨(hdet ω ω' hpos hp' (hXY.1.trans hX'.symm) (hXY.2.trans hY'.symm)).trans hZ', hXY.2⟩
          · rfl
    unfold finEntropy
    calc ∑ c : γ, shannonTerm (rvCondLaw ν Z Y b c)
        = ∑ c : γ, shannonTerm (∑ a ∈ fiber c, rvCondLaw ν X Y b a) :=
          Finset.sum_congr rfl (fun c _ => by rw [hlaw_c c])
      _ ≤ ∑ c : γ, ∑ a ∈ fiber c, shannonTerm (rvCondLaw ν X Y b a) :=
          Finset.sum_le_sum (fun c _ => shannonTerm_sum_le (fiber c) (fun a _ => rvCondLaw_nonneg hν0 X Y b a))
      _ = ∑ a ∈ Finset.univ.biUnion fiber, shannonTerm (rvCondLaw ν X Y b a) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ a : α, shannonTerm (rvCondLaw ν X Y b a) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => ?_)
          rw [shannonTerm_eq_negMulLog (rvCondLaw_nonneg hν0 X Y b a)]
          have hle1 : rvCondLaw ν X Y b a ≤ 1 := by
            rw [← sum_rvCondLaw ν X Y hpb]
            exact Finset.single_le_sum (fun a' _ => rvCondLaw_nonneg hν0 X Y b a') (Finset.mem_univ a)
          exact Real.negMulLog_nonneg (rvCondLaw_nonneg hν0 X Y b a) hle1

/-- Conditioning reduces entropy: if `Y` determines `Z` on support, `H(X | Y) ≤ H(X | Z)`. -/
theorem rvCondEntropy_le_of_factor {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hdet : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → Y ω₁ = Y ω₂ → Z ω₁ = Z ω₂) :
    rvCondEntropy ν X Y ≤ rvCondEntropy ν X Z := by
  let fiber (z : γ) : Finset β :=
    Finset.univ.filter (fun b : β => ∃ ω : Ω, 0 < ν ω ∧ Y ω = b ∧ Z ω = z)
  have hdisj : ((Finset.univ : Finset γ) : Set γ).PairwiseDisjoint fiber := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ω₁, hp₁, hY₁, hZ₁⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨ω₂, hp₂, hY₂, hZ₂⟩
    exact hne (hZ₁.symm.trans ((hdet ω₁ ω₂ hp₁ hp₂ (hY₁.trans hY₂.symm)).trans hZ₂))
  have hsum_Z : ∀ z : γ, pushforwardLaw ν Z z = ∑ b ∈ fiber z, pushforwardLaw ν Y b := by
    intro z; unfold pushforwardLaw; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hνz : ν ω = 0
    · simp [hνz]
    · have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνz)
      by_cases hZ : Z ω = z
      · rw [if_pos hZ]
        have hb_mem : Y ω ∈ fiber z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hpos, rfl, hZ⟩
        rw [Finset.sum_eq_single (Y ω) (fun b _ hne => by simp [hne.symm]) (fun h => absurd hb_mem h)]
        simp
      · rw [if_neg hZ]; symm
        refine Finset.sum_eq_zero (fun b hb => ?_)
        split_ifs with hY
        · exfalso; apply hZ
          rcases (Finset.mem_filter.mp hb).2 with ⟨ω', hp', hY', hZ'⟩
          exact (hdet ω ω' hpos hp' (hY.trans hY'.symm)).trans hZ'
        · rfl
  have hsum_XZ : ∀ (z : γ) (a : α),
      pushforwardLaw ν (fun ω => (X ω, Z ω)) (a, z) =
        ∑ b ∈ fiber z, pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b) := by
    intro z a; unfold pushforwardLaw; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hνz : ν ω = 0
    · simp [hνz]
    · have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνz)
      by_cases hXZ : (X ω, Z ω) = (a, z)
      · rw [if_pos hXZ]
        have hX : X ω = a := congrArg Prod.fst hXZ
        have hZ : Z ω = z := congrArg Prod.snd hXZ
        have hb_mem : Y ω ∈ fiber z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hpos, rfl, hZ⟩
        rw [Finset.sum_eq_single (Y ω) (fun b _ hne => by simp [Prod.ext_iff, hne.symm])
          (fun h => absurd hb_mem h)]
        simp [hX]
      · rw [if_neg hXZ]; symm
        refine Finset.sum_eq_zero (fun b hb => ?_)
        split_ifs with hXY
        · exfalso; apply hXZ
          rcases (Finset.mem_filter.mp hb).2 with ⟨ω', hp', hY', hZ'⟩
          have hX : X ω = a := congrArg Prod.fst hXY
          have hY : Y ω = b := congrArg Prod.snd hXY
          exact Prod.ext hX ((hdet ω ω' hpos hp' (hY.trans hY'.symm)).trans hZ')
        · rfl
  -- Show `rvCondEntropy ν X Y = ∑ z : γ, ∑ b ∈ fiber z, P(Y = b) * H(X | Y = b)`!
  have hY_rewrite : rvCondEntropy ν X Y =
      ∑ z : γ, ∑ b ∈ fiber z, pushforwardLaw ν Y b * finEntropy (rvCondLaw ν X Y b) := by
    unfold rvCondEntropy
    rw [← Finset.sum_biUnion hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => ?_)).symm
    have hp0 : pushforwardLaw ν Y b = 0 := by
      unfold pushforwardLaw
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      split_ifs with hY
      · by_contra hνne
        have hpos : 0 < ν ω := lt_of_le_of_ne (hν0 ω) (Ne.symm hνne)
        exact hb (Finset.mem_biUnion.mpr ⟨Z ω, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hpos, hY, rfl⟩⟩)
      · rfl
    rw [hp0, zero_mul]
  rw [hY_rewrite]
  unfold rvCondEntropy
  refine Finset.sum_le_sum (fun z _ => ?_)
  by_cases hpz : pushforwardLaw ν Z z = 0
  · rw [hpz, zero_mul]
    have hall0 : ∀ b ∈ fiber z, pushforwardLaw ν Y b = 0 := by
      intro b hb
      have hle : pushforwardLaw ν Y b ≤ pushforwardLaw ν Z z := by
        rw [hsum_Z z]
        exact Finset.single_le_sum (fun b' _ => pushforwardLaw_nonneg hν0 Y b') hb
      exact le_antisymm (hpz ▸ hle) (pushforwardLaw_nonneg hν0 Y b)
    exact le_of_eq (Finset.sum_eq_zero (fun b hb => by rw [hall0 b hb, zero_mul]))
  · have hpz_pos : 0 < pushforwardLaw ν Z z :=
      lt_of_le_of_ne (pushforwardLaw_nonneg hν0 Z z) (Ne.symm hpz)
    -- Apply `Real.concaveOn_negMulLog.le_map_sum` pointwise in `a : α` with weights `P(Y = b) / P(Z = z)`!
    have hper_a : ∀ a : α,
        ∑ b ∈ fiber z, (pushforwardLaw ν Y b / pushforwardLaw ν Z z) * shannonTerm (rvCondLaw ν X Y b a) ≤
          shannonTerm (rvCondLaw ν X Z z a) := by
      intro a
      have hw_sum : ∑ b ∈ fiber z, (pushforwardLaw ν Y b / pushforwardLaw ν Z z) = 1 := by
        rw [← Finset.sum_div, ← hsum_Z z, div_self hpz]
      have hconv_eq : ∑ b ∈ fiber z, (pushforwardLaw ν Y b / pushforwardLaw ν Z z) * rvCondLaw ν X Y b a =
          rvCondLaw ν X Z z a := by
        have h1 : ∀ b ∈ fiber z, (pushforwardLaw ν Y b / pushforwardLaw ν Z z) * rvCondLaw ν X Y b a =
            pushforwardLaw ν (fun ω => (X ω, Y ω)) (a, b) / pushforwardLaw ν Z z := by
          intro b _
          rw [div_mul_eq_mul_div, mul_rvCondLaw_eq_joint hν0 X Y a b]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← hsum_XZ z a,
          ← mul_rvCondLaw_eq_joint hν0 X Z a z, mul_div_cancel_left₀ _ hpz]
      have hconc := Real.concaveOn_negMulLog.le_map_sum (t := fiber z)
        (w := fun b => pushforwardLaw ν Y b / pushforwardLaw ν Z z)
        (p := fun b => rvCondLaw ν X Y b a)
        (fun b _ => div_nonneg (pushforwardLaw_nonneg hν0 Y b) (le_of_lt hpz_pos))
        hw_sum
        (fun b _ => Set.mem_Ici.mpr (rvCondLaw_nonneg hν0 X Y b a))
      simp only [smul_eq_mul] at hconc
      rw [hconv_eq] at hconc
      simp_rw [shannonTerm_eq_negMulLog (rvCondLaw_nonneg hν0 X Y _ a),
        shannonTerm_eq_negMulLog (rvCondLaw_nonneg hν0 X Z z a)]
      exact hconc
    have hsum_a := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hper_a a)
    rw [Finset.sum_comm] at hsum_a
    have hmul := mul_le_mul_of_nonneg_left hsum_a (le_of_lt hpz_pos)
    rw [Finset.mul_sum] at hmul
    unfold finEntropy
    refine le_trans ?_ hmul
    refine le_of_eq (Finset.sum_congr rfl (fun b _ => ?_))
    rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hpz]

/-! ## Conditional-independence additivity -/

/-- Entropy of a product probability distribution on `R → γ` equals the sum of marginal entropies. -/
lemma finEntropy_pi_prod {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (p : ι → γ → ℝ) (hp0 : ∀ i c, 0 ≤ p i c) (hp1 : ∀ i, ∑ c : γ, p i c = 1) :
    finEntropy (fun f : ι → γ => ∏ i : ι, p i (f i)) = ∑ i : ι, finEntropy (p i) := by
  -- Proof by rewriting `shannonTerm (∏ p i (f i)) = ∑ i, (∏_{j ≠ i} p j (f j)) * shannonTerm (p i (f i))`!
  have hterm : ∀ f : ι → γ,
      shannonTerm (∏ i : ι, p i (f i)) =
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, p j (f j)) * shannonTerm (p i (f i)) := by
    intro f
    have haux : ∀ s : Finset ι,
        shannonTerm (∏ i ∈ s, p i (f i)) =
          ∑ i ∈ s, (∏ j ∈ s.erase i, p j (f j)) * shannonTerm (p i (f i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [shannonTerm_eq_negMulLog]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, shannonTerm_mul (hp0 a (f a)) (Finset.prod_nonneg (fun j _ => hp0 j (f j))),
          ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]; ring
    exact haux Finset.univ
  unfold finEntropy
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  -- Factor `∑ f : ι → γ, (∏_{j ≠ i} p j (f j)) * shannonTerm (p i (f i)) = ∑ c, shannonTerm (p i c)`!
  let q (j : ι) (c : γ) : ℝ := if j = i then shannonTerm (p i c) else p j c
  have hfac : ∀ f : ι → γ,
      (∏ j ∈ Finset.univ.erase i, p j (f j)) * shannonTerm (p i (f i)) = ∏ j : ι, q j (f j) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (f j)) (Finset.mem_univ i)]
    simp only [q, ↓reduceIte]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => (if_neg (Finset.ne_of_mem_erase hj)).symm)
  simp_rw [hfac, ← Fintype.prod_sum q]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ c : γ, q j c) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ c : γ, q j c = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    simp only [q, if_neg (Finset.ne_of_mem_erase hj), hp1 j]
  rw [hrest, mul_one]
  simp only [q, ↓reduceIte]

/-- If conditional on `Z = z`, the coordinates `(A t)_{t ∈ B}` are mutually independent,
then for any subset `R ⊆ B` (with complement `U = B \ R`),
`H(A|_R | (Z, A|_U)) = ∑_{t ∈ R} H(A_t | Z)`. -/
theorem rvCondEntropy_indep_subset {Ω ι β γ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
    {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (B : Finset ι) (A : ι → Ω → γ) (Z : Ω → β)
    (hindep : ∀ (z : β), pushforwardLaw ν Z z ≠ 0 → ∀ (v : B → γ),
      rvCondLaw ν (fun ω (t : B) => A t.1 ω) Z z v =
        ∏ t : B, rvCondLaw ν (A t.1) Z z (v t))
    (R : Finset ι) (hRB : R ⊆ B) :
    rvCondEntropy ν (fun ω (t : R) => A t.1 ω) (fun ω => (Z ω, fun (t : (B \ R : Finset ι)) => A t.1 ω)) =
      ∑ t ∈ R, rvCondEntropy ν (A t) Z := by
  set U := B \ R
  let XR : Ω → (R → γ) := fun ω t => A t.1 ω
  let XU : Ω → (U → γ) := fun ω t => A t.1 ω
  let XB : Ω → (B → γ) := fun ω t => A t.1 ω
  -- Bijection `e : (B → γ) ≃ (R → γ) × (U → γ)`!
  let e : (B → γ) ≃ (R → γ) × (U → γ) :=
    { toFun := fun v => (fun t => v ⟨t.1, hRB t.2⟩, fun t => v ⟨t.1, (Finset.mem_sdiff.mp t.2).1⟩)
      invFun := fun ru t =>
        if hR : t.1 ∈ R then ru.1 ⟨t.1, hR⟩
        else ru.2 ⟨t.1, Finset.mem_sdiff.mpr ⟨t.2, hR⟩⟩
      left_inv := fun v => by ext ⟨x, hx⟩; by_cases hR : x ∈ R <;> simp [hR]
      right_inv := fun ⟨r, u⟩ => by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
          simp [hxR] }
  -- For fixed `z` with `P(Z = z) ≠ 0`, show:
  -- 1. `P(XU = u | Z = z) = ∏ t : U, P(A_t = u t | Z = z)`
  -- 2. `P(XR = r | Z = z, XU = u) = ∏ t : R, P(A_t = r t | Z = z)` whenever `P(Z = z, XU = u) ≠ 0`!
  have hjoint_ru : ∀ (z : β) (r : R → γ) (u : U → γ),
      pushforwardLaw ν (fun ω => (XR ω, (Z ω, XU ω))) (r, (z, u)) =
        pushforwardLaw ν (fun ω => (XB ω, Z ω)) (e.symm (r, u), z) := by
    intro z r u; unfold pushforwardLaw
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hiff : (XR ω, (Z ω, XU ω)) = (r, (z, u)) ↔ (XB ω, Z ω) = (e.symm (r, u), z) := by
      constructor
      · intro h
        have hR : XR ω = r := congrArg Prod.fst h
        have hZ : Z ω = z := congrArg (fun p => p.2.1) h
        have hU : XU ω = u := congrArg (fun p => p.2.2) h
        refine Prod.ext ?_ hZ
        ext ⟨x, hx⟩
        change A x ω = if hR' : x ∈ R then r ⟨x, hR'⟩ else u ⟨x, Finset.mem_sdiff.mpr ⟨hx, hR'⟩⟩
        split_ifs with hxR
        · exact congrFun hR ⟨x, hxR⟩
        · exact congrFun hU ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxR⟩⟩
      · intro h
        have hB : XB ω = e.symm (r, u) := congrArg Prod.fst h
        have hZ : Z ω = z := congrArg Prod.snd h
        refine Prod.ext ?_ (Prod.ext hZ ?_)
        · ext ⟨x, hx⟩; have := congrFun hB ⟨x, hRB hx⟩; simpa [XB, XR, e, hx] using this
        · ext ⟨x, hx⟩
          have hx' := Finset.mem_sdiff.mp hx
          have := congrFun hB ⟨x, hx'.1⟩; simpa [XB, XU, e, hx'.2] using this
    by_cases h : (XR ω, (Z ω, XU ω)) = (r, (z, u))
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hprod_split : ∀ (z : β) (r : R → γ) (u : U → γ),
      (∏ t : B, rvCondLaw ν (A t.1) Z z (e.symm (r, u) t)) =
        (∏ t : R, rvCondLaw ν (A t.1) Z z (r t)) * (∏ t : U, rvCondLaw ν (A t.1) Z z (u t)) := by
    intro z r u
    have hdisj : Disjoint R U := Finset.disjoint_sdiff
    have hunion : B = R ∪ U := (Finset.union_sdiff_of_subset hRB).symm
    change (∏ t ∈ B.attach, rvCondLaw ν (A t.1) Z z (e.symm (r, u) t)) = _
    have h1 : (∏ t ∈ B.attach, rvCondLaw ν (A t.1) Z z (e.symm (r, u) t)) =
        ∏ x ∈ B, (if hxR : x ∈ R then rvCondLaw ν (A x) Z z (r ⟨x, hxR⟩)
          else if hxU : x ∈ U then rvCondLaw ν (A x) Z z (u ⟨x, hxU⟩) else 1) := by
      rw [← Finset.prod_attach B]
      refine Finset.prod_congr rfl (fun t _ => ?_)
      dsimp only [e]
      by_cases hxR : t.1 ∈ R
      · simp [hxR]
      · have hxU : t.1 ∈ U := Finset.mem_sdiff.mpr ⟨t.2, hxR⟩
        simp [hxR, hxU]
    rw [h1, hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_attach R]
      refine Finset.prod_congr rfl (fun t _ => by simp [t.2])
    · rw [← Finset.prod_attach U]
      refine Finset.prod_congr rfl (fun t _ => by
        have hxR : t.1 ∉ R := (Finset.mem_sdiff.mp t.2).2
        simp [hxR, t.2])
  have hZU_law : ∀ (z : β) (u : U → γ), pushforwardLaw ν Z z ≠ 0 →
      pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) =
        pushforwardLaw ν Z z * ∏ t : U, rvCondLaw ν (A t.1) Z z (u t) := by
    intro z u hz
    have hsum_r : pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) =
        ∑ r : R → γ, pushforwardLaw ν (fun ω => (XR ω, (Z ω, XU ω))) (r, (z, u)) := by
      unfold pushforwardLaw; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      by_cases h : (Z ω, XU ω) = (z, u)
      · rw [if_pos h, Finset.sum_eq_single (XR ω) (fun r _ hne => by simp [Prod.ext_iff, hne.symm])
          (fun h' => absurd (Finset.mem_univ _) h')]
        simp [h]
      · rw [if_neg h]; symm
        refine Finset.sum_eq_zero (fun r _ => if_neg (fun h' => h (congrArg Prod.snd h')))
    rw [hsum_r]
    have hindep' : ∀ v : B → γ, rvCondLaw ν XB Z z v = ∏ t : B, rvCondLaw ν (A t.1) Z z (v t) := hindep z hz
    simp_rw [hjoint_ru, ← mul_rvCondLaw_eq_joint hν0 XB Z _ z, hindep', hprod_split, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsumR : ∑ r : R → γ, ∏ t : R, rvCondLaw ν (A t.1) Z z (r t) = 1 := by
      rw [← Fintype.prod_sum (fun (t : R) (c : γ) => rvCondLaw ν (A t.1) Z z c)]
      exact Finset.prod_eq_one (fun t _ => sum_rvCondLaw ν (A t.1) Z hz)
    rw [hsumR, mul_one]
  -- Now evaluate `rvCondEntropy ν XR (fun ω => (Z ω, XU ω))`!
  unfold rvCondEntropy
  rw [Fintype.sum_prod_type]
  have hper_z : ∀ z : β,
      (∑ u : U → γ, pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) *
        finEntropy (rvCondLaw ν XR (fun ω => (Z ω, XU ω)) (z, u))) =
      pushforwardLaw ν Z z * ∑ t ∈ R, finEntropy (rvCondLaw ν (A t) Z z) := by
    intro z
    by_cases hz : pushforwardLaw ν Z z = 0
    · rw [hz, zero_mul]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      have h0 : pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) = 0 := by
        unfold pushforwardLaw
        refine Finset.sum_eq_zero (fun ω _ => ?_)
        split_ifs with hpair
        · have hZz : Z ω = z := congrArg Prod.fst hpair
          have hle : (if Z ω = z then ν ω else 0) ≤ pushforwardLaw ν Z z :=
            Finset.single_le_sum (f := fun ω' => if Z ω' = z then ν ω' else 0)
              (fun ω' _ => by split_ifs <;> [exact hν0 ω'; exact le_rfl]) (Finset.mem_univ ω)
          rw [if_pos hZz, hz] at hle; exact le_antisymm hle (hν0 ω)
        · rfl
      rw [h0, zero_mul]
    · have hper_u : ∀ u : U → γ,
          pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) *
            finEntropy (rvCondLaw ν XR (fun ω => (Z ω, XU ω)) (z, u)) =
          pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) * ∑ t ∈ R, finEntropy (rvCondLaw ν (A t) Z z) := by
        intro u
        by_cases hzu : pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) = 0
        · rw [hzu, zero_mul, zero_mul]
        · congr 1
          have hlaw_r : rvCondLaw ν XR (fun ω => (Z ω, XU ω)) (z, u) =
              fun r : R → γ => ∏ t : R, rvCondLaw ν (A t.1) Z z (r t) := by
            funext r
            have h1 := mul_rvCondLaw_eq_joint hν0 XR (fun ω => (Z ω, XU ω)) r (z, u)
            rw [hjoint_ru, ← mul_rvCondLaw_eq_joint hν0 XB Z _ z, hindep z hz, hprod_split,
              hZU_law z u hz] at h1
            have h2 : pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) =
                pushforwardLaw ν Z z * ∏ t : U, rvCondLaw ν (A t.1) Z z (u t) := hZU_law z u hz
            rw [← h2] at h1
            have h3 : (pushforwardLaw ν Z z * ∏ t : U, rvCondLaw ν (A t.1) Z z (u t)) *
                (∏ t : R, rvCondLaw ν (A t.1) Z z (r t)) =
                pushforwardLaw ν Z z * ((∏ t : R, rvCondLaw ν (A t.1) Z z (r t)) *
                  ∏ t : U, rvCondLaw ν (A t.1) Z z (u t)) := by ring
            rw [← h2] at h3
            exact mul_left_cancel₀ hzu (h1.trans h3.symm)
          rw [hlaw_r, finEntropy_pi_prod (fun (t : R) c => rvCondLaw ν (A t.1) Z z c)
            (fun t c => rvCondLaw_nonneg hν0 (A t.1) Z z c)
            (fun t => sum_rvCondLaw ν (A t.1) Z hz)]
          exact Finset.sum_attach R (fun t => finEntropy (rvCondLaw ν (A t) Z z))
      rw [Finset.sum_congr rfl (fun u _ => hper_u u), ← Finset.sum_mul]
      have hsumU : ∑ u : U → γ, pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) = pushforwardLaw ν Z z := by
        simp_rw [hZU_law z _ hz, ← Finset.mul_sum, ← Fintype.prod_sum (fun (t : U) (c : γ) => rvCondLaw ν (A t.1) Z z c)]
        rw [Finset.prod_eq_one (fun t _ => sum_rvCondLaw ν (A t.1) Z hz), mul_one]
      rw [hsumU]
  change (∑ z : β, ∑ u : U → γ, pushforwardLaw ν (fun ω => (Z ω, XU ω)) (z, u) *
    finEntropy (rvCondLaw ν XR (fun ω => (Z ω, XU ω)) (z, u))) = _
  simp_rw [hper_z]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

end EqualSumsRandomSets
