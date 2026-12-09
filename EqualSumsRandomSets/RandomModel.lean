import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace EqualSumsRandomSets

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-!
# The Logarithmic Random Set Model `𝒜` and Thresholds `β_k`, `ζ_-`, `ζ_+`

We construct the genuine probability space `Ω := ℕ → Bool` equipped with the infinite
product measure `fgkMeasure` where each positive integer `a ≥ 1` is included independently
with probability `1/a` (and `0` is excluded with probability `1`). We then define the
equal-subset-sum event on `[D^c, D]` (and `(D^c, D]`), prove their asymptotic equivalence,
and define the thresholds `β_k`, `ζ_-`, and `ζ_+` of Ford, Green, and Koukoulopoulos.
-/

/-- Inclusion probability weight for integer `a` and Boolean outcome `b`. -/
noncomputable def fgkCoordProb (a : ℕ) (b : Bool) : ℝ≥0∞ :=
  if a = 0 then
    if b then 0 else 1
  else
    if b then ((a : ℝ≥0∞))⁻¹ else 1 - ((a : ℝ≥0∞))⁻¹

/-- Real-valued inclusion probability weight for integer `a` and Boolean outcome `b`. -/
noncomputable def fgkCoordProbR (a : ℕ) (b : Bool) : ℝ :=
  if a = 0 then
    if b then 0 else 1
  else
    if b then (a : ℝ)⁻¹ else 1 - (a : ℝ)⁻¹

lemma fgkCoordProb_true_le_one (a : ℕ) : fgkCoordProb a true ≤ 1 := by
  by_cases h : a = 0
  · simp [fgkCoordProb, h]
  · simp only [fgkCoordProb, h, ↓reduceIte]
    have ha : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact ENNReal.inv_le_one.mpr ha

lemma fgkCoordProb_sum_eq_one (a : ℕ) :
    fgkCoordProb a true + fgkCoordProb a false = 1 := by
  by_cases h : a = 0
  · simp [fgkCoordProb, h]
  · simp only [fgkCoordProb, h, ↓reduceIte, Bool.false_eq_true]
    have ha : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr ha)

lemma fgkCoordProb_ne_top (a : ℕ) (b : Bool) : fgkCoordProb a b ≠ ⊤ := by
  by_cases h : a = 0
  · cases b <;> simp [fgkCoordProb, h]
  · cases b
    · simp only [fgkCoordProb, h, ↓reduceIte, Bool.false_eq_true]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    · simp only [fgkCoordProb, h, ↓reduceIte]
      have ha : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr ha)

lemma fgkCoordProb_toReal (a : ℕ) (b : Bool) :
    (fgkCoordProb a b).toReal = fgkCoordProbR a b := by
  by_cases h : a = 0
  · cases b <;> simp [fgkCoordProb, fgkCoordProbR, h]
  · cases b
    · simp only [fgkCoordProb, fgkCoordProbR, h, ↓reduceIte, Bool.false_eq_true]
      have ha : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hle : ((a : ℝ≥0∞))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr ha
      rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
      simp [ENNReal.toReal_inv]
    · simp [fgkCoordProb, fgkCoordProbR, h, ENNReal.toReal_inv]

/-- Single-coordinate Bernoulli measure for integer `a` on `Bool`. -/
noncomputable def fgkCoordMeasure (a : ℕ) : Measure Bool :=
  fgkCoordProb a true • Measure.dirac true + fgkCoordProb a false • Measure.dirac false

lemma fgkCoordMeasure_singleton (a : ℕ) (b : Bool) :
    fgkCoordMeasure a {b} = fgkCoordProb a b := by
  cases b <;> simp [fgkCoordMeasure]

instance instIsProbabilityMeasure_fgkCoordMeasure (a : ℕ) :
    IsProbabilityMeasure (fgkCoordMeasure a) := by
  constructor
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  rw [huniv, measure_union (by simp) (by measurability),
    fgkCoordMeasure_singleton, fgkCoordMeasure_singleton, fgkCoordProb_sum_eq_one]

/-- The infinite product probability measure on `ℕ → Bool` defining the FGK random set `𝒜`. -/
noncomputable def fgkMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fgkCoordMeasure

instance instIsProbabilityMeasure_fgkMeasure : IsProbabilityMeasure fgkMeasure := by
  unfold fgkMeasure
  infer_instance

/-- The random subset of `ℕ` determined by a sample `ω : ℕ → Bool`. -/
def randomSet (ω : ℕ → Bool) : Set ℕ :=
  {a : ℕ | ω a = true}

/-- Exact finite-cylinder probability formula for any predicate depending on `I : Finset ℕ`. -/
theorem fgkMeasure_restrict_eq_sum (I : Finset ℕ) (P : (I → Bool) → Prop) [DecidablePred P] :
    fgkMeasure {ω : ℕ → Bool | P (I.restrict ω)} =
      ∑ f : I → Bool, if P f then ∏ a : I, fgkCoordProb a.1 (f a) else 0 := by
  have hmeas_res : Measurable (I.restrict : (ℕ → Bool) → (I → Bool)) :=
    Finset.measurable_restrict I
  have hset : {ω : ℕ → Bool | P (I.restrict ω)} = I.restrict ⁻¹' {f : I → Bool | P f} := rfl
  have hmeas_S : MeasurableSet ({f : I → Bool | P f}) := MeasurableSet.of_discrete
  rw [hset, ← Measure.map_apply hmeas_res hmeas_S]
  change (Measure.infinitePi fgkCoordMeasure).map I.restrict {f | P f} = _
  rw [Measure.infinitePi_map_restrict]
  have hdecomp : {f : I → Bool | P f} = ⋃ f ∈ Finset.univ.filter P, ({f} : Set (I → Bool)) := by
    ext f; simp
  rw [hdecomp, measure_biUnion_finset (fun f _ g _ hfg => Set.disjoint_singleton.mpr hfg)
    (fun _ _ => MeasurableSet.of_discrete)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · have hpi : ({f} : Set (I → Bool)) = Set.univ.pi (fun a : I => ({f a} : Set Bool)) := by
      ext g; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact fgkCoordMeasure_singleton a.1 (f a)
  · rfl

lemma measurableSet_restrict_pred (I : Finset ℕ) (P : (I → Bool) → Prop) :
    MeasurableSet {ω : ℕ → Bool | P (I.restrict ω)} := by
  have hset : {ω : ℕ → Bool | P (I.restrict ω)} = I.restrict ⁻¹' {f : I → Bool | P f} := rfl
  rw [hset]
  exact (Finset.measurable_restrict I) MeasurableSet.of_discrete

lemma fgkMeasure_coord_true (a : ℕ) (ha : 1 ≤ a) :
    fgkMeasure {ω : ℕ → Bool | ω a = true} = ((a : ℝ≥0∞))⁻¹ := by
  classical
  let P : (({a} : Finset ℕ) → Bool) → Prop := fun f => f ⟨a, Finset.mem_singleton_self a⟩ = true
  have hset : {ω : ℕ → Bool | ω a = true} = {ω : ℕ → Bool | P (({a} : Finset ℕ).restrict ω)} := rfl
  rw [hset, fgkMeasure_restrict_eq_sum ({a} : Finset ℕ) P]
  let fTrue : ({a} : Finset ℕ) → Bool := fun _ => true
  have hsum : ∑ f : ({a} : Finset ℕ) → Bool,
      (if P f then ∏ x : ({a} : Finset ℕ), fgkCoordProb x.1 (f x) else 0) =
      fgkCoordProb a true := by
    rw [Finset.sum_eq_single fTrue]
    · simp [P, fTrue]
    · intro f _ hne
      have hbf : ¬ P f := by
        intro ht
        apply hne
        ext ⟨x, hx⟩
        have hx' : x = a := Finset.mem_singleton.mp hx
        subst hx'
        exact ht
      simp [hbf]
    · intro h; exact absurd (Finset.mem_univ fTrue) h
  rw [hsum]
  have ha0 : a ≠ 0 := by omega
  simp [fgkCoordProb, ha0]

/-- Independence of events supported on disjoint finite sets of integers. -/
theorem fgkMeasure_disjoint_indep {I J : Finset ℕ} (hIJ : Disjoint I J)
    (P : (I → Bool) → Prop) (Q : (J → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    fgkMeasure ({ω | P (I.restrict ω)} ∩ {ω | Q (J.restrict ω)}) =
      fgkMeasure {ω | P (I.restrict ω)} * fgkMeasure {ω | Q (J.restrict ω)} := by
  classical
  let e : ((I ∪ J : Finset ℕ) → Bool) ≃ (I → Bool) × (J → Bool) :=
    { toFun := fun f =>
        (fun a => f ⟨a.1, Finset.mem_union_left J a.2⟩,
         fun b => f ⟨b.1, Finset.mem_union_right I b.2⟩)
      invFun := fun fg x =>
        if h : x.1 ∈ I then fg.1 ⟨x.1, h⟩
        else fg.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩
      left_inv := fun f => by
        ext ⟨x, hx⟩
        by_cases hI : x ∈ I <;> simp [hI]
      right_inv := fun ⟨f, g⟩ => by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hxI : x ∉ I := Finset.disjoint_right.mp hIJ hx
          simp [hxI] }
  let PQ : ((I ∪ J : Finset ℕ) → Bool) → Prop := fun f => P (e f).1 ∧ Q (e f).2
  have hcomb : {ω : ℕ → Bool | P (I.restrict ω)} ∩ {ω : ℕ → Bool | Q (J.restrict ω)} =
      {ω : ℕ → Bool | PQ ((I ∪ J).restrict ω)} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, PQ, e]; rfl
  rw [hcomb, fgkMeasure_restrict_eq_sum (I ∪ J) PQ, fgkMeasure_restrict_eq_sum I P,
    fgkMeasure_restrict_eq_sum J Q]
  rw [Fintype.sum_equiv e _ (fun fg =>
      if P fg.1 ∧ Q fg.2 then
        (∏ a : I, fgkCoordProb a.1 (fg.1 a)) * (∏ b : J, fgkCoordProb b.1 (fg.2 b))
      else 0)]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    by_cases hP : P f <;> by_cases hQ : Q g <;> simp [hP, hQ]
  · intro f
    have hprod : ∏ x : (I ∪ J : Finset ℕ), fgkCoordProb x.1 (f x) =
        (∏ a : I, fgkCoordProb a.1 ((e f).1 a)) * (∏ b : J, fgkCoordProb b.1 ((e f).2 b)) := by
      have h1 : ∀ x : ℕ, (hx : x ∈ I ∪ J) → fgkCoordProb x (f ⟨x, hx⟩) =
          if hI : x ∈ I then fgkCoordProb x ((e f).1 ⟨x, hI⟩)
          else fgkCoordProb x ((e f).2 ⟨x, (Finset.mem_union.mp hx).resolve_left hI⟩) := by
        intro x hx
        by_cases hI : x ∈ I <;> simp [e, hI]
      have hLHS : ∏ x : (I ∪ J : Finset ℕ), fgkCoordProb x.1 (f x) =
          ∏ x ∈ (I ∪ J).attach, fgkCoordProb x.1 (f x) := rfl
      rw [hLHS]
      have hval : ∏ x ∈ (I ∪ J).attach, fgkCoordProb x.1 (f x) =
          ∏ x ∈ I ∪ J, (if hx : x ∈ I ∪ J then fgkCoordProb x (f ⟨x, hx⟩) else 1) := by
        rw [← Finset.prod_attach (I ∪ J)]
        refine Finset.prod_congr rfl fun x _ => by simp [x.2]
      rw [hval, Finset.prod_union hIJ]
      congr 1
      · rw [← Finset.prod_attach I]
        exact Finset.prod_congr rfl fun a _ => by simp [e, Finset.mem_union_left J a.2]
      · rw [← Finset.prod_attach J]
        exact Finset.prod_congr rfl fun b _ => by simp [e, Finset.mem_union_right I b.2]
    dsimp only [PQ]
    split_ifs
    · exact hprod
    · rfl

/-! ### Equal-sum subsets, windows, and the thresholds `β_k`, `ζ_-`, `ζ_+` -/

/-- `HasKEqualSums A k` holds if `A` contains `k` pairwise distinct finite subsets with the same sum. -/
def HasKEqualSums (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ (s : ℕ) (F : Finset (Finset ℕ)),
    F.card = k ∧ ∀ B ∈ F, (∀ x ∈ B, x ∈ A) ∧ B.sum id = s

lemma HasKEqualSums.mono_set {A B : Set ℕ} (hAB : A ⊆ B) {k : ℕ}
    (h : HasKEqualSums A k) : HasKEqualSums B k := by
  rcases h with ⟨s, F, hcard, hF⟩
  exact ⟨s, F, hcard, fun S hS => ⟨fun x hx => hAB ((hF S hS).1 x hx), (hF S hS).2⟩⟩

lemma HasKEqualSums.anti_k {A : Set ℕ} {k l : ℕ} (hkl : k ≤ l)
    (h : HasKEqualSums A l) : HasKEqualSums A k := by
  rcases h with ⟨s, F, hcard, hF⟩
  obtain ⟨G, hGF, hGcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hkl)
  exact ⟨s, G, hGcard, fun S hS => hF S (hGF hS)⟩

/-- Finite set of positive integers in the closed interval `[D^c, D]`. -/
noncomputable def closedWindow (D c : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊D⌋₊).filter (fun a => D ^ c ≤ (a : ℝ) ∧ (a : ℝ) ≤ D)

/-- Finite set of positive integers in the half-open interval `(D^c, D]`. -/
noncomputable def halfOpenWindow (D c : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊D⌋₊).filter (fun a => D ^ c < (a : ℝ) ∧ (a : ℝ) ≤ D)

lemma mem_closedWindow_iff {D c : ℝ} {a : ℕ} :
    a ∈ closedWindow D c ↔ 1 ≤ a ∧ D ^ c ≤ (a : ℝ) ∧ (a : ℝ) ≤ D := by
  unfold closedWindow
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha1, _⟩, hlo, hhi⟩; exact ⟨ha1, hlo, hhi⟩
  · rintro ⟨ha1, hlo, hhi⟩
    exact ⟨⟨ha1, Nat.le_floor hhi⟩, hlo, hhi⟩

lemma mem_halfOpenWindow_iff {D c : ℝ} {a : ℕ} :
    a ∈ halfOpenWindow D c ↔ 1 ≤ a ∧ D ^ c < (a : ℝ) ∧ (a : ℝ) ≤ D := by
  unfold halfOpenWindow
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha1, _⟩, hlo, hhi⟩; exact ⟨ha1, hlo, hhi⟩
  · rintro ⟨ha1, hlo, hhi⟩
    exact ⟨⟨ha1, Nat.le_floor hhi⟩, hlo, hhi⟩

/-- The equal-sum event on a finite window `W : Finset ℕ`. -/
def eqSumEventOn (W : Finset ℕ) (k : ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasKEqualSums (randomSet ω ∩ (W : Set ℕ)) k}

lemma eqSumEventOn_depends_only (W : Finset ℕ) (k : ℕ) :
    ∃ P : (W → Bool) → Prop, eqSumEventOn W k = {ω | P (W.restrict ω)} := by
  refine ⟨fun f => HasKEqualSums ({a : ℕ | ∃ ha : a ∈ W, f ⟨a, ha⟩ = true}) k, ?_⟩
  ext ω
  simp only [eqSumEventOn, Set.mem_ofPred_eq, randomSet, Finset.restrict]
  have hset : ({a : ℕ | ω a = true} ∩ (W : Set ℕ)) = {a : ℕ | ∃ ha : a ∈ W, ω a = true} := by
    ext a; simp [and_comm]
  rw [hset]

lemma measurableSet_eqSumEventOn (W : Finset ℕ) (k : ℕ) :
    MeasurableSet (eqSumEventOn W k) := by
  obtain ⟨P, hP⟩ := eqSumEventOn_depends_only W k
  rw [hP]
  exact measurableSet_restrict_pred W P

/-- Probability that `𝒜 ∩ [D^c, D]` contains `k` distinct subsets with equal sums. -/
noncomputable def eqSumProb (k : ℕ) (D c : ℝ) : ℝ :=
  (fgkMeasure (eqSumEventOn (closedWindow D c) k)).toReal

/-- Probability that `𝒜 ∩ (D^c, D]` contains `k` distinct subsets with equal sums. -/
noncomputable def eqSumProbHalfOpen (k : ℕ) (D c : ℝ) : ℝ :=
  (fgkMeasure (eqSumEventOn (halfOpenWindow D c) k)).toReal

lemma eqSumProb_le_one (k : ℕ) (D c : ℝ) : eqSumProb k D c ≤ 1 := by
  unfold eqSumProb
  have hle : fgkMeasure (eqSumEventOn (closedWindow D c) k) ≤ 1 := by
    calc fgkMeasure _ ≤ fgkMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

lemma eqSumProbHalfOpen_le_eqSumProb (k : ℕ) {D c : ℝ} :
    eqSumProbHalfOpen k D c ≤ eqSumProb k D c := by
  unfold eqSumProbHalfOpen eqSumProb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  refine hω.mono_set ?_
  intro a ⟨ha1, ha2⟩
  refine ⟨ha1, ?_⟩
  simp only [Finset.mem_coe, closedWindow, halfOpenWindow, Finset.mem_filter] at ha2 ⊢
  exact ⟨ha2.1, le_of_lt ha2.2.1, ha2.2.2⟩

/-- The closed and half-open window probabilities differ by at most `D^(-c)` for `D ≥ 1, c > 0`. -/
lemma eqSumProb_sub_halfOpen_le (k : ℕ) {D c : ℝ} (hD : 1 ≤ D) (hc : 0 < c) :
    eqSumProb k D c - eqSumProbHalfOpen k D c ≤ D ^ (-c) := by
  have hD0 : 0 ≤ D := by linarith
  have hDc_ge : 1 ≤ D ^ c := Real.one_le_rpow hD (le_of_lt hc)
  by_cases hex : ∃ m : ℕ, (m : ℝ) = D ^ c
  · rcases hex with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by exact_mod_cast (hm ▸ hDc_ge : (1 : ℝ) ≤ (m : ℝ))
    have hsub : eqSumEventOn (closedWindow D c) k ⊆
        eqSumEventOn (halfOpenWindow D c) k ∪ {ω | ω m = true} := by
      intro ω hω
      by_cases hwm : ω m = true
      · exact Or.inr hwm
      · left
        refine hω.mono_set ?_
        intro a ⟨ha_in, ha_win⟩
        refine ⟨ha_in, ?_⟩
        rw [Finset.mem_coe, mem_closedWindow_iff] at ha_win
        rw [Finset.mem_coe, mem_halfOpenWindow_iff]
        refine ⟨ha_win.1, ?_, ha_win.2.2⟩
        rcases lt_or_eq_of_le ha_win.2.1 with hlt | heq
        · exact hlt
        · exfalso
          have ham : a = m := by exact_mod_cast (heq.symm.trans hm.symm)
          subst ham
          exact hwm ha_in
    have hmeas_le : fgkMeasure (eqSumEventOn (closedWindow D c) k) ≤
        fgkMeasure (eqSumEventOn (halfOpenWindow D c) k) + fgkMeasure {ω | ω m = true} :=
      le_trans (measure_mono hsub) (measure_union_le _ _)
    have htr : eqSumProb k D c ≤ eqSumProbHalfOpen k D c + (fgkMeasure {ω | ω m = true}).toReal := by
      unfold eqSumProb eqSumProbHalfOpen
      calc (fgkMeasure (eqSumEventOn (closedWindow D c) k)).toReal
          ≤ (fgkMeasure (eqSumEventOn (halfOpenWindow D c) k) + fgkMeasure {ω | ω m = true}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hmeas_le
        _ = _ := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    rw [fgkMeasure_coord_true m hm1, ENNReal.toReal_inv, ENNReal.toReal_natCast, hm,
      ← Real.rpow_neg hD0] at htr
    linarith
  · have hwin : closedWindow D c = halfOpenWindow D c := by
      ext a
      rw [mem_closedWindow_iff, mem_halfOpenWindow_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
        intro heq
        exact hex ⟨a, heq.symm⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, le_of_lt h2, h3⟩
    have heq : eqSumProb k D c = eqSumProbHalfOpen k D c := by
      unfold eqSumProb eqSumProbHalfOpen; rw [hwin]
    rw [heq, sub_self]
    exact Real.rpow_nonneg hD0 _

lemma tendsto_eqSumProb_iff_halfOpen (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℝ => eqSumProb k D c) atTop (nhds 1) ↔
    Tendsto (fun D : ℝ => eqSumProbHalfOpen k D c) atTop (nhds 1) := by
  constructor
  · intro h
    have hsub : Tendsto (fun D : ℝ => eqSumProb k D c - D ^ (-c)) atTop (nhds 1) := by
      simpa using h.sub (tendsto_rpow_neg_atTop hc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub h ?_
      (Eventually.of_forall fun D => eqSumProbHalfOpen_le_eqSumProb k)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    have := eqSumProb_sub_halfOpen_le k hD hc
    linarith
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (Eventually.of_forall fun D => eqSumProbHalfOpen_le_eqSumProb k)
      (Eventually.of_forall fun D => eqSumProb_le_one k D c)

/-- An exponent `c ∈ (0, 1)` is achievable for `k` equal-sum subsets if the probability tends to `1`. -/
def IsAchievableExponent (k : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ Tendsto (fun D : ℝ => eqSumProb k D c) atTop (nhds 1)

/-- The FGK threshold `β_k = sup {c ∈ (0, 1) : P(𝒜 ∩ [D^c, D] has k equal-sum subsets) → 1}`. -/
noncomputable def beta (k : ℕ) : ℝ :=
  sSup {c : ℝ | IsAchievableExponent k c}

lemma isAchievableExponent_mono_c {k : ℕ} {c c' : ℝ}
    (hc'0 : 0 < c') (hc'c : c' ≤ c) (h : IsAchievableExponent k c) :
    IsAchievableExponent k c' := by
  refine ⟨hc'0, lt_of_le_of_lt hc'c h.2.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.2.2 tendsto_const_nhds ?_
    (Eventually.of_forall fun D => eqSumProb_le_one k D c')
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
  unfold eqSumProb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  refine hω.mono_set ?_
  intro a ⟨ha1, ha2⟩
  refine ⟨ha1, ?_⟩
  rw [Finset.mem_coe, mem_closedWindow_iff] at ha2 ⊢
  refine ⟨ha2.1, le_trans (Real.rpow_le_rpow_of_exponent_le hD hc'c) ha2.2.1, ha2.2.2⟩

lemma bddAbove_achievable (k : ℕ) : BddAbove {c : ℝ | IsAchievableExponent k c} :=
  ⟨1, fun _ hc => le_of_lt hc.2.1⟩

lemma beta_nonneg (k : ℕ) : 0 ≤ beta k := by
  unfold beta
  by_cases hne : ({c : ℝ | IsAchievableExponent k c}).Nonempty
  · obtain ⟨c, hc⟩ := hne
    exact le_trans (le_of_lt hc.1) (le_csSup (bddAbove_achievable k) hc)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma beta_le_one (k : ℕ) : beta k ≤ 1 := by
  unfold beta
  by_cases hne : ({c : ℝ | IsAchievableExponent k c}).Nonempty
  · exact csSup_le hne fun _ hc => le_of_lt hc.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

lemma le_beta_of_achievable {k : ℕ} {c : ℝ} (h : IsAchievableExponent k c) :
    c ≤ beta k :=
  le_csSup (bddAbove_achievable k) h

lemma isAchievableExponent_of_lt_beta {k : ℕ} {c : ℝ} (hc0 : 0 < c) (hcb : c < beta k) :
    IsAchievableExponent k c := by
  have hne : ({x : ℝ | IsAchievableExponent k x}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    unfold beta at hcb
    rw [hempty, Real.sSup_empty] at hcb
    linarith
  obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hne hcb
  exact isAchievableExponent_mono_c hc0 (le_of_lt hcc') hc'

/-- The FGK exponent ratio `log k / log(1 / β_k)`. -/
noncomputable def zetaRatio (k : ℕ) : ℝ :=
  Real.log (k : ℝ) / Real.log (1 / beta k)

/-- Lower limiting exponent `ζ_- = liminf_{k → ∞} log k / log(1 / β_k)`. -/
noncomputable def zetaLower : ℝ :=
  liminf zetaRatio atTop

/-- Upper limiting exponent `ζ_+ = limsup_{k → ∞} log k / log(1 / β_k)`. -/
noncomputable def zetaUpper : ℝ :=
  limsup zetaRatio atTop

end EqualSumsRandomSets
