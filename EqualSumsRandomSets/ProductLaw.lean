import EqualSumsRandomSets.RenewalPathCore

/-!
# Finite Product Measures, Conditional Independence, and Conditional Entropy

Reusable product-measure Fubini lemmas on finite function spaces `ι → γ`:
- marginals on coordinate subsets,
- expectation splitting for disjoint coordinate dependencies,
- block conditional independence given a strict-future coordinate restriction,
- exact conditional entropy formula `H(g(F, U_{i0}) | F) = 𝔼[H(g(F, U_{i0}))]`,
- elementary entropy identities (`finEntropy_two_uniform`, `finEntropy_three_ternary`,
  `ternaryEnt_le_log_three`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Product PMFs and coordinate-splitting equivalences -/

/-- Coordinate restriction of `ω : ι → γ` to `{i // P i}`. -/
def piRestrict {ι γ : Type*} (P : ι → Prop) (ω : ι → γ) : {i // P i} → γ :=
  fun i => ω i.1

/-- Splitting equivalence `(ι → γ) ≃ ({i // P i} → γ) × ({i // ¬ P i} → γ)`. -/
def piSplitEquiv {ι γ : Type*} (P : ι → Prop) [DecidablePred P] :
    (ι → γ) ≃ ({i // P i} → γ) × ({i // ¬ P i} → γ) where
  toFun ω := (fun i => ω i.1, fun i => ω i.1)
  invFun p i := if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv ω := funext fun i => by by_cases h : P i <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · funext ⟨i, h⟩; simp [h]
    · funext ⟨i, h⟩; simp [h]

/-- Product probability mass function on `ι → γ` with coordinate marginals `w i`. -/
def prodPMF {ι γ : Type*} [Fintype ι] (w : ι → γ → ℝ) (ω : ι → γ) : ℝ :=
  ∏ i : ι, w i (ω i)

lemma prodPMF_nonneg {ι γ : Type*} [Fintype ι] {w : ι → γ → ℝ}
    (hw0 : ∀ i x, 0 ≤ w i x) (ω : ι → γ) :
    0 ≤ prodPMF w ω :=
  Finset.prod_nonneg fun i _ => hw0 i (ω i)

lemma prodPMF_sum_eq_one {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1) :
    ∑ ω : ι → γ, prodPMF w ω = 1 := by
  unfold prodPMF
  rw [← Fintype.prod_sum]
  simp [hw1]

lemma prodPMF_split_apply {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → γ → ℝ) (P : ι → Prop) [DecidablePred P] (ω : ι → γ) :
    prodPMF w ω =
      prodPMF (fun i : {i // P i} => w i.1) (piRestrict P ω) *
      prodPMF (fun i : {i // ¬ P i} => w i.1) (piRestrict (fun i => ¬ P i) ω) := by
  unfold prodPMF piRestrict
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P (fun i => w i (ω i))]
  congr 1
  · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i // P i}))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i // ¬ P i}))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun _ _ => rfl)

lemma prodPMF_sum_split {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (w : ι → γ → ℝ) (P : ι → Prop) [DecidablePred P] (f : (ι → γ) → ℝ) :
    ∑ ω : ι → γ, prodPMF w ω * f ω =
      ∑ p1 : {i // P i} → γ, ∑ p2 : {i // ¬ P i} → γ,
        prodPMF (fun i : {i // P i} => w i.1) p1 *
        prodPMF (fun i : {i // ¬ P i} => w i.1) p2 *
        f ((piSplitEquiv P).symm (p1, p2)) := by
  rw [Fintype.sum_equiv (piSplitEquiv P) _
    (fun p => prodPMF w ((piSplitEquiv P).symm p) * f ((piSplitEquiv P).symm p))
    (fun ω => by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  rw [prodPMF_split_apply w P]
  have h1 : piRestrict P ((piSplitEquiv P).symm (p1, p2)) = p1 := by
    funext ⟨i, hi⟩; simp [piRestrict, piSplitEquiv, hi]
  have h2 : piRestrict (fun i => ¬ P i) ((piSplitEquiv P).symm (p1, p2)) = p2 := by
    funext ⟨i, hi⟩; simp [piRestrict, piSplitEquiv, hi]
  rw [h1, h2]

/-- Marginal of `prodPMF w` on `{i // P i}` is `prodPMF (fun i => w i.1)`. -/
lemma prodPMF_marginal_subtype {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P] (z : {i // P i} → γ) :
    pushforwardLaw (prodPMF w) (piRestrict P) z =
      prodPMF (fun i : {i // P i} => w i.1) z := by
  unfold pushforwardLaw
  have hrew : (∑ ω : ι → γ, if piRestrict P ω = z then prodPMF w ω else 0) =
      ∑ ω : ι → γ, prodPMF w ω * (if piRestrict P ω = z then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [hrew, prodPMF_sum_split w P]
  have hres : ∀ (p1 : {i // P i} → γ) (p2 : {i // ¬ P i} → γ),
      piRestrict P ((piSplitEquiv P).symm (p1, p2)) = p1 := fun p1 p2 => by
    funext ⟨i, hi⟩; simp [piRestrict, piSplitEquiv, hi]
  simp_rw [hres]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, mul_one, ← Finset.mul_sum]
    rw [prodPMF_sum_eq_one (w := fun i : {i // ¬ P i} => w i.1) (fun i => hw1 i.1), mul_one]
  · intro p1 _ hp1; simp [hp1]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Expectation of a product of functions depending on complementary coordinate sets factorizes. -/
lemma prodPMF_expect_split {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (w : ι → γ → ℝ) (P : ι → Prop) [DecidablePred P]
    (f : ({i // P i} → γ) → ℝ) (g : ({i // ¬ P i} → γ) → ℝ) :
    ∑ ω : ι → γ, prodPMF w ω * (f (piRestrict P ω) * g (piRestrict (fun i => ¬ P i) ω)) =
      (∑ p1 : {i // P i} → γ, prodPMF (fun i : {i // P i} => w i.1) p1 * f p1) *
      (∑ p2 : {i // ¬ P i} → γ, prodPMF (fun i : {i // ¬ P i} => w i.1) p2 * g p2) := by
  rw [prodPMF_sum_split w P]
  have h1 : ∀ (p1 : {i // P i} → γ) (p2 : {i // ¬ P i} → γ),
      piRestrict P ((piSplitEquiv P).symm (p1, p2)) = p1 := fun p1 p2 => by
    funext ⟨i, hi⟩; simp [piRestrict, piSplitEquiv, hi]
  have h2 : ∀ (p1 : {i // P i} → γ) (p2 : {i // ¬ P i} → γ),
      piRestrict (fun i => ¬ P i) ((piSplitEquiv P).symm (p1, p2)) = p2 := fun p1 p2 => by
    funext ⟨i, hi⟩; simp [piRestrict, piSplitEquiv, hi]
  simp_rw [h1, h2]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p2 _ => by ring

/-- Expectation of a function depending only on `{i // P i}` reduces to the marginal product PMF. -/
lemma prodPMF_expect_of_depends {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P] (f : ({i // P i} → γ) → ℝ) :
    ∑ ω : ι → γ, prodPMF w ω * f (piRestrict P ω) =
      ∑ p1 : {i // P i} → γ, prodPMF (fun i : {i // P i} => w i.1) p1 * f p1 := by
  have h := prodPMF_expect_split w P f (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, prodPMF_sum_eq_one (w := fun i : {i // ¬ P i} => w i.1) (fun i => hw1 i.1), mul_one]

/-- Expectation of a product of two functions depending on disjoint coordinate sets factorizes. -/
lemma prodPMF_expect_indep_disjoint {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ i, P i → ¬ Q i)
    (f g : (ι → γ) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ i, P i → ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ i, Q i → ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    ∑ ω : ι → γ, prodPMF w ω * (f ω * g ω) =
      (∑ ω : ι → γ, prodPMF w ω * f ω) * (∑ ω : ι → γ, prodPMF w ω * g ω) := by
  by_cases hne : Nonempty γ
  · obtain ⟨g0⟩ := hne
    let f0 : ({i // P i} → γ) → ℝ := fun p1 => f (fun i => if h : P i then p1 ⟨i, h⟩ else g0)
    let g0f : ({i // ¬ P i} → γ) → ℝ := fun p2 => g (fun i => if h : ¬ P i then p2 ⟨i, h⟩ else g0)
    have hf_eq : ∀ ω, f ω = f0 (piRestrict P ω) := fun ω =>
      hf ω _ fun i hi => by simp [piRestrict, hi]
    have hg_eq : ∀ ω, g ω = g0f (piRestrict (fun i => ¬ P i) ω) := fun ω =>
      hg ω _ fun i hi => by
        have hnp : ¬ P i := fun hp => hdisj i hp hi
        simp [piRestrict, hnp]
    simp_rw [hf_eq, hg_eq]
    rw [prodPMF_expect_split w P f0 g0f,
        prodPMF_expect_of_depends hw1 P f0,
        prodPMF_expect_of_depends hw1 (fun i => ¬ P i) g0f]
  · have hγ : IsEmpty γ := not_nonempty_iff.mp hne
    by_cases hi : Nonempty ι
    · obtain ⟨i0⟩ := hi
      have h0 : ∑ x : γ, w i0 x = 0 := Finset.sum_eq_zero fun x _ => hγ.elim x
      linarith [hw1 i0]
    · have hι : IsEmpty ι := not_nonempty_iff.mp hi
      have hU : Unique (ι → γ) :=
        { default := fun i => hι.elim i
          uniq := fun ω => funext fun i => hι.elim i }
      let ω0 : ι → γ := fun i => hι.elim i
      have hsum : ∀ h : (ι → γ) → ℝ, ∑ ω : ι → γ, h ω = h ω0 := fun h => by
        rw [Finset.sum_eq_single ω0]
        · intro ω _ hne0; exact absurd (hU.uniq ω ▸ (hU.uniq ω0).symm) hne0
        · intro h0; exact absurd (Finset.mem_univ ω0) h0
      have hprod1 : prodPMF w ω0 = 1 := Finset.prod_eq_one fun i _ => hι.elim i
      simp_rw [hsum, hprod1, one_mul]

/-- Changing coordinates along an equivalence preserves `prodPMF` expectations. -/
lemma prodPMF_expect_equiv {ι₁ ι₂ γ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype γ]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (w : ι₂ → γ → ℝ) (f : (ι₂ → γ) → ℝ) :
    ∑ ω : ι₂ → γ, prodPMF w ω * f ω =
      ∑ ω : ι₁ → γ, prodPMF (fun i => w (e i)) ω * f (fun j => ω (e.symm j)) := by
  let ePi : (ι₁ → γ) ≃ (ι₂ → γ) :=
    { toFun := fun ω j => ω (e.symm j)
      invFun := fun ω i => ω (e i)
      left_inv := fun ω => funext fun i => by simp
      right_inv := fun ω => funext fun j => by simp }
  rw [← Fintype.sum_equiv ePi
    (fun ω => prodPMF (fun i => w (e i)) ω * f (fun j => ω (e.symm j)))
    (fun ω => prodPMF w ω * f ω)]
  intro ω
  dsimp only [ePi, prodPMF]
  congr 1
  exact (Fintype.prod_equiv e (fun i => w (e i) (ω i)) (fun j => w j (ω (e.symm j)))
    (fun i => by simp))

/-! ## 2. Block conditional independence and conditional entropy on product spaces -/

/-- Exact conditional law of a block of single-coordinate functions given a disjoint
coordinate restriction `piRestrict P`. -/
theorem prodPMF_condLaw_block {ι γ κ β : Type*}
    [Fintype ι] [Fintype γ] [Fintype κ] [DecidableEq ι] [DecidableEq γ] [DecidableEq κ] [DecidableEq β]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P]
    (emb : κ → ι) (hemb_inj : Function.Injective emb) (hemb_notP : ∀ k, ¬ P (emb k))
    (g : κ → ({i // P i} → γ) → γ → β)
    (z : {i // P i} → γ) (hz : pushforwardLaw (prodPMF w) (piRestrict P) z ≠ 0)
    (v : κ → β) :
    rvCondLaw (prodPMF w) (fun ω k => g k (piRestrict P ω) (ω (emb k))) (piRestrict P) z v =
      ∏ k : κ, pushforwardLaw (w (emb k)) (g k z) (v k) := by
  have hz_eq : pushforwardLaw (prodPMF w) (piRestrict P) z =
      prodPMF (fun i : {i // P i} => w i.1) z :=
    prodPMF_marginal_subtype hw1 P z
  have hz_ne : prodPMF (fun i : {i // P i} => w i.1) z ≠ 0 := hz_eq ▸ hz
  unfold rvCondLaw
  rw [hz_eq, if_neg hz_ne, div_eq_iff hz_ne]
  unfold pushforwardLaw
  have hrew :
      (∑ ω : ι → γ,
        if ((fun k => g k (piRestrict P ω) (ω (emb k))) = v ∧ piRestrict P ω = z)
        then prodPMF w ω else 0) =
      ∑ ω : ι → γ, prodPMF w ω *
        ((if piRestrict P ω = z then (1 : ℝ) else 0) *
          ∏ k : κ, (if g k z (ω (emb k)) = v k then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hPz : piRestrict P ω = z
    · simp only [hPz, and_true, ↓reduceIte, one_mul]
      by_cases hv : (fun k => g k z (ω (emb k))) = v
      · rw [if_pos hv]
        have hprod : ∏ k : κ, (if g k z (ω (emb k)) = v k then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun k _ => by rw [if_pos (congrFun hv k)]
        rw [hprod, mul_one]
      · rw [if_neg hv]
        have hex : ∃ k : κ, g k z (ω (emb k)) ≠ v k := by
          by_contra hall; push Not at hall; exact hv (funext hall)
        rcases hex with ⟨k0, hk0⟩
        have hprod : ∏ k : κ, (if g k z (ω (emb k)) = v k then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [if_neg hk0])
        rw [hprod, mul_zero]
    · simp [hPz]
  rw [hrew]
  -- Split off `P` from `¬ P`.
  let φ : ({i // ¬ P i} → γ) → ℝ := fun p2 =>
    ∏ k : κ, (if g k z (p2 ⟨emb k, hemb_notP k⟩) = v k then (1 : ℝ) else 0)
  have hsplit := prodPMF_expect_split w P (fun p1 => if p1 = z then (1 : ℝ) else 0) φ
  have hlhs_eq :
      ∑ ω : ι → γ, prodPMF w ω *
        ((if piRestrict P ω = z then (1 : ℝ) else 0) *
          ∏ k : κ, (if g k z (ω (emb k)) = v k then (1 : ℝ) else 0)) =
      ∑ ω : ι → γ, prodPMF w ω *
        ((if piRestrict P ω = z then (1 : ℝ) else 0) * φ (piRestrict (fun i => ¬ P i) ω)) := by
    refine Finset.sum_congr rfl fun ω _ => rfl
  rw [hlhs_eq, hsplit]
  have hleft :
      ∑ p1 : {i // P i} → γ, prodPMF (fun i : {i // P i} => w i.1) p1 *
        (if p1 = z then (1 : ℝ) else 0) =
      prodPMF (fun i : {i // P i} => w i.1) z := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro p1 _ hp1; simp [hp1]
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [hleft, mul_comm (∏ k : κ, _)]
  congr 1
  -- Evaluate the `¬ P` expectation by factoring `prodPMF` into coordinatewise sums.
  let emb' : κ → {i // ¬ P i} := fun k => ⟨emb k, hemb_notP k⟩
  have hemb'_inj : Function.Injective emb' := fun k1 k2 h =>
    hemb_inj (congrArg Subtype.val h)
  let indCoord : {i // ¬ P i} → γ → ℝ := fun i x =>
    if h : ∃ k : κ, emb' k = i then
      let k := Classical.choose h
      if g k z x = v k then 1 else 0
    else 1
  have hφ_eq : ∀ p2 : {i // ¬ P i} → γ,
      φ p2 = ∏ i : {i // ¬ P i}, indCoord i (p2 i) := fun p2 => by
    dsimp only [φ]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb'))]
    · rw [Finset.prod_image (fun k1 _ k2 _ h => hemb'_inj h)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hex : ∃ k' : κ, emb' k' = emb' k := ⟨k, rfl⟩
      dsimp only [indCoord]
      rw [dif_pos hex]
      have hch : Classical.choose hex = k := hemb'_inj (Classical.choose_spec hex)
      rw [hch]
    · intro i _ hnot
      have hnex : ¬ ∃ k : κ, emb' k = i := by
        rintro ⟨k, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      dsimp only [indCoord]
      rw [dif_neg hnex]
  simp_rw [hφ_eq, prodPMF, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : {i // ¬ P i}) (x : γ) => w i.1 x * indCoord i x)]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb'))]
  · rw [Finset.prod_image (fun k1 _ k2 _ h => hemb'_inj h)]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hex : ∃ k' : κ, emb' k' = emb' k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := hemb'_inj (Classical.choose_spec hex)
    have hterm : ∀ x : γ, w (emb' k).1 x * indCoord (emb' k) x =
        if g k z x = v k then w (emb k) x else 0 := fun x => by
      dsimp only [indCoord]
      rw [dif_pos hex, hch]
      split_ifs <;> simp [emb']
    simp_rw [hterm]
  · intro i _ hnot
    have hnex : ¬ ∃ k : κ, emb' k = i := by
      rintro ⟨k, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    simp only [indCoord, dif_neg hnex, mul_one]
    exact hw1 i.1

/-- Single-coordinate specialization of `prodPMF_condLaw_block`. -/
lemma prodPMF_condLaw_single {ι γ β : Type*}
    [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [DecidableEq β]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P]
    (i0 : ι) (hi0 : ¬ P i0)
    (g : ({i // P i} → γ) → γ → β)
    (z : {i // P i} → γ) (hz : pushforwardLaw (prodPMF w) (piRestrict P) z ≠ 0) (y : β) :
    rvCondLaw (prodPMF w) (fun ω => g (piRestrict P ω) (ω i0)) (piRestrict P) z y =
      pushforwardLaw (w i0) (g z) y := by
  have h := prodPMF_condLaw_block hw1 P (fun (_ : Unit) => i0)
    (fun a b _ => by cases a; cases b; rfl) (fun _ => hi0)
    (fun _ => g) z hz (fun _ => y)
  have heq : rvCondLaw (prodPMF w) (fun ω (_ : Unit) => g (piRestrict P ω) (ω i0))
      (piRestrict P) z (fun _ => y) =
      rvCondLaw (prodPMF w) (fun ω => g (piRestrict P ω) (ω i0)) (piRestrict P) z y := by
    unfold rvCondLaw pushforwardLaw
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun ω _ => by simp [funext_iff]
  rw [heq] at h
  simpa using h

/-- Conditional independence of a block of single-coordinate functions given `piRestrict P`
(exact interface required by `quotientEntropy_ge_sum_retained`). -/
theorem prodPMF_condIndep_block {ι γ κ β : Type*}
    [Fintype ι] [Fintype γ] [Fintype κ] [DecidableEq ι] [DecidableEq γ] [DecidableEq κ] [DecidableEq β]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P]
    (emb : κ → ι) (hemb_inj : Function.Injective emb) (hemb_notP : ∀ k, ¬ P (emb k))
    (g : κ → ({i // P i} → γ) → γ → β)
    (z : {i // P i} → γ) (hz : pushforwardLaw (prodPMF w) (piRestrict P) z ≠ 0)
    (v : κ → β) :
    rvCondLaw (prodPMF w) (fun ω k => g k (piRestrict P ω) (ω (emb k))) (piRestrict P) z v =
      ∏ k : κ, rvCondLaw (prodPMF w) (fun ω => g k (piRestrict P ω) (ω (emb k)))
        (piRestrict P) z (v k) := by
  rw [prodPMF_condLaw_block hw1 P emb hemb_inj hemb_notP g z hz v]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (prodPMF_condLaw_single hw1 P (emb k) (hemb_notP k) (g k) z hz (v k)).symm

/-- Exact conditional entropy `H(g(F, U_{i0}) | F) = 𝔼[H(g(F, U_{i0}))]` for `i0 ∉ P`. -/
theorem prodPMF_rvCondEntropy_eq {ι γ β : Type*}
    [Fintype ι] [Fintype γ] [Fintype β] [DecidableEq ι] [DecidableEq γ] [DecidableEq β]
    {w : ι → γ → ℝ} (hw1 : ∀ i, ∑ x : γ, w i x = 1)
    (P : ι → Prop) [DecidablePred P]
    (i0 : ι) (hi0 : ¬ P i0)
    (g : ({i // P i} → γ) → γ → β) :
    rvCondEntropy (prodPMF w) (fun ω => g (piRestrict P ω) (ω i0)) (piRestrict P) =
      ∑ ω : ι → γ, prodPMF w ω * finEntropy (pushforwardLaw (w i0) (g (piRestrict P ω))) := by
  rw [prodPMF_expect_of_depends hw1 P (fun z => finEntropy (pushforwardLaw (w i0) (g z)))]
  unfold rvCondEntropy
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [prodPMF_marginal_subtype hw1 P z]
  by_cases hz : prodPMF (fun i : {i // P i} => w i.1) z = 0
  · simp [hz]
  · congr 1
    have hz' : pushforwardLaw (prodPMF w) (piRestrict P) z ≠ 0 := by
      rwa [prodPMF_marginal_subtype hw1 P z]
    unfold finEntropy
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [prodPMF_condLaw_single hw1 P i0 hi0 g z hz' y]

/-! ## 3. Elementary entropy identities and upper bound `ternaryEnt p ≤ log 3` -/

lemma ternaryEnt_le_log_three {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ternaryEnt p ≤ Real.log 3 := by
  have hq0 : 0 < (1 - p) / 2 := by linarith
  have h1 : Real.log (1 / (3 * p)) ≤ 1 / (3 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (2 / (3 * (1 - p))) ≤ 2 / (3 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiff : ternaryEnt p - Real.log 3 =
      p * Real.log (1 / (3 * p)) + (1 - p) * Real.log (2 / (3 * (1 - p))) := by
    unfold ternaryEnt shannonTerm
    rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr hq0)]
    have h1p : 1 - p ≠ 0 := by linarith
    have hl1 : Real.log ((1 - p) / 2) = Real.log (1 - p) - Real.log 2 :=
      Real.log_div h1p (by norm_num)
    have hl2 : Real.log (1 / (3 * p)) = -(Real.log 3 + Real.log p) := by
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
          Real.log_mul (by norm_num) hp0.ne']
    have hl3 : Real.log (2 / (3 * (1 - p))) = Real.log 2 - (Real.log 3 + Real.log (1 - p)) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) h1p]
    rw [hl1, hl2, hl3]
    ring
  have hmul1 : p * Real.log (1 / (3 * p)) ≤ p * (1 / (3 * p) - 1) :=
    mul_le_mul_of_nonneg_left h1 hp0.le
  have hmul2 : (1 - p) * Real.log (2 / (3 * (1 - p))) ≤ (1 - p) * (2 / (3 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hrhs : p * (1 / (3 * p) - 1) + (1 - p) * (2 / (3 * (1 - p)) - 1) = 0 := by
    have h1p : (1 - p) ≠ 0 := by linarith
    field_simp [hp0.ne', h1p]
    ring
  linarith

lemma finEntropy_two_uniform {β : Type*} [Fintype β] [DecidableEq β]
    {q : β → ℝ} {a b : β} (hab : a ≠ b)
    (ha : q a = 1 / 2) (hb : q b = 1 / 2)
    (hother : ∀ x, x ≠ a → x ≠ b → q x = 0) :
    finEntropy q = Real.log 2 := by
  unfold finEntropy
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset β))]
  · rw [Finset.sum_pair hab, ha, hb]
    unfold shannonTerm
    rw [if_neg (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0)]
    rw [one_div, Real.log_inv]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hother x hx.1 hx.2]; simp [shannonTerm]

lemma finEntropy_three_ternary {β : Type*} [Fintype β] [DecidableEq β]
    {q : β → ℝ} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : ℝ} (ha : q a = p) (hb : q b = (1 - p) / 2) (hc : q c = (1 - p) / 2)
    (hother : ∀ x, x ≠ a → x ≠ b → x ≠ c → q x = 0) :
    finEntropy q = ternaryEnt p := by
  unfold finEntropy ternaryEnt
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset β))]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ha, hb, hc]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hother x hx.1 hx.2.1 hx.2.2]; simp [shannonTerm]

lemma finEntropy_point_mass {β : Type*} [Fintype β] [DecidableEq β]
    {q : β → ℝ} {a : β} (ha : q a = 1) (hother : ∀ x, x ≠ a → q x = 0) :
    finEntropy q = 0 := by
  unfold finEntropy
  rw [Finset.sum_eq_single a]
  · rw [ha]; simp [shannonTerm]
  · intro x _ hxa; rw [hother x hxa]; simp [shannonTerm]
  · intro h; exact absurd (Finset.mem_univ a) h

end EqualSumsRandomSets
