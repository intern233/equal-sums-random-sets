import EqualSumsRandomSets.TypicalPerms
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Monic Finite-Field Polynomials: `polyDivisorDelta` Exponential Tail, Tightness, Moments, and Log-Expectation

Proves all upper-tail, tightness, small-fractional-moment, and log-expectation bounds for
the divisor-degree concentration `Δ_q(f)` of a uniform random monic polynomial `f ∈ 𝔽_q[t]`
of degree `N`, uniformly over ALL finite fields `Fq` (`q = |Fq| ≥ 2`) and all `N ≥ 2`,
at exponent `193 / 500`:
1. `monicPolys Fq N` (bijective with `Fin N → Fq`, cardinality `q^N`) and `polyDivisorDelta Fq f`.
2. Unified double-counting identity `sum_deg_subPolys_eq` on `SubPolys`, yielding:
   * `sum_dvd_irredCount_eq`: `∑_{d | M} d * I_q(d) = q^M` (10 lines, zero Galois theory!),
   * `polyRoughProb_le`: `r(M, y) ≤ 1 / y` (4 lines!),
   * `polySmoothProb_le`: `s(N, y) ≤ 8 * exp(-N / (4 * y))` (12 lines!).
3. Deterministic factorization `polyDivisorDelta_le_mul_concentration`, finite-box geometric
   Euler product `≤ 4 * exp 9` (uniform in `q ≥ 2`!), and stochastic dominance of the distinct
   degree support by `fgkAtomModel` via `bernoulliWeight_mono_prob`.
4. `polyDivisorDelta_exp_tail`, `polyDivisorDelta_tight`, `polyDivisorDelta_small_moments`,
   and `polyDivisorDelta_log_expectation`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators Classical Polynomial
open Finset

/-! ## 1. Monic Polynomials, Irreducibles, and `polyDivisorDelta` -/

section FiniteFieldPolys

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- The finite set of all monic polynomials of degree `N` over a finite field `Fq`. -/
noncomputable def monicPolys (N : ℕ) : Finset Fq[X] :=
  (Finset.univ : Finset (Fin N → Fq)).image fun c =>
    Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1

/-- The finite set of all monic irreducible polynomials of degree `d` over `Fq`. -/
noncomputable def monicIrreds (d : ℕ) : Finset Fq[X] :=
  (monicPolys Fq d).filter Irreducible

/-- Number `I_q(d)` of monic irreducible polynomials of degree `d` over `Fq`. -/
noncomputable def irredCount (d : ℕ) : ℕ :=
  (monicIrreds Fq d).card

/-- Divisor-degree concentration of a polynomial `f ∈ Fq[X]`:
`Δ_q(f) = max_{0 ≤ m ≤ deg f} #{g monic : g ∣ f ∧ deg g = m}`. -/
noncomputable def polyDivisorDelta (f : Fq[X]) : ℕ :=
  (Finset.range (f.natDegree + 1)).sup fun m =>
    ((monicPolys Fq m).filter (· ∣ f)).card

omit [DecidableEq Fq] in
lemma card_Fq_ge_two : 2 ≤ Fintype.card Fq :=
  Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩

omit [Fintype Fq] [DecidableEq Fq] in
lemma coeff_monicGen (N : ℕ) (c : Fin N → Fq) (d : ℕ) :
    (Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1).coeff d =
      if d = N then 1 else if h : d < N then c ⟨d, h⟩ else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  have hsum : ∑ i : Fin N, (Polynomial.C (c i) * Polynomial.X ^ i.1).coeff d =
      if h : d < N then c ⟨d, h⟩ else 0 := by
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hd : d < N
    · rw [dif_pos hd]
      rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro i _ hne
        have : d ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hd]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : d ≠ i.1 := by omega
      simp [this]
  rw [hsum]
  by_cases hdN : d = N
  · subst hdN; simp
  · simp [hdN]

lemma mem_monicPolys_iff {N : ℕ} {f : Fq[X]} :
    f ∈ monicPolys Fq N ↔ f.Monic ∧ f.natDegree = N := by
  unfold monicPolys
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    have hdeg_le : (Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      rw [coeff_monicGen, if_neg (by omega), dif_neg (by omega)]
    have hcoeffN : (Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1).coeff N = 1 := by
      rw [coeff_monicGen, if_pos rfl]
    have hdeg_ge : N ≤ (Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffN]; exact one_ne_zero)
    have hdeg : (Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree = N :=
      le_antisymm hdeg_le hdeg_ge
    refine ⟨?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeffN]
  · rintro ⟨hmon, hdeg⟩
    refine ⟨fun i => f.coeff i.1, ?_⟩
    ext d
    rw [coeff_monicGen]
    by_cases hdN : d = N
    · subst hdN; rw [if_pos rfl, ← hdeg]; exact hmon.leadingCoeff.symm
    · rw [if_neg hdN]
      by_cases hdlt : d < N
      · rw [dif_pos hdlt]
      · rw [dif_neg hdlt]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma card_monicPolys (N : ℕ) : (monicPolys Fq N).card = (Fintype.card Fq) ^ N := by
  unfold monicPolys
  rw [Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ heq
    funext i
    have := congrArg (fun p : Fq[X] => p.coeff i.1) heq
    simp only [coeff_monicGen, if_neg (ne_of_lt i.2), dif_pos i.2] at this
    exact this

lemma polyDivisorDelta_pos (f : Fq[X]) : 1 ≤ polyDivisorDelta Fq f := by
  have h0 : 0 ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have hge := Finset.le_sup (f := fun m => ((monicPolys Fq m).filter (· ∣ f)).card) h0
  have h1mem : (1 : Fq[X]) ∈ (monicPolys Fq 0).filter (· ∣ f) :=
    Finset.mem_filter.mpr ⟨(mem_monicPolys_iff Fq).mpr ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩, one_dvd f⟩
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, h1mem⟩)).trans hge

/-! ## 2. Normalized Factors, Multiplicities, and Unified Double-Counting -/

/-- The normalized irreducible factor multiset of `f ∈ Fq[X]`. -/
noncomputable def polyNF (f : Fq[X]) : Multiset Fq[X] :=
  UniqueFactorizationMonoid.normalizedFactors f

omit [Fintype Fq] in
lemma polyNF_prod_eq_of_monic {f : Fq[X]} (hf : f.Monic) : (polyNF Fq f).prod = f := by
  have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
  rw [hf.leadingCoeff, map_one, one_mul] at h
  exact h

omit [Fintype Fq] in
lemma mem_polyNF_iff {f P : Fq[X]} (hf : f ≠ 0) :
    P ∈ polyNF Fq f ↔ Irreducible P ∧ P.Monic ∧ P ∣ f :=
  Polynomial.mem_normalizedFactors_iff hf

lemma mem_monicIrreds_of_mem_polyNF {f P : Fq[X]} (hf : f ≠ 0) (hP : P ∈ polyNF Fq f) :
    P ∈ monicIrreds Fq P.natDegree ∧ 1 ≤ P.natDegree := by
  have ⟨hirr, hmon, _⟩ := (mem_polyNF_iff Fq hf).mp hP
  have hdeg1 : 1 ≤ P.natDegree := by
    by_contra h0; have hd0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    rw [hP1] at hirr; exact hirr.not_isUnit isUnit_one
  exact ⟨Finset.mem_filter.mpr ⟨(mem_monicPolys_iff Fq).mpr ⟨hmon, rfl⟩, hirr⟩, hdeg1⟩

omit [Fintype Fq] in
lemma polyNF_mul {f g : Fq[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyNF Fq (f * g) = polyNF Fq f + polyNF Fq g :=
  UniqueFactorizationMonoid.normalizedFactors_mul hf hg

omit [Fintype Fq] in
lemma polyNF_pow {P : Fq[X]} (hP : P ≠ 0) (a : ℕ) :
    polyNF Fq (P ^ a) = a • polyNF Fq P := by
  induction a with
  | zero => simp [polyNF]
  | succ k ih =>
    rw [pow_succ, polyNF_mul Fq (pow_ne_zero k hP) hP, ih, succ_nsmul]

omit [Fintype Fq] in
lemma polyNF_irred {P : Fq[X]} (hmon : P.Monic) (hirr : Irreducible P) :
    polyNF Fq P = {P} := by
  have h1 := UniqueFactorizationMonoid.normalizedFactors_irreducible hirr
  have hnorm : normalize P = P := (Polynomial.normalize_eq_self_iff_monic hmon.ne_zero).mpr hmon
  simpa [polyNF, hnorm] using h1

omit [Fintype Fq] in
lemma natDegree_eq_sum_polyNF {f : Fq[X]} (hf : f.Monic) :
    f.natDegree = ((polyNF Fq f).map Polynomial.natDegree).sum := by
  have hprod := polyNF_prod_eq_of_monic Fq hf
  have hall : ∀ P ∈ polyNF Fq f, P.Monic := fun P hP => ((mem_polyNF_iff Fq hf.ne_zero).mp hP).2.1
  have hgen : ∀ s : Multiset Fq[X], (∀ P ∈ s, P.Monic) →
      s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha : a.Monic := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ P ∈ t, P.Monic := fun P hP => hs P (Multiset.mem_cons_of_mem hP)
      have ht_mon : t.prod.Monic := Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one ht
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Polynomial.natDegree_mul ha.ne_zero ht_mon.ne_zero, ih ht]
  conv_lhs => rw [← hprod]
  exact hgen (polyNF Fq f) hall

omit [Fintype Fq] in
lemma monic_dvd_iff_polyNF_le {g f : Fq[X]} (hg : g.Monic) (hf : f.Monic) :
    g ∣ f ↔ polyNF Fq g ≤ polyNF Fq f := by
  constructor
  · rintro ⟨h, rfl⟩
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hf.ne_zero
    rw [polyNF_mul Fq hg.ne_zero hh0]
    exact Multiset.le_add_right _ _
  · intro hle
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
    refine ⟨t.prod, ?_⟩
    rw [← polyNF_prod_eq_of_monic Fq hf, ht, Multiset.prod_add, polyNF_prod_eq_of_monic Fq hg]

omit [Fintype Fq] in
lemma monic_eq_iff_polyNF_eq {f g : Fq[X]} (hf : f.Monic) (hg : g.Monic) :
    f = g ↔ polyNF Fq f = polyNF Fq g :=
  ⟨fun h => h ▸ rfl, fun h => by rw [← polyNF_prod_eq_of_monic Fq hf, ← polyNF_prod_eq_of_monic Fq hg, h]⟩

/-- Monic polynomials of degree `M` whose irreducible factors all have degrees satisfying `Cond`. -/
noncomputable def subPolys (Cond : ℕ → Prop) (M : ℕ) : Finset Fq[X] :=
  (monicPolys Fq M).filter fun f => ∀ P ∈ polyNF Fq f, Cond P.natDegree

lemma mem_subPolys_iff {Cond : ℕ → Prop} {M : ℕ} {f : Fq[X]} :
    f ∈ subPolys Fq Cond M ↔ f ∈ monicPolys Fq M ∧ ∀ P ∈ polyNF Fq f, Cond P.natDegree := by
  unfold subPolys; simp only [Finset.mem_filter]

/-- **Unified Double-Counting Identity for `subPolys Fq Cond M`**:
for ANY degree predicate `Cond : ℕ → Prop` and ANY `M ≥ 1`,
`M * #(subPolys Cond M) = ∑_{k=1}^M (∑_{d | k, Cond d} d * I_q(d)) * #(subPolys Cond (M - k))`. -/
theorem sum_deg_subPolys_eq (Cond : ℕ → Prop) {M : ℕ} (_hM : 1 ≤ M) :
    M * (subPolys Fq Cond M).card =
      ∑ k ∈ Finset.Icc 1 M,
        (∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ Cond d then d * irredCount Fq d else 0) *
          (subPolys Fq Cond (M - k)).card := by
  let AllI : Finset Fq[X] := (Finset.Icc 1 M).biUnion (monicIrreds Fq)
  let Pairs : Finset (Fq[X] × ℕ) :=
    (AllI ×ˢ Finset.Icc 1 M).filter fun x => Cond x.1.natDegree ∧ x.2 * x.1.natDegree ≤ M
  -- Left-hand side: sum `f.natDegree = M` over `f ∈ subPolys Cond M`, and expand by `(P, a) ∈ Pairs` with `P^a ∣ f`!
  have hf_deg : ∀ f ∈ subPolys Fq Cond M,
      M = ∑ x ∈ Pairs, if x.1 ^ x.2 ∣ f then x.1.natDegree else 0 := by
    intro f hf
    have ⟨hfM, hfC⟩ := Finset.mem_filter.mp hf
    have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hfM
    rw [← hfdeg, natDegree_eq_sum_polyNF Fq hfmon]
    -- Rewrite `((polyNF f).map natDegree).sum = ∑ P ∈ (polyNF f).toFinset, (polyNF f).count P * P.natDegree`
    have hms : ((polyNF Fq f).map Polynomial.natDegree).sum =
        ∑ P ∈ (polyNF Fq f).toFinset, (polyNF Fq f).count P * P.natDegree := by
      have hgen : ∀ s : Multiset Fq[X],
          (s.map Polynomial.natDegree).sum = ∑ P ∈ s.toFinset, s.count P * P.natDegree := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase (s := t.toFinset)
              (f := fun P => (a ::ₘ t).count P * P.natDegree) ha]
            have her : ∑ P ∈ t.toFinset.erase a, (a ::ₘ t).count P * P.natDegree =
                ∑ P ∈ t.toFinset.erase a, t.count P * P.natDegree :=
              Finset.sum_congr rfl fun P hP => by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP)]
            rw [her, Multiset.count_cons_self]; ring
          · rw [Finset.sum_insert ha, Multiset.count_cons_self,
              Multiset.count_eq_zero.mpr (by simpa using ha)]
            have her : ∑ P ∈ t.toFinset, (a ::ₘ t).count P * P.natDegree =
                ∑ P ∈ t.toFinset, t.count P * P.natDegree :=
              Finset.sum_congr rfl fun P hP => by
                have hne : P ≠ a := fun h => ha (h ▸ hP)
                rw [Multiset.count_cons_of_ne hne]
            rw [her]; ring
      exact hgen (polyNF Fq f)
    rw [hms]
    -- Rewrite RHS as a double sum over `P ∈ AllI` and `a ∈ Icc 1 M`!
    have hsub_to : (polyNF Fq f).toFinset ⊆ AllI := by
      intro P hP
      have hPmem : P ∈ polyNF Fq f := Multiset.mem_toFinset.mp hP
      have ⟨hPirr, hP1⟩ := mem_monicIrreds_of_mem_polyNF Fq hfmon.ne_zero hPmem
      have hPle : P.natDegree ≤ M := by
        have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) P.natDegree
          (Multiset.mem_map.mpr ⟨P, hPmem, rfl⟩)
        rw [← natDegree_eq_sum_polyNF Fq hfmon, hfdeg] at hle; exact hle
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hP1, hPle⟩, hPirr⟩
    have hpow_dvd_iff : ∀ P ∈ AllI, ∀ a : ℕ, 1 ≤ a →
        (P ^ a ∣ f ↔ a ≤ (polyNF Fq f).count P) := by
      intro P hP a _
      obtain ⟨d, hd, hPirr⟩ := Finset.mem_biUnion.mp hP
      have ⟨hPmon, hPdeg⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1
      have hPi : Irreducible P := (Finset.mem_filter.mp hPirr).2
      rw [monic_dvd_iff_polyNF_le Fq (hPmon.pow a) hfmon, polyNF_pow Fq hPmon.ne_zero a,
        polyNF_irred Fq hPmon hPi, Multiset.nsmul_singleton, Multiset.le_iff_count]
      constructor
      · intro h; simpa using h P
      · intro h Q
        by_cases hQP : Q = P
        · subst hQP; simpa using h
        · rw [Multiset.count_replicate, if_neg (Ne.symm hQP)]; exact Nat.zero_le _
    have hrhs_eq : (∑ x ∈ Pairs, if x.1 ^ x.2 ∣ f then x.1.natDegree else 0) =
        ∑ P ∈ AllI, ∑ a ∈ Finset.Icc 1 M, if P ^ a ∣ f then P.natDegree else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have ⟨hxI, hxa⟩ := Finset.mem_product.mp hx
      rw [if_neg]; intro hdvd
      apply hnot; refine Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩
      · have hle := (hpow_dvd_iff x.1 hxI x.2 (Finset.mem_Icc.mp hxa).1).mp hdvd
        have hmem : x.1 ∈ polyNF Fq f := Multiset.count_pos.mp (by have := (Finset.mem_Icc.mp hxa).1; omega)
        exact hfC x.1 hmem
      · obtain ⟨d, _, hPirr⟩ := Finset.mem_biUnion.mp hxI
        have hPmon := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1).1
        have hle := Polynomial.natDegree_le_of_dvd hdvd hfmon.ne_zero
        rw [Polynomial.natDegree_pow' (by rw [hPmon.leadingCoeff, one_pow]; exact one_ne_zero), hfdeg] at hle
        exact hle
    rw [hrhs_eq]
    rw [← Finset.sum_subset hsub_to fun P hPI hnot => by
      have hc0 : (polyNF Fq f).count P = 0 := Multiset.count_eq_zero.mpr (by simpa using hnot)
      exact Finset.sum_eq_zero fun a ha => if_neg (by rw [hpow_dvd_iff P hPI a (Finset.mem_Icc.mp ha).1, hc0]; have := (Finset.mem_Icc.mp ha).1; omega)]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPI : P ∈ AllI := hsub_to hP
    have hc_le : (polyNF Fq f).count P ≤ M := by
      have hP1 : 1 ≤ P.natDegree := (mem_monicIrreds_of_mem_polyNF Fq hfmon.ne_zero (Multiset.mem_toFinset.mp hP)).2
      have h1 : (polyNF Fq f).count P * P.natDegree ≤ M := by
        rw [← hfdeg, natDegree_eq_sum_polyNF Fq hfmon, hms]
        exact Finset.single_le_sum (f := fun Q => (polyNF Fq f).count Q * Q.natDegree) (fun _ _ => Nat.zero_le _) hP
      nlinarith
    have hinner : ∑ a ∈ Finset.Icc 1 M, (if P ^ a ∣ f then P.natDegree else 0) =
        ∑ a ∈ Finset.Icc 1 ((polyNF Fq f).count P), P.natDegree := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ha1, _⟩, hdvd⟩; exact ⟨ha1, (hpow_dvd_iff P hPI a ha1).mp hdvd⟩
      · rintro ⟨ha1, hac⟩; exact ⟨⟨ha1, hac.trans hc_le⟩, (hpow_dvd_iff P hPI a ha1).mpr hac⟩
    rw [hinner, Finset.sum_const, Nat.card_Icc, show (polyNF Fq f).count P + 1 - 1 = (polyNF Fq f).count P by omega, smul_eq_mul]
  -- Swap sums over `f ∈ subPolys Cond M` and `x ∈ Pairs`!
  have hswap : M * (subPolys Fq Cond M).card =
      ∑ x ∈ Pairs, x.1.natDegree * ((subPolys Fq Cond M).filter fun f => x.1 ^ x.2 ∣ f).card := by
    calc M * (subPolys Fq Cond M).card = ∑ _f ∈ subPolys Fq Cond M, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ f ∈ subPolys Fq Cond M, ∑ x ∈ Pairs, if x.1 ^ x.2 ∣ f then x.1.natDegree else 0 :=
          Finset.sum_congr rfl hf_deg
      _ = ∑ x ∈ Pairs, ∑ f ∈ subPolys Fq Cond M, if x.1 ^ x.2 ∣ f then x.1.natDegree else 0 := Finset.sum_comm
      _ = ∑ x ∈ Pairs, x.1.natDegree * ((subPolys Fq Cond M).filter fun f => x.1 ^ x.2 ∣ f).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hswap]
  -- For each `x = (P, a) ∈ Pairs`, `#{f ∈ subPolys Cond M : P^a ∣ f} = #(subPolys Cond (M - a * deg P))`!
  have hcard_x : ∀ x ∈ Pairs,
      ((subPolys Fq Cond M).filter fun f => x.1 ^ x.2 ∣ f).card =
        (subPolys Fq Cond (M - x.2 * x.1.natDegree)).card := by
    intro x hx
    have ⟨hxprod, hC, hleM⟩ := Finset.mem_filter.mp hx
    obtain ⟨d, hd, hPirr⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp hxprod).1
    have ⟨hPmon, _⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1
    have hPi : Irreducible x.1 := (Finset.mem_filter.mp hPirr).2
    have hPa_mon : (x.1 ^ x.2).Monic := hPmon.pow x.2
    have hPa_deg : (x.1 ^ x.2).natDegree = x.2 * x.1.natDegree :=
      Polynomial.natDegree_pow' (by rw [hPmon.leadingCoeff, one_pow]; exact one_ne_zero)
    symm
    refine Finset.card_bij (fun h _ => x.1 ^ x.2 * h) ?_ ?_ ?_
    · intro h hh
      have ⟨hhM, hhC⟩ := Finset.mem_filter.mp hh
      have ⟨hhmon, hhdeg⟩ := (mem_monicPolys_iff Fq).mp hhM
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_monicPolys_iff Fq).mpr
        ⟨hPa_mon.mul hhmon, by rw [Polynomial.natDegree_mul hPa_mon.ne_zero hhmon.ne_zero, hPa_deg, hhdeg]; omega⟩, ?_⟩,
        dvd_mul_right _ _⟩
      intro Q hQ
      rw [polyNF_mul Fq hPa_mon.ne_zero hhmon.ne_zero, Multiset.mem_add] at hQ
      rcases hQ with hQ1 | hQ2
      · rw [polyNF_pow Fq hPmon.ne_zero x.2, polyNF_irred Fq hPmon hPi, Multiset.nsmul_singleton,
          Multiset.mem_replicate] at hQ1
        rw [hQ1.2]; exact hC
      · exact hhC Q hQ2
    · intro h₁ _ h₂ _ heq; exact mul_left_cancel₀ hPa_mon.ne_zero heq
    · intro f hf
      have ⟨hfS, hdvd⟩ := Finset.mem_filter.mp hf
      have ⟨hfM, hfC⟩ := Finset.mem_filter.mp hfS
      have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hfM
      obtain ⟨h, rfl⟩ := hdvd
      have hh0 : h ≠ 0 := right_ne_zero_of_mul hfmon.ne_zero
      have hhmon : h.Monic := by
        have hlc := hfmon.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, hPa_mon.leadingCoeff, one_mul] at hlc
        exact hlc
      have hhdeg : h.natDegree = M - x.2 * x.1.natDegree := by
        rw [Polynomial.natDegree_mul hPa_mon.ne_zero hh0, hPa_deg] at hfdeg; omega
      refine ⟨h, Finset.mem_filter.mpr ⟨(mem_monicPolys_iff Fq).mpr ⟨hhmon, hhdeg⟩, fun Q hQ => ?_⟩, rfl⟩
      exact hfC Q (by rw [polyNF_mul Fq hPa_mon.ne_zero hh0]; exact Multiset.mem_add.mpr (Or.inr hQ))
  rw [Finset.sum_congr rfl fun x hx => by rw [hcard_x x hx]]
  -- Group `x = (P, a) ∈ Pairs` by `k := x.2 * x.1.natDegree ∈ Icc 1 M`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fq[X] × ℕ => x.2 * x.1.natDegree) (t := Finset.Icc 1 M)
    (fun x hx => by
      have ⟨hxprod, _, hleM⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hPirr⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp hxprod).1
      have hdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1).2
      have hd1 := (Finset.mem_Icc.mp hd).1
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hxprod).2).1
      exact Finset.mem_Icc.mpr ⟨by rw [hdeg]; nlinarith, hleM⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
  have hpull : ∑ x ∈ Pairs.filter (fun x => x.2 * x.1.natDegree = k),
        x.1.natDegree * (subPolys Fq Cond (M - x.2 * x.1.natDegree)).card =
      (∑ x ∈ Pairs.filter (fun x => x.2 * x.1.natDegree = k), x.1.natDegree) *
        (subPolys Fq Cond (M - k)).card := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [hpull]; congr 1
  -- Group further by `d := x.1.natDegree ∈ Icc 1 k`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fq[X] × ℕ => x.1.natDegree) (t := Finset.Icc 1 k)
    (fun x hx => by
      have ⟨hxP, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hPirr⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxP).1).1
      have hdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1).2
      have hd1 := (Finset.mem_Icc.mp hd).1
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxP).1).2).1
      exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have ⟨hd1, hdk⟩ := Finset.mem_Icc.mp hd
  by_cases hcond : d ∣ k ∧ Cond d
  · rw [if_pos hcond]
    have hbij : ((Pairs.filter (fun x => x.2 * x.1.natDegree = k)).filter (fun x => x.1.natDegree = d)).card =
        irredCount Fq d := by
      unfold irredCount
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have ⟨hxk, hxd⟩ := Finset.mem_filter.mp hx
        have hxP := (Finset.mem_filter.mp hxk).1
        obtain ⟨d', _, hPirr⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxP).1).1
        have hdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1).2
        have : d' = d := by omega
        subst this; exact hPirr
      · intro x₁ h1 x₂ h2 heq
        have hk1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hd1' := (Finset.mem_filter.mp h1).2
        have hk2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have hd2' := (Finset.mem_filter.mp h2).2
        rw [hd1'] at hk1'; rw [hd2'] at hk2'
        have ha : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (hk1'.trans hk2'.symm)
        exact Prod.ext heq ha
      · intro P hP
        have hPdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hP).1).2
        have ha_pos : 1 ≤ k / d := Nat.div_pos hdk (by omega)
        have ha_mul : k / d * d = k := Nat.div_mul_cancel hcond.1
        refine ⟨(P, k / d), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdk.trans hkM⟩, hP⟩,
            Finset.mem_Icc.mpr ⟨ha_pos, (Nat.div_le_self k d).trans hkM⟩⟩,
           by rw [hPdeg]; exact hcond.2, by rw [hPdeg, ha_mul]; exact hkM⟩,
          by rw [hPdeg, ha_mul]⟩, hPdeg⟩
    rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm, hbij]
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun x hx => ?_
    exfalso; apply hcond
    have ⟨hxk, hxd⟩ := Finset.mem_filter.mp hx
    have ⟨hxP, hmul⟩ := Finset.mem_filter.mp hxk
    have hC := (Finset.mem_filter.mp hxP).2.1
    rw [hxd] at hmul hC
    exact ⟨⟨x.2, by linarith⟩, hC⟩

/-- **Exact Irreducible Counting Identity**: `∑_{d | M} d * I_q(d) = q^M` for all `M ≥ 1`
(proved in 8 lines from `sum_deg_subPolys_eq` with `Cond := fun _ => True`!). -/
theorem sum_dvd_irredCount_eq : ∀ M : ℕ, 1 ≤ M →
    (∑ d ∈ Finset.Icc 1 M, if d ∣ M then d * irredCount Fq d else 0) = (Fintype.card Fq) ^ M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hsub_eq : ∀ n : ℕ, subPolys Fq (fun _ => True) n = monicPolys Fq n := fun n => by
      ext f; simp [subPolys]
    have hrec := sum_deg_subPolys_eq Fq (fun _ => True) hM
    simp_rw [hsub_eq, card_monicPolys, and_true] at hrec
    have hsplit : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self, pow_zero, mul_one] at hrec
    have hprev : ∑ k ∈ Finset.Icc 1 (M - 1),
        (∑ d ∈ Finset.Icc 1 k, if d ∣ k then d * irredCount Fq d else 0) * (Fintype.card Fq) ^ (M - k) =
        (M - 1) * (Fintype.card Fq) ^ M := by
      have hterm : ∀ k ∈ Finset.Icc 1 (M - 1),
          (∑ d ∈ Finset.Icc 1 k, if d ∣ k then d * irredCount Fq d else 0) * (Fintype.card Fq) ^ (M - k) =
          (Fintype.card Fq) ^ M := by
        intro k hk
        have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        rw [ih k (by omega) hk1, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show M - 1 + 1 - 1 = M - 1 by omega, smul_eq_mul]
    rw [hprev] at hrec
    have : M * (Fintype.card Fq) ^ M = (Fintype.card Fq) ^ M + (M - 1) * (Fintype.card Fq) ^ M := by
      cases M with | zero => omega | succ r => simp [Nat.succ_mul]; ring
    omega

lemma mul_irredCount_le_pow {d : ℕ} (hd : 1 ≤ d) :
    d * irredCount Fq d ≤ (Fintype.card Fq) ^ d := by
  have h1 := sum_dvd_irredCount_eq Fq d hd
  have hle := Finset.single_le_sum (f := fun j => if j ∣ d then j * irredCount Fq j else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  simp only [dvd_refl, ↓reduceIte] at hle
  omega

/-- `y`-rough monic polynomial probability: `r(M, y) = #(y-rough deg M) / q^M`. -/
noncomputable def polyRoughProb (M y : ℕ) : ℝ :=
  ((subPolys Fq (fun d => y < d) M).card : ℝ) / ((Fintype.card Fq : ℝ) ^ M)

/-- `y`-smooth monic polynomial probability: `s(N, y) = #(y-smooth deg N) / q^N`. -/
noncomputable def polySmoothProb (N y : ℕ) : ℝ :=
  ((subPolys Fq (fun d => d ≤ y) N).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N)

/-- **Self-Contained 4-Line Rough Bound**: `polyRoughProb Fq M y ≤ 1 / y` for all `M ≥ 1, y ≥ 1`. -/
theorem polyRoughProb_le {y : ℕ} (hy : 1 ≤ y) :
    ∀ M : ℕ, 1 ≤ M → polyRoughProb Fq M y ≤ (1 : ℝ) / (y : ℝ) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast (by have := card_Fq_ge_two Fq; omega : 0 < Fintype.card Fq)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hrec := sum_deg_subPolys_eq Fq (fun d => y < d) hM
    have hrecR : (M : ℝ) * polyRoughProb Fq M y ≤
        ∑ k ∈ Finset.Icc 1 M, if y < k then polyRoughProb Fq (M - k) y else 0 := by
      have hcast : (M : ℝ) * ((subPolys Fq (fun d => y < d) M).card : ℝ) =
          ∑ k ∈ Finset.Icc 1 M,
            ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ y < d then d * irredCount Fq d else 0 : ℕ) : ℝ) *
              ((subPolys Fq (fun d => y < d) (M - k)).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hrec
        simpa [Nat.cast_sum, Nat.cast_mul] using this
      unfold polyRoughProb
      rw [← mul_div_assoc, hcast, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
      by_cases hky : y < k
      · rw [if_pos hky]
        have hcle : (∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ y < d then d * irredCount Fq d else 0) ≤ (Fintype.card Fq) ^ k := by
          rw [← sum_dvd_irredCount_eq Fq k hk1]
          exact Finset.sum_le_sum fun d _ => by split_ifs <;> omega
        have hcleR : ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ y < d then d * irredCount Fq d else 0 : ℕ) : ℝ) ≤
            (Fintype.card Fq : ℝ) ^ k := by exact_mod_cast hcle
        have hpow_sp : (Fintype.card Fq : ℝ) ^ M = (Fintype.card Fq : ℝ) ^ k * (Fintype.card Fq : ℝ) ^ (M - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkM]
        rw [hpow_sp, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul_le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcleR (Nat.cast_nonneg (α := ℝ) (subPolys Fq (fun d => y < d) (M - k)).card))
          (pow_pos hq_pos (M - k)).le
        linarith
      · rw [if_neg hky]
        have hz : (∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ y < d then d * irredCount Fq d else 0) = 0 :=
          Finset.sum_eq_zero fun d hd => if_neg (by have := (Finset.mem_Icc.mp hd).2; omega)
        simp [hz]
    by_cases hMy : M ≤ y
    · have hz : ∑ k ∈ Finset.Icc 1 M, (if y < k then polyRoughProb Fq (M - k) y else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).2; omega)
      rw [hz] at hrecR
      have : polyRoughProb Fq M y ≤ 0 := nonpos_of_mul_nonpos_right hrecR hMpos
      linarith [show (0 : ℝ) ≤ 1 / (y : ℝ) by positivity]
    · push Not at hMy
      have hr0 : polyRoughProb Fq 0 y = 1 := by
        unfold polyRoughProb
        have h1 : subPolys Fq (fun d => y < d) 0 = monicPolys Fq 0 := by
          ext f; rw [mem_subPolys_iff, and_iff_left_iff_imp]
          intro hf; have ⟨hmon, hdeg⟩ := (mem_monicPolys_iff Fq).mp hf
          rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]; simp [polyNF]
        rw [h1, card_monicPolys]; simp
      have hsplit : ∑ k ∈ Finset.Icc 1 M, (if y < k then polyRoughProb Fq (M - k) y else 0) =
          polyRoughProb Fq 0 y + ∑ k ∈ Finset.Icc (y + 1) (M - 1), polyRoughProb Fq (M - k) y := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 M).filter (fun k => y < k) = insert M (Finset.Icc (y + 1) (M - 1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self]
      rw [hsplit, hr0] at hrecR
      have hrest : ∑ k ∈ Finset.Icc (y + 1) (M - 1), polyRoughProb Fq (M - k) y ≤
          ((M - 1 - y : ℕ) : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
        calc ∑ k ∈ Finset.Icc (y + 1) (M - 1), polyRoughProb Fq (M - k) y
            ≤ ∑ _k ∈ Finset.Icc (y + 1) (M - 1), ((1 : ℝ) / (y : ℝ)) :=
              Finset.sum_le_sum fun k hk => ih (M - k) (by have := (Finset.mem_Icc.mp hk).1; omega)
                (by have := (Finset.mem_Icc.mp hk).2; omega)
          _ = ((M - 1 - y : ℕ) : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
      have hcast : ((M - 1 - y : ℕ) : ℝ) = (M : ℝ) - 1 - (y : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hrest
      have hypos : (0 : ℝ) < (y : ℝ) := by positivity
      have halg : 1 + ((M : ℝ) - 1 - (y : ℝ)) * ((1 : ℝ) / (y : ℝ)) = ((M : ℝ) - 1) / (y : ℝ) := by field_simp; ring
      have hMle : (M : ℝ) * polyRoughProb Fq M y ≤ (M : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
        have h1 : ((M : ℝ) - 1) / (y : ℝ) ≤ (M : ℝ) / (y : ℝ) := div_le_div_of_nonneg_right (by linarith) hypos.le
        have h2 : (M : ℝ) / (y : ℝ) = (M : ℝ) * ((1 : ℝ) / (y : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_left hMle hMpos

/-- **Self-Contained Smooth Exponential Decay**:
`polySmoothProb Fq N y ≤ 8 * exp(-N / (4 * y))` for all `N ≥ 0, y ≥ 2`. -/
theorem polySmoothProb_le {y : ℕ} (hy : 2 ≤ y) :
    ∀ N : ℕ, polySmoothProb Fq N y ≤ 8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast card_Fq_ge_two Fq
    have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
    have hypos : (0 : ℝ) < (y : ℝ) := by positivity
    by_cases hsmall : N ≤ 8 * y
    · have hle1 : polySmoothProb Fq N y ≤ 1 := by
        unfold polySmoothProb
        rw [div_le_one (by positivity), ← Nat.cast_pow, ← card_monicPolys Fq N]
        exact_mod_cast Finset.card_le_card (fun f hf => ((mem_subPolys_iff Fq).mp hf).1)
      have hge1 : 1 ≤ 8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ))) := by
        have harg : (-2 : ℝ) ≤ -(N : ℝ) / (4 * (y : ℝ)) := by
          rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
          have : (N : ℝ) ≤ 8 * (y : ℝ) := by exact_mod_cast hsmall
          linarith
        have he2 : 1 / 8 ≤ Real.exp (-2) := by
          rw [Real.exp_neg, one_div]
          have h1 : Real.exp 2 ≤ 8 := by
            have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos 1]
          exact inv_anti₀ (Real.exp_pos 2) h1
        have := Real.exp_le_exp.mpr harg
        linarith
      exact hle1.trans hge1
    · push Not at hsmall
      have hN1 : 1 ≤ N := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hrec := sum_deg_subPolys_eq Fq (fun d => d ≤ y) hN1
      -- Bound `c_y(k) / q^k`: `≤ 1` for `k ≤ y`, and `≤ 2 / q^(k / 2)` for `k > y`!
      have hc_hi : ∀ k : ℕ, y < k →
          ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0 : ℕ) : ℝ) /
            ((Fintype.card Fq : ℝ) ^ k) ≤ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
        intro k hky
        -- Every proper divisor `d ∣ k` with `d ≤ y < k` satisfies `d ≤ k / 2`!
        have hle_sum : (∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0) ≤
            ∑ d ∈ Finset.Icc 1 (k / 2), (Fintype.card Fq) ^ d := by
          have hsub : (Finset.Icc 1 k).filter (fun d => d ∣ k ∧ d ≤ y) ⊆ Finset.Icc 1 (k / 2) := by
            intro d hd
            have ⟨hdI, hdvd, hdy⟩ := Finset.mem_filter.mp hd
            have hd1 := (Finset.mem_Icc.mp hdI).1
            obtain ⟨m, hm⟩ := hdvd
            have hm2 : 2 ≤ m := by
              by_contra hlt; have : m = 0 ∨ m = 1 := by omega
              rcases this with rfl | rfl <;> omega
            exact Finset.mem_Icc.mpr ⟨hd1, (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)⟩
          rw [← Finset.sum_filter]
          calc ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ k ∧ d ≤ y), d * irredCount Fq d
              ≤ ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ k ∧ d ≤ y), (Fintype.card Fq) ^ d :=
                Finset.sum_le_sum fun d hd => mul_irredCount_le_pow Fq (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            _ ≤ ∑ d ∈ Finset.Icc 1 (k / 2), (Fintype.card Fq) ^ d := Finset.sum_le_sum_of_subset hsub
        have hgeom_q : ∑ d ∈ Finset.Icc 1 (k / 2), (Fintype.card Fq : ℝ) ^ d ≤
            2 * (Fintype.card Fq : ℝ) ^ (k / 2) := by
          have h1 : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, (Fintype.card Fq : ℝ) ^ d ≤ 2 * (Fintype.card Fq : ℝ) ^ m := by
            intro m; induction m with
            | zero => simp
            | succ r ih =>
              rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_succ]
              nlinarith [pow_nonneg hq_pos.le r]
          exact h1 (k / 2)
        have hnumR : ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0 : ℕ) : ℝ) ≤
            2 * (Fintype.card Fq : ℝ) ^ (k / 2) :=
          (by exact_mod_cast hle_sum : _ ≤ (∑ d ∈ Finset.Icc 1 (k / 2), (Fintype.card Fq : ℝ) ^ d)).trans hgeom_q
        -- `(Fintype.card Fq)^(k/2) / (Fintype.card Fq)^k = 1 / q^(k - k/2) ≤ 1 / 2^(k/2)`!
        have hqpow : (Fintype.card Fq : ℝ) ^ (k / 2) / (Fintype.card Fq : ℝ) ^ k ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
          have hsub : k / 2 ≤ k := Nat.div_le_self k 2
          have h1 : (Fintype.card Fq : ℝ) ^ (k / 2) / (Fintype.card Fq : ℝ) ^ k =
              ((Fintype.card Fq : ℝ) ^ (k - k / 2))⁻¹ := by
            rw [show (Fintype.card Fq : ℝ) ^ k = (Fintype.card Fq : ℝ) ^ (k / 2) * (Fintype.card Fq : ℝ) ^ (k - k / 2) by
              rw [← pow_add, Nat.add_sub_of_le hsub], div_mul_eq_div_div, div_self (pow_pos hq_pos _).ne', one_div]
          rw [h1]
          have hrhs : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k = ((2 : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show -(1 / 2 : ℝ) * (k : ℝ) = -((k : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
          rw [hrhs]
          refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
          have hge_half : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
            have : k ≤ 2 * (k - k / 2) := by omega
            have hR : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          calc (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ ((k - k / 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hge_half
            _ = (2 : ℝ) ^ (k - k / 2) := Real.rpow_natCast 2 _
            _ ≤ (Fintype.card Fq : ℝ) ^ (k - k / 2) := pow_le_pow_left₀ (by norm_num) hq2 _
        calc ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0 : ℕ) : ℝ) /
              ((Fintype.card Fq : ℝ) ^ k)
            ≤ (2 * (Fintype.card Fq : ℝ) ^ (k / 2)) / ((Fintype.card Fq : ℝ) ^ k) :=
              div_le_div_of_nonneg_right hnumR (by positivity)
          _ = 2 * ((Fintype.card Fq : ℝ) ^ (k / 2) / (Fintype.card Fq : ℝ) ^ k) := by ring
          _ ≤ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := mul_le_mul_of_nonneg_left hqpow (by norm_num)
      -- Split `N * s(N)` into `k ∈ [1, y]` and `k ∈ [y + 1, N]`!
      have hrecR : (N : ℝ) * polySmoothProb Fq N y ≤
          (∑ k ∈ Finset.Icc 1 y, polySmoothProb Fq (N - k) y) +
          ∑ k ∈ Finset.Icc (y + 1) N, (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * polySmoothProb Fq (N - k) y := by
        have hcast : (N : ℝ) * ((subPolys Fq (fun d => d ≤ y) N).card : ℝ) =
            ∑ k ∈ Finset.Icc 1 N,
              ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0 : ℕ) : ℝ) *
                ((subPolys Fq (fun d => d ≤ y) (N - k)).card : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hrec; simpa [Nat.cast_sum, Nat.cast_mul] using this
        have hsp : Finset.Icc 1 N = Finset.Icc 1 y ∪ Finset.Icc (y + 1) N := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 y) (Finset.Icc (y + 1) N) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        unfold polySmoothProb
        rw [← mul_div_assoc, hcast, Finset.sum_div, hsp, Finset.sum_union hdj]
        refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum fun k hk => ?_)
        · have ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
          have hkN : k ≤ N := by omega
          have hcle : (∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0) ≤ (Fintype.card Fq) ^ k := by
            rw [← sum_dvd_irredCount_eq Fq k hk1]
            exact Finset.sum_le_sum fun d _ => by split_ifs <;> omega
          have hcleR : ((∑ d ∈ Finset.Icc 1 k, if d ∣ k ∧ d ≤ y then d * irredCount Fq d else 0 : ℕ) : ℝ) ≤
              (Fintype.card Fq : ℝ) ^ k := by exact_mod_cast hcle
          have hpow_sp : (Fintype.card Fq : ℝ) ^ N = (Fintype.card Fq : ℝ) ^ k * (Fintype.card Fq : ℝ) ^ (N - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkN]
          rw [hpow_sp, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul_le := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcleR (Nat.cast_nonneg (α := ℝ) (subPolys Fq (fun d => d ≤ y) (N - k)).card))
            (pow_pos hq_pos (N - k)).le
          linarith
        · have ⟨hky, hkN⟩ := Finset.mem_Icc.mp hk
          have hpow_sp : (Fintype.card Fq : ℝ) ^ N = (Fintype.card Fq : ℝ) ^ k * (Fintype.card Fq : ℝ) ^ (N - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkN]
          rw [hpow_sp, mul_div_mul_comm]
          exact mul_le_mul_of_nonneg_right (hc_hi k (by omega)) (by positivity)
      -- Bound first sum `≤ 8 * (2 * y) * exp(-N / (4 * y))`!
      have hS1 : ∑ k ∈ Finset.Icc 1 y, polySmoothProb Fq (N - k) y ≤
          (2 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
        have hterm : ∀ k ∈ Finset.Icc 1 y,
            polySmoothProb Fq (N - k) y ≤ 2 * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
          intro k hk
          have ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
          have h1 := ih (N - k) (by omega)
          rw [Nat.cast_sub (by omega : k ≤ N)] at h1
          have harg : -((N : ℝ) - (k : ℝ)) / (4 * (y : ℝ)) =
              -(N : ℝ) / (4 * (y : ℝ)) + (k : ℝ) / (4 * (y : ℝ)) := by ring
          rw [harg, Real.exp_add] at h1
          have hexp2 : Real.exp ((k : ℝ) / (4 * (y : ℝ))) ≤ 2 := by
            have hk_le : (k : ℝ) / (4 * (y : ℝ)) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (k : ℝ) ≤ (y : ℝ) := by exact_mod_cast hky
              linarith
            have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
              have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
                rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
              by_contra hgt; push Not at hgt
              have hsq : (2 : ℝ) ^ 2 < (Real.exp (1 / 4 : ℝ)) ^ 2 := by nlinarith [Real.exp_pos (1 / 4 : ℝ)]
              nlinarith [sq_nonneg (Real.exp (1 / 4 : ℝ))]
            exact (Real.exp_le_exp.mpr hk_le).trans he14
          nlinarith [Real.exp_pos (-(N : ℝ) / (4 * (y : ℝ)))]
        calc ∑ k ∈ Finset.Icc 1 y, polySmoothProb Fq (N - k) y
            ≤ ∑ _k ∈ Finset.Icc 1 y, (2 * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ))))) := Finset.sum_le_sum hterm
          _ = (2 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
              rw [Finset.sum_const, Nat.card_Icc, show y + 1 - 1 = y by omega, nsmul_eq_mul]; ring
      -- Bound second sum `≤ 6 * y * (8 * exp(-N / (4 * y)))` using `2^(-1/2) * exp(1/8) ≤ 5 / 6`!
      have hS2 : ∑ k ∈ Finset.Icc (y + 1) N, (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * polySmoothProb Fq (N - k) y ≤
          (6 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
        have hr_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ) ≤ 5 / 6 := by
          have hpow8 : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ)) ^ 8 ≤ (5 / 6 : ℝ) ^ 8 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            have h28 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 8 = 1 / 16 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            rw [h28]; norm_num; linarith [Real.exp_one_lt_d9]
          by_contra hgt; push Not at hgt
          have h1 : (0 : ℝ) ≤ 5 / 6 := by norm_num
          have h2 : (5 / 6 : ℝ) ^ 2 < ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ)) ^ 2 := by nlinarith
          have h4 : (5 / 6 : ℝ) ^ 4 < ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ)) ^ 4 := by nlinarith [sq_nonneg ((5 / 6 : ℝ) ^ 2)]
          have h8 : (5 / 6 : ℝ) ^ 8 < ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ)) ^ 8 := by nlinarith [sq_nonneg ((5 / 6 : ℝ) ^ 4)]
          linarith
        have hterm : ∀ k ∈ Finset.Icc (y + 1) N,
            (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * polySmoothProb Fq (N - k) y ≤
              (2 * (5 / 6 : ℝ) ^ k) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
          intro k hk
          have ⟨hky, hkN⟩ := Finset.mem_Icc.mp hk
          have h1 := ih (N - k) (by omega)
          rw [Nat.cast_sub hkN] at h1
          have harg : -((N : ℝ) - (k : ℝ)) / (4 * (y : ℝ)) =
              -(N : ℝ) / (4 * (y : ℝ)) + (k : ℝ) / (4 * (y : ℝ)) := by ring
          rw [harg, Real.exp_add] at h1
          have hexp_k : Real.exp ((k : ℝ) / (4 * (y : ℝ))) ≤ (Real.exp (1 / 8 : ℝ)) ^ k := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            rw [div_le_iff₀ (by positivity)]
            have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hprod_k : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * Real.exp ((k : ℝ) / (4 * (y : ℝ))) ≤ (5 / 6 : ℝ) ^ k := by
            calc ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * Real.exp ((k : ℝ) / (4 * (y : ℝ)))
                ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * (Real.exp (1 / 8 : ℝ)) ^ k :=
                  mul_le_mul_of_nonneg_left hexp_k (by positivity)
              _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ)) ^ k := (mul_pow _ _ k).symm
              _ ≤ (5 / 6 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hr_le k
          calc (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * polySmoothProb Fq (N - k) y
              ≤ (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) *
                  (8 * (Real.exp (-(N : ℝ) / (4 * (y : ℝ))) * Real.exp ((k : ℝ) / (4 * (y : ℝ))))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 * (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * Real.exp ((k : ℝ) / (4 * (y : ℝ))))) *
                  (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by ring
            _ ≤ (2 * (5 / 6 : ℝ) ^ k) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_k (by norm_num)) (by positivity)
        have hgeom : ∑ k ∈ Finset.Icc (y + 1) N, (5 / 6 : ℝ) ^ k ≤ 6 := by
          have hsub : Finset.Icc (y + 1) N ⊆ Finset.range (N + 1) := fun k hk =>
            Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
          calc ∑ k ∈ Finset.Icc (y + 1) N, (5 / 6 : ℝ) ^ k
              ≤ ∑ k ∈ Finset.range (N + 1), (5 / 6 : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ((5 / 6 : ℝ) ^ (N + 1) - 1) / (5 / 6 - 1) := geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1) (N + 1)
            _ ≤ 6 := by
                have hnn : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ (N + 1) := by positivity
                have hden : (5 / 6 : ℝ) - 1 = -(1 / 6 : ℝ) := by norm_num
                rw [hden]; linarith
        calc ∑ k ∈ Finset.Icc (y + 1) N, (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * polySmoothProb Fq (N - k) y
            ≤ ∑ k ∈ Finset.Icc (y + 1) N, ((2 * (5 / 6 : ℝ) ^ k) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ))))) :=
              Finset.sum_le_sum hterm
          _ = (2 * ∑ k ∈ Finset.Icc (y + 1) N, (5 / 6 : ℝ) ^ k) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (6 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
              linarith
      have h8y_le : 8 * (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 * y ≤ N)
      have hNle : (N : ℝ) * polySmoothProb Fq N y ≤ (N : ℝ) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by
        calc (N : ℝ) * polySmoothProb Fq N y
            ≤ (2 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) +
              (6 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by linarith
          _ = (8 * (y : ℝ)) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) := by ring
          _ ≤ (N : ℝ) * (8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ)))) :=
              mul_le_mul_of_nonneg_right h8y_le (by positivity)
      exact le_of_mul_le_mul_left hNle hNpos

/-! ## 3. Smooth/Rough Factorization, Deterministic Bound, and Finite-Box Domination -/

/-- The `y`-smooth part of a monic polynomial `f`: product of irreducible factors of degree `≤ y`. -/
noncomputable def polySmoothPart (y : ℕ) (f : Fq[X]) : Fq[X] :=
  ((polyNF Fq f).filter fun P => P.natDegree ≤ y).prod

/-- The `y`-rough part of a monic polynomial `f`: product of irreducible factors of degree `> y`. -/
noncomputable def polyRoughPart (y : ℕ) (f : Fq[X]) : Fq[X] :=
  ((polyNF Fq f).filter fun P => y < P.natDegree).prod

omit [Fintype Fq] in
lemma polySmoothPart_monic (y : ℕ) {f : Fq[X]} (hf : f.Monic) : (polySmoothPart Fq y f).Monic :=
  Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
    (fun _P hP => ((mem_polyNF_iff Fq hf.ne_zero).mp (Multiset.mem_filter.mp hP).1).2.1)

omit [Fintype Fq] in
lemma polyRoughPart_monic (y : ℕ) {f : Fq[X]} (hf : f.Monic) : (polyRoughPart Fq y f).Monic :=
  Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
    (fun _P hP => ((mem_polyNF_iff Fq hf.ne_zero).mp (Multiset.mem_filter.mp hP).1).2.1)

omit [Fintype Fq] in
lemma polySmoothPart_mul_roughPart (y : ℕ) {f : Fq[X]} (hf : f.Monic) :
    polySmoothPart Fq y f * polyRoughPart Fq y f = f := by
  unfold polySmoothPart polyRoughPart
  rw [← Multiset.prod_add]
  have hadd : ((polyNF Fq f).filter fun P => P.natDegree ≤ y) +
      ((polyNF Fq f).filter fun P => y < P.natDegree) = polyNF Fq f := by
    have := Multiset.filter_add_not (fun P : Fq[X] => P.natDegree ≤ y) (polyNF Fq f)
    simpa [not_le] using this
  rw [hadd, polyNF_prod_eq_of_monic Fq hf]

omit [Fintype Fq] in
lemma polyNF_of_monic_irred_prod {s : Multiset Fq[X]}
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) : polyNF Fq s.prod = s := by
  induction s using Multiset.induction_on with
  | empty => simp [polyNF]
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ P ∈ t, Irreducible P ∧ P.Monic := fun P hP => hs P (Multiset.mem_cons_of_mem hP)
    have ht_mon : t.prod.Monic := Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one (fun P hP => (ht P hP).2)
    rw [Multiset.prod_cons, polyNF_mul Fq ha.2.ne_zero ht_mon.ne_zero, polyNF_irred Fq ha.2 ha.1, ih ht]
    simp

omit [Fintype Fq] in
lemma polyNF_polySmoothPart (y : ℕ) {f : Fq[X]} (hf : f.Monic) :
    polyNF Fq (polySmoothPart Fq y f) = (polyNF Fq f).filter fun P => P.natDegree ≤ y :=
  polyNF_of_monic_irred_prod Fq fun _P hP =>
    have h := (mem_polyNF_iff Fq hf.ne_zero).mp (Multiset.mem_filter.mp hP).1
    ⟨h.1, h.2.1⟩

omit [Fintype Fq] in
lemma polyNF_polyRoughPart (y : ℕ) {f : Fq[X]} (hf : f.Monic) :
    polyNF Fq (polyRoughPart Fq y f) = (polyNF Fq f).filter fun P => y < P.natDegree :=
  polyNF_of_monic_irred_prod Fq fun _P hP =>
    have h := (mem_polyNF_iff Fq hf.ne_zero).mp (Multiset.mem_filter.mp hP).1
    ⟨h.1, h.2.1⟩

/-- Total number of monic divisors of a monic polynomial `f`: `∏_{P ∈ (polyNF f).toFinset} ((polyNF f).count P + 1)`. -/
noncomputable def monicDivisors (f : Fq[X]) : Finset Fq[X] :=
  ((Finset.range (f.natDegree + 1)).biUnion (monicPolys Fq)).filter (· ∣ f)

lemma mem_monicDivisors_iff {f u : Fq[X]} (hf : f.Monic) :
    u ∈ monicDivisors Fq f ↔ u.Monic ∧ u ∣ f := by
  unfold monicDivisors
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_monicPolys_iff]
  constructor
  · rintro ⟨⟨_, _, hmon, _⟩, hdvd⟩; exact ⟨hmon, hdvd⟩
  · rintro ⟨hmon, hdvd⟩
    exact ⟨⟨u.natDegree, Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero), hmon, rfl⟩, hdvd⟩

lemma card_monicDivisors_eq_prod {f : Fq[X]} (hf : f.Monic) :
    (monicDivisors Fq f).card = ∏ P ∈ (polyNF Fq f).toFinset, ((polyNF Fq f).count P + 1) := by
  -- Biject `monicDivisors f` with `(P : (polyNF f).toFinset) → Fin ((polyNF f).count P + 1)`!
  let Box := (P : ↥(polyNF Fq f).toFinset) → Fin ((polyNF Fq f).count P.1 + 1)
  have hcardB : Fintype.card Box = ∏ P ∈ (polyNF Fq f).toFinset, ((polyNF Fq f).count P + 1) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]; exact Finset.prod_coe_sort (polyNF Fq f).toFinset (fun P => (polyNF Fq f).count P + 1)
  rw [← hcardB, ← Finset.card_univ]
  refine Finset.card_bij (fun u hu P => ⟨(polyNF Fq u).count P.1, Nat.lt_succ_of_le ?_⟩) ?_ ?_ ?_
  · have ⟨umon, udvd⟩ := (mem_monicDivisors_iff Fq hf).mp hu
    exact Multiset.le_iff_count.mp ((monic_dvd_iff_polyNF_le Fq umon hf).mp udvd) P.1
  · intro _ _; exact Finset.mem_univ _
  · intro u₁ h1 u₂ h2 heq
    have ⟨u1m, u1d⟩ := (mem_monicDivisors_iff Fq hf).mp h1
    have ⟨u2m, u2d⟩ := (mem_monicDivisors_iff Fq hf).mp h2
    rw [monic_eq_iff_polyNF_eq Fq u1m u2m]
    ext P
    by_cases hP : P ∈ (polyNF Fq f).toFinset
    · exact congrArg Fin.val (congrFun heq ⟨P, hP⟩)
    · have hf0 : (polyNF Fq f).count P = 0 := Multiset.count_eq_zero.mpr (by simpa using hP)
      have h1le := Multiset.le_iff_count.mp ((monic_dvd_iff_polyNF_le Fq u1m hf).mp u1d) P
      have h2le := Multiset.le_iff_count.mp ((monic_dvd_iff_polyNF_le Fq u2m hf).mp u2d) P
      omega
  · intro e _
    let s : Multiset Fq[X] := (polyNF Fq f).toFinset.attach.sum fun P => Multiset.replicate (e P).1 P.1
    have hs_irred : ∀ P ∈ s, Irreducible P ∧ P.Monic := by
      intro P hP
      simp only [s, Multiset.mem_sum, Finset.mem_attach, true_and] at hP
      obtain ⟨Q, hPQ⟩ := hP
      rw [Multiset.mem_replicate.mp hPQ |>.2]
      have hQ := (mem_polyNF_iff Fq hf.ne_zero).mp (Multiset.mem_toFinset.mp Q.2)
      exact ⟨hQ.1, hQ.2.1⟩
    have hs_mon : s.prod.Monic := Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one (fun P hP => (hs_irred P hP).2)
    have hs_nf : polyNF Fq s.prod = s := polyNF_of_monic_irred_prod Fq hs_irred
    have hs_cnt : ∀ P : ↥(polyNF Fq f).toFinset, s.count P.1 = (e P).1 := by
      intro P; dsimp only [s]
      rw [Multiset.count_sum']
      rw [Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP; rw [Multiset.count_replicate, if_neg (fun h => hQP (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    have hs_le : s ≤ polyNF Fq f := by
      rw [Multiset.le_iff_count]; intro P
      by_cases hP : P ∈ (polyNF Fq f).toFinset
      · rw [hs_cnt ⟨P, hP⟩]; exact Nat.lt_succ_iff.mp (e ⟨P, hP⟩).2
      · have : s.count P = 0 := by
          dsimp only [s]; rw [Multiset.count_sum']
          exact Finset.sum_eq_zero fun Q _ => by rw [Multiset.count_replicate, if_neg (show Q.1 ≠ P from fun h => hP (h ▸ Q.2))]
        omega
    refine ⟨s.prod, (mem_monicDivisors_iff Fq hf).mpr ⟨hs_mon, (monic_dvd_iff_polyNF_le Fq hs_mon hf).mpr (hs_nf.symm ▸ hs_le)⟩, ?_⟩
    funext P; apply Fin.ext; dsimp only; rw [hs_nf, hs_cnt P]

/-- Distinct irreducible degrees in `[2, y]` dividing `f`. -/
noncomputable def polyDegSupport (y : ℕ) (f : Fq[X]) : Finset ℕ :=
  (Finset.Icc 2 y).filter fun d => ∃ P ∈ polyNF Fq f, P.natDegree = d

/-- Chosen radical of one monic irreducible of each degree `d ∈ polyDegSupport Fq y f`. -/
noncomputable def polyOnePerDeg (y : ℕ) (f : Fq[X]) : Finset Fq[X] :=
  (polyDegSupport Fq y f).attach.image fun d => (Finset.mem_filter.mp d.2).2.choose

omit [Fintype Fq] in
lemma polyOnePerDeg_sub_polyNF {y : ℕ} {f : Fq[X]} :
    ∀ P ∈ polyOnePerDeg Fq y f, P ∈ polyNF Fq f := by
  intro P hP
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hP
  exact (Finset.mem_filter.mp d.2).2.choose_spec.1

/-- The residual polynomial `g_ex(g)` obtained by removing one irreducible factor of each degree `d ∈ [2, y]` from `g`. -/
noncomputable def polySmoothExcess (y : ℕ) (g : Fq[X]) : Fq[X] :=
  (polyNF Fq g - (polyOnePerDeg Fq y g).val).prod

omit [Fintype Fq] in
lemma polySmoothExcess_monic (y : ℕ) {g : Fq[X]} (hg : g.Monic) : (polySmoothExcess Fq y g).Monic :=
  Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one fun _P hP =>
    ((mem_polyNF_iff Fq hg.ne_zero).mp (Multiset.mem_of_le (Multiset.sub_le_self (polyNF Fq g) (polyOnePerDeg Fq y g).val) hP)).2.1

/-- **Deterministic Factorization Bound for `polyDivisorDelta Fq f`**:
for any monic `f` of degree `N` and `y ≥ 2`, with `g = polySmoothPart y f` and `h = polyRoughPart y f`,
`polyDivisorDelta Fq f ≤ (monicDivisors Fq (polySmoothExcess Fq y g)).card * 2 ^ (N / y) * unitIntervalConcentration fgkAtomModel (polyDegSupport Fq y g)`. -/
lemma polyDivisorDelta_le_mul_concentration {N y : ℕ} (hy : 2 ≤ y) {f : Fq[X]} (hf : f ∈ monicPolys Fq N) :
    let g := polySmoothPart Fq y f
    polyDivisorDelta Fq f ≤
      (monicDivisors Fq (polySmoothExcess Fq y g)).card * 2 ^ (N / y) *
        unitIntervalConcentration fgkAtomModel (polyDegSupport Fq y g) := by
  intro g
  have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hf
  set h := polyRoughPart Fq y f
  have hgmon := polySmoothPart_monic Fq y hfmon
  have hhmon := polyRoughPart_monic Fq y hfmon
  set S := polyDegSupport Fq y g
  set RadSet := polyOnePerDeg Fq y g
  have hRad_le : RadSet.val ≤ polyNF Fq g := by
    rw [Multiset.le_iff_count]; intro P
    by_cases hP : P ∈ RadSet
    · rw [Multiset.count_eq_one_of_mem RadSet.nodup hP]
      exact Multiset.count_pos.mpr (polyOnePerDeg_sub_polyNF Fq P hP)
    · rw [Multiset.count_eq_zero.mpr hP]; exact Nat.zero_le _
  have hRad_le_f : RadSet.val ≤ polyNF Fq f :=
    hRad_le.trans (by rw [← polySmoothPart_mul_roughPart Fq y hfmon, polyNF_mul Fq hgmon.ne_zero hhmon.ne_zero]; exact Multiset.le_add_right _ _)
  have hRad_deg_inj : Set.InjOn Polynomial.natDegree (RadSet : Set Fq[X]) := by
    intro P₁ h1 P₂ h2 hdeq
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
    obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
    have h1d := (Finset.mem_filter.mp d₁.2).2.choose_spec.2
    have h2d := (Finset.mem_filter.mp d₂.2).2.choose_spec.2
    have heq : d₁ = d₂ := Subtype.ext (by omega)
    rw [heq]
  have hRad_mon : ∀ P ∈ RadSet, P.Monic := fun P hP =>
    ((mem_polyNF_iff Fq hgmon.ne_zero).mp (polyOnePerDeg_sub_polyNF Fq P hP)).2.1
  let f_rem : Fq[X] := polySmoothExcess Fq y g * h
  have hfrem_mon : f_rem.Monic := (polySmoothExcess_monic Fq y hgmon).mul hhmon
  have hfrem_nf : polyNF Fq f_rem = (polyNF Fq g - RadSet.val) + polyNF Fq h := by
    rw [polyNF_mul Fq (polySmoothExcess_monic Fq y hgmon).ne_zero hhmon.ne_zero]
    congr 1
    exact polyNF_of_monic_irred_prod Fq fun P hP =>
      have hm := (mem_polyNF_iff Fq hgmon.ne_zero).mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hP)
      ⟨hm.1, hm.2.1⟩
  have hprod_rem_le : (monicDivisors Fq f_rem).card ≤
      (monicDivisors Fq (polySmoothExcess Fq y g)).card * (monicDivisors Fq h).card := by
    have hsub : monicDivisors Fq f_rem ⊆
        Finset.image₂ (· * ·) (monicDivisors Fq (polySmoothExcess Fq y g)) (monicDivisors Fq h) := by
      intro u hu
      have ⟨umon, udvd⟩ := (mem_monicDivisors_iff Fq hfrem_mon).mp hu
      have hle := (monic_dvd_iff_polyNF_le Fq umon hfrem_mon).mp udvd
      rw [hfrem_nf] at hle
      -- Split `polyNF u` into `≤ y` and `> y`!
      let u1 := polySmoothPart Fq y u
      let u2 := polyRoughPart Fq y u
      have hu1m := polySmoothPart_monic Fq y umon
      have hu2m := polyRoughPart_monic Fq y umon
      have hnf_g_le : ∀ P ∈ polyNF Fq g, P.natDegree ≤ y := fun P hP => by
        rw [polyNF_polySmoothPart Fq y hfmon] at hP; exact (Multiset.mem_filter.mp hP).2
      have hnf_h_gt : ∀ P ∈ polyNF Fq h, y < P.natDegree := fun P hP => by
        rw [polyNF_polyRoughPart Fq y hfmon] at hP; exact (Multiset.mem_filter.mp hP).2
      have hu1_le : polyNF Fq u1 ≤ polyNF Fq (polySmoothExcess Fq y g) := by
        unfold polySmoothExcess
        rw [polyNF_polySmoothPart Fq y umon, polyNF_of_monic_irred_prod Fq fun P hP =>
          have hm := (mem_polyNF_iff Fq hgmon.ne_zero).mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hP); ⟨hm.1, hm.2.1⟩]
        rw [Multiset.le_iff_count]; intro P
        by_cases hPy : P.natDegree ≤ y
        · rw [Multiset.count_filter_of_pos (p := fun Q : Fq[X] => Q.natDegree ≤ y) hPy]
          have h0 : (polyNF Fq h).count P = 0 := Multiset.count_eq_zero.mpr fun hm => by have := hnf_h_gt P hm; omega
          have := Multiset.le_iff_count.mp hle P; rw [Multiset.count_add, h0, add_zero] at this; exact this
        · rw [Multiset.count_filter_of_neg (p := fun Q : Fq[X] => Q.natDegree ≤ y) hPy]; exact Nat.zero_le _
      have hu2_le : polyNF Fq u2 ≤ polyNF Fq h := by
        rw [polyNF_polyRoughPart Fq y umon, Multiset.le_iff_count]; intro P
        by_cases hPy : y < P.natDegree
        · rw [Multiset.count_filter_of_pos (p := fun Q : Fq[X] => y < Q.natDegree) hPy]
          have h0 : (polyNF Fq g - RadSet.val).count P = 0 :=
            Multiset.count_eq_zero.mpr fun hm => by have := hnf_g_le P (Multiset.mem_of_le (Multiset.sub_le_self _ _) hm); omega
          have := Multiset.le_iff_count.mp hle P; rw [Multiset.count_add, h0, zero_add] at this; exact this
        · rw [Multiset.count_filter_of_neg (p := fun Q : Fq[X] => y < Q.natDegree) hPy]; exact Nat.zero_le _
      exact Finset.mem_image₂.mpr ⟨u1, (mem_monicDivisors_iff Fq (polySmoothExcess_monic Fq y hgmon)).mpr
        ⟨hu1m, (monic_dvd_iff_polyNF_le Fq hu1m (polySmoothExcess_monic Fq y hgmon)).mpr hu1_le⟩,
        u2, (mem_monicDivisors_iff Fq hhmon).mpr ⟨hu2m, (monic_dvd_iff_polyNF_le Fq hu2m hhmon).mpr hu2_le⟩,
        polySmoothPart_mul_roughPart Fq y umon⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image₂_le _ _ _)
  -- Bound `(monicDivisors h).card ≤ 2 ^ (N / y)`!
  have hh_div_le : (monicDivisors Fq h).card ≤ 2 ^ (N / y) := by
    rw [card_monicDivisors_eq_prod Fq hhmon]
    have hprod2 : ∏ P ∈ (polyNF Fq h).toFinset, ((polyNF Fq h).count P + 1) ≤
        2 ^ (∑ P ∈ (polyNF Fq h).toFinset, (polyNF Fq h).count P) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' fun P _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hcnt_le : (∑ P ∈ (polyNF Fq h).toFinset, (polyNF Fq h).count P) ≤ N / y := by
      have hmul : (∑ P ∈ (polyNF Fq h).toFinset, (polyNF Fq h).count P) * y ≤ N := by
        have hsum_card : ∑ P ∈ (polyNF Fq h).toFinset, (polyNF Fq h).count P = (polyNF Fq h).card := by
          have hgen : ∀ s : Multiset Fq[X], ∑ P ∈ s.toFinset, s.count P = s.card := by
            intro s; induction s using Multiset.induction_on with
            | empty => simp
            | cons a t ih =>
              rw [Multiset.toFinset_cons, Multiset.card_cons]
              by_cases ha : a ∈ t.toFinset
              · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha]
                rw [← Finset.add_sum_erase _ _ ha] at ih
                have her : ∑ P ∈ t.toFinset.erase a, (a ::ₘ t).count P = ∑ P ∈ t.toFinset.erase a, t.count P :=
                  Finset.sum_congr rfl fun P hP => Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP) t
                rw [her, Multiset.count_cons_self]; omega
              · rw [Finset.sum_insert ha, Multiset.count_cons_self, Multiset.count_eq_zero.mpr (by simpa using ha)]
                have her : ∑ P ∈ t.toFinset, (a ::ₘ t).count P = ∑ P ∈ t.toFinset, t.count P :=
                  Finset.sum_congr rfl fun P hP => Multiset.count_cons_of_ne (show P ≠ a from fun h => ha (h ▸ hP)) t
                rw [her, ih]; omega
          exact hgen (polyNF Fq h)
        rw [hsum_card]
        have hdeg_ge : (polyNF Fq h).card * y ≤ h.natDegree := by
          rw [natDegree_eq_sum_polyNF Fq hhmon]
          have hgen : ∀ s : Multiset Fq[X], (∀ P ∈ s, y < P.natDegree) → s.card * y ≤ (s.map Polynomial.natDegree).sum := by
            intro s hs; induction s using Multiset.induction_on with
            | empty => simp
            | cons a t ih =>
              rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.succ_mul]
              have ha := hs a (Multiset.mem_cons_self a t)
              have ht := ih fun P hP => hs P (Multiset.mem_cons_of_mem hP)
              omega
          exact hgen (polyNF Fq h) fun P hP => by
            rw [polyNF_polyRoughPart Fq y hfmon] at hP; exact (Multiset.mem_filter.mp hP).2
        have hh_le_N : h.natDegree ≤ N := by
          rw [← hfdeg, ← polySmoothPart_mul_roughPart Fq y hfmon,
            Polynomial.natDegree_mul hgmon.ne_zero hhmon.ne_zero]
          exact Nat.le_add_left _ _
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < y)).mpr hmul
    exact hprod2.trans (Nat.pow_le_pow_right (by norm_num) hcnt_le)
  -- Finally bound `polyDivisorDelta Fq f ≤ (monicDivisors Fq f_rem).card * unitIntervalConcentration fgkAtomModel S`!
  have hmain : polyDivisorDelta Fq f ≤ (monicDivisors Fq f_rem).card * unitIntervalConcentration fgkAtomModel S := by
    unfold polyDivisorDelta
    refine Finset.sup_le fun m _ => ?_
    set Fam := (monicPolys Fq m).filter (· ∣ f)
    let Aof : Fq[X] → Finset Fq[X] := fun u => RadSet.filter (· ∈ polyNF Fq u)
    let vof : Fq[X] → Fq[X] := fun u => (polyNF Fq u - (Aof u).val).prod
    have huv_eq : ∀ u ∈ Fam, (Aof u).prod id * vof u = u := by
      intro u hu
      have ⟨umon, _⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hu).1
      have hAle : (Aof u).val ≤ polyNF Fq u := by
        rw [Multiset.le_iff_count]; intro P
        by_cases hP : P ∈ Aof u
        · rw [Multiset.count_eq_one_of_mem (Aof u).nodup hP]
          exact Multiset.count_pos.mpr (Finset.mem_filter.mp hP).2
        · rw [Multiset.count_eq_zero.mpr hP]; exact Nat.zero_le _
      dsimp only [vof]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id, ← Multiset.prod_add,
        add_comm, Multiset.sub_add_cancel hAle, polyNF_prod_eq_of_monic Fq umon]
    have hv_mem : ∀ u ∈ Fam, vof u ∈ monicDivisors Fq f_rem := by
      intro u hu
      have ⟨umon, _⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hu).1
      have udvd : u ∣ f := (Finset.mem_filter.mp hu).2
      have hv_irred : ∀ P ∈ polyNF Fq u - (Aof u).val, Irreducible P ∧ P.Monic := fun P hP =>
        have h := (mem_polyNF_iff Fq umon.ne_zero).mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hP)
        ⟨h.1, h.2.1⟩
      have hvmon : (vof u).Monic := Multiset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one (fun P hP => (hv_irred P hP).2)
      refine (mem_monicDivisors_iff Fq hfrem_mon).mpr ⟨hvmon, (monic_dvd_iff_polyNF_le Fq hvmon hfrem_mon).mpr ?_⟩
      rw [polyNF_of_monic_irred_prod Fq hv_irred, hfrem_nf, Multiset.le_iff_count]
      intro P
      have hu_le_f := Multiset.le_iff_count.mp ((monic_dvd_iff_polyNF_le Fq umon hfmon).mp udvd) P
      have hf_eq : polyNF Fq f = polyNF Fq g + polyNF Fq h := by
        rw [← polySmoothPart_mul_roughPart Fq y hfmon, polyNF_mul Fq hgmon.ne_zero hhmon.ne_zero]
      rw [hf_eq, Multiset.count_add] at hu_le_f
      rw [Multiset.count_sub, Multiset.count_add, Multiset.count_sub]
      by_cases hPR : P ∈ RadSet
      · rw [Multiset.count_eq_one_of_mem RadSet.nodup hPR]
        by_cases hPu : P ∈ polyNF Fq u
        · have hPA : P ∈ Aof u := Finset.mem_filter.mpr ⟨hPR, hPu⟩
          rw [Multiset.count_eq_one_of_mem (Aof u).nodup hPA]
          have hg1 : 1 ≤ (polyNF Fq g).count P := Multiset.count_pos.mpr (polyOnePerDeg_sub_polyNF Fq P hPR)
          omega
        · have hz : (polyNF Fq u).count P = 0 := Multiset.count_eq_zero.mpr hPu
          omega
      · have hR0 : RadSet.val.count P = 0 := Multiset.count_eq_zero.mpr hPR
        have hA0 : (Aof u).val.count P = 0 := Multiset.count_eq_zero.mpr (fun h => hPR (Finset.mem_filter.mp h).1)
        rw [hR0, hA0]; omega
    rw [Finset.card_eq_sum_card_fiberwise (f := vof) (t := monicDivisors Fq f_rem) hv_mem]
    calc ∑ v ∈ monicDivisors Fq f_rem, (Fam.filter fun u => vof u = v).card
        ≤ ∑ _v ∈ monicDivisors Fq f_rem, unitIntervalConcentration fgkAtomModel S := by
          refine Finset.sum_le_sum fun v hv => ?_
          set Fib := Fam.filter (fun u => vof u = v)
          let Bof : Fq[X] → Finset ℕ := fun u => (Aof u).image Polynomial.natDegree
          have hBof_inj : Set.InjOn Bof ↑Fib := by
            intro u₁ h1 u₂ h2 hBeq
            have ⟨hu1F, hv1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
            have ⟨hu2F, hv2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
            have hAeq : Aof u₁ = Aof u₂ := by
              ext P; constructor
              · intro hP1
                have hPR : P ∈ RadSet := (Finset.mem_filter.mp hP1).1
                have hdmem : P.natDegree ∈ Bof u₂ := hBeq ▸ Finset.mem_image.mpr ⟨P, hP1, rfl⟩
                obtain ⟨Q, hQ2, hQdeg⟩ := Finset.mem_image.mp hdmem
                have hQP : Q = P := hRad_deg_inj (Finset.mem_filter.mp hQ2).1 hPR hQdeg
                rwa [← hQP]
              · intro hP2
                have hPR : P ∈ RadSet := (Finset.mem_filter.mp hP2).1
                have hdmem : P.natDegree ∈ Bof u₁ := hBeq.symm ▸ Finset.mem_image.mpr ⟨P, hP2, rfl⟩
                obtain ⟨Q, hQ1, hQdeg⟩ := Finset.mem_image.mp hdmem
                have hQP : Q = P := hRad_deg_inj (Finset.mem_filter.mp hQ1).1 hPR hQdeg
                rwa [← hQP]
            rw [← huv_eq u₁ hu1F, ← huv_eq u₂ hu2F, hAeq, hv1, hv2]
          rw [← Finset.card_image_of_injOn hBof_inj]
          unfold unitIntervalConcentration
          refine Finset.le_sup (f := Finset.card) ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · intro B hB
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
            refine Finset.mem_powerset.mpr fun d hd => ?_
            obtain ⟨P, hPu, rfl⟩ := Finset.mem_image.mp hd
            obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hPu).1
            rw [(Finset.mem_filter.mp d'.2).2.choose_spec.2]; exact d'.2
          · intro B₁ hB₁ B₂ hB₂
            obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hB₁
            obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hB₂
            have hsumB : ∀ u ∈ Fib, (∑ d ∈ Bof u, (d : ℝ)) = (m : ℝ) - (v.natDegree : ℝ) := by
              intro u huFib
              have ⟨huF, huv⟩ := Finset.mem_filter.mp huFib
              have ⟨umon, udeg⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp huF).1
              have hvmon : v.Monic := ((mem_monicDivisors_iff Fq hfrem_mon).mp hv).1
              have hAprod_mon : ((Aof u).prod id).Monic :=
                Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                  (fun P hP => hRad_mon P (Finset.mem_filter.mp hP).1)
              have hdeg_A : ((Aof u).prod id).natDegree = ∑ d ∈ Bof u, d := by
                have h1 : ((Aof u).prod id).natDegree = ∑ P ∈ Aof u, P.natDegree := by
                  have hgen : ∀ T : Finset Fq[X], (∀ P ∈ T, P.Monic) → (T.prod id).natDegree = ∑ P ∈ T, P.natDegree := by
                    intro T hT; induction T using Finset.induction_on with
                    | empty => simp
                    | insert a U ha ih =>
                      have ha_m := hT a (Finset.mem_insert_self a U)
                      have hU_m : (U.prod id).Monic := Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                        (fun P hP => hT P (Finset.mem_insert_of_mem hP))
                      rw [Finset.prod_insert ha, Finset.sum_insert ha, id_eq,
                        Polynomial.natDegree_mul ha_m.ne_zero hU_m.ne_zero, ih (fun P hP => hT P (Finset.mem_insert_of_mem hP))]
                  exact hgen (Aof u) fun P hP => hRad_mon P (Finset.mem_filter.mp hP).1
                rw [h1, Finset.sum_image (fun P₁ h1 P₂ h2 h => hRad_deg_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)]
              have hm_eq : (∑ d ∈ Bof u, d) + v.natDegree = m := by
                rw [← hdeg_A, ← Polynomial.natDegree_mul hAprod_mon.ne_zero hvmon.ne_zero, ← huv, huv_eq u huF, udeg]
              have hm_eqR : (∑ d ∈ Bof u, (d : ℝ)) + (v.natDegree : ℝ) = (m : ℝ) := by
                have := congrArg (Nat.cast (R := ℝ)) hm_eq; simpa [Nat.cast_sum] using this
              linarith
            change |(∑ d ∈ Bof u₁, (d : ℝ)) - ∑ d ∈ Bof u₂, (d : ℝ)| ≤ 1
            rw [hsumB u₁ hu₁, hsumB u₂ hu₂, sub_self, abs_zero]; norm_num
      _ = (monicDivisors Fq f_rem).card * unitIntervalConcentration fgkAtomModel S := by
          rw [Finset.sum_const, smul_eq_mul]
  exact hmain.trans (Nat.mul_le_mul_right _ (hprod_rem_le.trans (Nat.mul_le_mul_left _ hh_div_le)))

/-! ## 4. Analytic Helpers for Uniform-in-`q` Geometric Euler Product -/

private lemma sum_inv_sq_Icc_le_one_poly (y : ℕ) :
    ∑ j ∈ Finset.Icc 2 y, ((1 : ℝ) / (j : ℝ)) ^ 2 ≤ 1 := by
  have hsub : Finset.Icc 2 y ⊆ Finset.Ioc 1 y := fun j hj =>
    Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  by_cases hy : 1 ≤ y
  · have htele : ∀ n ∈ Finset.Ioc 1 y,
        ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hnm1, div_sub_div _ _ (by linarith) (by linarith)]
      have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum, one_div, sq, ← mul_inv, one_div]
      exact inv_anti₀ (by nlinarith) (by nlinarith)
    calc ∑ n ∈ Finset.Ioc 1 y, ((1 : ℝ) / (n : ℝ)) ^ 2
        ≤ ∑ n ∈ Finset.Ioc 1 y, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := Finset.sum_le_sum htele
      _ = 1 - (1 : ℝ) / (y : ℝ) := by
          clear hsub htele
          induction y, hy using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [show Finset.Ioc 1 (k + 1) = insert (k + 1) (Finset.Ioc 1 k) by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel]; ring
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (y : ℝ) by positivity]
  · have : y = 0 := by omega
    subst this; simp

private lemma exp_le_one_add_three_sq {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ 3 / 4) :
    Real.exp u ≤ 1 + u + 3 * u ^ 2 := by
  have h1 : Real.exp (u / 2) ≤ (1 - u / 2)⁻¹ := by
    have := inv_anti₀ (by linarith : 0 < 1 - u / 2) (show 1 - u / 2 ≤ Real.exp (-(u / 2)) by linarith [Real.add_one_le_exp (-(u / 2))])
    rwa [← Real.exp_neg, neg_neg] at this
  have h2 : Real.exp u ≤ ((1 - u / 2)⁻¹) ^ 2 := by
    conv_lhs => rw [show u = ((2 : ℕ) : ℝ) * (u / 2) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have h3 : ((1 - u / 2)⁻¹) ^ 2 ≤ 1 + u + 3 * u ^ 2 := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos (by linarith : 0 < 1 - u / 2))]
    have h4 : 0 ≤ u ^ 2 * (9 / 4 - 11 / 4 * u + 3 / 4 * u ^ 2) :=
      mul_nonneg (sq_nonneg u) (by nlinarith [sq_nonneg u])
    linarith
  exact h2.trans h3

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg x)]

private lemma inv_le_exp_three_mul_prod_irreds {y : ℕ} (hy : 1 ≤ y) :
    (1 : ℝ) / (y : ℝ) ≤
      Real.exp 3 * ∏ P ∈ (Finset.Icc 1 y).biUnion (monicIrreds Fq),
        (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast card_Fq_ge_two Fq
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 1 y) (monicIrreds Fq) := by
    intro d₁ _ d₂ _ hne
    show Disjoint (monicIrreds Fq d₁) (monicIrreds Fq d₂)
    rw [Finset.disjoint_left]; intro P h1 h2
    have hd1 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp h1).1).2
    have hd2 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp h2).1).2
    exact hne (hd1.symm.trans hd2)
  rw [Finset.prod_biUnion hdisj]
  have hinner : ∀ d ∈ Finset.Icc 1 y,
      Real.exp (-(1 : ℝ) / (d : ℝ) - 2 * ((1 / 2 : ℝ) ^ d)) ≤
        ∏ P ∈ monicIrreds Fq d, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) := by
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hdeg_eq : ∏ P ∈ monicIrreds Fq d, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) =
        (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d)) ^ (irredCount Fq d) := by
      rw [Finset.prod_congr rfl (fun P hP => by rw [((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hP).1).2]),
        Finset.prod_const]; rfl
    rw [hdeg_eq]
    set x : ℝ := (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d)
    have hx0 : 0 ≤ x := by positivity
    have hqd_ge2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
        _ ≤ (Fintype.card Fq : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hq2 d
    have hx_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqd_ge2
    have h1x : Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
      have hinv : 1 / (1 - x) ≤ Real.exp (x + 2 * x ^ 2) := by
        have halg : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
          have : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
          linarith
        exact halg.trans (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)])
      have hrec := inv_anti₀ (div_pos zero_lt_one (by linarith : 0 < 1 - x)) hinv
      rw [one_div, inv_inv, ← Real.exp_neg] at hrec
      simpa [show -(x + 2 * x ^ 2) = -x - 2 * x ^ 2 by ring] using hrec
    have hpow : Real.exp ((irredCount Fq d : ℝ) * (-x - 2 * x ^ 2)) ≤ (1 - x) ^ (irredCount Fq d) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1x _
    refine (Real.exp_le_exp.mpr ?_).trans hpow
    have hnx : (irredCount Fq d : ℝ) * x ≤ (1 : ℝ) / (d : ℝ) := by
      have h1 : (d : ℝ) * (irredCount Fq d : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d := by
        exact_mod_cast mul_irredCount_le_pow Fq hd1
      dsimp only [x]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hx_2d : x ≤ (1 / 2 : ℝ) ^ d := by
      dsimp only [x]; rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq2 d)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hnx2 : (irredCount Fq d : ℝ) * x ^ 2 ≤ (1 / 2 : ℝ) ^ d := by
      calc (irredCount Fq d : ℝ) * x ^ 2 = ((irredCount Fq d : ℝ) * x) * x := by ring
        _ ≤ ((1 : ℝ) / (d : ℝ)) * (1 / 2 : ℝ) ^ d := mul_le_mul hnx hx_2d hx0 (by positivity)
        _ ≤ 1 * (1 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hd_ge1 (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) ^ d := one_mul _
    have heq : (irredCount Fq d : ℝ) * (-x - 2 * x ^ 2) =
        -((irredCount Fq d : ℝ) * x) - 2 * ((irredCount Fq d : ℝ) * x ^ 2) := by ring
    rw [heq, neg_div]; linarith
  have hprod_ge : Real.exp (∑ d ∈ Finset.Icc 1 y, (-(1 : ℝ) / (d : ℝ) - 2 * (1 / 2 : ℝ) ^ d)) ≤
      ∏ d ∈ Finset.Icc 1 y, ∏ P ∈ monicIrreds Fq d, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) := by
    rw [Real.exp_sum]; exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hinner
  have hharm := sum_inv_Icc_le_log_add_one hy
  have hgeom2 : ∑ d ∈ Finset.Icc 1 y, (1 / 2 : ℝ) ^ d ≤ 1 := by
    have h1 : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ d ≤ 1 := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        -- Exact formula `∑_{d=1}^k (1/2)^d = 1 - (1/2)^k`!
        have hex : ∀ r : ℕ, ∑ d ∈ Finset.Icc 1 r, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ r := by
          intro r; induction r with
          | zero => simp
          | succ j ihj =>
            rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihj, pow_succ]; ring
        rw [hex k, pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
    exact h1 y
  have hsum_ge : -(Real.log (y : ℝ) + 3) ≤
      ∑ d ∈ Finset.Icc 1 y, (-(1 : ℝ) / (d : ℝ) - 2 * (1 / 2 : ℝ) ^ d) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hneg : ∑ d ∈ Finset.Icc 1 y, (-(1 : ℝ) / (d : ℝ)) = -∑ d ∈ Finset.Icc 1 y, (1 : ℝ) / (d : ℝ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [hneg]; linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by positivity
  calc (1 : ℝ) / (y : ℝ) = Real.exp 3 * Real.exp (-(Real.log (y : ℝ) + 3)) := by
        rw [← Real.exp_add, show (3 : ℝ) + -(Real.log (y : ℝ) + 3) = -Real.log (y : ℝ) by ring,
          Real.exp_neg, Real.exp_log hypos, one_div]
    _ ≤ Real.exp 3 * Real.exp (∑ d ∈ Finset.Icc 1 y, (-(1 : ℝ) / (d : ℝ) - 2 * (1 / 2 : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_ge) (Real.exp_pos 3).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos 3).le

private lemma one_sub_sq_sum_succ_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (E : ℕ) :
    (1 - x) ^ 2 * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ 1 := by
  have hexact : ∀ n : ℕ, (1 - x) * ∑ e ∈ Finset.range n, ((e + 1 : ℕ) : ℝ) * x ^ e =
      (∑ e ∈ Finset.range n, x ^ e) - (n : ℝ) * x ^ n := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; push_cast; rw [pow_succ]; ring
  have h1 : (1 - x) * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤ ∑ e ∈ Finset.range E, x ^ e := by
    rw [hexact E]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) E) (pow_nonneg hx0 E)]
  have h2 : (1 - x) * ∑ e ∈ Finset.range E, x ^ e ≤ 1 := by
    rw [geom_sum_eq (ne_of_lt hx1)]
    have hne : x - 1 ≠ 0 := by linarith
    have heq : (1 - x) * ((x ^ E - 1) / (x - 1)) = 1 - x ^ E := by field_simp; ring
    rw [heq]; linarith [pow_nonneg hx0 E]
  calc (1 - x) ^ 2 * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e
      = (1 - x) * ((1 - x) * ∑ e ∈ Finset.range E, ((e + 1 : ℕ) : ℝ) * x ^ e) := by ring
    _ ≤ (1 - x) * ∑ e ∈ Finset.range E, x ^ e := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ 1 := h2

private lemma degree_d_excess_factor_le {d n : ℕ} {x : ℝ} (hd : 2 ≤ d)
    (hx0 : 0 ≤ x) (hx_d : x ≤ (1 : ℝ) / (d : ℝ)) (hx4 : x ≤ 1 / 4)
    (hnx : (n : ℝ) * x ≤ (1 : ℝ) / (d : ℝ)) :
    (1 - x)⁻¹ ^ n - (n : ℝ) * x * (1 - x) ^ n ≤ Real.exp (15 * ((1 : ℝ) / (d : ℝ)) ^ 2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1d_half : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
    have halg : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)]
      have : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    exact halg.trans (by linarith [Real.add_one_le_exp (x + 2 * x ^ 2)])
  set u : ℝ := (n : ℝ) * (x + 2 * x ^ 2)
  have hu0 : 0 ≤ u := by positivity
  have hnx2 : (n : ℝ) * x ^ 2 ≤ ((1 : ℝ) / (d : ℝ)) ^ 2 := by
    calc (n : ℝ) * x ^ 2 = ((n : ℝ) * x) * x := by ring
      _ ≤ ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (d : ℝ)) := mul_le_mul hnx hx_d hx0 (by positivity)
      _ = ((1 : ℝ) / (d : ℝ)) ^ 2 := (sq _).symm
  have hu_le_34 : u ≤ 3 / 4 := by
    have h1 : (n : ℝ) * x ^ 2 ≤ (1 / 2 : ℝ) * (1 / 4) := by rw [sq, ← mul_assoc]; exact mul_le_mul (hnx.trans h1d_half) hx4 hx0 (by norm_num)
    dsimp only [u]; linarith
  have hu_le_2d : u ≤ 2 * ((1 : ℝ) / (d : ℝ)) := by
    dsimp only [u]
    have h1 : (n : ℝ) * x ^ 2 ≤ (1 / 4 : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
      calc (n : ℝ) * x ^ 2 = x * ((n : ℝ) * x) := by ring
        _ ≤ (1 / 4 : ℝ) * ((1 : ℝ) / (d : ℝ)) := mul_le_mul hx4 hnx (by positivity) (by norm_num)
    linarith
  have hpow_le : (1 - x)⁻¹ ^ n ≤ 1 + u + 3 * u ^ 2 := by
    calc (1 - x)⁻¹ ^ n ≤ (Real.exp (x + 2 * x ^ 2)) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1 - x)) hinv_le n
      _ = Real.exp u := (Real.exp_nat_mul _ n).symm
      _ ≤ 1 + u + 3 * u ^ 2 := exp_le_one_add_three_sq hu0 hu_le_34
  have hbern : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := one_sub_pow_ge_one_sub_mul hx0 (by linarith) n
  have hsub_ge : (n : ℝ) * x - ((n : ℝ) * x) ^ 2 ≤ (n : ℝ) * x * (1 - x) ^ n := by
    have := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ (n : ℝ) * x)
    linarith
  have hu2_le : u ^ 2 ≤ 4 * ((1 : ℝ) / (d : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hu0 hu_le_2d 2; linarith
  have hnx_sq : ((n : ℝ) * x) ^ 2 ≤ ((1 : ℝ) / (d : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hnx 2
  have hbound : (1 - x)⁻¹ ^ n - (n : ℝ) * x * (1 - x) ^ n ≤ 1 + 15 * ((1 : ℝ) / (d : ℝ)) ^ 2 := by
    dsimp only [u] at hpow_le hu2_le
    linarith
  exact hbound.trans (by linarith [Real.add_one_le_exp (15 * ((1 : ℝ) / (d : ℝ)) ^ 2)])

/-! ## 5. Main Theorems for Monic Finite-Field Polynomials `polyDivisorDelta` -/

private lemma Icc_two_subset_fgkAtomSet {N y B : ℕ} (hyN : y ≤ N)
    (hB : Real.log (N : ℝ) ≤ (B : ℝ)) :
    Finset.Icc 2 y ⊆ fgkAtomModel.atomSet (Nat.sqrt B + 2) := by
  intro j hj
  have ⟨hj2, hjy⟩ := Finset.mem_Icc.mp hj
  have hjN : j ≤ N := hjy.trans hyN
  have hlogj_lt : Real.log (j : ℝ) < ((Nat.sqrt B + 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.log (j : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hjN)
    have h2 : B < (Nat.sqrt B + 2) ^ 2 := by have := Nat.lt_succ_sqrt B; nlinarith
    have h2R : (B : ℝ) < ((Nat.sqrt B + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
    linarith
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  let J := Nat.sqrt B + 2
  let r := Real.sqrt (Real.log (j : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hlogj_pos
  have hr_sq : r ^ 2 = Real.log (j : ℝ) := Real.sq_sqrt hlogj_pos.le
  have hr_lt_J : r < (J : ℝ) := by
    by_contra hge; push Not at hge
    have : (J : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
    linarith
  let m := Nat.floor r
  have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr_pos.le
  have hm_lt : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have hex : ∃ s < J, (s : ℝ) ^ 2 < Real.log (j : ℝ) ∧ Real.log (j : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
    by_cases heq : (m : ℝ) = r
    · have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero] at heq; linarith
      refine ⟨m - 1, ?_, ?_, ?_⟩
      · have hmJ : m < J := by exact_mod_cast (heq.symm ▸ hr_lt_J : (m : ℝ) < (J : ℝ))
        omega
      · have h1 : ((m - 1 : ℕ) : ℝ) < r := by rw [Nat.cast_sub hm1, Nat.cast_one, heq]; linarith
        have : ((m - 1 : ℕ) : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
        linarith
      · have hsucc : m - 1 + 1 = m := by omega
        rw [hsucc, heq, hr_sq]
    · have hm_lt_r : (m : ℝ) < r := lt_of_le_of_ne hm_le heq
      refine ⟨m, by exact_mod_cast (hm_lt_r.trans hr_lt_J), ?_, ?_⟩
      · have : (m : ℝ) ^ 2 < r ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      · have : r ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        linarith
  obtain ⟨s, hsJ, hlo, hhi⟩ := hex
  refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hsJ, ?_⟩
  exact (fgkAtomModel.shellAtoms_spec s j).mpr ⟨by simp [fgkAtomModel, hj2]; positivity, hlo, hhi⟩

set_option maxHeartbeats 1200000 in
/-- **Main Upper-Tail Theorem for Monic Finite-Field Polynomials `polyDivisorDelta`**:
Uniformly over ALL finite fields `Fq` (`|Fq| ≥ 2`), all `N ≥ 2`, and all `t ≥ 0`,
`ℙ_{f ∈ 𝔽_q[t]_N}(Δ_q(f) > e^t * (1 + log N)^(193/500)) ≤ C * exp(-c * t)`. -/
theorem polyDivisorDelta_exp_tail :
    ∃ C > 0, ∃ c > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 ≤ t →
      (((monicPolys Fq N).filter fun f =>
        Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
          (polyDivisorDelta Fq f : ℝ)).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤
        C * Real.exp (-c * t) := by
  obtain ⟨C_Δ, hCΔ, c_Δ, hcΔ, hconc⟩ := model_concentration_exp_tail fgkAtomModel
  let c0 : ℝ := min (min (1 / 32 : ℝ) (c_Δ / 4)) (1 / 8 : ℝ)
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  let T0 : ℝ := 128
  let C_raw : ℝ := 8 + Real.exp 3 * (6 * Real.exp 15) * Real.exp 1 + Real.exp 3 * C_Δ * Real.exp c_Δ
  let C0 : ℝ := max (Real.exp (c0 * T0)) C_raw + 1
  refine ⟨C0, by positivity, c0, hc0, fun Fq _ _ _ N hN t ht => ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast card_Fq_ge_two Fq
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  have hqN_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ N := pow_pos hq_pos N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases ht_small : t < T0
  · have hle1 : (((monicPolys Fq N).filter fun f =>
        Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
          (polyDivisorDelta Fq f : ℝ)).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤ 1 := by
      rw [div_le_one hqN_pos, ← Nat.cast_pow, ← card_monicPolys Fq N]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h1le : 1 ≤ C0 * Real.exp (-c0 * t) := by
      have hexp : Real.exp (c0 * t) ≤ C0 :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans ((le_max_left (Real.exp (c0 * T0)) C_raw).trans (by dsimp only [C0]; linarith))
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact hexp
    exact hle1.trans h1le
  · push Not at ht_small
    -- Regime 1: `N ≤ t` ⇒ trivial bound `polyDivisorDelta f ≤ (monicDivisors f).card ≤ 2^N ≤ exp t`!
    by_cases hN_small : (N : ℝ) ≤ t
    · have hemp : ((monicPolys Fq N).filter fun f =>
          Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have ⟨hfM, hgt⟩ := Finset.mem_filter.mp hf
        have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hfM
        have hle2N : polyDivisorDelta Fq f ≤ 2 ^ N := by
          have h1 : polyDivisorDelta Fq f ≤ (monicDivisors Fq f).card := by
            unfold polyDivisorDelta; refine Finset.sup_le fun m hm => Finset.card_le_card fun u hu => ?_
            have ⟨huM, hud⟩ := Finset.mem_filter.mp hu
            exact (mem_monicDivisors_iff Fq hfmon).mpr ⟨((mem_monicPolys_iff Fq).mp huM).1, hud⟩
          have h2 : (monicDivisors Fq f).card ≤ 2 ^ N := by
            rw [card_monicDivisors_eq_prod Fq hfmon]
            have h3 : ∏ P ∈ (polyNF Fq f).toFinset, ((polyNF Fq f).count P + 1) ≤
                2 ^ (∑ P ∈ (polyNF Fq f).toFinset, (polyNF Fq f).count P) := by
              rw [← Finset.prod_pow_eq_pow_sum]
              exact Finset.prod_le_prod' fun P _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
            have h4 : ∑ P ∈ (polyNF Fq f).toFinset, (polyNF Fq f).count P ≤ N := by
              have hdeg_s : ∑ P ∈ (polyNF Fq f).toFinset, (polyNF Fq f).count P * P.natDegree = N := by
                rw [← hfdeg, natDegree_eq_sum_polyNF Fq hfmon]
                have hgen : ∀ s : Multiset Fq[X], (s.map Polynomial.natDegree).sum = ∑ P ∈ s.toFinset, s.count P * P.natDegree := by
                  intro s; induction s using Multiset.induction_on with
                  | empty => simp
                  | cons a t ih =>
                    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
                    by_cases ha : a ∈ t.toFinset
                    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha,
                        ← Finset.add_sum_erase (s := t.toFinset) (f := fun P => (a ::ₘ t).count P * P.natDegree) ha]
                      have her : ∑ P ∈ t.toFinset.erase a, (a ::ₘ t).count P * P.natDegree =
                          ∑ P ∈ t.toFinset.erase a, t.count P * P.natDegree :=
                        Finset.sum_congr rfl fun P hP => by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hP)]
                      rw [her, Multiset.count_cons_self]; ring
                    · rw [Finset.sum_insert ha, Multiset.count_cons_self, Multiset.count_eq_zero.mpr (by simpa using ha)]
                      have her : ∑ P ∈ t.toFinset, (a ::ₘ t).count P * P.natDegree =
                          ∑ P ∈ t.toFinset, t.count P * P.natDegree :=
                        Finset.sum_congr rfl fun P hP => by rw [Multiset.count_cons_of_ne (show P ≠ a from fun h => ha (h ▸ hP))]
                      rw [her]; ring
                exact (hgen (polyNF Fq f)).symm
              rw [← hdeg_s]
              refine Finset.sum_le_sum fun P hP => Nat.le_mul_of_pos_right _
                (mem_monicIrreds_of_mem_polyNF Fq hfmon.ne_zero (Multiset.mem_toFinset.mp hP)).2
            exact h3.trans (Nat.pow_le_pow_right (by norm_num) h4)
          exact h1.trans h2
        have h2N_le : (2 : ℝ) ^ N ≤ Real.exp t := by
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            _ ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
        have h1le_rpow : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        have hΔR : (polyDivisorDelta Fq f : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hle2N
        nlinarith [Real.exp_pos t]
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · -- Regime 2: `t < N` and `128 ≤ t`.
      push Not at hN_small
      obtain ⟨y, hy_ge2, hy_le_N, hNy_le, hN_4y_ge⟩ : ∃ y : ℕ,
          2 ≤ y ∧ y ≤ N ∧ ((N / y : ℕ) : ℝ) ≤ t / 4 ∧ t / 32 ≤ (N : ℝ) / (4 * (y : ℝ)) := by
        let q_cut : ℕ := ⌊t / 6⌋₊
        have hq_ge : 21 ≤ q_cut := Nat.le_floor (by dsimp only [T0] at ht_small; linarith)
        have hq_le : (q_cut : ℝ) ≤ t / 6 := Nat.floor_le (by linarith)
        have hq_gt : t / 6 - 1 < (q_cut : ℝ) := by linarith [Nat.lt_floor_add_one (t / 6)]
        have hy2 : 2 ≤ N / q_cut := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q_cut)]
          have : (2 * (q_cut : ℝ)) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
        refine ⟨N / q_cut, hy2, Nat.div_le_self N q_cut, ?_, ?_⟩
        · have hlt : N < q_cut * (N / q_cut + 1) := by
            have := Nat.lt_div_mul_add (a := N) (b := q_cut) (by omega : 0 < q_cut); linarith
          have hmul_le : (N / q_cut) * (N / (N / q_cut)) ≤ N := Nat.mul_div_le N (N / q_cut)
          have hdiv_le : N / (N / q_cut) ≤ q_cut + q_cut / 2 := by
            have h1 : (N / q_cut) * (N / (N / q_cut)) < q_cut * (N / q_cut) + q_cut := by linarith
            have h2 : q_cut ≤ (N / q_cut) * (q_cut / 2) + (N / q_cut) := by
              have := Nat.div_add_mod q_cut 2
              have hmod : q_cut % 2 ≤ 1 := by omega
              nlinarith
            have h3 : (N / q_cut) * (N / (N / q_cut)) < (N / q_cut) * (q_cut + q_cut / 2 + 1) := by nlinarith
            have h4 : N / (N / q_cut) < q_cut + q_cut / 2 + 1 := Nat.lt_of_mul_lt_mul_left h3
            omega
          have hq2' : ((q_cut / 2 : ℕ) : ℝ) ≤ (q_cut : ℝ) / 2 := by
            have h : (2 : ℝ) * ((q_cut / 2 : ℕ) : ℝ) ≤ (q_cut : ℝ) := by exact_mod_cast Nat.mul_div_le q_cut 2
            linarith
          have hcast : ((N / (N / q_cut) : ℕ) : ℝ) ≤ (q_cut : ℝ) + ((q_cut / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_le
          linarith
        · have hqy_le : (q_cut : ℝ) * ((N / q_cut : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N q_cut
          have h1 : (q_cut : ℝ) / 4 ≤ (N : ℝ) / (4 * ((N / q_cut : ℕ) : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          dsimp only [T0] at ht_small; linarith
      obtain ⟨B, hB1, hB_ge, h1B_le⟩ : ∃ B : ℕ,
          1 ≤ B ∧ Real.log (N : ℝ) ≤ (B : ℝ) ∧
          (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) ≤ Real.exp 1 * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := by
        refine ⟨⌈Real.log (N : ℝ)⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (Real.log (N : ℝ))], ?_⟩
        have h1B : 1 + ((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
          push_cast; linarith [Nat.ceil_lt_add_one hlogN_nn]
        have h3pow : (3 : ℝ) ^ ((193 : ℝ) / 500) ≤ Real.exp 1 := by
          calc (3 : ℝ) ^ ((193 : ℝ) / 500) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 2 := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (1 + ((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)) ^ ((193 : ℝ) / 500)
            ≤ (3 * (1 + Real.log (N : ℝ))) ^ ((193 : ℝ) / 500) :=
              Real.rpow_le_rpow (by positivity) h1B (by norm_num)
          _ = (3 : ℝ) ^ ((193 : ℝ) / 500) * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ Real.exp 1 * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
              mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg (by linarith) _)
      -- Define the 3 bad sets in `monicPolys Fq N`:
      let Bad1 := subPolys Fq (fun d => d ≤ y) N
      let Bad2 := (monicPolys Fq N).filter fun f =>
        (polySmoothPart Fq y f).natDegree < N ∧
        Real.exp (t / 4 - 1) < ((monicDivisors Fq (polySmoothExcess Fq y (polySmoothPart Fq y f))).card : ℝ)
      let Bad3 := (monicPolys Fq N).filter fun f =>
        (polySmoothPart Fq y f).natDegree < N ∧
        Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
          (unitIntervalConcentration fgkAtomModel (polyDegSupport Fq y (polySmoothPart Fq y f)) : ℝ)
      -- Coverage!
      have hcov : ((monicPolys Fq N).filter fun f =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)) ⊆
          Bad1 ∪ (Bad2 ∪ Bad3) := by
        intro f hf
        have ⟨hfM, hgt⟩ := Finset.mem_filter.mp hf
        have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hfM
        by_cases h1 : ∀ P ∈ polyNF Fq f, P.natDegree ≤ y
        · exact Finset.mem_union_left _ ((mem_subPolys_iff Fq).mpr ⟨hfM, h1⟩)
        · have hsm_lt : (polySmoothPart Fq y f).natDegree < N := by
            push Not at h1; obtain ⟨P₀, hP₀, hP₀y⟩ := h1
            have hmul := polySmoothPart_mul_roughPart Fq y hfmon
            have hgm := polySmoothPart_monic Fq y hfmon
            have hhm := polyRoughPart_monic Fq y hfmon
            have hP₀r : P₀ ∈ polyNF Fq (polyRoughPart Fq y f) := by
              rw [polyNF_polyRoughPart Fq y hfmon]; exact Multiset.mem_filter.mpr ⟨hP₀, hP₀y⟩
            have hhdeg_pos : 1 ≤ (polyRoughPart Fq y f).natDegree := by
              rw [natDegree_eq_sum_polyNF Fq hhm]
              have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) P₀.natDegree
                (Multiset.mem_map.mpr ⟨P₀, hP₀r, rfl⟩)
              omega
            have hdeg_add : (polySmoothPart Fq y f).natDegree + (polyRoughPart Fq y f).natDegree = N := by
              rw [← Polynomial.natDegree_mul hgm.ne_zero hhm.ne_zero, hmul, hfdeg]
            omega
          by_cases h2 : Real.exp (t / 4 - 1) < ((monicDivisors Fq (polySmoothExcess Fq y (polySmoothPart Fq y f))).card : ℝ)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfM, hsm_lt, h2⟩))
          · push Not at h2
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfM, hsm_lt, ?_⟩))
            by_contra h3; push Not at h3
            have hdet := polyDivisorDelta_le_mul_concentration Fq hy_ge2 hfM
            have hdetR : (polyDivisorDelta Fq f : ℝ) ≤
                ((monicDivisors Fq (polySmoothExcess Fq y (polySmoothPart Fq y f))).card : ℝ) * (2 : ℝ) ^ (N / y) *
                  (unitIntervalConcentration fgkAtomModel (polyDegSupport Fq y (polySmoothPart Fq y f)) : ℝ) := by
              exact_mod_cast hdet
            have h2Ny : (2 : ℝ) ^ (N / y) ≤ Real.exp (t / 4) := by
              have hlog2 : Real.log 2 ≤ 1 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
              calc (2 : ℝ) ^ (N / y) = Real.exp (((N / y : ℕ) : ℝ) * Real.log 2) := by
                    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
                _ ≤ Real.exp (t / 4) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (N / y)])
            have hfinal : (polyDivisorDelta Fq f : ℝ) ≤
                Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := by
              calc (polyDivisorDelta Fq f : ℝ)
                  ≤ (Real.exp (t / 4 - 1) * Real.exp (t / 4)) *
                      (Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500)) :=
                    hdetR.trans (mul_le_mul (mul_le_mul h2 h2Ny (by positivity) (Real.exp_pos _).le) h3
                      (by positivity) (by positivity))
                _ = Real.exp (t - 2) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) := by
                    rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add]; ring_nf
                _ ≤ Real.exp (t - 2) * (Real.exp 1 * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500)) :=
                    mul_le_mul_of_nonneg_left h1B_le (Real.exp_pos _).le
                _ = Real.exp (t - 1) * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := by
                    rw [← mul_assoc, ← Real.exp_add]; ring_nf
                _ ≤ Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
                    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
                      (Real.rpow_nonneg (by linarith) _)
            linarith
      -- Bound `Bad1` via `polySmoothProb_le`!
      have hBad1 : (Bad1.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤ 8 * Real.exp (-c0 * t) := by
        have h1 : (Bad1.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) = polySmoothProb Fq N y := rfl
        rw [h1]
        calc polySmoothProb Fq N y
            ≤ 8 * Real.exp (-(N : ℝ) / (4 * (y : ℝ))) := polySmoothProb_le Fq hy_ge2 N
          _ ≤ 8 * Real.exp (-(1 / 32 : ℝ) * t) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (by norm_num)
          _ ≤ 8 * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have : c0 ≤ 1 / 32 := le_trans (min_le_left _ _) (min_le_left _ _)
              nlinarith
      -- General finite-box geometric-per-irreducible domination for smooth part `g` of degree `< N`!
      let AllI : Finset Fq[X] := (Finset.Icc 1 y).biUnion (monicIrreds Fq)
      let Box := (↥AllI → Fin (N + 1))
      let geomWt : Box → ℝ := fun e =>
        ∏ P : ↥AllI,
          (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) *
            ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.1.natDegree)) ^ (e P).1
      have hAllI_irred : ∀ P ∈ AllI, Irreducible P ∧ P.Monic ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ y := by
        intro P hP
        obtain ⟨d, hd, hPirr⟩ := Finset.mem_biUnion.mp hP
        have ⟨hPmon, hPdeg⟩ := (mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPirr).1
        have hPi := (Finset.mem_filter.mp hPirr).2
        have ⟨hd1, hdy⟩ := Finset.mem_Icc.mp hd
        exact ⟨hPi, hPmon, hPdeg.symm ▸ hd1, hPdeg.symm ▸ hdy⟩
      have hgeom_dom : ∀ (Q_g : Fq[X] → Prop) [DecidablePred Q_g],
          (((monicPolys Fq N).filter fun f =>
            (polySmoothPart Fq y f).natDegree < N ∧ Q_g (polySmoothPart Fq y f)).card : ℝ) /
            ((Fintype.card Fq : ℝ) ^ N) ≤
          Real.exp 3 *
            ∑ e ∈ Finset.univ.filter (fun e : Box =>
              Q_g (∏ P : ↥AllI, P.1 ^ (e P).1)), geomWt e := by
        intro Q_g _
        set SmoothLt := ((Finset.range N).biUnion (subPolys Fq (fun d => d ≤ y))).filter Q_g
        have hmap_sm : ∀ f ∈ (monicPolys Fq N).filter (fun f => (polySmoothPart Fq y f).natDegree < N ∧ Q_g (polySmoothPart Fq y f)),
            polySmoothPart Fq y f ∈ SmoothLt := by
          intro f hf
          have ⟨hfM, hlt, hQ⟩ := Finset.mem_filter.mp hf
          have hfmon := ((mem_monicPolys_iff Fq).mp hfM).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(polySmoothPart Fq y f).natDegree,
            Finset.mem_range.mpr hlt, (mem_subPolys_iff Fq).mpr ⟨(mem_monicPolys_iff Fq).mpr ⟨polySmoothPart_monic Fq y hfmon, rfl⟩, ?_⟩⟩, hQ⟩
          intro P hP; rw [polyNF_polySmoothPart Fq y hfmon] at hP; exact (Multiset.mem_filter.mp hP).2
        -- For each `g ∈ SmoothLt` of degree `m < N`, `#{f ∈ monicPolys Fq N : polySmoothPart y f = g} = #(subPolys (y < ·) (N - m))`!
        have hfib_g : ∀ g ∈ SmoothLt,
            (((monicPolys Fq N).filter fun f => polySmoothPart Fq y f = g).card : ℝ) /
              ((Fintype.card Fq : ℝ) ^ N) ≤
            Real.exp 3 * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) *
              ∏ P ∈ AllI, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) := by
          intro g hg
          obtain ⟨m, hmN, hgSm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hg).1
          have ⟨hgM, hgC⟩ := (mem_subPolys_iff Fq).mp hgSm
          have ⟨hgmon, hgdeg⟩ := (mem_monicPolys_iff Fq).mp hgM
          have hcard_eq : ((monicPolys Fq N).filter fun f => polySmoothPart Fq y f = g).card =
              (subPolys Fq (fun d => y < d) (N - g.natDegree)).card := by
            symm
            refine Finset.card_bij (fun h _ => g * h) ?_ ?_ ?_
            · intro h hh
              have ⟨hhM, hhC⟩ := (mem_subPolys_iff Fq).mp hh
              have ⟨hhmon, hhdeg⟩ := (mem_monicPolys_iff Fq).mp hhM
              have hltN : g.natDegree < N := hgdeg.symm ▸ Finset.mem_range.mp hmN
              have hprod_mon : (g * h).Monic := hgmon.mul hhmon
              refine Finset.mem_filter.mpr ⟨(mem_monicPolys_iff Fq).mpr
                ⟨hprod_mon, by rw [Polynomial.natDegree_mul hgmon.ne_zero hhmon.ne_zero, hhdeg]; omega⟩, ?_⟩
              rw [monic_eq_iff_polyNF_eq Fq (polySmoothPart_monic Fq y hprod_mon) hgmon,
                polyNF_polySmoothPart Fq y hprod_mon, polyNF_mul Fq hgmon.ne_zero hhmon.ne_zero,
                Multiset.filter_add,
                Multiset.filter_eq_self.mpr (fun P hP => hgC P hP),
                Multiset.filter_eq_nil.mpr (fun P hP => not_le.mpr (hhC P hP)), add_zero]
            · intro h₁ _ h₂ _ heq; exact mul_left_cancel₀ hgmon.ne_zero heq
            · intro f hf
              have ⟨hfM, hsm_eq⟩ := Finset.mem_filter.mp hf
              have ⟨hfmon, hfdeg⟩ := (mem_monicPolys_iff Fq).mp hfM
              let h := polyRoughPart Fq y f
              have hhmon := polyRoughPart_monic Fq y hfmon
              have hmul : g * h = f := hsm_eq ▸ polySmoothPart_mul_roughPart Fq y hfmon
              have hhdeg : h.natDegree = N - g.natDegree := by
                have := Polynomial.natDegree_mul hgmon.ne_zero hhmon.ne_zero
                rw [hmul, hfdeg] at this
                dsimp only [h]
                omega
              refine ⟨h, (mem_subPolys_iff Fq).mpr ⟨(mem_monicPolys_iff Fq).mpr ⟨hhmon, hhdeg⟩, fun P hP => ?_⟩, hmul⟩
              rw [polyNF_polyRoughPart Fq y hfmon] at hP; exact (Multiset.mem_filter.mp hP).2
          rw [hcard_eq]
          have hltN : g.natDegree < N := hgdeg.symm ▸ Finset.mem_range.mp hmN
          have hpow_sp : (Fintype.card Fq : ℝ) ^ N =
              (Fintype.card Fq : ℝ) ^ g.natDegree * (Fintype.card Fq : ℝ) ^ (N - g.natDegree) := by
            rw [← pow_add, Nat.add_sub_of_le hltN.le]
          rw [hpow_sp, show ((subPolys Fq (fun d => y < d) (N - g.natDegree)).card : ℝ) /
              ((Fintype.card Fq : ℝ) ^ g.natDegree * (Fintype.card Fq : ℝ) ^ (N - g.natDegree)) =
              ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) * polyRoughProb Fq (N - g.natDegree) y by
                unfold polyRoughProb; ring]
          have hrough := (polyRoughProb_le Fq (by omega : 1 ≤ y) (N - g.natDegree) (by omega)).trans
            (inv_le_exp_three_mul_prod_irreds Fq (by omega : 1 ≤ y))
          calc ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) * polyRoughProb Fq (N - g.natDegree) y
              ≤ ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) *
                  (Real.exp 3 * ∏ P ∈ AllI, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree))) :=
                mul_le_mul_of_nonneg_left hrough (by positivity)
            _ = Real.exp 3 * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) *
                  ∏ P ∈ AllI, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) := by ring
        -- Embed `SmoothLt` injectively into `Box` via `g ↦ (fun P => ⟨(polyNF g).count P, ...⟩)`!
        have hcnt_lt : ∀ g ∈ SmoothLt, ∀ P : ↥AllI, (polyNF Fq g).count P.1 < N + 1 := by
          intro g hg P
          obtain ⟨m, hmN, hgSm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hg).1
          have ⟨hgmon, hgdeg⟩ := (mem_monicPolys_iff Fq).mp ((mem_subPolys_iff Fq).mp hgSm).1
          have hP1 := (hAllI_irred P.1 P.2).2.2.1
          have hle : (polyNF Fq g).count P.1 * P.1.natDegree ≤ g.natDegree := by
            rw [natDegree_eq_sum_polyNF Fq hgmon]
            have hgen : ∀ s : Multiset Fq[X], s.count P.1 * P.1.natDegree ≤ (s.map Polynomial.natDegree).sum := by
              intro s; induction s using Multiset.induction_on with
              | empty => simp
              | cons a t ih =>
                rw [Multiset.map_cons, Multiset.sum_cons]
                by_cases ha : a = P.1
                · subst ha; rw [Multiset.count_cons_self, Nat.succ_mul]; omega
                · rw [Multiset.count_cons_of_ne (Ne.symm ha)]; omega
            exact hgen (polyNF Fq g)
          have hltN : g.natDegree < N := hgdeg.symm ▸ Finset.mem_range.mp hmN
          nlinarith
        let enc : ↥SmoothLt → Box := fun g P => ⟨(polyNF Fq g.1).count P.1, hcnt_lt g.1 g.2 P⟩
        have henc_prod : ∀ g : ↥SmoothLt, (∏ P : ↥AllI, P.1 ^ (enc g P).1) = g.1 := by
          intro g
          obtain ⟨_, _, hgSm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp g.2).1
          have ⟨hgM, hgC⟩ := (mem_subPolys_iff Fq).mp hgSm
          have hgmon := ((mem_monicPolys_iff Fq).mp hgM).1
          have hprod_mon : (∏ P : ↥AllI, P.1 ^ (enc g P).1).Monic :=
            Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
              (fun P _ => (hAllI_irred P.1 P.2).2.1.pow _)
          rw [monic_eq_iff_polyNF_eq Fq hprod_mon hgmon]
          have hnf_prod : polyNF Fq (∏ P : ↥AllI, P.1 ^ (enc g P).1) =
              ∑ P : ↥AllI, Multiset.replicate (enc g P).1 P.1 := by
            have hgen : ∀ T : Finset ↥AllI, polyNF Fq (∏ P ∈ T, P.1 ^ (enc g P).1) =
                ∑ P ∈ T, Multiset.replicate (enc g P).1 P.1 := by
              intro T; induction T using Finset.induction_on with
              | empty => simp [polyNF]
              | insert P U hPU ih =>
                have hPm := (hAllI_irred P.1 P.2).2.1
                have hPi := (hAllI_irred P.1 P.2).1
                have hUm : (∏ Q ∈ U, Q.1 ^ (enc g Q).1).Monic :=
                  Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                    (fun Q _ => (hAllI_irred Q.1 Q.2).2.1.pow _)
                rw [Finset.prod_insert hPU, Finset.sum_insert hPU,
                  polyNF_mul Fq (hPm.pow _).ne_zero hUm.ne_zero, polyNF_pow Fq hPm.ne_zero,
                  polyNF_irred Fq hPm hPi, Multiset.nsmul_singleton, ih]
            exact hgen Finset.univ
          rw [hnf_prod]; ext Q
          rw [Multiset.count_sum']
          by_cases hQ : Q ∈ AllI
          · rw [Finset.sum_eq_single ⟨Q, hQ⟩]
            · simp [enc]
            · intro P _ hPQ; rw [Multiset.count_replicate, if_neg (fun h => hPQ (Subtype.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun P _ => by rw [Multiset.count_replicate, if_neg (show P.1 ≠ Q from fun h => hQ (h ▸ P.2))]]
            symm; rw [Multiset.count_eq_zero]; intro hQmem
            have ⟨hQirr, hQ1⟩ := mem_monicIrreds_of_mem_polyNF Fq hgmon.ne_zero hQmem
            exact hQ (Finset.mem_biUnion.mpr ⟨Q.natDegree, Finset.mem_Icc.mpr ⟨hQ1, hgC Q hQmem⟩, hQirr⟩)
        have henc_inj : Function.Injective enc := fun g₁ g₂ h =>
          Subtype.ext (by rw [← henc_prod g₁, ← henc_prod g₂, h])
        have henc_deg : ∀ g : ↥SmoothLt,
            ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.1.natDegree)) *
              ∏ P ∈ AllI, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree)) = geomWt (enc g) := by
          intro g
          have hdeg : g.1.natDegree = ∑ P : ↥AllI, (enc g P).1 * P.1.natDegree := by
            conv_lhs => rw [← henc_prod g]
            have hgen : ∀ T : Finset ↥AllI, (∏ P ∈ T, P.1 ^ (enc g P).1).natDegree =
                ∑ P ∈ T, (enc g P).1 * P.1.natDegree := by
              intro T; induction T using Finset.induction_on with
              | empty => simp
              | insert P U hPU ih =>
                have hPm := (hAllI_irred P.1 P.2).2.1
                have hUm : (∏ Q ∈ U, Q.1 ^ (enc g Q).1).Monic :=
                  Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                    (fun Q _ => (hAllI_irred Q.1 Q.2).2.1.pow _)
                rw [Finset.prod_insert hPU, Finset.sum_insert hPU,
                  Polynomial.natDegree_mul (hPm.pow _).ne_zero hUm.ne_zero,
                  Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff, one_pow]; exact one_ne_zero), ih]
            exact hgen Finset.univ
          unfold geomWt
          rw [hdeg, ← Finset.prod_coe_sort AllI, Finset.prod_mul_distrib, mul_comm]
          congr 1
          rw [one_div, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun P _ => by rw [one_div, inv_pow, ← pow_mul, mul_comm]
        -- Put fiberwise sum and embedding together!
        rw [Finset.card_eq_sum_card_fiberwise hmap_sm, Nat.cast_sum, Finset.sum_div]
        calc ∑ g ∈ SmoothLt,
              ((((monicPolys Fq N).filter fun f => (polySmoothPart Fq y f).natDegree < N ∧ Q_g (polySmoothPart Fq y f)).filter
                fun f => polySmoothPart Fq y f = g).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N)
            ≤ ∑ g ∈ SmoothLt,
                (((monicPolys Fq N).filter fun f => polySmoothPart Fq y f = g).card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) := by
              refine Finset.sum_le_sum fun g _ => div_le_div_of_nonneg_right (by
                exact_mod_cast Finset.card_le_card (fun f hf =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1, (Finset.mem_filter.mp hf).2⟩)) hqN_pos.le
          _ ≤ ∑ g ∈ SmoothLt,
                (Real.exp 3 * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ g.natDegree)) *
                  ∏ P ∈ AllI, (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.natDegree))) := Finset.sum_le_sum hfib_g
          _ = Real.exp 3 * ∑ g ∈ SmoothLt.attach, geomWt (enc g) := by
              rw [← Finset.sum_attach SmoothLt, Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => by rw [mul_assoc, henc_deg g]
          _ = Real.exp 3 * ∑ e ∈ SmoothLt.attach.image enc, geomWt e := by
              rw [Finset.sum_image (fun x _ y _ h => henc_inj h)]
          _ ≤ Real.exp 3 * ∑ e ∈ Finset.univ.filter (fun e : Box => Q_g (∏ P : ↥AllI, P.1 ^ (e P).1)), geomWt e := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => ?_) (Real.exp_pos 3).le
              · intro e he; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp he
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [henc_prod g]; exact (Finset.mem_filter.mp g.2).2
              · refine Finset.prod_nonneg fun P _ => mul_nonneg ?_ (by positivity)
                have hP1 := (hAllI_irred P.1 P.2).2.2.1
                have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ P.1.natDegree :=
                  (show (2 : ℝ) ≤ (2 : ℝ) ^ P.1.natDegree by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP1).trans
                    (pow_le_pow_left₀ (by norm_num) hq2 _)
                have : (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ P.1.natDegree) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
                linarith
      -- Bound `Bad2` via Markov on `E_geom[monicDivisors (polySmoothExcess g)] ≤ 6 * exp 15`!
      have hBad2 : (Bad2.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤
          Real.exp 3 * (6 * Real.exp 15) * Real.exp 1 * Real.exp (-c0 * t) := by
        let Q2 : Fq[X] → Prop := fun g =>
          Real.exp (t / 4 - 1) < ((monicDivisors Fq (polySmoothExcess Fq y g)).card : ℝ)
        have hBad2_le := hgeom_dom Q2
        -- Pointwise upper bound on `(monicDivisors (polySmoothExcess (∏ P, P^(e P)))).card` factored by degree `d : ↥(Finset.Icc 1 y)`!
        let degFactor : (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1)) → ℝ := fun d ed =>
          if d.1 = 1 then ∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)
          else if (∑ P : ↥(monicIrreds Fq d.1), (ed P).1) = 1 then 1
          else ∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)
        let restrictD : Box → (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1)) :=
          fun e d P => e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩
        have hdiv_le_prod : ∀ e : Box,
            ((monicDivisors Fq (polySmoothExcess Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))).card : ℝ) ≤
              ∏ d : ↥(Finset.Icc 1 y), degFactor d (restrictD e d) := by
          intro e
          set g := ∏ P : ↥AllI, P.1 ^ (e P).1
          have hgmon : g.Monic := Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
            (fun P _ => (hAllI_irred P.1 P.2).2.1.pow _)
          have hg_nf : ∀ P : ↥AllI, (polyNF Fq g).count P.1 = (e P).1 := by
            intro P
            have hnf_g : polyNF Fq g = ∑ Q : ↥AllI, Multiset.replicate (e Q).1 Q.1 := by
              have hgen : ∀ T : Finset ↥AllI, polyNF Fq (∏ Q ∈ T, Q.1 ^ (e Q).1) =
                  ∑ Q ∈ T, Multiset.replicate (e Q).1 Q.1 := by
                intro T; induction T using Finset.induction_on with
                | empty => simp [polyNF]
                | insert Q U hQU ih =>
                  have hQm := (hAllI_irred Q.1 Q.2).2.1
                  have hQi := (hAllI_irred Q.1 Q.2).1
                  have hUm : (∏ R ∈ U, R.1 ^ (e R).1).Monic :=
                    Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                      (fun R _ => (hAllI_irred R.1 R.2).2.1.pow _)
                  rw [Finset.prod_insert hQU, Finset.sum_insert hQU,
                    polyNF_mul Fq (hQm.pow _).ne_zero hUm.ne_zero, polyNF_pow Fq hQm.ne_zero,
                    polyNF_irred Fq hQm hQi, Multiset.nsmul_singleton, ih]
              exact hgen Finset.univ
            rw [hnf_g, Multiset.count_sum', Finset.sum_eq_single P]
            · simp
            · intro Q _ hQP; rw [Multiset.count_replicate, if_neg (fun h => hQP (Subtype.ext h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hg_sub : (polyNF Fq g).toFinset ⊆ AllI := fun P hP => by
            have hPmem : P ∈ polyNF Fq g := Multiset.mem_toFinset.mp hP
            have hnf_g : polyNF Fq g = ∑ Q : ↥AllI, Multiset.replicate (e Q).1 Q.1 := by
              have hgen : ∀ T : Finset ↥AllI, polyNF Fq (∏ Q ∈ T, Q.1 ^ (e Q).1) =
                  ∑ Q ∈ T, Multiset.replicate (e Q).1 Q.1 := by
                intro T; induction T using Finset.induction_on with
                | empty => simp [polyNF]
                | insert Q U hQU ih =>
                  have hQm := (hAllI_irred Q.1 Q.2).2.1
                  have hQi := (hAllI_irred Q.1 Q.2).1
                  have hUm : (∏ R ∈ U, R.1 ^ (e R).1).Monic :=
                    Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                      (fun R _ => (hAllI_irred R.1 R.2).2.1.pow _)
                  rw [Finset.prod_insert hQU, Finset.sum_insert hQU,
                    polyNF_mul Fq (hQm.pow _).ne_zero hUm.ne_zero, polyNF_pow Fq hQm.ne_zero,
                    polyNF_irred Fq hQm hQi, Multiset.nsmul_singleton, ih]
              exact hgen Finset.univ
            rw [hnf_g, Multiset.mem_sum] at hPmem
            obtain ⟨Q, _, hPQ⟩ := hPmem
            rw [(Multiset.mem_replicate.mp hPQ).2]; exact Q.2
          have hex_mon := polySmoothExcess_monic Fq y hgmon
          have hex_nf : polyNF Fq (polySmoothExcess Fq y g) = polyNF Fq g - (polyOnePerDeg Fq y g).val :=
            polyNF_of_monic_irred_prod Fq fun P hP =>
              have hm := (mem_polyNF_iff Fq hgmon.ne_zero).mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hP)
              ⟨hm.1, hm.2.1⟩
          rw [card_monicDivisors_eq_prod Fq hex_mon, hex_nf, Nat.cast_prod]
          have hsub_all : (polyNF Fq g - (polyOnePerDeg Fq y g).val).toFinset ⊆ AllI := fun P hP =>
            hg_sub (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_toFinset.mp hP)))
          rw [Finset.prod_subset hsub_all fun P _ hnot => by
            have hz : (polyNF Fq g - (polyOnePerDeg Fq y g).val).count P = 0 :=
              Multiset.count_eq_zero.mpr (by simpa using hnot)
            simp [hz]]
          have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 1 y) (monicIrreds Fq) := fun d₁ _ d₂ _ hne => by
            show Disjoint (monicIrreds Fq d₁) (monicIrreds Fq d₂)
            rw [Finset.disjoint_left]; intro P h1 h2
            exact hne (((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp h1).1).2.symm.trans
              ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp h2).1).2)
          rw [Finset.prod_biUnion hdisj, ← Finset.prod_coe_sort (Finset.Icc 1 y)]
          refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun d _ => ?_
          rw [← Finset.prod_coe_sort (monicIrreds Fq d.1)]
          dsimp only [degFactor, restrictD]
          by_cases hd1 : d.1 = 1
          · rw [if_pos hd1]
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun P _ => ?_
            rw [Multiset.count_sub, hg_nf ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩]
            exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) 1
          · rw [if_neg hd1]
            have hd2 : 2 ≤ d.1 := by have := (Finset.mem_Icc.mp d.2).1; omega
            by_cases hsum1 : (∑ P : ↥(monicIrreds Fq d.1), (e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).1) = 1
            · rw [if_pos hsum1]
              -- Unique `P₀` of degree `d.1` appears with multiplicity `1`, so `polyOnePerDeg` picks `P₀`, leaving `count = 0` for all `P`!
              have hexP : ∃ P₀ : ↥(monicIrreds Fq d.1), (e ⟨P₀.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P₀.2⟩⟩).1 = 1 ∧
                  ∀ Q : ↥(monicIrreds Fq d.1), Q ≠ P₀ → (e ⟨Q.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, Q.2⟩⟩).1 = 0 := by
                have hne : ∃ P₀ : ↥(monicIrreds Fq d.1), 1 ≤ (e ⟨P₀.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P₀.2⟩⟩).1 := by
                  by_contra hall; push Not at hall
                  have hz : ∑ P : ↥(monicIrreds Fq d.1), (e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).1 = 0 :=
                    Finset.sum_eq_zero fun P _ => by have := hall P; omega
                  omega
                obtain ⟨P₀, hP₀⟩ := hne
                have hle1 : (e ⟨P₀.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P₀.2⟩⟩).1 ≤ 1 := by
                  have := Finset.single_le_sum (f := fun P : ↥(monicIrreds Fq d.1) => (e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).1)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ P₀)
                  omega
                refine ⟨P₀, by omega, fun Q hQP => ?_⟩
                have hpair : (e ⟨P₀.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P₀.2⟩⟩).1 +
                    (e ⟨Q.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, Q.2⟩⟩).1 ≤ 1 := by
                  conv_rhs => rw [← hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
                  have := Finset.single_le_sum (f := fun P : ↥(monicIrreds Fq d.1) => (e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).1)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hQP, Finset.mem_univ Q⟩)
                  omega
                omega
              obtain ⟨P₀, hP₀1, hQ0⟩ := hexP
              have hdS : d.1 ∈ polyDegSupport Fq y g := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, (Finset.mem_Icc.mp d.2).2⟩, P₀.1, ?_,
                  ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P₀.2).1).2⟩
                exact Multiset.count_pos.mp (by rw [hg_nf ⟨P₀.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P₀.2⟩⟩, hP₀1]; norm_num)
              have hch_eq : (Finset.mem_filter.mp hdS).2.choose = P₀.1 := by
                set Q := (Finset.mem_filter.mp hdS).2.choose
                have hQmem : Q ∈ polyNF Fq g := (Finset.mem_filter.mp hdS).2.choose_spec.1
                have hQdeg : Q.natDegree = d.1 := (Finset.mem_filter.mp hdS).2.choose_spec.2
                have hQirr : Q ∈ monicIrreds Fq d.1 := hQdeg ▸ (mem_monicIrreds_of_mem_polyNF Fq hgmon.ne_zero hQmem).1
                by_contra hne
                have h0 := hQ0 ⟨Q, hQirr⟩ (fun h => hne (congrArg Subtype.val h))
                have hpos := Multiset.count_pos.mpr hQmem
                rw [hg_nf ⟨Q, Finset.mem_biUnion.mpr ⟨d.1, d.2, hQirr⟩⟩] at hpos; dsimp only at h0; omega
              have hP₀_in_rad : P₀.1 ∈ polyOnePerDeg Fq y g := by
                rw [← hch_eq]; exact Finset.mem_image.mpr ⟨⟨d.1, hdS⟩, Finset.mem_attach _ _, rfl⟩
              have hprod1 : ∏ P : ↥(monicIrreds Fq d.1), (((polyNF Fq g - (polyOnePerDeg Fq y g).val).count P.1 + 1 : ℕ) : ℝ) = 1 := by
                refine Finset.prod_eq_one fun P _ => ?_
                rw [Multiset.count_sub, hg_nf ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩]
                by_cases hPP : P = P₀
                · subst hPP; rw [hP₀1, Multiset.count_eq_one_of_mem (polyOnePerDeg Fq y g).nodup hP₀_in_rad]; simp
                · rw [hQ0 P hPP]; simp
              rw [hprod1]
            · rw [if_neg hsum1]
              refine Finset.prod_le_prod (fun _ _ => by positivity) fun P _ => ?_
              rw [Multiset.count_sub, hg_nf ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩]
              exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) 1
        -- Factor `Box ≃ (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1))` and bound the product of degree-`d` expectations by `6 * exp 15`!
        let DegBox := (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1))
        have hrestrict_bij : Function.Bijective restrictD := by
          constructor
          · intro e₁ e₂ heq; funext P
            obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2
            exact congrFun (congrFun heq ⟨d, hd⟩) ⟨P.1, hPd⟩
          · intro f
            have huniq : ∀ P : ↥AllI, ∃ d : ↥(Finset.Icc 1 y), P.1 ∈ monicIrreds Fq d.1 := fun P => by
              obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2; exact ⟨⟨d, hd⟩, hPd⟩
            refine ⟨fun P => f (huniq P).choose ⟨P.1, (huniq P).choose_spec⟩, ?_⟩
            funext d P
            have hch : (huniq ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).choose = d := by
              apply Subtype.ext
              have h1 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp (huniq ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).choose_spec).1).2
              have h2 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P.2).1).2
              exact h1.symm.trans h2
            have hdep : ∀ (d₁ d₂ : ↥(Finset.Icc 1 y)) (h₁ : P.1 ∈ monicIrreds Fq d₁.1) (h₂ : P.1 ∈ monicIrreds Fq d₂.1),
                d₁ = d₂ → f d₁ ⟨P.1, h₁⟩ = f d₂ ⟨P.1, h₂⟩ := by rintro d₁ _ h₁ h₂ rfl; rfl
            exact hdep _ _ _ _ hch
        let eBox : Box ≃ DegBox := Equiv.ofBijective restrictD hrestrict_bij
        let wtD : (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1)) → ℝ := fun d ed =>
          ∏ P : ↥(monicIrreds Fq d.1),
            (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) *
              ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) ^ (ed P).1
        have hgeom_split : ∀ e : Box, geomWt e = ∏ d : ↥(Finset.Icc 1 y), wtD d (eBox e d) := by
          intro e
          unfold geomWt wtD
          rw [← Fintype.prod_sigma (f := fun x : (d : ↥(Finset.Icc 1 y)) × ↥(monicIrreds Fq d.1) => (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ x.1.1)) * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ x.1.1)) ^ (eBox e x.1 x.2).1)]
          symm
          refine Finset.prod_bij (fun x _ => (⟨x.2.1, Finset.mem_biUnion.mpr ⟨x.1.1, x.1.2, x.2.2⟩⟩ : ↥AllI))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · rintro ⟨d₁, P₁⟩ _ ⟨d₂, P₂⟩ _ heq
            have hP : P₁.1 = P₂.1 := congrArg Subtype.val heq
            have hd1 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P₁.2).1).2
            have hd2 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P₂.2).1).2
            have hd : d₁ = d₂ := Subtype.ext (by rw [← hd1, ← hd2, hP])
            subst hd; congr 1; exact Subtype.ext hP
          · intro P _
            obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2
            exact ⟨⟨⟨d, hd⟩, ⟨P.1, hPd⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · rintro ⟨d, P⟩ _
            have hdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P.2).1).2
            dsimp only [eBox]; rw [Equiv.ofBijective_apply]; dsimp only [restrictD]
            rw [hdeg]
        have hmom_le : ∑ e : Box,
            ((monicDivisors Fq (polySmoothExcess Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))).card : ℝ) * geomWt e ≤
            6 * Real.exp 15 := by
          have h1 : ∑ e : Box, ((monicDivisors Fq (polySmoothExcess Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))).card : ℝ) * geomWt e ≤
              ∏ d : ↥(Finset.Icc 1 y), ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed := by
            calc _ ≤ ∑ e : Box, (∏ d : ↥(Finset.Icc 1 y), degFactor d (eBox e d)) * ∏ d : ↥(Finset.Icc 1 y), wtD d (eBox e d) := by
                  refine Finset.sum_le_sum fun e _ => ?_
                  rw [hgeom_split e]
                  exact mul_le_mul_of_nonneg_right (hdiv_le_prod e) (Finset.prod_nonneg fun d _ => Finset.prod_nonneg fun P _ => by
                    have hP1 := (Finset.mem_Icc.mp d.2).1
                    have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
                      (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP1).trans
                        (pow_le_pow_left₀ (by norm_num) hq2 _)
                    have : (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
                    exact mul_nonneg (by linarith) (by positivity))
              _ = ∑ f : DegBox, ∏ d : ↥(Finset.Icc 1 y), (degFactor d (f d) * wtD d (f d)) := by
                  simp_rw [← Finset.prod_mul_distrib]
                  exact Equiv.sum_comp eBox (fun f => ∏ d : ↥(Finset.Icc 1 y), (degFactor d (f d) * wtD d (f d)))
              _ = ∏ d : ↥(Finset.Icc 1 y), ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed :=
                  (Fintype.prod_sum (fun (d : ↥(Finset.Icc 1 y)) ed => degFactor d ed * wtD d ed)).symm
          have hfac : ∀ d : ↥(Finset.Icc 1 y),
              ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed ≤
                if d.1 = 1 then (6 : ℝ) else Real.exp (15 * ((1 : ℝ) / (d.1 : ℝ)) ^ 2) := by
            intro d
            set x : ℝ := (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)
            have hd1_ge := (Finset.mem_Icc.mp d.2).1
            have hx0 : 0 ≤ x := by positivity
            have hqd2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
              (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1_ge).trans
                (pow_le_pow_left₀ (by norm_num) hq2 _)
            have hx_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqd2
            have hfull_eq : ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)),
                  (∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)) * wtD d ed ≤
                (1 - x)⁻¹ ^ (irredCount Fq d.1) := by
              have hrew : ∀ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)),
                  (∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)) * wtD d ed =
                  ∏ P : ↥(monicIrreds Fq d.1), ((1 - x) * (((ed P).1 + 1 : ℕ) : ℝ) * x ^ (ed P).1) := by
                intro ed; unfold wtD; rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun P _ => by dsimp only [x]; ring
              simp_rw [hrew]
              rw [← Fintype.prod_sum (fun (_ : ↥(monicIrreds Fq d.1)) (k : Fin (N + 1)) =>
                (1 - x) * (((k.1 + 1 : ℕ) : ℝ)) * x ^ k.1)]
              have hsingle : (∑ k : Fin (N + 1), (1 - x) * (((k.1 + 1 : ℕ) : ℝ) * x ^ k.1)) ≤ (1 - x)⁻¹ := by
                rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 - x) * (((k + 1 : ℕ) : ℝ) * x ^ k)), ← Finset.mul_sum]
                have h2 := one_sub_sq_sum_succ_pow_le hx0 (by linarith) (N + 1)
                rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - x)]
                linarith [show ((1 - x) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k) * (1 - x) =
                  (1 - x) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k by ring]
              calc ∏ _P : ↥(monicIrreds Fq d.1), ∑ k : Fin (N + 1), (1 - x) * ((k.1 + 1 : ℕ) : ℝ) * x ^ k.1
                  ≤ ∏ _P : ↥(monicIrreds Fq d.1), (1 - x)⁻¹ := by
                    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
                      (fun _ _ => by simpa only [mul_assoc] using hsingle)
                _ = (1 - x)⁻¹ ^ (irredCount Fq d.1) := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]; rfl
            by_cases hd1 : d.1 = 1
            · rw [if_pos hd1]
              have heq1 : ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed =
                  ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)),
                    (∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)) * wtD d ed :=
                Finset.sum_congr rfl fun ed _ => by simp [degFactor, hd1]
              rw [heq1]
              refine hfull_eq.trans ?_
              have hirr1 : irredCount Fq 1 = Fintype.card Fq := by
                have := sum_dvd_irredCount_eq Fq 1 le_rfl; simpa using this
              have hx1 : x = 1 / (Fintype.card Fq : ℝ) := by simp [x, hd1]
              rw [hd1, hirr1, hx1]
              have hq_ge2 := card_Fq_ge_two Fq
              have hinv_eq : (1 - 1 / (Fintype.card Fq : ℝ))⁻¹ = 1 + 1 / ((Fintype.card Fq : ℝ) - 1) := by
                have hne1 : (Fintype.card Fq : ℝ) ≠ 0 := by linarith
                have hne2 : (Fintype.card Fq : ℝ) - 1 ≠ 0 := by linarith
                field_simp; ring
              rw [hinv_eq]
              have hq_m1_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) - 1 := by linarith
              have hbase_nn : (0 : ℝ) ≤ 1 + 1 / ((Fintype.card Fq : ℝ) - 1) := by positivity
              rw [show (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) ^ Fintype.card Fq =
                  (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) ^ (Fintype.card Fq - 1) * (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) by
                rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card Fq)]]
              have hpow_exp : (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) ^ (Fintype.card Fq - 1) ≤ Real.exp 1 := by
                have hbase := Real.add_one_le_exp (1 / ((Fintype.card Fq : ℝ) - 1))
                calc (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) ^ (Fintype.card Fq - 1)
                    ≤ (Real.exp (1 / ((Fintype.card Fq : ℝ) - 1))) ^ (Fintype.card Fq - 1) :=
                      pow_le_pow_left₀ hbase_nn (by linarith) _
                  _ = Real.exp (((Fintype.card Fq - 1 : ℕ) : ℝ) * (1 / ((Fintype.card Fq : ℝ) - 1))) :=
                      (Real.exp_nat_mul _ _).symm
                  _ = Real.exp 1 := by
                      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card Fq), Nat.cast_one, mul_one_div,
                        div_self hq_m1_pos.ne']
              have hfac2 : 1 + 1 / ((Fintype.card Fq : ℝ) - 1) ≤ 2 := by
                have : 1 / ((Fintype.card Fq : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hq_m1_pos.le
                linarith
              calc (1 + 1 / ((Fintype.card Fq : ℝ) - 1)) ^ (Fintype.card Fq - 1) * (1 + 1 / ((Fintype.card Fq : ℝ) - 1))
                  ≤ Real.exp 1 * 2 := mul_le_mul hpow_exp hfac2 hbase_nn (Real.exp_pos 1).le
                _ ≤ 6 := by linarith [Real.exp_one_lt_d9]
            · rw [if_neg hd1]
              have hd2 : 2 ≤ d.1 := by omega
              -- Subtract the `sum = 1` saving!
              let OneSet := (Finset.univ : Finset (↥(monicIrreds Fq d.1) → Fin (N + 1))).filter
                (fun ed => (∑ P : ↥(monicIrreds Fq d.1), (ed P).1) = 1)
              have hdiff : ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed =
                  (∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)),
                    (∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ)) * wtD d ed) -
                  ∑ ed ∈ OneSet, wtD d ed := by
                rw [eq_sub_iff_add_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ed _ => ?_
                dsimp only [degFactor]; rw [if_neg hd1]
                by_cases h1 : (∑ P : ↥(monicIrreds Fq d.1), (ed P).1) = 1
                · rw [if_pos h1, if_pos h1]
                  have hprod2 : ∏ P : ↥(monicIrreds Fq d.1), (((ed P).1 + 1 : ℕ) : ℝ) = 2 := by
                    have hex : ∃ P₀ : ↥(monicIrreds Fq d.1), (ed P₀).1 = 1 ∧ ∀ Q ≠ P₀, (ed Q).1 = 0 := by
                      have hne : ∃ P₀, 1 ≤ (ed P₀).1 := by
                        by_contra h; push Not at h
                        have hz : ∑ P, (ed P).1 = 0 := Finset.sum_eq_zero fun P _ => by have := h P; omega
                        omega
                      obtain ⟨P₀, hP₀⟩ := hne
                      have hle := Finset.single_le_sum (f := fun P => (ed P).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ P₀)
                      refine ⟨P₀, by omega, fun Q hQP => ?_⟩
                      have hpair : (ed P₀).1 + (ed Q).1 ≤ 1 := by
                        conv_rhs => rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
                        have := Finset.single_le_sum (f := fun P => (ed P).1) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hQP, Finset.mem_univ Q⟩)
                        omega
                      omega
                    obtain ⟨P₀, hP₀, hQ0⟩ := hex
                    rw [Finset.prod_eq_single P₀]
                    · rw [hP₀]; norm_num
                    · intro Q _ hQP; rw [hQ0 Q hQP]; norm_num
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hprod2]; ring
                · rw [if_neg h1, if_neg h1, add_zero]
              have hOne_sum : ∑ ed ∈ OneSet, wtD d ed =
                  (irredCount Fq d.1 : ℝ) * x * (1 - x) ^ (irredCount Fq d.1) := by
                have hbij : ∑ ed ∈ OneSet, wtD d ed = ∑ P₀ : ↥(monicIrreds Fq d.1), (x * (1 - x) ^ (irredCount Fq d.1)) := by
                  symm
                  refine Finset.sum_bij (fun P₀ _ Q => if Q = P₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
                  · intro P₀ _
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [Finset.sum_eq_single P₀]
                    · simp
                    · intro Q _ hQP; simp [hQP]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro P₁ _ P₂ _ heq
                    have := congrArg Fin.val (congrFun heq P₁)
                    simp only [↓reduceIte] at this
                    by_contra hne; rw [if_neg hne] at this; dsimp only at this; omega
                  · intro ed hed
                    have h1 := (Finset.mem_filter.mp hed).2
                    have hex : ∃ P₀ : ↥(monicIrreds Fq d.1), (ed P₀).1 = 1 ∧ ∀ Q ≠ P₀, (ed Q).1 = 0 := by
                      have hne : ∃ P₀, 1 ≤ (ed P₀).1 := by
                        by_contra h; push Not at h
                        have hz : ∑ P, (ed P).1 = 0 := Finset.sum_eq_zero fun P _ => by have := h P; omega
                        omega
                      obtain ⟨P₀, hP₀⟩ := hne
                      have hle := Finset.single_le_sum (f := fun P => (ed P).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ P₀)
                      refine ⟨P₀, by omega, fun Q hQP => ?_⟩
                      have hpair : (ed P₀).1 + (ed Q).1 ≤ 1 := by
                        conv_rhs => rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
                        have := Finset.single_le_sum (f := fun P => (ed P).1) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hQP, Finset.mem_univ Q⟩)
                        omega
                      omega
                    obtain ⟨P₀, hP₀, hQ0⟩ := hex
                    refine ⟨P₀, Finset.mem_univ _, ?_⟩
                    funext Q; apply Fin.ext
                    by_cases hQP : Q = P₀
                    · subst hQP; simp [hP₀]
                    · simp [hQP, hQ0 Q hQP]
                  · intro P₀ _
                    unfold wtD
                    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ P₀)]; dsimp only; rw [if_pos rfl]
                    have hrest : ∏ Q ∈ Finset.univ.erase P₀,
                          (1 - x) * x ^ (if Q = P₀ then (⟨1, by omega⟩ : Fin (N + 1)) else ⟨0, by omega⟩).1 =
                        (1 - x) ^ (irredCount Fq d.1 - 1) := by
                      have hcongr : ∀ Q ∈ Finset.univ.erase P₀,
                          (1 - x) * x ^ (if Q = P₀ then (⟨1, by omega⟩ : Fin (N + 1)) else ⟨0, by omega⟩).1 = 1 - x := by
                        intro Q hQ; rw [if_neg (Finset.ne_of_mem_erase hQ)]; simp
                      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
                        Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ, Fintype.card_coe]; rfl
                    change x * (1 - x) ^ irredCount Fq d.1 = _
                    rw [hrest]
                    have hpos_irr : 1 ≤ irredCount Fq d.1 := Finset.card_pos.mpr ⟨P₀.1, P₀.2⟩
                    have hpow1 : (1 - x) * (1 - x) ^ (irredCount Fq d.1 - 1) = (1 - x) ^ (irredCount Fq d.1) := by
                      rw [← pow_succ', Nat.sub_add_cancel hpos_irr]
                    rw [pow_one, show (1 - x) * x * (1 - x) ^ (irredCount Fq d.1 - 1) = x * ((1 - x) * (1 - x) ^ (irredCount Fq d.1 - 1)) by ring, hpow1]
                rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; change (irredCount Fq d.1 : ℝ) * _ = _; ring
              rw [hdiff, hOne_sum]
              have hqd4 : (4 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
                (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le
                  ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd2).trans (pow_le_pow_left₀ (by norm_num) hq2 d.1))
              have hx4 : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hqd4
              have hx_d : x ≤ (1 : ℝ) / (d.1 : ℝ) := by
                refine one_div_le_one_div_of_le (by positivity) ?_
                have h2d : d.1 ≤ 2 ^ d.1 := Nat.lt_two_pow_self.le
                exact (by exact_mod_cast h2d : (d.1 : ℝ) ≤ (2 : ℝ) ^ d.1).trans (pow_le_pow_left₀ (by norm_num) hq2 d.1)
              have hnx : (irredCount Fq d.1 : ℝ) * x ≤ (1 : ℝ) / (d.1 : ℝ) := by
                have h1 : (d.1 : ℝ) * (irredCount Fq d.1 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 := by
                  exact_mod_cast mul_irredCount_le_pow Fq hd1_ge
                dsimp only [x]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              exact (sub_le_sub_right hfull_eq _).trans (degree_d_excess_factor_le hd2 hx0 hx_d hx4 hnx)
          refine h1.trans ?_
          calc ∏ d : ↥(Finset.Icc 1 y), ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), degFactor d ed * wtD d ed
              ≤ ∏ d : ↥(Finset.Icc 1 y), (if d.1 = 1 then (6 : ℝ) else Real.exp (15 * ((1 : ℝ) / (d.1 : ℝ)) ^ 2)) := by
                refine Finset.prod_le_prod (fun d _ => Finset.sum_nonneg fun ed _ => mul_nonneg ?_ ?_) (fun d _ => hfac d)
                · dsimp only [degFactor]; split_ifs <;> positivity
                · refine Finset.prod_nonneg fun P _ => mul_nonneg ?_ (by positivity)
                  have hd1 := (Finset.mem_Icc.mp d.2).1
                  have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
                    (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1).trans
                      (pow_le_pow_left₀ (by norm_num) hq2 _)
                  linarith [one_div_le_one_div_of_le (by norm_num) h2]
            _ = 6 * Real.exp (15 * ∑ d ∈ Finset.Icc 2 y, ((1 : ℝ) / (d : ℝ)) ^ 2) := by
                have h1mem : (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ : ↥(Finset.Icc 1 y)) ∈ Finset.univ := Finset.mem_univ _
                rw [← Finset.mul_prod_erase _ _ h1mem, if_pos rfl]
                congr 1; rw [Finset.mul_sum, Real.exp_sum]
                refine Finset.prod_bij (fun d _ => d.1) ?_ ?_ ?_ ?_
                · intro d hd
                  have hne : d.1 ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Subtype.ext h)
                  exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp d.2).1; omega, (Finset.mem_Icc.mp d.2).2⟩
                · intro a _ b _ h; exact Subtype.ext h
                · intro d hd
                  have ⟨h2, hy⟩ := Finset.mem_Icc.mp hd
                  exact ⟨⟨d, Finset.mem_Icc.mpr ⟨by omega, hy⟩⟩,
                    Finset.mem_erase.mpr ⟨fun h => by have hval : d = 1 := congrArg Subtype.val h; omega, Finset.mem_univ _⟩, rfl⟩
                · intro d hd
                  have hne : d.1 ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Subtype.ext h)
                  rw [if_neg hne]
            _ ≤ 6 * Real.exp 15 :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sum_inv_sq_Icc_le_one_poly y])) (by norm_num)
        -- Markov!
        have hmarkov : ∑ e ∈ Finset.univ.filter (fun e : Box => Q2 (∏ P : ↥AllI, P.1 ^ (e P).1)), geomWt e ≤
            Real.exp (-(t / 4 - 1)) * (6 * Real.exp 15) := by
          have hgw_nn : ∀ e : Box, 0 ≤ geomWt e := fun e => Finset.prod_nonneg fun P _ => mul_nonneg (by
            have hP1 := (hAllI_irred P.1 P.2).2.2.1
            have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ P.1.natDegree :=
              (show (2 : ℝ) ≤ (2 : ℝ) ^ P.1.natDegree by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP1).trans
                (pow_le_pow_left₀ (by norm_num) hq2 _)
            linarith [one_div_le_one_div_of_le (by norm_num) h2]) (by positivity)
          have h1 : Real.exp (t / 4 - 1) *
                ∑ e ∈ Finset.univ.filter (fun e : Box => Q2 (∏ P : ↥AllI, P.1 ^ (e P).1)), geomWt e ≤
              6 * Real.exp 15 := by
            rw [Finset.mul_sum]
            calc _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Box => Q2 (∏ P : ↥AllI, P.1 ^ (e P).1)),
                    ((monicDivisors Fq (polySmoothExcess Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))).card : ℝ) * geomWt e :=
                  Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (Finset.mem_filter.mp he).2.le (hgw_nn e)
              _ ≤ ∑ e : Box, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun e _ _ => mul_nonneg (by positivity) (hgw_nn e))
              _ ≤ 6 * Real.exp 15 := hmom_le
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]; linarith
        calc (Bad2.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N)
            ≤ Real.exp 3 * (Real.exp (-(t / 4 - 1)) * (6 * Real.exp 15)) :=
              hBad2_le.trans (mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos 3).le)
          _ = Real.exp 3 * (6 * Real.exp 15) * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * t) := by
              rw [show -(t / 4 - 1) = 1 + -(1 / 4 : ℝ) * t by ring, Real.exp_add]; ring
          _ ≤ Real.exp 3 * (6 * Real.exp 15) * Real.exp 1 * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ 1 / 4 := le_trans (min_le_right _ _) (by norm_num)
              nlinarith
      -- Bound `Bad3` via marginalization onto `p_d := 1 - (1 - q^(-d))^(I_q(d)) ≤ 1 / d = fgkAtomModel.prob d` + `bernoulliWeight_mono_prob`!
      have hBad3 : (Bad3.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤
          Real.exp 3 * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
        let Q3 : Finset ℕ → Prop := fun S =>
          Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
            (unitIntervalConcentration fgkAtomModel S : ℝ)
        have hBad3_le := hgeom_dom (fun g => Q3 (polyDegSupport Fq y g))
        let U_y := Finset.Icc 2 y
        let p_deg : ℕ → ℝ := fun d => 1 - (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d)) ^ (irredCount Fq d)
        let supOfBox : Box → Finset ℕ := fun e =>
          U_y.filter fun d => ∃ P : ↥AllI, P.1.natDegree = d ∧ 1 ≤ (e P).1
        have hsup_eq : ∀ e : Box, polyDegSupport Fq y (∏ P : ↥AllI, P.1 ^ (e P).1) = supOfBox e := by
          intro e
          have hnf_g : polyNF Fq (∏ P : ↥AllI, P.1 ^ (e P).1) = ∑ Q : ↥AllI, Multiset.replicate (e Q).1 Q.1 := by
            have hgen : ∀ T : Finset ↥AllI, polyNF Fq (∏ Q ∈ T, Q.1 ^ (e Q).1) =
                ∑ Q ∈ T, Multiset.replicate (e Q).1 Q.1 := by
              intro T; induction T using Finset.induction_on with
              | empty => simp [polyNF]
              | insert Q U hQU ih =>
                have hQm := (hAllI_irred Q.1 Q.2).2.1
                have hQi := (hAllI_irred Q.1 Q.2).1
                have hUm : (∏ R ∈ U, R.1 ^ (e R).1).Monic :=
                  Finset.prod_induction _ _ (fun _ _ h1 h2 => h1.mul h2) Polynomial.monic_one
                    (fun R _ => (hAllI_irred R.1 R.2).2.1.pow _)
                rw [Finset.prod_insert hQU, Finset.sum_insert hQU,
                  polyNF_mul Fq (hQm.pow _).ne_zero hUm.ne_zero, polyNF_pow Fq hQm.ne_zero,
                  polyNF_irred Fq hQm hQi, Multiset.nsmul_singleton, ih]
            exact hgen Finset.univ
          ext d; simp only [polyDegSupport, supOfBox, U_y, Finset.mem_filter, hnf_g, Multiset.mem_sum,
            Finset.mem_univ, true_and, Multiset.mem_replicate]
          constructor
          · rintro ⟨hd, P, ⟨Q, hne, rfl⟩, hdeg⟩; exact ⟨hd, Q, hdeg, by omega⟩
          · rintro ⟨hd, Q, hdeg, h1⟩; exact ⟨hd, Q.1, ⟨Q, by omega, rfl⟩, hdeg⟩
        -- Marginalize `∑_{Q3 (supOfBox e)} geomWt e ≤ ∑_{S ⊆ U_y, Q3 S} bernoulliWeight p_deg U_y S`!
        have hmarg : ∑ e ∈ Finset.univ.filter (fun e : Box => Q3 (polyDegSupport Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))), geomWt e ≤
            ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight p_deg U_y S := by
          have hfil_eq : Finset.univ.filter (fun e : Box => Q3 (polyDegSupport Fq y (∏ P : ↥AllI, P.1 ^ (e P).1))) =
              Finset.univ.filter (fun e : Box => Q3 (supOfBox e)) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hsup_eq e]
          rw [hfil_eq, ← Finset.sum_fiberwise_of_maps_to (g := supOfBox) (t := U_y.powerset.filter Q3)
            (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp he).2⟩)]
          refine Finset.sum_le_sum fun S hS => ?_
          -- Factor `Box ≃ DegBox` as in `hBad2`!
          let DegBox := (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1))
          let restrictD : Box → DegBox := fun e d P => e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩
          have hrestrict_bij : Function.Bijective restrictD := by
            constructor
            · intro e₁ e₂ heq; funext P; obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2
              exact congrFun (congrFun heq ⟨d, hd⟩) ⟨P.1, hPd⟩
            · intro f
              have huniq : ∀ P : ↥AllI, ∃ d : ↥(Finset.Icc 1 y), P.1 ∈ monicIrreds Fq d.1 := fun P => by
                obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2; exact ⟨⟨d, hd⟩, hPd⟩
              refine ⟨fun P => f (huniq P).choose ⟨P.1, (huniq P).choose_spec⟩, ?_⟩
              funext d P
              have hch : (huniq ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).choose = d := by
                apply Subtype.ext
                have h1 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp (huniq ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).choose_spec).1).2
                have h2 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P.2).1).2
                exact h1.symm.trans h2
              have hdep : ∀ (d₁ d₂ : ↥(Finset.Icc 1 y)) (h₁ : P.1 ∈ monicIrreds Fq d₁.1) (h₂ : P.1 ∈ monicIrreds Fq d₂.1),
                  d₁ = d₂ → f d₁ ⟨P.1, h₁⟩ = f d₂ ⟨P.1, h₂⟩ := by rintro d₁ _ h₁ h₂ rfl; rfl
              exact hdep _ _ _ _ hch
          let eBox : Box ≃ DegBox := Equiv.ofBijective restrictD hrestrict_bij
          let wtD : (d : ↥(Finset.Icc 1 y)) → (↥(monicIrreds Fq d.1) → Fin (N + 1)) → ℝ := fun d ed =>
            ∏ P : ↥(monicIrreds Fq d.1),
              (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) *
                ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) ^ (ed P).1
          have hgeom_split : ∀ e : Box, geomWt e = ∏ d : ↥(Finset.Icc 1 y), wtD d (eBox e d) := by
            intro e; unfold geomWt wtD
            rw [← Fintype.prod_sigma (f := fun x : (d : ↥(Finset.Icc 1 y)) × ↥(monicIrreds Fq d.1) => (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ x.1.1)) * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ x.1.1)) ^ (eBox e x.1 x.2).1)]
            symm
            refine Finset.prod_bij (fun x _ => (⟨x.2.1, Finset.mem_biUnion.mpr ⟨x.1.1, x.1.2, x.2.2⟩⟩ : ↥AllI))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · rintro ⟨d₁, P₁⟩ _ ⟨d₂, P₂⟩ _ heq
              have hP : P₁.1 = P₂.1 := congrArg Subtype.val heq
              have hd1 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P₁.2).1).2
              have hd2 := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P₂.2).1).2
              have hd : d₁ = d₂ := Subtype.ext (by rw [← hd1, ← hd2, hP])
              subst hd; congr 1; exact Subtype.ext hP
            · intro P _
              obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp P.2
              exact ⟨⟨⟨d, hd⟩, ⟨P.1, hPd⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · rintro ⟨d, P⟩ _
              have hdeg := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P.2).1).2
              dsimp only [eBox]; rw [Equiv.ofBijective_apply]; dsimp only [restrictD]
              rw [hdeg]
          let allowedD : (d : ↥(Finset.Icc 1 y)) → Finset (↥(monicIrreds Fq d.1) → Fin (N + 1)) := fun d =>
            if d.1 = 1 then Finset.univ
            else if d.1 ∈ S then Finset.univ.filter (fun ed => ∃ P, 1 ≤ (ed P).1)
            else {fun _ => ⟨0, Nat.zero_lt_succ N⟩}
          have hsub_pi : ((Finset.univ.filter fun e : Box => Q3 (supOfBox e)).filter fun e => supOfBox e = S).image eBox ⊆
              Fintype.piFinset allowedD := by
            intro f hf
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
            have heS := (Finset.mem_filter.mp he).2
            rw [Fintype.mem_piFinset]; intro d; dsimp only [allowedD]
            by_cases hd1 : d.1 = 1
            · rw [if_pos hd1]; exact Finset.mem_univ _
            · rw [if_neg hd1]
              have hd2 : 2 ≤ d.1 := by have := (Finset.mem_Icc.mp d.2).1; omega
              have hdUy : d.1 ∈ U_y := Finset.mem_Icc.mpr ⟨hd2, (Finset.mem_Icc.mp d.2).2⟩
              by_cases hdS : d.1 ∈ S
              · rw [if_pos hdS]
                have hmem : d.1 ∈ supOfBox e := heS.symm ▸ hdS
                obtain ⟨P, hPdeg, hP1⟩ := (Finset.mem_filter.mp hmem).2
                have hPirr : P.1 ∈ monicIrreds Fq d.1 := by
                  obtain ⟨d', _, hPd'⟩ := Finset.mem_biUnion.mp P.2
                  have hdeg' := ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp hPd').1).2
                  have : d' = d.1 := by omega
                  subst this; exact hPd'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P.1, hPirr⟩, hP1⟩
              · rw [if_neg hdS, Finset.mem_singleton]
                funext P; apply Fin.ext; by_contra hne
                dsimp only [eBox] at hne
                rw [Equiv.ofBijective_apply] at hne
                dsimp only [restrictD] at hne
                exact hdS (heS ▸ Finset.mem_filter.mpr ⟨hdUy, ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩,
                  ((mem_monicPolys_iff Fq).mp (Finset.mem_filter.mp P.2).1).2, show 1 ≤ (e ⟨P.1, Finset.mem_biUnion.mpr ⟨d.1, d.2, P.2⟩⟩).1 by omega⟩)
          have hwt_nn : ∀ (d : ↥(Finset.Icc 1 y)) ed, 0 ≤ wtD d ed := fun d ed =>
            Finset.prod_nonneg fun _ _ => mul_nonneg (by
              have hd1 := (Finset.mem_Icc.mp d.2).1
              have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
                (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1).trans
                  (pow_le_pow_left₀ (by norm_num) hq2 _)
              linarith [one_div_le_one_div_of_le (by norm_num) h2]) (by positivity)
          have hsum_all_le1 : ∀ d : ↥(Finset.Icc 1 y),
              ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), wtD d ed ≤ 1 := by
            intro d
            unfold wtD
            rw [← Fintype.prod_sum (fun (_ : ↥(monicIrreds Fq d.1)) (k : Fin (N + 1)) =>
              (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) ^ k.1)]
            refine Finset.prod_le_one (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by
              have hd1 := (Finset.mem_Icc.mp d.2).1
              have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
                (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1).trans
                  (pow_le_pow_left₀ (by norm_num) hq2 _)
              linarith [one_div_le_one_div_of_le (by norm_num) h2]) (by positivity)) fun _ _ => ?_
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) ^ k), ← Finset.mul_sum]
            set x : ℝ := (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)
            have hd1 := (Finset.mem_Icc.mp d.2).1
            have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d.1 :=
              (show (2 : ℝ) ≤ (2 : ℝ) ^ d.1 by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1).trans
                (pow_le_pow_left₀ (by norm_num) hq2 _)
            have hx1 : x < 1 := lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) h2) (by norm_num)
            rw [geom_sum_eq (ne_of_lt hx1)]
            have hne : x - 1 ≠ 0 := by linarith
            have heq : (1 - x) * ((x ^ (N + 1) - 1) / (x - 1)) = 1 - x ^ (N + 1) := by field_simp; ring
            rw [heq]; linarith [pow_nonneg (show 0 ≤ x by positivity) (N + 1)]
          calc ∑ e ∈ (Finset.univ.filter fun e : Box => Q3 (supOfBox e)).filter (fun e => supOfBox e = S), geomWt e
              = ∑ f ∈ ((Finset.univ.filter fun e : Box => Q3 (supOfBox e)).filter fun e => supOfBox e = S).image eBox,
                  ∏ d : ↥(Finset.Icc 1 y), wtD d (f d) := by
                rw [Finset.sum_image (fun x _ y _ h => eBox.injective h)]
                exact Finset.sum_congr rfl fun e _ => hgeom_split e
            _ ≤ ∑ f ∈ Fintype.piFinset allowedD, ∏ d : ↥(Finset.Icc 1 y), wtD d (f d) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun f _ _ => Finset.prod_nonneg fun d _ => hwt_nn d (f d)
            _ = ∏ d : ↥(Finset.Icc 1 y), ∑ ed ∈ allowedD d, wtD d ed := (Finset.prod_univ_sum allowedD wtD).symm
            _ ≤ bernoulliWeight p_deg U_y S := by
                let d1 : ↥(Finset.Icc 1 y) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
                have h1mem : d1 ∈ (Finset.univ : Finset ↥(Finset.Icc 1 y)) := Finset.mem_univ _
                rw [← Finset.mul_prod_erase _ _ h1mem]
                have h1le : ∑ ed ∈ allowedD d1, wtD d1 ed ≤ 1 := by
                  dsimp only [allowedD]; rw [if_pos rfl]; exact hsum_all_le1 d1
                have hrest : ∏ d ∈ Finset.univ.erase d1, ∑ ed ∈ allowedD d, wtD d ed ≤
                    bernoulliWeight p_deg U_y S := by
                  unfold bernoulliWeight
                  have hbij : ∏ d ∈ Finset.univ.erase d1, ∑ ed ∈ allowedD d, wtD d ed ≤
                      ∏ d ∈ Finset.univ.erase d1,
                        (if d.1 ∈ S then p_deg d.1 else 1 - p_deg d.1) := by
                    refine Finset.prod_le_prod (fun d _ => Finset.sum_nonneg fun ed _ => hwt_nn d ed) fun d hd => ?_
                    have hne1 : d.1 ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Subtype.ext h)
                    dsimp only [allowedD]; rw [if_neg hne1]
                    have hzero_wt : wtD d (fun _ => ⟨0, Nat.zero_lt_succ N⟩) =
                        (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d.1)) ^ (irredCount Fq d.1) := by
                      unfold wtD; simp only [pow_zero, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_coe]; rfl
                    by_cases hdS : d.1 ∈ S
                    · rw [if_pos hdS, if_pos hdS]
                      have hsplit0 : ∑ ed : (↥(monicIrreds Fq d.1) → Fin (N + 1)), wtD d ed =
                          wtD d (fun _ => ⟨0, Nat.zero_lt_succ N⟩) +
                            ∑ ed ∈ Finset.univ.filter (fun ed : ↥(monicIrreds Fq d.1) → Fin (N + 1) => ∃ P, 1 ≤ (ed P).1), wtD d ed := by
                        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => ⟨0, Nat.zero_lt_succ N⟩))]
                        congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                        ext ed; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
                        constructor
                        · intro hne; by_contra hall; push Not at hall
                          apply hne; funext P; apply Fin.ext; have := hall P; dsimp only; omega
                        · rintro ⟨P, hP⟩ heq; have h0 : (ed P).1 = 0 := congrArg Fin.val (congrFun heq P); omega
                      have hle1 := hsum_all_le1 d
                      dsimp only [p_deg]; linarith
                    · rw [if_neg hdS, if_neg hdS, Finset.sum_singleton, hzero_wt]
                      dsimp only [p_deg]; ring_nf; exact le_rfl
                  refine hbij.trans_eq ?_
                  refine Finset.prod_bij (fun d _ => d.1) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro d hd
                    have hne : d.1 ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Subtype.ext h)
                    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp d.2).1; omega, (Finset.mem_Icc.mp d.2).2⟩
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro d hd
                    have ⟨h2, hy⟩ := Finset.mem_Icc.mp hd
                    exact ⟨⟨d, Finset.mem_Icc.mpr ⟨by omega, hy⟩⟩,
                      Finset.mem_erase.mpr ⟨fun h => by have hval : d = 1 := congrArg Subtype.val h; omega, Finset.mem_univ _⟩, rfl⟩
                have hrest_nn : 0 ≤ ∏ d ∈ Finset.univ.erase d1, ∑ ed ∈ allowedD d, wtD d ed :=
                  Finset.prod_nonneg fun d _ => Finset.sum_nonneg fun ed _ => hwt_nn d ed
                calc _ ≤ 1 * bernoulliWeight p_deg U_y S := mul_le_mul h1le hrest hrest_nn (by norm_num)
                  _ = bernoulliWeight p_deg U_y S := one_mul _
        -- Compare `p_deg d ≤ 1 / d = fgkAtomModel.prob d` via `bernoulliWeight_mono_prob`, then apply `model_concentration_exp_tail fgkAtomModel`!
        have hp_le_fgk : ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight p_deg U_y S ≤
            ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight fgkAtomModel.prob U_y S := by
          refine bernoulliWeight_mono_prob ?_ ?_ ?_ ?_
          · intro d hd
            have hd2 := (Finset.mem_Icc.mp hd).1
            have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d :=
              (show (2 : ℝ) ≤ (2 : ℝ) ^ d by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d)).trans
                (pow_le_pow_left₀ (by norm_num) hq2 _)
            have hx0 : 0 ≤ (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d) := by positivity
            have hx1 : (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d) ≤ 1 := (one_div_le_one_div_of_le (by norm_num) h2).trans (by norm_num)
            have hpow_le1 : (1 - (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d)) ^ (irredCount Fq d) ≤ 1 :=
              pow_le_one₀ (by linarith) (by linarith)
            dsimp only [p_deg]; linarith
          · intro d hd
            have hd2 := (Finset.mem_Icc.mp hd).1
            have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d :=
              (show (2 : ℝ) ≤ (2 : ℝ) ^ d by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d)).trans
                (pow_le_pow_left₀ (by norm_num) hq2 _)
            have hx0 : 0 ≤ (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d) := by positivity
            have hx1 : (1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d) ≤ 1 := (one_div_le_one_div_of_le (by norm_num) h2).trans (by norm_num)
            have hbern := one_sub_pow_ge_one_sub_mul hx0 hx1 (irredCount Fq d)
            have hnx : (irredCount Fq d : ℝ) * ((1 : ℝ) / ((Fintype.card Fq : ℝ) ^ d)) ≤ (1 : ℝ) / (d : ℝ) := by
              have h1 : (d : ℝ) * (irredCount Fq d : ℝ) ≤ (Fintype.card Fq : ℝ) ^ d := by
                exact_mod_cast mul_irredCount_le_pow Fq (by omega)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            simp only [p_deg, fgkAtomModel, if_pos hd2]; linarith
          · intro d _; exact (fgkAtomModel.prob_lt_one d).le
          · intro S₁ S₂ hsub hQ1
            have hmono : (unitIntervalConcentration fgkAtomModel S₁ : ℝ) ≤ (unitIntervalConcentration fgkAtomModel S₂ : ℝ) := by
              exact_mod_cast unitIntervalConcentration_mono fgkAtomModel hsub
            exact lt_of_lt_of_le hQ1 hmono
        let U_B := fgkAtomModel.atomSet (Nat.sqrt B + 2)
        have hUy_sub : U_y ⊆ U_B := Icc_two_subset_fgkAtomSet hy_le_N hB_ge
        have hbern_le : ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight fgkAtomModel.prob U_y S ≤
            C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) := by
          rw [← sum_bernoulliWeight_inter fgkAtomModel.prob hUy_sub Q3]
          have hsub_Q : U_B.powerset.filter (fun S => Q3 (S ∩ U_y)) ⊆ U_B.powerset.filter Q3 := by
            intro S hS; have ⟨hSp, hQ⟩ := Finset.mem_filter.mp hS
            refine Finset.mem_filter.mpr ⟨hSp, lt_of_lt_of_le hQ ?_⟩
            exact_mod_cast unitIntervalConcentration_mono fgkAtomModel Finset.inter_subset_left
          calc ∑ S ∈ U_B.powerset.filter (fun S => Q3 (S ∩ U_y)), bernoulliWeight fgkAtomModel.prob U_B S
              ≤ ∑ S ∈ U_B.powerset.filter Q3, bernoulliWeight fgkAtomModel.prob U_B S :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun S _ _ =>
                  bernoulliWeight_nonneg fgkAtomModel.prob_nonneg (fun a => (fgkAtomModel.prob_lt_one a).le) U_B S
            _ ≤ C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) :=
                hconc B hB1 (t / 2 - 1) (by dsimp only [T0] at ht_small; linarith)
        calc (Bad3.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N)
            ≤ Real.exp 3 * (C_Δ * Real.exp (-c_Δ * (t / 2 - 1))) :=
              hBad3_le.trans (mul_le_mul_of_nonneg_left (hmarg.trans (hp_le_fgk.trans hbern_le)) (Real.exp_pos 3).le)
          _ = Real.exp 3 * C_Δ * Real.exp c_Δ * Real.exp (-(c_Δ / 2) * t) := by
              rw [show -c_Δ * (t / 2 - 1) = c_Δ + -(c_Δ / 2) * t by ring, Real.exp_add]; ring
          _ ≤ Real.exp 3 * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ c_Δ / 2 := le_trans (min_le_left _ _) (by linarith [min_le_right (1 / 32 : ℝ) (c_Δ / 4)])
              nlinarith
      -- Combine `Bad1 + Bad2 + Bad3`!
      have hcard_u :
          (((monicPolys Fq N).filter fun f =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)).card : ℝ) ≤
          (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
        have h1 := (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have h1R : (((monicPolys Fq N).filter fun f =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)).card : ℝ) ≤
            (Bad1.card : ℝ) + ((Bad2.card : ℝ) + (Bad3.card : ℝ)) := by exact_mod_cast h1
        linarith
      have hdiv_u :
          (((monicPolys Fq N).filter fun f =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)).card : ℝ) /
            ((Fintype.card Fq : ℝ) ^ N) ≤
          (Bad1.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) +
          (Bad2.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) +
          (Bad3.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) := by
        rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hcard_u hqN_pos.le
      have hC_le : C_raw ≤ C0 := by dsimp only [C0]; linarith [le_max_right (Real.exp (c0 * T0)) C_raw]
      have hsum3 : (Bad1.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) +
          (Bad2.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) +
          (Bad3.card : ℝ) / ((Fintype.card Fq : ℝ) ^ N) ≤ C_raw * Real.exp (-c0 * t) := by
        dsimp only [C_raw]; linarith
      exact hdiv_u.trans (hsum3.trans (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le))

/-- **Tightness of `Δ_q(f) / (1 + log N)^(193/500)`**, uniformly over all finite fields `Fq` and `N ≥ 2`. -/
theorem polyDivisorDelta_tight :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
      (((monicPolys Fq N).filter fun f =>
        K * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (polyDivisorDelta Fq f : ℝ)).card : ℝ) /
        ((Fintype.card Fq : ℝ) ^ N) ≤ ε := by
  obtain ⟨C, hC, c, hc, htail⟩ := polyDivisorDelta_exp_tail
  intro ε hε
  let t : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨Real.exp t, Real.exp_pos t, fun Fq _ _ _ N hN => ?_⟩
  have h1 := htail Fq N hN t (le_max_left _ _)
  have hct : Real.log (C / ε) ≤ c * t := by
    have := (div_le_iff₀ hc).mp (le_max_right (0 : ℝ) (Real.log (C / ε) / c)); linarith
  have h2 : C * Real.exp (-c * t) ≤ ε := by
    calc C * Real.exp (-c * t)
        ≤ C * Real.exp (-Real.log (C / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      _ = C * (C / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
      _ = ε := by field_simp
  exact h1.trans h2

/-- **Small Fractional Moments of `Δ_q(f)`**, uniformly over all finite fields `Fq` and `N ≥ 2`. -/
theorem polyDivisorDelta_small_moments :
    ∃ θ₀ > 0, ∃ C_θ > 0,
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      (∑ f ∈ monicPolys Fq N,
        ((polyDivisorDelta Fq f : ℝ) / (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500)) ^ θ) /
        ((Fintype.card Fq : ℝ) ^ N) ≤ C_θ := by
  obtain ⟨C, hC, c, hc, htail⟩ := polyDivisorDelta_exp_tail
  let θ₀ : ℝ := c / 2
  let C_θ : ℝ := 1 + C * Real.exp θ₀ / (1 - Real.exp (-θ₀))
  have h1e_pos : 0 < 1 - Real.exp (-θ₀) := by
    have : Real.exp (-θ₀) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [θ₀]; linarith)
    linarith
  refine ⟨θ₀, by dsimp only [θ₀]; linarith, C_θ, by dsimp only [C_θ]; positivity, fun Fq _ _ _ N hN θ hθ0 hθ => ?_⟩
  have hne : (monicPolys Fq N).Nonempty := Finset.card_pos.mp (by rw [card_monicPolys]; exact pow_pos (by have := card_Fq_ge_two Fq; omega) N)
  have hcard : ((monicPolys Fq N).card : ℝ) = (Fintype.card Fq : ℝ) ^ N := by rw [card_monicPolys]; simp
  have hL_pos : 0 < (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
    Real.rpow_pos_of_pos (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))]) _
  have h1 := moment_le_of_exp_tail hne hL_pos hC hc hθ0 hθ (fun t ht => by rw [hcard]; exact htail Fq N hN t ht)
  rw [hcard] at h1
  have h2 : 1 + C * Real.exp θ / (1 - Real.exp (-(c / 2))) ≤ C_θ := by
    dsimp only [C_θ, θ₀]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθ) hC.le) h1e_pos.le
    linarith
  exact h1.trans h2

/-- **Log-Expectation Upper Bound for `Δ_q(f)`**, uniformly over all finite fields `Fq` and `N ≥ 2`. -/
theorem polyDivisorDelta_log_expectation :
    ∃ C_log > 0,
      ∀ (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (N : ℕ), 2 ≤ N →
      (∑ f ∈ monicPolys Fq N, Real.log (polyDivisorDelta Fq f : ℝ)) / ((Fintype.card Fq : ℝ) ^ N) ≤
        ((193 : ℝ) / 500) * Real.log (1 + Real.log (N : ℝ)) + C_log := by
  obtain ⟨C, hC, c, hc, htail⟩ := polyDivisorDelta_exp_tail
  let C_log : ℝ := (2 / c) * (1 + C * Real.exp (c / 2) / (1 - Real.exp (-(c / 2))))
  have h1e_pos : 0 < 1 - Real.exp (-(c / 2)) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨C_log, by dsimp only [C_log]; positivity, fun Fq _ _ _ N hN => ?_⟩
  have hne : (monicPolys Fq N).Nonempty := Finset.card_pos.mp (by rw [card_monicPolys]; exact pow_pos (by have := card_Fq_ge_two Fq; omega) N)
  have hcard : ((monicPolys Fq N).card : ℝ) = (Fintype.card Fq : ℝ) ^ N := by rw [card_monicPolys]; simp
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL_pos : 0 < (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := Real.rpow_pos_of_pos (by linarith) _
  have h1 := log_expectation_le_of_exp_tail hne (fun f _ => polyDivisorDelta_pos Fq f) hL_pos hC hc
    (fun t ht => by rw [hcard]; exact htail Fq N hN t ht)
  rw [hcard, Real.log_rpow (by linarith)] at h1
  linarith

end FiniteFieldPolys

end EqualSumsRandomSets
