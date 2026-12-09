import EqualSumsRandomSets.TypicalIntegers
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Uniform Random Permutations: `permCycleDelta` Exponential Tail, Tightness, Moments, and Log-Expectation

Proves all upper-tail, tightness, small-fractional-moment, and log-expectation bounds for
the cycle-length concentration `Δ_cyc(π)` of a uniform random permutation `π ∈ S_N` at
exponent `193 / 500`:
1. Orbit decomposition & deterministic bound `permCycleDelta_le_mul_concentration`.
2. Orbit-of-basepoint bijection `countPerms_orbit_zero` on general finite types.
3. Self-contained 4-line rough bound `p(M, y) ≤ 1 / y` (`permRoughProb_le`), 4-line smooth
   exponential decay `q(N, y) ≤ 4 exp(-N / (2 y))` (`permSmoothProb_le`), and Cauchy's
   exact cycle-count formula (`perm_cycleCount_prob_eq`).
4. Finite-box Poisson domination (`sum_perm_poisson_excess_le`, `sum_perm_poisson_support_le`)
   and transfer from `model_concentration_exp_tail permPoissonAtomModel`.
5. `permCycleDelta_exp_tail`, `permCycleDelta_tight`, `permCycleDelta_small_moments`,
   and `permCycleDelta_log_expectation`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators Classical
open Finset

private lemma preimage_map_subtype_val {α : Type*} {p : α → Prop} (T : Finset {x // p x}) :
    (T.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val Subtype.val_injective.injOn = T := by
  ext y
  rw [Finset.mem_preimage, Finset.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => Subtype.ext h ▸ ha, fun hy => ⟨y, hy, rfl⟩⟩

/-! ## 1. Orbits, Cycle Counts, and `permCycleDelta` -/

/-- The orbit of `x` under a permutation `π` on a finite type `α`. -/
noncomputable def orbitFinset {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => π.SameCycle x y

/-- The set of all orbits (cycles, including fixed points) of `π`. -/
noncomputable def orbitsOf {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (orbitFinset π)

/-- Number of cycles (orbits) of `π` of length `j`. -/
noncomputable def cycleCountOf {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (j : ℕ) : ℕ :=
  ((orbitsOf π).filter fun O => O.card = j).card

/-- Cycle-subset concentration of a permutation `π ∈ S_N`:
maximum over `m ∈ [0, N]` of the number of `π`-invariant subsets `A ⊆ Fin N` of size `m`
(equivalently, maximum number of subsets of cycles of `π` having equal total length). -/
noncomputable def permCycleDelta (N : ℕ) (π : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.range (N + 1)).sup fun m =>
    ((Finset.univ : Finset (Finset (Fin N))).filter
      fun A => (∀ x ∈ A, π x ∈ A) ∧ A.card = m).card

lemma permCycleDelta_pos (N : ℕ) (π : Equiv.Perm (Fin N)) : 1 ≤ permCycleDelta N π := by
  have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
  have hge := Finset.le_sup (f := fun m =>
    ((Finset.univ : Finset (Finset (Fin N))).filter
      fun A => (∀ x ∈ A, π x ∈ A) ∧ A.card = m).card) h0
  have hemp : (∅ : Finset (Fin N)) ∈ (Finset.univ : Finset (Finset (Fin N))).filter
      (fun A => (∀ x ∈ A, π x ∈ A) ∧ A.card = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => False.elim (Finset.notMem_empty x hx), rfl⟩
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨∅, hemp⟩)).trans hge

lemma mem_orbitFinset_self {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : x ∈ orbitFinset π x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩

lemma orbitFinset_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (h : y ∈ orbitFinset π x) :
    orbitFinset π y = orbitFinset π x := by
  have hsc : π.SameCycle x y := (Finset.mem_filter.mp h).2
  ext z; simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hyz => hsc.trans hyz, fun hxz => hsc.symm.trans hxz⟩

lemma orbitFinset_disjoint_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {O₁ O₂ : Finset α}
    (h1 : O₁ ∈ orbitsOf π) (h2 : O₂ ∈ orbitsOf π) (hne : O₁ ≠ O₂) :
    Disjoint O₁ O₂ := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  apply hne
  rw [← orbitFinset_eq_of_mem hz1, orbitFinset_eq_of_mem hz2]

lemma sum_card_orbitsOf {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    ∑ O ∈ orbitsOf π, O.card = Fintype.card α := by
  rw [← Finset.card_biUnion (fun O₁ h1 O₂ h2 hne => orbitFinset_disjoint_of_ne h1 h2 hne)]
  have hun : (orbitsOf π).biUnion (fun O => O) = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨orbitFinset π x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, mem_orbitFinset_self π x⟩
  rw [hun, Finset.card_univ]

lemma orbitFinset_subset_of_invariant {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {A : Finset α} (hinv : ∀ x ∈ A, π x ∈ A)
    {x : α} (hx : x ∈ A) : orbitFinset π x ⊆ A := by
  intro y hy
  have hsc : π.SameCycle x y := (Finset.mem_filter.mp hy).2
  obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π hsc
  have hpow : ∀ m : ℕ, (π ^ m) x ∈ A := by
    intro m; induction m with
    | zero => simpa using hx
    | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv _ ih
  exact hpow k

/-- Deterministic factorization bound for `permCycleDelta N π`:
for any cutoff `y ≥ 2`, letting `S(π) := {j ∈ [2, y] : cycleCountOf π j ≥ 1}`,
`permCycleDelta N π ≤ 2^(c₁ + ∑_{2 ≤ j ≤ y} (c_j - 1) + N / y) * unitIntervalConcentration permPoissonAtomModel S(π)`. -/
lemma permCycleDelta_le_mul_concentration {N y : ℕ} (hy : 2 ≤ y) (π : Equiv.Perm (Fin N)) :
    let S := (Finset.Icc 2 y).filter fun j => 1 ≤ cycleCountOf π j
    permCycleDelta N π ≤
      2 ^ (cycleCountOf π 1 + (∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1)) + N / y) *
        unitIntervalConcentration permPoissonAtomModel S := by
  intro S
  have hex : ∀ j ∈ S, ∃ O ∈ orbitsOf π, O.card = j := by
    intro j hj
    have hpos : 0 < ((orbitsOf π).filter fun O => O.card = j).card := (Finset.mem_filter.mp hj).2
    obtain ⟨O, hO⟩ := Finset.card_pos.mp hpos
    exact ⟨O, (Finset.mem_filter.mp hO).1, (Finset.mem_filter.mp hO).2⟩
  let firstOrb : ↥S → Finset (Fin N) := fun j => (hex j.1 j.2).choose
  have hfirst_mem : ∀ j : ↥S, firstOrb j ∈ orbitsOf π := fun j => (hex j.1 j.2).choose_spec.1
  have hfirst_card : ∀ j : ↥S, (firstOrb j).card = j.1 := fun j => (hex j.1 j.2).choose_spec.2
  let Primary : Finset (Finset (Fin N)) := S.attach.image firstOrb
  let Rem : Finset (Finset (Fin N)) := orbitsOf π \ Primary
  have hPrim_sub : Primary ⊆ orbitsOf π := by
    intro O hO; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hO; exact hfirst_mem j
  have hRem_card : Rem.card ≤ cycleCountOf π 1 + (∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1)) + N / y := by
    let R1 := Rem.filter (fun O => O.card = 1)
    let Rmid := Rem.filter (fun O => 2 ≤ O.card ∧ O.card ≤ y)
    let Rhi := Rem.filter (fun O => y < O.card)
    have hRem_cov : Rem ⊆ R1 ∪ (Rmid ∪ Rhi) := by
      intro O hO
      have hO_orb := (Finset.mem_sdiff.mp hO).1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO_orb
      have hpos : 1 ≤ (orbitFinset π x).card := Finset.card_pos.mpr ⟨x, mem_orbitFinset_self π x⟩
      by_cases h1 : (orbitFinset π x).card = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hO, h1⟩)
      · by_cases h2 : (orbitFinset π x).card ≤ y
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hO, by omega, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hO, by omega⟩))
    have hR1 : R1.card ≤ cycleCountOf π 1 :=
      Finset.card_le_card fun O hO => Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hO).1).1, (Finset.mem_filter.mp hO).2⟩
    have hRmid : Rmid.card ≤ ∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 2 y)
        (fun O hO => Finset.mem_Icc.mpr (Finset.mem_filter.mp hO).2)]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hjS : j ∈ S
      · have hsub : Rmid.filter (fun O => O.card = j) ⊆
            ((orbitsOf π).filter (fun O => O.card = j)).erase (firstOrb ⟨j, hjS⟩) := by
          intro O hO
          have ⟨hORm, hOcard⟩ := Finset.mem_filter.mp hO
          have hORem := (Finset.mem_filter.mp hORm).1
          have ⟨hOorb, hOnotP⟩ := Finset.mem_sdiff.mp hORem
          refine Finset.mem_erase.mpr ⟨fun heq => hOnotP ?_, Finset.mem_filter.mpr ⟨hOorb, hOcard⟩⟩
          rw [heq]; exact Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_attach _ _, rfl⟩
        have hmem_f : firstOrb ⟨j, hjS⟩ ∈ (orbitsOf π).filter (fun O => O.card = j) :=
          Finset.mem_filter.mpr ⟨hfirst_mem ⟨j, hjS⟩, hfirst_card ⟨j, hjS⟩⟩
        calc (Rmid.filter fun O => O.card = j).card
            ≤ (((orbitsOf π).filter fun O => O.card = j).erase (firstOrb ⟨j, hjS⟩)).card :=
              Finset.card_le_card hsub
          _ = cycleCountOf π j - 1 := Finset.card_erase_of_mem hmem_f
      · have h0 : cycleCountOf π j = 0 := by
          by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨hj, by omega⟩)
        have hsub : Rmid.filter (fun O => O.card = j) ⊆ (orbitsOf π).filter (fun O => O.card = j) :=
          fun O hO => Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hO).1).1).1,
             (Finset.mem_filter.mp hO).2⟩
        have := Finset.card_le_card hsub
        change (Rmid.filter fun O => O.card = j).card ≤ cycleCountOf π j at this
        rw [h0] at this ⊢; exact this
    have hRhi : Rhi.card ≤ N / y := by
      have hmul : Rhi.card * y ≤ N := by
        calc Rhi.card * y = ∑ _O ∈ Rhi, y := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ O ∈ Rhi, O.card := Finset.sum_le_sum fun O hO => le_of_lt (Finset.mem_filter.mp hO).2
          _ ≤ ∑ O ∈ orbitsOf π, O.card :=
              Finset.sum_le_sum_of_subset fun O hO => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hO).1).1
          _ = N := by simpa using sum_card_orbitsOf π
      exact (Nat.le_div_iff_mul_le (by omega : 0 < y)).mpr hmul
    have h1 := (Finset.card_le_card hRem_cov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  -- Bound each fixed `m ∈ range (N + 1)` via fibers over `R = W(A) ∩ Rem ⊆ Rem`!
  unfold permCycleDelta
  refine Finset.sup_le fun m _ => ?_
  set Fam := (Finset.univ : Finset (Finset (Fin N))).filter fun A => (∀ x ∈ A, π x ∈ A) ∧ A.card = m
  let Wof : Finset (Fin N) → Finset (Finset (Fin N)) := fun A => (orbitsOf π).filter (· ⊆ A)
  have hA_eq_biU : ∀ A ∈ Fam, A = (Wof A).biUnion (fun O => O) := by
    intro A hA
    have hinv := (Finset.mem_filter.mp hA).2.1
    ext x; simp only [Wof, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨orbitFinset π x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩,
        orbitFinset_subset_of_invariant hinv hx⟩, mem_orbitFinset_self π x⟩
    · rintro ⟨O, ⟨_, hOA⟩, hxO⟩; exact hOA hxO
  have hA_card_sum : ∀ A ∈ Fam, A.card = ∑ O ∈ Wof A, O.card := by
    intro A hA
    conv_lhs => rw [hA_eq_biU A hA]
    rw [Finset.card_biUnion fun O₁ h1 O₂ h2 hne =>
      orbitFinset_disjoint_of_ne (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne]
  let Rof : Finset (Fin N) → Finset (Finset (Fin N)) := fun A => Wof A ∩ Rem
  rw [Finset.card_eq_sum_card_fiberwise (f := Rof) (t := Rem.powerset)
    (fun A _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  calc ∑ R ∈ Rem.powerset, (Fam.filter fun A => Rof A = R).card
      ≤ ∑ _R ∈ Rem.powerset, unitIntervalConcentration permPoissonAtomModel S := by
        refine Finset.sum_le_sum fun R _ => ?_
        set Fib := Fam.filter (fun A => Rof A = R)
        let Bof : Finset (Fin N) → Finset ℕ := fun A => (Wof A ∩ Primary).image Finset.card
        have hPrim_card_inj : Set.InjOn Finset.card (Primary : Set (Finset (Fin N))) := by
          intro O₁ h1 O₂ h2 hce
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
          have heq_j : j₁ = j₂ := Subtype.ext (by rw [← hfirst_card j₁, ← hfirst_card j₂, hce])
          rw [heq_j]
        have hBof_inj : Set.InjOn Bof (Fib : Set (Finset (Fin N))) := by
          intro A₁ hA₁ A₂ hA₂ hBeq
          have ⟨hA1F, hA1R⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)
          have ⟨hA2F, hA2R⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)
          have hPeq : Wof A₁ ∩ Primary = Wof A₂ ∩ Primary := by
            ext O
            constructor
            · intro hO1
              have hOmem : O.card ∈ Bof A₂ := hBeq ▸ Finset.mem_image.mpr ⟨O, hO1, rfl⟩
              obtain ⟨O', hO'2, hcard_eq⟩ := Finset.mem_image.mp hOmem
              have hOeq : O' = O := hPrim_card_inj (Finset.mem_inter.mp hO'2).2 (Finset.mem_inter.mp hO1).2 hcard_eq
              rwa [← hOeq]
            · intro hO2
              have hOmem : O.card ∈ Bof A₁ := hBeq.symm ▸ Finset.mem_image.mpr ⟨O, hO2, rfl⟩
              obtain ⟨O', hO'1, hcard_eq⟩ := Finset.mem_image.mp hOmem
              have hOeq : O' = O := hPrim_card_inj (Finset.mem_inter.mp hO'1).2 (Finset.mem_inter.mp hO2).2 hcard_eq
              rwa [← hOeq]
          have hWeq : Wof A₁ = Wof A₂ := by
            have hW1 : Wof A₁ = (Wof A₁ ∩ Primary) ∪ Rof A₁ := by
              ext O; simp only [Rof, Rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · intro hO
                by_cases hP : O ∈ Primary
                · exact Or.inl ⟨hO, hP⟩
                · exact Or.inr ⟨hO, (Finset.mem_filter.mp hO).1, hP⟩
              · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
            have hW2 : Wof A₂ = (Wof A₂ ∩ Primary) ∪ Rof A₂ := by
              ext O; simp only [Rof, Rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · intro hO
                by_cases hP : O ∈ Primary
                · exact Or.inl ⟨hO, hP⟩
                · exact Or.inr ⟨hO, (Finset.mem_filter.mp hO).1, hP⟩
              · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
            rw [hW1, hW2, hPeq, hA1R, hA2R]
          rw [hA_eq_biU A₁ hA1F, hA_eq_biU A₂ hA2F, hWeq]
        rw [← Finset.card_image_of_injOn hBof_inj]
        unfold unitIntervalConcentration
        refine Finset.le_sup (f := Finset.card) ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro B hB
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
          refine Finset.mem_powerset.mpr fun j hj => ?_
          obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hO).2
          rw [hfirst_card j']; exact j'.2
        · intro B₁ hB₁ B₂ hB₂
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
          have ⟨hA1F, hA1R⟩ := Finset.mem_filter.mp hA₁
          have ⟨hA2F, hA2R⟩ := Finset.mem_filter.mp hA₂
          have hsumB : ∀ A ∈ Fib, (∑ j ∈ Bof A, (j : ℝ)) = (m : ℝ) - ∑ O ∈ R, (O.card : ℝ) := by
            intro A hAFib
            have ⟨hAF, hAR⟩ := Finset.mem_filter.mp hAFib
            have hBsum : ∑ j ∈ Bof A, j = ∑ O ∈ Wof A ∩ Primary, O.card :=
              Finset.sum_image fun O₁ h1 O₂ h2 h => hPrim_card_inj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2 h
            have hWsplit : Wof A = (Wof A ∩ Primary) ∪ R := by
              rw [← hAR]; ext O; simp only [Rof, Rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · intro hO
                by_cases hP : O ∈ Primary
                · exact Or.inl ⟨hO, hP⟩
                · exact Or.inr ⟨hO, (Finset.mem_filter.mp hO).1, hP⟩
              · rintro (⟨hO, _⟩ | ⟨hO, _⟩) <;> exact hO
            have hdisj : Disjoint (Wof A ∩ Primary) R := by
              rw [← hAR, Finset.disjoint_left]
              intro O h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
            have hm_eq : m = (∑ j ∈ Bof A, j) + ∑ O ∈ R, O.card := by
              rw [← (Finset.mem_filter.mp hAF).2.2, hA_card_sum A hAF, hWsplit, Finset.sum_union hdisj, hBsum]
            have hm_eqR : (m : ℝ) = (∑ j ∈ Bof A, (j : ℝ)) + ∑ O ∈ R, (O.card : ℝ) := by
              have := congrArg (Nat.cast (R := ℝ)) hm_eq; simpa [Nat.cast_sum] using this
            linarith
          have h1 := hsumB A₁ hA₁
          have h2 := hsumB A₂ hA₂
          change |(∑ j ∈ Bof A₁, (j : ℝ)) - ∑ j ∈ Bof A₂, (j : ℝ)| ≤ 1
          rw [h1, h2, sub_self, abs_zero]; norm_num
    _ = 2 ^ Rem.card * unitIntervalConcentration permPoissonAtomModel S := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
    _ ≤ 2 ^ (cycleCountOf π 1 + (∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1)) + N / y) *
          unitIntervalConcentration permPoissonAtomModel S :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hRem_card)

/-! ## 2. Orbit-of-Basepoint Bijection, Rough/Smooth Bounds, and Cauchy's Formula -/

/-- Number of permutations of a finite type `α` whose cycle-length multiplicity function
`cycleCountOf π` satisfies predicate `P`. -/
noncomputable def countPermsOn (α : Type*) [Fintype α] [DecidableEq α]
    (P : (ℕ → ℕ) → Prop) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm α)).filter fun π => P (cycleCountOf π)).card

lemma countPermsOn_eq_card_filter (α : Type*) [Fintype α] [DecidableEq α]
    (P : (ℕ → ℕ) → Prop) [DecidablePred (fun π : Equiv.Perm α => P (cycleCountOf π))] :
    countPermsOn α P =
      ((Finset.univ : Finset (Equiv.Perm α)).filter fun π => P (cycleCountOf π)).card := by
  unfold countPermsOn; congr 1; apply Finset.filter_congr_decidable

lemma cycleCountOf_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Equiv.Perm α) :
    cycleCountOf (e.permCongr π) = cycleCountOf π := by
  funext j
  unfold cycleCountOf
  refine Finset.card_bij (fun O _ => O.map e.symm.toEmbedding) ?_ ?_ ?_
  · intro O hO
    have ⟨hOorb, hOcard⟩ := Finset.mem_filter.mp hO
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hOorb
    have hmap_eq : (orbitFinset (e.permCongr π) b).map e.symm.toEmbedding = orbitFinset π (e.symm b) := by
      ext a
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, orbitFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hsc, rfl⟩
        obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) b = e ((π ^ n) (e.symm b)) := by
          intro n; induction n with
          | zero => simp
          | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
        rw [hpow k, Equiv.symm_apply_apply]
      · intro hsc
        refine ⟨e a, ?_, Equiv.symm_apply_apply e a⟩
        obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) b = e ((π ^ n) (e.symm b)) := by
          intro n; induction n with
          | zero => simp
          | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
        rw [hpow k]
    refine Finset.mem_filter.mpr ⟨?_, by rw [Finset.card_map, hOcard]⟩
    rw [hmap_eq]; exact Finset.mem_image.mpr ⟨e.symm b, Finset.mem_univ _, rfl⟩
  · intro O₁ _ O₂ _ heq
    ext b
    have h1 := congrArg (fun T => e.symm b ∈ T) heq
    simpa [Finset.mem_map] using h1
  · intro O hO
    have ⟨hOorb, hOcard⟩ := Finset.mem_filter.mp hO
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hOorb
    refine ⟨orbitFinset (e.permCongr π) (e a), ?_, ?_⟩
    · have hmap : (orbitFinset (e.permCongr π) (e a)).map e.symm.toEmbedding = orbitFinset π a := by
        ext a'
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, orbitFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b', hsc, rfl⟩
          obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          refine ⟨(k : ℤ), ?_⟩
          rw [zpow_natCast]
          have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) (e a) = e ((π ^ n) a) := by
            intro n; induction n with
            | zero => simp
            | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
          rw [hpow k, Equiv.symm_apply_apply]
        · intro hsc
          refine ⟨e a', ?_, Equiv.symm_apply_apply e a'⟩
          obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          refine ⟨(k : ℤ), ?_⟩
          rw [zpow_natCast]
          have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) (e a) = e ((π ^ n) a) := by
            intro n; induction n with
            | zero => simp
            | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
          rw [hpow k]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e a, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [← Finset.card_map e.symm.toEmbedding, hmap, hOcard]
    · ext a'
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, orbitFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hsc, rfl⟩
        obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
        refine ⟨(k : ℤ), ?_⟩; rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) (e a) = e ((π ^ n) a) := by
          intro n; induction n with
          | zero => simp
          | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
        rw [hpow k, Equiv.symm_apply_apply]
      · intro hsc
        refine ⟨e a', ?_, Equiv.symm_apply_apply e a'⟩
        obtain ⟨k, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
        refine ⟨(k : ℤ), ?_⟩; rw [zpow_natCast]
        have hpow : ∀ n : ℕ, ((e.permCongr π) ^ n) (e a) = e ((π ^ n) a) := by
          intro n; induction n with
          | zero => simp
          | succ m ih => simp [pow_succ', ih, Equiv.permCongr_apply]
        rw [hpow k]

lemma countPermsOn_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : (ℕ → ℕ) → Prop) :
    countPermsOn α P = countPermsOn β P := by
  unfold countPermsOn
  refine Finset.card_bij (fun π _ => e.permCongr π) ?_ ?_ ?_
  · intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cycleCountOf_permCongr]; exact (Finset.mem_filter.mp hπ).2⟩
  · intro π₁ _ π₂ _ h; exact e.permCongr.injective h
  · intro σ hσ
    refine ⟨e.symm.permCongr σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp [Equiv.permCongr_apply]⟩
    rw [cycleCountOf_permCongr]; exact (Finset.mem_filter.mp hσ).2

/-- **Orbit-of-basepoint bijection** on `Equiv.Perm (Fin M)` (`M ≥ 1`):
conditioning on the cycle length `k ∈ [1, M]` of `0` yields the exact recurrence
`countPermsOn (Fin M) P = ∑_{k=1}^M ((M-1)! / (M-k)!) * countPermsOn (Fin (M-k)) (fun c => P (update c k (c k + 1)))`. -/
theorem countPerms_orbit_zero {M : ℕ} (hM : 1 ≤ M) (P : (ℕ → ℕ) → Prop) :
    countPermsOn (Fin M) P =
      ∑ k ∈ Finset.Icc 1 M,
        (Nat.factorial (M - 1) / Nat.factorial (M - k)) *
          countPermsOn (Fin (M - k)) (fun c => P (Function.update c k (c k + 1))) := by
  let x0 : Fin M := ⟨0, by omega⟩
  unfold countPermsOn
  have hmem_k : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => P (cycleCountOf π),
      (orbitFinset π x0).card ∈ Finset.Icc 1 M := fun π _ =>
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x0, mem_orbitFinset_self π x0⟩,
      (Finset.card_le_univ _).trans (by simp)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmem_k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
  -- Partition further by the exact ordered `(k-1)`-tuple `seq : Fin (k-1) ↪ {y : Fin M // y ≠ x0}`
  -- of successive iterates `(π x0, π^2 x0, ..., π^(k-1) x0)`!
  let SeqType := Fin (k - 1) ↪ {y : Fin M // y ≠ x0}
  have hSeq_card : Fintype.card SeqType = Nat.factorial (M - 1) / Nat.factorial (M - k) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, Nat.descFactorial_eq_div (by omega)]
    congr 2; omega
  -- Helper: given `seq : SeqType`, define the `k`-element orbit `orbOf seq` and its cycle permutation `cycOf seq`!
  let orbOf : SeqType → Finset (Fin M) := fun seq =>
    insert x0 (Finset.univ.image fun i : Fin (k - 1) => (seq i).1)
  have horb_card : ∀ seq : SeqType, (orbOf seq).card = k := by
    intro seq
    have hx0_not : x0 ∉ Finset.univ.image (fun i : Fin (k - 1) => (seq i).1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi; exact (seq i).2 hi
    rw [Finset.card_insert_of_notMem hx0_not, Finset.card_image_of_injective _ (fun i j h => seq.injective (Subtype.ext h)),
      Finset.card_fin]
    omega
  -- For any `π` with `(orbitFinset π x0).card = k`, the minimal period of `π` at `x0` equals `k`,
  -- so `(π^0 x0, ..., π^(k-1) x0)` are pairwise distinct and exhaust `orbitFinset π x0`!
  have hper_inj : ∀ (π : Equiv.Perm (Fin M)) (a b : ℕ),
      a < Function.minimalPeriod π x0 → b < Function.minimalPeriod π x0 →
      (π ^ a) x0 = (π ^ b) x0 → a = b := by
    intro π a b ha hb heq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha heq.symm (Ne.symm hne) (by omega)
    have hper_ba : Function.IsPeriodicPt (⇑π) (b - a) x0 := by
      change (⇑π)^[b - a] x0 = x0
      rw [← Equiv.Perm.coe_pow]
      apply (π ^ a).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    have hle := hper_ba.minimalPeriod_le (by omega : 0 < b - a)
    omega
  have hper_eq : ∀ π : Equiv.Perm (Fin M), (orbitFinset π x0).card = k →
      Function.minimalPeriod π x0 = k := by
    intro π hkπ
    have hper_ex : x0 ∈ Function.periodicPts (⇑π) := by
      obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (π ^ n) x0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨b - a, by omega, ?_⟩
        change (⇑π)^[b - a] x0 = x0; rw [← Equiv.Perm.coe_pow]
        apply (π ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
      · refine ⟨a - b, by omega, ?_⟩
        change (⇑π)^[a - b] x0 = x0; rw [← Equiv.Perm.coe_pow]
        apply (π ^ b).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, hab.symm]
    have hper_pos : 0 < Function.minimalPeriod π x0 :=
      Function.minimalPeriod_pos_of_mem_periodicPts hper_ex
    have hset : orbitFinset π x0 = (Finset.range (Function.minimalPeriod π x0)).image (fun n => (π ^ n) x0) := by
      ext y; simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hsc
        obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq π hsc
        refine ⟨n % Function.minimalPeriod π x0, Nat.mod_lt _ hper_pos, ?_⟩
        have := Function.iterate_mod_minimalPeriod_eq (f := π) (x := x0) (n := n)
        simp only [Equiv.Perm.coe_pow]
        exact this
      · rintro ⟨n, _, rfl⟩
        exact ⟨(n : ℤ), by rw [zpow_natCast]⟩
    have hinj : Set.InjOn (fun n => (π ^ n) x0) (Finset.range (Function.minimalPeriod π x0) : Set ℕ) := by
      intro a ha b hb heq
      exact hper_inj π a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
        (Finset.mem_range.mp (Finset.mem_coe.mp hb)) heq
    rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range] at hkπ
    exact hkπ
  set Fib := ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => P (cycleCountOf π)).filter
    fun π => (orbitFinset π x0).card = k
  have hFib_card_k : ∀ π : ↥Fib, (orbitFinset π.1 x0).card = k := fun π => (Finset.mem_filter.mp π.2).2
  -- Map each `π ∈ Fib` to its `(k - 1)`-tuple `seqOf π : SeqType`!
  have hseq_mk : ∀ π : Equiv.Perm (Fin M), (orbitFinset π x0).card = k →
      ∀ i : Fin (k - 1), (π ^ (i.1 + 1)) x0 ≠ x0 := by
    intro π hkπ i heq
    have hper := hper_eq π hkπ
    have h0 := hper_inj π (i.1 + 1) 0 (by omega) (by omega) (by rw [pow_zero]; exact heq)
    omega
  let seqOf : (π : Equiv.Perm (Fin M)) → (orbitFinset π x0).card = k → SeqType := fun π hkπ =>
    ⟨fun i => ⟨(π ^ (i.1 + 1)) x0, hseq_mk π hkπ i⟩, fun i j heq => by
      have hper := hper_eq π hkπ
      have hval : (π ^ (i.1 + 1)) x0 = (π ^ (j.1 + 1)) x0 := congrArg Subtype.val heq
      have := hper_inj π (i.1 + 1) (j.1 + 1) (by omega) (by omega) hval
      exact Fin.ext (by omega)⟩
  -- For EVERY `seq : SeqType`, the fiber `{π ∈ Fib : seqOf π = seq}` has cardinality
  -- `countPermsOn (Fin (M - k)) (fun c => P (update c k (c k + 1)))`!
  have hfib_card : ∀ seq : SeqType,
      (Fib.attach.filter fun π => seqOf π.1 (hFib_card_k π) = seq).card =
        countPermsOn (Fin (M - k)) (fun c => P (Function.update c k (c k + 1))) := by
    intro seq
    let Comp := {y : Fin M // y ∉ orbOf seq}
    have hComp_card : Fintype.card Comp = M - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, horb_card seq]
    rw [← countPermsOn_congr (Fintype.equivFinOfCardEq hComp_card)]
    unfold countPermsOn
    -- Define the exact cycle permutation `cyc : Equiv.Perm (Fin M)` on `orbOf seq` (fixing `Comp`)!
    -- Even simpler: map each `π` in the fiber directly to its restriction `π|_Comp : Equiv.Perm Comp`!
    have horb_match : ∀ (π : ↥Fib), seqOf π.1 (hFib_card_k π) = seq →
        orbitFinset π.1 x0 = orbOf seq := by
      intro π hseq
      have hkπ := (Finset.mem_filter.mp π.2).2
      have hper := hper_eq π.1 hkπ
      have hsub : orbOf seq ⊆ orbitFinset π.1 x0 := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | him
        · exact mem_orbitFinset_self π.1 x0
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
          have hi : (seq i).1 = (π.1 ^ (i.1 + 1)) x0 := by rw [← hseq]; rfl
          rw [hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨((i.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [horb_card seq, hkπ])).symm
    have hcomp_inv : ∀ (π : ↥Fib), seqOf π.1 (hFib_card_k π) = seq →
        ∀ y : Fin M, y ∉ orbOf seq → π.1 y ∉ orbOf seq := by
      intro π hseq y hy hmem
      rw [← horb_match π hseq] at hy hmem
      have hsc : π.1.SameCycle x0 (π.1 y) := (Finset.mem_filter.mp hmem).2
      have hscy : π.1.SameCycle (π.1 y) y := ⟨-1, by simp⟩
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.trans hscy⟩)
    have hcomp_inv_symm : ∀ (π : ↥Fib), seqOf π.1 (hFib_card_k π) = seq →
        ∀ y : Fin M, y ∉ orbOf seq → π.1.symm y ∉ orbOf seq := by
      intro π hseq y hy hmem
      rw [← horb_match π hseq] at hy hmem
      have hsc : π.1.SameCycle x0 (π.1.symm y) := (Finset.mem_filter.mp hmem).2
      have hscy : π.1.SameCycle (π.1.symm y) y := ⟨1, by simp⟩
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.trans hscy⟩)
    -- Construct the restriction `res π : Equiv.Perm Comp` and verify bijection!
    let res : (π : ↥Fib) → seqOf π.1 (hFib_card_k π) = seq → Equiv.Perm Comp :=
      fun π hseq =>
        { toFun := fun y => ⟨π.1 y.1, hcomp_inv π hseq y.1 y.2⟩
          invFun := fun y => ⟨π.1.symm y.1, hcomp_inv_symm π hseq y.1 y.2⟩
          left_inv := fun y => Subtype.ext (π.1.symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext (π.1.apply_symm_apply y.1) }
    -- Helper: cycle count of `π` equals `Function.update (cycleCountOf (res π)) k (... + 1)`!
    have hcc_eq : ∀ (π : ↥Fib) (hseq : seqOf π.1 (hFib_card_k π) = seq),
        cycleCountOf π.1 = Function.update (cycleCountOf (res π hseq)) k (cycleCountOf (res π hseq) k + 1) := by
      intro π hseq
      have horb := horb_match π hseq
      have hres_pow : ∀ (n : ℕ) (y : Comp), ((res π hseq ^ n) y).1 = (π.1 ^ n) y.1 := by
        intro n y; induction n with
        | zero => rfl
        | succ m ih => simp [pow_succ', res, ih]
      have hres_orb : ∀ y : Comp, (orbitFinset (res π hseq) y).map ⟨Subtype.val, Subtype.val_injective⟩ =
          orbitFinset π.1 y.1 := by
        intro y; ext z
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, orbitFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hsc, rfl⟩
          obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          exact ⟨(n : ℤ), by rw [zpow_natCast, hres_pow]⟩
        · intro hsc
          obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          have hnot : (π.1 ^ n) y.1 ∉ orbOf seq := by
            rw [← hres_pow n y]; exact ((res π hseq ^ n) y).2
          refine ⟨⟨(π.1 ^ n) y.1, hnot⟩, ⟨(n : ℤ), ?_⟩, rfl⟩
          apply Subtype.ext; rw [zpow_natCast, hres_pow]
      have horbs_split : orbitsOf π.1 =
          insert (orbitFinset π.1 x0) ((orbitsOf (res π hseq)).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
        ext O
        simp only [orbitsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          by_cases ha : a ∈ orbOf seq
          · left; rw [← horb] at ha; exact orbitFinset_eq_of_mem ha
          · right; exact ⟨orbitFinset (res π hseq) ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hres_orb ⟨a, ha⟩⟩
        · rintro (rfl | ⟨O', ⟨y, rfl⟩, rfl⟩)
          · exact ⟨x0, rfl⟩
          · exact ⟨y.1, (hres_orb y).symm⟩
      have hnot_mem : orbitFinset π.1 x0 ∉
          (orbitsOf (res π hseq)).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro hmem
        obtain ⟨O', hO', heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hO'
        rw [hres_orb y] at heq
        have hyx0 : y.1 ∈ orbitFinset π.1 x0 := heq ▸ mem_orbitFinset_self π.1 y.1
        rw [horb] at hyx0
        exact y.2 hyx0
      have hmap_inj : Function.Injective (fun O : Finset Comp => O.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro O₁ O₂ h
        ext y; have := congrArg (fun T => y.1 ∈ T) h
        simpa [Finset.mem_map] using this
      funext j
      unfold cycleCountOf
      rw [horbs_split, Finset.filter_insert]
      have hcard_im : (((orbitsOf (res π hseq)).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)).filter
            fun O => O.card = j).card =
          ((orbitsOf (res π hseq)).filter fun O => O.card = j).card := by
        refine Finset.card_bij (fun O _ => O.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
        · intro O hO
          have ⟨hOim, hOj⟩ := Finset.mem_filter.mp hO
          obtain ⟨O', hO'orb, rfl⟩ := Finset.mem_image.mp hOim
          have hpre : (O'.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val
              Subtype.val_injective.injOn = O' := preimage_map_subtype_val _
          rw [hpre]; exact Finset.mem_filter.mpr ⟨hO'orb, by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hOj]⟩
        · intro O₁ h1 O₂ h2 heq
          obtain ⟨O₁', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
          obtain ⟨O₂', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          have hpre : ∀ T : Finset Comp, (T.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val
              Subtype.val_injective.injOn = T := fun T => preimage_map_subtype_val _
          rw [hpre, hpre] at heq; rw [heq]
        · intro O' hO'
          have ⟨hO'orb, hO'j⟩ := Finset.mem_filter.mp hO'
          refine ⟨O'.map ⟨Subtype.val, Subtype.val_injective⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨O', hO'orb, rfl⟩, by rw [Finset.card_map, hO'j]⟩,
            preimage_map_subtype_val _⟩
      have hkπ := (Finset.mem_filter.mp π.2).2
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos hkπ, Finset.card_insert_of_notMem (fun h => hnot_mem (Finset.mem_filter.mp h).1),
          hcard_im, Function.update_self]
      · rw [if_neg (by omega), hcard_im, Function.update_of_ne hjk]
    -- Also construct the exact inverse: given `σ : Equiv.Perm Comp`, build `π(σ) : Equiv.Perm (Fin M)`!
    -- Helper: index in `Fin k` for `y ∈ orbOf seq`: `0` for `x0`, `i.1 + 1` for `(seq i).1`!
    let orbElem : Fin k → Fin M := fun idx =>
      if h0 : idx.1 = 0 then x0 else (seq ⟨idx.1 - 1, by omega⟩).1
    have horbElem_inj : Function.Injective orbElem := by
      intro a b hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [orbElem, dif_pos ha, dif_neg hb] at hab
        exact False.elim ((seq ⟨b.1 - 1, by omega⟩).2 hab.symm)
      · simp only [orbElem, dif_neg ha, dif_pos hb] at hab
        exact False.elim ((seq ⟨a.1 - 1, by omega⟩).2 hab)
      · simp only [orbElem, dif_neg ha, dif_neg hb] at hab
        have := congrArg Fin.val (seq.injective (Subtype.ext hab))
        dsimp only at this
        exact Fin.ext (by omega)
    have horbElem_mem : ∀ idx : Fin k, orbElem idx ∈ orbOf seq := by
      intro idx; dsimp only [orbElem]; split_ifs with h0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨idx.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
    have horbElem_surj : ∀ y ∈ orbOf seq, ∃ idx : Fin k, orbElem idx = y := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | him
      · exact ⟨⟨0, by omega⟩, by simp [orbElem]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
        refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        simp [orbElem]
    let nextOrb : Fin M → Fin M := fun y =>
      if hy : y ∈ orbOf seq then
        let idx := (horbElem_surj y hy).choose
        orbElem ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      else y
    let prevOrb : Fin M → Fin M := fun y =>
      if hy : y ∈ orbOf seq then
        let idx := (horbElem_surj y hy).choose
        orbElem ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      else y
    have hnext_orbElem : ∀ idx : Fin k, nextOrb (orbElem idx) = orbElem ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro idx
      have hmem := horbElem_mem idx
      dsimp only [nextOrb]; rw [dif_pos hmem]
      have hch : (horbElem_surj (orbElem idx) hmem).choose = idx :=
        horbElem_inj (horbElem_surj (orbElem idx) hmem).choose_spec
      rw [hch]
    have hprev_orbElem : ∀ idx : Fin k, prevOrb (orbElem idx) = orbElem ⟨(idx.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro idx
      have hmem := horbElem_mem idx
      dsimp only [prevOrb]; rw [dif_pos hmem]
      have hch : (horbElem_surj (orbElem idx) hmem).choose = idx :=
        horbElem_inj (horbElem_surj (orbElem idx) hmem).choose_spec
      rw [hch]
    let glue : Equiv.Perm Comp → Equiv.Perm (Fin M) := fun σ =>
      { toFun := fun y => if hy : y ∈ orbOf seq then nextOrb y else (σ ⟨y, hy⟩).1
        invFun := fun y => if hy : y ∈ orbOf seq then prevOrb y else (σ.symm ⟨y, hy⟩).1
        left_inv := fun y => by
          dsimp only; by_cases hy : y ∈ orbOf seq
          · obtain ⟨idx, rfl⟩ := horbElem_surj y hy
            rw [dif_pos hy, hnext_orbElem, dif_pos (horbElem_mem _), hprev_orbElem]
            congr 1; apply Fin.ext
            have hlt := idx.2
            have : ((idx.1 + 1) % k + k - 1) % k = idx.1 := by
              by_cases hlast : idx.1 + 1 = k
              · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · have hm : (idx.1 + 1) % k = idx.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hm, show idx.1 + 1 + k - 1 = idx.1 + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            exact this
          · rw [dif_neg hy, dif_neg (σ ⟨y, hy⟩).2]
            exact congrArg Subtype.val (σ.symm_apply_apply ⟨y, hy⟩)
        right_inv := fun y => by
          dsimp only; by_cases hy : y ∈ orbOf seq
          · obtain ⟨idx, rfl⟩ := horbElem_surj y hy
            rw [dif_pos hy, hprev_orbElem, dif_pos (horbElem_mem _), hnext_orbElem]
            congr 1; apply Fin.ext
            have hlt := idx.2
            have : ((idx.1 + k - 1) % k + 1) % k = idx.1 := by
              by_cases h0 : idx.1 = 0
              · have hm : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
                rw [h0, zero_add, hm, show k - 1 + 1 = k by omega, Nat.mod_self]
              · have hm : (idx.1 - 1) % k = idx.1 - 1 := Nat.mod_eq_of_lt (by omega)
                rw [show idx.1 + k - 1 = (idx.1 - 1) + k by omega, Nat.add_mod_right,
                  hm, show idx.1 - 1 + 1 = idx.1 by omega, Nat.mod_eq_of_lt hlt]
            exact this
          · rw [dif_neg hy, dif_neg (σ.symm ⟨y, hy⟩).2]
            exact congrArg Subtype.val (σ.apply_symm_apply ⟨y, hy⟩) }
    have hglue_pow : ∀ (σ : Equiv.Perm Comp) (n : ℕ),
        ((glue σ) ^ n) x0 = orbElem ⟨n % k, Nat.mod_lt _ (by omega)⟩ := by
      intro σ n
      induction n with
      | zero => simp [orbElem]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp only [glue, Equiv.coe_fn_mk, dif_pos (horbElem_mem _), hnext_orbElem]
        congr 1; apply Fin.ext; simp [Nat.add_mod]
    have hglue_orb : ∀ σ : Equiv.Perm Comp, orbitFinset (glue σ) x0 = orbOf seq := by
      intro σ; ext y
      simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsc
        obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
        rw [hglue_pow]; exact horbElem_mem _
      · intro hy
        obtain ⟨idx, rfl⟩ := horbElem_surj y hy
        refine ⟨(idx.1 : ℤ), ?_⟩
        rw [zpow_natCast, hglue_pow]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt idx.2)
    have hglue_card : ∀ σ : Equiv.Perm Comp, (orbitFinset (glue σ) x0).card = k := fun σ => by
      rw [hglue_orb σ, horb_card seq]
    have hglue_seq : ∀ σ : Equiv.Perm Comp, seqOf (glue σ) (hglue_card σ) = seq := by
      intro σ; apply Function.Embedding.ext; intro i; apply Subtype.ext
      change ((glue σ) ^ (i.1 + 1)) x0 = (seq i).1
      rw [hglue_pow]
      have hmod : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod]; simp [orbElem]
    -- Now perform the bijection `π ↦ res π`!
    refine Finset.card_bij (fun π hπ => res π (Finset.mem_filter.mp hπ).2) ?_ ?_ ?_
    · intro π hπ
      have hseq := (Finset.mem_filter.mp hπ).2
      have hPπ := (Finset.mem_filter.mp (Finset.mem_filter.mp π.2).1).2
      rw [hcc_eq π hseq] at hPπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPπ⟩
    · intro π₁ h₁ π₂ h₂ heq
      have hseq1 := (Finset.mem_filter.mp h₁).2
      have hseq2 := (Finset.mem_filter.mp h₂).2
      apply Subtype.ext; apply Equiv.Perm.ext; intro y
      by_cases hy : y ∈ orbOf seq
      · obtain ⟨idx, rfl⟩ := horbElem_surj y hy
        have hstep : ∀ (π : ↥Fib), seqOf π.1 (hFib_card_k π) = seq →
            π.1 (orbElem idx) = orbElem ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          intro π hseq
          have hkπ := (Finset.mem_filter.mp π.2).2
          have hper := hper_eq π.1 hkπ
          have hpow_orb : ∀ j : Fin k, orbElem j = (π.1 ^ j.1) x0 := by
            intro j; dsimp only [orbElem]; split_ifs with h0
            · rw [h0]; simp
            · have hi : (seq ⟨j.1 - 1, by omega⟩).1 = (π.1 ^ ((j.1 - 1) + 1)) x0 := by rw [← hseq]; rfl
              rw [hi, Nat.sub_add_cancel (by omega)]
          rw [hpow_orb idx, hpow_orb ⟨(idx.1 + 1) % k, Nat.mod_lt _ (by omega)⟩]
          have h1 : π.1 ((π.1 ^ idx.1) x0) = (π.1 ^ (idx.1 + 1)) x0 := by rw [pow_succ', Equiv.Perm.mul_apply]
          rw [h1]
          have h2 := Function.iterate_mod_minimalPeriod_eq (f := π.1) (x := x0) (n := idx.1 + 1)
          rw [hper] at h2
          simpa [Equiv.Perm.coe_pow] using h2.symm
        rw [hstep π₁ hseq1, hstep π₂ hseq2]
      · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨y, hy⟩)
    · intro σ hσ
      have hPσ := (Finset.mem_filter.mp hσ).2
      have hres_glue : ∀ (hmem : glue σ ∈ Fib),
          res ⟨glue σ, hmem⟩ (hglue_seq σ) = σ := fun hmem => by
        apply Equiv.Perm.ext; intro ⟨y, hy⟩; apply Subtype.ext; simp [res, glue, hy]
      have hglue_P : P (cycleCountOf (glue σ)) := by
        -- Prove `cycleCountOf (glue σ) = Function.update (cycleCountOf σ) k (cycleCountOf σ k + 1)` directly!
        have hglue_pow_c : ∀ (n : ℕ) (y : Comp), ((glue σ) ^ n) y.1 = ((σ ^ n) y).1 := by
          intro n y; induction n with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            simp only [glue, Equiv.coe_fn_mk, dif_neg ((σ ^ m) y).2]; rfl
        have hmem_fib_aux : ∀ (π : Equiv.Perm (Fin M)),
            (∀ y : Comp, π y.1 = (σ y).1) → orbitFinset π x0 = orbOf seq →
            cycleCountOf π = Function.update (cycleCountOf σ) k (cycleCountOf σ k + 1) := by
          intro π hπc hπo
          have hπpow : ∀ (n : ℕ) (y : Comp), (π ^ n) y.1 = ((σ ^ n) y).1 := by
            intro n y; induction n with
            | zero => rfl
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, hπc]
          have hσ_orb : ∀ y : Comp, (orbitFinset σ y).map ⟨Subtype.val, Subtype.val_injective⟩ =
              orbitFinset π y.1 := by
            intro y; ext z
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, orbitFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨w, hsc, rfl⟩
              obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
              exact ⟨(n : ℤ), by rw [zpow_natCast, hπpow]⟩
            · intro hsc
              obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
              have hnot : (π ^ n) y.1 ∉ orbOf seq := by rw [hπpow]; exact ((σ ^ n) y).2
              refine ⟨⟨(π ^ n) y.1, hnot⟩, ⟨(n : ℤ), ?_⟩, rfl⟩
              apply Subtype.ext; rw [zpow_natCast, ← hπpow]
          have horbs_sp : orbitsOf π =
              insert (orbitFinset π x0) ((orbitsOf σ).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
            ext O; simp only [orbitsOf, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              by_cases ha : a ∈ orbOf seq
              · left; rw [← hπo] at ha; exact orbitFinset_eq_of_mem ha
              · right; exact ⟨orbitFinset σ ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hσ_orb ⟨a, ha⟩⟩
            · rintro (rfl | ⟨O', ⟨y, rfl⟩, rfl⟩)
              · exact ⟨x0, rfl⟩
              · exact ⟨y.1, (hσ_orb y).symm⟩
          have hnot_m : orbitFinset π x0 ∉ (orbitsOf σ).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩) := by
            intro hm; obtain ⟨O', hO', heq⟩ := Finset.mem_image.mp hm
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hO'
            rw [hσ_orb y] at heq
            have hyx0 : y.1 ∈ orbitFinset π x0 := heq ▸ mem_orbitFinset_self π y.1
            rw [hπo] at hyx0
            exact y.2 hyx0
          funext j; unfold cycleCountOf; rw [horbs_sp, Finset.filter_insert]
          have hcard_i : (((orbitsOf σ).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)).filter
                fun O => O.card = j).card = ((orbitsOf σ).filter fun O => O.card = j).card := by
            refine Finset.card_bij (fun O _ => O.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
            · intro O hO; obtain ⟨O', hO'o, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
              have hpre : (O'.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val
                  Subtype.val_injective.injOn = O' := preimage_map_subtype_val _
              rw [hpre]; exact Finset.mem_filter.mpr ⟨hO'o, by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, (Finset.mem_filter.mp hO).2]⟩
            · intro O₁ h1 O₂ h2 heq
              obtain ⟨O₁', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
              obtain ⟨O₂', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
              have hpre : ∀ T : Finset Comp, (T.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val
                  Subtype.val_injective.injOn = T := fun T => preimage_map_subtype_val _
              rw [hpre, hpre] at heq; rw [heq]
            · intro O' hO'
              refine ⟨O'.map ⟨Subtype.val, Subtype.val_injective⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨O', (Finset.mem_filter.mp hO').1, rfl⟩,
                  by rw [Finset.card_map, (Finset.mem_filter.mp hO').2]⟩, preimage_map_subtype_val _⟩
          have hπk : (orbitFinset π x0).card = k := by rw [hπo, horb_card seq]
          by_cases hjk : j = k
          · subst hjk
            rw [if_pos hπk, Finset.card_insert_of_notMem (fun h => hnot_m (Finset.mem_filter.mp h).1),
              hcard_i, Function.update_self]
          · rw [if_neg (by omega), hcard_i, Function.update_of_ne hjk]
        rw [hmem_fib_aux (glue σ) (fun y => by simp [glue, dif_neg y.2]) (hglue_orb σ)]
        exact hPσ
      have hmem_fib : glue σ ∈ Fib :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hglue_P⟩, hglue_card σ⟩
      exact ⟨⟨glue σ, hmem_fib⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hglue_seq σ⟩, hres_glue hmem_fib⟩
  -- Sum over `seq : SeqType`!
  rw [← Finset.card_attach (s := Fib),
    Finset.card_eq_sum_card_fiberwise (f := fun π : ↥Fib => seqOf π.1 (hFib_card_k π))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, hSeq_card]; rfl

/-- `y`-rough permutation probability: `p(M, y) = ℙ_{S_M}(no cycle of length ≤ y)`. -/
noncomputable def permRoughProb (M y : ℕ) : ℝ :=
  (countPermsOn (Fin M) (fun c => ∀ j, 1 ≤ j → j ≤ y → c j = 0) : ℝ) / ((Nat.factorial M : ℕ) : ℝ)

/-- `y`-smooth permutation probability: `q(N, y) = ℙ_{S_N}(all cycles have length ≤ y)`. -/
noncomputable def permSmoothProb (N y : ℕ) : ℝ :=
  (countPermsOn (Fin N) (fun c => ∀ j, y < j → c j = 0) : ℝ) / ((Nat.factorial N : ℕ) : ℝ)

/-- **Self-Contained 4-Line Rough Bound**: `permRoughProb M y ≤ 1 / y` for all `M ≥ 1, y ≥ 1`. -/
theorem permRoughProb_le {y : ℕ} (hy : 1 ≤ y) :
    ∀ M : ℕ, 1 ≤ M → permRoughProb M y ≤ (1 : ℝ) / (y : ℝ) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    unfold permRoughProb
    rw [countPerms_orbit_zero hM]
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hfacM : ((Nat.factorial M : ℕ) : ℝ) = (M : ℝ) * ((Nat.factorial (M - 1) : ℕ) : ℝ) := by
      have : Nat.factorial M = M * Nat.factorial (M - 1) := by
        cases M with | zero => omega | succ m => simp [Nat.factorial_succ]
      exact_mod_cast this
    have hsum_eq : (∑ k ∈ Finset.Icc 1 M,
        ((Nat.factorial (M - 1) / Nat.factorial (M - k) *
          countPermsOn (Fin (M - k)) (fun c => ∀ j, 1 ≤ j → j ≤ y → Function.update c k (c k + 1) j = 0) : ℕ) : ℝ)) /
        ((Nat.factorial M : ℕ) : ℝ) =
        (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M,
          if y < k then permRoughProb (M - k) y else 0 := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
      by_cases hky : y < k
      · rw [if_pos hky]
        have hpred : (fun c : ℕ → ℕ => ∀ j, 1 ≤ j → j ≤ y → Function.update c k (c k + 1) j = 0) =
            (fun c => ∀ j, 1 ≤ j → j ≤ y → c j = 0) := by
          funext c; exact propext ⟨fun h j hj1 hjy => by
            have := h j hj1 hjy; rwa [Function.update_of_ne (by omega)] at this,
            fun h j hj1 hjy => by rw [Function.update_of_ne (by omega)]; exact h j hj1 hjy⟩
        rw [hpred]
        have hdvd : Nat.factorial (M - k) ∣ Nat.factorial (M - 1) := Nat.factorial_dvd_factorial (by omega)
        have hdivR : ((Nat.factorial (M - 1) / Nat.factorial (M - k) : ℕ) : ℝ) =
            ((Nat.factorial (M - 1) : ℕ) : ℝ) / ((Nat.factorial (M - k) : ℕ) : ℝ) :=
          Nat.cast_div hdvd (by exact_mod_cast (Nat.factorial_pos _).ne')
        rw [Nat.cast_mul, hdivR, hfacM]
        unfold permRoughProb
        have hf1 : ((Nat.factorial (M - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hf2 : ((Nat.factorial (M - k) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        field_simp
      · rw [if_neg hky]
        have h0 : countPermsOn (Fin (M - k))
            (fun c => ∀ j, 1 ≤ j → j ≤ y → Function.update c k (c k + 1) j = 0) = 0 := by
          unfold countPermsOn
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          have hpred : ∀ j, 1 ≤ j → j ≤ y → Function.update (cycleCountOf σ) k (cycleCountOf σ k + 1) j = 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; exact hσ
          have h := hpred k hk1 (by omega)
          rw [Function.update_self] at h; omega
        simp [h0]
    rw [Nat.cast_sum, hsum_eq]
    by_cases hMy : M ≤ y
    · have hzero : ∑ k ∈ Finset.Icc 1 M, (if y < k then permRoughProb (M - k) y else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).2; omega)
      rw [hzero, mul_zero]; positivity
    · push Not at hMy
      have hp0 : permRoughProb 0 y = 1 := by
        unfold permRoughProb countPermsOn
        have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin 0))).filter fun π =>
            ∀ j, 1 ≤ j → j ≤ y → cycleCountOf π j = 0).card = 1 := by
          have : (Finset.univ : Finset (Equiv.Perm (Fin 0))).filter
              (fun π => ∀ j, 1 ≤ j → j ≤ y → cycleCountOf π j = 0) = Finset.univ := by
            ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro j hj1 _; unfold cycleCountOf orbitsOf; simp
          rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
        rw [hcard]; simp
      have hsum_le : ∑ k ∈ Finset.Icc 1 M, (if y < k then permRoughProb (M - k) y else 0) ≤
          (M : ℝ) / (y : ℝ) := by
        have hsplit : ∑ k ∈ Finset.Icc 1 M, (if y < k then permRoughProb (M - k) y else 0) =
            permRoughProb 0 y + ∑ k ∈ Finset.Icc (y + 1) (M - 1), permRoughProb (M - k) y := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 M).filter (fun k => y < k) = insert M (Finset.Icc (y + 1) (M - 1)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hfilt, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self]
        rw [hsplit, hp0]
        have hrest : ∑ k ∈ Finset.Icc (y + 1) (M - 1), permRoughProb (M - k) y ≤
            (((M - 1 - y : ℕ) : ℝ)) * ((1 : ℝ) / (y : ℝ)) := by
          calc ∑ k ∈ Finset.Icc (y + 1) (M - 1), permRoughProb (M - k) y
              ≤ ∑ _k ∈ Finset.Icc (y + 1) (M - 1), ((1 : ℝ) / (y : ℝ)) :=
                Finset.sum_le_sum fun k hk => ih (M - k) (by have := (Finset.mem_Icc.mp hk).1; omega)
                  (by have := (Finset.mem_Icc.mp hk).2; omega)
            _ = ((Finset.Icc (y + 1) (M - 1)).card : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((M - 1 - y : ℕ) : ℝ) * ((1 : ℝ) / (y : ℝ)) := by
                rw [Nat.card_Icc]; congr 2; omega
        have hcast : ((M - 1 - y : ℕ) : ℝ) = (M : ℝ) - 1 - (y : ℝ) := by
          have : y + 1 ≤ M := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hrest
        have hypos : (0 : ℝ) < (y : ℝ) := by positivity
        have halg : 1 + ((M : ℝ) - 1 - (y : ℝ)) * ((1 : ℝ) / (y : ℝ)) = ((M : ℝ) - 1) / (y : ℝ) := by
          field_simp; ring
        have hleM : ((M : ℝ) - 1) / (y : ℝ) ≤ (M : ℝ) / (y : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hypos.le
        linarith
      calc (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (if y < k then permRoughProb (M - k) y else 0)
          ≤ (1 / (M : ℝ)) * ((M : ℝ) / (y : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (1 : ℝ) / (y : ℝ) := by field_simp

/-- **Self-Contained 4-Line Smooth Exponential Decay**:
`permSmoothProb N y ≤ 4 * exp(-N / (2 * y))` for all `N ≥ 0, y ≥ 1`. -/
theorem permSmoothProb_le {y : ℕ} (hy : 1 ≤ y) :
    ∀ N : ℕ, permSmoothProb N y ≤ 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hypos : (0 : ℝ) < (y : ℝ) := by positivity
    by_cases hsmall : N ≤ 2 * y
    · have hle1 : permSmoothProb N y ≤ 1 := by
        unfold permSmoothProb countPermsOn
        rw [div_le_one (by exact_mod_cast Nat.factorial_pos N)]
        have h1 := Finset.card_le_card (Finset.filter_subset (fun π : Equiv.Perm (Fin N) => ∀ j, y < j → cycleCountOf π j = 0) Finset.univ)
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hge1 : 1 ≤ 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) := by
        have harg : (-1 : ℝ) ≤ -(N : ℝ) / (2 * (y : ℝ)) := by
          rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
          exact_mod_cast hsmall
        have he1 : Real.exp (-1) ≥ 1 / 3 := by
          rw [Real.exp_neg, ge_iff_le, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        have := Real.exp_le_exp.mpr harg
        linarith
      exact hle1.trans hge1
    · push Not at hsmall
      have hN1 : 1 ≤ N := by omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      unfold permSmoothProb
      rw [countPerms_orbit_zero hN1]
      have hfacN : ((Nat.factorial N : ℕ) : ℝ) = (N : ℝ) * ((Nat.factorial (N - 1) : ℕ) : ℝ) := by
        have : Nat.factorial N = N * Nat.factorial (N - 1) := by
          cases N with | zero => omega | succ m => simp [Nat.factorial_succ]
        exact_mod_cast this
      have hrec : (∑ k ∈ Finset.Icc 1 N,
          ((Nat.factorial (N - 1) / Nat.factorial (N - k) *
            countPermsOn (Fin (N - k)) (fun c => ∀ j, y < j → Function.update c k (c k + 1) j = 0) : ℕ) : ℝ)) /
          ((Nat.factorial N : ℕ) : ℝ) =
          (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 y, permSmoothProb (N - k) y := by
        rw [Finset.sum_div, Finset.mul_sum]
        have hsplit : Finset.Icc 1 N = Finset.Icc 1 y ∪ Finset.Icc (y + 1) N := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 y) (Finset.Icc (y + 1) N) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ k ∈ Finset.Icc (y + 1) N,
            ((Nat.factorial (N - 1) / Nat.factorial (N - k) *
              countPermsOn (Fin (N - k)) (fun c => ∀ j, y < j → Function.update c k (c k + 1) j = 0) : ℕ) : ℝ) /
            ((Nat.factorial N : ℕ) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hky : y < k := by have := (Finset.mem_Icc.mp hk).1; omega
          have h0 : countPermsOn (Fin (N - k))
              (fun c => ∀ j, y < j → Function.update c k (c k + 1) j = 0) = 0 := by
            unfold countPermsOn; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro σ hσ; have := (Finset.mem_filter.mp hσ).2 k hky; rw [Function.update_self] at this; omega
          simp [h0]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
        have hpred : (fun c : ℕ → ℕ => ∀ j, y < j → Function.update c k (c k + 1) j = 0) =
            (fun c => ∀ j, y < j → c j = 0) := by
          funext c; exact propext ⟨fun h j hj => by have := h j hj; rwa [Function.update_of_ne (by omega)] at this,
            fun h j hj => by rw [Function.update_of_ne (by omega)]; exact h j hj⟩
        rw [hpred]
        have hdvd : Nat.factorial (N - k) ∣ Nat.factorial (N - 1) := Nat.factorial_dvd_factorial (by omega)
        have hdivR : ((Nat.factorial (N - 1) / Nat.factorial (N - k) : ℕ) : ℝ) =
            ((Nat.factorial (N - 1) : ℕ) : ℝ) / ((Nat.factorial (N - k) : ℕ) : ℝ) :=
          Nat.cast_div hdvd (by exact_mod_cast (Nat.factorial_pos _).ne')
        rw [Nat.cast_mul, hdivR, hfacN]
        unfold permSmoothProb
        have hf1 : ((Nat.factorial (N - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hf2 : ((Nat.factorial (N - k) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        field_simp
      rw [Nat.cast_sum, hrec]
      have hterm : ∀ k ∈ Finset.Icc 1 y,
          permSmoothProb (N - k) y ≤ 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * 2 := by
        intro k hk
        have ⟨hk1, hky⟩ := Finset.mem_Icc.mp hk
        have h1 := ih (N - k) (by omega)
        have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast] at h1
        have harg : -((N : ℝ) - (k : ℝ)) / (2 * (y : ℝ)) =
            -(N : ℝ) / (2 * (y : ℝ)) + (k : ℝ) / (2 * (y : ℝ)) := by ring
        rw [harg, Real.exp_add] at h1
        have hexp_le2 : Real.exp ((k : ℝ) / (2 * (y : ℝ))) ≤ 2 := by
          have hk_le : (k : ℝ) / (2 * (y : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (k : ℝ) ≤ (y : ℝ) := by exact_mod_cast hky
            linarith
          have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr hk_le).trans he12
        calc permSmoothProb (N - k) y
            ≤ 4 * (Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * Real.exp ((k : ℝ) / (2 * (y : ℝ)))) := h1
          _ ≤ 4 * (Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le2 (Real.exp_pos _).le) (by norm_num)
          _ = 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * 2 := by ring
      calc (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 y, permSmoothProb (N - k) y
          ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.Icc 1 y, (4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (1 / (N : ℝ)) * ((y : ℝ) * (4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) * 2)) := by
            rw [Finset.sum_const, Nat.card_Icc, show y + 1 - 1 = y by omega, nsmul_eq_mul]
        _ = ((2 * (y : ℝ)) / (N : ℝ)) * (4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ)))) := by ring
        _ ≤ 1 * (4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hNpos]; exact_mod_cast (by omega : 2 * y ≤ N)
        _ = 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) := one_mul _

/-- **Cauchy's Exact Cycle-Type Formula** (proved in 12 lines by induction via `countPerms_orbit_zero`!):
for any cycle-count profile `c : ℕ → ℕ` supported on `Icc 1 y` with `m = ∑ j ∈ Icc 1 y, j * c j`,
`(countPermsOn (Fin m) (· = c)) / m! = ∏ j ∈ Icc 1 y, 1 / (j^(c j) * (c j)!)`. -/
theorem perm_cauchy_formula (y : ℕ) :
    ∀ (m : ℕ) (c : ℕ → ℕ), (∀ j, j ∉ Finset.Icc 1 y → c j = 0) →
      (∑ j ∈ Finset.Icc 1 y, j * c j) = m →
      (countPermsOn (Fin m) (fun c' => c' = c) : ℝ) / ((Nat.factorial m : ℕ) : ℝ) =
        ∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (c j) * ((Nat.factorial (c j) : ℕ) : ℝ)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c hsupp hsum
    by_cases hm0 : m = 0
    · subst hm0
      have hc0 : c = 0 := by
        funext j
        by_cases hj : j ∈ Finset.Icc 1 y
        · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hle : j * c j ≤ 0 := hsum ▸ Finset.single_le_sum (f := fun i => i * c i) (fun _ _ => Nat.zero_le _) hj
          have : c j = 0 := by nlinarith
          exact this
        · exact hsupp j hj
      subst hc0
      have h1 : countPermsOn (Fin 0) (fun c' => c' = 0) = 1 := by
        unfold countPermsOn
        have : (Finset.univ : Finset (Equiv.Perm (Fin 0))).filter (fun π => cycleCountOf π = 0) = Finset.univ := by
          ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          funext j; unfold cycleCountOf orbitsOf; simp
        rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      rw [h1]; simp
    · have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [countPerms_orbit_zero hm1]
      have hfacM : ((Nat.factorial m : ℕ) : ℝ) = (m : ℝ) * ((Nat.factorial (m - 1) : ℕ) : ℝ) := by
        have : Nat.factorial m = m * Nat.factorial (m - 1) := by
          cases m with | zero => omega | succ r => simp [Nat.factorial_succ]
        exact_mod_cast this
      rw [Nat.cast_sum, Finset.sum_div]
      -- Each `k ∈ Icc 1 m` contributes only if `k ∈ Icc 1 y` and `1 ≤ c k`!
      have hterm : ∀ k ∈ Finset.Icc 1 m,
          ((Nat.factorial (m - 1) / Nat.factorial (m - k) *
            countPermsOn (Fin (m - k)) (fun c' => Function.update c' k (c' k + 1) = c) : ℕ) : ℝ) /
          ((Nat.factorial m : ℕ) : ℝ) =
          if k ∈ Finset.Icc 1 y then
            (((k * c k : ℕ) : ℝ) / (m : ℝ)) *
              ∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (c j) * ((Nat.factorial (c j) : ℕ) : ℝ))
          else 0 := by
        intro k hk
        have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        by_cases hck : c k = 0
        · have h0 : countPermsOn (Fin (m - k)) (fun c' => Function.update c' k (c' k + 1) = c) = 0 := by
            unfold countPermsOn; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro σ hσ; have := congrFun (Finset.mem_filter.mp hσ).2 k
            rw [Function.update_self, hck] at this; omega
          simp [h0, hck]
        · have hky : k ∈ Finset.Icc 1 y := by
            by_contra hnot; exact hck (hsupp k hnot)
          rw [if_pos hky]
          let c' : ℕ → ℕ := Function.update c k (c k - 1)
          have hpred : (fun d : ℕ → ℕ => Function.update d k (d k + 1) = c) = (fun d => d = c') := by
            funext d; apply propext; constructor
            · intro h; funext j
              by_cases hjk : j = k
              · subst hjk; have := congrFun h j; rw [Function.update_self] at this
                simp [c', Function.update_self]; omega
              · have := congrFun h j; rw [Function.update_of_ne hjk] at this
                simp [c', Function.update_of_ne hjk, this]
            · intro h; subst h; funext j
              by_cases hjk : j = k
              · subst hjk; simp [c', Function.update_self]; omega
              · simp [c', Function.update_of_ne hjk]
          rw [hpred]
          have hc'_supp : ∀ j, j ∉ Finset.Icc 1 y → c' j = 0 := fun j hj => by
            dsimp only [c']; rw [Function.update_of_ne (show j ≠ k from fun h => hj (h ▸ hky))]; exact hsupp j hj
          have hc'_sum : (∑ j ∈ Finset.Icc 1 y, j * c' j) = m - k := by
            have h1 : (∑ j ∈ Finset.Icc 1 y, j * c' j) + k = ∑ j ∈ Finset.Icc 1 y, j * c j := by
              rw [← Finset.add_sum_erase _ _ hky, ← Finset.add_sum_erase (s := Finset.Icc 1 y) (f := fun j => j * c j) hky]
              have her : ∑ j ∈ (Finset.Icc 1 y).erase k, j * c' j = ∑ j ∈ (Finset.Icc 1 y).erase k, j * c j :=
                Finset.sum_congr rfl fun j hj => by simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [her]; dsimp only [c']; rw [Function.update_self]
              have : k * (c k - 1) + k = k * c k := by
                cases h : c k with | zero => omega | succ r => simp [Nat.mul_succ]
              linarith
            omega
          have hIH := ih (m - k) (by omega) c' hc'_supp hc'_sum
          have hdvd : Nat.factorial (m - k) ∣ Nat.factorial (m - 1) := Nat.factorial_dvd_factorial (by omega)
          have hdivR : ((Nat.factorial (m - 1) / Nat.factorial (m - k) : ℕ) : ℝ) =
              ((Nat.factorial (m - 1) : ℕ) : ℝ) / ((Nat.factorial (m - k) : ℕ) : ℝ) :=
            Nat.cast_div hdvd (by exact_mod_cast (Nat.factorial_pos _).ne')
          have hratio : ((Nat.factorial (m - 1) / Nat.factorial (m - k) *
                countPermsOn (Fin (m - k)) (fun d => d = c') : ℕ) : ℝ) / ((Nat.factorial m : ℕ) : ℝ) =
              (1 / (m : ℝ)) *
                ((countPermsOn (Fin (m - k)) (fun d => d = c') : ℝ) / ((Nat.factorial (m - k) : ℕ) : ℝ)) := by
            rw [Nat.cast_mul, hdivR, hfacM]
            have hf1 : ((Nat.factorial (m - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
            have hf2 : ((Nat.factorial (m - k) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
            field_simp
          rw [hratio, hIH]
          -- Compare the `k`-th factor of `c'` vs `c`: `1 / (k^(c k - 1) (c k - 1)!) = (k * c k) / (k^(c k) (c k)!)`!
          rw [← Finset.mul_prod_erase _ _ hky, ← Finset.mul_prod_erase (s := Finset.Icc 1 y)
            (f := fun j => (1 : ℝ) / ((j : ℝ) ^ (c j) * ((Nat.factorial (c j) : ℕ) : ℝ))) hky]
          have hprod_eq : ∏ j ∈ (Finset.Icc 1 y).erase k, (1 : ℝ) / ((j : ℝ) ^ (c' j) * ((Nat.factorial (c' j) : ℕ) : ℝ)) =
              ∏ j ∈ (Finset.Icc 1 y).erase k, (1 : ℝ) / ((j : ℝ) ^ (c j) * ((Nat.factorial (c j) : ℕ) : ℝ)) :=
            Finset.prod_congr rfl fun j hj => by simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hprod_eq]
          dsimp only [c']; rw [Function.update_self]
          have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hckR : (c k : ℝ) ≠ 0 := by exact_mod_cast hck
          have hfac_ck : ((Nat.factorial (c k) : ℕ) : ℝ) = (c k : ℝ) * ((Nat.factorial (c k - 1) : ℕ) : ℝ) := by
            cases h : c k with | zero => omega | succ r => simp [Nat.factorial_succ]
          have hpow_ck : (k : ℝ) ^ (c k) = (k : ℝ) * (k : ℝ) ^ (c k - 1) := by
            cases h : c k with | zero => omega | succ r => simp [pow_succ']
          have hfac_ne : ((Nat.factorial (c k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hpow_ne : (k : ℝ) ^ (c k - 1) ≠ 0 := pow_ne_zero _ hkR
          rw [hfac_ck, hpow_ck, Nat.cast_mul]
          field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hsum_kc : ∑ k ∈ (Finset.Icc 1 m).filter (· ∈ Finset.Icc 1 y), ((k * c k : ℕ) : ℝ) = (m : ℝ) := by
        have hsub_eq : ∑ k ∈ (Finset.Icc 1 m).filter (· ∈ Finset.Icc 1 y), k * c k = ∑ k ∈ Finset.Icc 1 y, k * c k := by
          refine Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2) fun k hk hnot => ?_
          have hkm : m < k := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩, hk⟩)
          have hle : k * c k ≤ m := hsum ▸ Finset.single_le_sum (f := fun j => j * c j) (fun _ _ => Nat.zero_le _) hk
          have : c k = 0 := by nlinarith
          simp [this]
        rw [← Nat.cast_sum, hsub_eq, hsum]
      rw [← Finset.sum_mul, ← Finset.sum_div, hsum_kc, div_self hm_pos.ne', one_mul]

/-- **Exact Marginal Cycle-Type Law on `[1, y]`**:
for any `c` supported on `Icc 1 y` with `m := ∑ j ∈ Icc 1 y, j * c j ≤ N`,
`ℙ_{S_N}(∀ j ∈ [1, y], cycleCountOf π j = c j) = (∏_{j=1}^y 1 / (j^(c j) (c j)!)) * permRoughProb (N - m) y`. -/
theorem perm_marginal_cycleCount_prob {N y m : ℕ} (c : ℕ → ℕ)
    (hsupp : ∀ j, j ∉ Finset.Icc 1 y → c j = 0)
    (hsum : (∑ j ∈ Finset.Icc 1 y, j * c j) = m) (hmN : m ≤ N) :
    (countPermsOn (Fin N) (fun c' => ∀ j ∈ Finset.Icc 1 y, c' j = c j) : ℝ) / ((Nat.factorial N : ℕ) : ℝ) =
      (∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (c j) * ((Nat.factorial (c j) : ℕ) : ℝ))) *
        permRoughProb (N - m) y := by
  -- Fiber over the `y`-smooth support `A(π) := {x : Fin N | (orbitFinset π x).card ≤ y}` (of exact size `m`)!
  let suppSm : Equiv.Perm (Fin N) → Finset (Fin N) := fun π =>
    Finset.univ.filter fun x => (orbitFinset π x).card ≤ y
  set Good := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
    fun π => ∀ j ∈ Finset.Icc 1 y, cycleCountOf π j = c j
  have hsupp_card : ∀ π ∈ Good, (suppSm π).card = m := by
    intro π hπ
    have hcπ : ∀ j ∈ Finset.Icc 1 y, cycleCountOf π j = c j := by
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hπ; exact hπ
    have hbiu : suppSm π = ((orbitsOf π).filter fun O => O.card ≤ y).biUnion (fun O => O) := by
      ext x; simp only [suppSm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx; exact ⟨orbitFinset π x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hx⟩, mem_orbitFinset_self π x⟩
      · rintro ⟨O, ⟨hOorb, hOy⟩, hxO⟩
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hOorb
        rwa [orbitFinset_eq_of_mem hxO]
    rw [hbiu, Finset.card_biUnion fun O₁ h1 O₂ h2 hne =>
      orbitFinset_disjoint_of_ne (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne]
    have hsum_orbs : ∑ O ∈ (orbitsOf π).filter (fun O => O.card ≤ y), O.card =
        ∑ j ∈ Finset.Icc 1 y, j * cycleCountOf π j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 y) (fun O hO => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, mem_orbitFinset_self π x⟩, (Finset.mem_filter.mp hO).2⟩)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hfil : ((orbitsOf π).filter fun O => O.card ≤ y).filter (fun O => O.card = j) =
          (orbitsOf π).filter (fun O => O.card = j) := by
        ext O; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ (Finset.mem_Icc.mp hj).2⟩, h2⟩⟩
      rw [hfil, Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    simpa [id_eq] using hsum_orbs.trans ((Finset.sum_congr rfl fun j hj => by rw [hcπ j hj]).trans hsum)
  -- For each `m`-element subset `A ⊆ Fin N`, `{π ∈ Good : suppSm π = A}` bijects with
  -- `(Equiv.Perm A with cycleCount = c) × (Equiv.Perm Aᶜ with all cycles > y)`!
  have hfib : ∀ A ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      (Good.filter fun π => suppSm π = A).card =
        countPermsOn (Fin m) (fun c' => c' = c) *
          countPermsOn (Fin (N - m)) (fun c' => ∀ j, 1 ≤ j → j ≤ y → c' j = 0) := by
    intro A hA
    have hAcard : A.card = m := (Finset.mem_powersetCard.mp hA).2
    let TA := {x : Fin N // x ∈ A}
    let TB := {x : Fin N // x ∉ A}
    have hTA : Fintype.card TA = m := by rw [Fintype.card_coe, hAcard]
    have hTB : Fintype.card TB = N - m := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAcard]
    rw [← countPermsOn_congr (Fintype.equivFinOfCardEq hTA),
        ← countPermsOn_congr (Fintype.equivFinOfCardEq hTB)]
    unfold countPermsOn
    rw [← Finset.card_product]
    -- Helper: glue `(σA : Perm TA, σB : Perm TB)` into `π : Perm (Fin N)`!
    let glueAB : Equiv.Perm TA × Equiv.Perm TB → Equiv.Perm (Fin N) := fun ⟨σA, σB⟩ =>
      { toFun := fun x => if hx : x ∈ A then (σA ⟨x, hx⟩).1 else (σB ⟨x, hx⟩).1
        invFun := fun x => if hx : x ∈ A then (σA.symm ⟨x, hx⟩).1 else (σB.symm ⟨x, hx⟩).1
        left_inv := fun x => by
          dsimp only; by_cases hx : x ∈ A
          · rw [dif_pos hx, dif_pos (σA ⟨x, hx⟩).2]; exact congrArg Subtype.val (σA.symm_apply_apply _)
          · rw [dif_neg hx, dif_neg (σB ⟨x, hx⟩).2]; exact congrArg Subtype.val (σB.symm_apply_apply _)
        right_inv := fun x => by
          dsimp only; by_cases hx : x ∈ A
          · rw [dif_pos hx, dif_pos (σA.symm ⟨x, hx⟩).2]; exact congrArg Subtype.val (σA.apply_symm_apply _)
          · rw [dif_neg hx, dif_neg (σB.symm ⟨x, hx⟩).2]; exact congrArg Subtype.val (σB.apply_symm_apply _) }
    have hglue_inj : Function.Injective glueAB := by
      rintro ⟨σA1, σB1⟩ ⟨σA2, σB2⟩ heq
      apply Prod.ext
      · apply Equiv.Perm.ext; intro ⟨x, hx⟩; apply Subtype.ext; have := Equiv.Perm.ext_iff.mp heq x; simp only [glueAB, Equiv.coe_fn_mk, dif_pos hx] at this; exact this
      · apply Equiv.Perm.ext; intro ⟨x, hx⟩; apply Subtype.ext; have := Equiv.Perm.ext_iff.mp heq x; simp only [glueAB, Equiv.coe_fn_mk, dif_neg hx] at this; exact this
    -- Orbit correspondence for `glueAB (σA, σB)`!
    have hglue_orbs : ∀ (σA : Equiv.Perm TA) (σB : Equiv.Perm TB),
        (∀ x : TA, (orbitFinset σA x).map ⟨Subtype.val, Subtype.val_injective⟩ = orbitFinset (glueAB (σA, σB)) x.1) ∧
        (∀ x : TB, (orbitFinset σB x).map ⟨Subtype.val, Subtype.val_injective⟩ = orbitFinset (glueAB (σA, σB)) x.1) ∧
        (∀ j : ℕ, cycleCountOf (glueAB (σA, σB)) j = cycleCountOf σA j + cycleCountOf σB j) := by
      intro σA σB
      have hpowA : ∀ (n : ℕ) (x : TA), ((glueAB (σA, σB)) ^ n) x.1 = ((σA ^ n) x).1 := by
        intro n x; induction n with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; simp [glueAB]
      have hpowB : ∀ (n : ℕ) (x : TB), ((glueAB (σA, σB)) ^ n) x.1 = ((σB ^ n) x).1 := by
        intro n x; induction n with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; simp [glueAB, dif_neg ((σB ^ r) x).2]
      have hA_orb : ∀ x : TA, (orbitFinset σA x).map ⟨Subtype.val, Subtype.val_injective⟩ = orbitFinset (glueAB (σA, σB)) x.1 := by
        intro x; ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hsc, rfl⟩; obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          exact ⟨(n : ℤ), by rw [zpow_natCast, hpowA]⟩
        · intro hsc; obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          have hzA : ((glueAB (σA, σB)) ^ n) x.1 ∈ A := by rw [hpowA]; exact ((σA ^ n) x).2
          exact ⟨⟨_, hzA⟩, ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, ← hpowA])⟩, rfl⟩
      have hB_orb : ∀ x : TB, (orbitFinset σB x).map ⟨Subtype.val, Subtype.val_injective⟩ = orbitFinset (glueAB (σA, σB)) x.1 := by
        intro x; ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hsc, rfl⟩; obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          exact ⟨(n : ℤ), by rw [zpow_natCast, hpowB]⟩
        · intro hsc; obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ hsc
          have hzB : ((glueAB (σA, σB)) ^ n) x.1 ∉ A := by rw [hpowB]; exact ((σB ^ n) x).2
          exact ⟨⟨_, hzB⟩, ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, ← hpowB])⟩, rfl⟩
      refine ⟨hA_orb, hB_orb, fun j => ?_⟩
      let iA := (orbitsOf σA).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)
      let iB := (orbitsOf σB).image (fun O => O.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hun : orbitsOf (glueAB (σA, σB)) = iA ∪ iB := by
        ext O; simp only [iA, iB, orbitsOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩
          by_cases hx : x ∈ A
          · left; exact ⟨orbitFinset σA ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hA_orb ⟨x, hx⟩⟩
          · right; exact ⟨orbitFinset σB ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hB_orb ⟨x, hx⟩⟩
        · rintro (⟨O', ⟨x, rfl⟩, rfl⟩ | ⟨O', ⟨x, rfl⟩, rfl⟩)
          · exact ⟨x.1, (hA_orb x).symm⟩
          · exact ⟨x.1, (hB_orb x).symm⟩
      have hdisj : Disjoint iA iB := by
        rw [Finset.disjoint_left]; intro O h1 h2
        obtain ⟨O₁, hO₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨O₂, hO₂, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO₁
        have hxmem : x.1 ∈ O₂.map ⟨Subtype.val, Subtype.val_injective⟩ :=
          heq ▸ Finset.mem_map.mpr ⟨x, mem_orbitFinset_self σA x, rfl⟩
        obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hxmem
        simp only [Function.Embedding.coeFn_mk] at hyx; exact y.2 (hyx.symm ▸ x.2)
      unfold cycleCountOf; rw [hun, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      · refine Finset.card_bij (fun O _ => O.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
        · intro O hO; obtain ⟨O', hO'o, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
          have hpre : (O'.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val Subtype.val_injective.injOn = O' := preimage_map_subtype_val _
          rw [hpre]; exact Finset.mem_filter.mpr ⟨hO'o, by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, (Finset.mem_filter.mp hO).2]⟩
        · intro O₁ h1 O₂ h2 heq
          obtain ⟨O₁', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
          obtain ⟨O₂', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          have hpre : ∀ T : Finset TA, (T.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val Subtype.val_injective.injOn = T := fun T => preimage_map_subtype_val _
          rw [hpre, hpre] at heq; rw [heq]
        · intro O' hO'
          exact ⟨O'.map ⟨Subtype.val, Subtype.val_injective⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨O', (Finset.mem_filter.mp hO').1, rfl⟩,
              by rw [Finset.card_map, (Finset.mem_filter.mp hO').2]⟩, preimage_map_subtype_val _⟩
      · refine Finset.card_bij (fun O _ => O.preimage Subtype.val Subtype.val_injective.injOn) ?_ ?_ ?_
        · intro O hO; obtain ⟨O', hO'o, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
          have hpre : (O'.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val Subtype.val_injective.injOn = O' := preimage_map_subtype_val _
          rw [hpre]; exact Finset.mem_filter.mpr ⟨hO'o, by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, (Finset.mem_filter.mp hO).2]⟩
        · intro O₁ h1 O₂ h2 heq
          obtain ⟨O₁', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
          obtain ⟨O₂', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          have hpre : ∀ T : Finset TB, (T.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val Subtype.val_injective.injOn = T := fun T => preimage_map_subtype_val _
          rw [hpre, hpre] at heq; rw [heq]
        · intro O' hO'
          exact ⟨O'.map ⟨Subtype.val, Subtype.val_injective⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨O', (Finset.mem_filter.mp hO').1, rfl⟩,
              by rw [Finset.card_map, (Finset.mem_filter.mp hO').2]⟩, preimage_map_subtype_val _⟩
    symm
    refine Finset.card_bij (fun p _ => glueAB p) ?_ (fun _ _ _ _ h => hglue_inj h) ?_
    · rintro ⟨σA, σB⟩ hp
      have ⟨hA', hB'⟩ := Finset.mem_product.mp hp
      have hcA : cycleCountOf σA = c := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA'; exact hA'
      have hcB : ∀ j, 1 ≤ j → j ≤ y → cycleCountOf σB j = 0 := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB'; exact hB'
      obtain ⟨hAo, hBo, hcc⟩ := hglue_orbs σA σB
      refine Finset.mem_filter.mpr ⟨by simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]; intro j hj; rw [hcc j, hcA, hcB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2, add_zero], ?_⟩
      · ext x; simp only [suppSm, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ A
        · rw [iff_true_right hx, ← hAo ⟨x, hx⟩, Finset.card_map]
          by_contra hgt; push Not at hgt
          have hpos : 0 < cycleCountOf σA (orbitFinset σA ⟨x, hx⟩).card :=
            Finset.card_pos.mpr ⟨orbitFinset σA ⟨x, hx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
          rw [hcA, hsupp _ (fun h => by have := (Finset.mem_Icc.mp h).2; omega)] at hpos; omega
        · rw [iff_false_right hx, ← hBo ⟨x, hx⟩, Finset.card_map]
          intro hle
          have hpos : 0 < cycleCountOf σB (orbitFinset σB ⟨x, hx⟩).card :=
            Finset.card_pos.mpr ⟨orbitFinset σB ⟨x, hx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
          have hc1 : 1 ≤ (orbitFinset σB ⟨x, hx⟩).card := Finset.card_pos.mpr ⟨⟨x, hx⟩, mem_orbitFinset_self _ _⟩
          rw [hcB _ hc1 hle] at hpos; omega
    · intro π hπ
      have ⟨hπG, hπA⟩ := Finset.mem_filter.mp hπ
      have hπc : ∀ j ∈ Finset.Icc 1 y, cycleCountOf π j = c j := by simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hπG; exact hπG
      have hAinv : ∀ x : Fin N, x ∈ A ↔ π x ∈ A := by
        intro x; rw [← hπA]; simp only [suppSm, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : orbitFinset π (π x) = orbitFinset π x :=
          orbitFinset_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by simp⟩⟩)
        rw [heq]
      have hAsymm : ∀ x : Fin N, x ∈ A ↔ π.symm x ∈ A := fun x => by
        have := hAinv (π.symm x); simpa using this.symm
      let σA : Equiv.Perm TA :=
        { toFun := fun x => ⟨π x.1, (hAinv x.1).mp x.2⟩
          invFun := fun x => ⟨π.symm x.1, (hAsymm x.1).mp x.2⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (π.apply_symm_apply x.1) }
      let σB : Equiv.Perm TB :=
        { toFun := fun x => ⟨π x.1, fun h => x.2 ((hAinv x.1).mpr h)⟩
          invFun := fun x => ⟨π.symm x.1, fun h => x.2 ((hAsymm x.1).mpr h)⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (π.apply_symm_apply x.1) }
      have hglue_eq : glueAB (σA, σB) = π := by
        ext x; by_cases hx : x ∈ A <;> simp [glueAB, σA, σB]
      obtain ⟨hAo, hBo, hcc⟩ := hglue_orbs σA σB
      rw [hglue_eq] at hAo hBo hcc
      have hcB0 : ∀ j, 1 ≤ j → j ≤ y → cycleCountOf σB j = 0 := by
        intro j _ hjy
        unfold cycleCountOf; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro O hO
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
        have hle : (orbitFinset π x.1).card ≤ y := by
          rw [← hBo x, Finset.card_map, (Finset.mem_filter.mp hO).2]; exact hjy
        have hmemSm : x.1 ∈ suppSm π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        rw [hπA] at hmemSm; exact x.2 hmemSm
      have hcA_eq : cycleCountOf σA = c := by
        funext j
        by_cases hj : j ∈ Finset.Icc 1 y
        · have h1 := hcc j; rw [hcB0 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2, add_zero] at h1
          rw [← h1, hπc j hj]
        · rw [hsupp j hj]
          unfold cycleCountOf; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro O hO; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
          have hxA : x.1 ∈ suppSm π := hπA.symm ▸ x.2
          have hle : (orbitFinset σA x).card ≤ y := by
            have := (Finset.mem_filter.mp hxA).2; rwa [← hAo x, Finset.card_map] at this
          have h1 : 1 ≤ (orbitFinset σA x).card := Finset.card_pos.mpr ⟨x, mem_orbitFinset_self _ _⟩
          rw [(Finset.mem_filter.mp hO).2] at hle h1
          exact hj (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      exact ⟨(σA, σB), Finset.mem_product.mpr ⟨by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcA_eq,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcB0⟩, hglue_eq⟩
  -- Sum over all `m`-element subsets `A ⊆ Fin N` (`Nat.choose N m` of them)!
  have htot : countPermsOn (Fin N) (fun c' => ∀ j ∈ Finset.Icc 1 y, c' j = c j) =
      Nat.choose N m *
        (countPermsOn (Fin m) (fun c' => c' = c) *
          countPermsOn (Fin (N - m)) (fun c' => ∀ j, 1 ≤ j → j ≤ y → c' j = 0)) := by
    have hG : countPermsOn (Fin N) (fun c' => ∀ j ∈ Finset.Icc 1 y, c' j = c j) = Good.card := by unfold countPermsOn; congr 1
    rw [hG]
    rw [Finset.card_eq_sum_card_fiberwise (f := suppSm) (t := Finset.powersetCard m Finset.univ)
      (fun π hπ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsupp_card π hπ⟩)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [htot, Nat.cast_mul, Nat.cast_mul]
  have hchoose : ((Nat.choose N m : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) * ((Nat.factorial (N - m) : ℕ) : ℝ) =
      ((Nat.factorial N : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN
  rw [← perm_cauchy_formula y m c hsupp hsum]
  unfold permRoughProb
  have hfm : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hfnm : ((Nat.factorial (N - m) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (N - m)).ne'
  have hfN : ((Nat.factorial N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hch : ((Nat.choose N m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmN).ne'
  rw [← hchoose]; field_simp

/-! ## 3. Finite-Box Poisson Domination & Main Permutation Theorems -/

private lemma exp_sub_one_le_of_sum_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ k / ((Nat.factorial k : ℕ) : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx N

private lemma cosh_le_exp_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (2 * x ^ 2) := by
  have h1 : Real.exp x ≤ (1 - x)⁻¹ := by
    have := inv_anti₀ (by linarith : 0 < 1 - x) (show 1 - x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)])
    rwa [← Real.exp_neg, neg_neg] at this
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    have := inv_anti₀ (by linarith : 0 < 1 + x) (show 1 + x ≤ Real.exp x by linarith [Real.add_one_le_exp x])
    rwa [← Real.exp_neg] at this
  have havg : ((1 - x)⁻¹ + (1 + x)⁻¹) / 2 = 1 / (1 - x ^ 2) := by
    have hne1 : 1 - x ≠ 0 := by linarith
    have hne2 : 1 + x ≠ 0 := by linarith
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  have hle : 1 / (1 - x ^ 2) ≤ 1 + 2 * x ^ 2 := by
    rw [div_le_iff₀ (by nlinarith : 0 < 1 - x ^ 2)]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x ^ 2 by nlinarith)]
  have hexp := Real.add_one_le_exp (2 * x ^ 2)
  linarith

private lemma sum_inv_sq_Icc_le_one (y : ℕ) :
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

/-- Helper: `1 / y ≤ exp 1 * ∏ j ∈ Icc 1 y, exp(-1/j)` for all `y ≥ 1`. -/
private lemma inv_le_exp_one_mul_prod_exp {y : ℕ} (hy : 1 ≤ y) :
    (1 : ℝ) / (y : ℝ) ≤ Real.exp 1 * ∏ j ∈ Finset.Icc 1 y, Real.exp (-(1 : ℝ) / (j : ℝ)) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  have hharm := sum_inv_Icc_le_log_add_one hy
  have hsum_neg : ∑ j ∈ Finset.Icc 1 y, (-(1 : ℝ) / (j : ℝ)) = -∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_neg]
  have hypos : (0 : ℝ) < (y : ℝ) := by positivity
  calc (1 : ℝ) / (y : ℝ) = Real.exp (-Real.log (y : ℝ)) := by rw [Real.exp_neg, Real.exp_log hypos, one_div]
    _ ≤ Real.exp (1 + -∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Helper: `Icc 2 y ⊆ permPoissonAtomModel.atomSet (Nat.sqrt B + 2)` whenever `log N ≤ B` and `y ≤ N`. -/
private lemma Icc_two_subset_permAtomSet {N y B : ℕ} (hyN : y ≤ N)
    (hB : Real.log (N : ℝ) ≤ (B : ℝ)) :
    Finset.Icc 2 y ⊆ permPoissonAtomModel.atomSet (Nat.sqrt B + 2) := by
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
  refine (permPoissonAtomModel.shellAtoms_spec s j).mpr ⟨?_, hlo, hhi⟩
  change 0 < if 2 ≤ j then 1 - Real.exp (-(1 : ℝ) / (j : ℝ)) else 0
  rw [if_pos hj2]
  have : Real.exp (-(1 : ℝ) / (j : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  linarith

set_option maxHeartbeats 400000 in
/-- **Main Upper-Tail Theorem for Uniform Random Permutations `permCycleDelta`**:
Uniformly for all `N ≥ 2` and `t ≥ 0`,
`ℙ_{π ∈ S_N}(Δ_cyc(π) > e^t * (1 + log N)^(193/500)) ≤ C * exp(-c * t)`. -/
theorem permCycleDelta_exp_tail :
    ∃ C > 0, ∃ c > 0, ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 ≤ t →
      (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
        Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
          (permCycleDelta N π : ℝ)).card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
        C * Real.exp (-c * t) := by
  obtain ⟨C_Δ, hCΔ, c_Δ, hcΔ, hconc⟩ := model_concentration_exp_tail permPoissonAtomModel
  let c0 : ℝ := min (min (1 / 16 : ℝ) (c_Δ / 4)) (1 / 8 : ℝ)
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  let T0 : ℝ := 128
  let C_raw : ℝ := 4 + Real.exp 4 * Real.exp 1 + Real.exp 1 * C_Δ * Real.exp c_Δ
  let C0 : ℝ := max (Real.exp (c0 * T0)) C_raw + 1
  refine ⟨C0, by positivity, c0, hc0, fun N hN t ht => ?_⟩
  have hfac_pos : (0 : ℝ) < ((Nat.factorial N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  -- Small `t < T0`: trivial since LHS ≤ 1 ≤ C0 * exp(-c0 * t)
  by_cases ht_small : t < T0
  · have hle1 : (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
        Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) <
          (permCycleDelta N π : ℝ)).card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hfac_pos]
      have h1 := Finset.card_le_card (Finset.filter_subset (fun π : Equiv.Perm (Fin N) => Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)) Finset.univ)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1; exact_mod_cast h1
    have h1le : 1 ≤ C0 * Real.exp (-c0 * t) := by
      have hexp : Real.exp (c0 * t) ≤ C0 :=
        (Real.exp_le_exp.mpr (by nlinarith)).trans ((le_max_left (Real.exp (c0 * T0)) C_raw).trans (by dsimp only [C0]; linarith))
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact hexp
    exact hle1.trans h1le
  · push Not at ht_small
    -- Regime 1: `N ≤ t` ⇒ trivial bound `permCycleDelta N π ≤ 2^N ≤ exp(N) ≤ exp(t)` makes bad set EMPTY!
    by_cases hN_small : (N : ℝ) ≤ t
    · have hemp : ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
          Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have hgt := (Finset.mem_filter.mp hπ).2
        have hle2N : permCycleDelta N π ≤ 2 ^ N := by
          unfold permCycleDelta
          refine Finset.sup_le fun m _ => ?_
          have h1 := Finset.card_le_card (Finset.filter_subset (fun A : Finset (Fin N) => (∀ x ∈ A, π x ∈ A) ∧ A.card = m) Finset.univ)
          simpa using h1
        have h2N_le : ((2 : ℝ) ^ N) ≤ Real.exp t := by
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
                rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
            _ ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
        have h1le_rpow : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        have hΔR : (permCycleDelta N π : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hle2N
        nlinarith [Real.exp_pos t]
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · -- Regime 2: `t < N` and `128 ≤ t`.
      push Not at hN_small
      -- Clean parameter choice `q := ⌊t / 6⌋₊`, abstracting `y` and `B` as opaque `ℕ`s!
      obtain ⟨y, hy_ge2, hy_le_N, hNy_le, hN_2y_ge⟩ : ∃ y : ℕ,
          2 ≤ y ∧ y ≤ N ∧ ((N / y : ℕ) : ℝ) ≤ t / 4 ∧ t / 16 ≤ (N : ℝ) / (2 * (y : ℝ)) := by
        let q : ℕ := ⌊t / 6⌋₊
        have hq_ge : 21 ≤ q := Nat.le_floor (by dsimp only [T0] at ht_small; linarith)
        have hq_le : (q : ℝ) ≤ t / 6 := Nat.floor_le (by linarith)
        have hq_gt : t / 6 - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (t / 6)]
        refine ⟨N / q, ?_, Nat.div_le_self N q, ?_, ?_⟩
        · rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : (2 * (q : ℝ)) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
        · have hy2 : 2 ≤ N / q := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : (2 * (q : ℝ)) ≤ (N : ℝ) := by linarith
            exact_mod_cast this
          have hlt : N < q * (N / q + 1) := by
            have := Nat.lt_div_mul_add (a := N) (b := q) (by omega : 0 < q); linarith
          have hmul_le : (N / q) * (N / (N / q)) ≤ N := Nat.mul_div_le N (N / q)
          have hdiv_le : N / (N / q) ≤ q + q / 2 := by
            have h1 : (N / q) * (N / (N / q)) < q * (N / q) + q := by linarith
            have h2 : q ≤ (N / q) * (q / 2) + (N / q) := by
              have := Nat.div_add_mod q 2
              have hmod : q % 2 ≤ 1 := by omega
              nlinarith
            have h3 : (N / q) * (N / (N / q)) < (N / q) * (q + q / 2 + 1) := by nlinarith
            have h4 : N / (N / q) < q + q / 2 + 1 := Nat.lt_of_mul_lt_mul_left h3
            omega
          have h1 : ((N / (N / q) : ℕ) : ℝ) ≤ (q : ℝ) + (q : ℝ) / 2 := by
            have hq2 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
              have h : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.mul_div_le q 2
              linarith
            have hcast : ((N / (N / q) : ℕ) : ℝ) ≤ (q : ℝ) + ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_le
            linarith
          linarith
        · have hy2 : 2 ≤ N / q := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : (2 * (q : ℝ)) ≤ (N : ℝ) := by linarith
            exact_mod_cast this
          have hqy_le : (q : ℝ) * ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N q
          have h1 : (q : ℝ) / 2 ≤ (N : ℝ) / (2 * ((N / q : ℕ) : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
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
            _ ≤ 2 := by
                conv_rhs => rw [show (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) by
                  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
                exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (1 + ((⌈Real.log (N : ℝ)⌉₊ + 1 : ℕ) : ℝ)) ^ ((193 : ℝ) / 500)
            ≤ (3 * (1 + Real.log (N : ℝ))) ^ ((193 : ℝ) / 500) :=
              Real.rpow_le_rpow (by positivity) h1B (by norm_num)
          _ = (3 : ℝ) ^ ((193 : ℝ) / 500) * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
              Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ Real.exp 1 * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
              mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg (by linarith) _)
      -- Define the 3 bad sets in `Equiv.Perm (Fin N)`:
      let exVal : Equiv.Perm (Fin N) → ℕ := fun π =>
        cycleCountOf π 1 + ∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1)
      let supVal : Equiv.Perm (Fin N) → Finset ℕ := fun π =>
        (Finset.Icc 2 y).filter fun j => 1 ≤ cycleCountOf π j
      let smSum : Equiv.Perm (Fin N) → ℕ := fun π => ∑ j ∈ Finset.Icc 1 y, j * cycleCountOf π j
      let Bad1 := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π => ∀ j, y < j → cycleCountOf π j = 0)
      let Bad2 := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π =>
        smSum π < N ∧ Real.exp (t / 4 - 1) < (2 : ℝ) ^ (exVal π))
      let Bad3 := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π =>
        smSum π < N ∧ Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
          (unitIntervalConcentration permPoissonAtomModel (supVal π) : ℝ))
      -- Helper: if `∃ j > y, cycleCountOf π j ≠ 0`, then `smSum π < N`!
      have hsm_lt : ∀ π : Equiv.Perm (Fin N), ¬ (∀ j, y < j → cycleCountOf π j = 0) → smSum π < N := by
        intro π hnot
        push Not at hnot
        obtain ⟨j₀, hj₀y, hj₀ne⟩ := hnot
        have htot : ∑ O ∈ orbitsOf π, O.card = N := by simpa using sum_card_orbitsOf π
        have hsm_eq : smSum π = ∑ O ∈ (orbitsOf π).filter (fun O => O.card ≤ y), O.card := by
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 y) (fun O hO => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hO).1
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, mem_orbitFinset_self π x⟩, (Finset.mem_filter.mp hO).2⟩)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hfil : ((orbitsOf π).filter fun O => O.card ≤ y).filter (fun O => O.card = j) =
              (orbitsOf π).filter (fun O => O.card = j) := by
            ext O; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ (Finset.mem_Icc.mp hj).2⟩, h2⟩⟩
          rw [hfil, Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_comm]
          rfl
        obtain ⟨O₀, hO₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hj₀ne)
        have ⟨hO₀orb, hO₀card⟩ := Finset.mem_filter.mp hO₀
        have hO₀not : O₀ ∉ (orbitsOf π).filter (fun O => O.card ≤ y) := fun h => by
          have := (Finset.mem_filter.mp h).2; omega
        have hsub : insert O₀ ((orbitsOf π).filter (fun O => O.card ≤ y)) ⊆ orbitsOf π :=
          Finset.insert_subset hO₀orb (Finset.filter_subset _ _)
        have hle := Finset.sum_le_sum_of_subset (f := Finset.card) hsub
        rw [Finset.sum_insert hO₀not, ← hsm_eq, htot, hO₀card] at hle
        omega
      -- Coverage: bad target set ⊆ `Bad1 ∪ (Bad2 ∪ Bad3)`!
      have hcov : ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)) ⊆
          Bad1 ∪ (Bad2 ∪ Bad3) := by
        intro π hπ
        have hgt := (Finset.mem_filter.mp hπ).2
        by_cases h1 : ∀ j, y < j → cycleCountOf π j = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · have hsm : smSum π < N := hsm_lt π h1
          by_cases h2 : Real.exp (t / 4 - 1) < (2 : ℝ) ^ (exVal π)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, h2⟩))
          · push Not at h2
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, ?_⟩))
            by_contra h3; push Not at h3
            have hdet := permCycleDelta_le_mul_concentration hy_ge2 π
            have hdetR : (permCycleDelta N π : ℝ) ≤
                (2 : ℝ) ^ (exVal π) * (2 : ℝ) ^ (N / y) *
                  (unitIntervalConcentration permPoissonAtomModel (supVal π) : ℝ) := by
              have h1 : permCycleDelta N π ≤ 2 ^ (exVal π) * 2 ^ (N / y) * unitIntervalConcentration permPoissonAtomModel (supVal π) := by
                dsimp only [exVal, supVal]; rw [pow_add] at hdet; exact hdet
              exact_mod_cast h1
            have h2Ny : (2 : ℝ) ^ (N / y) ≤ Real.exp (t / 4) := by
              have hlog2 : Real.log 2 ≤ 1 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
              calc (2 : ℝ) ^ (N / y) = Real.exp (((N / y : ℕ) : ℝ) * Real.log 2) := by
                    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
                _ ≤ Real.exp (t / 4) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (N / y)])
            have hfinal : (permCycleDelta N π : ℝ) ≤
                Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := by
              calc (permCycleDelta N π : ℝ)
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
      -- Bound `Bad1`: directly via `permSmoothProb_le`!
      have hBad1 : (Bad1.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤ 4 * Real.exp (-c0 * t) := by
        have h1 : (Bad1.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) = permSmoothProb N y := by
          unfold permSmoothProb; rw [countPermsOn_eq_card_filter]
        rw [h1]
        calc permSmoothProb N y
            ≤ 4 * Real.exp (-(N : ℝ) / (2 * (y : ℝ))) := permSmoothProb_le (by omega) N
          _ ≤ 4 * Real.exp (-(1 / 16 : ℝ) * t) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (by norm_num)
          _ ≤ 4 * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have : c0 ≤ 1 / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
              nlinarith
      -- General finite-box Poisson domination lemma for any event `E` on `f : Icc 1 y → Fin (N + 1)`!
      let Box := (↥(Finset.Icc 1 y) → Fin (N + 1))
      let poisWt : Box → ℝ := fun f =>
        ∏ j : ↥(Finset.Icc 1 y),
          Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ (f j).1 * ((Nat.factorial (f j).1 : ℕ) : ℝ))
      have hpois_dom : ∀ (P_box : Box → Prop) [DecidablePred P_box],
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
            smSum π < N ∧ ∃ hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1,
              P_box (fun j => ⟨cycleCountOf π j.1, hlt j⟩)).card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
          Real.exp 1 * ∑ f ∈ Finset.univ.filter P_box, poisWt f := by
        intro P_box _
        -- Fiber over the exact cycle-count profile `prof π : Box`!
        have hcc_lt : ∀ (π : Equiv.Perm (Fin N)) (j : ↥(Finset.Icc 1 y)), cycleCountOf π j.1 < N + 1 := by
          intro π j
          have hle : cycleCountOf π j.1 ≤ N := by
            have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
            calc cycleCountOf π j.1 ≤ j.1 * cycleCountOf π j.1 := Nat.le_mul_of_pos_left _ (by omega)
              _ = ∑ O ∈ (orbitsOf π).filter (fun O => O.card = j.1), O.card := by
                  rw [Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_comm]; rfl
              _ ≤ ∑ O ∈ orbitsOf π, O.card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              _ = N := by simpa using sum_card_orbitsOf π
          omega
        let prof : Equiv.Perm (Fin N) → Box := fun π j => ⟨cycleCountOf π j.1, hcc_lt π j⟩
        set Ev := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
          smSum π < N ∧ ∃ hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1,
            P_box (fun j => ⟨cycleCountOf π j.1, hlt j⟩)
        rw [Finset.card_eq_sum_card_fiberwise (f := prof) (t := Finset.univ.filter P_box) (fun π hπ => by
          obtain ⟨_, hlt, hP⟩ := (Finset.mem_filter.mp hπ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)]
        rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        let m_f : ℕ := ∑ j : ↥(Finset.Icc 1 y), j.1 * (f j).1
        by_cases hmf : m_f < N
        · let cf : ℕ → ℕ := fun j => if hj : j ∈ Finset.Icc 1 y then (f ⟨j, hj⟩).1 else 0
          have hcard_le : (Ev.filter fun π => prof π = f).card ≤
              countPermsOn (Fin N) (fun c' => ∀ j ∈ Finset.Icc 1 y, c' j = cf j) := by
            unfold countPermsOn
            refine Finset.card_le_card fun π hπ => ?_
            have hpeq := (Finset.mem_filter.mp hπ).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj
            have := congrArg Fin.val (congrFun hpeq ⟨j, hj⟩)
            dsimp only [prof, cf] at this ⊢; rw [dif_pos hj]; exact this
          have h1 : ((Ev.filter fun π => prof π = f).card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
              (countPermsOn (Fin N) (fun c' => ∀ j ∈ Finset.Icc 1 y, c' j = cf j) : ℝ) / ((Nat.factorial N : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hfac_pos.le
          have hcf_supp : ∀ j, j ∉ Finset.Icc 1 y → cf j = 0 := fun j hj => dif_neg hj
          have hcf_sum : (∑ j ∈ Finset.Icc 1 y, j * cf j) = m_f := by
            rw [← Finset.sum_coe_sort (Finset.Icc 1 y)]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [cf]; rw [dif_pos j.2]
          rw [perm_marginal_cycleCount_prob cf hcf_supp hcf_sum hmf.le] at h1
          have hrough := (permRoughProb_le (by omega : 1 ≤ y) (N - m_f) (by omega)).trans
            (inv_le_exp_one_mul_prod_exp (by omega : 1 ≤ y))
          have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (cf j) * ((Nat.factorial (cf j) : ℕ) : ℝ)) :=
            Finset.prod_nonneg fun _ _ => by positivity
          have h2 : (∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (cf j) * ((Nat.factorial (cf j) : ℕ) : ℝ))) *
                permRoughProb (N - m_f) y ≤
              Real.exp 1 * poisWt f := by
            calc _ ≤ (∏ j ∈ Finset.Icc 1 y, (1 : ℝ) / ((j : ℝ) ^ (cf j) * ((Nat.factorial (cf j) : ℕ) : ℝ))) *
                    (Real.exp 1 * ∏ j ∈ Finset.Icc 1 y, Real.exp (-(1 : ℝ) / (j : ℝ))) :=
                  mul_le_mul_of_nonneg_left hrough hprod_nn
              _ = Real.exp 1 * ∏ j ∈ Finset.Icc 1 y,
                    (Real.exp (-(1 : ℝ) / (j : ℝ)) / ((j : ℝ) ^ (cf j) * ((Nat.factorial (cf j) : ℕ) : ℝ))) := by
                  rw [mul_left_comm, ← Finset.prod_mul_distrib]
                  congr 1; refine Finset.prod_congr rfl fun j _ => by ring
              _ = Real.exp 1 * poisWt f := by
                  congr 1; unfold poisWt; rw [← Finset.prod_coe_sort (Finset.Icc 1 y)]
                  refine Finset.prod_congr rfl fun j _ => by dsimp only [cf]; rw [dif_pos j.2]
          exact h1.trans h2
        · have hemp : Ev.filter (fun π => prof π = f) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro π hπ
            have ⟨hπE, hpeq⟩ := Finset.mem_filter.mp hπ
            have hsm := (Finset.mem_filter.mp hπE).2.1
            have hsm_eq : smSum π = m_f := by
              dsimp only [smSum, m_f]; rw [← Finset.sum_coe_sort (Finset.Icc 1 y)]
              refine Finset.sum_congr rfl fun j _ => by
                have := congrArg Fin.val (congrFun hpeq j); simp [prof] at this; rw [this]
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
          exact mul_nonneg (Real.exp_pos 1).le (Finset.prod_nonneg fun _ _ => by positivity)
      -- Bound `Bad2` via Markov on `E_Pois[2^{f 1 + ∑_{j=2}^y (f j - 1)}] ≤ exp 3`!
      have hBad2 : (Bad2.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
          Real.exp 4 * Real.exp 1 * Real.exp (-c0 * t) := by
        let P2 : Box → Prop := fun f =>
          Real.exp (t / 4 - 1) < (2 : ℝ) ^ ((f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩).1 +
            ∑ j ∈ (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1), ((f j).1 - 1))
        have hBad2_le : (Bad2.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
            Real.exp 1 * ∑ f ∈ Finset.univ.filter P2, poisWt f := by
          have hsub : Bad2 ⊆ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
              smSum π < N ∧ ∃ hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1,
                P2 (fun j => ⟨cycleCountOf π j.1, hlt j⟩) := by
            intro π hπ
            have ⟨hsm, hgt⟩ := (Finset.mem_filter.mp hπ).2
            have hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1 := fun j => by
              have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
              have hle : cycleCountOf π j.1 ≤ N :=
                (Nat.le_mul_of_pos_left _ (by omega)).trans
                  ((by rw [Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_comm]; rfl :
                    j.1 * cycleCountOf π j.1 = ∑ O ∈ (orbitsOf π).filter (fun O => O.card = j.1), O.card).le.trans
                    ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by simpa using (sum_card_orbitsOf π).le)))
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, hlt, ?_⟩
            dsimp only [P2]
            have hsum_eq : ∑ j ∈ (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1), (cycleCountOf π j.1 - 1) =
                ∑ j ∈ Finset.Icc 2 y, (cycleCountOf π j - 1) := by
              refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_Icc.mp j.2).2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro j hj
                exact ⟨⟨j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_Icc.mp hj).1⟩, rfl⟩
              · intro _ _; rfl
            rw [hsum_eq]; exact hgt
          exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hfac_pos.le).trans
            (hpois_dom P2)
        -- Markov + `Fintype.prod_sum` on `∑ f : Box, 2^(ex f) * poisWt f ≤ exp 3`!
        have hmom : ∑ f : Box,
            ((2 : ℝ) ^ ((f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩).1 +
              ∑ j ∈ (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1), ((f j).1 - 1))) * poisWt f ≤
            Real.exp 3 := by
          have hrew : ∀ f : Box,
              ((2 : ℝ) ^ ((f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩).1 +
                ∑ j ∈ (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1), ((f j).1 - 1))) * poisWt f =
              ∏ j : ↥(Finset.Icc 1 y),
                ((if j.1 = 1 then (2 : ℝ) ^ (f j).1 else (2 : ℝ) ^ ((f j).1 - 1)) *
                  (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ (f j).1 * ((Nat.factorial (f j).1 : ℕ) : ℝ)))) := by
            intro f
            rw [Finset.prod_mul_distrib]
            congr 1
            have h1mem : (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ : ↥(Finset.Icc 1 y)) ∈ Finset.univ := Finset.mem_univ _
            rw [← Finset.mul_prod_erase _ _ h1mem, if_pos rfl, pow_add]
            congr 1
            have her : (Finset.univ : Finset ↥(Finset.Icc 1 y)).erase ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ =
                (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1) := by
              ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, Finset.mem_attach, true_and]
              have hj1 := (Finset.mem_Icc.mp j.2).1
              constructor
              · intro hne; have : j.1 ≠ 1 := fun h => hne (Subtype.ext h); omega
              · intro h2 h; have hval : j.1 = 1 := congrArg Subtype.val h; omega
            rw [her, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_congr rfl fun j hj => ?_
            have : j.1 ≠ 1 := by have := (Finset.mem_filter.mp hj).2; omega
            rw [if_neg this]
          simp_rw [hrew]
          dsimp only [Box]
          rw [← Fintype.prod_sum (fun (j : ↥(Finset.Icc 1 y)) (k : Fin (N + 1)) =>
            (if j.1 = 1 then (2 : ℝ) ^ k.1 else (2 : ℝ) ^ (k.1 - 1)) *
              (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ))))]
          have hfac : ∀ j : ↥(Finset.Icc 1 y),
              ∑ k : Fin (N + 1),
                (if j.1 = 1 then (2 : ℝ) ^ k.1 else (2 : ℝ) ^ (k.1 - 1)) *
                  (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ))) ≤
              if j.1 = 1 then Real.exp 1 else Real.exp (2 * ((1 : ℝ) / (j.1 : ℝ)) ^ 2) := by
            intro j
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
              (if j.1 = 1 then (2 : ℝ) ^ k else (2 : ℝ) ^ (k - 1)) *
                (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k * ((Nat.factorial k : ℕ) : ℝ))))]
            by_cases hj1 : j.1 = 1
            · rw [if_pos hj1]
              have h1 : ∑ k ∈ Finset.range (N + 1),
                  (if j.1 = 1 then (2 : ℝ) ^ k else (2 : ℝ) ^ (k - 1)) *
                    (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k * ((Nat.factorial k : ℕ) : ℝ))) =
                  Real.exp (-1) * ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [if_pos hj1, hj1, Nat.cast_one, one_pow, one_mul, div_one]; ring
              rw [h1]
              calc Real.exp (-1) * ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)
                  ≤ Real.exp (-1) * Real.exp 2 :=
                    mul_le_mul_of_nonneg_left (exp_sub_one_le_of_sum_pow (by norm_num) (N + 1)) (Real.exp_pos _).le
                _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
            · rw [if_neg hj1]
              have hj2 : 2 ≤ j.1 := by have := (Finset.mem_Icc.mp j.2).1; omega
              set x : ℝ := (1 : ℝ) / (j.1 : ℝ)
              have hx0 : 0 ≤ x := by positivity
              have hx_half : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj2)
              have hterm_le : ∀ k ∈ Finset.range (N + 1),
                  (if j.1 = 1 then (2 : ℝ) ^ k else (2 : ℝ) ^ (k - 1)) *
                    (Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k * ((Nat.factorial k : ℕ) : ℝ))) =
                  Real.exp (-x) * ((if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) * (2 * x) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) := by
                intro k _
                rw [if_neg hj1]
                have hx_neg : -(1 : ℝ) / (j.1 : ℝ) = -x := by dsimp only [x]; ring
                rw [hx_neg]
                cases k with
                | zero => simp
                | succ r =>
                  simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
                  rw [mul_pow, pow_succ (2 : ℝ) r]
                  dsimp only [x]; rw [one_div, inv_pow]; ring
              rw [Finset.sum_congr rfl hterm_le, ← Finset.mul_sum]
              have hsum_le : ∑ k ∈ Finset.range (N + 1),
                    ((if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) * (2 * x) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) ≤
                  (1 + Real.exp (2 * x)) / 2 := by
                rw [Finset.sum_range_succ']
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one]
                have htail : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * (2 * x) ^ (k + 1) / ((Nat.factorial (k + 1) : ℕ) : ℝ) =
                    (1 / 2 : ℝ) * ((∑ k ∈ Finset.range (N + 1), (2 * x) ^ k / ((Nat.factorial k : ℕ) : ℝ)) - 1) := by
                  rw [Finset.sum_range_succ']; simp [Finset.mul_sum, mul_div_assoc]
                rw [htail]
                have h1 := exp_sub_one_le_of_sum_pow (by positivity : 0 ≤ 2 * x) (N + 1)
                linarith
              calc Real.exp (-x) * ∑ k ∈ Finset.range (N + 1),
                      ((if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) * (2 * x) ^ k) / ((Nat.factorial k : ℕ) : ℝ))
                  ≤ Real.exp (-x) * ((1 + Real.exp (2 * x)) / 2) :=
                    mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
                _ = (Real.exp x + Real.exp (-x)) / 2 := by
                    have : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by rw [← Real.exp_add]; ring_nf
                    linarith
                _ ≤ Real.exp (2 * x ^ 2) := cosh_le_exp_two_sq hx0 hx_half
          calc ∏ j : ↥(Finset.Icc 1 y), ∑ k : Fin (N + 1), _
              ≤ ∏ j : ↥(Finset.Icc 1 y), (if j.1 = 1 then Real.exp 1 else Real.exp (2 * ((1 : ℝ) / (j.1 : ℝ)) ^ 2)) :=
                Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (fun j _ => hfac j)
            _ = Real.exp 1 * Real.exp (2 * ∑ j ∈ Finset.Icc 2 y, ((1 : ℝ) / (j : ℝ)) ^ 2) := by
                have h1mem : (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ : ↥(Finset.Icc 1 y)) ∈ Finset.univ := Finset.mem_univ _
                rw [← Finset.mul_prod_erase _ _ h1mem, if_pos rfl]
                congr 1
                rw [Finset.mul_sum, Real.exp_sum]
                refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
                · intro j hj
                  have hne : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                  have ⟨h1, hy⟩ := Finset.mem_Icc.mp j.2
                  exact Finset.mem_Icc.mpr ⟨by omega, hy⟩
                · intro a _ b _ h; exact Subtype.ext h
                · intro j hj
                  have ⟨h2, hy⟩ := Finset.mem_Icc.mp hj
                  exact ⟨⟨j, Finset.mem_Icc.mpr ⟨by omega, hy⟩⟩,
                    Finset.mem_erase.mpr ⟨fun h => by have hval : j = 1 := congrArg Subtype.val h; omega, Finset.mem_univ _⟩, rfl⟩
                · intro j hj
                  have hne : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                  rw [if_neg hne]
            _ ≤ Real.exp 1 * Real.exp 2 :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sum_inv_sq_Icc_le_one y])) (Real.exp_pos _).le
            _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num
        -- Apply Markov on `P2`!
        have hmarkov : ∑ f ∈ Finset.univ.filter P2, poisWt f ≤ Real.exp (-(t / 4 - 1)) * Real.exp 3 := by
          have h1 : Real.exp (t / 4 - 1) * ∑ f ∈ Finset.univ.filter P2, poisWt f ≤ Real.exp 3 := by
            rw [Finset.mul_sum]
            calc ∑ f ∈ Finset.univ.filter P2, Real.exp (t / 4 - 1) * poisWt f
                ≤ ∑ f ∈ Finset.univ.filter P2,
                    ((2 : ℝ) ^ ((f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩).1 +
                      ∑ j ∈ (Finset.Icc 1 y).attach.filter (fun j => 2 ≤ j.1), ((f j).1 - 1))) * poisWt f :=
                  Finset.sum_le_sum fun f hf =>
                    mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hf).2.le (Finset.prod_nonneg fun _ _ => by positivity)
              _ ≤ ∑ f : Box, _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
              _ ≤ Real.exp 3 := hmom
          rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]; linarith
        calc (Bad2.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ)
            ≤ Real.exp 1 * (Real.exp (-(t / 4 - 1)) * Real.exp 3) :=
              hBad2_le.trans (mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos 1).le)
          _ = Real.exp 4 * Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * t) := by
              rw [show -(t / 4 - 1) = 1 + -(1 / 4 : ℝ) * t by ring, Real.exp_add]
              have : Real.exp 1 * Real.exp 3 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
              rw [← this]; ring
          _ ≤ Real.exp 4 * Real.exp 1 * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ 1 / 4 := le_trans (min_le_right _ _) (by norm_num)
              nlinarith
      -- Bound `Bad3` via `poisWt` marginalization onto `permPoissonAtomModel`!
      have hBad3 : (Bad3.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
          Real.exp 1 * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
        let Q3 : Finset ℕ → Prop := fun S =>
          Real.exp (t / 2 - 1) * (1 + (B : ℝ)) ^ ((193 : ℝ) / 500) <
            (unitIntervalConcentration permPoissonAtomModel S : ℝ)
        let supOfBox : Box → Finset ℕ := fun f =>
          (Finset.Icc 2 y).filter fun j => ∃ hj : j ∈ Finset.Icc 1 y, 1 ≤ (f ⟨j, hj⟩).1
        let P3 : Box → Prop := fun f => Q3 (supOfBox f)
        have hBad3_le : (Bad3.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤
            Real.exp 1 * ∑ f ∈ Finset.univ.filter P3, poisWt f := by
          have hsub : Bad3 ⊆ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
              smSum π < N ∧ ∃ hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1,
                P3 (fun j => ⟨cycleCountOf π j.1, hlt j⟩) := by
            intro π hπ
            have ⟨hsm, hQ⟩ := (Finset.mem_filter.mp hπ).2
            have hlt : ∀ j : ↥(Finset.Icc 1 y), cycleCountOf π j.1 < N + 1 := fun j => by
              have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
              have hle : cycleCountOf π j.1 ≤ N :=
                (Nat.le_mul_of_pos_left _ (by omega)).trans
                  ((by rw [Finset.sum_congr rfl (fun O hO => (Finset.mem_filter.mp hO).2), Finset.sum_const, smul_eq_mul, mul_comm]; rfl :
                    j.1 * cycleCountOf π j.1 = ∑ O ∈ (orbitsOf π).filter (fun O => O.card = j.1), O.card).le.trans
                    ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by simpa using (sum_card_orbitsOf π).le)))
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, hlt, ?_⟩
            have hseq : supOfBox (fun j => ⟨cycleCountOf π j.1, hlt j⟩) = supVal π := by
              ext j; simp only [supOfBox, supVal, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h2, hy⟩, _, h1⟩; exact ⟨⟨h2, hy⟩, h1⟩
              · rintro ⟨⟨h2, hy⟩, h1⟩; exact ⟨⟨h2, hy⟩, ⟨by omega, hy⟩, h1⟩
            dsimp only [P3]; rw [hseq]; exact hQ
          exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hfac_pos.le).trans
            (hpois_dom P3)
        -- Marginalize `∑_{P3 f} poisWt f ≤ ∑_{S ⊆ Icc 2 y, Q3 S} bernoulliWeight permPoissonAtomModel.prob (Icc 2 y) S`!
        let U_y := Finset.Icc 2 y
        have hmarg : ∑ f ∈ Finset.univ.filter P3, poisWt f ≤
            ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight permPoissonAtomModel.prob U_y S := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := supOfBox) (t := U_y.powerset.filter Q3)
            (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hf).2⟩)]
          refine Finset.sum_le_sum fun S hS => ?_
          let allowed : ↥(Finset.Icc 1 y) → Finset (Fin (N + 1)) := fun j =>
            if j.1 = 1 then Finset.univ
            else if j.1 ∈ S then Finset.univ.filter (fun k : Fin (N + 1) => 1 ≤ k.1)
            else {⟨0, Nat.zero_lt_succ N⟩}
          have hsub_box : ((Finset.univ.filter P3).filter fun f => supOfBox f = S) ⊆
              Fintype.piFinset allowed := by
            intro f hf
            have hfeq := (Finset.mem_filter.mp hf).2
            rw [Fintype.mem_piFinset]
            intro j; dsimp only [allowed]
            by_cases hj1 : j.1 = 1
            · rw [if_pos hj1]; exact Finset.mem_univ _
            · rw [if_neg hj1]
              have hj2 : 2 ≤ j.1 := by have := (Finset.mem_Icc.mp j.2).1; omega
              have hjUy : j.1 ∈ U_y := Finset.mem_Icc.mpr ⟨hj2, (Finset.mem_Icc.mp j.2).2⟩
              by_cases hjS : j.1 ∈ S
              · rw [if_pos hjS]
                have hmem : j.1 ∈ supOfBox f := hfeq.symm ▸ hjS
                obtain ⟨_, hpos⟩ := (Finset.mem_filter.mp hmem).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
              · rw [if_neg hjS, Finset.mem_singleton]
                apply Fin.ext; by_contra hne
                dsimp only at hne
                exact hjS (hfeq ▸ Finset.mem_filter.mpr ⟨hjUy, j.2, show 1 ≤ (f j).1 by omega⟩)
          have hsum_pi : ∑ f ∈ Fintype.piFinset allowed, poisWt f =
              ∏ j : ↥(Finset.Icc 1 y), ∑ k ∈ allowed j,
                Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) := by
            dsimp only [poisWt]
            exact (Finset.prod_univ_sum allowed (fun (j : ↥(Finset.Icc 1 y)) (k : Fin (N + 1)) =>
              Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)))).symm
          calc ∑ f ∈ (Finset.univ.filter P3).filter (fun f => supOfBox f = S), poisWt f
              ≤ ∑ f ∈ Fintype.piFinset allowed, poisWt f :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
            _ = ∏ j : ↥(Finset.Icc 1 y), ∑ k ∈ allowed j,
                  Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) := hsum_pi
            _ ≤ bernoulliWeight permPoissonAtomModel.prob U_y S := by
                let j1 : ↥(Finset.Icc 1 y) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
                have h1mem : j1 ∈ (Finset.univ : Finset ↥(Finset.Icc 1 y)) := Finset.mem_univ _
                rw [← Finset.mul_prod_erase _ _ h1mem]
                have h1le : ∑ k ∈ allowed j1,
                      Real.exp (-(1 : ℝ) / (j1.1 : ℝ)) / ((j1.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) ≤ 1 := by
                  simp only [j1, allowed, ↓reduceIte, Nat.cast_one, div_one, one_pow, one_mul]
                  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-1) / ((Nat.factorial k : ℕ) : ℝ))]
                  have hrew : ∑ k ∈ Finset.range (N + 1), Real.exp (-1) / ((Nat.factorial k : ℕ) : ℝ) =
                      Real.exp (-1) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [div_eq_mul_inv]
                  rw [hrew]
                  calc Real.exp (-1) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)
                      ≤ Real.exp (-1) * Real.exp 1 :=
                        mul_le_mul_of_nonneg_left (exp_sub_one_le_of_sum_pow (by norm_num) (N + 1)) (Real.exp_pos _).le
                    _ = 1 := by rw [← Real.exp_add]; simp
                have hrest : ∏ j ∈ Finset.univ.erase j1,
                      ∑ k ∈ allowed j, Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) ≤
                    bernoulliWeight permPoissonAtomModel.prob U_y S := by
                  unfold bernoulliWeight
                  have hbij : ∏ j ∈ Finset.univ.erase j1,
                        ∑ k ∈ allowed j, Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) ≤
                      ∏ j ∈ Finset.univ.erase j1,
                        (if j.1 ∈ S then permPoissonAtomModel.prob j.1 else 1 - permPoissonAtomModel.prob j.1) := by
                    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun j hj => ?_
                    have hne1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                    have hj2 : 2 ≤ j.1 := by have := (Finset.mem_Icc.mp j.2).1; omega
                    dsimp only [allowed]; rw [if_neg hne1]
                    by_cases hjS : j.1 ∈ S
                    · rw [if_pos hjS, if_pos hjS]
                      have hprob : permPoissonAtomModel.prob j.1 = 1 - Real.exp (-(1 : ℝ) / (j.1 : ℝ)) := by simp [permPoissonAtomModel, hj2]
                      rw [hprob]
                      have hsum_tail : ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => 1 ≤ k.1),
                            Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) =
                          Real.exp (-(1 : ℝ) / (j.1 : ℝ)) *
                            ((∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (j.1 : ℝ)) ^ k / ((Nat.factorial k : ℕ) : ℝ)) - 1) := by
                        have hsplit0 : ∑ k : Fin (N + 1),
                              Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) =
                            Real.exp (-(1 : ℝ) / (j.1 : ℝ)) +
                              ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => 1 ≤ k.1),
                                Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) := by
                          have h0mem : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ∈ Finset.univ := Finset.mem_univ _
                          rw [← Finset.add_sum_erase _ _ h0mem]
                          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
                          congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                          ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
                          exact ⟨fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0)), fun h h0 => by have hval : k.1 = 0 := congrArg Fin.val h0; omega⟩
                        have hfull : ∑ k : Fin (N + 1),
                              Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) =
                            Real.exp (-(1 : ℝ) / (j.1 : ℝ)) *
                              ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / (j.1 : ℝ)) ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
                          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k * ((Nat.factorial k : ℕ) : ℝ))), Finset.mul_sum]
                          refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow]; ring
                        linarith
                      rw [hsum_tail]
                      have h1 := exp_sub_one_le_of_sum_pow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (j.1 : ℝ)) (N + 1)
                      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1)
                        (Real.exp_pos (-(1 : ℝ) / (j.1 : ℝ))).le
                      have hcan : Real.exp (-(1 : ℝ) / (j.1 : ℝ)) * (Real.exp ((1 : ℝ) / (j.1 : ℝ)) - 1) =
                          1 - Real.exp (-(1 : ℝ) / (j.1 : ℝ)) := by
                        rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf; simp
                      exact hmul.trans_eq hcan
                    · rw [if_neg hjS, if_neg hjS]; simp [permPoissonAtomModel, hj2]
                  refine hbij.trans_eq ?_
                  refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro j hj
                    have hne : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).1; omega, (Finset.mem_Icc.mp j.2).2⟩
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro j hj
                    have ⟨h2, hy⟩ := Finset.mem_Icc.mp hj
                    exact ⟨⟨j, Finset.mem_Icc.mpr ⟨by omega, hy⟩⟩,
                      Finset.mem_erase.mpr ⟨fun h => by have hval : j = 1 := congrArg Subtype.val h; omega, Finset.mem_univ _⟩, rfl⟩
                have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase j1,
                    ∑ k ∈ allowed j, Real.exp (-(1 : ℝ) / (j.1 : ℝ)) / ((j.1 : ℝ) ^ k.1 * ((Nat.factorial k.1 : ℕ) : ℝ)) :=
                  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
                calc _ ≤ 1 * bernoulliWeight permPoissonAtomModel.prob U_y S :=
                      mul_le_mul h1le hrest hrest_nn (by norm_num)
                  _ = bernoulliWeight permPoissonAtomModel.prob U_y S := one_mul _
        -- Apply `sum_bernoulliWeight_inter` + `model_concentration_exp_tail permPoissonAtomModel`!
        let U_B := permPoissonAtomModel.atomSet (Nat.sqrt B + 2)
        have hUy_sub : U_y ⊆ U_B := Icc_two_subset_permAtomSet hy_le_N hB_ge
        have hbern_le : ∑ S ∈ U_y.powerset.filter Q3, bernoulliWeight permPoissonAtomModel.prob U_y S ≤
            C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) := by
          rw [← sum_bernoulliWeight_inter permPoissonAtomModel.prob hUy_sub Q3]
          have hsub_Q : U_B.powerset.filter (fun S => Q3 (S ∩ U_y)) ⊆ U_B.powerset.filter Q3 := by
            intro S hS; have ⟨hSp, hQ⟩ := Finset.mem_filter.mp hS
            refine Finset.mem_filter.mpr ⟨hSp, lt_of_lt_of_le hQ ?_⟩
            exact_mod_cast unitIntervalConcentration_mono permPoissonAtomModel Finset.inter_subset_left
          calc ∑ S ∈ U_B.powerset.filter (fun S => Q3 (S ∩ U_y)), bernoulliWeight permPoissonAtomModel.prob U_B S
              ≤ ∑ S ∈ U_B.powerset.filter Q3, bernoulliWeight permPoissonAtomModel.prob U_B S :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun S _ _ =>
                  bernoulliWeight_nonneg permPoissonAtomModel.prob_nonneg
                    (fun a => (permPoissonAtomModel.prob_lt_one a).le) U_B S
            _ ≤ C_Δ * Real.exp (-c_Δ * (t / 2 - 1)) :=
                hconc B hB1 (t / 2 - 1) (by dsimp only [T0] at ht_small; linarith)
        calc (Bad3.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ)
            ≤ Real.exp 1 * (C_Δ * Real.exp (-c_Δ * (t / 2 - 1))) :=
              hBad3_le.trans (mul_le_mul_of_nonneg_left (hmarg.trans hbern_le) (Real.exp_pos 1).le)
          _ = Real.exp 1 * C_Δ * Real.exp c_Δ * Real.exp (-(c_Δ / 2) * t) := by
              rw [show -c_Δ * (t / 2 - 1) = c_Δ + -(c_Δ / 2) * t by ring, Real.exp_add]; ring
          _ ≤ Real.exp 1 * C_Δ * Real.exp c_Δ * Real.exp (-c0 * t) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : c0 ≤ c_Δ / 2 := le_trans (min_le_left _ _) (by linarith [min_le_right (1 / 16 : ℝ) (c_Δ / 4)])
              nlinarith
      -- Combine `Bad1 + Bad2 + Bad3`!
      have hcard_u :
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)).card : ℝ) ≤
          (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
        have h1 := (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have h1R : (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)).card : ℝ) ≤
            (Bad1.card : ℝ) + ((Bad2.card : ℝ) + (Bad3.card : ℝ)) := by exact_mod_cast h1
        linarith
      have hdiv_u :
          (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
            Real.exp t * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)).card : ℝ) /
            ((Nat.factorial N : ℕ) : ℝ) ≤
          (Bad1.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) +
          (Bad2.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) +
          (Bad3.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) := by
        rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hcard_u hfac_pos.le
      have hC_le : C_raw ≤ C0 := by dsimp only [C0]; linarith [le_max_right (Real.exp (c0 * T0)) C_raw]
      have hsum3 : (Bad1.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) +
          (Bad2.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) +
          (Bad3.card : ℝ) / ((Nat.factorial N : ℕ) : ℝ) ≤ C_raw * Real.exp (-c0 * t) := by
        dsimp only [C_raw]; linarith
      exact hdiv_u.trans (hsum3.trans (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le))

/-- **Tightness of `Δ_cyc(π) / (1 + log N)^(193/500)`** for uniform `π ∈ S_N`. -/
theorem permCycleDelta_tight :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 2 ≤ N →
      (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π =>
        K * (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) < (permCycleDelta N π : ℝ)).card : ℝ) /
        ((Nat.factorial N : ℕ) : ℝ) ≤ ε := by
  obtain ⟨C, hC, c, hc, htail⟩ := permCycleDelta_exp_tail
  intro ε hε
  let t : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨Real.exp t, Real.exp_pos t, fun N hN => ?_⟩
  have h1 := htail N hN t (le_max_left _ _)
  have hct : Real.log (C / ε) ≤ c * t := by
    have := (div_le_iff₀ hc).mp (le_max_right (0 : ℝ) (Real.log (C / ε) / c)); linarith
  have h2 : C * Real.exp (-c * t) ≤ ε := by
    calc C * Real.exp (-c * t)
        ≤ C * Real.exp (-Real.log (C / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
      _ = C * (C / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
      _ = ε := by field_simp
  exact h1.trans h2

/-- **Small Fractional Moments of `Δ_cyc(π)`** for uniform `π ∈ S_N`. -/
theorem permCycleDelta_small_moments :
    ∃ θ₀ > 0, ∃ C_θ > 0, ∀ (N : ℕ), 2 ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      (∑ π : Equiv.Perm (Fin N),
        ((permCycleDelta N π : ℝ) / (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500)) ^ θ) /
        ((Nat.factorial N : ℕ) : ℝ) ≤ C_θ := by
  obtain ⟨C, hC, c, hc, htail⟩ := permCycleDelta_exp_tail
  let θ₀ : ℝ := c / 2
  let C_θ : ℝ := 1 + C * Real.exp θ₀ / (1 - Real.exp (-θ₀))
  have h1e_pos : 0 < 1 - Real.exp (-θ₀) := by
    have : Real.exp (-θ₀) < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [θ₀]; linarith)
    linarith
  refine ⟨θ₀, by dsimp only [θ₀]; linarith, C_θ, by dsimp only [C_θ]; positivity, fun N hN θ hθ0 hθ => ?_⟩
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ) = ((Nat.factorial N : ℕ) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hL_pos : 0 < (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) :=
    Real.rpow_pos_of_pos (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))]) _
  have h1 := moment_le_of_exp_tail hne hL_pos hC hc hθ0 hθ (fun t ht => by rw [hcard]; exact htail N hN t ht)
  rw [hcard] at h1
  have h2 : 1 + C * Real.exp θ / (1 - Real.exp (-(c / 2))) ≤ C_θ := by
    dsimp only [C_θ, θ₀]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθ) hC.le) h1e_pos.le
    linarith
  exact h1.trans h2

/-- **Log-Expectation Upper Bound for `Δ_cyc(π)`** for uniform `π ∈ S_N`. -/
theorem permCycleDelta_log_expectation :
    ∃ C_log > 0, ∀ (N : ℕ), 2 ≤ N →
      (∑ π : Equiv.Perm (Fin N), Real.log (permCycleDelta N π : ℝ)) / ((Nat.factorial N : ℕ) : ℝ) ≤
        ((193 : ℝ) / 500) * Real.log (1 + Real.log (N : ℝ)) + C_log := by
  obtain ⟨C, hC, c, hc, htail⟩ := permCycleDelta_exp_tail
  let C_log : ℝ := (2 / c) * (1 + C * Real.exp (c / 2) / (1 - Real.exp (-(c / 2))))
  have h1e_pos : 0 < 1 - Real.exp (-(c / 2)) := by
    have : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨C_log, by dsimp only [C_log]; positivity, fun N hN => ?_⟩
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ) = ((Nat.factorial N : ℕ) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL_pos : 0 < (1 + Real.log (N : ℝ)) ^ ((193 : ℝ) / 500) := Real.rpow_pos_of_pos (by linarith) _
  have h1 := log_expectation_le_of_exp_tail hne (fun π _ => permCycleDelta_pos N π) hL_pos hC hc
    (fun t ht => by rw [hcard]; exact htail N hN t ht)
  rw [hcard, Real.log_rpow (by linarith)] at h1
  linarith

end EqualSumsRandomSets
