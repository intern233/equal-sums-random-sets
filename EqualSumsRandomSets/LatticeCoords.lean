import EqualSumsRandomSets.StrictEntropySummation

/-!
# Adapted-Basis Integer Coordinates, Slab Removal, and Fresh-Bin Hitting

Algebraic and combinatorial building blocks for Section 4 of `04_条件概率修补.pdf`
and `forest_lattice.md`:
- `topEnergy_eq_sum_stage`: for an adapted integral basis `B`, `topEnergy S = ∑ t, S.c (B.stage t).castSucc`.
- `coordsOfIntVec`, `coordsOfWord`: canonical integer `B`-coordinates modulo `⟨1⟩`,
  with uniqueness, quotient-injectivity, stage-support vanishing, and box bounds.
- `hasKEqualSums_of_zero_coords`: a nondegenerate word with zero `B`-coordinates yields
  `k` distinct equal-sum subsets.
- `slab_removal_card_ge`: removing coordinate slabs `|s t| ≤ η * N_t` preserves at least half of `L`.
- `fgkMeasure_fresh_hit_ge`: uniform lower bound `ρ > 0` for the fresh-bin hitting event on
  pairwise disjoint integer intervals `P_t, Q_t`.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## Dimension and energy identities for an `IntegralAdaptedBasis` -/

lemma two_le_k_of_flag {k r : ℕ} [NeZero r] (S : FlagSystem k r) : 2 ≤ k := by
  have hj0 : 0 < r := NeZero.pos r
  have hlt : S.V 0 < S.V (⟨0, hj0⟩ : Fin r).succ := S.hV_mono ⟨0, hj0⟩
  have hfr_lt : Module.finrank ℚ (S.V 0) < Module.finrank ℚ (S.V (⟨0, hj0⟩ : Fin r).succ) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfr_le : Module.finrank ℚ (S.V (⟨0, hj0⟩ : Fin r).succ) ≤ k := by
    have h1 := Submodule.finrank_le (S.V (⟨0, hj0⟩ : Fin r).succ)
    simpa [Module.finrank_fin_fun] using h1
  by_cases hk0 : k = 0
  · subst hk0; omega
  · have hfr0 : Module.finrank ℚ (S.V 0) = 1 := by
      rw [S.hV0]; exact finrank_diagSubspace (Nat.pos_of_ne_zero hk0)
    omega

/-- The stage subspace `S.V j.succ` has finrank `1 + #{t : Fin d | B.stage t ≤ j}`. -/
lemma finrank_stage_eq_adapted {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (j : Fin r) :
    Module.finrank ℚ (S.V j.succ) = 1 + (Finset.univ.filter (fun t : Fin d => B.stage t ≤ j)).card := by
  let idxType := Option {t : Fin d // B.stage t ≤ j}
  let v : idxType → (Fin k → ℚ) := fun o =>
    match o with
    | none => constOne k
    | some x => boolToRat (B.basis x.1)
  have hv_inj : Function.Injective (fun o : idxType => Option.map Subtype.val o) := by
    intro o₁ o₂ h
    cases o₁ <;> cases o₂ <;> simp at h ⊢
    exact congrArg some (Subtype.ext h)
  have hv_indep : LinearIndependent ℚ v := by
    have hcomp : v = Option.elim' (constOne k) (fun t => boolToRat (B.basis t)) ∘
        (fun o : idxType => Option.map Subtype.val o) := by
      funext o; cases o <;> rfl
    rw [hcomp]
    exact B.h_indep.comp _ hv_inj
  have hv_span : S.V j.succ = Submodule.span ℚ (Set.range v) := by
    rw [B.h_span j]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨t, ht⟩, rfl⟩
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t.1, t.2, rfl⟩
  rw [hv_span, finrank_span_eq_card hv_indep]
  rw [Fintype.card_option, Fintype.card_subtype]
  omega

lemma one_le_d_of_adapted {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) : 1 ≤ d := by
  have hk : 0 < k := by have := two_le_k_of_flag S; omega
  set jLast : Fin r := ⟨r - 1, by have := NeZero.pos r; omega⟩
  have hfr := finrank_stage_eq_adapted B jLast
  have hlt : Module.finrank ℚ (S.V 0) < Module.finrank ℚ (S.V jLast.succ) := by
    have h0 : S.V 0 < S.V (⟨0, NeZero.pos r⟩ : Fin r).succ := S.hV_mono ⟨0, NeZero.pos r⟩
    have hle : S.V (⟨0, NeZero.pos r⟩ : Fin r).succ ≤ S.V jLast.succ :=
      flag_V_monotone S (Nat.succ_le_succ (Nat.zero_le _))
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_lt_of_le h0 hle)
  have hfr0 : Module.finrank ℚ (S.V 0) = 1 := by rw [S.hV0]; exact finrank_diagSubspace hk
  have hcard_le : (Finset.univ.filter (fun t : Fin d => B.stage t ≤ jLast)).card ≤ d := by
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  omega

/-- For an adapted basis `B`, the dimension increment at stage `j` equals `#{t | B.stage t = j}`. -/
lemma topSubflag_dimInc_eq_adapted {k r d : ℕ} {S : FlagSystem k r} (hk : 0 < k)
    (B : IntegralAdaptedBasis S d) (j : Fin r) :
    S.topSubflag.dimInc j = (Finset.univ.filter (fun t : Fin d => B.stage t = j)).card := by
  unfold Subflag.dimInc FlagSystem.topSubflag
  rw [finrank_stage_eq_adapted B j]
  by_cases hj0 : j.1 = 0
  · have hEq : j.castSucc = 0 := Fin.ext hj0
    have hfr0 : Module.finrank ℚ (S.V 0) = 1 := by rw [S.hV0]; exact finrank_diagSubspace hk
    change 1 + (Finset.univ.filter (fun t : Fin d => B.stage t ≤ j)).card -
      Module.finrank ℚ (S.V j.castSucc) = (Finset.univ.filter (fun t : Fin d => B.stage t = j)).card
    rw [hEq, hfr0]
    have hf : Finset.univ.filter (fun t : Fin d => B.stage t ≤ j) =
        Finset.univ.filter (fun t : Fin d => B.stage t = j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [hf]; omega
  · set jp : Fin r := ⟨j.1 - 1, by omega⟩
    have hjp : jp.succ = j.castSucc := by ext; simp [jp]; omega
    rw [← hjp, finrank_stage_eq_adapted B jp]
    have hsplit : Finset.univ.filter (fun t : Fin d => B.stage t ≤ j) =
        Finset.univ.filter (fun t : Fin d => B.stage t ≤ jp) ∪
        Finset.univ.filter (fun t : Fin d => B.stage t = j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Fin.le_iff_val_le_val, Fin.ext_iff, jp]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun t : Fin d => B.stage t ≤ jp))
        (Finset.univ.filter (fun t : Fin d => B.stage t = j)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.ext_iff, jp] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]; omega

/-- For an adapted basis `B`, `topEnergy S = ∑ t : Fin d, S.c (B.stage t).castSucc`. -/
theorem topEnergy_eq_sum_stage {k r d : ℕ} {S : FlagSystem k r} (hk : 0 < k)
    (B : IntegralAdaptedBasis S d) :
    topEnergy S = ∑ t : Fin d, S.c (B.stage t).castSucc := by
  unfold topEnergy
  simp_rw [topSubflag_dimInc_eq_adapted hk B]
  have h1 : ∀ j : Fin r,
      S.c j.castSucc * ((Finset.univ.filter (fun t : Fin d => B.stage t = j)).card : ℝ) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin d => B.stage t = j), S.c (B.stage t).castSucc := by
    intro j
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (fun t _ => Finset.mem_univ (B.stage t))]

lemma rpow_topEnergy_eq_prod_stage {k r d : ℕ} {S : FlagSystem k r} (hk : 0 < k)
    (B : IntegralAdaptedBasis S d) {D : ℝ} (hD : 0 < D) :
    D ^ (topEnergy S) = ∏ t : Fin d, D ^ (S.c (B.stage t).castSucc) := by
  rw [topEnergy_eq_sum_stage hk B, Real.rpow_sum_of_pos hD]

/-! ## Canonical integer `B`-coordinates modulo `⟨1⟩` -/

/-- Uniqueness of rational coefficients in the adapted basis `{constOne} ∪ {boolToRat (B.basis t)}`. -/
lemma adapted_basis_eq_zero {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    {c0 : ℚ} {c : Fin d → ℚ}
    (hsum : ∀ i : Fin k, c0 + ∑ t : Fin d, c t * boolToRat (B.basis t) i = 0) :
    c0 = 0 ∧ ∀ t : Fin d, c t = 0 := by
  let f : Option (Fin d) → ℚ := Option.elim' c0 c
  have hcomb : ∑ o : Option (Fin d), f o • Option.elim' (constOne k) (fun t => boolToRat (B.basis t)) o = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option,
      f, Option.elim', constOne, mul_one]
    exact hsum i
  have h0 := Fintype.linearIndependent_iff.mp B.h_indep f hcomb
  exact ⟨h0 none, fun t => h0 (some t)⟩

/-- If two integer vectors `v₁, v₂` have `B`-expansions `(a0₁, a₁)` and `(a0₂, a₂)`,
then `v₁ - v₂ ∈ diagSubspace k` iff `a₁ = a₂`. -/
lemma adapted_coords_eq_iff_quotient_eq {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d)
    {v₁ v₂ : Fin k → ℤ} {a0₁ a0₂ : ℤ} {a₁ a₂ : Fin d → ℤ}
    (h₁ : ∀ i : Fin k, v₁ i = a0₁ + ∑ t : Fin d, a₁ t * boolToInt (B.basis t) i)
    (h₂ : ∀ i : Fin k, v₂ i = a0₂ + ∑ t : Fin d, a₂ t * boolToInt (B.basis t) i) :
    Submodule.Quotient.mk (p := diagSubspace k) (fun i => (v₁ i : ℚ)) =
      Submodule.Quotient.mk (p := diagSubspace k) (fun i => (v₂ i : ℚ)) ↔ a₁ = a₂ := by
  rw [Submodule.Quotient.eq]
  constructor
  · intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hzero : ∀ i : Fin k,
        (((a0₁ - a0₂ : ℤ) : ℚ) - c) +
          ∑ t : Fin d, ((a₁ t - a₂ t : ℤ) : ℚ) * boolToRat (B.basis t) i = 0 := by
      intro i
      have hci := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, constOne, mul_one, Pi.sub_apply] at hci
      have h1i : (v₁ i : ℚ) = (a0₁ : ℚ) + ∑ t : Fin d, (a₁ t : ℚ) * boolToRat (B.basis t) i := by
        have := congrArg (Int.cast (R := ℚ)) (h₁ i)
        push_cast at this
        simp_rw [boolToRat_eq_intCast]; exact this
      have h2i : (v₂ i : ℚ) = (a0₂ : ℚ) + ∑ t : Fin d, (a₂ t : ℚ) * boolToRat (B.basis t) i := by
        have := congrArg (Int.cast (R := ℚ)) (h₂ i)
        push_cast at this
        simp_rw [boolToRat_eq_intCast]; exact this
      have hsub : ((a0₁ - a0₂ : ℤ) : ℚ) - c +
          ∑ t : Fin d, ((a₁ t - a₂ t : ℤ) : ℚ) * boolToRat (B.basis t) i =
          (v₁ i : ℚ) - (v₂ i : ℚ) - c := by
        rw [h1i, h2i]
        push_cast
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hsub, ← hci, sub_self]
    have hcoeff := (adapted_basis_eq_zero B hzero).2
    funext t
    have ht : ((a₁ t - a₂ t : ℤ) : ℚ) = 0 := hcoeff t
    have hti : a₁ t - a₂ t = 0 := by exact_mod_cast ht
    omega
  · intro heq
    subst heq
    refine Submodule.mem_span_singleton.mpr ⟨((a0₁ - a0₂ : ℤ) : ℚ), ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, constOne, mul_one, Pi.sub_apply]
    have h1i := congrArg (Int.cast (R := ℚ)) (h₁ i)
    have h2i := congrArg (Int.cast (R := ℚ)) (h₂ i)
    push_cast at h1i h2i ⊢
    rw [h1i, h2i]; ring

/-- Any Boolean point in `S.V j.succ` has `B`-coordinates `c : Fin d → ℤ` with `|c t| ≤ 1`
and `c t = 0` whenever `j < B.stage t`. -/
lemma bool_coords_stage_support {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {j : Fin r} {b : Fin k → Bool}
    (hb : boolToRat b ∈ S.V j.succ) :
    ∃ (a0 : ℤ) (a : Fin d → ℤ),
      (∀ t : Fin d, |a t| ≤ 1) ∧
      (∀ t : Fin d, j < B.stage t → a t = 0) ∧
      ∀ i : Fin k, boolToInt b i = a0 + ∑ t : Fin d, a t * boolToInt (B.basis t) i := by
  have hb_top : boolToRat b ∈ S.V (Fin.last r) :=
    flag_V_monotone S (Fin.le_last j.succ) hb
  obtain ⟨a0, a, ha_bd, ha_eq⟩ := B.h_bool_coords b hb_top
  refine ⟨a0, a, ha_bd, ?_, ha_eq⟩
  -- Express `boolToRat b ∈ S.V j.succ` in the smaller span `insert constOne {basis t | B.stage t ≤ j}`!
  rw [B.h_span j] at hb
  have hmem_span : boolToRat b ∈ Submodule.span ℚ
      (Set.range (fun o : Option {t : Fin d // B.stage t ≤ j} =>
        match o with | none => constOne k | some x => boolToRat (B.basis x.1))) := by
    convert hb using 2
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨o, rfl⟩; cases o with | none => exact Or.inl rfl | some t => exact Or.inr ⟨t.1, t.2, rfl⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨t, ht⟩, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨g, hg⟩
  let c0 : ℚ := g none
  let c : Fin d → ℚ := fun t => if ht : B.stage t ≤ j then g (some ⟨t, ht⟩) else 0
  have hzero : ∀ i : Fin k,
      ((a0 : ℚ) - c0) + ∑ t : Fin d, ((a t : ℚ) - c t) * boolToRat (B.basis t) i = 0 := by
    intro i
    have hbi : boolToRat b i = (a0 : ℚ) + ∑ t : Fin d, (a t : ℚ) * boolToRat (B.basis t) i := by
      have := congrArg (Int.cast (R := ℚ)) (ha_eq i)
      push_cast at this
      rw [boolToRat_eq_intCast]; simp_rw [boolToRat_eq_intCast]; exact this
    have hgi : boolToRat b i = c0 + ∑ t : Fin d, c t * boolToRat (B.basis t) i := by
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
        constOne, mul_one] at hi
      rw [← hi]; dsimp only [c0, c]
      congr 1
      have h1 : (∑ x : {t : Fin d // B.stage t ≤ j}, g (some x) * boolToRat (B.basis x.1) i) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin d => B.stage t ≤ j),
            (if ht : B.stage t ≤ j then g (some ⟨t, ht⟩) else 0) * boolToRat (B.basis t) i := by
        refine Finset.sum_bij (fun (x : {t : Fin d // B.stage t ≤ j}) _ => x.1) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
        · intro _ _ _ _ heq; exact Subtype.ext heq
        · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
        · intro x _; simp [x.2]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : B.stage t ≤ j <;> simp [ht]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hcoeff := (adapted_basis_eq_zero B hzero).2
  intro t ht
  have hnot : ¬ B.stage t ≤ j := not_le.mpr ht
  have hct : c t = 0 := dif_neg hnot
  have h0 := hcoeff t
  rw [hct, sub_zero] at h0
  exact_mod_cast h0

/-- Integer weighted sum vector `∑_{a ∈ A} a * boolToInt (θ a) ∈ ℤ^k`. -/
def wordIntSum {k : ℕ} (A : Finset ℕ) (θ : A → (Fin k → Bool)) : Fin k → ℤ :=
  fun i => ∑ a : A, (a.1 : ℤ) * boolToInt (θ a) i

lemma wordIntSum_cast_eq_wordSum {k : ℕ} (A : Finset ℕ) (θ : A → (Fin k → Bool)) (i : Fin k) :
    ((wordIntSum A θ i : ℤ) : ℚ) = wordSum A θ i := by
  unfold wordIntSum wordSum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, boolToRat_eq_intCast]

/-- Canonical `B`-coordinates of any integer vector `v : Fin k → ℤ` in `S.V (Fin.last r)` (0 outside). -/
noncomputable def coordsOfIntVec {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    (v : Fin k → ℤ) : Fin d → ℤ :=
  if h : (fun i => (v i : ℚ)) ∈ S.V (Fin.last r) then
    Classical.choose (Classical.choose_spec (B.h_int_lattice v h))
  else 0

lemma coordsOfIntVec_spec {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    {v : Fin k → ℤ} (hv : (fun i => (v i : ℚ)) ∈ S.V (Fin.last r)) :
    ∃ a0 : ℤ, ∀ i : Fin k, v i = a0 + ∑ t : Fin d, coordsOfIntVec B v t * boolToInt (B.basis t) i := by
  unfold coordsOfIntVec
  rw [dif_pos hv]
  exact ⟨Classical.choose (B.h_int_lattice v hv),
    Classical.choose_spec (Classical.choose_spec (B.h_int_lattice v hv))⟩

lemma coordsOfIntVec_eq_of_expansion {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    {v : Fin k → ℤ} (hv : (fun i => (v i : ℚ)) ∈ S.V (Fin.last r))
    {a0 : ℤ} {a : Fin d → ℤ}
    (hexp : ∀ i : Fin k, v i = a0 + ∑ t : Fin d, a t * boolToInt (B.basis t) i) :
    coordsOfIntVec B v = a := by
  obtain ⟨b0, hb0⟩ := coordsOfIntVec_spec B hv
  exact (adapted_coords_eq_iff_quotient_eq B hb0 hexp).mp rfl

/-- Canonical `B`-coordinates of a word `θ : A → (Fin k → Bool)`. -/
noncomputable def coordsOfWord {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    (A : Finset ℕ) (θ : A → (Fin k → Bool)) : Fin d → ℤ :=
  coordsOfIntVec B (wordIntSum A θ)

lemma wordIntSum_mem_top {k r : ℕ} (S : FlagSystem k r) {A : Finset ℕ} {θ : A → (Fin k → Bool)}
    (hθ : ∀ a : A, boolToRat (θ a) ∈ S.V (Fin.last r)) :
    (fun i => (wordIntSum A θ i : ℚ)) ∈ S.V (Fin.last r) := by
  have hEq : (fun i => (wordIntSum A θ i : ℚ)) = wordSum A θ := by
    funext i; exact wordIntSum_cast_eq_wordSum A θ i
  rw [hEq]; unfold wordSum
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hθ a))

lemma coordsOfWord_eq_iff_wordClass_eq {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {A₁ A₂ : Finset ℕ}
    {θ₁ : A₁ → (Fin k → Bool)} {θ₂ : A₂ → (Fin k → Bool)}
    (h₁ : ∀ a : A₁, boolToRat (θ₁ a) ∈ S.V (Fin.last r))
    (h₂ : ∀ a : A₂, boolToRat (θ₂ a) ∈ S.V (Fin.last r)) :
    coordsOfWord B A₁ θ₁ = coordsOfWord B A₂ θ₂ ↔ wordClass A₁ θ₁ = wordClass A₂ θ₂ := by
  obtain ⟨a0₁, ha₁⟩ := coordsOfIntVec_spec B (wordIntSum_mem_top S h₁)
  obtain ⟨a0₂, ha₂⟩ := coordsOfIntVec_spec B (wordIntSum_mem_top S h₂)
  have hq₁ : wordClass A₁ θ₁ = Submodule.Quotient.mk (p := diagSubspace k) (fun i => (wordIntSum A₁ θ₁ i : ℚ)) := by
    unfold wordClass; congr 1; funext i; exact (wordIntSum_cast_eq_wordSum A₁ θ₁ i).symm
  have hq₂ : wordClass A₂ θ₂ = Submodule.Quotient.mk (p := diagSubspace k) (fun i => (wordIntSum A₂ θ₂ i : ℚ)) := by
    unfold wordClass; congr 1; funext i; exact (wordIntSum_cast_eq_wordSum A₂ θ₂ i).symm
  rw [hq₁, hq₂]
  exact (adapted_coords_eq_iff_quotient_eq B ha₁ ha₂).symm

/-- A nondegenerate word `θ` on `A ⊆ randomSet ω ∩ W` whose `B`-coordinates are `0`
yields `HasKEqualSums (randomSet ω ∩ (W : Set ℕ)) k`. -/
theorem hasKEqualSums_of_zero_coords {k r d : ℕ} {S : FlagSystem k r} (hk : 0 < k)
    (B : IntegralAdaptedBasis S d) {W A : Finset ℕ} {ω : ℕ → Bool}
    (hAW : ∀ a ∈ A, a ∈ randomSet ω ∩ (W : Set ℕ))
    {θ : A → (Fin k → Bool)} (hnd : IsNondegenerateWord A θ)
    (hcompat : ∀ a : A, boolToRat (θ a) ∈ S.V (Fin.last r))
    (hzero : coordsOfWord B A θ = 0) :
    HasKEqualSums (randomSet ω ∩ (W : Set ℕ)) k := by
  obtain ⟨a0, ha0⟩ := coordsOfIntVec_spec B (wordIntSum_mem_top S hcompat)
  have hconst : ∀ i : Fin k, wordIntSum A θ i = a0 := by
    intro i; have hi := ha0 i; change wordIntSum A θ i = a0 + ∑ t : Fin d, coordsOfWord B A θ t * _ at hi
    rw [hzero] at hi; simpa using hi
  let subOf (i : Fin k) : Finset ℕ :=
    A.filter (fun a => if ha : a ∈ A then θ ⟨a, ha⟩ i else false)
  have hsum_eq : ∀ i : Fin k, (((subOf i).sum id : ℕ) : ℤ) = wordIntSum A θ i := by
    intro i; unfold subOf wordIntSum
    rw [Finset.sum_filter, Nat.cast_sum]
    have h1 : (∑ a ∈ A, ((if (if ha : a ∈ A then θ ⟨a, ha⟩ i else false) = true then a else 0 : ℕ) : ℤ)) =
        ∑ a : A, (a.1 : ℤ) * boolToInt (θ a) i := by
      rw [← Finset.sum_attach A]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [a.2, ↓reduceDIte, boolToInt]
      cases θ a i <;> simp
    simpa [id] using h1
  have ha0_nn : 0 ≤ a0 := by
    have h0 := hsum_eq ⟨0, hk⟩
    rw [hconst] at h0; omega
  refine ⟨a0.toNat, Finset.univ.image subOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      by_contra hne
      obtain ⟨a, ha⟩ := hnd x y hne
      have hmem : a.1 ∈ subOf x ↔ a.1 ∈ subOf y := by rw [hxy]
      simp only [subOf, Finset.mem_filter, a.2, ↓reduceDIte, true_and] at hmem
      cases hx : θ a x <;> cases hy : θ a y <;> simp [hx, hy] at hmem ha
  · intro F hF
    rcases Finset.mem_image.mp hF with ⟨i, _, rfl⟩
    refine ⟨fun x hx => hAW x (Finset.mem_filter.mp hx).1, ?_⟩
    have h1 := hsum_eq i
    rw [hconst i] at h1
    omega

/-! ## Slab removal on `ℤ^d` -/

/-- Removing the `d` coordinate slabs `|s t| ≤ η * N t` from `L ⊆ ∏_t [-N t, N t]`
leaves at least `(c_low / 2) * ∏_t y t` points when `η` is small and `1 ≤ η * N t`. -/
theorem slab_removal_card_ge {d : ℕ}
    {y N : Fin d → ℝ} {c_low η K : ℝ}
    (hy : ∀ t, 0 < y t) (hN_eq : ∀ t, N t = K * y t)
    (hη_N : ∀ t, 1 ≤ η * N t) (hN1 : ∀ t, 1 ≤ N t)
    (hη_small : (d : ℝ) * η * (3 * K) ^ d ≤ c_low / 2)
    {L : Finset (Fin d → ℤ)}
    (hL_card : c_low * (∏ t : Fin d, y t) ≤ (L.card : ℝ))
    (hL_box : ∀ s ∈ L, ∀ t : Fin d, |(s t : ℝ)| ≤ N t) :
    (c_low / 2) * (∏ t : Fin d, y t) ≤
      ((L.filter (fun s => ∀ t : Fin d, η * N t < |(s t : ℝ)|)).card : ℝ) := by
  let slab (t : Fin d) : Finset (Fin d → ℤ) :=
    L.filter (fun s => |(s t : ℝ)| ≤ η * N t)
  have hslab_card : ∀ t : Fin d, ((slab t).card : ℝ) ≤ η * (3 * K) ^ d * ∏ t' : Fin d, y t' := by
    intro t
    let box (t' : Fin d) : Finset ℤ :=
      if t' = t then
        Finset.Icc (-(Nat.floor (η * N t) : ℤ)) (Nat.floor (η * N t) : ℤ)
      else
        Finset.Icc (-(Nat.floor (N t') : ℤ)) (Nat.floor (N t') : ℤ)
    have hsub : slab t ⊆ Fintype.piFinset box := by
      intro s hs
      have hsL : s ∈ L := (Finset.mem_filter.mp hs).1
      have hst : |(s t : ℝ)| ≤ η * N t := (Finset.mem_filter.mp hs).2
      refine Fintype.mem_piFinset.mpr (fun t' => ?_)
      dsimp only [box]
      by_cases hEq : t' = t
      · rw [if_pos hEq]; subst hEq
        have hfl_lt : |(s t' : ℝ)| < ((Nat.floor (η * N t') + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt hst (by push_cast; exact Nat.lt_floor_add_one _)
        have habs := abs_lt.mp hfl_lt
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h1 : (-(((Nat.floor (η * N t') + 1 : ℕ) : ℤ)) : ℝ) < (s t' : ℝ) := by
            push_cast at habs ⊢; linarith [habs.1]
          have h2 : -((Nat.floor (η * N t') + 1 : ℕ) : ℤ) < s t' := by exact_mod_cast h1
          omega
        · have h1 : (s t' : ℝ) < (((Nat.floor (η * N t') + 1 : ℕ) : ℤ) : ℝ) := by
            push_cast at habs ⊢; linarith [habs.2]
          have h2 : s t' < ((Nat.floor (η * N t') + 1 : ℕ) : ℤ) := by exact_mod_cast h1
          omega
      · rw [if_neg hEq]
        have hbd := hL_box s hsL t'
        have hfl_lt : |(s t' : ℝ)| < ((Nat.floor (N t') + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt hbd (by push_cast; exact Nat.lt_floor_add_one _)
        have habs := abs_lt.mp hfl_lt
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h1 : (-(((Nat.floor (N t') + 1 : ℕ) : ℤ)) : ℝ) < (s t' : ℝ) := by
            push_cast at habs ⊢; linarith [habs.1]
          have h2 : -((Nat.floor (N t') + 1 : ℕ) : ℤ) < s t' := by exact_mod_cast h1
          omega
        · have h1 : (s t' : ℝ) < (((Nat.floor (N t') + 1 : ℕ) : ℤ) : ℝ) := by
            push_cast at habs ⊢; linarith [habs.2]
          have h2 : s t' < ((Nat.floor (N t') + 1 : ℕ) : ℤ) := by exact_mod_cast h1
          omega
    have hcard_le : (slab t).card ≤ ∏ t' : Fin d, (box t').card := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [Fintype.card_piFinset]
    have hbox_le : ∀ t' : Fin d, ((box t').card : ℝ) ≤ if t' = t then 3 * η * N t' else 3 * N t' := by
      intro t'
      dsimp only [box]
      by_cases hEq : t' = t
      · rw [if_pos hEq, if_pos hEq]; subst hEq
        have hc : (Finset.Icc (-(Nat.floor (η * N t') : ℤ)) (Nat.floor (η * N t') : ℤ)).card =
            2 * Nat.floor (η * N t') + 1 := by
          rw [Int.card_Icc]; omega
        rw [hc]; push_cast
        have hfl := Nat.floor_le (le_trans (by norm_num) (hη_N t'))
        linarith [hη_N t']
      · rw [if_neg hEq, if_neg hEq]
        have hc : (Finset.Icc (-(Nat.floor (N t') : ℤ)) (Nat.floor (N t') : ℤ)).card =
            2 * Nat.floor (N t') + 1 := by
          rw [Int.card_Icc]; omega
        rw [hc]; push_cast
        have hfl := Nat.floor_le (le_trans (by norm_num) (hN1 t'))
        linarith [hN1 t']
    have hcast : ((slab t).card : ℝ) ≤ ∏ t' : Fin d, ((box t').card : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hcard_le
    refine le_trans hcast ?_
    calc (∏ t' : Fin d, ((box t').card : ℝ))
        ≤ ∏ t' : Fin d, (if t' = t then 3 * η * N t' else 3 * N t') :=
          Finset.prod_le_prod (fun t' _ => Nat.cast_nonneg _) (fun t' _ => hbox_le t')
      _ = ∏ t' : Fin d, ((if t' = t then η else 1) * (3 * N t')) := by
          refine Finset.prod_congr rfl (fun t' _ => by split_ifs <;> ring)
      _ = (∏ t' : Fin d, if t' = t then η else 1) * ∏ t' : Fin d, (3 * N t') :=
          Finset.prod_mul_distrib
      _ = η * ∏ t' : Fin d, (3 * K * y t') := by
          rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ t)]
          congr 1; refine Finset.prod_congr rfl (fun t' _ => by rw [hN_eq t']; ring)
      _ = η * (3 * K) ^ d * ∏ t' : Fin d, y t' := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  -- Now `L ⊆ L' ∪ ⋃_t slab t`, so `|L| ≤ |L'| + ∑_t |slab t|`!
  have hcov : L ⊆ L.filter (fun s => ∀ t : Fin d, η * N t < |(s t : ℝ)|) ∪
      Finset.univ.biUnion slab := by
    intro s hs
    by_cases hall : ∀ t : Fin d, η * N t < |(s t : ℝ)|
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hall⟩)
    · push Not at hall
      rcases hall with ⟨t, ht⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_filter.mpr ⟨hs, ht⟩⟩)
  have hcard_cov : L.card ≤ (L.filter (fun s => ∀ t : Fin d, η * N t < |(s t : ℝ)|)).card +
      ∑ t : Fin d, (slab t).card :=
    le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcard_r : (L.card : ℝ) ≤
      ((L.filter (fun s => ∀ t : Fin d, η * N t < |(s t : ℝ)|)).card : ℝ) +
      ∑ t : Fin d, ((slab t).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast hcard_cov
  have hsum_slabs : ∑ t : Fin d, ((slab t).card : ℝ) ≤
      (c_low / 2) * ∏ t' : Fin d, y t' := by
    calc ∑ t : Fin d, ((slab t).card : ℝ)
        ≤ ∑ _t : Fin d, (η * (3 * K) ^ d * ∏ t' : Fin d, y t') :=
          Finset.sum_le_sum (fun t _ => hslab_card t)
      _ = ((d : ℝ) * η * (3 * K) ^ d) * ∏ t' : Fin d, y t' := by simp; ring
      _ ≤ (c_low / 2) * ∏ t' : Fin d, y t' := by
          apply mul_le_mul_of_nonneg_right hη_small
          exact Finset.prod_nonneg (fun t _ => le_of_lt (hy t))
  linarith

/-! ## Fresh-bin hitting lower bound via pairwise disjoint singleton configurations -/

lemma exp_neg_two_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h := exp_neg_le_quadratic (x := 2 * u) (by linarith)
  have hrew : -(2 * u) = -2 * u := by ring
  rw [hrew] at h
  nlinarith

/-- Uniform lower bound on the probability of hitting some cancelling pair `(p, p + s)`
in pairwise disjoint fresh integer bins `P_t, Q_t`. -/
theorem fgkMeasure_fresh_hit_ge {d : ℕ}
    {P Q : Fin d → Finset ℕ} {L' : Finset (Fin d → ℤ)}
    {N : Fin d → ℝ} {η c_low K : ℝ}
    (hK : 0 < K) (hη : 0 < η) (hc : 0 < c_low)
    (hN_pos : ∀ t, 0 < N t)
    -- Disjointness of all `2 d` bins:
    (hPQ_disj : ∀ t₁ t₂ : Fin d, Disjoint (P t₁) (Q t₂))
    (hP_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hQ_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (Q t₁) (Q t₂))
    -- Integer size bounds in `P t` and `Q t`:
    (hP_bounds : ∀ t : Fin d, ∀ a ∈ P t, 2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t)
    (hQ_bounds : ∀ t : Fin d, ∀ a ∈ Q t, 2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t)
    (hPQ_card : ∀ t : Fin d, ((P t).card + (Q t).card : ℝ) ≤ 6 * N t)
    (hP_card_ge : ∀ t : Fin d, (η / 4) * N t ≤ ((P t).card : ℝ))
    (hL'_card : (c_low / 2) * (∏ t : Fin d, (N t / K)) ≤ (L'.card : ℝ))
    -- Cancellation landing in `Q t`:
    (hland : ∀ p : Fin d → ℕ, (∀ t, p t ∈ P t) → ∀ s ∈ L', ∀ t : Fin d,
      0 ≤ (p t : ℤ) + s t ∧ ((p t : ℤ) + s t).toNat ∈ Q t) :
    let U : Finset ℕ := (Finset.univ.biUnion P) ∪ (Finset.univ.biUnion Q)
    let H : (U → Bool) → Prop := fun f =>
      ∃ (p : Fin d → ℕ) (s : Fin d → ℤ),
        (∀ t, p t ∈ P t) ∧ s ∈ L' ∧
        (∀ t, ∀ hp : p t ∈ U, f ⟨p t, hp⟩ = true) ∧
        (∀ t, ∀ hq : ((p t : ℤ) + s t).toNat ∈ U, f ⟨((p t : ℤ) + s t).toNat, hq⟩ = true)
    (c_low / 2) * (η / (4 * K * (8 * (d : ℝ) + 6) ^ 2)) ^ d * Real.exp (-6 * (d : ℝ)) ≤
      (fgkMeasure {ω | H (U.restrict ω)}).toReal := by
  intro U H
  have hU_mem_P : ∀ t a, a ∈ P t → a ∈ U := fun t a ha =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ha⟩)
  have hU_mem_Q : ∀ t a, a ∈ Q t → a ∈ U := fun t a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ha⟩)
  have hU_ge2 : ∀ a ∈ U, 2 ≤ a := by
    intro a ha
    rcases Finset.mem_union.mp ha with hP | hQ
    · rcases Finset.mem_biUnion.mp hP with ⟨t, _, hat⟩; exact (hP_bounds t a hat).1
    · rcases Finset.mem_biUnion.mp hQ with ⟨t, _, hat⟩; exact (hQ_bounds t a hat).1
  -- Build the injective map `(p, s) ↦ f_{p, s} : U → Bool` on `P_prod × L'`!
  let Pprod : Finset (Fin d → ℕ) := Fintype.piFinset P
  let cfgOf (ps : (Fin d → ℕ) × (Fin d → ℤ)) : U → Bool := fun x =>
    decide (x.1 ∈ (Finset.univ.image ps.1) ∪ (Finset.univ.image (fun t => ((ps.1 t : ℤ) + ps.2 t).toNat)))
  have hcfg_H : ∀ ps ∈ Pprod ×ˢ L', H (cfgOf ps) := by
    intro ⟨p, s⟩ hps
    have hp : ∀ t, p t ∈ P t := Fintype.mem_piFinset.mp (Finset.mem_product.mp hps).1
    have hs : s ∈ L' := (Finset.mem_product.mp hps).2
    refine ⟨p, s, hp, hs, ?_, ?_⟩
    · intro t _
      simp only [cfgOf, decide_eq_true_eq]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    · intro t _
      simp only [cfgOf, decide_eq_true_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hcfg_inj : Set.InjOn cfgOf ((Pprod ×ˢ L' : Finset ((Fin d → ℕ) × (Fin d → ℤ))) : Set _) := by
    rintro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ heq
    have hp₁ : ∀ t, p₁ t ∈ P t := Fintype.mem_piFinset.mp (Finset.mem_product.mp h₁).1
    have hs₁ : s₁ ∈ L' := (Finset.mem_product.mp h₁).2
    have hp₂ : ∀ t, p₂ t ∈ P t := Fintype.mem_piFinset.mp (Finset.mem_product.mp h₂).1
    have hs₂ : s₂ ∈ L' := (Finset.mem_product.mp h₂).2
    have hp_eq : p₁ = p₂ := by
      funext t
      have hmem1 : cfgOf (p₁, s₁) ⟨p₁ t, hU_mem_P t _ (hp₁ t)⟩ = true := by
        simp only [cfgOf, decide_eq_true_eq]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [heq] at hmem1
      simp only [cfgOf, decide_eq_true_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hmem1
      rcases hmem1 with ⟨t', ht'⟩ | ⟨t', ht'⟩
      · by_cases htt' : t' = t
        · rw [← ht', htt']
        · exfalso; exact Finset.disjoint_left.mp (hP_disj t' t htt') (hp₂ t') (ht'.symm ▸ hp₁ t)
      · exfalso
        exact Finset.disjoint_left.mp (hPQ_disj t t') (hp₁ t) (ht'.symm ▸ (hland p₂ hp₂ s₂ hs₂ t').2)
    subst hp_eq
    congr 1; funext t
    set q₁ := ((p₁ t : ℤ) + s₁ t).toNat
    have hq₁_Q : q₁ ∈ Q t := (hland p₁ hp₁ s₁ hs₁ t).2
    have hmem1 : cfgOf (p₁, s₁) ⟨q₁, hU_mem_Q t _ hq₁_Q⟩ = true := by
      simp only [cfgOf, decide_eq_true_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    rw [heq] at hmem1
    simp only [cfgOf, decide_eq_true_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hmem1
    rcases hmem1 with ⟨t', ht'⟩ | ⟨t', ht'⟩
    · exfalso; exact Finset.disjoint_left.mp (hPQ_disj t' t) (hp₁ t') (ht'.symm ▸ hq₁_Q)
    · have htt' : t' = t := by
        by_contra hne
        exact Finset.disjoint_left.mp (hQ_disj t' t hne) (hland p₁ hp₁ s₂ hs₂ t').2 (ht'.symm ▸ hq₁_Q)
      rw [htt'] at ht'
      have hnn1 := (hland p₁ hp₁ s₁ hs₁ t).1
      have hnn2 := (hland p₁ hp₁ s₂ hs₂ t).1
      have hEqInt : ((p₁ t : ℤ) + s₂ t) = ((p₁ t : ℤ) + s₁ t) := by
        have := congrArg (Nat.cast (R := ℤ)) ht'
        rwa [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn1] at this
      omega
  -- Express `(fgkMeasure {ω | H (U.restrict ω)}).toReal` via `fgkMeasure_restrict_eq_sum`!
  rw [fgkMeasure_restrict_eq_sum U H]
  rw [ENNReal.toReal_sum (fun f _ => by
    split_ifs
    · exact ENNReal.prod_ne_top (fun x _ => by
        have hx0 : x.1 ≠ 0 := by have := hU_ge2 x.1 x.2; omega
        unfold fgkCoordProb; rw [if_neg hx0]; cases f x <;> simp [hx0])
    · exact ENNReal.zero_ne_top)]
  -- Lower bound the sum over `f : U → Bool` by the sum over `(Pprod ×ˢ L').image cfgOf`!
  have hsub_sum : ∑ f ∈ (Pprod ×ˢ L').image cfgOf,
        (∏ x : U, fgkCoordProbR x.1 (f x)) ≤
      ∑ f : U → Bool, (if H f then ∏ x : U, fgkCoordProb x.1 (f x) else 0).toReal := by
    have hsub : (Pprod ×ˢ L').image cfgOf ⊆ Finset.univ := Finset.subset_univ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg))
    refine Finset.sum_le_sum (fun f hf => ?_)
    rcases Finset.mem_image.mp hf with ⟨ps, hps, rfl⟩
    rw [if_pos (hcfg_H ps hps), ENNReal.toReal_prod]
    have hEq : ∀ x : U, (fgkCoordProb x.1 (cfgOf ps x)).toReal = fgkCoordProbR x.1 (cfgOf ps x) := by
      intro x
      have hx2 : 2 ≤ x.1 := hU_ge2 x.1 x.2
      unfold fgkCoordProb fgkCoordProbR
      have hx0 : x.1 ≠ 0 := by omega
      rw [if_neg hx0, if_neg hx0]
      cases cfgOf ps x with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1le : ((x.1 : ℝ≥0∞))⁻¹ ≤ 1 := by
          rw [ENNReal.inv_le_one]; exact_mod_cast (show 1 ≤ x.1 by omega)
        rw [ENNReal.toReal_sub_of_le h1le ENNReal.one_ne_top]
        simp
    simp_rw [hEq]; exact le_rfl
  refine le_trans ?_ hsub_sum
  rw [Finset.sum_image (fun x hx y hy h => hcfg_inj hx hy h)]
  -- Lower bound each term `∏ x : U, fgkCoordProbR x.1 (cfgOf ps x)`!
  have hterm_lb : ∀ ps ∈ Pprod ×ˢ L',
      (∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2) * Real.exp (-6 * (d : ℝ)) ≤
        ∏ x : U, fgkCoordProbR x.1 (cfgOf ps x) := by
    intro ⟨p, s⟩ hps
    have hp : ∀ t, p t ∈ P t := Fintype.mem_piFinset.mp (Finset.mem_product.mp hps).1
    have hs : s ∈ L' := (Finset.mem_product.mp hps).2
    let q (t : Fin d) : ℕ := ((p t : ℤ) + s t).toNat
    have hq : ∀ t, q t ∈ Q t := fun t => (hland p hp s hs t).2
    let S_on : Finset ℕ := (Finset.univ.image p) ∪ (Finset.univ.image q)
    have hS_sub : S_on ⊆ U := by
      intro a ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩; exact hU_mem_P t _ (hp t)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩; exact hU_mem_Q t _ (hq t)
    -- Rewrite product over `U` as `∏ a ∈ S_on, (a : ℝ)⁻¹ * ∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹)`!
    have hprod_split : ∏ x : U, fgkCoordProbR x.1 (cfgOf (p, s) x) =
        (∏ a ∈ S_on, (a : ℝ)⁻¹) * (∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹)) := by
      change ∏ x ∈ U.attach, fgkCoordProbR x.1 (cfgOf (p, s) x) = _
      have hrewrite : ∏ x ∈ U.attach, fgkCoordProbR x.1 (cfgOf (p, s) x) =
          ∏ a ∈ U, if a ∈ S_on then (a : ℝ)⁻¹ else 1 - (a : ℝ)⁻¹ := by
        rw [← Finset.prod_attach U (fun a => if a ∈ S_on then (a : ℝ)⁻¹ else 1 - (a : ℝ)⁻¹)]
        refine Finset.prod_congr rfl (fun x _ => ?_)
        have hx0 : x.1 ≠ 0 := by have := hU_ge2 x.1 x.2; omega
        unfold fgkCoordProbR cfgOf
        rw [if_neg hx0]
        by_cases hmem : x.1 ∈ S_on
        · simp [hmem, S_on, q]
        · simp [hmem, S_on, q]
      rw [hrewrite, Finset.prod_ite]
      have hf1 : U.filter (fun a => a ∈ S_on) = S_on := by
        ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
      have hf2 : U.filter (fun a => a ∉ S_on) = U \ S_on := by
        ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]
      rw [hf1, hf2]
    rw [hprod_split]
    -- Lower bound `∏ a ∈ S_on, (a : ℝ)⁻¹`:
    have hp_inj : Function.Injective p := fun t₁ t₂ heq => by
      by_contra hne; exact Finset.disjoint_left.mp (hP_disj t₁ t₂ hne) (hp t₁) (heq ▸ hp t₂)
    have hq_inj : Function.Injective q := fun t₁ t₂ heq => by
      by_contra hne; exact Finset.disjoint_left.mp (hQ_disj t₁ t₂ hne) (hq t₁) (heq ▸ hq t₂)
    have hPQ_im_disj : Disjoint (Finset.univ.image p) (Finset.univ.image q) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨t₂, _, h2⟩
      exact Finset.disjoint_left.mp (hPQ_disj t₁ t₂) (hp t₁) (h2 ▸ hq t₂)
    have hSon_lb : (∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2) ≤ ∏ a ∈ S_on, (a : ℝ)⁻¹ := by
      dsimp only [S_on]
      rw [Finset.prod_union hPQ_im_disj, Finset.prod_image (fun x _ y _ h => hp_inj h),
        Finset.prod_image (fun x _ y _ h => hq_inj h), ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun t _ => by have := hN_pos t; positivity) (fun t _ => ?_)
      have h1 : ((8 * (d : ℝ) + 6) * N t)⁻¹ ≤ (p t : ℝ)⁻¹ :=
        inv_anti₀ (by have := (hP_bounds t _ (hp t)).1; exact_mod_cast (show 0 < p t by omega)) (hP_bounds t _ (hp t)).2.2
      have h2 : ((8 * (d : ℝ) + 6) * N t)⁻¹ ≤ (q t : ℝ)⁻¹ :=
        inv_anti₀ (by have := (hQ_bounds t _ (hq t)).1; exact_mod_cast (show 0 < q t by omega)) (hQ_bounds t _ (hq t)).2.2
      rw [sq]
      exact mul_le_mul h1 h2 (by have := hN_pos t; positivity) (by positivity)
    -- Lower bound `∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹) ≥ ∏ a ∈ U, (1 - (a : ℝ)⁻¹) ≥ exp(-6 d)`!
    have hrest_lb : Real.exp (-6 * (d : ℝ)) ≤ ∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹) := by
      have hle1 : ∀ a ∈ U, 0 ≤ 1 - (a : ℝ)⁻¹ ∧ 1 - (a : ℝ)⁻¹ ≤ 1 := by
        intro a ha
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hU_ge2 a ha
        have hinv_pos : 0 ≤ (a : ℝ)⁻¹ := by positivity
        have hinv_le : (a : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact ⟨by linarith, by linarith⟩
      have hU_le_sdiff : ∏ a ∈ U, (1 - (a : ℝ)⁻¹) ≤ ∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹) := by
        rw [← Finset.prod_sdiff hS_sub]
        have hS1 : ∏ a ∈ S_on, (1 - (a : ℝ)⁻¹) ≤ 1 :=
          Finset.prod_le_one (fun a ha => (hle1 a (hS_sub ha)).1) (fun a ha => (hle1 a (hS_sub ha)).2)
        have hnn : 0 ≤ ∏ a ∈ U \ S_on, (1 - (a : ℝ)⁻¹) :=
          Finset.prod_nonneg (fun a ha => (hle1 a (Finset.sdiff_subset ha)).1)
        nlinarith
      refine le_trans ?_ hU_le_sdiff
      have hexp_term : ∀ a ∈ U, Real.exp (-2 * (a : ℝ)⁻¹) ≤ 1 - (a : ℝ)⁻¹ := by
        intro a ha
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hU_ge2 a ha
        have hinv_le : (a : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact exp_neg_two_le_one_sub (by positivity) hinv_le
      refine le_trans ?_ (Finset.prod_le_prod (fun a _ => le_of_lt (Real.exp_pos _)) hexp_term)
      rw [← Real.exp_sum, ← Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      -- Show `∑ a ∈ U, (a : ℝ)⁻¹ ≤ 3 * d`!
      have hharm_U : ∑ a ∈ U, (a : ℝ)⁻¹ ≤ 3 * (d : ℝ) := by
        have hU_sub : U = Finset.univ.biUnion (fun t : Fin d => P t ∪ Q t) := by
          ext a; simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact exists_or.symm
        have hdisj_PQ : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (fun t => P t ∪ Q t) := by
          intro t₁ _ t₂ _ hne
          change Disjoint (P t₁ ∪ Q t₁) (P t₂ ∪ Q t₂)
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hP_disj t₁ t₂ hne, hPQ_disj t₁ t₂⟩, ⟨(hPQ_disj t₂ t₁).symm, hQ_disj t₁ t₂ hne⟩⟩
        rw [hU_sub, Finset.sum_biUnion hdisj_PQ]
        calc ∑ t : Fin d, ∑ a ∈ P t ∪ Q t, (a : ℝ)⁻¹
            ≤ ∑ _t : Fin d, (3 : ℝ) := by
              refine Finset.sum_le_sum (fun t _ => ?_)
              have hterm_t : ∀ a ∈ P t ∪ Q t, (a : ℝ)⁻¹ ≤ (2 * N t)⁻¹ := by
                intro a ha
                apply inv_anti₀ (by linarith [hN_pos t])
                rcases Finset.mem_union.mp ha with h1 | h2
                · exact (hP_bounds t a h1).2.1
                · exact (hQ_bounds t a h2).2.1
              refine le_trans (Finset.sum_le_sum hterm_t) ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard_le : ((P t ∪ Q t).card : ℝ) ≤ ((P t).card + (Q t).card : ℝ) := by
                exact_mod_cast Finset.card_union_le (P t) (Q t)
              have h6 := hPQ_card t
              have hinv_nn : 0 ≤ (2 * N t)⁻¹ := by have := hN_pos t; positivity
              calc ((P t ∪ Q t).card : ℝ) * (2 * N t)⁻¹
                  ≤ (6 * N t) * (2 * N t)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hinv_nn
                _ = 3 := by field_simp [ne_of_gt (hN_pos t)]; ring
          _ = 3 * (d : ℝ) := by simp [mul_comm]
      linarith
    exact mul_le_mul hSon_lb hrest_lb (le_of_lt (Real.exp_pos _))
      (Finset.prod_nonneg (fun a _ => by positivity))
  refine le_trans ?_ (Finset.sum_le_sum hterm_lb)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
  -- Evaluate `Pprod.card ≥ ∏_t (η / 4 * N t)` and `L'.card ≥ (c_low / 2) * ∏_t (N t / K)`!
  have hPprod_ge : (∏ t : Fin d, ((η / 4) * N t)) ≤ (Pprod.card : ℝ) := by
    dsimp only [Pprod]; rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_le_prod (fun t _ => by have := hN_pos t; positivity) (fun t _ => hP_card_ge t)
  have hprod_N_cancel :
      (∏ t : Fin d, ((η / 4) * N t)) * ((c_low / 2) * (∏ t : Fin d, (N t / K))) *
        ((∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2) * Real.exp (-6 * (d : ℝ))) =
      (c_low / 2) * (η / (4 * K * (8 * (d : ℝ) + 6) ^ 2)) ^ d * Real.exp (-6 * (d : ℝ)) := by
    have hcomb : (∏ t : Fin d, ((η / 4) * N t)) * (∏ t : Fin d, (N t / K)) *
        (∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2) =
        (η / (4 * K * (8 * (d : ℝ) + 6) ^ 2)) ^ d := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hpt : ∀ t : Fin d,
          ((η / 4) * N t) * (N t / K) * ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2 =
          η / (4 * K * (8 * (d : ℝ) + 6) ^ 2) := by
        intro t
        have hNt : N t ≠ 0 := ne_of_gt (hN_pos t)
        have h8d : 8 * (d : ℝ) + 6 ≠ 0 := by positivity
        field_simp [hNt, h8d, ne_of_gt hK]
      simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (∏ t : Fin d, ((η / 4) * N t)) * ((c_low / 2) * (∏ t : Fin d, (N t / K))) *
          ((∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2) * Real.exp (-6 * (d : ℝ)))
        = (c_low / 2) * ((∏ t : Fin d, ((η / 4) * N t)) * (∏ t : Fin d, (N t / K)) *
            (∏ t : Fin d, ((8 * (d : ℝ) + 6) * N t)⁻¹ ^ 2)) * Real.exp (-6 * (d : ℝ)) := by ring
      _ = (c_low / 2) * (η / (4 * K * (8 * (d : ℝ) + 6) ^ 2)) ^ d * Real.exp (-6 * (d : ℝ)) := by
          rw [hcomb]
  rw [← hprod_N_cancel]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul hPprod_ge hL'_card
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun t _ => by have := hN_pos t; positivity)))
    (Nat.cast_nonneg _)

end EqualSumsRandomSets
