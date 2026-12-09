import EqualSumsRandomSets.LatticeWindows

/-!
# Fresh-Bin Cancellation, Contraction, and Main Lower-Bound Transfer (`04_条件概率修补.pdf` §4)

Proves `strict_entropy_implies_le_beta`: any `FlagSystem` satisfying
`StrictEntropyCondition` and admitting an `IntegralAdaptedBasis` satisfies
`S.c (Fin.last r) ≤ beta k`.
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## Fresh disjoint integer bins `freshP` and `freshQ` -/

noncomputable def freshP {d : ℕ} (N : Fin d → ℝ) (η : ℝ) (t : Fin d) : Finset ℕ :=
  Finset.Icc (Nat.ceil (((8 * t.1 + 4 : ℕ) : ℝ) * N t))
    (Nat.floor ((((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t))

noncomputable def freshQ {d : ℕ} (N : Fin d → ℝ) (η : ℝ) (t : Fin d) : Finset ℕ :=
  (Finset.Icc (Nat.ceil (((8 * t.1 + 2 : ℕ) : ℝ) * N t))
    (Nat.floor (((8 * t.1 + 6 : ℕ) : ℝ) * N t))) \ freshP N η t

lemma freshP_bds {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hη0 : 0 < η) (hN : ∀ t, 0 < N t)
    (t : Fin d) {a : ℕ} (ha : a ∈ freshP N η t) :
    ((8 * t.1 + 4 : ℕ) : ℝ) * N t ≤ (a : ℝ) ∧
    (a : ℝ) ≤ (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t := by
  rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
  exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast h1),
    le_trans (by exact_mod_cast h2) (Nat.floor_le (mul_nonneg (by positivity) (le_of_lt (hN t))))⟩

lemma freshQ_bds {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hN : ∀ t, 0 < N t)
    (t : Fin d) {a : ℕ} (ha : a ∈ freshQ N η t) :
    ((8 * t.1 + 2 : ℕ) : ℝ) * N t ≤ (a : ℝ) ∧
    (a : ℝ) ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t := by
  rcases Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1 with ⟨h1, h2⟩
  exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast h1),
    le_trans (by exact_mod_cast h2) (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hN t))))⟩

lemma freshP_bounds {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hN1 : ∀ t, 1 ≤ N t) (t : Fin d) {a : ℕ} (ha : a ∈ freshP N η t) :
    2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t := by
  have hN : ∀ t', 0 < N t' := fun t' => lt_of_lt_of_le (by norm_num) (hN1 t')
  have ⟨h1, h2⟩ := freshP_bds hη0 hN t ha
  have ht_le : (t.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt t.2
  have h2N : 2 * N t ≤ (a : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) t.1]) (le_of_lt (hN t))) h1
  have h2a : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ (a : ℝ) by linarith [hN1 t])
  have hhi : (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t :=
    le_trans h2 (mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN t)))
  exact ⟨h2a, h2N, hhi⟩

lemma freshQ_bounds {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hN1 : ∀ t, 1 ≤ N t)
    (t : Fin d) {a : ℕ} (ha : a ∈ freshQ N η t) :
    2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t := by
  have hN : ∀ t', 0 < N t' := fun t' => lt_of_lt_of_le (by norm_num) (hN1 t')
  have ⟨h1, h2⟩ := freshQ_bds hN t ha
  have ht_le : (t.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt t.2
  have h2N : 2 * N t ≤ (a : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) t.1]) (le_of_lt (hN t))) h1
  have h2a : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ (a : ℝ) by linarith [hN1 t])
  have hhi : (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t :=
    le_trans h2 (mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN t)))
  exact ⟨h2a, h2N, hhi⟩

lemma freshP_card_ge {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hη0 : 0 < η) (hN : ∀ t, 0 < N t)
    (h8η : ∀ t, 8 / η ≤ N t) (t : Fin d) :
    (η / 4) * N t ≤ ((freshP N η t).card : ℝ) := by
  unfold freshP
  set a := Nat.ceil (((8 * t.1 + 4 : ℕ) : ℝ) * N t)
  set b := Nat.floor ((((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t)
  have ha : (a : ℝ) < ((8 * t.1 + 4 : ℕ) : ℝ) * N t + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hN t)))
  have hb : (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t - 1 < (b : ℝ) := by
    linarith [Nat.lt_floor_add_one ((((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t)]
  have hηN : 8 ≤ η * N t := by
    have := mul_le_mul_of_nonneg_left (h8η t) (le_of_lt hη0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hη0)] at this
  have hdiff : (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t - ((8 * t.1 + 4 : ℕ) : ℝ) * N t = (η / 2) * N t := by ring
  have hab : a ≤ b + 1 := by
    have : (a : ℝ) < (b : ℝ) + 1 := by linarith
    have : a < b + 1 := by exact_mod_cast this
    omega
  rw [Nat.card_Icc, Nat.cast_sub hab]; push_cast; linarith

lemma freshPQ_card_le {d : ℕ} {N : Fin d → ℝ} {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hN1 : ∀ t, 1 ≤ N t) (t : Fin d) :
    ((freshP N η t).card + (freshQ N η t).card : ℝ) ≤ 6 * N t := by
  have hN : ∀ t', 0 < N t' := fun t' => lt_of_lt_of_le (by norm_num) (hN1 t')
  have hdisj : Disjoint (freshP N η t) (freshQ N η t) := Finset.disjoint_sdiff
  have hsub : freshP N η t ∪ freshQ N η t ⊆ Finset.Icc (Nat.ceil (((8 * t.1 + 2 : ℕ) : ℝ) * N t))
      (Nat.floor (((8 * t.1 + 6 : ℕ) : ℝ) * N t)) := by
    intro a ha
    rcases Finset.mem_union.mp ha with hP | hQ
    · have ⟨l, u⟩ := freshP_bds hη0 hN t hP
      refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
      · exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN t))) l
      · exact le_trans u (mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN t)))
    · exact (Finset.mem_sdiff.mp hQ).1
  have hle : (freshP N η t).card + (freshQ N η t).card ≤
      (Finset.Icc (Nat.ceil (((8 * t.1 + 2 : ℕ) : ℝ) * N t))
        (Nat.floor (((8 * t.1 + 6 : ℕ) : ℝ) * N t))).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
  have hcard_r : ((freshP N η t).card + (freshQ N η t).card : ℝ) ≤
      ((Finset.Icc (Nat.ceil (((8 * t.1 + 2 : ℕ) : ℝ) * N t))
        (Nat.floor (((8 * t.1 + 6 : ℕ) : ℝ) * N t))).card : ℝ) := by exact_mod_cast hle
  refine le_trans hcard_r ?_
  rw [Nat.card_Icc]
  set a := Nat.ceil (((8 * t.1 + 2 : ℕ) : ℝ) * N t)
  set b := Nat.floor (((8 * t.1 + 6 : ℕ) : ℝ) * N t)
  have ha : ((8 * t.1 + 2 : ℕ) : ℝ) * N t ≤ (a : ℝ) := Nat.le_ceil _
  have hb : (b : ℝ) ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hN t)))
  have hdiff : ((8 * t.1 + 6 : ℕ) : ℝ) * N t - ((8 * t.1 + 2 : ℕ) : ℝ) * N t = 4 * N t := by push_cast; ring
  by_cases hab : a ≤ b + 1
  · rw [Nat.cast_sub hab]; push_cast; linarith [hN1 t]
  · have h0 : b + 1 - a = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0]; simp; linarith [hN t]

lemma boolToRat_not {k : ℕ} (b : Fin k → Bool) :
    boolToRat (fun x => !(b x)) = constOne k - boolToRat b := by
  ext x; simp only [boolToRat, constOne, Pi.sub_apply]
  rcases Bool.eq_false_or_eq_true (b x) with hb | hb <;> simp [hb]

lemma boolToInt_not {k : ℕ} (b : Fin k → Bool) (x : Fin k) :
    boolToInt (fun y => !(b y)) x = 1 - boolToInt b x := by
  unfold boolToInt
  rcases Bool.eq_false_or_eq_true (b x) with hb | hb <;> simp [hb]

lemma basis_mem_stage {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d) (t : Fin d) :
    boolToRat (B.basis t) ∈ S.V (B.stage t).succ := by
  rw [B.h_span (B.stage t)]
  refine Submodule.subset_span ?_
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  exact Or.inr ⟨t, le_rfl, rfl⟩

lemma not_basis_mem_stage {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d) (t : Fin d) :
    boolToRat (fun x => !(B.basis t x)) ∈ S.V (B.stage t).succ := by
  rw [boolToRat_not]
  have h1 : constOne k ∈ S.V (B.stage t).succ := by
    rw [B.h_span (B.stage t)]
    exact Submodule.subset_span (Set.mem_insert _ _)
  exact Submodule.sub_mem _ h1 (basis_mem_stage B t)

/-- Deterministic cancellation: hitting `p t ∈ P t` and `q t = (p t + s t).toNat ∈ Q t`
in `stepWin (i + 1) \ stepWin i` for some `s ∈ stepLattice i` places `0` in `stepLattice (i + 1)`. -/
theorem zero_mem_stepLattice_of_fresh_hit {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {κ D : ℝ} (hD : 1 < D) (hκ0 : 0 < κ) (i : ℕ)
    {ω : ℕ → Bool} {s : Fin d → ℤ} (hs : s ∈ stepLattice S B κ D i ω)
    {p : Fin d → ℕ} {P Q : Fin d → Finset ℕ}
    (hPQ_disj : ∀ t₁ t₂ : Fin d, Disjoint (P t₁) (Q t₂))
    (hP_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hQ_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (Q t₁) (Q t₂))
    (hP_win : ∀ t : Fin d, P t ⊆ stageWin S κ D (i + 1) (B.stage t))
    (hQ_win : ∀ t : Fin d, Q t ⊆ stageWin S κ D (i + 1) (B.stage t))
    (hP_fresh : ∀ t : Fin d, Disjoint (stepWin S κ D i) (P t))
    (hQ_fresh : ∀ t : Fin d, Disjoint (stepWin S κ D i) (Q t))
    (hp_mem : ∀ t : Fin d, p t ∈ P t)
    (hq_nn : ∀ t : Fin d, 0 ≤ (p t : ℤ) + s t)
    (hq_mem : ∀ t : Fin d, ((p t : ℤ) + s t).toNat ∈ Q t)
    (hp_on : ∀ t : Fin d, ω (p t) = true)
    (hq_on : ∀ t : Fin d, ω ((p t : ℤ) + s t).toNat = true) :
    0 ∈ stepLattice S B κ D (i + 1) ω := by
  let q (t : Fin d) : ℕ := ((p t : ℤ) + s t).toNat
  let A₁ := stepSet S κ D i ω
  let A₂ := stepSet S κ D (i + 1) ω
  rcases Finset.mem_image.mp hs with ⟨θ, hθ, hcoords⟩
  have hθ_nd : IsNondegenerateWord A₁ θ := (Finset.mem_filter.mp hθ).2.1
  have hθ_comp : IsStageCompat S (winStage S κ D i) A₁ θ := (Finset.mem_filter.mp hθ).2.2
  have hAsub : A₁ ⊆ A₂ := Finset.filter_subset_filter _ (stepWin_mono S hD hκ0 (Nat.le_succ i))
  have hp_inj : Function.Injective p := fun t₁ t₂ h => by
    by_contra hne
    have h1 := hp_mem t₁; rw [h] at h1
    exact Finset.disjoint_left.mp (hP_disj t₁ t₂ hne) (hp_mem t₁) (h ▸ hp_mem t₂)
  have hq_inj : Function.Injective q := fun t₁ t₂ h => by
    by_contra hne
    have h1 : q t₁ ∈ Q t₁ := hq_mem t₁
    have h2 : q t₂ ∈ Q t₂ := hq_mem t₂
    rw [h] at h1
    exact Finset.disjoint_left.mp (hQ_disj t₁ t₂ hne) h1 h2
  have hp_A₂ : ∀ t, p t ∈ A₂ := fun t =>
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B.stage t, Finset.mem_univ _, hP_win t (hp_mem t)⟩, hp_on t⟩
  have hq_A₂ : ∀ t, q t ∈ A₂ := fun t =>
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B.stage t, Finset.mem_univ _, hQ_win t (hq_mem t)⟩, hq_on t⟩
  have hp_not_A₁ : ∀ t, p t ∉ A₁ := fun t h =>
    Finset.disjoint_left.mp (hP_fresh t) (Finset.mem_filter.mp h).1 (hp_mem t)
  have hq_not_A₁ : ∀ t, q t ∉ A₁ := fun t h =>
    Finset.disjoint_left.mp (hQ_fresh t) (Finset.mem_filter.mp h).1 (hq_mem t)
  have hp_ne_q : ∀ t₁ t₂, p t₁ ≠ q t₂ := fun t₁ t₂ h => by
    have h1 : p t₁ ∈ P t₁ := hp_mem t₁
    have h2 : q t₂ ∈ Q t₂ := hq_mem t₂
    rw [h] at h1
    exact Finset.disjoint_left.mp (hPQ_disj t₁ t₂) h1 h2
  let θ' : A₂ → (Fin k → Bool) := fun a =>
    if ha : a.1 ∈ A₁ then θ ⟨a.1, ha⟩
    else if hp : ∃ t : Fin d, a.1 = p t then B.basis (Classical.choose hp)
    else if hq : ∃ t : Fin d, a.1 = q t then fun x => !(B.basis (Classical.choose hq) x)
    else fun _ => false
  have hθ'_A₁ : ∀ a : A₁, θ' ⟨a.1, hAsub a.2⟩ = θ a := fun a => by
    dsimp only [θ']; rw [dif_pos a.2]
  have hθ'_p : ∀ t : Fin d, θ' ⟨p t, hp_A₂ t⟩ = B.basis t := by
    intro t; dsimp only [θ']
    have hex : ∃ t' : Fin d, p t = p t' := ⟨t, rfl⟩
    rw [dif_neg (hp_not_A₁ t), dif_pos hex]
    have hc : Classical.choose hex = t := hp_inj (Classical.choose_spec hex).symm
    rw [hc]
  have hθ'_q : ∀ t : Fin d, θ' ⟨q t, hq_A₂ t⟩ = fun x => !(B.basis t x) := by
    intro t; dsimp only [θ']
    have hnotp : ¬∃ t' : Fin d, q t = p t' := by rintro ⟨t', ht'⟩; exact hp_ne_q t' t ht'.symm
    have hex : ∃ t' : Fin d, q t = q t' := ⟨t, rfl⟩
    rw [dif_neg (hq_not_A₁ t), dif_neg hnotp, dif_pos hex]
    have hc : Classical.choose hex = t := hq_inj (Classical.choose_spec hex).symm
    rw [hc]
  have hnd' : IsNondegenerateWord A₂ θ' := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hθ_nd x y hxy
    exact ⟨⟨a.1, hAsub a.2⟩, by rw [hθ'_A₁ a]; exact ha⟩
  have hcomp' : IsStageCompat S (winStage S κ D (i + 1)) A₂ θ' := by
    intro a
    by_cases ha : a.1 ∈ A₁
    · have hEq : θ' a = θ ⟨a.1, ha⟩ := by dsimp only [θ']; rw [dif_pos ha]
      rw [hEq, winStage_mono_eq hD hκ0 (Nat.le_succ i) (Finset.mem_filter.mp ha).1]
      exact hθ_comp ⟨a.1, ha⟩
    · by_cases hp : ∃ t : Fin d, a.1 = p t
      · rcases hp with ⟨t, ht⟩
        have haEq : a = ⟨p t, hp_A₂ t⟩ := Subtype.ext ht
        rw [haEq, hθ'_p t, winStage_eq_of_mem hD hκ0 (hP_win t (hp_mem t))]
        exact basis_mem_stage B t
      · by_cases hq : ∃ t : Fin d, a.1 = q t
        · rcases hq with ⟨t, ht⟩
          have haEq : a = ⟨q t, hq_A₂ t⟩ := Subtype.ext ht
          rw [haEq, hθ'_q t, winStage_eq_of_mem hD hκ0 (hQ_win t (hq_mem t))]
          exact not_basis_mem_stage B t
        · have hEq : θ' a = fun _ => false := by dsimp only [θ']; rw [dif_neg ha, dif_neg hp, dif_neg hq]
          rw [hEq]
          have h0 : boolToRat (fun _ : Fin k => false) = 0 := by ext x; simp [boolToRat]
          rw [h0]; exact Submodule.zero_mem _
  have hcoords_zero : coordsOfWord B A₂ θ' = 0 := by
    have htop1 : (fun x => (wordIntSum A₁ θ x : ℚ)) ∈ S.V (Fin.last r) :=
      wordIntSum_mem_top S (fun a => flag_V_monotone S (Fin.le_last _) (hθ_comp a))
    have htop2 : (fun x => (wordIntSum A₂ θ' x : ℚ)) ∈ S.V (Fin.last r) :=
      wordIntSum_mem_top S (fun a => flag_V_monotone S (Fin.le_last _) (hcomp' a))
    obtain ⟨a0, ha0⟩ := coordsOfIntVec_spec B htop1
    change ∀ x : Fin k, wordIntSum A₁ θ x = a0 + ∑ t : Fin d, coordsOfWord B A₁ θ t * boolToInt (B.basis t) x at ha0
    rw [hcoords] at ha0
    refine coordsOfIntVec_eq_of_expansion B htop2 (a0 := a0 + ∑ t : Fin d, (q t : ℤ)) (a := 0) (fun x => ?_)
    let P_im := Finset.univ.image p
    let Q_im := Finset.univ.image q
    let U_all := A₁ ∪ P_im ∪ Q_im
    have hU_sub : U_all ⊆ A₂ := by
      intro a ha
      rcases Finset.mem_union.mp ha with h1 | hQ
      · rcases Finset.mem_union.mp h1 with hA | hP
        · exact hAsub hA
        · rcases Finset.mem_image.mp hP with ⟨t, _, rfl⟩; exact hp_A₂ t
      · rcases Finset.mem_image.mp hQ with ⟨t, _, rfl⟩; exact hq_A₂ t
    have hdisj1 : Disjoint A₁ P_im := by
      rw [Finset.disjoint_left]; intro a ha hP
      rcases Finset.mem_image.mp hP with ⟨t, _, rfl⟩; exact hp_not_A₁ t ha
    have hdisj2 : Disjoint (A₁ ∪ P_im) Q_im := by
      rw [Finset.disjoint_left]; intro a ha hQ
      rcases Finset.mem_image.mp hQ with ⟨t, _, rfl⟩
      rcases Finset.mem_union.mp ha with hA | hP
      · exact hq_not_A₁ t hA
      · rcases Finset.mem_image.mp hP with ⟨t', _, ht'⟩; exact hp_ne_q t' t ht'
    let term (a : ℕ) : ℤ := if ha : a ∈ A₂ then (a : ℤ) * boolToInt (θ' ⟨a, ha⟩) x else 0
    have hsum_A₂ : wordIntSum A₂ θ' x = ∑ a ∈ A₂, term a := by
      unfold wordIntSum
      rw [← Finset.sum_attach A₂]
      refine Finset.sum_congr rfl (fun a _ => by simp [term, a.2])
    have hsum_U : ∑ a ∈ A₂, term a = ∑ a ∈ U_all, term a := by
      refine (Finset.sum_subset hU_sub (fun a ha₂ haU => ?_)).symm
      dsimp only [term]; rw [dif_pos ha₂]
      have ha1 : a ∉ A₁ := fun h => haU (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hap : ¬∃ t, a = p t := fun ⟨t, ht⟩ => haU (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht.symm⟩)))
      have haq : ¬∃ t, a = q t := fun ⟨t, ht⟩ => haU
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht.symm⟩))
      have hfalse : θ' ⟨a, ha₂⟩ = fun _ => false := by dsimp only [θ']; rw [dif_neg ha1, dif_neg hap, dif_neg haq]
      rw [hfalse]; simp [boolToInt]
    rw [hsum_A₂, hsum_U]
    dsimp only [U_all]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hA₁_val : ∑ a ∈ A₁, term a = wordIntSum A₁ θ x := by
      unfold wordIntSum; rw [← Finset.sum_attach A₁]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only [term]; rw [dif_pos (hAsub a.2), hθ'_A₁ a]
    have hP_val : ∑ a ∈ P_im, term a = ∑ t : Fin d, (p t : ℤ) * boolToInt (B.basis t) x := by
      dsimp only [P_im]; rw [Finset.sum_image (fun x _ y _ h => hp_inj h)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      dsimp only [term]; rw [dif_pos (hp_A₂ t), hθ'_p t]
    have hQ_val : ∑ a ∈ Q_im, term a = ∑ t : Fin d, (q t : ℤ) * (1 - boolToInt (B.basis t) x) := by
      dsimp only [Q_im]; rw [Finset.sum_image (fun x _ y _ h => hq_inj h)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      dsimp only [term]; rw [dif_pos (hq_A₂ t), hθ'_q t, boolToInt_not]
    rw [hA₁_val, hP_val, hQ_val, ha0]
    have hcancel : ∀ t : Fin d,
        s t * boolToInt (B.basis t) x + (p t : ℤ) * boolToInt (B.basis t) x +
          (q t : ℤ) * (1 - boolToInt (B.basis t) x) = (q t : ℤ) := by
      intro t
      have hqeq : (q t : ℤ) = (p t : ℤ) + s t := Int.toNat_of_nonneg (hq_nn t)
      rw [hqeq]; ring
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    calc a0 + ∑ t : Fin d, s t * boolToInt (B.basis t) x +
          ∑ t : Fin d, (p t : ℤ) * boolToInt (B.basis t) x +
          ∑ t : Fin d, (q t : ℤ) * (1 - boolToInt (B.basis t) x)
        = a0 + ∑ t : Fin d, (s t * boolToInt (B.basis t) x +
            (p t : ℤ) * boolToInt (B.basis t) x +
            (q t : ℤ) * (1 - boolToInt (B.basis t) x)) := by
          simp_rw [Finset.sum_add_distrib]; ring
      _ = a0 + ∑ t : Fin d, (q t : ℤ) := by rw [Finset.sum_congr rfl (fun t _ => hcancel t)]
  have hmem_filt : θ' ∈ Finset.univ.filter (fun ψ : A₂ → (Fin k → Bool) =>
      IsNondegenerateWord A₂ ψ ∧ IsStageCompat S (winStage S κ D (i + 1)) A₂ ψ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd', hcomp'⟩
  rw [← hcoords_zero]
  exact Finset.mem_image_of_mem _ hmem_filt

/-! ## Standalone one-step contraction theorem -/

/-- One amplification step: given the scale-separation inequalities at step `i`,
the failure probability `p(i) = ℙ(0 ∉ stepLattice i)` contracts via
`p(i + 1) ≤ (1 - ρ) * p(i) + 2 * ρ * δ`. -/
theorem one_step_contraction {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (hk : 0 < k)
    {h κ δ c_low η ρ D : ℝ} (i : ℕ)
    (hD : 1 < D) (hh : 0 < h) (hh_2w : ∀ j : Fin r, 2 * h < S.width j)
    (hκ0 : 0 < κ) (hκ_h : κ ≤ h / 2) (hκ_half : κ ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ_quarter : δ ≤ 1 / 4)
    (hc_low : 0 < c_low) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hη_small : (d : ℝ) * η * (3 * ((r : ℝ) / δ)) ^ d ≤ c_low / 2)
    (hρ0 : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hρ_le_raw : ρ ≤ (c_low / 2) * (η / (4 * ((r : ℝ) / δ) * (8 * (d : ℝ) + 6) ^ 2)) ^ d *
      Real.exp (-6 * (d : ℝ)))
    (hmany_i : MeasurableSet {ω | c_low * (stepScale D κ i) ^ (topEnergy S) ≤
        ((nondegSumClasses S (elemStage S h (stepScale D κ i))
          (retainedSet S h (stepScale D κ i) ω)).card : ℝ)} ∧
      1 - δ ≤ (fgkMeasure {ω | c_low * (stepScale D κ i) ^ (topEnergy S) ≤
        ((nondegSumClasses S (elemStage S h (stepScale D κ i))
          (retainedSet S h (stepScale D κ i) ω)).card : ℝ)}).toReal)
    (h8η_le_N : ∀ t : Fin d, 8 / η ≤ ((r : ℝ) / δ) * (stepScale D κ i) ^ (S.c (B.stage t).castSucc))
    (htop_fresh : ∀ t : Fin d,
      (8 * (d : ℝ) + 6) * (((r : ℝ) / δ) * (stepScale D κ i) ^ (S.c (B.stage t).castSucc)) ≤
        (stepScale D κ (i + 1)) ^ (S.c (B.stage t).castSucc)) :
    (fgkMeasure {ω | (0 : Fin d → ℤ) ∉ stepLattice S B κ D (i + 1) ω}).toReal ≤
      (1 - ρ) * (fgkMeasure {ω | (0 : Fin d → ℤ) ∉ stepLattice S B κ D i ω}).toReal +
        2 * ρ * δ := by
  have hDpos : 0 < D := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hh_w : ∀ j : Fin r, h < S.width j := fun j => by linarith [hh_2w j]
  set Di := stepScale D κ i
  have hDi : 1 < Di := one_lt_stepScale hD hκ_half i
  have hDi_pos : 0 < Di := by linarith
  set K : ℝ := (r : ℝ) / δ
  have hK_pos : 0 < K := div_pos hr_pos hδ0
  have hK_ge4 : 4 ≤ K := by
    dsimp only [K]; rw [le_div_iff₀ hδ0]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast NeZero.pos r
    linarith
  let y : Fin d → ℝ := fun t => Di ^ (S.c (B.stage t).castSucc)
  let N : Fin d → ℝ := fun t => K * y t
  have hy_pos : ∀ t, 0 < y t := fun t => Real.rpow_pos_of_pos hDi_pos _
  have hN_pos : ∀ t, 0 < N t := fun t => mul_pos hK_pos (hy_pos t)
  have hN1 : ∀ t, 1 ≤ N t := fun t => by
    have := h8η_le_N t
    have h1 : (1 : ℝ) ≤ 8 / η := by rw [le_div_iff₀ hη0]; linarith
    linarith
  have hηN1 : ∀ t, 1 ≤ η * N t := fun t => by
    have := h8η_le_N t
    have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hη0)
    rw [mul_div_cancel₀ _ (ne_of_gt hη0)] at hmul; linarith
  let P : Fin d → Finset ℕ := freshP N η
  let Q : Fin d → Finset ℕ := freshQ N η
  have hP_bds : ∀ t : Fin d, ∀ a ∈ P t,
      ((8 * t.1 + 4 : ℕ) : ℝ) * N t ≤ (a : ℝ) ∧
      (a : ℝ) ≤ (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t :=
    fun t _ ha => freshP_bds hη0 hN_pos t ha
  have hQ_bds : ∀ t : Fin d, ∀ a ∈ Q t,
      ((8 * t.1 + 2 : ℕ) : ℝ) * N t ≤ (a : ℝ) ∧
      (a : ℝ) ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t :=
    fun t _ ha => freshQ_bds hN_pos t ha
  have hP_bounds : ∀ t : Fin d, ∀ a ∈ P t, 2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t :=
    fun t _ ha => freshP_bounds hη0 hη_half hN1 t ha
  have hQ_bounds : ∀ t : Fin d, ∀ a ∈ Q t, 2 ≤ a ∧ 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (8 * (d : ℝ) + 6) * N t :=
    fun t _ ha => freshQ_bounds hN1 t ha
  have hDc_lt_y : ∀ t : Fin d, D ^ (S.c (B.stage t).succ) < y t := by
    intro t; dsimp only [y, Di, stepScale]
    rw [← Real.rpow_mul (le_of_lt hDpos)]
    apply Real.rpow_lt_rpow_of_exponent_lt hD
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    have hdiv : κ / ((i + 1 : ℕ) : ℝ) ≤ h / 2 := le_trans (div_le_self (le_of_lt hκ0) hi1) hκ_h
    have hc1 : S.c (B.stage t).castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    have hc0 : 0 ≤ S.c (B.stage t).castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have hw := hh_2w (B.stage t); unfold FlagSystem.width at hw
    nlinarith
  have hP_win : ∀ t, P t ⊆ stageWin S κ D (i + 1) (B.stage t) := by
    intro t a ha
    have ⟨h2a, h2N, hhi⟩ := hP_bounds t a ha
    rw [mem_stageWin_iff hD hκ0]
    exact ⟨by omega, by linarith [hDc_lt_y t, show y t < 2 * N t by dsimp only [N]; nlinarith [hy_pos t]],
      le_trans hhi (htop_fresh t)⟩
  have hQ_win : ∀ t, Q t ⊆ stageWin S κ D (i + 1) (B.stage t) := by
    intro t a ha
    have ⟨h2a, h2N, hhi⟩ := hQ_bounds t a ha
    rw [mem_stageWin_iff hD hκ0]
    exact ⟨by omega, by linarith [hDc_lt_y t, show y t < 2 * N t by dsimp only [N]; nlinarith [hy_pos t]],
      le_trans hhi (htop_fresh t)⟩
  have hfresh_sub : ∀ (t : Fin d) (X : Finset ℕ),
      (∀ a ∈ X, 2 * N t ≤ (a : ℝ) ∧ (a : ℝ) ≤ (stepScale D κ (i + 1)) ^ (S.c (B.stage t).castSucc)) →
      Disjoint (stepWin S κ D i) X := by
    intro t X hX
    rw [Finset.disjoint_left]; intro a haW haX
    rcases Finset.mem_biUnion.mp haW with ⟨j', _, haj'⟩
    rw [mem_stageWin_iff hD hκ0] at haj'
    rcases le_or_gt (B.stage t) j' with hle | hlt
    · have hc : S.c j'.castSucc ≤ S.c (B.stage t).castSucc :=
        flag_c_antitone S (Fin.castSucc_le_castSucc_iff.mpr hle)
      have hpow : Di ^ (S.c j'.castSucc) ≤ y t :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hDi) hc
      have h2N : y t < 2 * N t := by dsimp only [N]; nlinarith [hy_pos t]
      linarith [(hX a haX).1, haj'.2.2]
    · have hc : S.c (B.stage t).castSucc ≤ S.c j'.succ :=
        flag_c_antitone S (by show j'.1 + 1 ≤ (B.stage t).1; exact hlt)
      have hc0 : 0 ≤ S.c (B.stage t).castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
      have hpow : (stepScale D κ (i + 1)) ^ (S.c (B.stage t).castSucc) ≤ D ^ (S.c j'.succ) := calc
        (stepScale D κ (i + 1)) ^ (S.c (B.stage t).castSucc)
          ≤ D ^ (S.c (B.stage t).castSucc) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hDpos) _) (stepScale_le_D hD hκ0 (i + 1)) hc0
        _ ≤ D ^ (S.c j'.succ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc
      linarith [(hX a haX).2, haj'.2.1]
  have hP_fresh : ∀ t, Disjoint (stepWin S κ D i) (P t) := fun t =>
    hfresh_sub t (P t) (fun a ha => ⟨(hP_bounds t a ha).2.1, le_trans (hP_bounds t a ha).2.2 (htop_fresh t)⟩)
  have hQ_fresh : ∀ t, Disjoint (stepWin S κ D i) (Q t) := fun t =>
    hfresh_sub t (Q t) (fun a ha => ⟨(hQ_bounds t a ha).2.1, le_trans (hQ_bounds t a ha).2.2 (htop_fresh t)⟩)
  have hblock_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ →
      Disjoint (P t₁ ∪ Q t₁) (P t₂ ∪ Q t₂) := by
    intro t₁ t₂ hne
    by_cases hst : B.stage t₁ = B.stage t₂
    · have hNeq : N t₁ = N t₂ := by dsimp only [N, y]; rw [hst]
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have hb1 : ((8 * t₁.1 + 2 : ℕ) : ℝ) * N t₁ ≤ (a : ℝ) ∧ (a : ℝ) ≤ ((8 * t₁.1 + 6 : ℕ) : ℝ) * N t₁ := by
        rcases Finset.mem_union.mp ha1 with hP | hQ
        · have ⟨l, u⟩ := hP_bds t₁ a hP
          have hlo : ((8 * t₁.1 + 2 : ℕ) : ℝ) * N t₁ ≤ ((8 * t₁.1 + 4 : ℕ) : ℝ) * N t₁ :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t₁))
          have hhi : (((8 * t₁.1 + 4 : ℕ) : ℝ) + η / 2) * N t₁ ≤ ((8 * t₁.1 + 6 : ℕ) : ℝ) * N t₁ :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t₁))
          exact ⟨le_trans hlo l, le_trans u hhi⟩
        · exact hQ_bds t₁ a hQ
      have hb2 : ((8 * t₂.1 + 2 : ℕ) : ℝ) * N t₁ ≤ (a : ℝ) ∧ (a : ℝ) ≤ ((8 * t₂.1 + 6 : ℕ) : ℝ) * N t₁ := by
        rw [hNeq]
        rcases Finset.mem_union.mp ha2 with hP | hQ
        · have ⟨l, u⟩ := hP_bds t₂ a hP
          have hlo : ((8 * t₂.1 + 2 : ℕ) : ℝ) * N t₂ ≤ ((8 * t₂.1 + 4 : ℕ) : ℝ) * N t₂ :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t₂))
          have hhi : (((8 * t₂.1 + 4 : ℕ) : ℝ) + η / 2) * N t₂ ≤ ((8 * t₂.1 + 6 : ℕ) : ℝ) * N t₂ :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t₂))
          exact ⟨le_trans hlo l, le_trans u hhi⟩
        · exact hQ_bds t₂ a hQ
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hlt' : ((8 * t₁.1 + 6 : ℕ) : ℝ) < ((8 * t₂.1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 * t₁.1 + 6 < 8 * t₂.1 + 2)
        have hmul := mul_lt_mul_of_pos_right hlt' (hN_pos t₁)
        linarith [hb1.2, hb2.1]
      · have hgt' : ((8 * t₂.1 + 6 : ℕ) : ℝ) < ((8 * t₁.1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 * t₂.1 + 6 < 8 * t₁.1 + 2)
        have hmul := mul_lt_mul_of_pos_right hgt' (hN_pos t₁)
        linarith [hb2.2, hb1.1]
    · refine Disjoint.mono (Finset.union_subset (hP_win t₁) (hQ_win t₁))
        (Finset.union_subset (hP_win t₂) (hQ_win t₂)) (stageWin_disjoint S hD hκ0 (i + 1) hst)
  have hPQ_disj : ∀ t₁ t₂ : Fin d, Disjoint (P t₁) (Q t₂) := by
    intro t₁ t₂
    by_cases hEq : t₁ = t₂
    · subst hEq; exact Finset.disjoint_sdiff
    · exact Disjoint.mono Finset.subset_union_left Finset.subset_union_right (hblock_disj t₁ t₂ hEq)
  have hP_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂) := fun t₁ t₂ hne =>
    Disjoint.mono Finset.subset_union_left Finset.subset_union_left (hblock_disj t₁ t₂ hne)
  have hQ_disj : ∀ t₁ t₂ : Fin d, t₁ ≠ t₂ → Disjoint (Q t₁) (Q t₂) := fun t₁ t₂ hne =>
    Disjoint.mono Finset.subset_union_right Finset.subset_union_right (hblock_disj t₁ t₂ hne)
  have hP_card_ge : ∀ t : Fin d, (η / 4) * N t ≤ ((P t).card : ℝ) :=
    fun t => freshP_card_ge hη0 hN_pos h8η_le_N t
  have hPQ_card : ∀ t : Fin d, ((P t).card + (Q t).card : ℝ) ≤ 6 * N t :=
    fun t => freshPQ_card_le hη0 hη_half hN1 t
  set Wi := stepWin S κ D i
  set Ui := (Finset.univ.biUnion P) ∪ (Finset.univ.biUnion Q)
  have hWi_Ui_disj : Disjoint Wi Ui := by
    rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right, Finset.disjoint_biUnion_right]
    exact ⟨fun t _ => hP_fresh t, fun t _ => hQ_fresh t⟩
  let LOf (f : Wi → Bool) : Finset (Fin d → ℤ) :=
    latticeSet S B (winStage S κ D i)
      (Wi.filter (fun a => if ha : a ∈ Wi then f ⟨a, ha⟩ else false))
  have hLOf_eq : ∀ ω : ℕ → Bool, LOf (Wi.restrict ω) = stepLattice S B κ D i ω := by
    intro ω; dsimp only [LOf, stepLattice, stepSet, Finset.restrict]
    have hfilt : Wi.filter (fun a => if ha : a ∈ Wi then ω a else false) = Wi.filter (fun a => ω a) := by
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, h⟩; simp [ha] at h; exact ⟨ha, h⟩
      · rintro ⟨ha, h⟩; exact ⟨ha, by simp [ha, h]⟩
    exact congrArg (latticeSet S B (winStage S κ D i)) hfilt
  let predGood (f : Wi → Bool) : Prop :=
    c_low * Di ^ (topEnergy S) ≤ ((LOf f).card : ℝ) ∧
    ∀ s ∈ LOf f, ∀ t : Fin d, |(s t : ℝ)| ≤ N t
  let predFailGood (f : Wi → Bool) : Prop := (0 : Fin d → ℤ) ∉ LOf f ∧ predGood f
  let Fi : Set (ℕ → Bool) := {ω | predGood (Wi.restrict ω)}
  let ZeroFail (j : ℕ) : Set (ℕ → Bool) := {ω | (0 : Fin d → ℤ) ∉ stepLattice S B κ D j ω}
  have hFi_compl : (fgkMeasure Fiᶜ).toReal ≤ 2 * δ := by
    rcases hmany_i with ⟨hEm, hEprob⟩
    set Esize : Set (ℕ → Bool) := {ω | c_low * Di ^ (topEnergy S) ≤
      ((nondegSumClasses S (elemStage S h Di) (retainedSet S h Di ω)).card : ℝ)}
    set Ebox : Set (ℕ → Bool) := {ω | ∀ s ∈ stepLattice S B κ D i ω, ∀ t : Fin d, |(s t : ℝ)| ≤ N t}
    have hsub : Fiᶜ ⊆ Esizeᶜ ∪ Eboxᶜ := by
      intro ω hω
      by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      apply hω; change predGood (Wi.restrict ω); dsimp only [predGood]; rw [hLOf_eq ω]
      exact ⟨le_trans hnot.1 (card_nondegSumClasses_le_stepLattice B hD hh hh_w hκ0 hκ_h hκ_half i ω), hnot.2⟩
    have hEsize_c : (fgkMeasure Esizeᶜ).toReal ≤ δ := by
      have hadd : (fgkMeasure Esize).toReal + (fgkMeasure Esizeᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl hEm, measure_univ, ENNReal.toReal_one]
      linarith
    have hEbox_c : (fgkMeasure Eboxᶜ).toReal ≤ δ :=
      fgkMeasure_box_compl_le B hD hκ0 hκ_half hδ0 i
    have h1 : fgkMeasure Fiᶜ ≤ fgkMeasure Esizeᶜ + fgkMeasure Eboxᶜ :=
      le_trans (measure_mono hsub) (measure_union_le _ _)
    have h2 : (fgkMeasure Fiᶜ).toReal ≤ (fgkMeasure Esizeᶜ).toReal + (fgkMeasure Eboxᶜ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    linarith
  have hfiber_le : ∀ f : Wi → Bool, predFailGood f →
      fgkMeasure ({ω | Wi.restrict ω = f} ∩ ZeroFail (i + 1)) ≤
        ENNReal.ofReal (1 - ρ) * fgkMeasure {ω | Wi.restrict ω = f} := by
    intro f ⟨_, hcard_f, hbox_f⟩
    let L' := (LOf f).filter (fun s => ∀ t : Fin d, η * N t < |(s t : ℝ)|)
    have hL'_card : (c_low / 2) * (∏ t : Fin d, (N t / K)) ≤ (L'.card : ℝ) := by
      have hprod_eq : ∏ t : Fin d, (N t / K) = ∏ t : Fin d, y t := by
        refine Finset.prod_congr rfl (fun t _ => by dsimp only [N]; field_simp [ne_of_gt hK_pos])
      rw [hprod_eq]
      have htop_prod : Di ^ (topEnergy S) = ∏ t : Fin d, y t := rpow_topEnergy_eq_prod_stage hk B hDi_pos
      exact slab_removal_card_ge hy_pos (fun _ => rfl) hηN1 hN1 hη_small (htop_prod ▸ hcard_f) hbox_f
    have hland : ∀ p : Fin d → ℕ, (∀ t, p t ∈ P t) → ∀ s ∈ L', ∀ t : Fin d,
        0 ≤ (p t : ℤ) + s t ∧ ((p t : ℤ) + s t).toNat ∈ Q t := by
      intro p hp s hs t
      have hs_in := Finset.mem_filter.mp hs
      have hst_hi : |(s t : ℝ)| ≤ N t := hbox_f s hs_in.1 t
      have hst_lo : η * N t < |(s t : ℝ)| := hs_in.2 t
      have ⟨hpl, hpu⟩ := hP_bds t (p t) (hp t)
      have hsum_lo : ((8 * t.1 + 2 : ℕ) : ℝ) * N t ≤ (p t : ℝ) + (s t : ℝ) := by
        have h1 := (abs_le.mp hst_hi).1
        have h2 : ((8 * t.1 + 2 : ℕ) : ℝ) * N t + N t ≤ ((8 * t.1 + 4 : ℕ) : ℝ) * N t := by
          have : (((8 * t.1 + 2 : ℕ) : ℝ) + 1) * N t ≤ ((8 * t.1 + 4 : ℕ) : ℝ) * N t :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t))
          linarith
        linarith [hpl, h1, h2]
      have hsum_hi : (p t : ℝ) + (s t : ℝ) ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t := by
        have h1 := (abs_le.mp hst_hi).2
        have h2 : (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t + N t ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t := by
          have : (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2 + 1) * N t ≤ ((8 * t.1 + 6 : ℕ) : ℝ) * N t :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_of_lt (hN_pos t))
          linarith
        linarith [hpu, h1, h2]
      have hnn : 0 ≤ (p t : ℤ) + s t := by
        have h0 : (0 : ℝ) ≤ ((8 * t.1 + 2 : ℕ) : ℝ) * N t :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hN_pos t))
        have : (0 : ℝ) ≤ (((p t : ℤ) + s t : ℤ) : ℝ) := by push_cast; linarith [hsum_lo, h0]
        exact_mod_cast this
      have hcast : ((((p t : ℤ) + s t).toNat : ℕ) : ℝ) = (p t : ℝ) + (s t : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hnn)
        push_cast at this ⊢; exact this
      refine ⟨hnn, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, ?_⟩⟩
      · linarith
      · linarith
      · intro hmemP
        have ⟨hql, hqu⟩ := hP_bds t _ hmemP
        have hdiff_η : (((8 * t.1 + 4 : ℕ) : ℝ) + η / 2) * N t - ((8 * t.1 + 4 : ℕ) : ℝ) * N t =
            (η / 2) * N t := by ring
        have hηN_pos : 0 < η * N t := mul_pos hη0 (hN_pos t)
        rcases lt_or_ge (s t) 0 with hneg | hpos
        · have hst_neg : (s t : ℝ) < -(η * N t) := by
            rw [abs_of_neg (by exact_mod_cast hneg)] at hst_lo; linarith
          linarith [hpu, hql, hcast, hst_neg, hdiff_η, hηN_pos]
        · have hst_pos : η * N t < (s t : ℝ) := by
            rw [abs_of_nonneg (by exact_mod_cast hpos)] at hst_lo; exact hst_lo
          linarith [hpl, hqu, hcast, hst_pos, hdiff_η, hηN_pos]
    let Hf : (Ui → Bool) → Prop := fun g =>
      ∃ (p : Fin d → ℕ) (s : Fin d → ℤ),
        (∀ t, p t ∈ P t) ∧ s ∈ L' ∧
        (∀ t, ∀ hp : p t ∈ Ui, g ⟨p t, hp⟩ = true) ∧
        (∀ t, ∀ hq : ((p t : ℤ) + s t).toNat ∈ Ui, g ⟨((p t : ℤ) + s t).toNat, hq⟩ = true)
    have hhit_ge : ρ ≤ (fgkMeasure {ω | Hf (Ui.restrict ω)}).toReal :=
      le_trans hρ_le_raw (fgkMeasure_fresh_hit_ge hK_pos hη0 hc_low hN_pos hPQ_disj hP_disj hQ_disj
        hP_bounds hQ_bounds hPQ_card hP_card_ge hL'_card hland)
    have hsub_hit : {ω | Wi.restrict ω = f} ∩ ZeroFail (i + 1) ⊆
        {ω | Wi.restrict ω = f} ∩ {ω | ¬Hf (Ui.restrict ω)} := by
      rintro ω ⟨hfω, hnot0⟩
      refine ⟨hfω, fun hH => hnot0 ?_⟩
      rcases hH with ⟨p, s, hp, hs, hp_on, hq_on⟩
      have hs_lat : s ∈ stepLattice S B κ D i ω := by
        rw [← hLOf_eq ω, hfω]; exact (Finset.mem_filter.mp hs).1
      exact zero_mem_stepLattice_of_fresh_hit B hD hκ0 i hs_lat hPQ_disj hP_disj hQ_disj
        hP_win hQ_win hP_fresh hQ_fresh hp (fun t => (hland p hp s hs t).1)
        (fun t => (hland p hp s hs t).2)
        (fun t => hp_on t (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hp t⟩)))
        (fun t => hq_on t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, (hland p hp s hs t).2⟩)))
    have hindep := fgkMeasure_disjoint_indep hWi_Ui_disj (fun g => g = f) (fun g => ¬Hf g)
    have hnotH_le : fgkMeasure {ω | ¬Hf (Ui.restrict ω)} ≤ ENNReal.ofReal (1 - ρ) := by
      set Hset : Set (ℕ → Bool) := {ω | Hf (Ui.restrict ω)}
      have hHm : MeasurableSet Hset := measurableSet_restrict_pred Ui Hf
      have hcomp : {ω : ℕ → Bool | ¬Hf (Ui.restrict ω)} = Hsetᶜ := rfl
      rw [hcomp]
      have htr : (fgkMeasure Hsetᶜ).toReal ≤ 1 - ρ := by
        have hadd : (fgkMeasure Hset).toReal + (fgkMeasure Hsetᶜ).toReal = 1 := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            measure_add_measure_compl hHm, measure_univ, ENNReal.toReal_one]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top fgkMeasure Hsetᶜ)]
      exact ENNReal.ofReal_le_ofReal htr
    calc fgkMeasure ({ω | Wi.restrict ω = f} ∩ ZeroFail (i + 1))
        ≤ fgkMeasure ({ω | Wi.restrict ω = f} ∩ {ω | ¬Hf (Ui.restrict ω)}) := measure_mono hsub_hit
      _ = fgkMeasure {ω | Wi.restrict ω = f} * fgkMeasure {ω | ¬Hf (Ui.restrict ω)} := hindep
      _ ≤ fgkMeasure {ω | Wi.restrict ω = f} * ENNReal.ofReal (1 - ρ) := by
          gcongr
      _ = ENNReal.ofReal (1 - ρ) * fgkMeasure {ω | Wi.restrict ω = f} := mul_comm _ _
  set Sfg : Finset (Wi → Bool) := Finset.univ.filter predFailGood
  have hUnion_fg : ZeroFail i ∩ Fi = ⋃ f ∈ Sfg, {ω | Wi.restrict ω = f} := by
    ext ω
    simp only [Set.mem_inter_iff, ZeroFail, Fi, Set.mem_ofPred_eq,
      Set.mem_iUnion, Sfg, Finset.mem_filter, Finset.mem_univ, true_and, predFailGood]
    constructor
    · rintro ⟨h0, hG⟩; refine ⟨Wi.restrict ω, ⟨?_, hG⟩, rfl⟩; rwa [hLOf_eq ω]
    · rintro ⟨f, ⟨h0, hG⟩, rfl⟩; refine ⟨?_, hG⟩; rwa [← hLOf_eq ω]
  have hUnion_fg_inter : ZeroFail i ∩ Fi ∩ ZeroFail (i + 1) =
      ⋃ f ∈ Sfg, ({ω | Wi.restrict ω = f} ∩ ZeroFail (i + 1)) := by
    rw [hUnion_fg, Set.iUnion₂_inter]
  have hdisj_f : (Sfg : Set (Wi → Bool)).PairwiseDisjoint (fun f => {ω : ℕ → Bool | Wi.restrict ω = f}) := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hmeas_fg_inter : fgkMeasure (ZeroFail i ∩ Fi ∩ ZeroFail (i + 1)) ≤
      ENNReal.ofReal (1 - ρ) * fgkMeasure (ZeroFail i ∩ Fi) := by
    rw [hUnion_fg_inter, hUnion_fg,
      measure_biUnion_finset hdisj_f (fun f _ => measurableSet_restrict_pred Wi (fun g => g = f))]
    refine le_trans (measure_biUnion_finset_le Sfg _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun f hf => hfiber_le f (Finset.mem_filter.mp hf).2)
  have hcov_next : ZeroFail (i + 1) ⊆ (ZeroFail i ∩ Fiᶜ) ∪ (ZeroFail i ∩ Fi ∩ ZeroFail (i + 1)) := by
    intro ω hω
    have hωi : ω ∈ ZeroFail i := fun h0 => hω (stepLattice_mono B hD hκ0 (Nat.le_succ i) ω h0)
    by_cases hF : ω ∈ Fi
    · exact Or.inr ⟨⟨hωi, hF⟩, hω⟩
    · exact Or.inl ⟨hωi, hF⟩
  have hF_meas : MeasurableSet Fi := measurableSet_restrict_pred Wi predGood
  have hadd_split : fgkMeasure (ZeroFail i ∩ Fiᶜ) + fgkMeasure (ZeroFail i ∩ Fi) = fgkMeasure (ZeroFail i) := by
    rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff (ZeroFail i) hF_meas]
  have hstep_enn : fgkMeasure (ZeroFail (i + 1)) ≤
      fgkMeasure (ZeroFail i ∩ Fiᶜ) + ENNReal.ofReal (1 - ρ) * fgkMeasure (ZeroFail i ∩ Fi) :=
    le_trans (measure_mono hcov_next)
      (le_trans (measure_union_le _ _) (add_le_add le_rfl hmeas_fg_inter))
  have hstep_real : (fgkMeasure (ZeroFail (i + 1))).toReal ≤
      (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal + (1 - ρ) * (fgkMeasure (ZeroFail i ∩ Fi)).toReal := by
    have hnt : fgkMeasure (ZeroFail i ∩ Fiᶜ) + ENNReal.ofReal (1 - ρ) * fgkMeasure (ZeroFail i ∩ Fi) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
    have h1 := ENNReal.toReal_mono hnt hstep_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
    exact h1
  have hsplit_real : (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal + (fgkMeasure (ZeroFail i ∩ Fi)).toReal =
      (fgkMeasure (ZeroFail i)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd_split]
  have hbad_le : (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal ≤ 2 * δ :=
    le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)) hFi_compl
  have hmul_bad : ρ * (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal ≤ ρ * (2 * δ) :=
    mul_le_mul_of_nonneg_left hbad_le (le_of_lt hρ0)
  have hlin : (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal + (1 - ρ) * (fgkMeasure (ZeroFail i ∩ Fi)).toReal =
      (1 - ρ) * (fgkMeasure (ZeroFail i)).toReal + ρ * (fgkMeasure (ZeroFail i ∩ Fiᶜ)).toReal := by
    rw [← hsplit_real]; ring
  change (fgkMeasure (ZeroFail (i + 1))).toReal ≤
    (1 - ρ) * (fgkMeasure (ZeroFail i)).toReal + 2 * ρ * δ
  linarith [hstep_real, hlin, hmul_bad]

/-! ## Main Theorem: `StrictEntropyCondition + IntegralAdaptedBasis → S.c (Fin.last r) ≤ beta k` -/

/-- **Complete-Bin Lower-Bound Transfer Theorem (`04_条件概率修补.pdf` §§2–4 & `forest_lattice.md`)**:
Any flag system satisfying the strict entropy condition and admitting an adapted integral
Boolean basis achieves exponent `S.c (Fin.last r) ≤ beta k`. -/
theorem strict_entropy_implies_le_beta {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (hS : StrictEntropyCondition S) (B : IntegralAdaptedBasis S d) :
    S.c (Fin.last r) ≤ beta k := by
  by_cases hc0 : S.c (Fin.last r) = 0
  · rw [hc0]; exact beta_nonneg k
  have hc_pos : 0 < S.c (Fin.last r) := lt_of_le_of_ne S.hc_nonneg (Ne.symm hc0)
  have hc_lt1 : S.c (Fin.last r) < 1 := by
    have hlt : S.c (Fin.last r) < S.c 0 := by
      have h0 : S.c (⟨0, NeZero.pos r⟩ : Fin r).succ < S.c 0 := hS.1 ⟨0, NeZero.pos r⟩
      have hle : S.c (Fin.last r) ≤ S.c (⟨0, NeZero.pos r⟩ : Fin r).succ :=
        flag_c_antitone S (Fin.le_last _)
      linarith
    linarith [S.hc_le_one]
  -- Step 1: Mix `S` with the uniform stage law to obtain full support while keeping `V, c, B`!
  obtain ⟨t_mix, ht0, ht1, hS'_strict, hS'_full⟩ := exists_fullSupport_strictEntropy hS
  let S' : FlagSystem k r := mixFlagSystem S (le_of_lt ht0) (le_of_lt ht1)
  let B' : IntegralAdaptedBasis S' d :=
    { basis := B.basis
      stage := B.stage
      h_span := B.h_span
      h_indep := B.h_indep
      h_int_lattice := B.h_int_lattice
      h_bool_coords := B.h_bool_coords }
  have hk : 0 < k := by have := two_le_k_of_flag S'; omega
  have hd1 : 1 ≤ d := one_le_d_of_adapted B'
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  -- Step 2: Fix gap `g > 0`, trim `h > 0`, and shift `κ > 0`!
  obtain ⟨g, hg, hgap⟩ := exists_strict_entropy_gap hS'_strict
  obtain ⟨wMin, hwMin_pos, hwMin_le⟩ : ∃ wMin : ℝ, 0 < wMin ∧ ∀ j : Fin r, wMin ≤ S'.width j := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun j : Fin r => S'.width j), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro j _; unfold FlagSystem.width; linarith [hS'_strict.1 j]
    · intro j; exact Finset.inf'_le (f := fun j : Fin r => S'.width j) (Finset.mem_univ j)
  obtain ⟨h, hh, hh_2w, hh_small⟩ : ∃ h : ℝ, 0 < h ∧ (∀ j : Fin r, 2 * h < S'.width j) ∧
      (r : ℝ) * h * (k : ℝ) ≤ g / 4 := by
    refine ⟨min (wMin / 3) (g / (4 * (r : ℝ) * (k : ℝ))),
      lt_min (by positivity) (by positivity), fun j => ?_, ?_⟩
    · have h1 : min (wMin / 3) (g / (4 * (r : ℝ) * (k : ℝ))) ≤ wMin / 3 := min_le_left _ _
      linarith [hwMin_le j]
    · have h1 : min (wMin / 3) (g / (4 * (r : ℝ) * (k : ℝ))) ≤ g / (4 * (r : ℝ) * (k : ℝ)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (r : ℝ) * (k : ℝ))
      have hsimp : (r : ℝ) * (k : ℝ) * (g / (4 * (r : ℝ) * (k : ℝ))) = g / 4 := by
        field_simp [ne_of_gt hr_pos, show (k : ℝ) ≠ 0 by positivity]
      linarith
  have hh_w : ∀ j : Fin r, h < S'.width j := fun j => by linarith [hh_2w j]
  obtain ⟨κ, hκ0, hκ_h, hκ_half⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ h / 2 ∧ κ ≤ 1 / 2 :=
    ⟨min (h / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  -- Step 3: Show `Tendsto (eqSumProbHalfOpen k · (S.c (Fin.last r))) atTop (nhds 1)`!
  apply le_beta_of_achievable
  refine ⟨hc_pos, hc_lt1, (tendsto_eqSumProb_iff_halfOpen k hc_pos).mpr ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδ_quarter, hδ_eps⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 3 * δ < ε :=
    ⟨min (ε / 4) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
      by have : min (ε / 4) (1 / 4) ≤ ε / 4 := min_le_left _ _; linarith⟩
  obtain ⟨c_low, hc_low, D₀, hD₀, hmany⟩ :=
    many_distinct_nondegenerate_classes (S := S') hk hS'_strict hS'_full hh hh_w
      ⟨g, hg, hgap, hh_small⟩ hδ0
  obtain ⟨η, hη0, hη_half, hη_small⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      (d : ℝ) * η * (3 * ((r : ℝ) / δ)) ^ d ≤ c_low / 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    refine ⟨min (1 / 2) (c_low / (2 * (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d)),
      lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (c_low / (2 * (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d)) ≤
        c_low / (2 * (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d)
    have h3K_ne : (3 * ((r : ℝ) / δ)) ^ d ≠ 0 := by positivity
    have hsimp : (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d *
        (c_low / (2 * (d : ℝ) * (3 * ((r : ℝ) / δ)) ^ d)) = c_low / 2 := by
      field_simp [ne_of_gt hd_pos, h3K_ne]
    linarith
  obtain ⟨ρ, hρ0, hρ_le1, hρ_le_raw⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ρ ≤ (c_low / 2) * (η / (4 * ((r : ℝ) / δ) * (8 * (d : ℝ) + 6) ^ 2)) ^ d * Real.exp (-6 * (d : ℝ)) :=
    ⟨min (1 / 2) ((c_low / 2) * (η / (4 * ((r : ℝ) / δ) * (8 * (d : ℝ) + 6) ^ 2)) ^ d * Real.exp (-6 * (d : ℝ))),
      lt_min (by norm_num) (by positivity), le_trans (min_le_left _ _) (by norm_num), min_le_right _ _⟩
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hδ0 (show 1 - ρ < 1 by linarith)
  have hβ_gap : 0 < κ * S'.c (Fin.last r) / (((T + 1) * (T + 2) : ℕ) : ℝ) := by
    have : 0 < S'.c (Fin.last r) := hc_pos
    positivity
  have hα_lo : 0 < S'.c (Fin.last r) / 2 := by have : 0 < S'.c (Fin.last r) := hc_pos; positivity
  obtain ⟨D_a, hDa, hDa_spec⟩ := exists_D_log_le_rpow hα_lo 0 (8 / η)
  obtain ⟨D_b, hDb, hDb_spec⟩ := exists_D_log_le_rpow hβ_gap 0 ((8 * (d : ℝ) + 6) * ((r : ℝ) / δ))
  refine ⟨max (D₀ ^ 2) (max D_a D_b), fun D hD_ge => ?_⟩
  have hD_D0sq : D₀ ^ 2 ≤ D := le_trans (le_max_left _ _) hD_ge
  have hD_Da : D_a ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_ge
  have hD_Db : D_b ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD_ge
  have hD : 1 < D := lt_of_lt_of_le hDa hD_Da
  have hDpos : 0 < D := by linarith
  have hK_ge4 : 4 ≤ (r : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast NeZero.pos r
    linarith
  -- Apply `one_step_contraction` for all `i < T`!
  let pFail (i : ℕ) : ℝ := (fgkMeasure {ω | (0 : Fin d → ℤ) ∉ stepLattice S' B' κ D i ω}).toReal
  have hstep_contr : ∀ i < T, pFail (i + 1) ≤ (1 - ρ) * pFail i + 2 * ρ * δ := by
    intro i hiT
    have hDi_ge_D0 : D₀ ≤ stepScale D κ i := by
      have hsq : D₀ ≤ D ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (sq_nonneg D₀) hD_D0sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast D₀ 2, ← Real.rpow_mul (by linarith)] at h1
        norm_num at h1; exact h1
      exact le_trans hsq (stepScale_ge_sqrt hD hκ_half i)
    have h8η : ∀ t : Fin d, 8 / η ≤ ((r : ℝ) / δ) * (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc) := by
      intro t
      have h1 := hDa_spec D hD_Da; rw [pow_zero, mul_one] at h1
      have hexp : S'.c (Fin.last r) / 2 ≤ (1 - κ / ((i + 1 : ℕ) : ℝ)) * S'.c (B'.stage t).castSucc := by
        have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        have hdiv : κ / ((i + 1 : ℕ) : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hc_ge : S'.c (Fin.last r) ≤ S'.c (B'.stage t).castSucc := flag_c_antitone S' (Fin.le_last _)
        nlinarith [S'.hc_nonneg]
      have hy_ge : D ^ (S'.c (Fin.last r) / 2) ≤ (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc) := by
        unfold stepScale; rw [← Real.rpow_mul (le_of_lt hDpos)]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hexp
      have hy_pos : 0 < (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc) :=
        Real.rpow_pos_of_pos (lt_trans (by norm_num) (one_lt_stepScale hD hκ_half i)) _
      nlinarith
    have htop : ∀ t : Fin d,
        (8 * (d : ℝ) + 6) * (((r : ℝ) / δ) * (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc)) ≤
          (stepScale D κ (i + 1)) ^ (S'.c (B'.stage t).castSucc) := by
      intro t
      have h1 := hDb_spec D hD_Db; rw [pow_zero, mul_one] at h1
      have hy_pos : 0 < (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc) :=
        Real.rpow_pos_of_pos (lt_trans (by norm_num) (one_lt_stepScale hD hκ_half i)) _
      have hratio : D ^ (κ * S'.c (Fin.last r) / (((T + 1) * (T + 2) : ℕ) : ℝ)) *
          (stepScale D κ i) ^ (S'.c (B'.stage t).castSucc) ≤
          (stepScale D κ (i + 1)) ^ (S'.c (B'.stage t).castSucc) := by
        unfold stepScale
        rw [← Real.rpow_mul (le_of_lt hDpos), ← Real.rpow_mul (le_of_lt hDpos), ← Real.rpow_add hDpos]
        apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hD)
        have hc_ge : S'.c (Fin.last r) ≤ S'.c (B'.stage t).castSucc := flag_c_antitone S' (Fin.le_last _)
        have hdiff_eq : (1 - κ / ((i + 1 + 1 : ℕ) : ℝ)) - (1 - κ / ((i + 1 : ℕ) : ℝ)) =
            κ / (((i + 1) * (i + 2) : ℕ) : ℝ) := by
          push_cast; field_simp [show (i : ℝ) + 1 ≠ 0 by positivity, show (i : ℝ) + 2 ≠ 0 by positivity]; ring
        have hprod_le : (((i + 1) * (i + 2) : ℕ) : ℝ) ≤ (((T + 1) * (T + 2) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
        have hdiv_ge : κ * S'.c (Fin.last r) / (((T + 1) * (T + 2) : ℕ) : ℝ) ≤
            κ * S'.c (B'.stage t).castSucc / (((i + 1) * (i + 2) : ℕ) : ℝ) := by
          have hc_nn : 0 ≤ S'.c (B'.stage t).castSucc := le_trans S'.hc_nonneg hc_ge
          calc κ * S'.c (Fin.last r) / (((T + 1) * (T + 2) : ℕ) : ℝ)
              ≤ κ * S'.c (B'.stage t).castSucc / (((T + 1) * (T + 2) : ℕ) : ℝ) := by gcongr
            _ ≤ κ * S'.c (B'.stage t).castSucc / (((i + 1) * (i + 2) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hκ0) hc_nn) (by positivity) hprod_le
        have hmul_diff : (1 - κ / ((i + 1 + 1 : ℕ) : ℝ)) * S'.c (B'.stage t).castSucc -
            (1 - κ / ((i + 1 : ℕ) : ℝ)) * S'.c (B'.stage t).castSucc =
            κ * S'.c (B'.stage t).castSucc / (((i + 1) * (i + 2) : ℕ) : ℝ) := by
          have := congrArg (· * S'.c (B'.stage t).castSucc) hdiff_eq
          linarith [show (κ / (((i + 1) * (i + 2) : ℕ) : ℝ)) * S'.c (B'.stage t).castSucc =
            κ * S'.c (B'.stage t).castSucc / (((i + 1) * (i + 2) : ℕ) : ℝ) by ring]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hy_pos)
      linarith
    exact one_step_contraction B' hk i hD hh hh_2w hκ0 hκ_h hκ_half hδ0 hδ_quarter hc_low
      hη0 hη_half hη_small hρ0 hρ_le1 hρ_le_raw (hmany (stepScale D κ i) hDi_ge_D0) h8η htop
  -- Iterate `hstep_contr` `T` times!
  have hp0 : pFail 0 ≤ 1 := by
    dsimp only [pFail]
    have h1 : fgkMeasure {ω | (0 : Fin d → ℤ) ∉ stepLattice S' B' κ D 0 ω} ≤ 1 := by
      calc fgkMeasure _ ≤ fgkMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hpT : pFail T ≤ (1 - ρ) ^ T + 2 * δ := by
    have hiter : ∀ m ≤ T, pFail m ≤ (1 - ρ) ^ m + 2 * δ := by
      intro m
      induction m with
      | zero => intro _; simp; linarith
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := hstep_contr n (by omega)
        have h3 : (1 - ρ) * pFail n ≤ (1 - ρ) * ((1 - ρ) ^ n + 2 * δ) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        rw [pow_succ']
        linarith
    exact hiter T le_rfl
  -- Compare `1 - pFail T ≤ eqSumProbHalfOpen k D (S.c (Fin.last r)) ≤ 1`!
  have hsub_eq : {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω} ⊆
      eqSumEventOn (halfOpenWindow D (S.c (Fin.last r))) k := fun ω h0 =>
    hasKEqualSums_of_zero_mem_stepLattice B' hD hκ0 T h0
  have hZT_meas : MeasurableSet {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω} := by
    let WT := stepWin S' κ D T
    let LT (f : WT → Bool) : Finset (Fin d → ℤ) :=
      latticeSet S' B' (winStage S' κ D T)
        (WT.filter (fun a => if ha : a ∈ WT then f ⟨a, ha⟩ else false))
    have hEq : {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω} =
        {ω | (0 : Fin d → ℤ) ∈ LT (WT.restrict ω)} := by
      ext ω; simp only [LT, stepLattice, stepSet, Set.mem_ofPred_eq, Finset.restrict]
      have hfilt : WT.filter (fun a => ω a) =
          WT.filter (fun a => if ha : a ∈ WT then ω a else false) := by
        ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, h⟩; exact ⟨ha, by simp [ha, h]⟩
        · rintro ⟨ha, h⟩; simp [ha] at h; exact ⟨ha, h⟩
      rw [hfilt]; exact Iff.rfl
    rw [hEq]; exact measurableSet_restrict_pred WT (fun f => (0 : Fin d → ℤ) ∈ LT f)
  have hprob_ge : 1 - pFail T ≤ eqSumProbHalfOpen k D (S.c (Fin.last r)) := by
    have hcompl_eq : {ω | (0 : Fin d → ℤ) ∉ stepLattice S' B' κ D T ω} =
        {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω}ᶜ := rfl
    have hadd : (fgkMeasure {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω}).toReal + pFail T = 1 := by
      dsimp only [pFail]; rw [hcompl_eq]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hZT_meas, measure_univ, ENNReal.toReal_one]
    have hle : (fgkMeasure {ω | (0 : Fin d → ℤ) ∈ stepLattice S' B' κ D T ω}).toReal ≤
        eqSumProbHalfOpen k D (S.c (Fin.last r)) := by
      unfold eqSumProbHalfOpen
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_eq)
    linarith
  have hprob_le1 : eqSumProbHalfOpen k D (S.c (Fin.last r)) ≤ 1 :=
    le_trans (eqSumProbHalfOpen_le_eqSumProb k) (eqSumProb_le_one k D _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end EqualSumsRandomSets
