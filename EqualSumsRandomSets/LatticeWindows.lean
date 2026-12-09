import EqualSumsRandomSets.LatticeCoords

/-!
# Step Windows, Realizable Lattice Sets, and Coordinate Box Bounds

Intermediate layer for Section 4 of `04_条件概率修补.pdf`:
- `stepScale`, `stageWin`, `stepWin`, `winStage`, `stepSet`, `stepLattice`
- `retainedDomain_subset_stepWin`, `card_nondegSumClasses_le_stepLattice`
- `stepLattice_mono`, `hasKEqualSums_of_zero_mem_stepLattice`
- `stepLattice_coord_le`, `fgkMeasure_box_compl_le`
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

/-! ## Step scales and stage windows -/

/-- Rescaled scale at amplification step `i : ℕ`: `D_i = D^{1 - κ / (i + 1)}`. -/
noncomputable def stepScale (D κ : ℝ) (i : ℕ) : ℝ :=
  D ^ (1 - κ / ((i + 1 : ℕ) : ℝ))

lemma stepScale_ge_sqrt {D κ : ℝ} (hD : 1 < D) (hκ : κ ≤ 1 / 2) (i : ℕ) :
    D ^ (1 / 2 : ℝ) ≤ stepScale D κ i := by
  unfold stepScale
  apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hD)
  have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have hdiv : κ / ((i + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma one_lt_stepScale {D κ : ℝ} (hD : 1 < D) (hκ : κ ≤ 1 / 2) (i : ℕ) :
    1 < stepScale D κ i :=
  lt_of_lt_of_le (Real.one_lt_rpow hD (by norm_num)) (stepScale_ge_sqrt hD hκ i)

lemma stepScale_le_D {D κ : ℝ} (hD : 1 < D) (hκ0 : 0 < κ) (i : ℕ) :
    stepScale D κ i ≤ D := by
  unfold stepScale
  have h1 : 1 - κ / ((i + 1 : ℕ) : ℝ) ≤ 1 := by
    have : 0 < κ / ((i + 1 : ℕ) : ℝ) := by positivity
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) h1

lemma stepScale_mono {D κ : ℝ} (hD : 1 < D) (hκ0 : 0 < κ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) :
    stepScale D κ i₁ ≤ stepScale D κ i₂ := by
  unfold stepScale
  apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hD)
  have h1 : ((i₁ + 1 : ℕ) : ℝ) ≤ ((i₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
  have h2 : κ / ((i₂ + 1 : ℕ) : ℝ) ≤ κ / ((i₁ + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hκ0) (by positivity) h1
  linarith

/-- Stage-`j` integer window `(D^{c_{j+1}}, D_i^{c_j}] ∩ ℕ` at step `i`. -/
noncomputable def stageWin {k r : ℕ} (S : FlagSystem k r) (κ D : ℝ) (i : ℕ) (j : Fin r) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor D)).filter
    (fun a => D ^ (S.c j.succ) < (a : ℝ) ∧ (a : ℝ) ≤ (stepScale D κ i) ^ (S.c j.castSucc))

/-- Union window `I_i(D) = ⋃_j stageWin S κ D i j`. -/
noncomputable def stepWin {k r : ℕ} (S : FlagSystem k r) (κ D : ℝ) (i : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (stageWin S κ D i)

/-- Unique stage index of `a ∈ stepWin S κ D i`. -/
noncomputable def winStage {k r : ℕ} [NeZero r] (S : FlagSystem k r) (κ D : ℝ) (i : ℕ) (a : ℕ) : Fin r :=
  if h : ∃ j : Fin r, a ∈ stageWin S κ D i j then Classical.choose h else ⟨0, NeZero.pos r⟩

lemma mem_stageWin_iff {k r : ℕ} {S : FlagSystem k r} {κ D : ℝ} (hD : 1 < D) (hκ0 : 0 < κ)
    {i : ℕ} {j : Fin r} {a : ℕ} :
    a ∈ stageWin S κ D i j ↔
      1 ≤ a ∧ D ^ (S.c j.succ) < (a : ℝ) ∧ (a : ℝ) ≤ (stepScale D κ i) ^ (S.c j.castSucc) := by
  unfold stageWin
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hc1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
    have hc0 : 0 ≤ S.c j.castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have haD : (a : ℝ) ≤ D := calc (a : ℝ)
        ≤ (stepScale D κ i) ^ (S.c j.castSucc) := h3
      _ ≤ D ^ (S.c j.castSucc) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (stepScale_le_D hD hκ0 i) hc0
      _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc1
      _ = D := Real.rpow_one D
    exact ⟨⟨h1, Nat.le_floor haD⟩, h2, h3⟩

lemma stageWin_disjoint {k r : ℕ} (S : FlagSystem k r) {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) (i : ℕ) {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
    Disjoint (stageWin S κ D i j₁) (stageWin S κ D i j₂) := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  rw [mem_stageWin_iff hD hκ0] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : S.c j₂.castSucc ≤ S.c j₁.succ := flag_c_antitone S (by show j₁.1 + 1 ≤ j₂.1; omega)
    have hc0 : 0 ≤ S.c j₂.castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have hpow : (stepScale D κ i) ^ (S.c j₂.castSucc) ≤ D ^ (S.c j₁.succ) := calc
      (stepScale D κ i) ^ (S.c j₂.castSucc)
        ≤ D ^ (S.c j₂.castSucc) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (stepScale_le_D hD hκ0 i) hc0
      _ ≤ D ^ (S.c j₁.succ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc
    linarith
  · have hc : S.c j₁.castSucc ≤ S.c j₂.succ := flag_c_antitone S (by show j₂.1 + 1 ≤ j₁.1; omega)
    have hc0 : 0 ≤ S.c j₁.castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
    have hpow : (stepScale D κ i) ^ (S.c j₁.castSucc) ≤ D ^ (S.c j₂.succ) := calc
      (stepScale D κ i) ^ (S.c j₁.castSucc)
        ≤ D ^ (S.c j₁.castSucc) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (stepScale_le_D hD hκ0 i) hc0
      _ ≤ D ^ (S.c j₂.succ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc
    linarith

lemma winStage_eq_of_mem {k r : ℕ} [NeZero r] {S : FlagSystem k r} {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) {i : ℕ} {j : Fin r} {a : ℕ} (ha : a ∈ stageWin S κ D i j) :
    winStage S κ D i a = j := by
  have hex : ∃ j', a ∈ stageWin S κ D i j' := ⟨j, ha⟩
  unfold winStage; rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  by_contra hne
  exact Finset.disjoint_left.mp (stageWin_disjoint S hD hκ0 i hne) hspec ha

lemma stageWin_mono {k r : ℕ} (S : FlagSystem k r) {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (j : Fin r) :
    stageWin S κ D i₁ j ⊆ stageWin S κ D i₂ j := by
  intro a ha
  rw [mem_stageWin_iff hD hκ0] at ha ⊢
  have hc0 : 0 ≤ S.c j.castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
  refine ⟨ha.1, ha.2.1, le_trans ha.2.2 ?_⟩
  exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (stepScale_mono hD hκ0 hle) hc0

lemma stepWin_mono {k r : ℕ} (S : FlagSystem k r) {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) :
    stepWin S κ D i₁ ⊆ stepWin S κ D i₂ := by
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, stageWin_mono S hD hκ0 hle j haj⟩

lemma winStage_mono_eq {k r : ℕ} [NeZero r] {S : FlagSystem k r} {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) {a : ℕ}
    (ha : a ∈ stepWin S κ D i₁) :
    winStage S κ D i₂ a = winStage S κ D i₁ a := by
  rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
  rw [winStage_eq_of_mem hD hκ0 haj, winStage_eq_of_mem hD hκ0 (stageWin_mono S hD hκ0 hle j haj)]

lemma stepWin_subset_halfOpenWindow {k r : ℕ} (S : FlagSystem k r) {κ D : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) (i : ℕ) :
    stepWin S κ D i ⊆ halfOpenWindow D (S.c (Fin.last r)) := by
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
  rw [mem_stageWin_iff hD hκ0] at haj
  rw [mem_halfOpenWindow_iff]
  have hc_lo : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
  have hc1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
  have hc0 : 0 ≤ S.c j.castSucc := le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last _))
  refine ⟨haj.1, lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc_lo) haj.2.1, ?_⟩
  calc (a : ℝ)
      ≤ (stepScale D κ i) ^ (S.c j.castSucc) := haj.2.2
    _ ≤ D ^ (S.c j.castSucc) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (stepScale_le_D hD hκ0 i) hc0
    _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) hc1
    _ = D := Real.rpow_one D

/-- Complete bins at scale `D_i = stepScale D κ i` lie inside `stepWin S κ D i` with matching stage. -/
lemma retainedDomain_subset_stepWin {k r : ℕ} [NeZero r] {S : FlagSystem k r}
    {h κ D : ℝ} (hD : 1 < D) (hh : 0 < h) (hh_w : ∀ j : Fin r, h < S.width j)
    (hκ0 : 0 < κ) (hκ_h : κ ≤ h / 2) (hκ_half : κ ≤ 1 / 2) (i : ℕ) :
    retainedDomain S h (stepScale D κ i) ⊆ stepWin S κ D i ∧
    ∀ a ∈ retainedDomain S h (stepScale D κ i),
      winStage S κ D i a = elemStage S h (stepScale D κ i) a := by
  set Di := stepScale D κ i
  have hDi : 1 < Di := one_lt_stepScale hD hκ_half i
  have hD_pos : 0 < D := by linarith
  have hmem_stage : ∀ a ∈ retainedDomain S h Di,
      a ∈ stageWin S κ D i (elemStage S h Di a) := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨q, hq, haq⟩
    have hst : elemStage S h Di a = binStage S h Di q := elemStage_eq_binStage hDi hq haq
    rw [hst]
    set j := binStage S h Di q
    have hq_sp := (mem_stageBins_iff hDi (le_of_lt hh)).mp (mem_stageBins_binStage hq)
    have ha_ioc := Finset.mem_Ioc.mp haq
    have ha_lo : Di * Real.exp (-((q + 1 : ℕ) : ℝ)) < (a : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Di * Real.exp (-((q + 1 : ℕ) : ℝ)))
      have h2 : ((Nat.floor (Di * Real.exp (-((q + 1 : ℕ) : ℝ))) + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast ha_ioc.1
      push_cast at h1 h2 ⊢; linarith
    have ha_hi : (a : ℝ) ≤ Di * Real.exp (-(q : ℝ)) :=
      le_trans (by exact_mod_cast ha_ioc.2) (Nat.floor_le (by positivity))
    have ha1 : 1 ≤ a := by
      have hge1 : (1 : ℝ) ≤ Di ^ (S.c j.succ + h) :=
        Real.one_le_rpow (le_of_lt hDi)
          (by linarith [le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last j.succ))])
      have : (1 : ℝ) < (a : ℝ) := lt_of_le_of_lt (le_trans hge1 hq_sp.1) ha_lo
      have : 1 < a := by exact_mod_cast this
      omega
    have hexp_gt : S.c j.succ < (1 - κ / ((i + 1 : ℕ) : ℝ)) * (S.c j.succ + h) := by
      have hc1 : S.c j.succ + h ≤ 1 := by
        have h1 : S.c j.castSucc ≤ 1 := le_trans (flag_c_antitone S (Fin.zero_le _)) S.hc_le_one
        have h2 := hh_w j; unfold FlagSystem.width at h2; linarith
      have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      have hdiv : κ / ((i + 1 : ℕ) : ℝ) ≤ κ := div_le_self (le_of_lt hκ0) hi1
      have hnn : 0 ≤ S.c j.succ + h := by
        linarith [le_trans S.hc_nonneg (flag_c_antitone S (Fin.le_last j.succ))]
      nlinarith
    have hD_lt_Di : D ^ (S.c j.succ) < Di ^ (S.c j.succ + h) := by
      dsimp only [Di, stepScale]
      rw [← Real.rpow_mul (le_of_lt hD_pos)]
      exact Real.rpow_lt_rpow_of_exponent_lt hD hexp_gt
    rw [mem_stageWin_iff hD hκ0]
    exact ⟨ha1, lt_trans hD_lt_Di (lt_of_le_of_lt hq_sp.1 ha_lo), le_trans ha_hi hq_sp.2⟩
  refine ⟨fun a ha => Finset.mem_biUnion.mpr ⟨elemStage S h Di a, Finset.mem_univ _, hmem_stage a ha⟩,
    fun a ha => winStage_eq_of_mem hD hκ0 (hmem_stage a ha)⟩

/-! ## Stage-compatible lattice sets `stepLattice` -/

/-- A word `θ : A → (Fin k → Bool)` is stage-compatible with respect to `stageFn`. -/
def IsStageCompat {k r : ℕ} (S : FlagSystem k r) (stageFn : ℕ → Fin r)
    (A : Finset ℕ) (θ : A → (Fin k → Bool)) : Prop :=
  ∀ a : A, boolToRat (θ a) ∈ S.V (stageFn a.1).succ

/-- Set of `B`-coordinate tuples realized by nondegenerate stage-compatible words on `A`. -/
noncomputable def latticeSet {k r d : ℕ} (S : FlagSystem k r) (B : IntegralAdaptedBasis S d)
    (stageFn : ℕ → Fin r) (A : Finset ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ.filter (fun θ : A → (Fin k → Bool) =>
    IsNondegenerateWord A θ ∧ IsStageCompat S stageFn A θ)).image (coordsOfWord B A)

/-- Random realization inside `stepWin S κ D i`. -/
noncomputable def stepSet {k r : ℕ} (S : FlagSystem k r) (κ D : ℝ) (i : ℕ) (ω : ℕ → Bool) : Finset ℕ :=
  (stepWin S κ D i).filter (fun a => ω a)

/-- Realizable nondegenerate `B`-coordinate lattice set at step `i`. -/
noncomputable def stepLattice {k r d : ℕ} [NeZero r] (S : FlagSystem k r) (B : IntegralAdaptedBasis S d)
    (κ D : ℝ) (i : ℕ) (ω : ℕ → Bool) : Finset (Fin d → ℤ) :=
  latticeSet S B (winStage S κ D i) (stepSet S κ D i ω)

/-- Extending a word `θ` on `A₁ ⊆ A₂` by `fun _ => false` preserves nondegeneracy, compatibility,
and sum vector. -/
lemma extend_word_false {k r : ℕ} {S : FlagSystem k r} {sf₁ sf₂ : ℕ → Fin r}
    {A₁ A₂ : Finset ℕ} (hsub : A₁ ⊆ A₂) (hsf : ∀ a ∈ A₁, sf₂ a = sf₁ a)
    (θ : A₁ → (Fin k → Bool)) :
    let θ' : A₂ → (Fin k → Bool) := fun a => if ha : a.1 ∈ A₁ then θ ⟨a.1, ha⟩ else fun _ => false
    (IsNondegenerateWord A₁ θ → IsNondegenerateWord A₂ θ') ∧
    (IsStageCompat S sf₁ A₁ θ → IsStageCompat S sf₂ A₂ θ') ∧
    wordIntSum A₂ θ' = wordIntSum A₁ θ := by
  intro θ'
  refine ⟨?_, ?_, ?_⟩
  · intro hnd x y hxy
    obtain ⟨a, ha⟩ := hnd x y hxy
    refine ⟨⟨a.1, hsub a.2⟩, ?_⟩
    simpa [θ', a.2] using ha
  · intro hcomp a
    dsimp only [θ']
    split_ifs with ha
    · rw [hsf a.1 ha]; exact hcomp ⟨a.1, ha⟩
    · have h0 : boolToRat (fun _ : Fin k => false) = 0 := by ext i; simp [boolToRat]
      rw [h0]; exact Submodule.zero_mem _
  · ext i
    unfold wordIntSum
    have h1 : (∑ a : A₂, (a.1 : ℤ) * boolToInt (θ' a) i) =
        ∑ a ∈ A₂, if ha : a ∈ A₁ then (a : ℤ) * boolToInt (θ ⟨a, ha⟩) i else 0 := by
      rw [← Finset.sum_attach A₂]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only [θ']
      split_ifs with ha
      · rfl
      · simp [boolToInt]
    rw [h1, ← Finset.sum_subset hsub (fun a _ ha => dif_neg ha), ← Finset.sum_attach A₁]
    refine Finset.sum_congr rfl (fun a _ => by simp [a.2])

lemma card_nondegSumClasses_le_stepLattice {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {h κ D : ℝ}
    (hD : 1 < D) (hh : 0 < h) (hh_w : ∀ j : Fin r, h < S.width j)
    (hκ0 : 0 < κ) (hκ_h : κ ≤ h / 2) (hκ_half : κ ≤ 1 / 2) (i : ℕ) (ω : ℕ → Bool) :
    ((nondegSumClasses S (elemStage S h (stepScale D κ i))
        (retainedSet S h (stepScale D κ i) ω)).card : ℝ) ≤
      ((stepLattice S B κ D i ω).card : ℝ) := by
  exact_mod_cast (show (nondegSumClasses S (elemStage S h (stepScale D κ i))
      (retainedSet S h (stepScale D κ i) ω)).card ≤ (stepLattice S B κ D i ω).card by
    have ⟨hdom_sub, hstage_eq⟩ := retainedDomain_subset_stepWin (S := S) hD hh hh_w hκ0 hκ_h hκ_half i
    set A₁ := retainedSet S h (stepScale D κ i) ω
    set A₂ := stepSet S κ D i ω
    have hAsub : A₁ ⊆ A₂ := Finset.filter_subset_filter _ hdom_sub
    have hsf : ∀ a ∈ A₁, winStage S κ D i a = elemStage S h (stepScale D κ i) a :=
      fun a ha => hstage_eq a (Finset.mem_filter.mp ha).1
    let f (x : (Fin k → ℚ) ⧸ diagSubspace k) : Fin d → ℤ :=
      if hx : ∃ θ : A₁ → (Fin k → Bool),
          IsNondegenerateWord A₁ θ ∧ 0 < wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ ∧
          wordClass A₁ θ = x then
        coordsOfWord B A₁ (Classical.choose hx)
      else 0
    have hcompat_of_pos : ∀ θ : A₁ → (Fin k → Bool),
        0 < wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ →
        IsStageCompat S (elemStage S h (stepScale D κ i)) A₁ θ := by
      intro θ hpos a
      apply S.hμ_supp
      intro h0
      have hprod0 : wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) h0
      linarith
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨θ₀, hθ₀, rfl⟩
      have hθ₀' := (Finset.mem_filter.mp hθ₀).2
      have hex : ∃ θ : A₁ → (Fin k → Bool),
          IsNondegenerateWord A₁ θ ∧ 0 < wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ ∧
          wordClass A₁ θ = wordClass A₁ θ₀ := ⟨θ₀, hθ₀'.1, hθ₀'.2, rfl⟩
      dsimp only [f]; rw [dif_pos hex]
      set θ := Classical.choose hex
      have hθ := Classical.choose_spec hex
      have ⟨hnd', hcomp', hsum'⟩ := extend_word_false (S := S) hAsub hsf θ
      let θ' : A₂ → (Fin k → Bool) := fun a => if ha : a.1 ∈ A₁ then θ ⟨a.1, ha⟩ else fun _ => false
      have hmem' : θ' ∈ Finset.univ.filter (fun ψ : A₂ → (Fin k → Bool) =>
          IsNondegenerateWord A₂ ψ ∧ IsStageCompat S (winStage S κ D i) A₂ ψ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd' hθ.1, hcomp' (hcompat_of_pos θ hθ.2.1)⟩
      have hceq : coordsOfWord B A₁ θ = coordsOfWord B A₂ θ' := by
        unfold coordsOfWord; rw [hsum']
      rw [hceq]
      exact Finset.mem_image_of_mem _ hmem'
    · intro x₁ hx₁ x₂ hx₂ hfeq
      rcases Finset.mem_image.mp hx₁ with ⟨θ₁₀, hθ₁₀, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨θ₂₀, hθ₂₀, rfl⟩
      have hex₁ : ∃ θ : A₁ → (Fin k → Bool),
          IsNondegenerateWord A₁ θ ∧ 0 < wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ ∧
          wordClass A₁ θ = wordClass A₁ θ₁₀ :=
        ⟨θ₁₀, (Finset.mem_filter.mp hθ₁₀).2.1, (Finset.mem_filter.mp hθ₁₀).2.2, rfl⟩
      have hex₂ : ∃ θ : A₁ → (Fin k → Bool),
          IsNondegenerateWord A₁ θ ∧ 0 < wordWeight S (elemStage S h (stepScale D κ i)) A₁ θ ∧
          wordClass A₁ θ = wordClass A₁ θ₂₀ :=
        ⟨θ₂₀, (Finset.mem_filter.mp hθ₂₀).2.1, (Finset.mem_filter.mp hθ₂₀).2.2, rfl⟩
      dsimp only [f] at hfeq
      rw [dif_pos hex₁, dif_pos hex₂] at hfeq
      set θ₁ := Classical.choose hex₁
      set θ₂ := Classical.choose hex₂
      have hθ₁ := Classical.choose_spec hex₁
      have hθ₂ := Classical.choose_spec hex₂
      have ht1 : ∀ a : A₁, boolToRat (θ₁ a) ∈ S.V (Fin.last r) := fun a =>
        flag_V_monotone S (Fin.le_last _) (hcompat_of_pos θ₁ hθ₁.2.1 a)
      have ht2 : ∀ a : A₁, boolToRat (θ₂ a) ∈ S.V (Fin.last r) := fun a =>
        flag_V_monotone S (Fin.le_last _) (hcompat_of_pos θ₂ hθ₂.2.1 a)
      rw [← hθ₁.2.2, ← hθ₂.2.2]
      exact (coordsOfWord_eq_iff_wordClass_eq B ht1 ht2).mp hfeq)

lemma stepLattice_mono {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {κ D : ℝ} (hD : 1 < D) (hκ0 : 0 < κ)
    {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (ω : ℕ → Bool) :
    stepLattice S B κ D i₁ ω ⊆ stepLattice S B κ D i₂ ω := by
  intro s hs
  rcases Finset.mem_image.mp hs with ⟨θ, hθ, rfl⟩
  have hθ' := (Finset.mem_filter.mp hθ).2
  have hAsub : stepSet S κ D i₁ ω ⊆ stepSet S κ D i₂ ω :=
    Finset.filter_subset_filter _ (stepWin_mono S hD hκ0 hle)
  have hsf : ∀ a ∈ stepSet S κ D i₁ ω, winStage S κ D i₂ a = winStage S κ D i₁ a :=
    fun a ha => winStage_mono_eq hD hκ0 hle (Finset.mem_filter.mp ha).1
  have ⟨hnd', hcomp', hsum'⟩ := extend_word_false (S := S) hAsub hsf θ
  let θ' : stepSet S κ D i₂ ω → (Fin k → Bool) :=
    fun a => if ha : a.1 ∈ stepSet S κ D i₁ ω then θ ⟨a.1, ha⟩ else fun _ => false
  have hmem' : θ' ∈ Finset.univ.filter (fun ψ =>
      IsNondegenerateWord (stepSet S κ D i₂ ω) ψ ∧
      IsStageCompat S (winStage S κ D i₂) (stepSet S κ D i₂ ω) ψ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd' hθ'.1, hcomp' hθ'.2⟩
  have hceq : coordsOfWord B (stepSet S κ D i₁ ω) θ = coordsOfWord B (stepSet S κ D i₂ ω) θ' := by
    unfold coordsOfWord; rw [hsum']
  rw [hceq]
  exact Finset.mem_image_of_mem _ hmem'

lemma hasKEqualSums_of_zero_mem_stepLattice {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {κ D : ℝ} (hD : 1 < D) (hκ0 : 0 < κ) (i : ℕ) {ω : ℕ → Bool}
    (h0 : 0 ∈ stepLattice S B κ D i ω) :
    HasKEqualSums (randomSet ω ∩ (halfOpenWindow D (S.c (Fin.last r)) : Set ℕ)) k := by
  have hk : 0 < k := by have := two_le_k_of_flag S; omega
  rcases Finset.mem_image.mp h0 with ⟨θ, hθ, hcz⟩
  have hθ' := (Finset.mem_filter.mp hθ).2
  refine hasKEqualSums_of_zero_coords hk B ?_ hθ'.1 ?_ hcz
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact ⟨ha'.2, stepWin_subset_halfOpenWindow S hD hκ0 i ha'.1⟩
  · intro a; exact flag_V_monotone S (Fin.le_last _) (hθ'.2 a)

/-! ## Coordinate box bound via `bool_coords_stage_support` and Markov -/

/-- Every `s ∈ stepLattice S B κ D i ω` satisfies `|s t| ≤ ∑_{a ≤ ⌊y_{B.stage t}⌋, ω a} a`. -/
lemma stepLattice_coord_le {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {κ D : ℝ} (hD : 1 < D) (hκ0 : 0 < κ) (hκ_half : κ ≤ 1 / 2)
    (i : ℕ) (ω : ℕ → Bool) {s : Fin d → ℤ} (hs : s ∈ stepLattice S B κ D i ω) (t : Fin d) :
    |(s t : ℝ)| ≤
      ∑ a ∈ (Finset.Icc 1 (Nat.floor ((stepScale D κ i) ^ (S.c (B.stage t).castSucc)))).filter
        (fun a => ω a), (a : ℝ) := by
  rcases Finset.mem_image.mp hs with ⟨θ, hθ, rfl⟩
  have hcomp : IsStageCompat S (winStage S κ D i) (stepSet S κ D i ω) θ :=
    (Finset.mem_filter.mp hθ).2.2
  have hex_a : ∀ a : stepSet S κ D i ω,
      ∃ (a0 : ℤ) (c : Fin d → ℤ),
        (∀ t' : Fin d, |c t'| ≤ 1) ∧
        (∀ t' : Fin d, winStage S κ D i a.1 < B.stage t' → c t' = 0) ∧
        ∀ x : Fin k, boolToInt (θ a) x = a0 + ∑ t' : Fin d, c t' * boolToInt (B.basis t') x :=
    fun a => bool_coords_stage_support B (hcomp a)
  choose a0 ca hca_bd hca_supp hca_eq using hex_a
  have htop : (fun x => (wordIntSum (stepSet S κ D i ω) θ x : ℚ)) ∈ S.V (Fin.last r) :=
    wordIntSum_mem_top S (fun a => flag_V_monotone S (Fin.le_last _) (hcomp a))
  have hexp : ∀ x : Fin k, wordIntSum (stepSet S κ D i ω) θ x =
      (∑ a : stepSet S κ D i ω, (a.1 : ℤ) * a0 a) +
      ∑ t' : Fin d, (∑ a : stepSet S κ D i ω, (a.1 : ℤ) * ca a t') * boolToInt (B.basis t') x := by
    intro x; unfold wordIntSum
    simp_rw [hca_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  have hceq : coordsOfWord B (stepSet S κ D i ω) θ =
      fun t' => ∑ a : stepSet S κ D i ω, (a.1 : ℤ) * ca a t' :=
    coordsOfIntVec_eq_of_expansion B htop hexp
  rw [hceq]
  set Bt := (Finset.Icc 1 (Nat.floor ((stepScale D κ i) ^ (S.c (B.stage t).castSucc)))).filter (fun a => ω a)
  have hDi : 1 < stepScale D κ i := one_lt_stepScale hD hκ_half i
  have htri : |((∑ a : stepSet S κ D i ω, (a.1 : ℤ) * ca a t : ℤ) : ℝ)| ≤
      ∑ a : stepSet S κ D i ω, if a.1 ∈ Bt then (a.1 : ℝ) else 0 := by
    push_cast
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a _ => ?_))
    by_cases hst : B.stage t ≤ winStage S κ D i a.1
    · have ha_mem : a.1 ∈ Bt := by
        have ha_set := Finset.mem_filter.mp a.2
        rcases Finset.mem_biUnion.mp ha_set.1 with ⟨j, _, haj⟩
        have hjeq : winStage S κ D i a.1 = j := winStage_eq_of_mem hD hκ0 haj
        rw [mem_stageWin_iff hD hκ0] at haj
        have hle_j : B.stage t ≤ j := hjeq ▸ hst
        have hc_le : S.c j.castSucc ≤ S.c (B.stage t).castSucc :=
          flag_c_antitone S (Fin.castSucc_le_castSucc_iff.mpr hle_j)
        have ha_le : (a.1 : ℝ) ≤ (stepScale D κ i) ^ (S.c (B.stage t).castSucc) :=
          le_trans haj.2.2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hDi) hc_le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haj.1, Nat.le_floor ha_le⟩, ha_set.2⟩
      rw [if_pos ha_mem, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : |(ca a t : ℝ)| ≤ 1 := by exact_mod_cast hca_bd a t
      nlinarith [Nat.cast_nonneg (α := ℝ) a.1]
    · have hlt : winStage S κ D i a.1 < B.stage t := not_le.mp hst
      rw [hca_supp a t hlt]; simp; split_ifs <;> positivity
  refine le_trans htri ?_
  change (∑ a ∈ (stepSet S κ D i ω).attach, if a.1 ∈ Bt then (a.1 : ℝ) else 0) ≤ _
  rw [Finset.sum_attach (stepSet S κ D i ω) (fun a => if a ∈ Bt then (a : ℝ) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => Nat.cast_nonneg _)
  intro a ha; exact (Finset.mem_filter.mp ha).2

/-- Expectation of `∑_{a ∈ [1, M], ω a = true} a` under `fgkMeasure` equals `M`. -/
lemma fgk_integral_weighted_sum (M : ℕ) :
    ∫ ω, (∑ a ∈ (Finset.Icc 1 M).filter (fun a => ω a), (a : ℝ)) ∂fgkMeasure = (M : ℝ) := by
  have hrew : ∀ ω : ℕ → Bool,
      (∑ a ∈ (Finset.Icc 1 M).filter (fun a => ω a), (a : ℝ)) =
      ∑ a ∈ Finset.Icc 1 M, {ω' : ℕ → Bool | ω' a = true}.indicator (fun _ => (a : ℝ)) ω := by
    intro ω
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : ω a = true
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω' : ℕ → Bool | ω' a = true} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω' : ℕ → Bool | ω' a = true} from h)]
  simp_rw [hrew]
  have hm_a : ∀ a : ℕ, MeasurableSet {ω' : ℕ → Bool | ω' a = true} := fun a => by
    change MeasurableSet ((fun ω' : ℕ → Bool => ω' a) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply a) (MeasurableSet.singleton true)
  have hint : ∀ a ∈ Finset.Icc 1 M,
      Integrable ({ω' : ℕ → Bool | ω' a = true}.indicator (fun _ => (a : ℝ))) fgkMeasure :=
    fun a _ => (integrable_const _).indicator (hm_a a)
  rw [integral_finsetSum _ hint]
  have hterm : ∀ a ∈ Finset.Icc 1 M,
      ∫ ω, {ω' : ℕ → Bool | ω' a = true}.indicator (fun _ => (a : ℝ)) ω ∂fgkMeasure = 1 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hm : MeasurableSet {ω' : ℕ → Bool | ω' a = true} := hm_a a
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, Measure.real,
      fgkMeasure_coord_true a ha1, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ ha0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

/-- Coordinate box event probability: with probability `≥ 1 - δ`, every `s ∈ stepLattice`
lies in `∏_t [-(r/δ) y_{B.stage t}, (r/δ) y_{B.stage t}]`. -/
theorem fgkMeasure_box_compl_le {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) {κ D δ : ℝ}
    (hD : 1 < D) (hκ0 : 0 < κ) (hκ_half : κ ≤ 1 / 2) (hδ0 : 0 < δ) (i : ℕ) :
    let BoxEvent : Set (ℕ → Bool) :=
      {ω | ∀ s ∈ stepLattice S B κ D i ω, ∀ t : Fin d,
        |(s t : ℝ)| ≤ ((r : ℝ) / δ) * (stepScale D κ i) ^ (S.c (B.stage t).castSucc)}
    (fgkMeasure BoxEventᶜ).toReal ≤ δ := by
  intro BoxEvent
  let Mj (j : Fin r) : ℕ := Nat.floor ((stepScale D κ i) ^ (S.c j.castSucc))
  let BadJ (j : Fin r) : Set (ℕ → Bool) :=
    {ω | ((r : ℝ) / δ) * (stepScale D κ i) ^ (S.c j.castSucc) <
      ∑ a ∈ (Finset.Icc 1 (Mj j)).filter (fun a => ω a), (a : ℝ)}
  have hsub : BoxEventᶜ ⊆ ⋃ j : Fin r, BadJ j := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, BadJ, Set.mem_ofPred_eq, not_lt] at hnot
    apply hω
    intro s hs t
    exact le_trans (stepLattice_coord_le B hD hκ0 hκ_half i ω hs t) (hnot (B.stage t))
  have hBadJ_le : ∀ j : Fin r, (fgkMeasure (BadJ j)).toReal ≤ δ / (r : ℝ) := by
    intro j
    set thresh := ((r : ℝ) / δ) * (stepScale D κ i) ^ (S.c j.castSucc)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have hDi_pos : 0 < stepScale D κ i := lt_trans (by norm_num) (one_lt_stepScale hD hκ_half i)
    have hth_pos : 0 < thresh := mul_pos (div_pos hr_pos hδ0) (Real.rpow_pos_of_pos hDi_pos _)
    have hm : MeasurableSet (BadJ j) := by
      let P : (Finset.Icc 1 (Mj j) → Bool) → Prop :=
        fun f => thresh < ∑ a ∈ (Finset.Icc 1 (Mj j)).filter
          (fun a => if ha : a ∈ Finset.Icc 1 (Mj j) then f ⟨a, ha⟩ else false), (a : ℝ)
      have hEq : BadJ j = {ω | P ((Finset.Icc 1 (Mj j)).restrict ω)} := by
        ext ω; simp only [BadJ, P, Set.mem_ofPred_eq, Finset.restrict]
        have hfilt : (Finset.Icc 1 (Mj j)).filter (fun a => ω a) =
            (Finset.Icc 1 (Mj j)).filter (fun a => if ha : a ∈ Finset.Icc 1 (Mj j) then ω a else false) := by
          ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, h⟩; exact ⟨ha, by simp [ha, h]⟩
          · rintro ⟨ha, h⟩; simp [ha] at h; exact ⟨ha, h⟩
        rw [hfilt]; exact Iff.rfl
      rw [hEq]; exact measurableSet_restrict_pred (Finset.Icc 1 (Mj j)) P
    have hint_sum : Integrable (fun ω => ∑ a ∈ (Finset.Icc 1 (Mj j)).filter (fun a => ω a), (a : ℝ)) fgkMeasure := by
      have hrew : (fun ω : ℕ → Bool => ∑ a ∈ (Finset.Icc 1 (Mj j)).filter (fun a => ω a), (a : ℝ)) =
          (fun f : Finset.Icc 1 (Mj j) → Bool =>
            ∑ a ∈ (Finset.Icc 1 (Mj j)).filter
              (fun a => if ha : a ∈ Finset.Icc 1 (Mj j) then f ⟨a, ha⟩ else false), (a : ℝ)) ∘
          (fun ω (x : Finset.Icc 1 (Mj j)) => ω x.1) := by
        ext ω; simp only [Function.comp_apply]
        congr 1; ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, h⟩; exact ⟨ha, by simp [ha, h]⟩
        · rintro ⟨ha, h⟩; simp [ha] at h; exact ⟨ha, h⟩
      have hmeas : Measurable (fun (ω : ℕ → Bool) => ∑ a ∈ (Finset.Icc 1 (Mj j)).filter (fun a => ω a), (a : ℝ)) := by
        rw [hrew]; exact (measurable_of_finite _).comp (measurable_pi_lambda _ (fun x => measurable_pi_apply x.1))
      refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ a ∈ Finset.Icc 1 (Mj j), (a : ℝ))
        (Filter.Eventually.of_forall (fun ω => ?_))
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hle_int : ∫ ω, (BadJ j).indicator (fun _ => thresh) ω ∂fgkMeasure ≤
        ∫ ω, (∑ a ∈ (Finset.Icc 1 (Mj j)).filter (fun a => ω a), (a : ℝ)) ∂fgkMeasure := by
      refine integral_mono ((integrable_const thresh).indicator hm) hint_sum (fun ω => ?_)
      by_cases hω : ω ∈ BadJ j
      · rw [Set.indicator_of_mem hω]; exact le_of_lt hω
      · rw [Set.indicator_of_notMem hω]; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, Measure.real,
      fgk_integral_weighted_sum (Mj j)] at hle_int
    have hfl_le : (Mj j : ℝ) ≤ (stepScale D κ i) ^ (S.c j.castSucc) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hDi_pos _))
    have h1 : (fgkMeasure (BadJ j)).toReal * thresh ≤ (δ / (r : ℝ)) * thresh := by
      have hEq : (δ / (r : ℝ)) * thresh = (stepScale D κ i) ^ (S.c j.castSucc) := by
        dsimp [thresh]; field_simp [ne_of_gt hr_pos, ne_of_gt hδ0]
      linarith
    exact le_of_mul_le_mul_right h1 hth_pos
  have hmeas_le : fgkMeasure BoxEventᶜ ≤ ∑ j : Fin r, fgkMeasure (BadJ j) := by
    refine le_trans (measure_mono hsub) ?_
    simpa using measure_biUnion_finset_le (Finset.univ : Finset (Fin r)) BadJ
  have htr : (fgkMeasure BoxEventᶜ).toReal ≤ ∑ j : Fin r, (fgkMeasure (BadJ j)).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => measure_ne_top _ _)) hmeas_le
  refine le_trans htr ?_
  calc ∑ j : Fin r, (fgkMeasure (BadJ j)).toReal
      ≤ ∑ _j : Fin r, (δ / (r : ℝ)) := Finset.sum_le_sum (fun j _ => hBadJ_le j)
    _ = (r : ℝ) * (δ / (r : ℝ)) := by simp
    _ = δ := mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr (NeZero.ne r))

end EqualSumsRandomSets
