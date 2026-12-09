import EqualSumsRandomSets.LatticeAmplification
import EqualSumsRandomSets.FinEntropyTools

/-!
# General Block-Echelon Subflag Elimination and Interval-Budget Criterion

Formalizes Manuscript pp. 3–4 & 8–9 ("Paying for each missing coordinate"):
- `isRetained B W j t`: greedy retained basis index in block `B.stage t ≤ j` for subflag `W`.
- `isRetained_anti`: retained indices shrink monotonically as `j` grows, so each coordinate's
  retained set is either empty or a contiguous interval `[B.stage t, tMax]`.
- `card_isRetained_eq_codim`: the number of retained indices up to level `j` equals `W.codim j.succ`.
- `quotientEntropy_ge_sum_retained`: reverse chain rule + conditional independence bound.
- `strictEntropyCondition_of_interval_budget`: Manuscript eq. (2), proving `StrictEntropyCondition S`
  simultaneously for ALL rational subflags `W`.
-/

open Finset
open scoped BigOperators Classical

namespace EqualSumsRandomSets

/-! ## Block-echelon retained indices `isRetained` -/

/-- Preceding basis columns in the same stage block as `t`. -/
def prevBlockSpan {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d) (t : Fin d) :
    Submodule ℚ (Fin k → ℚ) :=
  Submodule.span ℚ ((fun t' => boolToRat (B.basis t')) '' {t' : Fin d | B.stage t' = B.stage t ∧ t' < t})

/-- Basis index `t : Fin d` is greedily retained at level `j : Fin r` for subflag `W` iff
`B.stage t ≤ j` and `boolToRat (B.basis t)` is independent of earlier blocks, `W_j ∩ V_i`,
and preceding columns of block `i = B.stage t`. -/
def isRetained {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    (W : Subflag S) (j : Fin r) (t : Fin d) : Prop :=
  B.stage t ≤ j ∧
  boolToRat (B.basis t) ∉
    (W.W j.succ ⊓ S.V (B.stage t).succ) ⊔ S.V (B.stage t).castSucc ⊔ prevBlockSpan B t

lemma isRetained_anti {k r d : ℕ} {S : FlagSystem k r} (B : IntegralAdaptedBasis S d)
    (W : Subflag S) {j₁ j₂ : Fin r} {t : Fin d}
    (ht : B.stage t ≤ j₁) (hjj : j₁ ≤ j₂) (hret : isRetained B W j₂ t) :
    isRetained B W j₁ t := by
  refine ⟨ht, fun hmem => hret.2 ?_⟩
  have hW_mono : W.W j₁.succ ≤ W.W j₂.succ := by
    have haux : ∀ m : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + m < r + 1) → W.W x ≤ W.W ⟨x.1 + m, hx⟩ := by
      intro m; induction m with
      | zero => intro x _; exact le_rfl
      | succ m ih =>
        intro x hx
        exact le_trans (ih x (by omega)) (W.hW_mono ⟨x.1 + m, by omega⟩)
    have hres := haux (j₂.succ.1 - j₁.succ.1) j₁.succ (by omega)
    have hEq : (⟨j₁.succ.1 + (j₂.succ.1 - j₁.succ.1), by omega⟩ : Fin (r + 1)) = j₂.succ := by
      ext; simp; omega
    rwa [hEq] at hres
  have hle : (W.W j₁.succ ⊓ S.V (B.stage t).succ) ⊔ S.V (B.stage t).castSucc ⊔ prevBlockSpan B t ≤
      (W.W j₂.succ ⊓ S.V (B.stage t).succ) ⊔ S.V (B.stage t).castSucc ⊔ prevBlockSpan B t :=
    sup_le_sup_right (sup_le_sup_right (inf_le_inf_right _ hW_mono) _) _
  exact hle hmem

/-- Stage-`i` subspace equals `S.V i.castSucc ⊔ span {boolToRat (B.basis t) | B.stage t = i}`. -/
lemma stage_eq_prev_sup_block {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (i : Fin r) :
    S.V i.succ = S.V i.castSucc ⊔
      Submodule.span ℚ ((fun t => boolToRat (B.basis t)) '' {t : Fin d | B.stage t = i}) := by
  apply le_antisymm
  · rw [B.h_span i, Submodule.span_le]
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · apply Submodule.mem_sup_left
      have h1 : constOne k ∈ S.V 0 := by rw [S.hV0]; exact Submodule.subset_span rfl
      exact flag_V_monotone S (Fin.zero_le _) h1
    · have ht' : B.stage t ≤ i := ht
      rcases eq_or_lt_of_le ht' with rfl | hlt
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl, rfl⟩)
      · apply Submodule.mem_sup_left
        have hi0 : 0 < i.1 := by
          have : (B.stage t).1 < i.1 := hlt; omega
        set ip : Fin r := ⟨i.1 - 1, by omega⟩
        have hip : ip.succ = i.castSucc := by ext; simp [ip]; omega
        rw [← hip, B.h_span ip]
        refine Submodule.subset_span (Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩)
        show (B.stage t).1 ≤ i.1 - 1; have : (B.stage t).1 < i.1 := hlt; omega
  · refine sup_le (le_of_lt (S.hV_mono i)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [← ht]; exact basis_mem_stage B t

/-- Cardinality of retained indices in block `i` at level `j`. -/
lemma card_isRetained_block {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (W : Subflag S) (j i : Fin r) (hij : i ≤ j) :
    (Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)).card =
      (Module.finrank ℚ (S.V i.succ) - Module.finrank ℚ (S.V i.castSucc)) -
      (Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.succ) - Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.castSucc)) := by
  let M0 : Submodule ℚ (Fin k → ℚ) := (W.W j.succ ⊓ S.V i.succ) ⊔ S.V i.castSucc
  -- Inductively add `boolToRat (B.basis t)` for `t.1 < m` with `B.stage t = i`!
  let M (m : ℕ) : Submodule ℚ (Fin k → ℚ) :=
    M0 ⊔ Submodule.span ℚ ((fun t => boolToRat (B.basis t)) '' {t : Fin d | B.stage t = i ∧ t.1 < m})
  have hM_step : ∀ (m : ℕ) (hm : m ≤ d),
      Module.finrank ℚ (M m) = Module.finrank ℚ M0 +
        (Finset.univ.filter (fun t : Fin d => t.1 < m ∧ B.stage t = i ∧ isRetained B W j t)).card := by
    intro m
    induction m with
    | zero =>
      intro _
      have hM0 : M 0 = M0 := by simp [M]
      have hemp : Finset.univ.filter (fun t : Fin d => t.1 < 0 ∧ B.stage t = i ∧ isRetained B W j t) = ∅ := by
        ext t; simp
      rw [hM0, hemp]; simp
    | succ m ih =>
      intro hm
      set t0 : Fin d := ⟨m, by omega⟩
      by_cases hst : B.stage t0 = i
      · have hM_eq : M (m + 1) = M m ⊔ Submodule.span ℚ {boolToRat (B.basis t0)} := by
          dsimp only [M]
          rw [sup_assoc M0, ← Submodule.span_union]
          congr 2
          ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht2) with hlt | heq
            · exact Or.inl ⟨t, ⟨ht1, hlt⟩, rfl⟩
            · exact Or.inr (congrArg (fun u => boolToRat (B.basis u)) (Fin.ext heq))
          · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | rfl)
            · exact ⟨t, ⟨ht1, Nat.lt_succ_of_lt ht2⟩, rfl⟩
            · exact ⟨t0, ⟨hst, Nat.lt_succ_self m⟩, rfl⟩
        have hM_prev_eq : M m = (W.W j.succ ⊓ S.V (B.stage t0).succ) ⊔ S.V (B.stage t0).castSucc ⊔
            prevBlockSpan B t0 := by
          rw [hst]; dsimp only [M, M0, prevBlockSpan]; congr 2
          ext t; simp only [hst, Fin.lt_def, t0]
        by_cases hmem : boolToRat (B.basis t0) ∈ M m
        · have hnot : ¬isRetained B W j t0 := fun h => h.2 (hM_prev_eq ▸ hmem)
          have hM_same : M (m + 1) = M m := by
            rw [hM_eq, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem
          have hf_same : Finset.univ.filter (fun t : Fin d => t.1 < m + 1 ∧ B.stage t = i ∧ isRetained B W j t) =
              Finset.univ.filter (fun t : Fin d => t.1 < m ∧ B.stage t = i ∧ isRetained B W j t) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, h1, h2⟩
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact ⟨hlt', h1, h2⟩
              · exfalso; have htEq : t = t0 := Fin.ext heq; exact hnot (htEq ▸ h2)
            · rintro ⟨hlt, h1, h2⟩; exact ⟨Nat.lt_succ_of_lt hlt, h1, h2⟩
          rw [hM_same, hf_same]; exact ih (by omega)
        · have hret : isRetained B W j t0 := ⟨hst ▸ hij, fun h => hmem (hM_prev_eq.symm ▸ h)⟩
          have hfr_add : Module.finrank ℚ (M (m + 1)) = Module.finrank ℚ (M m) + 1 := by
            rw [hM_eq]
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq (M m) (Submodule.span ℚ {boolToRat (B.basis t0)})
            have hinf : M m ⊓ Submodule.span ℚ {boolToRat (B.basis t0)} = ⊥ := by
              rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
              rcases Submodule.mem_span_singleton.mp hv2 with ⟨c, rfl⟩
              by_cases hc : c = 0
              · subst hc; simp
              · exfalso; apply hmem
                have := (M m).smul_mem c⁻¹ hv1
                rwa [inv_smul_smul₀ hc] at this
            have hspan1 : Module.finrank ℚ (Submodule.span ℚ {boolToRat (B.basis t0)}) = 1 :=
              finrank_span_singleton (fun h0 => hmem (h0 ▸ Submodule.zero_mem _))
            rw [hinf, finrank_bot, add_zero, hspan1] at hmod
            exact hmod
          have hf_ins : Finset.univ.filter (fun t : Fin d => t.1 < m + 1 ∧ B.stage t = i ∧ isRetained B W j t) =
              insert t0 (Finset.univ.filter (fun t : Fin d => t.1 < m ∧ B.stage t = i ∧ isRetained B W j t)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, h1, h2⟩
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact Or.inr ⟨hlt', h1, h2⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hlt, h1, h2⟩)
              · exact ⟨Nat.lt_succ_self m, hst, hret⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, h1, h2⟩
          have hnot_in : t0 ∉ Finset.univ.filter (fun t : Fin d => t.1 < m ∧ B.stage t = i ∧ isRetained B W j t) := by
            simp [t0]
          rw [hfr_add, hf_ins, Finset.card_insert_of_notMem hnot_in, ih (by omega)]; omega
      · -- `B.stage t0 ≠ i`: neither `M` nor the filter changes!
        have hM_same : M (m + 1) = M m := by
          dsimp only [M]; congr 2; ext v
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            refine ⟨t, ⟨ht1, ?_⟩, rfl⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht2) with hlt | heq
            · exact hlt
            · exfalso; have htEq : t = t0 := Fin.ext heq; exact hst (htEq ▸ ht1)
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨t, ⟨ht1, Nat.lt_succ_of_lt ht2⟩, rfl⟩
        have hf_same : Finset.univ.filter (fun t : Fin d => t.1 < m + 1 ∧ B.stage t = i ∧ isRetained B W j t) =
            Finset.univ.filter (fun t : Fin d => t.1 < m ∧ B.stage t = i ∧ isRetained B W j t) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, h1, h2⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
            · exact ⟨hlt', h1, h2⟩
            · exfalso; have htEq : t = t0 := Fin.ext heq; exact hst (htEq ▸ h1)
          · rintro ⟨hlt, h1, h2⟩; exact ⟨Nat.lt_succ_of_lt hlt, h1, h2⟩
        rw [hM_same, hf_same]; exact ih (by omega)
  have hMd_eq : M d = S.V i.succ := by
    apply le_antisymm
    · refine sup_le (sup_le inf_le_right (le_of_lt (S.hV_mono i))) ?_
      rw [Submodule.span_le]; rintro _ ⟨t, ⟨ht, _⟩, rfl⟩; rw [← ht]; exact basis_mem_stage B t
    · rw [stage_eq_prev_sup_block B i]
      refine sup_le (le_trans le_sup_right le_sup_left) ?_
      refine le_trans ?_ le_sup_right
      apply Submodule.span_mono
      rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, t.2⟩, rfl⟩
  have hfilt_d : Finset.univ.filter (fun t : Fin d => t.1 < d ∧ B.stage t = i ∧ isRetained B W j t) =
      Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t) := by
    ext t; simp
  have hstep_d := hM_step d le_rfl
  rw [hMd_eq, hfilt_d] at hstep_d
  -- Modular law for `M0 = (W_j ⊓ V_{i+1}) ⊔ V_i`:
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W.W j.succ ⊓ S.V i.succ) (S.V i.castSucc)
  have hinf_eq : (W.W j.succ ⊓ S.V i.succ) ⊓ S.V i.castSucc = W.W j.succ ⊓ S.V i.castSucc := by
    rw [inf_assoc, inf_eq_right.mpr (le_of_lt (S.hV_mono i))]
  rw [hinf_eq] at hmod
  have h1 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.castSucc) ≤ Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.succ) :=
    Submodule.finrank_mono (inf_le_inf_left _ (le_of_lt (S.hV_mono i)))
  have h2 : Module.finrank ℚ (S.V i.castSucc) ≤ Module.finrank ℚ (S.V i.succ) :=
    Submodule.finrank_mono (le_of_lt (S.hV_mono i))
  change Module.finrank ℚ (S.V i.succ) = Module.finrank ℚ M0 + _ at hstep_d
  have hM0_fr : Module.finrank ℚ M0 + Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.castSucc) =
      Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.succ) + Module.finrank ℚ (S.V i.castSucc) := hmod
  omega

/-- Total retained indices up to level `j` equals `W.codim j.succ`. -/
theorem card_isRetained_eq_codim {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (W : Subflag S) (j : Fin r) :
    (Finset.univ.filter (fun t : Fin d => isRetained B W j t)).card = W.codim j.succ := by
  have hpart : (Finset.univ.filter (fun t : Fin d => isRetained B W j t)).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j),
        (Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)).card := by
    have hbi : Finset.univ.filter (fun t : Fin d => isRetained B W j t) =
        (Finset.univ.filter (fun i : Fin r => i ≤ j)).biUnion
          (fun i => Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨B.stage t, h.1, rfl, h⟩, fun ⟨_, _, heq, h⟩ => h⟩
    have hdisj : ((Finset.univ.filter (fun i : Fin r => i ≤ j) : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun i => Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hbi, Finset.card_biUnion hdisj]
  rw [hpart]
  -- Telescope over `i ≤ j`!
  have htel : ∀ (m : ℕ) (hm : m < r),
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ m),
        ((Module.finrank ℚ (S.V i.succ) - Module.finrank ℚ (S.V i.castSucc)) -
          (Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.succ) - Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.castSucc))) =
      Module.finrank ℚ (S.V (⟨m, hm⟩ : Fin r).succ) - Module.finrank ℚ ↥(W.W j.succ ⊓ S.V (⟨m, hm⟩ : Fin r).succ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hf : Finset.univ.filter (fun i : Fin r => i.1 ≤ 0) = {⟨0, hm⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton]
      have h0 : (⟨0, hm⟩ : Fin r).castSucc = 0 := rfl
      have hinf0 : W.W j.succ ⊓ S.V 0 = S.V 0 := by
        rw [inf_eq_right, S.hV0, ← W.hW0]
        have haux : ∀ n : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + n < r + 1) → W.W x ≤ W.W ⟨x.1 + n, hx⟩ := by
          intro n; induction n with
          | zero => intro x _; exact le_rfl
          | succ n ih => intro x hx; exact le_trans (ih x (by omega)) (W.hW_mono ⟨x.1 + n, by omega⟩)
        have hres := haux j.succ.1 0 (by simp)
        have hEq : (⟨(0 : Fin (r + 1)).1 + j.succ.1, by simp⟩ : Fin (r + 1)) = j.succ := by ext; simp
        rwa [hEq] at hres
      rw [h0, hinf0]
      have h1 : Module.finrank ℚ (S.V 0) ≤ Module.finrank ℚ (S.V (⟨0, hm⟩ : Fin r).succ) :=
        Submodule.finrank_mono (le_of_lt (S.hV_mono ⟨0, hm⟩))
      have h2 : Module.finrank ℚ (S.V 0) ≤ Module.finrank ℚ ↥(W.W j.succ ⊓ S.V (⟨0, hm⟩ : Fin r).succ) :=
        Submodule.finrank_mono (le_inf (by
          rw [S.hV0, ← W.hW0]
          have haux : ∀ n : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + n < r + 1) → W.W x ≤ W.W ⟨x.1 + n, hx⟩ := by
            intro n; induction n with
            | zero => intro x _; exact le_rfl
            | succ n ih => intro x hx; exact le_trans (ih x (by omega)) (W.hW_mono ⟨x.1 + n, by omega⟩)
          have hres := haux j.succ.1 0 (by simp)
          have hEq : (⟨(0 : Fin (r + 1)).1 + j.succ.1, by simp⟩ : Fin (r + 1)) = j.succ := by ext; simp
          rwa [hEq] at hres) (le_of_lt (S.hV_mono ⟨0, hm⟩)))
      have h3 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V (⟨0, hm⟩ : Fin r).succ) ≤ Module.finrank ℚ (S.V (⟨0, hm⟩ : Fin r).succ) :=
        Submodule.finrank_mono inf_le_right
      omega
    | succ m ih =>
      intro hm
      set i0 : Fin r := ⟨m + 1, hm⟩
      have hsplit : Finset.univ.filter (fun i : Fin r => i.1 ≤ m + 1) =
          insert i0 (Finset.univ.filter (fun i : Fin r => i.1 ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
      have hnot : i0 ∉ Finset.univ.filter (fun i : Fin r => i.1 ≤ m) := by simp [i0]
      rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
      have hEq : (⟨m, by omega⟩ : Fin r).succ = i0.castSucc := by ext; simp [i0]
      rw [hEq]
      have h1 : Module.finrank ℚ (S.V i0.castSucc) ≤ Module.finrank ℚ (S.V i0.succ) :=
        Submodule.finrank_mono (le_of_lt (S.hV_mono i0))
      have h2 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.castSucc) ≤ Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.succ) :=
        Submodule.finrank_mono (inf_le_inf_left _ (le_of_lt (S.hV_mono i0)))
      have h3 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.castSucc) ≤ Module.finrank ℚ (S.V i0.castSucc) :=
        Submodule.finrank_mono inf_le_right
      have h4 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.succ) ≤ Module.finrank ℚ (S.V i0.succ) :=
        Submodule.finrank_mono inf_le_right
      have h5 : Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.succ) - Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i0.castSucc) ≤
          Module.finrank ℚ (S.V i0.succ) - Module.finrank ℚ (S.V i0.castSucc) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W.W j.succ ⊓ S.V i0.succ) (S.V i0.castSucc)
        have hinf : (W.W j.succ ⊓ S.V i0.succ) ⊓ S.V i0.castSucc = W.W j.succ ⊓ S.V i0.castSucc := by
          rw [inf_assoc, inf_eq_right.mpr (le_of_lt (S.hV_mono i0))]
        have hsup : Module.finrank ℚ ↥((W.W j.succ ⊓ S.V i0.succ) ⊔ S.V i0.castSucc) ≤ Module.finrank ℚ (S.V i0.succ) :=
          Submodule.finrank_mono (sup_le inf_le_right (le_of_lt (S.hV_mono i0)))
        rw [hinf] at hmod; omega
      omega
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ≤ j),
      (Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1),
        ((Module.finrank ℚ (S.V i.succ) - Module.finrank ℚ (S.V i.castSucc)) -
          (Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.succ) - Module.finrank ℚ ↥(W.W j.succ ⊓ S.V i.castSucc))) :=
    Finset.sum_congr rfl (fun i hi => card_isRetained_block B W j i (Finset.mem_filter.mp hi).2)
  rw [hcongr, htel j.1 j.2]
  have hinf_j : W.W j.succ ⊓ S.V j.succ = W.W j.succ := inf_eq_left.mpr (W.hW_le j.succ)
  rw [hinf_j]; rfl

/-- Retained vectors in block `i` are linearly independent modulo `W.W j.succ ⊔ S.V i.castSucc`. -/
lemma retained_linearIndep_mod {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (W : Subflag S) (j i : Fin r)
    {c : Fin d → ℚ} (hc_supp : ∀ t : Fin d, ¬(B.stage t = i ∧ isRetained B W j t) → c t = 0)
    (hmem : (∑ t : Fin d, c t • boolToRat (B.basis t)) ∈ W.W j.succ ⊔ S.V i.castSucc) :
    ∀ t : Fin d, c t = 0 := by
  by_contra hne
  push Not at hne
  let nz : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => c t ≠ 0)
  have hnz_ne : nz.Nonempty := by
    rcases hne with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  set tMax := nz.max' hnz_ne
  have htMax_nz : c tMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
  have htMax_ret : B.stage tMax = i ∧ isRetained B W j tMax := by
    by_contra hnot; exact htMax_nz (hc_supp tMax hnot)
  -- Express `boolToRat (B.basis tMax)` in `(W_j ⊔ V_i) ⊔ prevBlockSpan B tMax`:
  have hsum_eq : (∑ t : Fin d, c t • boolToRat (B.basis t)) =
      c tMax • boolToRat (B.basis tMax) +
      ∑ t ∈ nz.erase tMax, c t • boolToRat (B.basis t) := by
    have h1 : (∑ t : Fin d, c t • boolToRat (B.basis t)) = ∑ t ∈ nz, c t • boolToRat (B.basis t) := by
      refine (Finset.sum_subset (Finset.subset_univ nz) (fun t _ ht => ?_)).symm
      have h0 : c t = 0 := by simpa [nz] using ht
      simp [h0]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.max'_mem nz hnz_ne)]
  have hrest_in : (∑ t ∈ nz.erase tMax, c t • boolToRat (B.basis t)) ∈ prevBlockSpan B tMax := by
    refine Submodule.sum_mem _ (fun t ht => Submodule.smul_mem _ _ ?_)
    have htnz : t ∈ nz := Finset.mem_of_mem_erase ht
    have ht_ret : B.stage t = i ∧ isRetained B W j t := by
      by_contra hnot; exact (Finset.mem_filter.mp htnz).2 (hc_supp t hnot)
    have ht_lt : t < tMax := lt_of_le_of_ne (Finset.le_max' nz t htnz) (Finset.ne_of_mem_erase ht)
    exact Submodule.subset_span ⟨t, ⟨ht_ret.1.trans htMax_ret.1.symm, ht_lt⟩, rfl⟩
  -- Since `boolToRat (B.basis tMax) ∈ S.V i.succ` and `prevBlockSpan B tMax ≤ S.V i.succ`,
  -- modular law gives `boolToRat (B.basis tMax) ∈ (W_j ⊓ V_{i+1}) ⊔ V_i ⊔ prevBlockSpan B tMax`!
  rcases Submodule.mem_sup.mp hmem with ⟨w, hw, v, hv, hwv⟩
  have hw_in_V : w ∈ S.V i.succ := by
    have hsum_in_V : (∑ t : Fin d, c t • boolToRat (B.basis t)) ∈ S.V i.succ := by
      refine Submodule.sum_mem _ (fun t _ => ?_)
      by_cases hct : c t = 0
      · simp [hct]
      · have hst : B.stage t = i := (by by_contra h; exact hct (hc_supp t (fun h' => h h'.1)))
        rw [← hst]; exact Submodule.smul_mem _ _ (basis_mem_stage B t)
    have hv_in_V : v ∈ S.V i.succ := le_of_lt (S.hV_mono i) hv
    have hw_eq : w = (∑ t : Fin d, c t • boolToRat (B.basis t)) - v := by
      rw [← hwv, add_sub_cancel_right]
    rw [hw_eq]; exact Submodule.sub_mem _ hsum_in_V hv_in_V
  have hsum_in_M : (∑ t : Fin d, c t • boolToRat (B.basis t)) ∈
      (W.W j.succ ⊓ S.V (B.stage tMax).succ) ⊔ S.V (B.stage tMax).castSucc ⊔ prevBlockSpan B tMax := by
    rw [← hwv, htMax_ret.1]
    exact Submodule.mem_sup_left (Submodule.add_mem_sup (Submodule.mem_inf.mpr ⟨hw, hw_in_V⟩) hv)
  have hrest_in_M : (∑ t ∈ nz.erase tMax, c t • boolToRat (B.basis t)) ∈
      (W.W j.succ ⊓ S.V (B.stage tMax).succ) ⊔ S.V (B.stage tMax).castSucc ⊔ prevBlockSpan B tMax :=
    Submodule.mem_sup_right hrest_in
  have hc_in_M : c tMax • boolToRat (B.basis tMax) ∈
      (W.W j.succ ⊓ S.V (B.stage tMax).succ) ⊔ S.V (B.stage tMax).castSucc ⊔ prevBlockSpan B tMax := by
    have hsub := Submodule.sub_mem _ hsum_in_M hrest_in_M
    rwa [hsum_eq, add_sub_cancel_right] at hsub
  have hb_in_M := Submodule.smul_mem _ (c tMax)⁻¹ hc_in_M
  rw [inv_smul_smul₀ htMax_nz] at hb_in_M
  exact htMax_ret.2.2 hb_in_M

/-! ## Reverse chain rule bound for `quotientEntropy` -/

/-- Canonical finite-valued coset map `b ↦ [boolToRat b] ∈ boolCosets U`. -/
noncomputable def cosetOf {k : ℕ} (U : Submodule ℚ (Fin k → ℚ)) (b : Fin k → Bool) :
    boolCosets U :=
  ⟨Submodule.Quotient.mk (p := U) (boolToRat b), Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩

/-- `quotientEntropy` of a pushforward law equals `rvEntropy` of `cosetOf`. -/
lemma quotientEntropy_eq_rvEntropy {k : ℕ} {Ω : Type*} [Fintype Ω]
    {ν : Ω → ℝ} (b_of : Ω → (Fin k → Bool)) (U : Submodule ℚ (Fin k → ℚ)) :
    quotientEntropy (pushforwardLaw ν b_of) U = rvEntropy ν (fun ω => cosetOf U (b_of ω)) := by
  unfold quotientEntropy rvEntropy finEntropy
  rw [← Finset.sum_attach (boolCosets U)]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  congr 1
  unfold cosetMass pushforwardLaw
  have h1 : ∀ b : Fin k → Bool,
      (if Submodule.Quotient.mk (p := U) (boolToRat b) = C.1 then ∑ ω : Ω, if b_of ω = b then ν ω else 0 else 0) =
      ∑ ω : Ω, if Submodule.Quotient.mk (p := U) (boolToRat b) = C.1 ∧ b_of ω = b then ν ω else 0 := by
    intro b; by_cases hb : Submodule.Quotient.mk (p := U) (boolToRat b) = C.1 <;> simp [hb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hC : Submodule.Quotient.mk (p := U) (boolToRat (b_of ω)) = C.1
  · have hEq : cosetOf U (b_of ω) = C := Subtype.ext hC
    rw [if_pos hEq]
    rw [Finset.sum_eq_single (b_of ω) (fun b _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [hC]
  · have hNe : cosetOf U (b_of ω) ≠ C := fun h => hC (congrArg Subtype.val h)
    rw [if_neg hNe]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs with hb
    · exfalso; exact hC (hb.2.symm ▸ hb.1)
    · rfl

/-- Clamped integer coordinate in `{-1, 0, 1}` as a finite type `Finset.Icc (-1 : ℤ) 1`. -/
noncomputable def clampCoord (z : ℤ) : Finset.Icc (-1 : ℤ) 1 :=
  if h : z ∈ Finset.Icc (-1 : ℤ) 1 then ⟨z, h⟩ else ⟨0, by decide⟩

lemma clampCoord_val_of_abs_le {z : ℤ} (hz : |z| ≤ 1) : (clampCoord z).1 = z := by
  have hmem : z ∈ Finset.Icc (-1 : ℤ) 1 := Finset.mem_Icc.mpr (abs_le.mp hz)
  simp [clampCoord, hmem]

/-- **Reverse Chain Rule Bound (`quotientEntropy_ge_sum_retained`)**:
For stage `j`, if `S.μ j = pushforwardLaw ν b_of` on a finite probability space `(Ω, ν)`
and for each block `i ≤ j` either `h_lb` is `≤ 0` on block `i` OR there is an auxiliary
datum `F i` determining strictly later coordinates and rendering block `i` conditionally
independent with marginal conditional entropies `≥ h_lb`, then
`∑_{t retained at j} h_lb t ≤ quotientEntropy (S.μ j) (W.W j.succ)`. -/
theorem quotientEntropy_ge_sum_retained {k r d : ℕ} {S : FlagSystem k r}
    (B : IntegralAdaptedBasis S d) (W : Subflag S) (j : Fin r)
    {Ω : Type*} [Fintype Ω] {ν : Ω → ℝ} (hν0 : ∀ ω, 0 ≤ ν ω)
    (b_of : Ω → (Fin k → Bool)) (hμ_eq : S.μ j = pushforwardLaw ν b_of)
    (hsupp : ∀ ω : Ω, 0 < ν ω → boolToRat (b_of ω) ∈ S.V j.succ)
    (h_lb : Fin d → ℝ)
    (hblock : ∀ i : Fin r, i ≤ j →
      (∀ t : Fin d, B.stage t = i → h_lb t ≤ 0) ∨
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Ω → α),
        (∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → F ω₁ = F ω₂ →
          ∀ t : Fin d, i < B.stage t →
            coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t =
            coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t) ∧
        (∀ z : α, pushforwardLaw ν F z ≠ 0 →
          let Bi : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => B.stage t = i)
          let A : Fin d → Ω → Finset.Icc (-1 : ℤ) 1 :=
            fun t ω => clampCoord (coordsOfIntVec B (fun x => boolToInt (b_of ω) x) t)
          ∀ v : Bi → Finset.Icc (-1 : ℤ) 1,
            rvCondLaw ν (fun ω (t : Bi) => A t.1 ω) F z v =
              ∏ t : Bi, rvCondLaw ν (A t.1) F z (v t)) ∧
        (∀ t : Fin d, B.stage t = i →
          h_lb t ≤ rvCondEntropy ν
            (fun ω => clampCoord (coordsOfIntVec B (fun x => boolToInt (b_of ω) x) t)) F)) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin d => isRetained B W j t), h_lb t ≤
      quotientEntropy (S.μ j) (W.W j.succ) := by
  rw [hμ_eq, quotientEntropy_eq_rvEntropy]
  -- Define increasing subspaces `Um m := W.W j.succ ⊔ S.V m` for `m : Fin (r + 1)`!
  let Um (m : Fin (r + 1)) : Submodule ℚ (Fin k → ℚ) := W.W j.succ ⊔ S.V m
  let Qm (m : Fin (r + 1)) (ω : Ω) : boolCosets (Um m) := cosetOf (Um m) (b_of ω)
  -- For `m₁ ≤ m₂`, `Qm m₁` determines `Qm m₂`!
  have hQ_det : ∀ (m₁ m₂ : Fin (r + 1)), m₁ ≤ m₂ →
      ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → Qm m₁ ω₁ = Qm m₁ ω₂ → Qm m₂ ω₁ = Qm m₂ ω₂ := by
    intro m₁ m₂ hm ω₁ ω₂ _ _ hq
    apply Subtype.ext
    have hq' : Submodule.Quotient.mk (p := Um m₁) (boolToRat (b_of ω₁)) =
        Submodule.Quotient.mk (p := Um m₁) (boolToRat (b_of ω₂)) := congrArg Subtype.val hq
    change Submodule.Quotient.mk (p := Um m₂) (boolToRat (b_of ω₁)) =
        Submodule.Quotient.mk (p := Um m₂) (boolToRat (b_of ω₂))
    rw [Submodule.Quotient.eq] at hq' ⊢
    exact sup_le_sup_left (flag_V_monotone S hm) _ hq'
  -- Telescope `rvEntropy ν (Qm 0) = rvEntropy ν (Qm j.succ) + ∑_{i ≤ j} rvCondEntropy ν (Qm i.castSucc) (Qm i.succ)`!
  have htel : ∀ (m : ℕ) (hm : m < r),
      rvEntropy ν (Qm 0) = rvEntropy ν (Qm (⟨m, hm⟩ : Fin r).succ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ m),
          rvCondEntropy ν (Qm i.castSucc) (Qm i.succ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hf : Finset.univ.filter (fun i : Fin r => i.1 ≤ 0) = {⟨0, hm⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton]
      exact rvEntropy_eq_add_cond_of_det hν0 (Qm 0) (Qm (⟨0, hm⟩ : Fin r).succ)
        (hQ_det 0 _ (Fin.zero_le _))
    | succ m ih =>
      intro hm
      set i0 : Fin r := ⟨m + 1, hm⟩
      have hsplit : Finset.univ.filter (fun i : Fin r => i.1 ≤ m + 1) =
          insert i0 (Finset.univ.filter (fun i : Fin r => i.1 ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
      have hnot : i0 ∉ Finset.univ.filter (fun i : Fin r => i.1 ≤ m) := by simp [i0]
      rw [hsplit, Finset.sum_insert hnot]
      have h1 := ih (by omega)
      have hEq : (⟨m, by omega⟩ : Fin r).succ = i0.castSucc := by ext; simp [i0]
      rw [hEq] at h1
      have h2 := rvEntropy_eq_add_cond_of_det hν0 (Qm i0.castSucc) (Qm i0.succ)
        (hQ_det i0.castSucc i0.succ (Nat.le_succ _))
      linarith
  have hUm0 : Um 0 = W.W j.succ := by
    dsimp only [Um]; rw [sup_eq_left, S.hV0, ← W.hW0]
    have haux : ∀ n : ℕ, ∀ x : Fin (r + 1), (hx : x.1 + n < r + 1) → W.W x ≤ W.W ⟨x.1 + n, hx⟩ := by
      intro n; induction n with
      | zero => intro x _; exact le_rfl
      | succ n ih => intro x hx; exact le_trans (ih x (by omega)) (W.hW_mono ⟨x.1 + n, by omega⟩)
    have hres := haux j.succ.1 0 (by simp)
    have hEq : (⟨(0 : Fin (r + 1)).1 + j.succ.1, by simp⟩ : Fin (r + 1)) = j.succ := by ext; simp
    rwa [hEq] at hres
  have hQ0_ent : rvEntropy ν (Qm 0) = rvEntropy ν (fun ω => cosetOf (W.W j.succ) (b_of ω)) := by
    dsimp only [Qm]; rw [hUm0]
  have hQj_nn : 0 ≤ rvEntropy ν (Qm j.succ) := by
    unfold rvEntropy
    refine finEntropy_nonneg (pushforwardLaw_nonneg hν0 _) ?_
    rw [sum_pushforwardLaw]
    have hsum1 : ∑ ω : Ω, ν ω = 1 := by
      rw [← sum_pushforwardLaw ν b_of, ← hμ_eq, S.hμ_sum j]
    exact le_of_eq hsum1
  -- Partition `retained` by `i ≤ j`!
  have hpart : (∑ t ∈ Finset.univ.filter (fun t : Fin d => isRetained B W j t), h_lb t) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1),
        ∑ t ∈ Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t), h_lb t := by
    have hbi : Finset.univ.filter (fun t : Fin d => isRetained B W j t) =
        (Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1)).biUnion
          (fun i => Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨B.stage t, h.1, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    have hdisj : ((Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1) : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun i => Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hbi, Finset.sum_biUnion hdisj]
  -- Bound each block `i ≤ j`: `∑_{t in block i, retained} h_lb t ≤ rvCondEntropy ν (Qm i.castSucc) (Qm i.succ)`!
  have hper_i : ∀ i ∈ Finset.univ.filter (fun i : Fin r => i.1 ≤ j.1),
      (∑ t ∈ Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t), h_lb t) ≤
        rvCondEntropy ν (Qm i.castSucc) (Qm i.succ) := by
    intro i hi
    have hij : i ≤ j := (Finset.mem_filter.mp hi).2
    rcases hblock i hij with hle0 | ⟨α, hFinα, hDecα, F, hF_det_hi, hF_indep, hF_ent⟩
    · refine le_trans ?_ (rvCondEntropy_nonneg hν0 (Qm i.castSucc) (Qm i.succ))
      exact Finset.sum_nonpos (fun t ht => hle0 t (Finset.mem_filter.mp ht).2.1)
    · let Bi : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => B.stage t = i)
      let Ri : Finset (Fin d) := Finset.univ.filter (fun t : Fin d => B.stage t = i ∧ isRetained B W j t)
      have hRi_sub : Ri ⊆ Bi := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.1⟩
      let A : Fin d → Ω → Finset.Icc (-1 : ℤ) 1 :=
        fun t ω => clampCoord (coordsOfIntVec B (fun x => boolToInt (b_of ω) x) t)
      have hA_val : ∀ (ω : Ω) (hω : 0 < ν ω) (t : Fin d),
          (A t ω).1 = coordsOfIntVec B (fun x => boolToInt (b_of ω) x) t := by
        intro ω hω t
        obtain ⟨a0, a, ha_bd, _, ha_eq⟩ := bool_coords_stage_support B (hsupp ω hω)
        have htop : (fun x => (boolToInt (b_of ω) x : ℚ)) ∈ S.V (Fin.last r) := by
          have hEq : (fun x => (boolToInt (b_of ω) x : ℚ)) = boolToRat (b_of ω) := by
            ext x; exact (boolToRat_eq_intCast _ x).symm
          rw [hEq]; exact flag_V_monotone S (Fin.le_last _) (hsupp ω hω)
        have hceq := coordsOfIntVec_eq_of_expansion B htop ha_eq
        dsimp only [A]; rw [hceq]; exact clampCoord_val_of_abs_le (ha_bd t)
      -- 1. `F` determines `Qm i.succ` on support!
      have hF_det_Q : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ → F ω₁ = F ω₂ → Qm i.succ ω₁ = Qm i.succ ω₂ := by
        intro ω₁ ω₂ h1 h2 hF
        apply Subtype.ext
        change Submodule.Quotient.mk (p := Um i.succ) (boolToRat (b_of ω₁)) =
          Submodule.Quotient.mk (p := Um i.succ) (boolToRat (b_of ω₂))
        rw [Submodule.Quotient.eq]
        have htop1 : (fun x => (boolToInt (b_of ω₁) x : ℚ)) ∈ S.V (Fin.last r) := by
          have hEq : (fun x => (boolToInt (b_of ω₁) x : ℚ)) = boolToRat (b_of ω₁) := by ext x; exact (boolToRat_eq_intCast _ x).symm
          rw [hEq]; exact flag_V_monotone S (Fin.le_last _) (hsupp ω₁ h1)
        have htop2 : (fun x => (boolToInt (b_of ω₂) x : ℚ)) ∈ S.V (Fin.last r) := by
          have hEq : (fun x => (boolToInt (b_of ω₂) x : ℚ)) = boolToRat (b_of ω₂) := by ext x; exact (boolToRat_eq_intCast _ x).symm
          rw [hEq]; exact flag_V_monotone S (Fin.le_last _) (hsupp ω₂ h2)
        obtain ⟨a0₁, ha₁⟩ := coordsOfIntVec_spec B htop1
        obtain ⟨a0₂, ha₂⟩ := coordsOfIntVec_spec B htop2
        have hdiff_eq : boolToRat (b_of ω₁) - boolToRat (b_of ω₂) =
            ((a0₁ - a0₂ : ℤ) : ℚ) • constOne k +
            ∑ t : Fin d, ((coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t -
              coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t : ℤ) : ℚ) • boolToRat (B.basis t) := by
          ext x
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, constOne, mul_one]
          have h1x : boolToRat (b_of ω₁) x = (a0₁ : ℚ) +
              ∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t : ℚ) * boolToRat (B.basis t) x := by
            have := congrArg (Int.cast (R := ℚ)) (ha₁ x); push_cast at this
            rw [boolToRat_eq_intCast]; simp_rw [boolToRat_eq_intCast]; exact this
          have h2x : boolToRat (b_of ω₂) x = (a0₂ : ℚ) +
              ∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℚ) * boolToRat (B.basis t) x := by
            have := congrArg (Int.cast (R := ℚ)) (ha₂ x); push_cast at this
            rw [boolToRat_eq_intCast]; simp_rw [boolToRat_eq_intCast]; exact this
          rw [h1x, h2x]; push_cast; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
        rw [hdiff_eq]
        refine Submodule.mem_sup_right (Submodule.add_mem _ ?_ (Submodule.sum_mem _ (fun t _ => ?_)))
        · have h1V : constOne k ∈ S.V i.succ := by
            rw [B.h_span i]; exact Submodule.subset_span (Set.mem_insert _ _)
          exact Submodule.smul_mem _ _ h1V
        · by_cases hlt : i < B.stage t
          · rw [hF_det_hi ω₁ ω₂ h1 h2 hF t hlt, sub_self]; simp
          · have hle : B.stage t ≤ i := not_lt.mp hlt
            exact Submodule.smul_mem _ _ (flag_V_monotone S (Nat.succ_le_succ hle) (basis_mem_stage B t))
      -- 2. Given `(F ω, A|_{Bi \ Ri} ω)` and `Qm i.castSucc ω`, `A|_{Ri} ω` is uniquely determined!
      have hdet_Ri : ∀ ω₁ ω₂ : Ω, 0 < ν ω₁ → 0 < ν ω₂ →
          Qm i.castSucc ω₁ = Qm i.castSucc ω₂ →
          (F ω₁, fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω₁) =
            (F ω₂, fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω₂) →
          (fun (t : Ri) => A t.1 ω₁) = (fun (t : Ri) => A t.1 ω₂) := by
        intro ω₁ ω₂ h1 h2 hq hFU
        have hF : F ω₁ = F ω₂ := congrArg Prod.fst hFU
        have hU : (fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω₁) =
            (fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω₂) := congrArg Prod.snd hFU
        have htop1 : (fun x => (boolToInt (b_of ω₁) x : ℚ)) ∈ S.V (Fin.last r) := by
          have hEq : (fun x => (boolToInt (b_of ω₁) x : ℚ)) = boolToRat (b_of ω₁) := by ext x; exact (boolToRat_eq_intCast _ x).symm
          rw [hEq]; exact flag_V_monotone S (Fin.le_last _) (hsupp ω₁ h1)
        have htop2 : (fun x => (boolToInt (b_of ω₂) x : ℚ)) ∈ S.V (Fin.last r) := by
          have hEq : (fun x => (boolToInt (b_of ω₂) x : ℚ)) = boolToRat (b_of ω₂) := by ext x; exact (boolToRat_eq_intCast _ x).symm
          rw [hEq]; exact flag_V_monotone S (Fin.le_last _) (hsupp ω₂ h2)
        obtain ⟨a0₁, ha₁⟩ := coordsOfIntVec_spec B htop1
        obtain ⟨a0₂, ha₂⟩ := coordsOfIntVec_spec B htop2
        have hdiff_in : boolToRat (b_of ω₁) - boolToRat (b_of ω₂) ∈ W.W j.succ ⊔ S.V i.castSucc := by
          have hq' : Submodule.Quotient.mk (p := Um i.castSucc) (boolToRat (b_of ω₁)) =
              Submodule.Quotient.mk (p := Um i.castSucc) (boolToRat (b_of ω₂)) := congrArg Subtype.val hq
          exact (Submodule.Quotient.eq (p := Um i.castSucc)).mp hq'
        let c : Fin d → ℚ := fun t =>
          if B.stage t = i ∧ isRetained B W j t then
            ((coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t -
              coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t : ℤ) : ℚ)
          else 0
        have hc_in : (∑ t : Fin d, c t • boolToRat (B.basis t)) ∈ W.W j.succ ⊔ S.V i.castSucc := by
          -- Express `boolToRat (b_of ω₁) - boolToRat (b_of ω₂) - ∑ c t • basis t` as an element of `S.V i.castSucc`!
          have hrem : boolToRat (b_of ω₁) - boolToRat (b_of ω₂) - ∑ t : Fin d, c t • boolToRat (B.basis t) ∈
              S.V i.castSucc := by
            have hEq_rem : boolToRat (b_of ω₁) - boolToRat (b_of ω₂) - ∑ t : Fin d, c t • boolToRat (B.basis t) =
                ((a0₁ - a0₂ : ℤ) : ℚ) • constOne k +
                ∑ t : Fin d, (if B.stage t < i then
                  ((coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t -
                    coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t : ℤ) : ℚ) else 0) • boolToRat (B.basis t) := by
              ext x
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, constOne, mul_one]
              have h1x : boolToRat (b_of ω₁) x = (a0₁ : ℚ) +
                  ∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t : ℚ) * boolToRat (B.basis t) x := by
                have := congrArg (Int.cast (R := ℚ)) (ha₁ x); push_cast at this
                rw [boolToRat_eq_intCast]; simp_rw [boolToRat_eq_intCast]; exact this
              have h2x : boolToRat (b_of ω₂) x = (a0₂ : ℚ) +
                  ∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℚ) * boolToRat (B.basis t) x := by
                have := congrArg (Int.cast (R := ℚ)) (ha₂ x); push_cast at this
                rw [boolToRat_eq_intCast]; simp_rw [boolToRat_eq_intCast]; exact this
              have hpt : ∀ t : Fin d,
                  ((coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t : ℚ) -
                    (coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℚ)) - c t =
                  if B.stage t < i then
                    ((coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t -
                      coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℤ) : ℚ) else 0 := by
                intro t
                rcases lt_trichotomy (B.stage t) i with hlt | heq | hgt
                · have hne : B.stage t ≠ i := ne_of_lt hlt
                  dsimp only [c]; rw [if_neg (fun h => hne h.1), if_pos hlt, sub_zero]; push_cast; rfl
                · rw [if_neg (lt_irrefl _ ∘ (heq ▸ ·))]
                  by_cases hret : isRetained B W j t
                  · dsimp only [c]; rw [if_pos ⟨heq, hret⟩]; push_cast; ring
                  · dsimp only [c]; rw [if_neg (fun h => hret h.2), sub_zero]
                    have htU : t ∈ Bi \ Ri := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩,
                       fun h => hret (Finset.mem_filter.mp h).2.2⟩
                    have hAt := congrArg Subtype.val (congrFun hU ⟨t, htU⟩)
                    rw [hA_val ω₁ h1 t, hA_val ω₂ h2 t] at hAt
                    rw [hAt, sub_self]
                · rw [if_neg (not_lt.mpr (le_of_lt hgt))]
                  dsimp only [c]; rw [if_neg (fun h => ne_of_gt hgt h.1), sub_zero,
                    hF_det_hi ω₁ ω₂ h1 h2 hF t hgt, sub_self]
              rw [h1x, h2x]
              have hcomb : (∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t : ℚ) * boolToRat (B.basis t) x) -
                  (∑ t : Fin d, (coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℚ) * boolToRat (B.basis t) x) -
                  (∑ t : Fin d, c t * boolToRat (B.basis t) x) =
                  ∑ t : Fin d, (if B.stage t < i then
                    ((coordsOfIntVec B (fun y => boolToInt (b_of ω₁) y) t -
                      coordsOfIntVec B (fun y => boolToInt (b_of ω₂) y) t : ℤ) : ℚ) else 0) * boolToRat (B.basis t) x := by
                rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun t _ => ?_)
                rw [← hpt t]; ring
              push_cast at hcomb ⊢; linarith
            rw [hEq_rem]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ (fun t _ => ?_))
            · have h1V : constOne k ∈ S.V 0 := by rw [S.hV0]; exact Submodule.subset_span rfl
              exact flag_V_monotone S (Fin.zero_le _) h1V
            · split_ifs with hlt
              · exact Submodule.smul_mem _ _ (flag_V_monotone S (show (B.stage t).succ ≤ i.castSucc by
                  show (B.stage t).1 + 1 ≤ i.1; exact hlt) (basis_mem_stage B t))
              · simp
          have hsub := Submodule.sub_mem _ hdiff_in (Submodule.mem_sup_right hrem)
          simpa using hsub
        have hc0 := retained_linearIndep_mod B W j i (fun t ht => by dsimp only [c]; rw [if_neg ht]) hc_in
        ext ⟨t, ht⟩
        have ht' := (Finset.mem_filter.mp ht).2
        have hct0 := hc0 t
        dsimp only [c] at hct0; rw [if_pos ht'] at hct0
        have hdiff0 : coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t -
            coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t = 0 := by exact_mod_cast hct0
        have hEqZ : coordsOfIntVec B (fun x => boolToInt (b_of ω₁) x) t =
            coordsOfIntVec B (fun x => boolToInt (b_of ω₂) x) t := by omega
        rw [hA_val ω₁ h1 t, hA_val ω₂ h2 t, hEqZ]
      -- 3. Chain the 3 conditional entropy inequalities!
      calc ∑ t ∈ Ri, h_lb t
          ≤ ∑ t ∈ Ri, rvCondEntropy ν (A t) F :=
            Finset.sum_le_sum (fun t ht => hF_ent t (Finset.mem_filter.mp ht).2.1)
        _ = rvCondEntropy ν (fun ω (t : Ri) => A t.1 ω)
              (fun ω => (F ω, fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω)) :=
            (rvCondEntropy_indep_subset hν0 Bi A F hF_indep Ri hRi_sub).symm
        _ ≤ rvCondEntropy ν (Qm i.castSucc)
              (fun ω => (F ω, fun (t : (Bi \ Ri : Finset (Fin d))) => A t.1 ω)) :=
            rvCondEntropy_ge_of_determined hν0 (Qm i.castSucc) _ _ hdet_Ri
        _ ≤ rvCondEntropy ν (Qm i.castSucc) (Qm i.succ) :=
            rvCondEntropy_le_of_factor hν0 (Qm i.castSucc) _ (Qm i.succ)
              (fun ω₁ ω₂ h1 h2 hpair => hF_det_Q ω₁ ω₂ h1 h2 (congrArg Prod.fst hpair))
  rw [hpart, ← hQ0_ent, htel j.1 j.2]
  linarith [Finset.sum_le_sum hper_i]

/-! ## Interval-budget criterion (Manuscript eq. (2)) -/

/-- **Interval-Budget Strict Entropy Criterion (Manuscript eq. (2))**:
If every subflag's stage-`j` quotient entropy is bounded below by the sum of `H j t` over
retained coordinates `t`, and every coordinate `t` pays strictly more than its interval cost
on every contiguous interval `[B.stage t, tMax]`, then `StrictEntropyCondition S` holds! -/
theorem strictEntropyCondition_of_interval_budget {k r d : ℕ} [NeZero r] {S : FlagSystem k r}
    (hc_strict : ∀ j : Fin r, S.c j.succ < S.c j.castSucc)
    (hc_pos : 0 < S.c (Fin.last r))
    (B : IntegralAdaptedBasis S d) (H : Fin r → Fin d → ℝ)
    (hEnt : ∀ (W : Subflag S) (j : Fin r),
      ∑ t ∈ Finset.univ.filter (fun t : Fin d => isRetained B W j t), H j t ≤
        quotientEntropy (S.μ j) (W.W j.succ))
    (hBudget : ∀ (t : Fin d) (tMax : Fin r), B.stage t ≤ tMax →
      (if tMax.1 + 1 = r then S.c (B.stage t).castSucc else S.c (B.stage t).castSucc - S.c tMax.succ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => B.stage t ≤ j ∧ j ≤ tMax), S.width j * H j t) :
    StrictEntropyCondition S := by
  have hk : 0 < k := by have := two_le_k_of_flag S; omega
  have hw_pos : ∀ j : Fin r, 0 < S.width j := fun j => by unfold FlagSystem.width; linarith [hc_strict j]
  refine ⟨hc_strict, hc_pos, fun W hW => ?_⟩
  · -- Rewrite `topEnergy S < flagEnergy S W` via `topEnergy_lt_flagEnergy_iff`!
    rw [topEnergy_lt_flagEnergy_iff S W]
    -- Compute RHS `∑ j, width j * W.codim j.succ + c_r * W.codim (Fin.last r)`!
    have hcod_eq : ∀ j : Fin r, (W.codim j.succ : ℝ) =
        ∑ t : Fin d, if isRetained B W j t then (1 : ℝ) else 0 := by
      intro j; rw [← card_isRetained_eq_codim B W j]
      simp
    set jLast : Fin r := ⟨r - 1, by have := NeZero.pos r; omega⟩
    have hjLast_succ : jLast.succ = Fin.last r := by ext; simp [jLast]; have := NeZero.pos r; omega
    -- Swap sums so `t : Fin d` is outermost!
    have hlhs_ge : (∑ t : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j t),
          S.width j * H j t) ≤
        ∑ j : Fin r, S.width j * quotientEntropy (S.μ j) (W.W j.succ) := by
      have h1 : ∀ j : Fin r, S.width j * ∑ t ∈ Finset.univ.filter (fun t : Fin d => isRetained B W j t), H j t ≤
          S.width j * quotientEntropy (S.μ j) (W.W j.succ) :=
        fun j => mul_le_mul_of_nonneg_left (hEnt W j) (le_of_lt (hw_pos j))
      refine le_trans ?_ (Finset.sum_le_sum (fun j _ => h1 j))
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hrhs_eq : (∑ j : Fin r, S.width j * (W.codim j.succ : ℝ)) +
          S.c (Fin.last r) * (W.codim (Fin.last r) : ℝ) =
        ∑ t : Fin d, ((∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j t), S.width j) +
          if isRetained B W jLast t then S.c (Fin.last r) else 0) := by
      simp_rw [hcod_eq, ← hjLast_succ, hcod_eq jLast, Finset.mul_sum]
      have hswap : (∑ j : Fin r, ∑ t : Fin d, S.width j * if isRetained B W j t then (1 : ℝ) else 0) =
          ∑ t : Fin d, ∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j t), S.width j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)
    -- Show each `t`'s interval `{j | isRetained B W j t}` is either empty (`0 ≤ 0`) or `[B.stage t, tMax]` (`<`),
    -- and at least one `t` has a nonempty interval (since `W` is proper)!
    have htel_w : ∀ (a b : Fin r), a ≤ b →
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => a ≤ j ∧ j ≤ b), S.width j) =
          S.c a.castSucc - S.c b.succ := by
      intro a b hab
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
      revert b hm hab
      induction m with
      | zero =>
        intro b hab hm
        have hbEq : b = a := Fin.ext (by omega)
        rw [hbEq]
        have hf : Finset.univ.filter (fun j : Fin r => a ≤ j ∧ j ≤ a) = {a} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => le_antisymm h.2 h.1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
        rw [hf, Finset.sum_singleton]; rfl
      | succ m ih =>
        intro b hab hm
        set bp : Fin r := ⟨a.1 + m, by omega⟩
        have hbp_le : a ≤ bp := by show a.1 ≤ a.1 + m; omega
        have hsplit : Finset.univ.filter (fun j : Fin r => a ≤ j ∧ j ≤ b) =
            insert b (Finset.univ.filter (fun j : Fin r => a ≤ j ∧ j ≤ bp)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.ext_iff, bp]; omega
        have hnot : b ∉ Finset.univ.filter (fun j : Fin r => a ≤ j ∧ j ≤ bp) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h; have h2 : b.1 ≤ bp.1 := h.2; dsimp [bp] at h2; omega
        rw [hsplit, Finset.sum_insert hnot, ih bp hbp_le rfl]
        have hEq : bp.succ = b.castSucc := by ext; simp [bp]; omega
        rw [hEq]; unfold FlagSystem.width; ring
    have hper_t_le : ∀ t : Fin d,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j t), S.width j) +
          if isRetained B W jLast t then S.c (Fin.last r) else 0) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j t), S.width j * H j t := by
      intro t
      set Jt := Finset.univ.filter (fun j : Fin r => isRetained B W j t)
      by_cases hne : Jt.Nonempty
      · set tMax := Jt.max' hne
        have htMax_ret : isRetained B W tMax t := (Finset.mem_filter.mp (Finset.max'_mem Jt hne)).2
        have hJt_eq : Jt = Finset.univ.filter (fun j : Fin r => B.stage t ≤ j ∧ j ≤ tMax) := by
          ext j; simp only [Jt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h.1, Finset.le_max' Jt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩,
            fun ⟨h1, h2⟩ => isRetained_anti B W h1 h2 htMax_ret⟩
        rw [hJt_eq, htel_w (B.stage t) tMax htMax_ret.1]
        have hcost : (S.c (B.stage t).castSucc - S.c tMax.succ) +
            (if isRetained B W jLast t then S.c (Fin.last r) else 0) =
            if tMax.1 + 1 = r then S.c (B.stage t).castSucc else S.c (B.stage t).castSucc - S.c tMax.succ := by
          by_cases hlast : tMax.1 + 1 = r
          · have htEq : tMax = jLast := Fin.ext (by dsimp [jLast]; omega)
            rw [if_pos hlast, if_pos (htEq ▸ htMax_ret), htEq, hjLast_succ]; ring
          · have hnotL : ¬isRetained B W jLast t := fun h => by
              have hle := Finset.le_max' Jt jLast (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have : jLast.1 ≤ tMax.1 := hle
              dsimp [jLast] at this; omega
            rw [if_neg hlast, if_neg hnotL, add_zero]
        rw [hcost]
        exact le_of_lt (hBudget t tMax htMax_ret.1)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty]
        have hnotL : ¬isRetained B W jLast t := fun h =>
          hne ⟨jLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        rw [if_neg hnotL, add_zero]
    -- Find at least one `tStar` with `JtStar.Nonempty` (strict inequality)!
    have hex_strict : ∃ tStar : Fin d,
        ((∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j tStar), S.width j) +
          if isRetained B W jLast tStar then S.c (Fin.last r) else 0) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => isRetained B W j tStar), S.width j * H j tStar := by
      rcases hW with ⟨m, hm_lt⟩
      have hm0 : m.1 ≠ 0 := by intro h0; have : m = 0 := Fin.ext h0; rw [this, W.hW0, S.hV0] at hm_lt; exact lt_irrefl _ hm_lt
      set j0 : Fin r := ⟨m.1 - 1, by omega⟩
      have hj0_succ : j0.succ = m := by ext; simp [j0]; omega
      have hcod_pos : 0 < W.codim j0.succ := by
        rw [hj0_succ]; unfold Subflag.codim
        have hlt := Submodule.finrank_lt_finrank_of_lt hm_lt; omega
      rw [← card_isRetained_eq_codim B W j0, Finset.card_pos] at hcod_pos
      rcases hcod_pos with ⟨tStar, htStar⟩
      have htStar_ret : isRetained B W j0 tStar := (Finset.mem_filter.mp htStar).2
      refine ⟨tStar, ?_⟩
      set Jt := Finset.univ.filter (fun j : Fin r => isRetained B W j tStar)
      have hne : Jt.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar_ret⟩⟩
      set tMax := Jt.max' hne
      have htMax_ret : isRetained B W tMax tStar := (Finset.mem_filter.mp (Finset.max'_mem Jt hne)).2
      have hJt_eq : Jt = Finset.univ.filter (fun j : Fin r => B.stage tStar ≤ j ∧ j ≤ tMax) := by
        ext j; simp only [Jt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.1, Finset.le_max' Jt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩,
          fun ⟨h1, h2⟩ => isRetained_anti B W h1 h2 htMax_ret⟩
      rw [hJt_eq, htel_w (B.stage tStar) tMax htMax_ret.1]
      have hcost : (S.c (B.stage tStar).castSucc - S.c tMax.succ) +
          (if isRetained B W jLast tStar then S.c (Fin.last r) else 0) =
          if tMax.1 + 1 = r then S.c (B.stage tStar).castSucc else S.c (B.stage tStar).castSucc - S.c tMax.succ := by
        by_cases hlast : tMax.1 + 1 = r
        · have htEq : tMax = jLast := Fin.ext (by dsimp [jLast]; omega)
          rw [if_pos hlast, if_pos (htEq ▸ htMax_ret), htEq, hjLast_succ]; ring
        · have hnotL : ¬isRetained B W jLast tStar := fun h => by
            have hle := Finset.le_max' Jt jLast (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have : jLast.1 ≤ tMax.1 := hle
            dsimp [jLast] at this; omega
          rw [if_neg hlast, if_neg hnotL, add_zero]
      rw [hcost]
      exact hBudget tStar tMax htMax_ret.1
    rw [hrhs_eq]
    rcases hex_strict with ⟨tStar, htStar⟩
    have hsum_lt := Finset.sum_lt_sum (fun t _ => hper_t_le t) ⟨tStar, Finset.mem_univ tStar, htStar⟩
    linarith

end EqualSumsRandomSets
