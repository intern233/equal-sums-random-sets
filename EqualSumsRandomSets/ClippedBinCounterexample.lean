import EqualSumsRandomSets.RandomModel
import EqualSumsRandomSets.FlagDefs
import EqualSumsRandomSets.LogBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace EqualSumsRandomSets

open MeasureTheory Finset Filter Topology
open scoped ENNReal BigOperators

/-!
# Counterexample to FGK Estimate (5.24) on Clipped Bins (`04_条件概率修补.pdf` §1)

We formalize Section 1 of the conditional-probability repair appendix:
1. For any `α ∈ (0, 1)` and any `q ≥ 1`, there exists `D > exp(q / (1 - α))` such that
   `D * exp(-q) - D^α = 4`.
2. Setting `X = D^α` and `Y = D * exp(-q) = X + 4`, the clipped bin `(X, Y] ∩ ℤ` consists
   of exactly four consecutive integers `{u, u + 1, u + 2, u + 3}` with `u = ⌊X⌋₊ + 1`.
3. Under the genuine FGK product measure `fgkMeasure`, conditional on `|𝒜 ∩ (X, Y]| = 3`,
   the probability that the three descending selected integers `a₁ > a₂ > a₃` satisfy
   the collision equation `a₁ - 2 a₂ + a₃ = 0` is **exact `1 / 2`**, while `Y → ∞` as `q → ∞`.
4. The one-stage `k = 2` system `(V₀ = ⟨1⟩ ⊂ ℚ², (1, 1/100), uniform)` satisfies the
   strict entropy condition `(1 - 1/100) * (3/2) log 2 > 1`.
-/

/-- Existence of a real scale `D > exp(q / (1 - α))` with `D * exp(-q) - D^α = 4`. -/
theorem exists_clipped_bin_scale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (q : ℕ) :
    ∃ D : ℝ, Real.exp ((q : ℝ) / (1 - α)) < D ∧ D * Real.exp (-(q : ℝ)) - D ^ α = 4 := by
  let D0 : ℝ := Real.exp ((q : ℝ) / (1 - α))
  have h1mα : 0 < 1 - α := by linarith
  have hD0_pos : 0 < D0 := Real.exp_pos _
  let f : ℝ → ℝ := fun D => D * Real.exp (-(q : ℝ)) - D ^ α
  have hf_D0 : f D0 = 0 := by
    dsimp [f, D0]
    rw [← Real.exp_add, ← Real.exp_mul]
    have hexp : (q : ℝ) / (1 - α) + -(q : ℝ) = (q : ℝ) / (1 - α) * α := by
      field_simp [ne_of_gt h1mα]; ring
    rw [hexp, sub_self]
  have hf_tendsto : Tendsto f atTop atTop := by
    have hrew : ∀ᶠ D : ℝ in atTop,
        f D = D * (Real.exp (-(q : ℝ)) - D ^ (-(1 - α))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
      dsimp [f]
      rw [mul_sub, ← Real.rpow_one_add' hD.le (by linarith)]
      congr 2; ring
    have hcoeff : Tendsto (fun D : ℝ => Real.exp (-(q : ℝ)) - D ^ (-(1 - α)))
        atTop (nhds (Real.exp (-(q : ℝ)))) := by
      simpa using (tendsto_const_nhds (x := Real.exp (-(q : ℝ)))).sub (tendsto_rpow_neg_atTop h1mα)
    have hprod : Tendsto (fun D : ℝ => D * (Real.exp (-(q : ℝ)) - D ^ (-(1 - α)))) atTop atTop :=
      Tendsto.atTop_mul_pos (Real.exp_pos _) tendsto_id hcoeff
    exact hprod.congr' (hrew.mono fun _ h => h.symm)
  obtain ⟨D1, hD1_gt, hf_D1⟩ : ∃ D1 : ℝ, D0 < D1 ∧ 4 ≤ f D1 := by
    have hev := hf_tendsto.eventually (Ici_mem_atTop (4 : ℝ))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M (D0 + 1), by linarith [le_max_right M (D0 + 1)], hM _ (le_max_left _ _)⟩
  have hcont : ContinuousOn f (Set.Icc D0 D1) := by
    refine (continuousOn_id.mul continuousOn_const).sub ?_
    intro D hD
    exact (Real.continuousAt_rpow_const D α (Or.inl (ne_of_gt (lt_of_lt_of_le hD0_pos hD.1)))).continuousWithinAt
  have hmem : (4 : ℝ) ∈ Set.Icc (f D0) (f D1) := ⟨by linarith, hf_D1⟩
  obtain ⟨D, hD_mem, hfD⟩ := intermediate_value_Icc (le_of_lt hD1_gt) hcont hmem
  refine ⟨D, ?_, hfD⟩
  rcases lt_or_eq_of_le hD_mem.1 with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq, hf_D0] at hfD
    norm_num at hfD

/-- Any real interval `(X, X + 4]` with `X ≥ 1` contains exactly the four consecutive
positive integers `{⌊X⌋₊ + 1, ⌊X⌋₊ + 2, ⌊X⌋₊ + 3, ⌊X⌋₊ + 4}`. -/
lemma clipped_bin_four_points {X : ℝ} (hX : 1 ≤ X) :
    (Finset.Icc 1 ⌊X + 4⌋₊).filter (fun a : ℕ => X < (a : ℝ) ∧ (a : ℝ) ≤ X + 4) =
      ({⌊X⌋₊ + 1, ⌊X⌋₊ + 2, ⌊X⌋₊ + 3, ⌊X⌋₊ + 4} : Finset ℕ) := by
  have hX0 : 0 ≤ X := by linarith
  have hfloor_lt : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hlt_floor : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, _⟩, hlo, hhi⟩
    have ha1 : ⌊X⌋₊ + 1 ≤ a := by
      have : (⌊X⌋₊ : ℝ) < (a : ℝ) := lt_of_le_of_lt hfloor_lt hlo
      have : ⌊X⌋₊ < a := by exact_mod_cast this
      omega
    have ha2 : a ≤ ⌊X⌋₊ + 4 := by
      have : (a : ℝ) < ((⌊X⌋₊ + 5 : ℕ) : ℝ) := by push_cast; linarith
      have : a < ⌊X⌋₊ + 5 := by exact_mod_cast this
      omega
    omega
  · rintro (rfl | rfl | rfl | rfl)
    all_goals
      refine ⟨⟨by omega, Nat.le_floor (by push_cast; linarith)⟩, ?_, ?_⟩ <;>
        (push_cast; linarith)

/-- Exact conditional collision probability `= 1 / 2` on four consecutive integers
`{u, u + 1, u + 2, u + 3}` (`u ≥ 2`) when conditioned on selecting exactly 3 points. -/
theorem clipped_bin_conditional_prob_eq_half {u : ℕ} (hu : 2 ≤ u) :
    let B : Finset ℕ := {u, u + 1, u + 2, u + 3}
    let E3 : Set (ℕ → Bool) := {ω | (B.filter (fun a => ω a = true)).card = 3}
    let Ecoll : Set (ℕ → Bool) :=
      {ω | (B.filter (fun a => ω a = true)) = {u + 1, u + 2, u + 3} ∨
           (B.filter (fun a => ω a = true)) = {u, u + 1, u + 2}}
    (fgkMeasure (Ecoll ∩ E3)).toReal / (fgkMeasure E3).toReal = 1 / 2 := by
  intro B E3 Ecoll
  classical
  have hdist01 : u ≠ u + 1 := by omega
  have hdist02 : u ≠ u + 2 := by omega
  have hdist03 : u ≠ u + 3 := by omega
  have hdist12 : u + 1 ≠ u + 2 := by omega
  have hdist13 : u + 1 ≠ u + 3 := by omega
  have hdist23 : u + 2 ≠ u + 3 := by omega
  have hBcard : B.card = 4 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  let omitFn (m : ℕ) : (B → Bool) := fun a => decide (a.1 ≠ m)
  have hcard_omit : ∀ m ∈ B,
      (B.filter (fun a => if ha : a ∈ B then omitFn m ⟨a, ha⟩ = true else false)).card = 3 := by
    intro m hm
    have hfilt : B.filter (fun a => if ha : a ∈ B then omitFn m ⟨a, ha⟩ = true else false) =
        B.erase m := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, omitFn]
      by_cases ha : a ∈ B <;> simp [ha, and_comm]
    rw [hfilt, Finset.card_erase_of_mem hm, hBcard]
  let Dprod : ℝ≥0∞ := (u : ℝ≥0∞) * (u + 1 : ℕ) * (u + 2 : ℕ) * (u + 3 : ℕ)
  have hDinv : Dprod⁻¹ = (u : ℝ≥0∞)⁻¹ * ((u + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ((u + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((u + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hne : ∀ k : ℕ, 1 ≤ k → (k : ℝ≥0∞) ≠ 0 := fun k hk => by exact_mod_cast (by omega : k ≠ 0)
    have hmul_inv : ∀ x y : ℝ≥0∞, x ≠ 0 → x ≠ ⊤ → (x * y)⁻¹ = x⁻¹ * y⁻¹ := fun x y hx0 hxt =>
      ENNReal.mul_inv (Or.inl hx0) (Or.inl hxt)
    dsimp [Dprod]
    rw [hmul_inv _ _ (mul_ne_zero (mul_ne_zero (hne u (by omega)) (hne (u + 1) (by omega)))
          (hne (u + 2) (by omega)))
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)),
        hmul_inv _ _ (mul_ne_zero (hne u (by omega)) (hne (u + 1) (by omega)))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)),
        hmul_inv _ _ (hne u (by omega)) (ENNReal.natCast_ne_top _)]
  have hprod_omit : ∀ m ∈ B,
      (∏ a : B, fgkCoordProb a.1 (omitFn m a)) = ((m - 1 : ℕ) : ℝ≥0∞) / Dprod := by
    intro m hm
    have h1 : ∀ a : ℕ, 1 ≤ a → fgkCoordProb a true = ((a : ℝ≥0∞))⁻¹ := fun a ha => by
      have ha0 : a ≠ 0 := by omega
      simp [fgkCoordProb, ha0]
    have h0 : ∀ a : ℕ, 1 ≤ a → fgkCoordProb a false = ((a - 1 : ℕ) : ℝ≥0∞) * ((a : ℝ≥0∞))⁻¹ := by
      intro a ha
      have ha0 : a ≠ 0 := by omega
      simp only [fgkCoordProb, ha0, ↓reduceIte, Bool.false_eq_true]
      have ha_ne : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0
      have ha_top : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top a
      rw [← div_eq_mul_inv, ENNReal.eq_div_iff ha_ne ha_top, ENNReal.mul_sub (fun _ _ => ha_top),
        mul_one, ENNReal.mul_inv_cancel ha_ne ha_top]
      have hcast : ((a - 1 : ℕ) : ℝ≥0∞) + 1 = (a : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel ha
      rw [← hcast, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    have hB_prod : ∀ g : ℕ → ℝ≥0∞,
        (∏ a : B, g a.1) = g u * g (u + 1) * g (u + 2) * g (u + 3) := by
      intro g
      rw [Finset.prod_coe_sort B g]
      dsimp [B]
      rw [Finset.prod_insert (by simp),
          Finset.prod_insert (by simp),
          Finset.prod_insert (by simp),
          Finset.prod_singleton]
      ring
    have hLHS : (∏ a : B, fgkCoordProb a.1 (omitFn m a)) =
        ∏ a : B, fgkCoordProb a.1 (decide (a.1 ≠ m)) := rfl
    rw [hLHS, hB_prod (fun x => fgkCoordProb x (decide (x ≠ m))), div_eq_mul_inv, hDinv]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm
    · rw [hm]; simp only [ne_eq, not_true_eq_false, decide_false, hdist01.symm, not_false_eq_true,
        decide_true, hdist02.symm, hdist03.symm]
      rw [h0 u (by omega), h1 (u + 1) (by omega), h1 (u + 2) (by omega), h1 (u + 3) (by omega)]
      ring
    · rw [hm]; simp only [ne_eq, hdist01, not_false_eq_true, decide_true, not_true_eq_false, decide_false,
        hdist12.symm, hdist13.symm]
      rw [h1 u (by omega), h0 (u + 1) (by omega), h1 (u + 2) (by omega), h1 (u + 3) (by omega)]
      ring
    · rw [hm]; simp only [ne_eq, hdist02, not_false_eq_true, decide_true, hdist12, not_true_eq_false,
        decide_false, hdist23.symm]
      rw [h1 u (by omega), h1 (u + 1) (by omega), h0 (u + 2) (by omega), h1 (u + 3) (by omega)]
      ring
    · rw [hm]; simp only [ne_eq, hdist03, not_false_eq_true, decide_true, hdist13, hdist23,
        not_true_eq_false, decide_false]
      rw [h1 u (by omega), h1 (u + 1) (by omega), h1 (u + 2) (by omega), h0 (u + 3) (by omega)]
      ring
  let P3 : (B → Bool) → Prop := fun f =>
    (B.filter (fun a => if ha : a ∈ B then f ⟨a, ha⟩ = true else false)).card = 3
  let Pcoll : (B → Bool) → Prop := fun f => f = omitFn u ∨ f = omitFn (u + 3)
  have hE3_eq : E3 = {ω | P3 (B.restrict ω)} := by
    ext ω
    simp only [E3, P3, Set.mem_ofPred_eq, Finset.restrict]
    have hfilt : B.filter (fun a => ω a = true) =
        B.filter (fun a => if ha : a ∈ B then ω a = true else false) := by
      ext a; by_cases ha : a ∈ B <;> simp [ha]
    rw [hfilt]
    rfl
  have hEcoll_eq : Ecoll ∩ E3 = {ω | Pcoll (B.restrict ω)} := by
    ext ω
    simp only [Ecoll, E3, Pcoll, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | h2, _⟩
      · left
        ext ⟨a, ha⟩
        have hmem : ω a = true ↔ a ∈ ({u + 1, u + 2, u + 3} : Finset ℕ) := by
          have := Finset.ext_iff.mp h1 a
          simpa [ha] using this
        change ω a = decide (a ≠ u)
        by_cases hau : a = u
        · subst hau
          have hnot : a ∉ ({a + 1, a + 2, a + 3} : Finset ℕ) := by simp
          have hfalse : ω a ≠ true := mt hmem.mp hnot
          have hbf : ω a = false := Bool.eq_false_iff.mpr hfalse
          simp [hbf]
        · have hin : a ∈ ({u + 1, u + 2, u + 3} : Finset ℕ) := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hmem.mpr hin]
          simp [hau]
      · right
        ext ⟨a, ha⟩
        have hmem : ω a = true ↔ a ∈ ({u, u + 1, u + 2} : Finset ℕ) := by
          have := Finset.ext_iff.mp h2 a
          simpa [ha] using this
        change ω a = decide (a ≠ u + 3)
        by_cases hau : a = u + 3
        · subst hau
          have hnot : u + 3 ∉ ({u, u + 1, u + 2} : Finset ℕ) := by simp
          have hfalse : ω (u + 3) ≠ true := mt hmem.mp hnot
          have hbf : ω (u + 3) = false := Bool.eq_false_iff.mpr hfalse
          simp [hbf]
        · have hin : a ∈ ({u, u + 1, u + 2} : Finset ℕ) := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hmem.mpr hin]
          simp [hau]
    · rintro (h | h)
      · have hfilt : B.filter (fun a => ω a = true) = {u + 1, u + 2, u + 3} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨haB, hωa⟩
            have hfa : omitFn u ⟨a, haB⟩ = true := by
              have := congrFun h ⟨a, haB⟩
              simpa [Finset.restrict, hωa] using this.symm
            simp only [omitFn, decide_eq_true_eq] at hfa
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
            omega
          · intro ha_mem
            have haB : a ∈ B := by rcases ha_mem with rfl | rfl | rfl <;> simp [B]
            have hfa := congrFun h ⟨a, haB⟩
            refine ⟨haB, ?_⟩
            change ω a = omitFn u ⟨a, haB⟩ at hfa
            rw [hfa]; simp only [omitFn, decide_eq_true_eq]
            rcases ha_mem with rfl | rfl | rfl <;> omega
        refine ⟨Or.inl hfilt, ?_⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      · have hfilt : B.filter (fun a => ω a = true) = {u, u + 1, u + 2} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨haB, hωa⟩
            have hfa : omitFn (u + 3) ⟨a, haB⟩ = true := by
              have := congrFun h ⟨a, haB⟩
              simpa [Finset.restrict, hωa] using this.symm
            simp only [omitFn, decide_eq_true_eq] at hfa
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
            omega
          · intro ha_mem
            have haB : a ∈ B := by rcases ha_mem with rfl | rfl | rfl <;> simp [B]
            have hfa := congrFun h ⟨a, haB⟩
            refine ⟨haB, ?_⟩
            change ω a = omitFn (u + 3) ⟨a, haB⟩ at hfa
            rw [hfa]; simp only [omitFn, decide_eq_true_eq]
            rcases ha_mem with rfl | rfl | rfl <;> omega
        refine ⟨Or.inr hfilt, ?_⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have homit_inj : ∀ m₁ ∈ B, ∀ m₂ ∈ B, omitFn m₁ = omitFn m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := congrFun heq ⟨m₁, hm₁⟩
    simp only [omitFn, ne_eq, not_true_eq_false, decide_false, Bool.false_eq, decide_eq_false_iff_not,
      not_not] at h1
    exact h1
  have hP3_iff : ∀ f : B → Bool, P3 f ↔
      f ∈ ({omitFn u, omitFn (u + 1), omitFn (u + 2), omitFn (u + 3)} : Finset (B → Bool)) := by
    intro f
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hP3
      let Sfalse := B.filter (fun a => if ha : a ∈ B then f ⟨a, ha⟩ = false else false)
      have hpart : Sfalse.card + (B.filter (fun a => if ha : a ∈ B then f ⟨a, ha⟩ = true else false)).card = B.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext a
          simp only [Sfalse, Finset.mem_union, Finset.mem_filter]
          by_cases ha : a ∈ B
          · cases hfa : f ⟨a, ha⟩ <;> simp [ha, hfa]
          · simp [ha]
        · rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Sfalse, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨ha, hf1⟩; rcases h2 with ⟨_, hf2⟩
          simp [ha] at hf1 hf2
          rw [hf1] at hf2; cases hf2
      have hScard : Sfalse.card = 1 := by omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hScard
      have hm_in : m ∈ Sfalse := hm ▸ Finset.mem_singleton_self m
      have hmB : m ∈ B := (Finset.mem_filter.mp hm_in).1
      have hf_eq : f = omitFn m := by
        ext ⟨a, ha⟩
        by_cases ham : a = m
        · subst ham
          have hfm := (Finset.mem_filter.mp hm_in).2
          simp [ha, omitFn] at hfm ⊢
          exact hfm
        · have ha_not : a ∉ Sfalse := by rw [hm, Finset.mem_singleton]; exact ham
          simp only [Sfalse, Finset.mem_filter, ha, ↓reduceDIte, true_and, Bool.not_eq_false] at ha_not
          simp [omitFn, ham, ha_not]
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmB
      rcases hmB with rfl | rfl | rfl | rfl <;> simp [hf_eq]
    · rintro (rfl | rfl | rfl | rfl)
      · exact hcard_omit u (by simp [B])
      · exact hcard_omit (u + 1) (by simp [B])
      · exact hcard_omit (u + 2) (by simp [B])
      · exact hcard_omit (u + 3) (by simp [B])
  have hmE3 : fgkMeasure E3 =
      (((u - 1 : ℕ) : ℝ≥0∞) + (u : ℝ≥0∞) + ((u + 1 : ℕ) : ℝ≥0∞) + ((u + 2 : ℕ) : ℝ≥0∞)) / Dprod := by
    rw [hE3_eq, fgkMeasure_restrict_eq_sum B P3, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter P3) = {omitFn u, omitFn (u + 1), omitFn (u + 2), omitFn (u + 3)} := by
      ext f; simp [hP3_iff]
    rw [hfilt]
    have hne01 : omitFn u ≠ omitFn (u + 1) := fun h => hdist01 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    have hne02 : omitFn u ≠ omitFn (u + 2) := fun h => hdist02 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    have hne03 : omitFn u ≠ omitFn (u + 3) := fun h => hdist03 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    have hne12 : omitFn (u + 1) ≠ omitFn (u + 2) := fun h => hdist12 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    have hne13 : omitFn (u + 1) ≠ omitFn (u + 3) := fun h => hdist13 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    have hne23 : omitFn (u + 2) ≠ omitFn (u + 3) := fun h => hdist23 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton,
        hprod_omit u (by simp [B]),
        hprod_omit (u + 1) (by simp [B]),
        hprod_omit (u + 2) (by simp [B]),
        hprod_omit (u + 3) (by simp [B])]
    simp only [Nat.add_sub_cancel, show u + 2 - 1 = u + 1 by omega, show u + 3 - 1 = u + 2 by omega]
    simp only [ENNReal.add_div, add_assoc]
  have hmEcoll : fgkMeasure (Ecoll ∩ E3) = (((u - 1 : ℕ) : ℝ≥0∞) + ((u + 2 : ℕ) : ℝ≥0∞)) / Dprod := by
    rw [hEcoll_eq, fgkMeasure_restrict_eq_sum B Pcoll, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter Pcoll) = {omitFn u, omitFn (u + 3)} := by
      ext f; simp [Pcoll]
    rw [hfilt]
    have hne03 : omitFn u ≠ omitFn (u + 3) := fun h => hdist03 (homit_inj _ (by simp [B]) _ (by simp [B]) h)
    rw [Finset.sum_pair hne03,
        hprod_omit u (by simp [B]),
        hprod_omit (u + 3) (by simp [B])]
    simp only [show u + 3 - 1 = u + 2 by omega, ENNReal.add_div]
  rw [hmEcoll, hmE3]
  have hDpos : (0 : ℝ) < Dprod.toReal := by
    simp only [Dprod]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    positivity
  rw [ENNReal.toReal_div, ENNReal.toReal_div, div_div_div_cancel_right₀ (ne_of_gt hDpos)]
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩, ENNReal.natCast_ne_top _⟩) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]
  have husub : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ u)
  rw [husub]
  push_cast
  have hden_ne : ((u : ℝ) - 1 + (u : ℝ) + ((u : ℝ) + 1) + ((u : ℝ) + 2)) ≠ 0 := by
    have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  field_simp [hden_ne]
  ring

/-- The one-stage `k = 2` strict-entropy example from `04_条件概率修补.pdf` §1:
`(1 - 1/100) * (3/2) log 2 > 1`. -/
lemma clipped_bin_strict_entropy_margin :
    (1 : ℝ) < (1 - (1 : ℝ) / 100) * ((3 / 2 : ℝ) * Real.log 2) := by
  have hl2 := logAtanhLowerQ_le_log (q := 2) (by norm_num) 3
  have hq : (69 / 100 : ℚ) ≤ logAtanhLowerQ 2 3 := by
    norm_num [logAtanhLowerQ, Finset.sum_range_succ]
  have hq' : ((69 / 100 : ℚ) : ℝ) ≤ ((logAtanhLowerQ 2 3 : ℚ) : ℝ) := by exact_mod_cast hq
  norm_num at hl2 hq'
  linarith

end EqualSumsRandomSets
