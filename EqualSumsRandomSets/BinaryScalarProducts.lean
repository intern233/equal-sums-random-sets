import EqualSumsRandomSets.BinaryScalarProductsCore

/-!
# Binary Scalar Products — Kupavskii–Weltge (2022) and Kupavskii–Tsarev (2024)

Proves unconditionally from scratch in any finite-dimensional real inner product space `E`
of dimension `d = Module.finrank ℝ E`:
1. **Kupavskii–Weltge (2022) Theorem 1** (`binaryScalarProduct_le`):
   if `A, B ⊆ E` both linearly span `E` and `⟪a, b⟫ ∈ {0, 1}` for all `a ∈ A, b ∈ B`, then
   `A.card * B.card ≤ (d + 1) * 2 ^ d`.
2. **Kupavskii–Tsarev (2024) Theorem 3** (`binaryScalarProduct_stability`):
   under the same hypotheses plus `d + 2 ≤ A.card` and `d + 2 ≤ B.card`,
   `A.card * B.card ≤ d * 2 ^ d + 2 * d`.
-/

namespace EqualSumsRandomSets

open scoped BigOperators RealInnerProductSpace
open Finset

/-! ## 1. Subspace restriction and Kupavskii–Weltge (2022) Theorem 1 -/

/-- Any spanning finite set containing `0` in a `d`-dimensional space has size at least `d + 1`. -/
lemma spanning_card_ge_finrank_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E} (h0 : (0 : E) ∈ X)
    (hsp : Submodule.span ℝ (X : Set E) = ⊤) :
    Module.finrank ℝ E + 1 ≤ X.card := by
  have hsp' : Submodule.span ℝ ((X.erase 0 : Finset E) : Set E) = ⊤ := by
    rw [← hsp]; apply le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    rw [Submodule.span_le]; intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, Finset.mem_coe.mp hx⟩))
  have hle : Module.finrank ℝ E ≤ (X.erase 0).card := by
    have h1 := finrank_span_le_card (R := ℝ) ((X.erase 0 : Finset E) : Set E)
    rw [hsp', finrank_top] at h1
    simpa [Finset.sdiff_singleton_eq_erase] using h1
  rw [Finset.card_erase_of_mem h0] at hle
  have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- Every spanning set of `E` containing `0` of cardinality `finrank E + 1` has `X.erase 0`
linearly independent (hence a basis of `E`). -/
lemma basis_of_spanning_card_eq_add_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E} (h0 : (0 : E) ∈ X)
    (hsp : Submodule.span ℝ (X : Set E) = ⊤) (hcard : X.card = Module.finrank ℝ E + 1) :
    LinearIndependent ℝ ((↑) : (X.erase 0 : Set E) → E) ∧
    Submodule.span ℝ ((X.erase 0 : Finset E) : Set E) = ⊤ := by
  have hsp' : Submodule.span ℝ ((X.erase 0 : Finset E) : Set E) = ⊤ := by
    rw [← hsp]; apply le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    rw [Submodule.span_le]; intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, Finset.mem_coe.mp hx⟩))
  have hc : (X.erase 0).card = Module.finrank ℝ E := by rw [Finset.card_erase_of_mem h0]; omega
  refine ⟨?_, hsp'⟩
  have hsp_range : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : (X.erase 0 : Set E) → E)) := by
    rw [Subtype.range_coe_subtype]; exact hsp'.ge
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hsp_range (by simp [hc])

namespace KWSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- Concrete subspace finite sets `(A0s, B0s)` inside `↥S.U0`. -/
noncomputable def A0s (S : KWSetup E) : Finset ↥S.U0 :=
  S.A0.attach.image (fun a => ⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩)

noncomputable def B0s (S : KWSetup E) : Finset ↥S.U0 :=
  ((S.B.image S.pi).image S.tau).attach.image
    (fun z => ⟨z.1, by obtain ⟨v, _, hv⟩ := Finset.mem_image.mp z.2; rw [← hv]; exact Submodule.starProjection_apply_mem S.U0 v⟩)

lemma subspace_pair_props (S : KWSetup E) :
    S.A0s.card = S.A0.card ∧
    S.B0s.card = ((S.B.image S.pi).image S.tau).card ∧
    (0 : ↥S.U0) ∈ S.A0s ∧ (0 : ↥S.U0) ∈ S.B0s ∧
    Submodule.span ℝ (S.A0s : Set ↥S.U0) = ⊤ ∧
    Submodule.span ℝ (S.B0s : Set ↥S.U0) = ⊤ ∧
    HasBinaryScalarProducts S.A0s S.B0s := by
  have hA0s_card : S.A0s.card = S.A0.card := by
    unfold A0s
    have hinj : Function.Injective (fun a : {x // x ∈ S.A0} =>
        (⟨a.1, Submodule.subset_span (Finset.mem_coe.mpr a.2)⟩ : ↥S.U0)) :=
      fun x y h => Subtype.ext (congrArg (fun p : ↥S.U0 => p.1) h)
    rw [Finset.card_image_of_injective S.A0.attach hinj, Finset.card_attach]
  have hB0s_card : S.B0s.card = ((S.B.image S.pi).image S.tau).card := by
    unfold B0s
    have hinj : Function.Injective (fun z : {x // x ∈ (S.B.image S.pi).image S.tau} =>
        (⟨z.1, by obtain ⟨v, _, hv⟩ := Finset.mem_image.mp z.2; rw [← hv]; exact Submodule.starProjection_apply_mem S.U0 v⟩ : ↥S.U0)) :=
      fun x y h => Subtype.ext (congrArg (fun p : ↥S.U0 => p.1) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  refine ⟨hA0s_card, hB0s_card, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨0, S.h0A0⟩, Finset.mem_attach _ _, rfl⟩
  · have h0_in : (0 : E) ∈ (S.B.image S.pi).image S.tau :=
      Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, S.h0B, map_zero _⟩, map_zero _⟩
    exact Finset.mem_image.mpr ⟨⟨0, h0_in⟩, Finset.mem_attach _ _, rfl⟩
  · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    refine Submodule.span_induction
      (p := fun y hy => (⟨y, hy⟩ : ↥S.U0) ∈ Submodule.span ℝ (S.A0s : Set ↥S.U0))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun r _ _ => Submodule.smul_mem _ r) hx
    intro a ha
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨a, Finset.mem_coe.mp ha⟩, Finset.mem_attach _ _, rfl⟩))
  · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hxB : x ∈ Submodule.span ℝ (S.B : Set E) := S.hB_span.symm ▸ Submodule.mem_top
    have hproj : ∀ y ∈ Submodule.span ℝ (S.B : Set E),
        (⟨S.tau (S.pi y), Submodule.starProjection_apply_mem S.U0 (S.pi y)⟩ : ↥S.U0) ∈
          Submodule.span ℝ (S.B0s : Set ↥S.U0) := by
      intro y hy
      refine Submodule.span_induction
        (p := fun z _ => (⟨S.tau (S.pi z), Submodule.starProjection_apply_mem S.U0 (S.pi z)⟩ : ↥S.U0) ∈
            Submodule.span ℝ (S.B0s : Set ↥S.U0)) ?_ ?_ ?_ ?_ hy
      · intro b hb
        have hmem : S.tau (S.pi b) ∈ (S.B.image S.pi).image S.tau :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨S.tau (S.pi b), hmem⟩, Finset.mem_attach _ _, rfl⟩))
      · convert Submodule.zero_mem _ using 1; ext; simp [tau, pi]
      · intro u v _ _ hu hv
        have heq : (⟨S.tau (S.pi (u + v)), Submodule.starProjection_apply_mem S.U0 (S.pi (u + v))⟩ : ↥S.U0) =
            ⟨S.tau (S.pi u), Submodule.starProjection_apply_mem S.U0 (S.pi u)⟩ +
            ⟨S.tau (S.pi v), Submodule.starProjection_apply_mem S.U0 (S.pi v)⟩ := by
          ext; simp [map_add]
        rw [heq]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu
        have heq : (⟨S.tau (S.pi (r • u)), Submodule.starProjection_apply_mem S.U0 (S.pi (r • u))⟩ : ↥S.U0) =
            r • ⟨S.tau (S.pi u), Submodule.starProjection_apply_mem S.U0 (S.pi u)⟩ := by
          ext; simp [map_smul]
        rw [heq]; exact Submodule.smul_mem _ r hu
    have hfix : S.tau (S.pi x) = x := by
      unfold tau pi
      rw [S.U.starProjection_eq_self_iff.mpr (S.U0_le_U hx), S.U0.starProjection_eq_self_iff.mpr hx]
    have hmem := hproj x hxB
    convert hmem using 1; ext; exact hfix.symm
  · intro a ha b hb
    obtain ⟨⟨a0, ha0⟩, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hz
    obtain ⟨b0, hb0, hb0_eq⟩ := Finset.mem_image.mp hv
    change ⟪a0, z⟫ = 0 ∨ ⟪a0, z⟫ = 1
    rw [← hv_eq, ← hb0_eq, S.inner_tau_pi_of_mem_A0 ha0]
    exact S.hA0_bin a0 ha0 b0 hb0

/-- When `dim U₀ = d - 2` and `B₀` is nonempty, `b₀ ∈ B₀` has `⟪a, b₀⟫ = 0` on `A₀` plus at least
one point of `A₁`, forcing `kwPhi A b₀ ≥ d - 1` and hence `affineDim A₁ ≥ d - 1` and `|B₁| ≤ 2`. -/
lemma B1_card_le_two_of_B0_nonempty_of_dim_U0 (S : KWSetup E)
    (hd : 2 ≤ Module.finrank ℝ E)
    (hdim : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 2) (hB0 : S.B0.Nonempty) :
    S.B1.card ≤ 2 := by
  obtain ⟨b0, hb0⟩ := hB0
  have hb0_sdiff : b0 ∈ S.B \ S.Bstar := (Finset.mem_sdiff.mp hb0).1
  have hb0B : b0 ∈ S.B := (Finset.mem_sdiff.mp hb0_sdiff).1
  have hb0_notB1 : b0 ∉ S.B1 := (Finset.mem_sdiff.mp hb0).2
  have hb0_ne : b0 ≠ 0 := fun h0 => hb0_notB1 (h0 ▸ S.zero_mem_B1)
  obtain ⟨ε, hε, hεb⟩ := S.hB_sign b0 hb0B
  have hex_a1 : ∃ a1 ∈ S.A1, ⟪a1, b0⟫ = 0 := by
    by_contra hall
    push Not at hall
    have hconst : ∀ a ∈ S.A1, ⟪a, b0⟫ = ε := fun a ha =>
      (hεb a (S.A1_sub_A ha)).resolve_left (hall a ha)
    exact hb0_notB1 (Finset.mem_filter.mpr ⟨hb0_sdiff, fun a ha => by
      rw [hconst a ha, hconst S.aStar S.haStar_mem]⟩)
  obtain ⟨a1, ha1, ha1_ip⟩ := hex_a1
  let A0' : Finset E := insert a1 S.A0
  have hsub : A0' ⊆ S.A.filter (fun a => ⟪a, b0⟫ = 0) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha0
    · exact Finset.mem_filter.mpr ⟨S.A1_sub_A ha1, ha1_ip⟩
    · exact Finset.mem_filter.mpr ⟨S.A0_sub_A ha0, S.B0_orth_A0 hb0 a ha0⟩
  have hU0_le : S.U0 ≤ Submodule.span ℝ (A0' : Set E) :=
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a1 S.A0))
  have ha1_notU0 : a1 ∉ S.U0 := fun h => by
    have hU : a1 ∈ S.U := S.U0_le_U h
    have hip : ⟪a1, S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hU
    have h1 := S.A1_ip ha1
    linarith
  have hU0_lt : S.U0 < Submodule.span ℝ (A0' : Set E) :=
    lt_of_le_of_ne hU0_le fun heq =>
      ha1_notU0 (heq ▸ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a1 S.A0)))
  have h0A0' : (0 : E) ∈ A0' := Finset.mem_insert_of_mem S.h0A0
  have hdim_A0' : Module.finrank ℝ S.U0 + 1 ≤ affineDim A0' := by
    rw [affineDim_eq_finrank_span_of_zero_mem h0A0']
    exact Submodule.finrank_lt_finrank_of_lt hU0_lt
  have hphi_b0 : Module.finrank ℝ E - 1 ≤ kwPhi S.A b0 := by
    have h1 : affineDim A0' ≤ affineDim (S.A.filter (fun a => ⟪a, b0⟫ = 0)) := affineDim_mono hsub
    have h2 : affineDim (S.A.filter (fun a => ⟪a, b0⟫ = 0)) ≤ kwPhi S.A b0 := le_max_left _ _
    omega
  have hfilter_ne : S.A.filter (fun a => ⟪a, S.bd⟫ ≠ 0) = S.A1 := by
    ext a; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hne⟩
      rw [S.hA_part] at ha
      rcases Finset.mem_union.mp ha with ha0 | ha1'
      · exact absurd (S.A0_ip ha0) hne
      · exact ha1'
    · intro ha1'
      exact ⟨S.A1_sub_A ha1', by rw [S.A1_ip ha1']; norm_num⟩
  have hphi_bd : kwPhi S.A S.bd = max (affineDim S.A0) (affineDim S.A1) := by
    unfold kwPhi; rw [← S.hA0_def, hfilter_ne]
  have hdim_A0 : affineDim S.A0 = Module.finrank ℝ S.U0 :=
    affineDim_eq_finrank_span_of_zero_mem S.h0A0
  have hle_phi := S.hbd_phi b0 hb0B hb0_ne
  rw [hphi_bd, hdim_A0] at hle_phi
  have hdim_A1 : Module.finrank ℝ E - 1 ≤ affineDim S.A1 := by
    have hmax := le_trans hphi_b0 hle_phi
    rcases le_max_iff.mp hmax with h | h <;> omega
  have hB1_const := S.card_const_pair_bounds (X := S.A1) (Y := S.B1) S.A1_sub_A
    (fun b hb => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1)
    (fun b hb a1' ha1' a2' ha2' => by
      have h := (Finset.mem_filter.mp hb).2; rw [h a1' ha1', h a2' ha2'])
  have hfin_le1 : Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)) ≤ 1 := by omega
  calc S.B1.card ≤ 2 ^ Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)) := hB1_const.2.1
    _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hfin_le1
    _ = 2 := by norm_num

/-- Helper: when `dim U₀ = d - 1`, `τ ∘ π = π` on `B`. -/
lemma image_tau_pi_eq_image_pi (S : KWSetup E)
    (hdim : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 1) :
    (S.B.image S.pi).image S.tau = S.B.image S.pi := by
  have hU0_eq_U : S.U0 = S.U :=
    Submodule.eq_of_le_of_finrank_eq S.U0_le_U (by have := S.finrank_U; omega)
  ext w; simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b, hb, ?_⟩
    exact (S.U0.starProjection_eq_self_iff.mpr (hU0_eq_U ▸ Submodule.starProjection_apply_mem S.U b)).symm
  · rintro ⟨b, hb, rfl⟩
    refine ⟨S.pi b, ⟨b, hb, rfl⟩, ?_⟩
    exact S.U0.starProjection_eq_self_iff.mpr (hU0_eq_U ▸ Submodule.starProjection_apply_mem S.U b)

end KWSetup

/-- **Kupavskii–Weltge (2022) Theorem 1**: for any finite spanning families `A, B` in a
`d`-dimensional real inner product space with `⟪a, b⟫ ∈ {0, 1}`, `|A| * |B| ≤ (d + 1) * 2^d`. -/
theorem binaryScalarProduct_le : ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (_hdim : Module.finrank ℝ E = d) (A B : Finset E)
    (_hA_span : Submodule.span ℝ (A : Set E) = ⊤)
    (_hB_span : Submodule.span ℝ (B : Set E) = ⊤)
    (_hbin : HasBinaryScalarProducts A B),
    A.card * B.card ≤ (d + 1) * 2 ^ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro E _ _ _ _ hdim A B hA_span hB_span hbin
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
      have hA1 : A.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
      have hB1 : B.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
      calc A.card * B.card ≤ 1 * 1 := Nat.mul_le_mul hA1 hB1
        _ = (0 + 1) * 2 ^ 0 := by norm_num
    · have hd1 : 1 ≤ Module.finrank ℝ E := by omega
      obtain ⟨S, hA_le, hB_le⟩ := exists_kwSetup A B hd1 hA_span hB_span hbin
      suffices hS : S.A.card * S.B.card ≤ (d + 1) * 2 ^ d from
        (Nat.mul_le_mul hA_le hB_le).trans hS
      obtain ⟨hA0s_c, hB0s_c, _, _, hA0s_sp, hB0s_sp, hbin0⟩ := S.subspace_pair_props
      let d0 := Module.finrank ℝ S.U0
      have hd0_le : d0 ≤ d - 1 := by have := S.finrank_U0_le; omega
      have hd0_lt : d0 < d := by omega
      have hIH : S.A0.card * ((S.B.image S.pi).image S.tau).card ≤ (d0 + 1) * 2 ^ d0 := by
        rw [← hA0s_c, ← hB0s_c]
        exact ih d0 hd0_lt rfl S.A0s S.B0s hA0s_sp hB0s_sp hbin0
      have hterm1 : 2 * S.A0.card * (S.B.image S.pi).card ≤ (d0 + 1) * 2 ^ d := by
        have hpi := S.card_piB_le
        rw [hdim] at hpi
        have hpow : 2 * (2 ^ (d - 1 - d0) * 2 ^ d0) = 2 ^ d := by
          rw [← pow_add, show d - 1 - d0 + d0 = d - 1 by omega, ← pow_succ', show d - 1 + 1 = d by omega]
        calc 2 * S.A0.card * (S.B.image S.pi).card
            ≤ 2 * S.A0.card * (2 ^ (d - 1 - d0) * ((S.B.image S.pi).image S.tau).card) :=
              Nat.mul_le_mul_left _ hpi
          _ = 2 * 2 ^ (d - 1 - d0) * (S.A0.card * ((S.B.image S.pi).image S.tau).card) := by ring
          _ ≤ 2 * 2 ^ (d - 1 - d0) * ((d0 + 1) * 2 ^ d0) := Nat.mul_le_mul_left _ hIH
          _ = (d0 + 1) * (2 * (2 ^ (d - 1 - d0) * 2 ^ d0)) := by ring
          _ = (d0 + 1) * 2 ^ d := by rw [hpow]
      have h0 := S.card_mul_le_ineq0
      have hpart := S.card_sdiff_Bstar_eq
      have hA0B0 : S.A0.card * S.B0.card ≤ 2 ^ d := by
        have h := S.card_A0_mul_B0_add_two; rw [hdim] at h
        calc S.A0.card * S.B0.card ≤ S.A0.card * (S.B0.card + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 ^ d := h
      have hA1B1 : S.A1.card * S.B1.card ≤ 2 ^ d := hdim ▸ S.card_A1_mul_B1
      have hkey : S.A.card * S.B.card ≤ (d0 + 1) * 2 ^ d + S.A0.card * S.B0.card + S.A1.card * S.B1.card := by
        have h1 : S.A1.card * S.B0.card ≤ S.A0.card * S.B0.card := Nat.mul_le_mul_right _ S.hA0_ge_A1
        rw [hpart, mul_add] at h0
        omega
      by_cases htop0 : d0 = d - 1
      · have hB0e : S.B0 = ∅ := S.B0_eq_empty_of_dim_U0_eq (by omega)
        rw [hB0e, Finset.card_empty, mul_zero, add_zero] at hkey
        have hd_eq : d0 + 1 = d := by omega
        rw [hd_eq] at hkey
        calc S.A.card * S.B.card ≤ d * 2 ^ d + 2 ^ d := by omega
          _ = (d + 1) * 2 ^ d := by ring
      · have hd0_small : d0 + 1 ≤ d - 1 := by omega
        have h1 : (d0 + 1) * 2 ^ d ≤ (d - 1) * 2 ^ d := Nat.mul_le_mul_right _ hd0_small
        have h2 : (d - 1) * 2 ^ d + 2 ^ d + 2 ^ d = (d + 1) * 2 ^ d := by
          have : d - 1 + 1 + 1 = d + 1 := by omega
          calc (d - 1) * 2 ^ d + 2 ^ d + 2 ^ d = (d - 1 + 1 + 1) * 2 ^ d := by ring
            _ = (d + 1) * 2 ^ d := by rw [this]
        omega

/-! ## 2. Arithmetic and structural lemmas for Kupavskii–Tsarev (2024) Theorem 3 -/

/-- Kupavskii–Tsarev Inequality 2: for `2 ≤ f ≤ d`, `(d + f) * (2^(d-1) + 2^(d-f)) ≤ d * 2^d + 2 * d`. -/
lemma kt_in2 : ∀ (d f : ℕ), 2 ≤ f → f ≤ d →
    (d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) ≤ d * 2 ^ d + 2 * d := by
  intro d f hf hfd
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hfeq : f = d + 1
    · subst hfeq
      have hpow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ]; ring
      have h1 : (d + 1 + (d + 1)) * (2 ^ d + 1) = (d + 1) * (2 ^ d + 2 ^ d) + 2 * (d + 1) := by ring
      simpa [Nat.sub_self, hpow] using h1.le
    · have hfd' : f ≤ d := by omega
      have hih := ih hfd'
      by_cases hf2 : f = 2
      · subst hf2
        by_cases hd4 : d ≤ 4
        · interval_cases d <;> norm_num
        · have hpow1 : 2 ^ d = 4 * 2 ^ (d - 2) := by
            calc 2 ^ d = 2 ^ ((d - 2) + 2) := by rw [show (d - 2) + 2 = d by omega]
              _ = 4 * 2 ^ (d - 2) := by rw [pow_add]; ring
          have hpow2 : 2 ^ (d + 1) = 8 * 2 ^ (d - 2) := by rw [pow_succ, hpow1]; ring
          have hpow3 : 2 ^ (d + 1 - 2) = 2 * 2 ^ (d - 2) := by
            rw [show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ]; ring
          have hgoal : (d + 1 + 2) * (2 ^ d + 2 ^ (d + 1 - 2)) ≤ (d + 1) * 2 ^ (d + 1) + 2 * (d + 1) := by
            rw [hpow1, hpow2, hpow3]
            nlinarith [Nat.one_le_two_pow (n := d - 2)]
          simpa using hgoal
      · have hf3 : 3 ≤ f := by omega
        have h2f_all : ∀ m, 3 ≤ m → m + 1 ≤ 2 ^ (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r < 3
            · interval_cases r <;> omega
            · have := ihr (by omega)
              rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]; omega
        have h2f : f + 1 ≤ 2 ^ (f - 1) := h2f_all f hf3
        have h1 : (d + 1 + f) * (2 ^ d + 2 ^ (d + 1 - f)) =
            (d + f) * (2 ^ (d - 1) + 2 ^ (d - f)) +
              (d + f + 2) * (2 ^ (d - 1) + 2 ^ (d - f)) := by
          have hd1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
            calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
              _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
          have hdf1 : 2 ^ (d + 1 - f) = 2 * 2 ^ (d - f) := by
            rw [show d + 1 - f = (d - f) + 1 by omega, pow_succ]; ring
          rw [hd1, hdf1]; ring
        have hdiff : (d + f + 2) * (2 ^ (d - 1) + 2 ^ (d - f)) ≤ d * 2 ^ d + 2 ^ (d + 1) + 2 := by
          have hp_d1 : 2 ^ (d - 1) = 2 ^ (f - 1) * 2 ^ (d - f) := by
            rw [← pow_add, show f - 1 + (d - f) = d - 1 by omega]
          have hp_d : 2 ^ d = 2 * 2 ^ (f - 1) * 2 ^ (d - f) := by
            calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
              _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
              _ = 2 * 2 ^ (f - 1) * 2 ^ (d - f) := by rw [hp_d1]; ring
          have hp_d' : 2 ^ (d + 1) = 4 * 2 ^ (f - 1) * 2 ^ (d - f) := by
            rw [pow_succ, hp_d]; ring
          rw [hp_d1, hp_d, hp_d']
          have hcore : (d + f + 2) * (2 ^ (f - 1) + 1) ≤ (2 * d + 4) * 2 ^ (f - 1) := by
            have h1' : (d + 2 - f) * (f + 1) ≤ (d + 2 - f) * 2 ^ (f - 1) :=
              Nat.mul_le_mul_left _ h2f
            have h2' : d + f + 2 ≤ (d + 2 - f) * (f + 1) := by
              zify [show f ≤ d + 2 by omega]; nlinarith
            have h3' : (d + f + 2) * 2 ^ (f - 1) + (d + 2 - f) * 2 ^ (f - 1) = (2 * d + 4) * 2 ^ (f - 1) := by
              zify [show f ≤ d + 2 by omega]; ring
            nlinarith
          have hmul := Nat.mul_le_mul_right (2 ^ (d - f)) hcore
          calc (d + f + 2) * (2 ^ (f - 1) * 2 ^ (d - f) + 2 ^ (d - f))
              = (d + f + 2) * (2 ^ (f - 1) + 1) * 2 ^ (d - f) := by ring
            _ ≤ (2 * d + 4) * 2 ^ (f - 1) * 2 ^ (d - f) := hmul
            _ ≤ d * (2 * 2 ^ (f - 1) * 2 ^ (d - f)) + 4 * 2 ^ (f - 1) * 2 ^ (d - f) + 2 := by
                have : (2 * d + 4) * 2 ^ (f - 1) * 2 ^ (d - f) =
                    d * (2 * 2 ^ (f - 1) * 2 ^ (d - f)) + 4 * 2 ^ (f - 1) * 2 ^ (d - f) := by ring
                omega
        have hstep : (d * 2 ^ d + 2 * d) + (d * 2 ^ d + 2 ^ (d + 1) + 2) =
            (d + 1) * 2 ^ (d + 1) + 2 * (d + 1) := by rw [pow_succ]; ring
        change (d + 1 + f) * (2 ^ d + 2 ^ (d + 1 - f)) ≤ (d + 1) * 2 ^ (d + 1) + 2 * (d + 1)
        omega

lemma four_mul_sq_le_kt {d : ℕ} (hd : 3 ≤ d) : 4 * (3 * d - 9) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 7
    · interval_cases m <;> norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hquad : 4 * (3 * (m + 1) - 9) ^ 2 ≤ 2 * (4 * (3 * m - 9) ^ 2) := by
        zify [show 9 ≤ 3 * m by omega, show 9 ≤ 3 * (m + 1) by omega]; nlinarith
      have hmlt : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      rw [hpow]; nlinarith

lemma six_sub_sq_lt_kt {d : ℕ} (hd : 4 ≤ d) : (6 * d - 17) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 7
    · interval_cases m <;> norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hquad : (6 * (m + 1) - 17) ^ 2 ≤ 2 * (6 * m - 17) ^ 2 := by
        zify [show 17 ≤ 6 * m by omega, show 17 ≤ 6 * (m + 1) by omega]; nlinarith
      have hmlt : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      rw [hpow]; nlinarith

lemma kt_k_frac_bound {d k : ℕ} (hd : 4 ≤ d) (_hk3 : 3 ≤ k) (hkd : k < d) :
    (k + 2) * (d + k - 4) ≤ 2 ^ d := by
  have h1 : (k + 2) * (d + k - 4) ≤ (d + 1) * (2 * d - 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine h1.trans ?_
  clear _hk3 hkd h1
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 5
    · interval_cases m <;> norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hq : (m + 1 + 1) * (2 * (m + 1) - 5) ≤ 2 * ((m + 1) * (2 * m - 5)) := by
        zify [show 5 ≤ 2 * m by omega, show 5 ≤ 2 * (m + 1) by omega]; nlinarith
      rw [hpow]; nlinarith

lemma kt_case_a_bound {d : ℕ} (hd : 3 ≤ d) :
    (d - 1) * (2 ^ (d - 1) + 2) < (2 ^ (d - 1) - d + 3) * (d + 1) := by
  have hpow : d ≤ 2 ^ (d - 1) := by
    induction d with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> norm_num
      · have := ih (by omega); rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; omega
  have h2d_all : ∀ n, 3 ≤ n → n ^ 2 ≤ 2 ^ n + 3 := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> omega
      · have hih := ih (by omega)
        have hq : (m + 1) ^ 2 + 3 ≤ 2 * m ^ 2 := by nlinarith
        rw [pow_succ 2 m]; omega
  have h2d : d ^ 2 ≤ 2 ^ d + 3 := h2d_all d hd
  have hp : 2 ^ d = 2 * 2 ^ (d - 1) := by
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
      _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
  zify [hpow, show 1 ≤ d by omega]; nlinarith

lemma kt_case_kd_bound {d : ℕ} (hd : 3 ≤ d) :
    (d + 1) * 2 ^ d < (2 ^ d - 2 * d + 5) ^ 2 := by
  have h2d_ge : ∀ m, 3 ≤ m → 2 * m ≤ 2 ^ m := by
    intro m hm; induction m with
    | zero => omega
    | succ r ihr =>
      by_cases hr : r < 3
      · interval_cases r <;> norm_num
      · have := ihr (by omega); rw [pow_succ]; omega
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 5
    · interval_cases m <;> norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hge32 : 32 ≤ 2 ^ m :=
        le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1 := h2d_ge (m + 1) (by omega)
      have hm2 := h2d_ge m (by omega)
      zify [h1, hm2] at hih ⊢
      have hpowZ : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
      have hge32Z : (32 : ℤ) ≤ (2 : ℤ) ^ m := by exact_mod_cast hge32
      rw [hpowZ]; nlinarith

lemma two_pow_sub_one_ge_two_mul_sub_four {d : ℕ} (hd : 3 ≤ d) : 2 * d - 4 ≤ 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · interval_cases m <;> norm_num
    · have := ih (by omega); rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]; omega

lemma four_sq_le_kt {d : ℕ} (hd : 4 ≤ d) : 4 * d ^ 2 ≤ d * 2 ^ d + 2 * d := by
  have h1 : 4 * d ≤ 2 ^ d := by
    induction d with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> omega
      · have := ih (by omega); rw [pow_succ]; omega
  nlinarith

lemma four_sub_one_sq_le_kt {d : ℕ} (hd : 3 ≤ d) : 4 * (d - 1) ^ 2 ≤ d * 2 ^ d + 2 * d := by
  by_cases hd3 : d = 3
  · subst hd3; norm_num
  · have h := four_sq_le_kt (show 4 ≤ d by omega)
    have : (d - 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

namespace KWSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- If `|τ(π(B))| = dim U₀ + 1`, then by maximality of `A`, `A₀` is a full cube of size `2^(dim U₀)`. -/
lemma card_A0_eq_two_pow_of_basis (S : KWSetup E)
    (hcard : ((S.B.image S.pi).image S.tau).card = Module.finrank ℝ S.U0 + 1) :
    S.A0.card = 2 ^ Module.finrank ℝ S.U0 := by
  classical
  have hle : S.A0.card ≤ 2 ^ Module.finrank ℝ S.U0 := by
    have h1 := (S.card_const_pair_bounds S.A0_sub_A (Finset.empty_subset S.B) (by simp)).1
    rwa [← S.finrank_U0_eq] at h1
  refine le_antisymm hle ?_
  obtain ⟨_, hB0s_c, _, h0B0s, _, hB0s_sp, _⟩ := S.subspace_pair_props
  have hcard' : S.B0s.card = Module.finrank ℝ ↥S.U0 + 1 := hB0s_c.trans hcard
  obtain ⟨hli, hsp⟩ := basis_of_spanning_card_eq_add_one h0B0s hB0s_sp hcard'
  let s : Finset ↥S.U0 := S.B0s.erase 0
  have hs_card : s.card = Module.finrank ℝ ↥S.U0 := by rw [Finset.card_erase_of_mem h0B0s]; omega
  have hsp_range : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : ↥(s : Set ↥S.U0) → ↥S.U0)) := by
    rw [Subtype.range_coe_subtype]; exact hsp.ge
  let bas := Module.Basis.mk hli hsp_range
  let L : ↥S.U0 →ₗ[ℝ] ({x // x ∈ s} → ℝ) :=
    { toFun := fun a i => ⟪a, (i : ↥S.U0)⟫
      map_add' := fun x y => by ext i; exact inner_add_left _ _ _
      map_smul' := fun r x => by ext i; exact real_inner_smul_left _ _ _ }
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have horth : x - y ∈ (Submodule.span ℝ (s : Set ↥S.U0))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, x - y⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro z hz
        rw [real_inner_comm, inner_sub_left, sub_eq_zero]
        exact congrFun hxy ⟨z, Finset.mem_coe.mp hz⟩
      · simp
      · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
      · intro r u _ hu; rw [inner_smul_left, hu, mul_zero]
    rw [hsp, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  have hfin : Module.finrank ℝ ↥S.U0 = Module.finrank ℝ ({x // x ∈ s} → ℝ) := by
    rw [Module.finrank_eq_card_basis bas, Module.finrank_pi]
    simp [s]
  let toDual : ↥S.U0 ≃ₗ[ℝ] ({x // x ∈ s} → ℝ) :=
    LinearEquiv.ofBijective L ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  let embed : ({x // x ∈ s} → Bool) → E :=
    fun f => ((toDual.symm (fun i => if f i then (1 : ℝ) else 0) : ↥S.U0) : E)
  have hembed_inj : Function.Injective embed := by
    intro f g hfg
    have h1 : toDual.symm (fun i => if f i then (1 : ℝ) else 0) =
        toDual.symm (fun i => if g i then (1 : ℝ) else 0) := Subtype.ext hfg
    have h2 := congrArg toDual h1
    rw [toDual.apply_symm_apply, toDual.apply_symm_apply] at h2
    ext i; have hi := congrFun h2 i
    cases hfi : f i <;> cases hgi : g i <;> simp [hfi, hgi] at hi ⊢
  have hcube_sub : Finset.univ.image embed ⊆ S.A0 := by
    intro a ha
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ha
    set u : ↥S.U0 := toDual.symm (fun i => if f i then (1 : ℝ) else 0)
    have hu_A : (u : E) ∈ S.A := by
      refine S.hA_max (u : E) fun b hb => ?_
      have htau_mem : S.tau (S.pi b) ∈ (S.B.image S.pi).image S.tau :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb)
      let zb : ↥S.U0 := ⟨S.tau (S.pi b), Submodule.starProjection_apply_mem S.U0 (S.pi b)⟩
      have hzb_mem : zb ∈ S.B0s := Finset.mem_image.mpr
        ⟨⟨S.tau (S.pi b), htau_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hu_ip_eq : ⟪(u : E), b⟫ = ⟪u, zb⟫ := by
        change ⟪(u : E), b⟫ = ⟪(u : E), S.tau (S.pi b)⟫
        have h1 : S.U.starProjection (u : E) = (u : E) := S.U.starProjection_eq_self_iff.mpr (S.U0_le_U u.2)
        have h2 : S.U0.starProjection (u : E) = (u : E) := S.U0.starProjection_eq_self_iff.mpr u.2
        unfold tau pi
        rw [← S.U0.inner_starProjection_left_eq_right, h2, ← S.U.inner_starProjection_left_eq_right, h1]
      have hu_01 : ⟪u, zb⟫ = 0 ∨ ⟪u, zb⟫ = 1 := by
        by_cases hzb0 : zb = 0
        · left; rw [hzb0, inner_zero_right]
        · have hzbs : zb ∈ s := Finset.mem_erase.mpr ⟨hzb0, hzb_mem⟩
          have hval : (toDual u) ⟨zb, hzbs⟩ = if f ⟨zb, hzbs⟩ then (1 : ℝ) else 0 := by
            dsimp only [u]; rw [toDual.apply_symm_apply]
          change ⟪u, zb⟫ = _ at hval
          cases hf : f ⟨zb, hzbs⟩
          · left; simpa [hf] using hval
          · right; simpa [hf] using hval
      refine ⟨⟪(u : E), b⟫, hu_ip_eq ▸ hu_01, fun _ => rfl, fun hneg => ?_⟩
      -- If `∀ x ∈ A, ⟪x, b⟫ ∈ {0, -1}`, then `b ⊥ A0`, so `zb = 0` and `⟪u, b⟫ = 0 = -0`!
      have hb_orth_A0 : ∀ x ∈ S.A0, ⟪x, b⟫ = 0 := fun x hx => by
        rcases S.hA0_bin x hx b hb with h | h <;> rcases hneg x (S.A0_sub_A hx) with h' | h' <;> linarith
      have hu_0 : ⟪(u : E), b⟫ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪y, b⟫ = 0) ?_ ?_ ?_ ?_ u.2
        · intro x hx; exact hb_orth_A0 x (Finset.mem_coe.mp hx)
        · simp
        · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
        · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
      rw [hu_0, neg_zero]
    have hu_ip : ⟪(u : E), S.bd⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (S.U0_le_U u.2)
    rw [S.hA0_def]; exact Finset.mem_filter.mpr ⟨hu_A, hu_ip⟩
  calc 2 ^ Module.finrank ℝ S.U0 = 2 ^ s.card := by rw [hs_card]
    _ = (Finset.univ.image embed).card := by
        rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_coe]
    _ ≤ S.A0.card := Finset.card_le_card hcube_sub

/-- Both `B1` and `B0` are closed under `π`-fibers (`2`-to-`1`), and `π(B)` partitions cleanly
into `π(B_*) ⊔ π(B0) ⊔ π(B1)`. -/
lemma pi_fiber_closed (S : KWSetup E) :
    (∀ b ∈ S.B, ∀ b' ∈ S.B, S.pi b = S.pi b' → (b ∈ S.B1 ↔ b' ∈ S.B1)) ∧
    S.B1.card = 2 * (S.B1.image S.pi).card ∧
    S.B0.card = 2 * (S.B0.image S.pi).card ∧
    Disjoint (S.Bstar.image S.pi) (S.B1.image S.pi) ∧
    Disjoint (S.Bstar.image S.pi) (S.B0.image S.pi) ∧
    Disjoint (S.B0.image S.pi) (S.B1.image S.pi) ∧
    S.B.image S.pi = S.Bstar.image S.pi ∪ S.B0.image S.pi ∪ S.B1.image S.pi := by
  have hstar_closed : ∀ b ∈ S.B, ∀ b' ∈ S.B, S.pi b = S.pi b' → (b ∈ S.Bstar ↔ b' ∈ S.Bstar) := by
    intro b hb b' hb' hpi
    simp only [Bstar, Finset.mem_filter, hb, hb', hpi, true_and]
  have hB1_closed : ∀ b ∈ S.B, ∀ b' ∈ S.B, S.pi b = S.pi b' → (b ∈ S.B1 ↔ b' ∈ S.B1) := by
    intro b hb b' hb' hpi
    obtain ⟨t, ht⟩ := (S.pi_eq_iff b b').mp hpi
    have hconst : (∀ a ∈ S.A1, ⟪a, b⟫ = ⟪S.aStar, b⟫) ↔ (∀ a ∈ S.A1, ⟪a, b'⟫ = ⟪S.aStar, b'⟫) := by
      constructor <;> intro h a ha
      · rw [ht, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            S.A1_ip ha, S.A1_ip S.haStar_mem, h a ha]
      · have h1 := h a ha
        rw [ht, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            S.A1_ip ha, S.A1_ip S.haStar_mem] at h1
        linarith
    simp only [B1, Finset.mem_filter, Finset.mem_sdiff, hb, hb', true_and, hstar_closed b hb b' hb' hpi, hconst]
  have hB0_closed : ∀ b ∈ S.B, ∀ b' ∈ S.B, S.pi b = S.pi b' → (b ∈ S.B0 ↔ b' ∈ S.B0) := by
    intro b hb b' hb' hpi
    simp only [B0, Finset.mem_sdiff, hb, hb', true_and, hstar_closed b hb b' hb' hpi, hB1_closed b hb b' hb' hpi]
  have hcard_two : ∀ T : Finset E, T ⊆ S.B \ S.Bstar →
      (∀ b ∈ S.B, ∀ b' ∈ S.B, S.pi b = S.pi b' → (b ∈ T ↔ b' ∈ T)) →
      T.card = 2 * (T.image S.pi).card := by
    intro T hT hcl
    rw [Finset.card_eq_sum_card_image S.pi T,
        show 2 * (T.image S.pi).card = ∑ _y ∈ T.image S.pi, 2 by simp [mul_comm]]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hb_sd := hT hb
    have hbB := (Finset.mem_sdiff.mp hb_sd).1
    have hb_ns := (Finset.mem_sdiff.mp hb_sd).2
    have hfeq : T.filter (fun b' => S.pi b' = S.pi b) = S.B.filter (fun b' => S.pi b' = S.pi b) := by
      ext b'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hb'T, hpi⟩; exact ⟨(Finset.mem_sdiff.mp (hT hb'T)).1, hpi⟩
      · rintro ⟨hb'B, hpi⟩; exact ⟨(hcl b hbB b' hb'B hpi.symm).mp hb, hpi⟩
    rw [hfeq]
    have hge1 : 1 ≤ (S.B.filter (fun b' => S.pi b' = S.pi b)).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, rfl⟩⟩
    have hne1 : (S.B.filter (fun b' => S.pi b' = S.pi b)).card ≠ 1 := fun h1 =>
      hb_ns (Finset.mem_filter.mpr ⟨hbB, h1⟩)
    have hle2 := S.card_pi_fiber_le_two (S.pi b)
    omega
  refine ⟨hB1_closed, hcard_two S.B1 (Finset.filter_subset _ _) hB1_closed,
    hcard_two S.B0 Finset.sdiff_subset hB0_closed, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b2, hb2, hpi⟩ := Finset.mem_image.mp hy2
    have hb1B := (Finset.mem_filter.mp hb1).1
    have hb2B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).1
    have hb2ns := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).2
    exact hb2ns ((hstar_closed b1 hb1B b2 hb2B hpi.symm).mp hb1)
  · rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b2, hb2, hpi⟩ := Finset.mem_image.mp hy2
    have hb1B := (Finset.mem_filter.mp hb1).1
    have hb2B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2).1).1
    have hb2ns := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2).1).2
    exact hb2ns ((hstar_closed b1 hb1B b2 hb2B hpi.symm).mp hb1)
  · rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b2, hb2, hpi⟩ := Finset.mem_image.mp hy2
    have hb1B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb1).1).1
    have hb1n1 := (Finset.mem_sdiff.mp hb1).2
    have hb2B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).1
    exact hb1n1 ((hB1_closed b1 hb1B b2 hb2B hpi.symm).mpr hb2)
  · ext y; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      by_cases hs : b ∈ S.Bstar
      · exact Or.inl (Or.inl ⟨b, hs, rfl⟩)
      · by_cases h1 : b ∈ S.B1
        · exact Or.inr ⟨b, h1, rfl⟩
        · exact Or.inl (Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hs⟩, h1⟩, rfl⟩)
    · rintro ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
      · exact ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
      · exact ⟨b, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1, rfl⟩
      · exact ⟨b, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1, rfl⟩

/-- `|B_*| = |(B_*).image S.pi|`. -/
lemma card_Bstar_image_pi (S : KWSetup E) : (S.Bstar.image S.pi).card = S.Bstar.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxF := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  have hyF := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hx_mem : x ∈ S.B.filter (fun b' => S.pi b' = S.pi x) := Finset.mem_filter.mpr ⟨hxF.1, rfl⟩
  have hy_mem : y ∈ S.B.filter (fun b' => S.pi b' = S.pi x) := Finset.mem_filter.mpr ⟨hyF.1, hxy.symm⟩
  exact Finset.card_le_one.mp hxF.2.le x hx_mem y hy_mem

/-- When `dim U₀ = d - 1`, every `b ∈ B1` has `⟪a, b⟫ ∈ {0, 1}` for all `a ∈ A`. -/
lemma B1_binary_of_dim_U0 (S : KWSetup E) (hdim : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 1) :
    HasBinaryScalarProducts S.A S.B1 := by
  intro a ha b hb
  have hbB : b ∈ S.B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
  obtain ⟨ε, hε, hεb⟩ := S.hB_sign b hbB
  rcases hε with rfl | rfl
  · exact hεb a ha
  · have hb_orth_A0 : ∀ x ∈ S.A0, ⟪x, b⟫ = 0 := fun x hx => by
      rcases S.hA0_bin x hx b hbB with h | h <;> rcases hεb x (S.A0_sub_A hx) with h' | h' <;> linarith
    have hU0_eq_U : S.U0 = S.U :=
      Submodule.eq_of_le_of_finrank_eq S.U0_le_U (by have := S.finrank_U; omega)
    have hb_orth : b ∈ (S.U)ᗮ := by
      rw [← hU0_eq_U, U0, Submodule.mem_orthogonal]; intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, b⟫ = 0) ?_ ?_ ?_ ?_ hu
      · intro x hx; exact hb_orth_A0 x (Finset.mem_coe.mp hx)
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    have horth : (S.U)ᗮ = Submodule.span ℝ ({S.bd} : Set E) := by
      unfold U; exact Submodule.orthogonal_orthogonal _
    rw [horth, Submodule.mem_span_singleton] at hb_orth
    obtain ⟨r, rfl⟩ := hb_orth
    have hr := hεb S.aStar (S.A1_sub_A S.haStar_mem)
    rw [real_inner_smul_right, S.A1_ip S.haStar_mem, mul_one] at hr
    rcases hr with rfl | rfl
    · left; simp
    · exfalso; exact S.hB_no S.bd S.hbd_mem S.hbd_ne (by simpa using hbB)

/-- When `B0 = ∅`, `|B_*| ≥ d - dim(span B1)`. -/
lemma card_Bstar_ge_of_B0_empty (S : KWSetup E) (hB0 : S.B0 = ∅) :
    Module.finrank ℝ E - Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)) ≤ S.Bstar.card := by
  have hB_eq : S.B = S.Bstar ∪ S.B1 := by
    ext b; simp only [Finset.mem_union]
    constructor
    · intro hb
      by_cases hs : b ∈ S.Bstar
      · exact Or.inl hs
      · right; by_contra h1
        have : b ∈ S.B0 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hs⟩, h1⟩
        rw [hB0] at this; exact Finset.notMem_empty _ this
    · rintro (h | h)
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hsup : Submodule.span ℝ (S.Bstar : Set E) ⊔ Submodule.span ℝ (S.B1 : Set E) = ⊤ := by
    rw [← Submodule.span_union, ← Finset.coe_union, ← hB_eq, S.hB_span]
  have h1 := finrank_sup_le_add (Submodule.span ℝ (S.Bstar : Set E)) (Submodule.span ℝ (S.B1 : Set E))
  rw [hsup, finrank_top] at h1
  have h2 : Module.finrank ℝ (Submodule.span ℝ (S.Bstar : Set E)) ≤ S.Bstar.card := by
    simpa using finrank_span_le_card (R := ℝ) (S.Bstar : Set E)
  omega

/-- Every `b ∈ S.B1` has `S.pi b ∈ span(S.B1)`, because `S.bd ∈ S.B1`. -/
lemma pi_mem_span_B1 (S : KWSetup E) {b : E} (hb : b ∈ S.B1) :
    S.pi b ∈ Submodule.span ℝ (S.B1 : Set E) := by
  have hdiff : b - S.pi b ∈ (S.U)ᗮ := by
    rw [← starProjection_eq_zero_iff_orth, map_sub]
    unfold pi
    rw [S.U.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S.U b), sub_self]
  have horth : (S.U)ᗮ = Submodule.span ℝ ({S.bd} : Set E) := by
    unfold U; exact Submodule.orthogonal_orthogonal _
  rw [horth, Submodule.mem_span_singleton] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have heq : S.pi b = b - r • S.bd := by rw [hr]; abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.subset_span (Finset.mem_coe.mpr hb))
    (Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.mpr S.bd_mem_B1)))

end KWSetup

/-! ## 3. Kupavskii–Tsarev (2024) Theorem 3 -/


private lemma stability_case3c_mid_k {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (S : KWSetup E) (d : ℕ) (hdim : Module.finrank ℝ E = d)
    (hdimU0 : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 1)
    (hB0_empty : S.B0 = ∅) (hBm_le_Am : S.B.card ≤ S.A.card)
    (hA_sum : S.A.card = S.A0.card + S.A1.card)
    (hd4 : 4 ≤ d)
    (hk3 : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)))
    (hkd_lt : Module.finrank ℝ (Submodule.span ℝ (S.B1 : Set E)) < d)
    (hA1_lt_A0 : S.A1.card < S.A0.card) (hdimA1_lt : affineDim S.A1 < d - 1)
    (htarget : S.A1.card * S.B1.card + 2 * d - 4 ≤ 2 ^ d + (S.A0.card - S.A1.card) * S.Bstar.card →
      S.A.card * S.B.card ≤ d * 2 ^ d + 2 * d) :
    S.A.card * S.B.card ≤ d * 2 ^ d + 2 * d := by
  let W1 : Submodule ℝ E := Submodule.span ℝ (S.B1 : Set E)
  let k : ℕ := Module.finrank ℝ W1
  have hB1_const := S.card_const_pair_bounds (X := S.A1) (Y := S.B1) S.A1_sub_A
    (fun b hb => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1)
    (fun b hb a1' ha1' a2' ha2' => by
      have h := (Finset.mem_filter.mp hb).2; rw [h a1' ha1', h a2' ha2'])
  have hdimA1_add_k : affineDim S.A1 + k ≤ d := hdim ▸ hB1_const.2.2
  have hA1_le_pow_k : S.A1.card ≤ 2 ^ (d - k) :=
    hB1_const.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB1_le_pow_k : S.B1.card ≤ 2 ^ k := hB1_const.2.1
  have hBstar_ge : d - k ≤ S.Bstar.card := by
    have := S.card_Bstar_ge_of_B0_empty hB0_empty
    rwa [hdim] at this
  have hpow2 : 2 * 2 ^ (d - 1) = 2 ^ d := by
    calc 2 * 2 ^ (d - 1) = 2 ^ ((d - 1) + 1) := by rw [pow_succ]; ring
      _ = 2 ^ d := by rw [show (d - 1) + 1 = d by omega]
  have hA1B1 : S.A1.card * S.B1.card ≤ 2 ^ d := hdim ▸ S.card_A1_mul_B1
  let ρ : E →ₗ[ℝ] E := W1.starProjection.toLinearMap
  let Aw : Finset ↥W1 := (S.A.image ρ).attach.image
    (fun x => ⟨x.1, by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp x.2
      rw [← ha]; exact Submodule.starProjection_apply_mem W1 a⟩)
  let Bw : Finset ↥W1 := S.B1.attach.image
    (fun b => ⟨b.1, Submodule.subset_span (Finset.mem_coe.mpr b.2)⟩)
  have hBw_c : Bw.card = S.B1.card := by
    dsimp only [Bw]
    have hinj : Function.Injective (fun b : {v // v ∈ S.B1} =>
        (⟨b.1, Submodule.subset_span (Finset.mem_coe.mpr b.2)⟩ : ↥W1)) :=
      fun x y h => Subtype.ext (congrArg (fun p : ↥W1 => (p : E)) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have h0Aw : (0 : ↥W1) ∈ Aw := by
    have h0ρ : (0 : E) ∈ S.A.image ρ :=
      Finset.mem_image.mpr ⟨0, S.A0_sub_A S.h0A0, map_zero _⟩
    exact Finset.mem_image.mpr ⟨⟨0, h0ρ⟩, Finset.mem_attach _ _, rfl⟩
  have hAw_sp : Submodule.span ℝ (Aw : Set ↥W1) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy_sp : (y : E) ∈ Submodule.span ℝ (S.A : Set E) := S.hA_span ▸ Submodule.mem_top
    let ρ' : E →ₗ[ℝ] ↥W1 := W1.orthogonalProjectionOnto.toLinearMap
    have hρ'_y : ρ' (y : E) = y := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
    rw [← hρ'_y]
    have hmem : ρ' (y : E) ∈ Submodule.map ρ' (Submodule.span ℝ (S.A : Set E)) :=
      ⟨y, hy_sp, rfl⟩
    rw [Submodule.map_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ S.A := Finset.mem_coe.mp ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨ρ a, Finset.mem_image_of_mem _ ha'⟩, Finset.mem_attach _ _, rfl⟩)
  have hBw_sp : Submodule.span ℝ (Bw : Set ↥W1) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy_sp : (y : E) ∈ Submodule.span ℝ (S.B1 : Set E) := y.2
    have hinj := Submodule.map_injective_of_injective (f := W1.subtype) Subtype.val_injective
    have hmap : Submodule.map W1.subtype (Submodule.span ℝ (Bw : Set ↥W1)) = W1 := by
      rw [Submodule.map_span]
      have hcoe : W1.subtype '' (Bw : Set ↥W1) = (S.B1 : Set E) := by
        ext z; simp only [Bw, Set.mem_image, Finset.mem_coe, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨z', _, ⟨b, hb, hbz⟩, rfl⟩
          have : b = z' := congrArg (fun p : ↥W1 => (p : E)) hbz
          exact this ▸ hb
        · intro hz; exact ⟨z, Submodule.subset_span hz, ⟨z, hz, rfl⟩, rfl⟩
      rw [hcoe]
    have : (y : E) ∈ Submodule.map W1.subtype (Submodule.span ℝ (Bw : Set ↥W1)) :=
      hmap.symm ▸ y.2
    obtain ⟨z, hz, hzy⟩ := this
    exact (Subtype.ext hzy) ▸ hz
  have hbin_w : HasBinaryScalarProducts Aw Bw := by
    have hbin1 := S.B1_binary_of_dim_U0 hdimU0
    intro x hx y hy
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hy
    change ⟪ρ a, b⟫ = 0 ∨ ⟪ρ a, b⟫ = 1
    have hbW : b ∈ W1 := Submodule.subset_span (Finset.mem_coe.mpr hb)
    have hip : ⟪ρ a, b⟫ = ⟪a, b⟫ := by
      change ⟪W1.starProjection a, b⟫ = ⟪a, b⟫
      rw [W1.inner_starProjection_left_eq_right, W1.starProjection_eq_self_iff.mpr hbW]
    rw [hip]; exact hbin1 a ha b hb
  have hAw_ge : k + 1 ≤ Aw.card := spanning_card_ge_finrank_add_one h0Aw hAw_sp
  by_cases hAw_big : k + 2 ≤ Aw.card
  · -- Subcase (i): `|ρ(A)| ≥ k + 2` → KW Theorem 1 in `W1` + `kt_k_frac_bound`
    have hkw_w : Aw.card * S.B1.card ≤ (k + 1) * 2 ^ k := by
      rw [← hBw_c]; exact binaryScalarProduct_le k rfl Aw Bw hAw_sp hBw_sp hbin_w
    have hmul1 : (k + 2) * S.B1.card ≤ (k + 1) * 2 ^ k :=
      (Nat.mul_le_mul_right _ hAw_big).trans hkw_w
    have hpow_kd : 2 ^ (d - k) * 2 ^ k = 2 ^ d := by
      rw [← pow_add, show d - k + k = d by omega]
    have hmul2 : (k + 2) * (S.A1.card * S.B1.card) ≤ (k + 1) * 2 ^ d := by
      calc (k + 2) * (S.A1.card * S.B1.card)
          = S.A1.card * ((k + 2) * S.B1.card) := by ring
        _ ≤ 2 ^ (d - k) * ((k + 1) * 2 ^ k) := Nat.mul_le_mul hA1_le_pow_k hmul1
        _ = (k + 1) * (2 ^ (d - k) * 2 ^ k) := by ring
        _ = (k + 1) * 2 ^ d := by rw [hpow_kd]
    have hfrac := kt_k_frac_bound hd4 hk3 hkd_lt
    have hle_mul : (k + 2) * (S.A1.card * S.B1.card + (d + k - 4)) ≤ (k + 2) * 2 ^ d := by
      calc (k + 2) * (S.A1.card * S.B1.card + (d + k - 4))
          = (k + 2) * (S.A1.card * S.B1.card) + (k + 2) * (d + k - 4) := by ring
        _ ≤ (k + 1) * 2 ^ d + 2 ^ d := Nat.add_le_add hmul2 hfrac
        _ = (k + 2) * 2 ^ d := by ring
    have hle_sum : S.A1.card * S.B1.card + (d + k - 4) ≤ 2 ^ d :=
      Nat.le_of_mul_le_mul_left hle_mul (by omega)
    have hgap : d - k ≤ (S.A0.card - S.A1.card) * S.Bstar.card := by
      calc d - k = 1 * (d - k) := (one_mul _).symm
        _ ≤ (S.A0.card - S.A1.card) * S.Bstar.card := Nat.mul_le_mul (by omega) hBstar_ge
    exact htarget (by omega)
  · -- Subcase (ii): `|ρ(A)| = k + 1`
    have hAw_eq : Aw.card = k + 1 := by omega
    by_cases hdimA1_small : affineDim S.A1 < d - k
    · -- `affineDim A₁ ≤ d - k - 1` → `|A₁| * |B₁| ≤ 2^(d-1)`
      have hA1_le : S.A1.card ≤ 2 ^ (d - k - 1) :=
        hB1_const.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hpow_d1 : 2 ^ (d - k - 1) * 2 ^ k = 2 ^ (d - 1) := by
        rw [← pow_add, show d - k - 1 + k = d - 1 by omega]
      have hprod : S.A1.card * S.B1.card ≤ 2 ^ (d - 1) :=
        (Nat.mul_le_mul hA1_le hB1_le_pow_k).trans_eq hpow_d1
      have h2d := two_pow_sub_one_ge_two_mul_sub_four (d := d) (by omega)
      exact htarget (by rw [Nat.add_sub_assoc (by omega : 4 ≤ 2 * d)]; omega)
    · -- `affineDim A₁ = d - k`: dual basis on `Aw.erase 0` + `S.hbd_minor`!
      have hdimA1_eq_dk : affineDim S.A1 = d - k := by omega
      obtain ⟨hli_w, hsp_w⟩ := basis_of_spanning_card_eq_add_one h0Aw hAw_sp hAw_eq
      have hsp_w_range : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : ↥((Aw.erase 0 : Finset ↥W1) : Set ↥W1) → ↥W1)) := by
        rw [Subtype.range_coe_subtype]; exact hsp_w.ge
      let B_basis : Module.Basis ↥((Aw.erase 0 : Finset ↥W1) : Set ↥W1) ℝ ↥W1 :=
        Module.Basis.mk hli_w hsp_w_range
      -- All `a ∈ S.A1` share the same projection `p1 = ρ(aStar) ≠ 0`
      have hρ_A1 : ∀ a ∈ S.A1, ρ a = ρ S.aStar := fun a ha => by
        have hdiff_orth : a - S.aStar ∈ W1ᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          refine Submodule.span_induction (p := fun u _ => ⟪u, a - S.aStar⟫ = 0) ?_ ?_ ?_ ?_ hu
          · intro b hb
            have hconst := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            rw [real_inner_comm, inner_sub_left, hconst a ha, sub_self]
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
        have h0 : ρ (a - S.aStar) = 0 :=
          (starProjection_eq_zero_iff_orth W1 (a - S.aStar)).mpr hdiff_orth
        rw [map_sub, sub_eq_zero] at h0; exact h0
      let p1 : ↥W1 := ⟨ρ S.aStar, Submodule.starProjection_apply_mem W1 S.aStar⟩
      have hp1_ne : p1 ≠ 0 := fun h0 => by
        have hρ0 : ρ S.aStar = 0 := congrArg Subtype.val h0
        have hbdW : S.bd ∈ W1 := Submodule.subset_span (Finset.mem_coe.mpr S.bd_mem_B1)
        have hip : ⟪ρ S.aStar, S.bd⟫ = ⟪S.aStar, S.bd⟫ := by
          change ⟪W1.starProjection S.aStar, S.bd⟫ = ⟪S.aStar, S.bd⟫
          rw [W1.inner_starProjection_left_eq_right, W1.starProjection_eq_self_iff.mpr hbdW]
        rw [hρ0, inner_zero_left, S.A1_ip S.haStar_mem] at hip
        norm_num at hip
      have hp1_mem : p1 ∈ Aw.erase 0 := by
        rw [Finset.mem_erase]
        refine ⟨hp1_ne, Finset.mem_image.mpr
          ⟨⟨ρ S.aStar, Finset.mem_image_of_mem _ (S.A1_sub_A S.haStar_mem)⟩, Finset.mem_attach _ _, rfl⟩⟩
      -- `vectorSpan ℝ S.A1 = W1ᗮ` (same finrank `d - k`)
      have hvsA1_eq : vectorSpan ℝ (S.A1 : Set E) = W1ᗮ := by
        have hle : vectorSpan ℝ (S.A1 : Set E) ≤ W1ᗮ := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a1', ha1', a2', ha2', rfl⟩
          show a1' - a2' ∈ W1ᗮ
          rw [← starProjection_eq_zero_iff_orth]
          change ρ (a1' - a2') = 0
          rw [map_sub, hρ_A1 a1' (Finset.mem_coe.mp ha1'), hρ_A1 a2' (Finset.mem_coe.mp ha2'), sub_self]
        have hdim_orth : Module.finrank ℝ W1ᗮ = d - k := by
          have := Submodule.finrank_add_finrank_orthogonal W1; dsimp only [k]; omega
        exact Submodule.eq_of_le_of_finrank_eq hle (by unfold affineDim at hdimA1_eq_dk; omega)
      -- Dual linear equivalence `toDualW : ↥W1 ≃ₗ[ℝ] ({x // x ∈ Aw.erase 0} → ℝ)`
      let Lw : ↥W1 →ₗ[ℝ] ({x // x ∈ Aw.erase 0} → ℝ) :=
        { toFun := fun b i => ⟪(i.1 : E), (b : E)⟫
          map_add' := fun x y => by ext i; exact inner_add_right _ _ _
          map_smul' := fun r x => by ext i; exact real_inner_smul_right _ _ _ }
      have hLw_inj : Function.Injective Lw := by
        intro x y hxy
        have horth : x - y ∈ (Submodule.span ℝ ((Aw.erase 0 : Finset ↥W1) : Set ↥W1))ᗮ := by
          rw [Submodule.mem_orthogonal]; intro v hv
          refine Submodule.span_induction (p := fun v _ => ⟪v, x - y⟫ = 0) ?_ ?_ ?_ ?_ hv
          · intro z hz
            change ⟪(z : E), (x : E) - (y : E)⟫ = 0
            rw [inner_sub_right, sub_eq_zero]
            exact congrFun hxy ⟨z, Finset.mem_coe.mp hz⟩
          · simp
          · intro v1 v2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
          · intro r v1 _ h1; rw [inner_smul_left, h1, mul_zero]
        rw [hsp_w, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
        exact sub_eq_zero.mp horth
      have hfinW : Module.finrank ℝ ↥W1 = Module.finrank ℝ ({x // x ∈ Aw.erase 0} → ℝ) := by
        rw [Module.finrank_eq_card_basis B_basis, Module.finrank_pi]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe)
      let toDualW : ↥W1 ≃ₗ[ℝ] ({x // x ∈ Aw.erase 0} → ℝ) :=
        LinearEquiv.ofBijective Lw ⟨hLw_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinW).mp hLw_inj⟩
      -- For every `u ∈ (Aw.erase 0).erase p1`, construct dual vector `bu ∈ S.B` and show `|A₁| ≤ |{a ∈ A : ρ a = u}|`!
      have hfiber_ge : ∀ u ∈ (Aw.erase 0).erase p1,
          S.A1.card ≤ (S.A.filter (fun a => ρ a = (u : E))).card := by
        intro u hu
        have hu_er : u ∈ Aw.erase 0 := Finset.mem_of_mem_erase hu
        have hu_ne_p1 : u ≠ p1 := (Finset.mem_erase.mp hu).1
        have hu_ne0 : u ≠ 0 := (Finset.mem_erase.mp hu_er).1
        let u_idx : {x // x ∈ Aw.erase 0} := ⟨u, hu_er⟩
        let bu_sub : ↥W1 := toDualW.symm (fun i => if i = u_idx then (1 : ℝ) else 0)
        let bu : E := (bu_sub : E)
        have hbu_coord : ∀ i : {x // x ∈ Aw.erase 0}, ⟪(i.1 : E), bu⟫ = if i = u_idx then 1 else 0 := fun i => by
          have h := congrFun (toDualW.apply_symm_apply (fun j : {x // x ∈ Aw.erase 0} => if j = u_idx then (1 : ℝ) else 0)) i
          exact h
        have hbu_on_A : ∀ a ∈ S.A, ⟪a, bu⟫ = if ρ a = (u : E) then 1 else 0 := fun a ha => by
          have hbuW : bu ∈ W1 := bu_sub.2
          have hip1 : ⟪a, bu⟫ = ⟪ρ a, bu⟫ := by
            change ⟪a, bu⟫ = ⟪W1.starProjection a, bu⟫
            rw [W1.inner_starProjection_left_eq_right, W1.starProjection_eq_self_iff.mpr hbuW]
          rw [hip1]
          let xw : ↥W1 := ⟨ρ a, Submodule.starProjection_apply_mem W1 a⟩
          have hxw_mem : xw ∈ Aw :=
            Finset.mem_image.mpr ⟨⟨ρ a, Finset.mem_image_of_mem _ ha⟩, Finset.mem_attach _ _, rfl⟩
          change ⟪(xw : E), bu⟫ = if (xw : E) = (u : E) then 1 else 0
          by_cases hx0 : xw = 0
          · have hx0E : (xw : E) = 0 := congrArg Subtype.val hx0
            rw [hx0E, inner_zero_left, if_neg]
            intro heq; exact hu_ne0 (Subtype.ext heq.symm)
          · have hxw_er : xw ∈ Aw.erase 0 := Finset.mem_erase.mpr ⟨hx0, hxw_mem⟩
            let x_idx : {x // x ∈ Aw.erase 0} := ⟨xw, hxw_er⟩
            rw [hbu_coord x_idx]
            by_cases heq : x_idx = u_idx
            · rw [if_pos heq, if_pos (congrArg (fun z : {x // x ∈ Aw.erase 0} => (z.1 : E)) heq)]
            · rw [if_neg heq, if_neg]
              intro hval; exact heq (Subtype.ext (Subtype.ext hval))
        have hbu_bin : ∀ a ∈ S.A, ⟪a, bu⟫ = 0 ∨ ⟪a, bu⟫ = 1 := fun a ha => by
          rw [hbu_on_A a ha]; split_ifs <;> simp
        have hbu_B_or : bu ∈ S.B ∨ -bu ∈ S.B :=
          S.hB_max_sign bu ⟨1, Or.inl rfl, hbu_bin⟩
        obtain ⟨bv, hbvB, hbv_sign⟩ : ∃ bv ∈ S.B, bv = bu ∨ bv = -bu := by
          rcases hbu_B_or with h | h
          · exact ⟨bu, h, Or.inl rfl⟩
          · exact ⟨-bu, h, Or.inr rfl⟩
        have hbu_ne0 : bu ≠ 0 := fun h0 => by
          have h1 := hbu_coord u_idx
          rw [h0, inner_zero_right, if_pos rfl] at h1
          norm_num at h1
        have hbv_ne0 : bv ≠ 0 := by
          rcases hbv_sign with rfl | rfl
          · exact hbu_ne0
          · exact neg_ne_zero.mpr hbu_ne0
        have hbv_zero_iff : ∀ a ∈ S.A, ⟪a, bv⟫ = 0 ↔ ρ a ≠ (u : E) := fun a ha => by
          rcases hbv_sign with rfl | rfl
          · rw [hbu_on_A a ha]; split_ifs with h <;> simp [h]
          · rw [inner_neg_right, neg_eq_zero, hbu_on_A a ha]; split_ifs with h <;> simp [h]
        let F0 := S.A.filter (fun a => ⟪a, bv⟫ = 0)
        let F1 := S.A.filter (fun a => ⟪a, bv⟫ ≠ 0)
        have hF1_eq : F1 = S.A.filter (fun a => ρ a = (u : E)) := by
          ext a; simp only [F1, Finset.mem_filter]
          exact ⟨fun ⟨ha, hne⟩ => ⟨ha, not_not.mp fun h => hne ((hbv_zero_iff a ha).mpr h)⟩,
                 fun ⟨ha, heq⟩ => ⟨ha, fun h0 => ((hbv_zero_iff a ha).mp h0) heq⟩⟩
        -- Show `affineDim F0 ≥ d - 1`: `0 ∈ F0`, `W1ᗮ ≤ span F0`, `ρ(span F0) ≥ span((Aw.erase 0).erase u)`!
        have h0F0 : (0 : E) ∈ F0 := by
          refine Finset.mem_filter.mpr ⟨S.A0_sub_A S.h0A0, (hbv_zero_iff 0 (S.A0_sub_A S.h0A0)).mpr ?_⟩
          rw [map_zero]; exact fun h => hu_ne0 (Subtype.ext h.symm)
        have hA1_sub_F0 : S.A1 ⊆ F0 := fun a ha =>
          Finset.mem_filter.mpr ⟨S.A1_sub_A ha, (hbv_zero_iff a (S.A1_sub_A ha)).mpr (by
            rw [hρ_A1 a ha]; exact fun h => hu_ne_p1 (Subtype.ext h.symm))⟩
        let VF0 : Submodule ℝ E := Submodule.span ℝ (F0 : Set E)
        have hW1orth_le : W1ᗮ ≤ VF0 := by
          rw [← hvsA1_eq, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a1', ha1', a2', ha2', rfl⟩
          exact VF0.sub_mem (Submodule.subset_span (Finset.mem_coe.mpr (hA1_sub_F0 (Finset.mem_coe.mp ha1'))))
            (Submodule.subset_span (Finset.mem_coe.mpr (hA1_sub_F0 (Finset.mem_coe.mp ha2'))))
        let ρV : VF0 →ₗ[ℝ] E := ρ.domRestrict VF0
        have hker_ge : d - k ≤ Module.finrank ℝ (LinearMap.ker ρV) := by
          let K : Submodule ℝ VF0 := Submodule.comap VF0.subtype W1ᗮ
          have hK_le : K ≤ LinearMap.ker ρV := fun x hx => by
            rw [LinearMap.mem_ker]; exact (starProjection_eq_zero_iff_orth W1 x.1).mpr hx
          have hmapK : Submodule.map VF0.subtype K = W1ᗮ := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_eq_right.mpr hW1orth_le
          have hdimK : Module.finrank ℝ K = d - k := by
            have heq := (Submodule.equivMapOfInjective VF0.subtype Subtype.val_injective K).finrank_eq
            rw [hmapK] at heq
            have := Submodule.finrank_add_finrank_orthogonal W1; dsimp only [k]; omega
          rw [← hdimK]; exact Submodule.finrank_mono hK_le
        have hrg_ge : k - 1 ≤ Module.finrank ℝ (LinearMap.range ρV) := by
          let S_u := (Aw.erase 0).erase u
          have hSu_card : S_u.card = k - 1 := by
            dsimp only [S_u]; rw [Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem h0Aw, hAw_eq]; omega
          have hSu_li : LinearIndependent ℝ (fun w : ↥(S_u : Set ↥W1) => (w.1 : E)) := by
            let emb : ↥(S_u : Set ↥W1) → ↥((Aw.erase 0 : Finset ↥W1) : Set ↥W1) := fun w =>
              ⟨w.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp w.2))⟩
            have hemb_inj : Function.Injective emb := fun x y h =>
              Subtype.ext (congrArg (fun z : ↥((Aw.erase 0 : Finset ↥W1) : Set ↥W1) => z.1) h)
            exact (hli_w.comp emb hemb_inj).map' W1.subtype (Submodule.ker_subtype W1)
          have hSu_sub : Submodule.span ℝ (Set.range (fun w : ↥(S_u : Set ↥W1) => (w.1 : E))) ≤
              LinearMap.range ρV := by
            rw [Submodule.span_le]; rintro _ ⟨⟨w, hw⟩, rfl⟩
            have hw_er : w ∈ Aw.erase 0 := Finset.mem_of_mem_erase (Finset.mem_coe.mp hw)
            have hw_ne_u : w ≠ u := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1
            have hw_Aw : w ∈ Aw := Finset.mem_of_mem_erase hw_er
            obtain ⟨⟨v, hv⟩, _, hv_eq⟩ := Finset.mem_image.mp hw_Aw
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
            have hva : ρ a = (w : E) := congrArg Subtype.val hv_eq
            have haF0 : a ∈ F0 := Finset.mem_filter.mpr ⟨ha, (hbv_zero_iff a ha).mpr (by
              rw [hva]; exact fun h => hw_ne_u (Subtype.ext h))⟩
            exact ⟨⟨a, Submodule.subset_span (Finset.mem_coe.mpr haF0)⟩, hva⟩
          have hdim_Su : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun w : ↥(S_u : Set ↥W1) => (w.1 : E)))) = k - 1 := by
            simpa [hSu_card] using finrank_span_eq_card hSu_li
          rw [← hdim_Su]; exact Submodule.finrank_mono hSu_sub
        have hrn := LinearMap.finrank_range_add_finrank_ker ρV
        have hdimF0 : d - 1 ≤ affineDim F0 := by
          have h1 : affineDim F0 = Module.finrank ℝ VF0 := affineDim_eq_finrank_span_of_zero_mem h0F0
          omega
        have hphi_bd : kwPhi S.A S.bd = d - 1 := by
          have hfilter_ne : S.A.filter (fun a => ⟪a, S.bd⟫ ≠ 0) = S.A1 := by
            ext a; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨ha, hne⟩
              rw [S.hA_part] at ha
              rcases Finset.mem_union.mp ha with ha0 | ha1'
              · exact absurd (S.A0_ip ha0) hne
              · exact ha1'
            · intro ha1'; exact ⟨S.A1_sub_A ha1', by rw [S.A1_ip ha1']; norm_num⟩
          unfold kwPhi; rw [← S.hA0_def, hfilter_ne, affineDim_eq_finrank_span_of_zero_mem S.h0A0]
          change max (Module.finrank ℝ S.U0) (affineDim S.A1) = d - 1
          omega
        have hphi_bv : kwPhi S.A bv = kwPhi S.A S.bd := by
          have hle := S.hbd_phi bv hbvB hbv_ne0
          have hge : d - 1 ≤ kwPhi S.A bv := hdimF0.trans (le_max_left _ _)
          omega
        have hminor := S.hbd_minor bv hbvB hbv_ne0 hphi_bv
        have hminor_bd : kwMinorCard S.A S.bd = S.A1.card := by
          have hfilter_ne : S.A.filter (fun a => ⟪a, S.bd⟫ ≠ 0) = S.A1 := by
            ext a; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨ha, hne⟩
              rw [S.hA_part] at ha
              rcases Finset.mem_union.mp ha with ha0 | ha1'
              · exact absurd (S.A0_ip ha0) hne
              · exact ha1'
            · intro ha1'; exact ⟨S.A1_sub_A ha1', by rw [S.A1_ip ha1']; norm_num⟩
          unfold kwMinorCard; rw [← S.hA0_def, hfilter_ne]
          exact min_eq_right S.hA0_ge_A1
        have hminor_bv : kwMinorCard S.A bv ≤ F1.card := min_le_right _ _
        rw [hminor_bd] at hminor
        rw [hF1_eq] at hminor_bv
        exact hminor.trans hminor_bv
      -- Sum the disjoint fibers `F_u ⊆ S.A0.erase 0` over `u ∈ (Aw.erase 0).erase p1`!
      let U_other := (Aw.erase 0).erase p1
      have hU_other_card : U_other.card = k - 1 := by
        dsimp only [U_other]
        rw [Finset.card_erase_of_mem hp1_mem, Finset.card_erase_of_mem h0Aw, hAw_eq]; omega
      have hbi_sub : U_other.biUnion (fun u => S.A.filter (fun a => ρ a = (u : E))) ⊆ S.A0.erase 0 := by
        intro a ha
        obtain ⟨u, hu, haF⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨haA, haρ⟩ := Finset.mem_filter.mp haF
        have hu_er : u ∈ Aw.erase 0 := Finset.mem_of_mem_erase hu
        have hu_ne_p1 : u ≠ p1 := (Finset.mem_erase.mp hu).1
        have hu_ne0 : u ≠ 0 := (Finset.mem_erase.mp hu_er).1
        rw [Finset.mem_erase]
        refine ⟨fun ha0 => hu_ne0 (Subtype.ext (by change (u : E) = 0; rw [← haρ, ha0, map_zero])), ?_⟩
        rw [S.hA_part] at haA
        rcases Finset.mem_union.mp haA with ha0 | ha1
        · exact ha0
        · exfalso; exact hu_ne_p1 (Subtype.ext (by rw [← haρ, hρ_A1 a ha1]))
      have hbi_disj : (U_other : Set ↥W1).PairwiseDisjoint (fun u => S.A.filter (fun a => ρ a = (u : E))) := by
        intro u _ v _ huv
        change Disjoint _ _; rw [Finset.disjoint_left]; intro a hau hav
        exact huv (Subtype.ext ((Finset.mem_filter.mp hau).2.symm.trans (Finset.mem_filter.mp hav).2))
      have hA0_ge_sum : (k - 1) * S.A1.card ≤ (S.A0.erase 0).card := by
        calc (k - 1) * S.A1.card
            = ∑ _u ∈ U_other, S.A1.card := by simp [hU_other_card]
          _ ≤ ∑ u ∈ U_other, (S.A.filter (fun a => ρ a = (u : E))).card :=
              Finset.sum_le_sum fun u hu => hfiber_ge u hu
          _ = (U_other.biUnion (fun u => S.A.filter (fun a => ρ a = (u : E)))).card :=
              (Finset.card_biUnion hbi_disj).symm
          _ ≤ (S.A0.erase 0).card := Finset.card_le_card hbi_sub
      have hA0_ge_2A1 : 2 * S.A1.card + 1 ≤ S.A0.card := by
        rw [Finset.card_erase_of_mem S.h0A0] at hA0_ge_sum
        have hpos : 1 ≤ S.A0.card := Finset.card_pos.mpr ⟨0, S.h0A0⟩
        have h2 : 2 * S.A1.card ≤ (k - 1) * S.A1.card := Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hbig : 2 * d - 4 ≤ (S.A0.card - S.A1.card) * S.Bstar.card
      · exact htarget (by omega)
      · have hBstar_pos : 1 ≤ S.Bstar.card := by dsimp only [k, W1] at hBstar_ge; omega
        have hdiff_lt : S.A0.card - S.A1.card < 2 * d - 4 := by
          have h1 : S.A0.card - S.A1.card ≤ (S.A0.card - S.A1.card) * S.Bstar.card := Nat.le_mul_of_pos_right _ hBstar_pos
          omega
        have hA1_le : S.A1.card ≤ 2 * d - 6 := by omega
        have hA0_le : S.A0.card ≤ 4 * d - 11 := by omega
        have hA_le : S.A.card ≤ 6 * d - 17 := by omega
        have hB_le : S.B.card ≤ 6 * d - 17 := hBm_le_Am.trans hA_le
        calc S.A.card * S.B.card
            ≤ (6 * d - 17) * (6 * d - 17) := Nat.mul_le_mul hA_le hB_le
          _ = (6 * d - 17) ^ 2 := (sq _).symm
          _ ≤ d * 2 ^ d + 2 * d := six_sub_sq_lt_kt hd4

/-- **Kupavskii–Tsarev (2024) Theorem 3**: if `A, B` span a `d`-dimensional real inner product
space with binary scalar products and `|A|, |B| ≥ d + 2`, then `|A| * |B| ≤ d * 2^d + 2 * d`. -/
theorem binaryScalarProduct_stability : ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (_hdim : Module.finrank ℝ E = d) (A B : Finset E)
    (_hA_span : Submodule.span ℝ (A : Set E) = ⊤)
    (_hB_span : Submodule.span ℝ (B : Set E) = ⊤)
    (_hbin : HasBinaryScalarProducts A B)
    (_hA_ge : d + 2 ≤ A.card) (_hB_ge : d + 2 ≤ B.card),
    A.card * B.card ≤ d * 2 ^ d + 2 * d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro E _ _ _ _ hdim A B hA_span hB_span hbin hA_ge hB_ge
    by_cases hd3 : d < 3
    · have hkw := binaryScalarProduct_le d hdim A B hA_span hB_span hbin
      interval_cases d
      · -- `d = 0`: `|A| ≥ 2` contradicts `|A| ≤ 1`
        have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
        have : A.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
        omega
      · -- `d = 1`: `|A| * |B| ≥ 9 > 4 = 2 * 2^1` contradicts `hkw`
        nlinarith
      · -- `d = 2`: `(2+1)*2^2 = 12 = 2*2^2 + 2*2`
        simpa using hkw
    · have hd_ge3 : 3 ≤ d := by omega
      -- First pass to simultaneously maximal `(Am, Bm)` and swap so `Bm.card ≤ Am.card`!
      obtain ⟨Am0, Bm0, hAAm, hBBm, h0Am, h0Bm, hAm_sp, hBm_sp, hbin_m, hAm_max, hBm_max⟩ :=
        exists_maximal_binary_pair A B hA_span hB_span hbin
      have hAm_ge : d + 2 ≤ Am0.card := hA_ge.trans (Finset.card_le_card hAAm)
      have hBm_ge : d + 2 ≤ Bm0.card := hB_ge.trans (Finset.card_le_card hBBm)
      suffices hmain : ∀ (Am Bm : Finset E),
          (0 : E) ∈ Am → (0 : E) ∈ Bm →
          Submodule.span ℝ (Am : Set E) = ⊤ → Submodule.span ℝ (Bm : Set E) = ⊤ →
          HasBinaryScalarProducts Am Bm →
          (∀ a : E, (∀ b ∈ Bm, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → a ∈ Am) →
          (∀ b : E, (∀ a ∈ Am, ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = 1) → b ∈ Bm) →
          d + 2 ≤ Am.card → d + 2 ≤ Bm.card → Bm.card ≤ Am.card →
          Am.card * Bm.card ≤ d * 2 ^ d + 2 * d by
        have hbound : Am0.card * Bm0.card ≤ d * 2 ^ d + 2 * d := by
          by_cases hle : Bm0.card ≤ Am0.card
          · exact hmain Am0 Bm0 h0Am h0Bm hAm_sp hBm_sp hbin_m hAm_max hBm_max hAm_ge hBm_ge hle
          · rw [mul_comm]
            exact hmain Bm0 Am0 h0Bm h0Am hBm_sp hAm_sp
              (fun b hb a ha => by rw [real_inner_comm]; exact hbin_m a ha b hb)
              (fun b hb => hBm_max b fun a ha => by rw [real_inner_comm]; exact hb a ha)
              (fun a ha => hAm_max a fun b hb => by rw [real_inner_comm]; exact ha b hb)
              hBm_ge hAm_ge (by omega)
        exact (Nat.mul_le_mul (Finset.card_le_card hAAm) (Finset.card_le_card hBBm)).trans hbound
      intro Am Bm h0Am h0Bm hAm_sp hBm_sp hbin_m hAm_max hBm_max hAm_ge hBm_ge hBm_le_Am
      obtain ⟨S, hSA, hSB⟩ := kwSetup_of_maximal Am Bm (by omega) h0Am h0Bm hAm_sp hBm_sp hbin_m hAm_max hBm_max
      rw [← hSA] at hAm_ge hBm_le_Am ⊢
      rw [← hSB] at hBm_ge hBm_le_Am ⊢
      -- Basic facts on `S`
      obtain ⟨hA0s_c, hB0s_c, h0A0s, h0B0s, hA0s_sp, hB0s_sp, hbin0⟩ := S.subspace_pair_props
      let d0 := Module.finrank ℝ S.U0
      have hd0_le : d0 ≤ d - 1 := by have := S.finrank_U0_le; omega
      have hA_sum : S.A.card = S.A0.card + S.A1.card := by
        rw [S.hA_part, Finset.card_union_of_disjoint S.hA_disj]
      have hA_le_2A0 : S.A.card ≤ 2 * S.A0.card := by have := S.hA0_ge_A1; omega
      have hA0_ge_d0 : d0 + 1 ≤ S.A0.card := by
        rw [← hA0s_c]; exact spanning_card_ge_finrank_add_one h0A0s hA0s_sp
      have hZ_ge_d0 : d0 + 1 ≤ ((S.B.image S.pi).image S.tau).card := by
        rw [← hB0s_c]; exact spanning_card_ge_finrank_add_one h0B0s hB0s_sp
      have hA0B0_2 : S.A0.card * (S.B0.card + 2) ≤ 2 ^ d := hdim ▸ S.card_A0_mul_B0_add_two
      have hA1B1 : S.A1.card * S.B1.card ≤ 2 ^ d := hdim ▸ S.card_A1_mul_B1
      have hpi_fib := S.pi_fiber_closed
      have hid := S.card_mul_identity
      have hpart := S.card_sdiff_Bstar_eq
      -- Case split on `d0 = dim U₀`: (1) `d0 < d - 2`, (2) `d0 = d - 2`, (3) `d0 = d - 1`
      by_cases hcase1 : d0 < d - 2
      · -- Case 1: `dim U₀ < d - 2` → `|A| |B| ≤ (d0 + 1) 2^d + 2^d + 2^d ≤ d 2^d`
        have hkw0 : S.A0.card * ((S.B.image S.pi).image S.tau).card ≤ (d0 + 1) * 2 ^ d0 := by
          rw [← hA0s_c, ← hB0s_c]; exact binaryScalarProduct_le d0 rfl S.A0s S.B0s hA0s_sp hB0s_sp hbin0
        have hterm1 : 2 * S.A0.card * (S.B.image S.pi).card ≤ (d0 + 1) * 2 ^ d := by
          have hpi := hdim ▸ S.card_piB_le
          have hpow : 2 * (2 ^ (d - 1 - d0) * 2 ^ d0) = 2 ^ d := by
            rw [← pow_add, show d - 1 - d0 + d0 = d - 1 by omega, ← pow_succ', show d - 1 + 1 = d by omega]
          calc 2 * S.A0.card * (S.B.image S.pi).card
              ≤ 2 * S.A0.card * (2 ^ (d - 1 - d0) * ((S.B.image S.pi).image S.tau).card) :=
                Nat.mul_le_mul_left _ hpi
            _ = 2 * 2 ^ (d - 1 - d0) * (S.A0.card * ((S.B.image S.pi).image S.tau).card) := by ring
            _ ≤ 2 * 2 ^ (d - 1 - d0) * ((d0 + 1) * 2 ^ d0) := Nat.mul_le_mul_left _ hkw0
            _ = (d0 + 1) * (2 * (2 ^ (d - 1 - d0) * 2 ^ d0)) := by ring
            _ = (d0 + 1) * 2 ^ d := by rw [hpow]
        have h1 : (d0 + 1) * 2 ^ d ≤ (d - 2) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
        have hA0B0 : S.A0.card * S.B0.card ≤ 2 ^ d :=
          (Nat.mul_le_mul_left _ (by omega : S.B0.card ≤ S.B0.card + 2)).trans hA0B0_2
        have hA1B0 : S.A1.card * S.B0.card ≤ S.A0.card * S.B0.card := Nat.mul_le_mul_right _ S.hA0_ge_A1
        have h2 : (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = d * 2 ^ d := by
          calc (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = (d - 2 + 1 + 1) * 2 ^ d := by ring
            _ = d * 2 ^ d := by rw [show d - 2 + 1 + 1 = d by omega]
        rw [hpart, mul_add] at hid; omega
      · by_cases hcase2 : d0 = d - 2
        · -- Case 2: `dim U₀ = d - 2`
          -- Uniform bound `|A₁| * |B \ B_*| ≤ 2^d` in all subcases of Case 2!
          have hA1_sdiff_le : S.A1.card * (S.B \ S.Bstar).card ≤ 2 ^ d := by
            rw [hpart]
            by_cases hB0e : S.B0 = ∅
            · rw [hB0e, Finset.card_empty, zero_add]; exact hA1B1
            · have hB1_le2 : S.B1.card ≤ 2 :=
                S.B1_card_le_two_of_B0_nonempty_of_dim_U0 (by omega)
                  (by dsimp only [d0] at hcase2; omega) (Finset.nonempty_iff_ne_empty.mpr hB0e)
              calc S.A1.card * (S.B0.card + S.B1.card)
                  ≤ S.A0.card * (S.B0.card + 2) :=
                    Nat.mul_le_mul S.hA0_ge_A1 (by omega)
                _ ≤ 2 ^ d := hA0B0_2
          have hpi_le_2Z : (S.B.image S.pi).card ≤ 2 * ((S.B.image S.pi).image S.tau).card := by
            have hpi := hdim ▸ S.card_piB_le
            rwa [show d - 1 - Module.finrank ℝ S.U0 = 1 by dsimp only [d0] at hcase2; omega,
                 pow_one] at hpi
          have hpow4 : 4 * 2 ^ (d - 2) = 2 ^ d := by
            calc 4 * 2 ^ (d - 2) = 2 ^ ((d - 2) + 2) := by rw [pow_add]; ring
              _ = 2 ^ d := by rw [show (d - 2) + 2 = d by omega]
          by_cases h2a : ((S.B.image S.pi).image S.tau).card = d - 1
          · -- Case 2(a): `|τ(π(B))| = d - 1 = d0 + 1` → `|A₀| = 2^(d-2)`
            have hA0_pow : S.A0.card = 2 ^ (d - 2) := by
              have := S.card_A0_eq_two_pow_of_basis (by dsimp only [d0] at hcase2; omega)
              rwa [show Module.finrank ℝ S.U0 = d - 2 from hcase2] at this
            have ht1 : 2 * S.A0.card * (S.B.image S.pi).card ≤ (d - 1) * 2 ^ d := by
              calc 2 * S.A0.card * (S.B.image S.pi).card
                  ≤ 2 * 2 ^ (d - 2) * (2 * (d - 1)) := by
                    rw [hA0_pow]; exact Nat.mul_le_mul_left _ (h2a ▸ hpi_le_2Z)
                _ = (d - 1) * (4 * 2 ^ (d - 2)) := by ring
                _ = (d - 1) * 2 ^ d := by rw [hpow4]
            have hsum_d : (d - 1) * 2 ^ d + 2 ^ d = d * 2 ^ d := by
              calc (d - 1) * 2 ^ d + 2 ^ d = (d - 1 + 1) * 2 ^ d := by ring
                _ = d * 2 ^ d := by rw [show d - 1 + 1 = d by omega]
            omega
          · by_cases h2b : S.A0.card = d - 1
            · -- Case 2(b): `|A₀| = d - 1` → `|B| ≤ |A| ≤ 2(d-1)` → `|A||B| ≤ 4(d-1)^2`
              have hA_le : S.A.card ≤ 2 * (d - 1) := by omega
              have hB_le : S.B.card ≤ 2 * (d - 1) := hBm_le_Am.trans hA_le
              calc S.A.card * S.B.card ≤ (2 * (d - 1)) * (2 * (d - 1)) := Nat.mul_le_mul hA_le hB_le
                _ = 4 * (d - 1) ^ 2 := by ring
                _ ≤ d * 2 ^ d + 2 * d := four_sub_one_sq_le_kt hd_ge3
            · -- Case 2(c): `|A₀| ≥ d = d0 + 2` and `|τ(π(B))| ≥ d = d0 + 2` → apply IH in `U₀`
              have hih0 : S.A0.card * ((S.B.image S.pi).image S.tau).card ≤
                  (d - 2) * 2 ^ (d - 2) + 2 * (d - 2) := by
                have h := ih d0 (by omega) rfl S.A0s S.B0s hA0s_sp hB0s_sp hbin0
                  (by rw [hA0s_c]; omega) (by rw [hB0s_c]; omega)
                rw [hA0s_c, hB0s_c] at h
                simpa [hcase2] using h
              have ht1 : 2 * S.A0.card * (S.B.image S.pi).card ≤
                  (d - 2) * 2 ^ d + 8 * (d - 2) := by
                calc 2 * S.A0.card * (S.B.image S.pi).card
                    ≤ 2 * S.A0.card * (2 * ((S.B.image S.pi).image S.tau).card) :=
                      Nat.mul_le_mul_left _ hpi_le_2Z
                  _ = 4 * (S.A0.card * ((S.B.image S.pi).image S.tau).card) := by ring
                  _ ≤ 4 * ((d - 2) * 2 ^ (d - 2) + 2 * (d - 2)) := Nat.mul_le_mul_left _ hih0
                  _ = (d - 2) * (4 * 2 ^ (d - 2)) + 8 * (d - 2) := by ring
                  _ = (d - 2) * 2 ^ d + 8 * (d - 2) := by rw [hpow4]
              have h6d : 6 * d - 16 ≤ 2 ^ d := by
                have h2d := two_pow_sub_one_ge_two_mul_sub_four hd_ge3
                have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
                  calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
                    _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
                -- Actually `6*d - 16 ≤ 2^d` directly by simple induction / `d = 3, 4`
                have hge : 2 * (2 * d - 4) ≤ 2 ^ d := by omega
                by_cases hd5 : d < 5
                · interval_cases d <;> norm_num
                · have h3 : 3 * (2 * d - 4) ≤ 2 ^ d := by
                    have hind : ∀ m, 5 ≤ m → 6 * m ≤ 2 ^ m := by
                      intro m hm; induction m with
                      | zero => omega
                      | succ r ihr =>
                        by_cases hr : r < 5
                        · interval_cases r <;> omega
                        · have := ihr (by omega); rw [pow_succ]; omega
                    have := hind d (by omega); omega
                  omega
              have hsum_d : (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = d * 2 ^ d := by
                calc (d - 2) * 2 ^ d + 2 ^ d + 2 ^ d = (d - 2 + 1 + 1) * 2 ^ d := by ring
                  _ = d * 2 ^ d := by rw [show d - 2 + 1 + 1 = d by omega]
              omega
        · -- Case 3: `dim U₀ = d - 1`
          have hd0_eq : d0 = d - 1 := by omega
          have hdimU0 : Module.finrank ℝ S.U0 = Module.finrank ℝ E - 1 := by
            dsimp only [d0] at hd0_eq; omega
          have hB0_empty : S.B0 = ∅ := S.B0_eq_empty_of_dim_U0_eq hdimU0
          have hB0_c0 : S.B0.card = 0 := by rw [hB0_empty, Finset.card_empty]
          have hZ_eq : (S.B.image S.pi).image S.tau = S.B.image S.pi :=
            S.image_tau_pi_eq_image_pi hdimU0
          have hpi_ge_d : d ≤ (S.B.image S.pi).card := by
            rw [← hZ_eq]; omega
          have hA0_ge_d : d ≤ S.A0.card := by omega
          have hB_pi_decomp : S.B.card = (S.B.image S.pi).card + (S.B1.image S.pi).card := by
            have hB0pi : (S.B0.image S.pi).card = 0 := by rw [hB0_empty, Finset.image_empty, Finset.card_empty]
            have hpi_sum : (S.B.image S.pi).card = S.Bstar.card + (S.B1.image S.pi).card := by
              rw [hpi_fib.2.2.2.2.2.2,
                  Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpi_fib.2.2.2.1, hpi_fib.2.2.2.2.2.1⟩),
                  Finset.card_union_of_disjoint hpi_fib.2.2.2.2.1, S.card_Bstar_image_pi, hB0pi, add_zero]
            have h2B := S.card_B_eq_two_pi_sub_Bstar
            omega
          let W1 : Submodule ℝ E := Submodule.span ℝ (S.B1 : Set E)
          let k : ℕ := Module.finrank ℝ W1
          have hk_ge1 : 1 ≤ k := by
            have hle : Submodule.span ℝ ({S.bd} : Set E) ≤ W1 :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (Finset.mem_coe.mpr S.bd_mem_B1)))
            simpa [k, finrank_span_singleton S.hbd_ne] using Submodule.finrank_mono hle
          have hk_le_d : k ≤ d := hdim ▸ Submodule.finrank_le W1
          have hB1_const := S.card_const_pair_bounds (X := S.A1) (Y := S.B1) S.A1_sub_A
            (fun b hb => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1)
            (fun b hb a1' ha1' a2' ha2' => by
              have h := (Finset.mem_filter.mp hb).2; rw [h a1' ha1', h a2' ha2'])
          have hdimA1_add_k : affineDim S.A1 + k ≤ d := hdim ▸ hB1_const.2.2
          have hA1_le_pow_k : S.A1.card ≤ 2 ^ (d - k) :=
            hB1_const.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hB1_le_pow_k : S.B1.card ≤ 2 ^ k := hB1_const.2.1
          have hBstar_ge : d - k ≤ S.Bstar.card := by
            have := S.card_Bstar_ge_of_B0_empty hB0_empty
            rwa [hdim] at this
          have hid3 : S.A.card * S.B.card + (S.A0.card - S.A1.card) * S.Bstar.card =
              2 * S.A0.card * (S.B.image S.pi).card + S.A1.card * S.B1.card := by
            rw [hpart, hB0_c0, zero_add] at hid; exact hid
          by_cases h3a : (S.B.image S.pi).card = d
          · -- Case 3(a): `|π(B)| = d = d0 + 1` → `|A₀| = 2^(d-1)`, `|B| ≤ d + k`
            have hA0_pow : S.A0.card = 2 ^ (d - 1) := by
              have := S.card_A0_eq_two_pow_of_basis (by rw [hZ_eq, h3a]; dsimp only [d0] at hd0_eq; omega)
              rwa [show Module.finrank ℝ S.U0 = d - 1 from hd0_eq] at this
            -- Show `(S.B1.image S.pi).card ≤ k`: `((S.B1.image S.pi).erase 0)` is a subset of the
            -- basis `(S.B.image S.pi).erase 0` of `S.U`, lies in `W1`, and is linearly independent from `S.bd`!
            have hpiB1_le_k : (S.B1.image S.pi).card ≤ k := by
              have hcard_B0s : S.B0s.card = Module.finrank ℝ ↥S.U0 + 1 := by
                rw [hB0s_c, hZ_eq, h3a]; dsimp only [d0] at hd0_eq; omega
              obtain ⟨hli0, _⟩ := basis_of_spanning_card_eq_add_one h0B0s hB0s_sp hcard_B0s
              have h0_piB1 : (0 : E) ∈ S.B1.image S.pi :=
                Finset.mem_image.mpr ⟨0, S.zero_mem_B1, map_zero _⟩
              let T := (S.B1.image S.pi).erase 0
              have hT_sub : T ⊆ (S.B.image S.pi).erase 0 :=
                Finset.erase_subset_erase 0 (Finset.image_subset_image fun b hb =>
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1)
              have hU0_eq_U : S.U0 = S.U :=
                Submodule.eq_of_le_of_finrank_eq S.U0_le_U (by have := S.finrank_U; omega)
              have hT_mem_U0 : ∀ x ∈ T, x ∈ S.U0 := fun x hx => by
                obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
                rw [hU0_eq_U]; exact Submodule.starProjection_apply_mem S.U b
              -- Linear independence of `T` in `E`
              let emb : ↥(T : Set E) → ↥((S.B0s.erase 0 : Finset ↥S.U0) : Set ↥S.U0) := fun x =>
                ⟨⟨x.1, hT_mem_U0 x.1 (Finset.mem_coe.mp x.2)⟩, by
                  rw [Finset.mem_coe, Finset.mem_erase]
                  refine ⟨fun h0 => (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1 (congrArg Subtype.val h0), ?_⟩
                  have hxZ : x.1 ∈ (S.B.image S.pi).image S.tau := by
                    rw [hZ_eq]; exact Finset.mem_of_mem_erase (hT_sub (Finset.mem_coe.mp x.2))
                  exact Finset.mem_image.mpr ⟨⟨x.1, hxZ⟩, Finset.mem_attach _ _, rfl⟩⟩
              have hemb_inj : Function.Injective emb := fun x y hxy =>
                Subtype.ext (congrArg (fun p : ↥((S.B0s.erase 0 : Finset ↥S.U0) : Set ↥S.U0) => p.1.1) hxy)
              have hT_li : LinearIndependent ℝ ((↑) : ↥(T : Set E) → E) :=
                (hli0.comp emb hemb_inj).map' S.U0.subtype (Submodule.ker_subtype S.U0)
              have hT_span_le : Submodule.span ℝ (T : Set E) ≤ W1 := by
                rw [Submodule.span_le]; intro x hx
                obtain ⟨b, hb1, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))
                exact S.pi_mem_span_B1 hb1
              have hT_span_U : Submodule.span ℝ (T : Set E) ≤ S.U := by
                rw [Submodule.span_le]; intro x hx
                exact S.U0_le_U (hT_mem_U0 x (Finset.mem_coe.mp hx))
              have hbd_not : S.bd ∉ Submodule.span ℝ (T : Set E) := fun h => by
                have hU : S.bd ∈ S.U := hT_span_U h
                have hip : ⟪S.bd, S.bd⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hU
                exact S.hbd_ne (inner_self_eq_zero.mp hip)
              have hlt : Submodule.span ℝ (T : Set E) < W1 :=
                lt_of_le_of_ne hT_span_le fun heq =>
                  hbd_not (heq ▸ Submodule.subset_span (Finset.mem_coe.mpr S.bd_mem_B1))
              have hdimT : Module.finrank ℝ (Submodule.span ℝ (T : Set E)) = T.card := by
                have h := finrank_span_eq_card hT_li
                rw [Subtype.range_coe_subtype] at h
                simpa using h
              have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
              have hT_card : T.card = (S.B1.image S.pi).card - 1 := Finset.card_erase_of_mem h0_piB1
              have hpos : 1 ≤ (S.B1.image S.pi).card := Finset.card_pos.mpr ⟨0, h0_piB1⟩
              dsimp only [k]; omega
            have hB_le_dk : S.B.card ≤ d + k := by omega
            have hk_ge2 : 2 ≤ k := by omega
            have hA_le : S.A.card ≤ 2 ^ (d - 1) + 2 ^ (d - k) := by omega
            calc S.A.card * S.B.card
                ≤ (2 ^ (d - 1) + 2 ^ (d - k)) * (d + k) := Nat.mul_le_mul hA_le hB_le_dk
              _ = (d + k) * (2 ^ (d - 1) + 2 ^ (d - k)) := by ring
              _ ≤ d * 2 ^ d + 2 * d := kt_in2 d k hk_ge2 hk_le_d
          · by_cases h3b : S.A0.card = d
            · -- Case 3(b): `|A₀| = d`, `|π(B)| ≥ d + 1`
              by_cases hd4 : 4 ≤ d
              · have hA_le : S.A.card ≤ 2 * d := by omega
                have hB_le : S.B.card ≤ 2 * d := hBm_le_Am.trans hA_le
                calc S.A.card * S.B.card ≤ (2 * d) * (2 * d) := Nat.mul_le_mul hA_le hB_le
                  _ = 4 * d ^ 2 := by ring
                  _ ≤ d * 2 ^ d + 2 * d := four_sq_le_kt hd4
              · -- `d = 3`: target `|A| * |B| ≤ 30`
                have hd3_eq : d = 3 := by omega
                by_cases hA1_le2 : S.A1.card ≤ 2
                · have hA_le5 : S.A.card ≤ 5 := by omega
                  have hB_le5 : S.B.card ≤ 5 := hBm_le_Am.trans hA_le5
                  have : S.A.card * S.B.card ≤ 5 * 5 := Nat.mul_le_mul hA_le5 hB_le5
                  rw [hd3_eq]; norm_num; omega
                · have hA1_eq3 : S.A1.card = 3 := by have := S.hA0_ge_A1; omega
                  have hdimA0 : affineDim S.A0 = 2 := by
                    rw [affineDim_eq_finrank_span_of_zero_mem S.h0A0]
                    change Module.finrank ℝ S.U0 = 2; dsimp only [d0] at hd0_eq; omega
                  have hdimA1_ge2 : 2 ≤ affineDim S.A1 :=
                    hdimA0 ▸ S.hA0_dim_of_eq (by omega)
                  have hk_eq1 : k = 1 := by omega
                  have hB1_le2 : S.B1.card ≤ 2 := by
                    calc S.B1.card ≤ 2 ^ k := hB1_le_pow_k
                      _ = 2 := by rw [hk_eq1]; norm_num
                  have hpiB1_le1 : (S.B1.image S.pi).card ≤ 1 := by
                    have := hpi_fib.2.2.1; omega
                  have hkw2 : S.A0.card * (S.B.image S.pi).card ≤ 12 := by
                    have h := binaryScalarProduct_le 2 (by dsimp only [d0] at hd0_eq; omega)
                      S.A0s S.B0s hA0s_sp hB0s_sp hbin0
                    rw [hA0s_c, hB0s_c, hZ_eq] at h; simpa using h
                  have hpi_le4 : (S.B.image S.pi).card ≤ 4 := by
                    rw [h3b, hd3_eq] at hkw2; omega
                  have hB_le5 : S.B.card ≤ 5 := by omega
                  have hA_le6 : S.A.card ≤ 6 := by omega
                  rw [hd3_eq]
                  calc S.A.card * S.B.card ≤ 6 * 5 := Nat.mul_le_mul hA_le6 hB_le5
                    _ ≤ 3 * 2 ^ 3 + 2 * 3 := by norm_num
            · -- Case 3(c): `|A₀| ≥ d + 1` and `|π(B)| ≥ d + 1` → apply IH in `U₀`
              have hA0_ge_d1 : d + 1 ≤ S.A0.card := by omega
              have hpi_ge_d1 : d + 1 ≤ (S.B.image S.pi).card := by omega
              have hih0 : S.A0.card * (S.B.image S.pi).card ≤ (d - 1) * 2 ^ (d - 1) + 2 * (d - 1) := by
                have h := ih d0 (by omega) rfl S.A0s S.B0s hA0s_sp hB0s_sp hbin0
                  (by rw [hA0s_c]; omega) (by rw [hB0s_c, hZ_eq]; omega)
                rw [hA0s_c, hB0s_c, hZ_eq] at h
                simpa [hd0_eq] using h
              have hpow2 : 2 * 2 ^ (d - 1) = 2 ^ d := by
                calc 2 * 2 ^ (d - 1) = 2 ^ ((d - 1) + 1) := by rw [pow_succ]; ring
                  _ = 2 ^ d := by rw [show (d - 1) + 1 = d by omega]
              have h2A0pi : 2 * S.A0.card * (S.B.image S.pi).card ≤ (d - 1) * 2 ^ d + 4 * d - 4 := by
                have h1 : 2 * S.A0.card * (S.B.image S.pi).card ≤
                    2 * ((d - 1) * 2 ^ (d - 1) + 2 * (d - 1)) := by
                  calc 2 * S.A0.card * (S.B.image S.pi).card
                      = 2 * (S.A0.card * (S.B.image S.pi).card) := by ring
                    _ ≤ 2 * ((d - 1) * 2 ^ (d - 1) + 2 * (d - 1)) := Nat.mul_le_mul_left _ hih0
                have h2 : 2 * ((d - 1) * 2 ^ (d - 1) + 2 * (d - 1)) = (d - 1) * 2 ^ d + 4 * (d - 1) := by
                  calc 2 * ((d - 1) * 2 ^ (d - 1) + 2 * (d - 1))
                      = (d - 1) * (2 * 2 ^ (d - 1)) + 4 * (d - 1) := by ring
                    _ = (d - 1) * 2 ^ d + 4 * (d - 1) := by rw [hpow2]
                omega
              have htarget : S.A1.card * S.B1.card + 2 * d - 4 ≤
                  2 ^ d + (S.A0.card - S.A1.card) * S.Bstar.card →
                  S.A.card * S.B.card ≤ d * 2 ^ d + 2 * d := fun h => by
                have hsum_d : (d - 1) * 2 ^ d + 2 ^ d = d * 2 ^ d := by
                  calc (d - 1) * 2 ^ d + 2 ^ d = (d - 1 + 1) * 2 ^ d := by ring
                    _ = d * 2 ^ d := by rw [show d - 1 + 1 = d by omega]
                omega
              by_cases hdimA1_eq : affineDim S.A1 = d - 1
              · -- Subcase 3(c)(A): `affineDim A₁ = d - 1` → `k = 1`, `|B₁| ≤ 2`, `|A₀| ≤ 2^(d-1) - d + 2`
                have hk_eq1 : k = 1 := by omega
                have hB1_le2 : S.B1.card ≤ 2 := by
                  calc S.B1.card ≤ 2 ^ k := hB1_le_pow_k
                    _ = 2 := by rw [hk_eq1]; norm_num
                have hA0_lt : S.A0.card * (d + 1) < (2 ^ (d - 1) - d + 3) * (d + 1) := by
                  have h1 : S.A0.card * (d + 1) ≤ S.A0.card * (S.B.image S.pi).card :=
                    Nat.mul_le_mul_left _ hpi_ge_d1
                  have h2 : (d - 1) * 2 ^ (d - 1) + 2 * (d - 1) = (d - 1) * (2 ^ (d - 1) + 2) := by ring
                  exact lt_of_le_of_lt (h1.trans (h2 ▸ hih0)) (kt_case_a_bound hd_ge3)
                have hA0_le : S.A0.card ≤ 2 ^ (d - 1) - d + 2 := by
                  have hlt := lt_of_mul_lt_mul_right hA0_lt (Nat.zero_le (d + 1))
                  omega
                have hA1_le : S.A1.card ≤ 2 ^ (d - 1) - d + 2 := S.hA0_ge_A1.trans hA0_le
                have hpow_ge : d ≤ 2 ^ (d - 1) := by
                  have := two_pow_sub_one_ge_two_mul_sub_four hd_ge3; omega
                refine htarget ?_
                have hprod : S.A1.card * S.B1.card ≤ 2 * (2 ^ (d - 1) - d + 2) :=
                  (Nat.mul_le_mul hA1_le hB1_le2).trans (by ring_nf; rfl)
                omega
              · -- Subcase 3(c)(B): `affineDim A₁ < d - 1` → `|A₁| < |A₀|` by `hA0_dim_of_eq`!
                have hdimA1_lt : affineDim S.A1 < d - 1 := by omega
                have hA1_lt_A0 : S.A1.card < S.A0.card := by
                  have hle := S.hA0_ge_A1
                  by_contra hnot
                  have heq : S.A0.card = S.A1.card := by omega
                  have hdimA0 : affineDim S.A0 = d - 1 := by
                    rw [affineDim_eq_finrank_span_of_zero_mem S.h0A0]
                    change Module.finrank ℝ S.U0 = d - 1; dsimp only [d0] at hd0_eq; omega
                  have := S.hA0_dim_of_eq heq; omega
                by_cases hk1 : k = 1
                · -- `k = 1`: `|A₁| ≤ 2^(d-2)`, `|B₁| ≤ 2` → `|A₁||B₁| ≤ 2^(d-1)`
                  have hA1_le : S.A1.card ≤ 2 ^ (d - 2) :=
                    hB1_const.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
                  have hB1_le2 : S.B1.card ≤ 2 := by
                    calc S.B1.card ≤ 2 ^ k := hB1_le_pow_k
                      _ = 2 := by rw [hk1]; norm_num
                  have hpow_d2 : 2 ^ (d - 2) * 2 = 2 ^ (d - 1) := by
                    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
                  have hprod : S.A1.card * S.B1.card ≤ 2 ^ (d - 1) :=
                    (Nat.mul_le_mul hA1_le hB1_le2).trans_eq hpow_d2
                  have h2d := two_pow_sub_one_ge_two_mul_sub_four hd_ge3
                  refine htarget ?_; omega
                · by_cases hk2 : k = 2
                  · -- `k = 2`: either `(|A₀|-|A₁|)*|B_*| ≥ 2d-4` or `|A₀|-|A₁|=1, |B_*|≤2d-5`
                    by_cases hbig : 2 * d - 4 ≤ (S.A0.card - S.A1.card) * S.Bstar.card
                    · exact htarget (by omega)
                    · have hdiff1 : S.A0.card - S.A1.card = 1 := by
                        by_contra hne
                        have hge2 : 2 ≤ S.A0.card - S.A1.card := by omega
                        have hge : 2 * (d - 2) ≤ (S.A0.card - S.A1.card) * S.Bstar.card :=
                          Nat.mul_le_mul hge2 (by omega)
                        omega
                      have hBstar_le : S.Bstar.card ≤ 2 * d - 5 := by
                        rw [hdiff1, one_mul] at hbig; omega
                      have hB1_le4 : S.B1.card ≤ 4 := by
                        calc S.B1.card ≤ 2 ^ k := hB1_le_pow_k
                          _ = 4 := by rw [hk2]; norm_num
                      have hB_le : S.B.card ≤ 2 * d - 1 := by
                        have hB_sum : S.B.card = S.Bstar.card + (S.B \ S.Bstar).card := by
                          have hsub : S.Bstar ⊆ S.B := Finset.filter_subset _ _
                          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
                        rw [hpart, hB0_c0, zero_add] at hB_sum; omega
                      have hA1_le : S.A1.card ≤ 2 ^ (d - 2) := by rwa [hk2] at hA1_le_pow_k
                      have hA_le : S.A.card ≤ 2 ^ (d - 1) + 1 := by
                        have hpow_d2 : 2 * 2 ^ (d - 2) = 2 ^ (d - 1) := by
                          rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
                        omega
                      calc S.A.card * S.B.card
                          ≤ (2 ^ (d - 1) + 1) * (2 * d - 1) := Nat.mul_le_mul hA_le hB_le
                        _ ≤ d * 2 ^ d + 2 * d := by
                            have h1 : (2 ^ (d - 1) + 1) * (2 * d - 1) + 2 ^ (d - 1) + 1 =
                                d * (2 * 2 ^ (d - 1)) + 2 * d := by
                              zify [show 1 ≤ 2 * d by omega]; ring
                            rw [hpow2] at h1; omega
                  · by_cases hkd : k = d
                    · -- `k = d`: `|A₁| = 1`, split `|B₁| ≤ 2^d - 2d + 4` vs `|B₁| ≥ 2^d - 2d + 5`
                      have hA1_le1 : S.A1.card ≤ 1 := by
                        have := hA1_le_pow_k; rw [hkd, Nat.sub_self, pow_zero] at this; exact this
                      by_cases hB1_small : S.B1.card + 2 * d - 4 ≤ 2 ^ d
                      · refine htarget ?_
                        have : S.A1.card * S.B1.card ≤ S.B1.card := by simpa using Nat.mul_le_mul_right S.B1.card hA1_le1
                        omega
                      · exfalso
                        have h2d_le : 2 * d ≤ 2 ^ d := by
                          by_cases hd3' : d = 3
                          · subst hd3'; norm_num
                          · have := two_pow_sub_one_ge_two_mul_sub_four hd_ge3; omega
                        have hB1_ge : 2 ^ d - 2 * d + 5 ≤ S.B1.card := by omega
                        have hB1_le_B : S.B1.card ≤ S.B.card :=
                          Finset.card_le_card fun b hb => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
                        have hsq : (2 ^ d - 2 * d + 5) ^ 2 ≤ S.A.card * S.B.card := by
                          calc (2 ^ d - 2 * d + 5) ^ 2
                              = (2 ^ d - 2 * d + 5) * (2 ^ d - 2 * d + 5) := sq _
                            _ ≤ S.A.card * S.B.card :=
                                Nat.mul_le_mul (hB1_ge.trans (hB1_le_B.trans hBm_le_Am)) (hB1_ge.trans hB1_le_B)
                        have hkw_all : S.A.card * S.B.card ≤ (d + 1) * 2 ^ d := by
                          rw [hSA, hSB]; exact binaryScalarProduct_le d hdim Am Bm hAm_sp hBm_sp hbin_m
                        have hlt := kt_case_kd_bound hd_ge3
                        omega
                    · exact stability_case3c_mid_k S d hdim hdimU0 hB0_empty hBm_le_Am hA_sum
                        (by omega) (by dsimp only [k, W1] at hk_ge1 hk1 hk2; omega)
                        (by dsimp only [k, W1] at hk_le_d hkd; omega) hA1_lt_A0 hdimA1_lt htarget
end EqualSumsRandomSets
