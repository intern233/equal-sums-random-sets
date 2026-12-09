import EqualSumsRandomSets.CompleteBinConfigs

/-!
# Conditional Moment Bound Given Fixed Bin Counts

Combines `cond_rankEq_prob_le` with greedy pivot extraction, subadditivity, and
conditional Jensen over point locations to prove `cond_moment_bound` (`04_条件概率修补.pdf` §2).
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

section CondMoment

variable {k r : ℕ} [NeZero r] (S : FlagSystem k r) (h D : ℝ)

/-- Compatible `(W, pb)` of length `s`:
`W ∈ validChainsFinset S s`, `pb : Fin s → ℕ` weakly increasing in `allBins S h D`,
and `W (i + 1) ≤ S.V (binStage (pb i)).succ` for all `i`. -/
def isCompatibleChainBins (s : ℕ) (W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ))
    (pb : Fin s → ℕ) : Prop :=
  W ∈ validChainsFinset S s ∧
  (∀ i : Fin s, pb i ∈ allBins S h D) ∧
  Monotone pb ∧
  (∀ i : Fin s, W i.succ ≤ S.V (binStage S h D (pb i)).succ)

/-- Index of the active subspace `W_i` at a non-pivot bin `q`: `i = #{ℓ : pb ℓ < q}`. -/
def activeSubspaceIdx {s : ℕ} (pb : Fin s → ℕ) (q : ℕ) : Fin (s + 1) :=
  ⟨(Finset.univ.filter (fun i : Fin s => pb i < q)).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

/-- Set of distinct pivot bins appearing in `pb`. -/
def pivotBinSet {s : ℕ} (pb : Fin s → ℕ) : Finset ℕ :=
  Finset.univ.image pb

/-- Finite set of all compatible `(W, pb)` of length `s`. -/
noncomputable def compatiblePairs (s : ℕ) :
    Finset ((Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)) :=
  ((validChainsFinset S s) ×ˢ (Fintype.piFinset (fun _ : Fin s => allBins S h D))).filter
    (fun p => Monotone p.2 ∧ ∀ i : Fin s, p.1 i.succ ≤ S.V (binStage S h D (p.2 i)).succ)

lemma mem_compatiblePairs_iff {s : ℕ} {W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ)}
    {pb : Fin s → ℕ} :
    (W, pb) ∈ compatiblePairs S h D s ↔ isCompatibleChainBins S h D s W pb := by
  unfold compatiblePairs isCompatibleChainBins
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  tauto


/-- Extracted length, subspace chain, and pivot ranks of `(θ, θ')`. -/
noncomputable def extLen {k N : ℕ} (θ θ' : Fin N → (Fin k → Bool)) : ℕ :=
  (greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.1.length

noncomputable def extChain {k N : ℕ} (θ θ' : Fin N → (Fin k → Bool)) :
    Fin (extLen θ θ' + 1) → Submodule ℚ (Fin k → ℚ) :=
  fun i => (greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.2[i.1]'(by
    have := greedyExtractAux_length (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))
    have hi := i.2; unfold extLen at hi; omega)

noncomputable def extPiv {k N : ℕ} (θ θ' : Fin N → (Fin k → Bool)) :
    Fin (extLen θ θ') → Fin N :=
  fun i => (greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.1[i.1]

/-- Strictly increasing rank tuples matching prescribed pivot bins `pb`. -/
noncomputable def validTaus {k r : ℕ} (S : FlagSystem k r) (h D : ℝ) (hc : BinCounts S h D)
    (s : ℕ) (pb : Fin s → ℕ) : Finset (Fin s → Fin (totalCount S h D hc)) :=
  Finset.univ.filter (fun τ => StrictMono τ ∧ ∀ i : Fin s, rankBin S h D hc (τ i) = pb i)

/-- Block predicate: `θ'` has nonzero weight and extracted `(s, W, τ)`. -/
def inBlock {k r : ℕ} [NeZero r] (S : FlagSystem k r) (h D : ℝ) (hc : BinCounts S h D)
    (s : ℕ) (W : Fin (s + 1) → Submodule ℚ (Fin k → ℚ))
    (τ : Fin s → Fin (totalCount S h D hc))
    (θ θ' : Fin (totalCount S h D hc) → (Fin k → Bool)) : Prop :=
  rankWordWeight S h D hc θ' ≠ 0 ∧
  ∃ (hs : extLen θ θ' = s),
    (∀ i : Fin (s + 1), extChain θ θ' (Fin.cast (by omega) i) = W i) ∧
    (∀ i : Fin s, extPiv θ θ' (Fin.cast hs.symm i) = τ i)

set_option maxHeartbeats 800000 in
/-- Conditional expectation of `sumMoment` given fixed good bin counts `hc`,
bounded by a sum over all compatible `(W, pb)` of length `s ≤ d := finrank V_r - 1`. -/
theorem cond_moment_bound (hk : 0 < k) (hD : 1 < D) (hh : 0 < h)
    (hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {hc : BinCounts S h D}
    (hgood : ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * hc q ≤ (logBin D q.1).card) :
    let d := Module.finrank ℚ (S.V (Fin.last r)) - 1
    (∑ B : BinConfig S h D hc,
      (configOdds S h D B / countsNorm S h D hc) *
        sumMoment S (elemStage S h D) (configUnion S h D B) ε) ≤
      (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
      ∑ s ∈ Finset.range (d + 1),
        ∑ p ∈ compatiblePairs S h D s,
          (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
          (∏ q ∈ pivotBinSet p.2,
            Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0)) *
          (∏ q ∈ allBins S h D \ pivotBinSet p.2,
            (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
              (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0)) := by
  intro d
  set N := totalCount S h D hc
  have hlo : ∀ q ∈ allBins S h D, 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := by
    intro q hq
    rcases mem_allBins_iff.mp hq with ⟨j, hj⟩
    have hq_spec := (mem_stageBins_iff hD (le_of_lt hh)).mp hj
    have hc_le : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
    have hpow_le : D ^ (S.c (Fin.last r) + h) ≤ D ^ (S.c j.succ + h) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) (by linarith)
    exact le_trans hD_big (le_trans hpow_le hq_spec.1)
  have h2 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 2 ≤ a :=
    fun q hq => (logBin_bounds (hlo q hq)).2.1
  have hnorm_pos := countsNorm_pos S h D h2 (hc := hc) (fun q => by have := hgood q; omega)
  have hprob_nn : ∀ B : BinConfig S h D hc, 0 ≤ configOdds S h D B / countsNorm S h D hc :=
    fun B => div_nonneg (configOdds_nonneg S h D h2 B) (le_of_lt hnorm_pos)
  have hprob_sum : ∑ B : BinConfig S h D hc, configOdds S h D B / countsNorm S h D hc = 1 := by
    rw [← Finset.sum_div, sum_configOdds_eq_countsNorm, div_self (ne_of_gt hnorm_pos)]
  simp_rw [sumMoment_configUnion_eq S h D hD _ ε]

  have hext_valid : ∀ (θ θ' : Fin N → (Fin k → Bool)),
      rankWordWeight S h D hc θ ≠ 0 → rankWordWeight S h D hc θ' ≠ 0 →
      extLen θ θ' ≤ d ∧
      isCompatibleChainBins S h D (extLen θ θ') (extChain θ θ')
        (fun i => rankBin S h D hc (extPiv θ θ' i)) ∧
      StrictMono (extPiv θ θ') ∧
      LinearIndependent ℚ (fun i : Fin (extLen θ θ') =>
        (Submodule.Quotient.mk (boolToRat (θ' (extPiv θ θ' i)) - boolToRat (θ (extPiv θ θ' i))) :
          (Fin k → ℚ) ⧸ diagSubspace k)) ∧
      (∀ t : Fin N, rankBin S h D hc t ∉ pivotBinSet (fun i => rankBin S h D hc (extPiv θ θ' i)) →
        boolToRat (θ' t) - boolToRat (θ t) ∈
          extChain θ θ' (activeSubspaceIdx (fun i => rankBin S h D hc (extPiv θ θ' i))
            (rankBin S h D hc t))) := by
    intro θ θ' hwθ hwθ'
    have hlen := greedyExtractAux_length (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))
    have hspec := greedyExtractAux_spec (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))
    obtain ⟨hhead, _, hpair, hstep, hnonpiv⟩ := hspec
    have hW0 : extChain θ θ' 0 = diagSubspace k := by
      have hne : (greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.2 ≠ [] := by intro h0; simp [h0] at hlen
      have := List.head?_eq_some_head hne
      rw [hhead] at this
      have hEq := Option.some.inj this
      simpa [extChain, List.head_eq_getElem] using hEq.symm
    have hstep' : ∀ i : Fin (extLen θ θ'),
        boolToRat (θ' (extPiv θ θ' i)) - boolToRat (θ (extPiv θ θ' i)) ∉ extChain θ θ' i.castSucc ∧
        extChain θ θ' i.succ = extChain θ θ' i.castSucc ⊔
          Submodule.span ℚ {boolToRat (θ' (extPiv θ θ' i)) - boolToRat (θ (extPiv θ θ' i))} :=
      fun i => hstep i.1 i.2
    have hstrict : StrictMono (extPiv θ θ') := by
      intro i j hij
      exact List.pairwise_iff_getElem.mp hpair i.1 j.1 i.2 j.2 hij
    have hsupp_t : ∀ t : Fin N,
        boolToRat (θ' t) - boolToRat (θ t) ∈
          S.V (binStage S h D (rankBin S h D hc t)).succ := by
      intro t
      have h1 : S.μ (binStage S h D (rankBin S h D hc t)) (θ t) ≠ 0 := by
        intro h0; apply hwθ; exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      have h2' : S.μ (binStage S h D (rankBin S h D hc t)) (θ' t) ≠ 0 := by
        intro h0; apply hwθ'; exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      exact Submodule.sub_mem _ (S.hμ_supp _ _ h2') (S.hμ_supp _ _ h1)
    have hpb_mono : Monotone (fun i => rankBin S h D hc (extPiv θ θ' i)) :=
      (rankBin_mono S h D hc).comp hstrict.monotone
    have hV_mono := flag_V_monotone S
    have hstage_le : ∀ i : Fin (extLen θ θ'),
        extChain θ θ' i.succ ≤
          S.V (binStage S h D (rankBin S h D hc (extPiv θ θ' i))).succ := by
      have aux : ∀ m : ℕ, (hm : m < extLen θ θ') →
          extChain θ θ' (⟨m, hm⟩ : Fin (extLen θ θ')).succ ≤
            S.V (binStage S h D (rankBin S h D hc (extPiv θ θ' ⟨m, hm⟩))).succ := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [(hstep' ⟨0, hm⟩).2]
          have h0 : (⟨0, hm⟩ : Fin (extLen θ θ')).castSucc = 0 := rfl
          rw [h0, hW0]
          refine sup_le ?_ ?_
          · rw [← S.hV0]; exact hV_mono (Fin.zero_le _)
          · rw [Submodule.span_singleton_le_iff_mem]; exact hsupp_t (extPiv θ θ' ⟨0, hm⟩)
        | succ m ih =>
          intro hm
          rw [(hstep' ⟨m + 1, hm⟩).2]
          refine sup_le ?_ ?_
          · have hm' : m < extLen θ θ' := by omega
            have hcast : (⟨m + 1, hm⟩ : Fin (extLen θ θ')).castSucc =
                (⟨m, hm'⟩ : Fin (extLen θ θ')).succ := by ext; rfl
            rw [hcast]
            refine le_trans (ih hm') (hV_mono ?_)
            have hqle := hpb_mono (show (⟨m, hm'⟩ : Fin (extLen θ θ')) ≤ ⟨m + 1, hm⟩ by
              show m ≤ m + 1; omega)
            have hstle := binStage_mono hD hh (rankBin_mem_allBins S h D hc _)
              (rankBin_mem_allBins S h D hc _) hqle
            exact Nat.succ_le_succ hstle
          · rw [Submodule.span_singleton_le_iff_mem]; exact hsupp_t (extPiv θ θ' ⟨m + 1, hm⟩)
      intro i; exact aux i.1 i.2
    have htop : extChain θ θ' (Fin.last (extLen θ θ')) ≤ S.V (Fin.last r) := by
      by_cases hs : extLen θ θ' = 0
      · have hEq : Fin.last (extLen θ θ') = 0 := by ext; simp [hs]
        rw [hEq, hW0, ← S.hV0]; exact hV_mono (Fin.zero_le _)
      · have hlt : extLen θ θ' - 1 < extLen θ θ' := by omega
        have hEq : Fin.last (extLen θ θ') = (⟨extLen θ θ' - 1, hlt⟩ : Fin (extLen θ θ')).succ := by
          ext; simp; omega
        rw [hEq]
        exact le_trans (hstage_le ⟨extLen θ θ' - 1, hlt⟩) (hV_mono (Fin.le_last _))
    have hchain_mem : extChain θ θ' ∈ validChainsFinset S (extLen θ θ') := by
      rw [mem_validChainsFinset_iff]
      refine ⟨hW0, htop, fun i => ⟨boolToRat (θ' (extPiv θ θ' i)) - boolToRat (θ (extPiv θ θ' i)),
        mem_diffVectors _ _, (hstep' i).1, (hstep' i).2⟩⟩
    let C : DiffChain S (extLen θ θ') :=
      ⟨extChain θ θ', hW0, htop, fun i => ⟨_, mem_diffVectors _ _, (hstep' i).1, (hstep' i).2⟩⟩
    have hlen_le : extLen θ θ' ≤ d := C.len_le hk
    have hindep := linearIndependent_quotient_of_chain hW0 hstep'
    have hcompat : isCompatibleChainBins S h D (extLen θ θ') (extChain θ θ')
        (fun i => rankBin S h D hc (extPiv θ θ' i)) :=
      ⟨hchain_mem, fun i => rankBin_mem_allBins S h D hc _, hpb_mono, hstage_le⟩
    refine ⟨hlen_le, hcompat, hstrict, hindep, ?_⟩
    intro t ht_not
    have hnot_piv : ∀ i : Fin (extLen θ θ'), extPiv θ θ' i ≠ t := by
      intro i hi; apply ht_not
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi]⟩
    have hidx_eq : ((greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.1.filter (fun τ => decide (τ < t))).length =
        (activeSubspaceIdx (fun i => rankBin S h D hc (extPiv θ θ' i)) (rankBin S h D hc t)).1 := by
      unfold activeSubspaceIdx; simp only
      have hgen : ∀ (l : List (Fin N)) (p : Fin N → Bool),
          (l.filter p).length = ((List.finRange l.length).filter (fun i => p l[i.1])).length := by
        intro l p
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, List.finRange_succ, List.filter_cons, List.filter_map]
          cases hpa : p a
          · simp [Function.comp_def, hpa, ih]
          · simp [Function.comp_def, hpa, ih]
      rw [hgen, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
      · intro i hi
        rw [List.mem_toFinset, List.mem_filter] at hi
        have hlt : extPiv θ θ' i < t := of_decide_eq_true hi.2
        have hle := rankBin_mono S h D hc (le_of_lt hlt)
        have hne : rankBin S h D hc (extPiv θ θ' i) ≠ rankBin S h D hc t := by
          intro hEq; apply ht_not; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle hne⟩
      · intro _ _ _ _ hEq; exact hEq
      · intro i hi
        have hlt_bin : rankBin S h D hc (extPiv θ θ' i) < rankBin S h D hc t :=
          (Finset.mem_filter.mp hi).2
        have hlt_rank : extPiv θ θ' i < t := by
          by_contra hge; push Not at hge
          have := rankBin_mono S h D hc hge; omega
        exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt_rank⟩), rfl⟩
    have hres := hnonpiv t (fun h => hnot_piv ⟨_, h⟩)
    have hEqW : (greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.2[((greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.1.filter (fun τ => decide (τ < t))).length]'(by
        have h1 : ((greedyExtractAux (fun t : Fin N => boolToRat (θ' t) - boolToRat (θ t))).2.1.filter (fun τ => decide (τ < t))).length ≤ extLen θ θ' :=
          List.length_filter_le _ _
        unfold extLen at *; omega) =
        extChain θ θ' (activeSubspaceIdx (fun i => rankBin S h D hc (extPiv θ θ' i))
          (rankBin S h D hc t)) := by
      simp only [extChain, hidx_eq]
    rwa [hEqW] at hres

  have hsplit_subadd : ∀ (B : BinConfig S h D hc) (θ : Fin N → (Fin k → Bool)),
      rankWordWeight S h D hc θ ≠ 0 →
      (∑ θ' : Fin N → (Fin k → Bool),
        if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε ≤
      ∑ s ∈ Finset.range (d + 1),
        ∑ p ∈ compatiblePairs S h D s,
          ∑ τ ∈ validTaus S h D hc s p.2,
            (∑ θ' : Fin N → (Fin k → Bool),
              if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                rankWordWeight S h D hc θ' else 0) ^ ε := by
    intro B θ hwθ
    have hsum_le : (∑ θ' : Fin N → (Fin k → Bool),
          if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ≤
        ∑ s ∈ Finset.range (d + 1),
          ∑ p ∈ compatiblePairs S h D s,
            ∑ τ ∈ validTaus S h D hc s p.2,
              ∑ θ' : Fin N → (Fin k → Bool),
                if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                  rankWordWeight S h D hc θ' else 0 := by
      calc (∑ θ' : Fin N → (Fin k → Bool),
            if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0)
          ≤ ∑ θ' : Fin N → (Fin k → Bool),
              ∑ s ∈ Finset.range (d + 1),
                ∑ p ∈ compatiblePairs S h D s,
                  ∑ τ ∈ validTaus S h D hc s p.2,
                    if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                      rankWordWeight S h D hc θ' else 0 := by
            refine Finset.sum_le_sum (fun θ' _ => ?_)
            by_cases hcond : rankEq S h D B θ θ' ∧ rankWordWeight S h D hc θ' ≠ 0
            · rcases hcond with ⟨heqB, hwθ'⟩
              rw [if_pos heqB]
              obtain ⟨hlen_le, hcompat, hstrict, _, _⟩ := hext_valid θ θ' hwθ hwθ'
              set s0 := extLen θ θ'
              set W0 := extChain θ θ'
              set τ0 := extPiv θ θ'
              set pb0 : Fin s0 → ℕ := fun i => rankBin S h D hc (τ0 i)
              have hs0 : s0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
              have hp0 : (W0, pb0) ∈ compatiblePairs S h D s0 :=
                (mem_compatiblePairs_iff S h D).mpr hcompat
              have hτ0 : τ0 ∈ validTaus S h D hc s0 pb0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict, fun _ => rfl⟩
              have hin0 : inBlock S h D hc s0 W0 τ0 θ θ' := ⟨hwθ', rfl, fun _ => rfl, fun _ => rfl⟩
              have hnn : ∀ (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)) (τ : Fin s → Fin N), 0 ≤ (if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                  rankWordWeight S h D hc θ' else 0) :=
                fun _ _ _ => by split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl
              let g3 (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ))
                  (τ : Fin s → Fin N) : ℝ :=
                if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                  rankWordWeight S h D hc θ' else 0
              let g2 (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)) : ℝ :=
                ∑ τ ∈ validTaus S h D hc s p.2, g3 s p τ
              let g1 (s : ℕ) : ℝ := ∑ p ∈ compatiblePairs S h D s, g2 s p
              have h1 : rankWordWeight S h D hc θ' = g3 s0 (W0, pb0) τ0 := by
                dsimp only [g3]; rw [if_pos ⟨hin0, heqB⟩]
              have h2_le : g3 s0 (W0, pb0) τ0 ≤ g2 s0 (W0, pb0) :=
                Finset.single_le_sum (f := g3 s0 (W0, pb0)) (fun τ _ => hnn s0 (W0, pb0) τ) hτ0
              have h3_le : g2 s0 (W0, pb0) ≤ g1 s0 :=
                Finset.single_le_sum (f := g2 s0)
                  (fun p _ => Finset.sum_nonneg (fun τ _ => hnn s0 p τ)) hp0
              have h4_le : g1 s0 ≤ ∑ s ∈ Finset.range (d + 1), g1 s :=
                Finset.single_le_sum (f := g1) (fun s _ => Finset.sum_nonneg (fun p _ =>
                  Finset.sum_nonneg (fun τ _ => hnn s p τ))) hs0
              exact le_trans (le_of_eq h1) (le_trans h2_le (le_trans h3_le h4_le))
            · have hzero : (if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) = 0 := by
                by_cases hr : rankEq S h D B θ θ'
                · rw [if_pos hr]; by_contra hne; exact hcond ⟨hr, hne⟩
                · rw [if_neg hr]
              rw [hzero]
              refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => by
                  split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl)))
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            exact Finset.sum_comm
    calc (∑ θ' : Fin N → (Fin k → Bool),
          if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε
        ≤ (∑ s ∈ Finset.range (d + 1),
            ∑ p ∈ compatiblePairs S h D s,
              ∑ τ ∈ validTaus S h D hc s p.2,
                ∑ θ' : Fin N → (Fin k → Bool),
                  if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                    rankWordWeight S h D hc θ' else 0) ^ ε :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg (fun θ' _ => by
              split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl))
            hsum_le (le_of_lt hε0)
      _ ≤ ∑ s ∈ Finset.range (d + 1),
            (∑ p ∈ compatiblePairs S h D s,
              ∑ τ ∈ validTaus S h D hc s p.2,
                ∑ θ' : Fin N → (Fin k → Bool),
                  if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                    rankWordWeight S h D hc θ' else 0) ^ ε :=
          rpow_sum_le_sum_rpow _ (fun s _ => Finset.sum_nonneg (fun p _ =>
            Finset.sum_nonneg (fun τ _ => Finset.sum_nonneg (fun θ' _ => by
              split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl)))) hε0 hε1
      _ ≤ ∑ s ∈ Finset.range (d + 1),
            ∑ p ∈ compatiblePairs S h D s,
              (∑ τ ∈ validTaus S h D hc s p.2,
                ∑ θ' : Fin N → (Fin k → Bool),
                  if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                    rankWordWeight S h D hc θ' else 0) ^ ε :=
          Finset.sum_le_sum (fun s _ => rpow_sum_le_sum_rpow _ (fun p _ =>
            Finset.sum_nonneg (fun τ _ => Finset.sum_nonneg (fun θ' _ => by
              split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl))) hε0 hε1)
      _ ≤ ∑ s ∈ Finset.range (d + 1),
            ∑ p ∈ compatiblePairs S h D s,
              ∑ τ ∈ validTaus S h D hc s p.2,
                (∑ θ' : Fin N → (Fin k → Bool),
                  if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                    rankWordWeight S h D hc θ' else 0) ^ ε :=
          Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun p _ =>
            rpow_sum_le_sum_rpow _ (fun τ _ => Finset.sum_nonneg (fun θ' _ => by
              split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl)) hε0 hε1))
  let delBound (s : ℕ) (pb : Fin s → ℕ) : ℝ :=
    ∏ q : {q : ℕ // q ∈ allBins S h D},
      (36 * (hc q : ℝ) / (D * Real.exp (-(q.1 : ℝ)))) ^
        (Finset.univ.filter (fun i : Fin s => pb i = q.1)).card
  have hdelBound_nn : ∀ s pb, 0 ≤ delBound s pb := fun _ _ =>
    Finset.prod_nonneg (fun _ _ => pow_nonneg (by positivity) _)
  have hjensen_del : ∀ (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ))
      (τ : Fin s → Fin N) (θ : Fin N → (Fin k → Bool)),
      τ ∈ validTaus S h D hc s p.2 → rankWordWeight S h D hc θ ≠ 0 →
      (∑ B : BinConfig S h D hc,
        (configOdds S h D B / countsNorm S h D hc) *
          (∑ θ' : Fin N → (Fin k → Bool),
            if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
              rankWordWeight S h D hc θ' else 0) ^ ε) ≤
      (delBound s p.2) ^ ε *
        (∏ t : Fin N,
          if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
            ∑ b' : Fin k → Bool,
              if boolToRat b' - boolToRat (θ t) ∈
                  p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε := by
    intro s p τ θ hτ hwθ
    have hconc := Real.concaveOn_rpow (le_of_lt hε0) hε1
    have hj := hconc.le_map_sum (t := Finset.univ)
      (w := fun B : BinConfig S h D hc => configOdds S h D B / countsNorm S h D hc)
      (p := fun B : BinConfig S h D hc =>
        ∑ θ' : Fin N → (Fin k → Bool),
          if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0)
      (fun B _ => hprob_nn B) hprob_sum
      (fun B _ => Set.mem_Ici.mpr (Finset.sum_nonneg (fun θ' _ => by
        split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl)))
    simp only [smul_eq_mul] at hj
    refine le_trans hj ?_
    have hswap : (∑ B : BinConfig S h D hc,
        (configOdds S h D B / countsNorm S h D hc) *
          ∑ θ' : Fin N → (Fin k → Bool),
            if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) =
      ∑ θ' : Fin N → (Fin k → Bool),
        (if inBlock S h D hc s p.1 τ θ θ' then rankWordWeight S h D hc θ' else 0) *
          (∑ B : BinConfig S h D hc,
            if rankEq S h D B θ θ' then configOdds S h D B / countsNorm S h D hc else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun θ' _ => ?_)
      refine Finset.sum_congr rfl (fun B _ => ?_)
      by_cases h1 : inBlock S h D hc s p.1 τ θ θ' <;> by_cases h2 : rankEq S h D B θ θ' <;> simp [h1, h2, mul_comm]
    rw [hswap]
    have hτ_spec := (Finset.mem_filter.mp hτ).2
    have hinner_le : (∑ θ' : Fin N → (Fin k → Bool),
        (if inBlock S h D hc s p.1 τ θ θ' then rankWordWeight S h D hc θ' else 0) *
          (∑ B : BinConfig S h D hc,
            if rankEq S h D B θ θ' then configOdds S h D B / countsNorm S h D hc else 0)) ≤
      delBound s p.2 *
        ∏ t : Fin N,
          if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
            ∑ b' : Fin k → Bool,
              if boolToRat b' - boolToRat (θ t) ∈
                  p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                S.μ (binStage S h D (rankBin S h D hc t)) b' else 0 := by
      have hstep1 : ∀ θ' : Fin N → (Fin k → Bool),
          (if inBlock S h D hc s p.1 τ θ θ' then rankWordWeight S h D hc θ' else 0) *
            (∑ B : BinConfig S h D hc,
              if rankEq S h D B θ θ' then configOdds S h D B / countsNorm S h D hc else 0) ≤
          delBound s p.2 *
            (if ∀ t : Fin N, rankBin S h D hc t ∉ pivotBinSet p.2 →
                boolToRat (θ' t) - boolToRat (θ t) ∈
                  p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
              rankWordWeight S h D hc θ' else 0) := by
        intro θ'
        by_cases hin : inBlock S h D hc s p.1 τ θ θ'
        · rw [if_pos hin]
          rcases hin with ⟨hwθ', hsEq, hWeq, hτeq⟩
          obtain ⟨_, _, _, hindep0, hnonpiv0⟩ := hext_valid θ θ' hwθ hwθ'
          have hindep_τ : LinearIndependent ℚ (fun i : Fin s =>
              (Submodule.Quotient.mk (boolToRat (θ' (τ i)) - boolToRat (θ (τ i))) :
                (Fin k → ℚ) ⧸ diagSubspace k)) := by
            have hfun : (fun i : Fin s =>
                (Submodule.Quotient.mk (boolToRat (θ' (τ i)) - boolToRat (θ (τ i))) :
                  (Fin k → ℚ) ⧸ diagSubspace k)) =
                (fun i : Fin (extLen θ θ') =>
                  (Submodule.Quotient.mk (boolToRat (θ' (extPiv θ θ' i)) -
                    boolToRat (θ (extPiv θ θ' i))) : (Fin k → ℚ) ⧸ diagSubspace k)) ∘
                (Fin.cast hsEq.symm) := by
              funext i; simp [hτeq i]
            rw [hfun]
            exact hindep0.comp (Fin.cast hsEq.symm) (Fin.cast_injective _)
          have hprob_le := cond_rankEq_prob_le S h D hD (le_of_lt hh) hD_big hgood τ
            hτ_spec.1 hindep_τ
          have hdel_eq : (∏ q : {q : ℕ // q ∈ allBins S h D},
              (36 * (hc q : ℝ) / (D * Real.exp (-(q.1 : ℝ)))) ^
                (Finset.univ.filter (fun i : Fin s => rankBin S h D hc (τ i) = q.1)).card) =
              delBound s p.2 := by
            unfold delBound
            refine Finset.prod_congr rfl (fun q _ => ?_)
            congr 2; ext i; simp [hτ_spec.2 i]
          rw [hdel_eq] at hprob_le
          have hrelax : ∀ t : Fin N, rankBin S h D hc t ∉ pivotBinSet p.2 →
              boolToRat (θ' t) - boolToRat (θ t) ∈
                p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) := by
            intro t ht_not
            have hpiv_set_eq : pivotBinSet (fun i => rankBin S h D hc (extPiv θ θ' i)) =
                pivotBinSet p.2 := by
              unfold pivotBinSet; ext q
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩
                refine ⟨Fin.cast hsEq i, ?_⟩
                rw [← hτ_spec.2, ← hτeq]; simp
              · rintro ⟨i, rfl⟩
                exact ⟨Fin.cast hsEq.symm i, by rw [hτeq i, hτ_spec.2 i]⟩
            have hmem := hnonpiv0 t (by rwa [hpiv_set_eq])
            have hidx_eq : (activeSubspaceIdx (fun i => rankBin S h D hc (extPiv θ θ' i))
                (rankBin S h D hc t)).1 =
                (activeSubspaceIdx p.2 (rankBin S h D hc t)).1 := by
              unfold activeSubspaceIdx; simp only
              refine Finset.card_bij (fun i _ => Fin.cast hsEq i) ?_ ?_ ?_
              · intro i hi; rw [Finset.mem_filter] at hi ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hτ_spec.2, ← hτeq]; simpa using hi.2
              · intro _ _ _ _ heq; exact Fin.cast_injective hsEq heq
              · intro i hi; rw [Finset.mem_filter] at hi
                refine ⟨Fin.cast hsEq.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                rw [hτeq i, hτ_spec.2 i]; exact hi.2
            have hWcast : extChain θ θ'
                (activeSubspaceIdx (fun i => rankBin S h D hc (extPiv θ θ' i))
                  (rankBin S h D hc t)) =
                p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) := by
              rw [← hWeq]; congr 1; ext; exact hidx_eq
            rwa [hWcast] at hmem
          rw [if_pos hrelax, mul_comm]
          exact mul_le_mul_of_nonneg_right hprob_le (rankWordWeight_nonneg S h D hc θ')
        · rw [if_neg hin, zero_mul]
          apply mul_nonneg (hdelBound_nn s p.2)
          split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl
      calc (∑ θ' : Fin N → (Fin k → Bool),
            (if inBlock S h D hc s p.1 τ θ θ' then rankWordWeight S h D hc θ' else 0) *
              (∑ B : BinConfig S h D hc,
                if rankEq S h D B θ θ' then configOdds S h D B / countsNorm S h D hc else 0))
          ≤ ∑ θ' : Fin N → (Fin k → Bool),
              delBound s p.2 *
                (if ∀ t : Fin N, rankBin S h D hc t ∉ pivotBinSet p.2 →
                    boolToRat (θ' t) - boolToRat (θ t) ∈
                      p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                  rankWordWeight S h D hc θ' else 0) := Finset.sum_le_sum (fun θ' _ => hstep1 θ')
        _ = delBound s p.2 *
              ∑ θ' : Fin N → (Fin k → Bool),
                ∏ t : Fin N,
                  (if rankBin S h D hc t ∈ pivotBinSet p.2 ∨
                      boolToRat (θ' t) - boolToRat (θ t) ∈
                        p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                    S.μ (binStage S h D (rankBin S h D hc t)) (θ' t) else 0) := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl (fun θ' _ => ?_)
            by_cases hall : ∀ t : Fin N, rankBin S h D hc t ∉ pivotBinSet p.2 →
                boolToRat (θ' t) - boolToRat (θ t) ∈
                  p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t))
            · rw [if_pos hall]; unfold rankWordWeight
              refine Finset.prod_congr rfl (fun t _ => ?_)
              rw [if_pos (if hp : rankBin S h D hc t ∈ pivotBinSet p.2 then
                Or.inl hp else Or.inr (hall t hp))]
            · rw [if_neg hall]; push Not at hall
              rcases hall with ⟨t0, hnotp, hnotm⟩
              symm; exact Finset.prod_eq_zero (Finset.mem_univ t0) (by rw [if_neg (by tauto)])
        _ = delBound s p.2 *
              ∏ t : Fin N,
                if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
                  ∑ b' : Fin k → Bool,
                    if boolToRat b' - boolToRat (θ t) ∈
                        p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                      S.μ (binStage S h D (rankBin S h D hc t)) b' else 0 := by
            congr 1
            rw [← Fintype.prod_sum (fun (t : Fin N) (b' : Fin k → Bool) =>
              if rankBin S h D hc t ∈ pivotBinSet p.2 ∨
                  boolToRat b' - boolToRat (θ t) ∈
                    p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                S.μ (binStage S h D (rankBin S h D hc t)) b' else 0)]
            refine Finset.prod_congr rfl (fun t _ => ?_)
            by_cases hp : rankBin S h D hc t ∈ pivotBinSet p.2
            · simp [hp, S.hμ_sum]
            · simp [hp]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg (fun θ' _ => mul_nonneg
        (by split_ifs; exact rankWordWeight_nonneg S h D hc θ'; exact le_rfl)
        (Finset.sum_nonneg (fun B _ => by split_ifs; exact hprob_nn B; exact le_rfl))))
      hinner_le (le_of_lt hε0)
    refine le_trans hpow ?_
    rw [Real.mul_rpow (hdelBound_nn s p.2) (Finset.prod_nonneg (fun t _ => by
      split_ifs; exact zero_le_one
      exact Finset.sum_nonneg (fun b' _ => by split_ifs; exact S.hμ_nonneg _ _; exact le_rfl)))]
  have hlhs : (∑ B : BinConfig S h D hc,
      (configOdds S h D B / countsNorm S h D hc) *
        ∑ θ : Fin N → (Fin k → Bool),
          rankWordWeight S h D hc θ *
            (∑ θ' : Fin N → (Fin k → Bool),
              if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε) ≤
    ∑ s ∈ Finset.range (d + 1),
      ∑ p ∈ compatiblePairs S h D s,
        ∑ τ ∈ validTaus S h D hc s p.2,
          (delBound s p.2) ^ ε *
            ∑ θ : Fin N → (Fin k → Bool),
              rankWordWeight S h D hc θ *
                (∏ t : Fin N,
                  if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
                    ∑ b' : Fin k → Bool,
                      if boolToRat b' - boolToRat (θ t) ∈
                          p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                        S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε := by
    calc (∑ B : BinConfig S h D hc,
          (configOdds S h D B / countsNorm S h D hc) *
            ∑ θ : Fin N → (Fin k → Bool),
              rankWordWeight S h D hc θ *
                (∑ θ' : Fin N → (Fin k → Bool),
                  if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε)
        = ∑ θ : Fin N → (Fin k → Bool),
            rankWordWeight S h D hc θ *
              ∑ B : BinConfig S h D hc,
                (configOdds S h D B / countsNorm S h D hc) *
                  (∑ θ' : Fin N → (Fin k → Bool),
                    if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun θ _ => ?_)
          refine Finset.sum_congr rfl (fun B _ => by ring)
      _ ≤ ∑ θ : Fin N → (Fin k → Bool),
            rankWordWeight S h D hc θ *
              ∑ s ∈ Finset.range (d + 1),
                ∑ p ∈ compatiblePairs S h D s,
                  ∑ τ ∈ validTaus S h D hc s p.2,
                    (delBound s p.2) ^ ε *
                      (∏ t : Fin N,
                        if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
                          ∑ b' : Fin k → Bool,
                            if boolToRat b' - boolToRat (θ t) ∈
                                p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                              S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε := by
          refine Finset.sum_le_sum (fun θ _ => ?_)
          by_cases hwθ : rankWordWeight S h D hc θ = 0
          · rw [hwθ, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (rankWordWeight_nonneg S h D hc θ)
            calc (∑ B : BinConfig S h D hc,
                  (configOdds S h D B / countsNorm S h D hc) *
                    (∑ θ' : Fin N → (Fin k → Bool),
                      if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε)
                ≤ ∑ B : BinConfig S h D hc,
                    (configOdds S h D B / countsNorm S h D hc) *
                      ∑ s ∈ Finset.range (d + 1),
                        ∑ p ∈ compatiblePairs S h D s,
                          ∑ τ ∈ validTaus S h D hc s p.2,
                            (∑ θ' : Fin N → (Fin k → Bool),
                              if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                                rankWordWeight S h D hc θ' else 0) ^ ε :=
                  Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left
                    (hsplit_subadd B θ hwθ) (hprob_nn B))
              _ = ∑ s ∈ Finset.range (d + 1),
                    ∑ p ∈ compatiblePairs S h D s,
                      ∑ τ ∈ validTaus S h D hc s p.2,
                        ∑ B : BinConfig S h D hc,
                          (configOdds S h D B / countsNorm S h D hc) *
                            (∑ θ' : Fin N → (Fin k → Bool),
                              if inBlock S h D hc s p.1 τ θ θ' ∧ rankEq S h D B θ θ' then
                                rankWordWeight S h D hc θ' else 0) ^ ε := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun s _ => ?_)
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun p _ => ?_)
                  exact Finset.sum_comm
              _ ≤ _ :=
                  Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun p _ =>
                    Finset.sum_le_sum (fun τ hτ => hjensen_del s p τ θ hτ hwθ)))
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun τ _ => ?_)
          refine Finset.sum_congr rfl (fun θ _ => by ring)
  refine le_trans hlhs ?_
  have htheta_sum : ∀ (s : ℕ) (p : (Fin (s + 1) → Submodule ℚ (Fin k → ℚ)) × (Fin s → ℕ)),
      (∑ θ : Fin N → (Fin k → Bool),
        rankWordWeight S h D hc θ *
          (∏ t : Fin N,
            if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
              ∑ b' : Fin k → Bool,
                if boolToRat b' - boolToRat (θ t) ∈
                    p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                  S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε) =
      ∏ q ∈ allBins S h D \ pivotBinSet p.2,
        (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
          (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0) := by
    intro s p
    have hprod_rpow : ∀ θ : Fin N → (Fin k → Bool),
        rankWordWeight S h D hc θ *
          (∏ t : Fin N,
            if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
              ∑ b' : Fin k → Bool,
                if boolToRat b' - boolToRat (θ t) ∈
                    p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                  S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε =
        ∏ t : Fin N,
          S.μ (binStage S h D (rankBin S h D hc t)) (θ t) *
            (if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
              ∑ b' : Fin k → Bool,
                if boolToRat b' - boolToRat (θ t) ∈
                    p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                  S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε := by
      intro θ; unfold rankWordWeight
      rw [← Real.finsetProd_rpow _ _ (fun t _ => by
        split_ifs
        · exact zero_le_one
        · exact Finset.sum_nonneg (fun b' _ => by split_ifs; exact S.hμ_nonneg _ _; exact le_rfl)),
        ← Finset.prod_mul_distrib]
    simp_rw [hprod_rpow]
    rw [← Fintype.prod_sum (fun (t : Fin N) (b : Fin k → Bool) =>
      S.μ (binStage S h D (rankBin S h D hc t)) b *
        (if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
          ∑ b' : Fin k → Bool,
            if boolToRat b' - boolToRat b ∈
                p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
              S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε)]
    have hterm : ∀ t : Fin N,
        (∑ b : Fin k → Bool,
          S.μ (binStage S h D (rankBin S h D hc t)) b *
            (if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
              ∑ b' : Fin k → Bool,
                if boolToRat b' - boolToRat b ∈
                    p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)) then
                  S.μ (binStage S h D (rankBin S h D hc t)) b' else 0) ^ ε) =
        if rankBin S h D hc t ∈ pivotBinSet p.2 then 1 else
          cosetMoment S ε (binStage S h D (rankBin S h D hc t))
            (p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t))) := by
      intro t
      by_cases hp : rankBin S h D hc t ∈ pivotBinSet p.2
      · simp [hp, S.hμ_sum]
      · simp only [hp, ite_false]; exact sum_mu_mul_cosetMass_rpow S hε0 _ _
    simp_rw [hterm]
    rw [← Finset.prod_fiberwise_of_maps_to (g := rankBin S h D hc) (t := allBins S h D)
      (fun t _ => rankBin_mem_allBins S h D hc t)]
    have hfib : ∀ q ∈ allBins S h D,
        (∏ t ∈ Finset.univ.filter (fun t => rankBin S h D hc t = q),
          if rankBin S h D hc t ∈ pivotBinSet p.2 then (1 : ℝ) else
            cosetMoment S ε (binStage S h D (rankBin S h D hc t))
              (p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)))) =
        if q ∈ pivotBinSet p.2 then 1 else
          (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
            (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0) := by
      intro q hq
      have hconst : ∀ t ∈ Finset.univ.filter (fun t => rankBin S h D hc t = q),
          (if rankBin S h D hc t ∈ pivotBinSet p.2 then (1 : ℝ) else
            cosetMoment S ε (binStage S h D (rankBin S h D hc t))
              (p.1 (activeSubspaceIdx p.2 (rankBin S h D hc t)))) =
          (if q ∈ pivotBinSet p.2 then 1 else
            cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) := by
        intro t ht; rw [(Finset.mem_filter.mp ht).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        card_rankBin_eq S h D hc ⟨q, hq⟩, dif_pos hq]
      by_cases hp : q ∈ pivotBinSet p.2 <;> simp [hp]
    rw [Finset.prod_congr rfl hfib]
    rw [← Finset.prod_filter_mul_prod_filter_not (allBins S h D) (fun q => q ∈ pivotBinSet p.2)]
    have h1 : ∏ q ∈ (allBins S h D).filter (fun q => q ∈ pivotBinSet p.2),
        (if q ∈ pivotBinSet p.2 then (1 : ℝ) else
          (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
            (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0)) = 1 :=
      Finset.prod_eq_one (fun q hq => by rw [if_pos (Finset.mem_filter.mp hq).2])
    rw [h1, one_mul]
    have hsdiff : (allBins S h D).filter (fun q => q ∉ pivotBinSet p.2) =
        allBins S h D \ pivotBinSet p.2 := by ext q; simp [Finset.mem_sdiff]
    rw [hsdiff]
    refine Finset.prod_congr rfl (fun q hq => by rw [if_neg (Finset.mem_sdiff.mp hq).2])
  simp_rw [htheta_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s hs => ?_)
  have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp_compat := (mem_compatiblePairs_iff S h D).mp hp
  rw [Finset.sum_const, nsmul_eq_mul]
  have htau_card : (validTaus S h D hc s p.2).card ≤
      ∏ q : {q : ℕ // q ∈ allBins S h D},
        (hc q) ^ (Finset.univ.filter (fun i : Fin s => p.2 i = q.1)).card := by
    have hsub : validTaus S h D hc s p.2 ⊆ Fintype.piFinset (fun i : Fin s =>
        Finset.univ.filter (fun t : Fin N => rankBin S h D hc t = p.2 i)) := by
      intro τ hτ; rw [Fintype.mem_piFinset]; intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.2 i⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin s,
        (Finset.univ.filter (fun t : Fin N => rankBin S h D hc t = p.2 i)).card =
          hc ⟨p.2 i, hp_compat.2.1 i⟩ :=
      fun i => card_rankBin_eq S h D hc ⟨p.2 i, hp_compat.2.1 i⟩
    simp_rw [hcard_i]
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun i : Fin s => (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine le_of_eq (Finset.prod_congr rfl (fun q _ => ?_))
    have hconst : ∀ i ∈ Finset.univ.filter
        (fun i : Fin s => (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}) = q),
        hc ⟨p.2 i, hp_compat.2.1 i⟩ = hc q := by
      intro i hi; rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 2; ext i; simp [Subtype.ext_iff]
  have hcomb : ((validTaus S h D hc s p.2).card : ℝ) * (delBound s p.2) ^ ε ≤
      (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
      (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
      (∏ q ∈ pivotBinSet p.2, Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0)) := by
    let m : {q : ℕ // q ∈ allBins S h D} → ℕ :=
      fun q => (Finset.univ.filter (fun i : Fin s => p.2 i = q.1)).card
    have hm_sum : ∑ q : {q : ℕ // q ∈ allBins S h D}, m q = s := by
      have := Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ) (t := (Finset.univ : Finset {q : ℕ // q ∈ allBins S h D}))
        (g := fun i : Fin s => (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}))
      have h1 : ∑ q : {q : ℕ // q ∈ allBins S h D},
          (Finset.univ.filter (fun i : Fin s =>
            (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}) = q)).card = s := by
        simpa using this
      rw [← h1]; refine Finset.sum_congr rfl (fun q _ => ?_)
      apply congrArg Finset.card; ext i; simp [Subtype.ext_iff]
    have hm_le_d : ∀ q, m q ≤ d := fun q =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)) (by omega)
    have hpiv_card_le : (pivotBinSet p.2).card ≤ d :=
      le_trans Finset.card_image_le (by simpa using hs_le)
    have hdel_rpow : (delBound s p.2) ^ ε =
        ∏ q : {q : ℕ // q ∈ allBins S h D},
          ((36 * (hc q : ℝ)) ^ ε) ^ (m q) *
          ((D * Real.exp (-(q.1 : ℝ))) ^ (-ε)) ^ (m q) := by
      unfold delBound
      rw [← Real.finsetProd_rpow _ _ (fun q _ => pow_nonneg (by positivity) _)]
      refine Finset.prod_congr rfl (fun q _ => ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm ((m q : ℕ) : ℝ) ε,
        Real.rpow_mul (by positivity), Real.rpow_natCast,
        Real.div_rpow (by positivity) (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_pow]
    have hprod_scale : (∏ q : {q : ℕ // q ∈ allBins S h D},
        ((D * Real.exp (-(q.1 : ℝ))) ^ (-ε)) ^ (m q)) =
        ∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε) := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun i : Fin s => (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl (fun q _ => ?_)
      have hconst : ∀ i ∈ Finset.univ.filter
          (fun i : Fin s => (⟨p.2 i, hp_compat.2.1 i⟩ : {q : ℕ // q ∈ allBins S h D}) = q),
          (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε) = (D * Real.exp (-(q.1 : ℝ))) ^ (-ε) := by
        intro i hi
        have hEq : p.2 i = q.1 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
        rw [hEq]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1; apply congrArg Finset.card; ext i; simp [Subtype.ext_iff]
    have hcard_cast : ((validTaus S h D hc s p.2).card : ℝ) ≤
        ∏ q : {q : ℕ // q ∈ allBins S h D}, ((hc q : ℝ)) ^ (m q) := by exact_mod_cast htau_card
    calc ((validTaus S h D hc s p.2).card : ℝ) * (delBound s p.2) ^ ε
        ≤ (∏ q, ((hc q : ℝ)) ^ (m q)) *
            ((∏ q, ((36 * (hc q : ℝ)) ^ ε) ^ (m q)) *
             (∏ q, ((D * Real.exp (-(q.1 : ℝ))) ^ (-ε)) ^ (m q))) := by
          rw [hdel_rpow, Finset.prod_mul_distrib]
          exact mul_le_mul_of_nonneg_right hcard_cast
            (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
              (Finset.prod_nonneg (fun _ _ => by positivity)))
      _ = (∏ q, (((hc q : ℝ)) ^ (m q) * ((36 * (hc q : ℝ)) ^ ε) ^ (m q))) *
            (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) := by
          rw [hprod_scale, ← mul_assoc, ← Finset.prod_mul_distrib]
      _ ≤ ((36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
            (∏ q ∈ pivotBinSet p.2,
              Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0))) *
            (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) := by
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => by positivity))
          have hq_bound : ∀ q : {q : ℕ // q ∈ allBins S h D},
              ((hc q : ℝ)) ^ (m q) * ((36 * (hc q : ℝ)) ^ ε) ^ (m q) ≤
              (36 : ℝ) ^ (m q) *
                (if q.1 ∈ pivotBinSet p.2 then ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) else 1) := by
            intro q
            by_cases hmq : m q = 0
            · rw [hmq, pow_zero, pow_zero, pow_zero, mul_one, one_mul]
              split_ifs
              · have h1 : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * d)
                have h2' : (1 : ℝ) ≤ Real.exp (hc q : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
                nlinarith
              · exact le_rfl
            · have hq_piv : q.1 ∈ pivotBinSet p.2 := by
                rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hmq) with ⟨i, hi⟩
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
              rw [if_pos hq_piv]
              have h36 : (36 : ℝ) ^ ε ≤ 36 := by
                calc (36 : ℝ) ^ ε ≤ (36 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
                  _ = 36 := Real.rpow_one 36
              have hhc_rpow : ((hc q : ℝ)) ^ ε ≤ (hc q : ℝ) := by
                rcases Nat.eq_zero_or_pos (hc q) with h0 | hpos
                · rw [h0, Nat.cast_zero, Real.zero_rpow (ne_of_gt hε0)]
                · have hge1 : (1 : ℝ) ≤ (hc q : ℝ) := by exact_mod_cast hpos
                  calc ((hc q : ℝ)) ^ ε ≤ ((hc q : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hε1
                    _ = (hc q : ℝ) := Real.rpow_one _
              have hpow2 : ((hc q : ℝ)) ^ (2 * m q) ≤ ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) := by
                calc ((hc q : ℝ)) ^ (2 * m q)
                    ≤ ((2 * m q).factorial : ℝ) * Real.exp (hc q : ℝ) :=
                      pow_le_factorial_mul_exp (Nat.cast_nonneg _) (2 * m q)
                  _ ≤ ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) := by
                      gcongr; exact hm_le_d q
              calc ((hc q : ℝ)) ^ (m q) * ((36 * (hc q : ℝ)) ^ ε) ^ (m q)
                  = ((hc q : ℝ)) ^ (m q) * ((36 : ℝ) ^ ε * ((hc q : ℝ)) ^ ε) ^ (m q) := by
                    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
                _ ≤ ((hc q : ℝ)) ^ (m q) * (36 * (hc q : ℝ)) ^ (m q) := by gcongr
                _ = (36 : ℝ) ^ (m q) * ((hc q : ℝ)) ^ (2 * m q) := by rw [mul_pow, two_mul, pow_add]; ring
                _ ≤ (36 : ℝ) ^ (m q) * (((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ)) := by gcongr
          calc (∏ q : {q : ℕ // q ∈ allBins S h D},
                ((hc q : ℝ)) ^ (m q) * ((36 * (hc q : ℝ)) ^ ε) ^ (m q))
              ≤ ∏ q : {q : ℕ // q ∈ allBins S h D},
                  ((36 : ℝ) ^ (m q) *
                    if q.1 ∈ pivotBinSet p.2 then ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) else 1) :=
                Finset.prod_le_prod (fun _ _ => by positivity) (fun q _ => hq_bound q)
            _ = (36 : ℝ) ^ s *
                  ∏ q : {q : ℕ // q ∈ allBins S h D},
                    if q.1 ∈ pivotBinSet p.2 then ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) else 1 := by
                rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm_sum]
            _ = (36 : ℝ) ^ s *
                  (((2 * d).factorial : ℝ) ^ (pivotBinSet p.2).card *
                    ∏ q ∈ pivotBinSet p.2,
                      Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0)) := by
                congr 1
                have hsub : pivotBinSet p.2 ⊆ allBins S h D := by
                  intro q hq; rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact hp_compat.2.1 i
                have hprod_piv : (∏ q : {q : ℕ // q ∈ allBins S h D},
                    if q.1 ∈ pivotBinSet p.2 then ((2 * d).factorial : ℝ) * Real.exp (hc q : ℝ) else 1) =
                    ∏ q ∈ pivotBinSet p.2,
                      ((2 * d).factorial : ℝ) *
                        Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0) := by
                  rw [← Finset.prod_filter (p := fun q : {q : ℕ // q ∈ allBins S h D} => q.1 ∈ pivotBinSet p.2)]
                  refine Finset.prod_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
                  · intro q hq; exact (Finset.mem_filter.mp hq).2
                  · intro _ _ _ _ heq; exact Subtype.ext heq
                  · intro q hq; exact ⟨⟨q, hsub hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
                  · intro q _; simp [q.2]
                rw [hprod_piv, Finset.prod_mul_distrib, Finset.prod_const]
            _ ≤ (36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d *
                  ∏ q ∈ pivotBinSet p.2,
                    Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0)) := by
                have h1 : (36 : ℝ) ^ s ≤ (36 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hs_le
                have h2' : ((2 * d).factorial : ℝ) ^ (pivotBinSet p.2).card ≤
                    ((2 * d).factorial : ℝ) ^ d :=
                  pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos (2 * d)) hpiv_card_le
                have h3 : 0 ≤ ∏ q ∈ pivotBinSet p.2,
                    Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0) :=
                  Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
                gcongr
            _ = _ := by ring
      _ = _ := by ring
  have hcos_nn : 0 ≤ ∏ q ∈ allBins S h D \ pivotBinSet p.2,
      (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
        (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0) :=
    Finset.prod_nonneg (fun _ _ => pow_nonneg (cosetMoment_nonneg S ε _ _) _)
  calc ((validTaus S h D hc s p.2).card : ℝ) *
        ((delBound s p.2) ^ ε *
          ∏ q ∈ allBins S h D \ pivotBinSet p.2,
            (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
              (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0))
      = (((validTaus S h D hc s p.2).card : ℝ) * (delBound s p.2) ^ ε) *
          ∏ q ∈ allBins S h D \ pivotBinSet p.2,
            (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
              (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0) := by ring
    _ ≤ ((36 : ℝ) ^ d * (((2 * d).factorial : ℝ) ^ d) *
          (∏ i : Fin s, (D * Real.exp (-(p.2 i : ℝ))) ^ (-ε)) *
          (∏ q ∈ pivotBinSet p.2,
            Real.exp (if hq : q ∈ allBins S h D then (hc ⟨q, hq⟩ : ℝ) else 0))) *
          ∏ q ∈ allBins S h D \ pivotBinSet p.2,
            (cosetMoment S ε (binStage S h D q) (p.1 (activeSubspaceIdx p.2 q))) ^
              (if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0) :=
        mul_le_mul_of_nonneg_right hcomb hcos_nn
    _ = _ := by ring

end CondMoment

end EqualSumsRandomSets
