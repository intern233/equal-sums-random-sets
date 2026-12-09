import EqualSumsRandomSets.CompleteBinSetup

/-!
# Rank-Indexed Bin Configurations and Conditional Deletion Bound

Given a fixed bin-count vector `hc : allBins S h D → ℕ`, this module constructs the
deterministic rank-to-bin assignment `rankBin`, the strictly decreasing element
enumeration `configElem` for each configuration `B : BinConfig S h D hc`, the equivalence
between `sumMoment` and rank-indexed sums, and proves the core conditional deletion bound
`cond_rankEq_prob_le` (`04_条件概率修补.pdf` §2).
-/

open MeasureTheory Filter Topology BigOperators
open scoped ENNReal Classical

namespace EqualSumsRandomSets

section FixedCounts

variable {k r : ℕ} (S : FlagSystem k r) (h D : ℝ)

/-- Type of bin-count functions `hc : allBins S h D → ℕ`. -/
abbrev BinCounts (S : FlagSystem k r) (h D : ℝ) := {q : ℕ // q ∈ allBins S h D} → ℕ

/-- Total number of points for a fixed bin-count vector `hc`. -/
noncomputable def totalCount (hc : BinCounts S h D) : ℕ :=
  ∑ q : {q : ℕ // q ∈ allBins S h D}, hc q

/-- Sorted list of bins in `allBins S h D` in strictly increasing order of `q`
(which is strictly decreasing order of integer magnitude). -/
noncomputable def sortedBins : List ℕ :=
  (allBins S h D).sort (· ≤ ·)

lemma sortedBins_nodup : (sortedBins S h D).Nodup :=
  Finset.sort_nodup _ _

lemma mem_sortedBins_iff {q : ℕ} : q ∈ sortedBins S h D ↔ q ∈ allBins S h D :=
  Finset.mem_sort _

lemma sortedBins_pairwise_lt : (sortedBins S h D).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (allBins S h D) (· ≤ ·)) i j hi hj hij
  have hne := List.pairwise_iff_getElem.mp (sortedBins_nodup S h D) i j hi hj hij
  exact lt_of_le_of_ne hle hne

/-- List of bin indices repeated `hc q` times, in increasing order of `q`. -/
noncomputable def rankBinList (hc : BinCounts S h D) : List ℕ :=
  (sortedBins S h D).flatMap (fun q =>
    if hq : q ∈ allBins S h D then List.replicate (hc ⟨q, hq⟩) q else [])

lemma rankBinList_length (hc : BinCounts S h D) :
    (rankBinList S h D hc).length = totalCount S h D hc := by
  unfold rankBinList totalCount
  rw [List.length_flatMap]
  have h1 : ((sortedBins S h D).map (fun q =>
      (if hq : q ∈ allBins S h D then List.replicate (hc ⟨q, hq⟩) q else []).length)).sum =
      ∑ q ∈ allBins S h D, if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe,
      show ((sortedBins S h D : Multiset ℕ)) = (allBins S h D).val from Finset.sort_eq _ _]
    simp only [Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    simp [show q ∈ allBins S h D from hq]
  rw [h1]
  rw [← Finset.sum_attach (allBins S h D) (fun q => if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0)]
  refine Finset.sum_congr rfl (fun q _ => by simp [q.2])

/-- Deterministic bin index of rank `t : Fin (totalCount S h D hc)`. -/
noncomputable def rankBin (hc : BinCounts S h D) (t : Fin (totalCount S h D hc)) : ℕ :=
  (rankBinList S h D hc)[t.1]'(by rw [rankBinList_length]; exact t.2)

lemma rankBin_mem_allBins (hc : BinCounts S h D) (t : Fin (totalCount S h D hc)) :
    rankBin S h D hc t ∈ allBins S h D := by
  have hmem : rankBin S h D hc t ∈ rankBinList S h D hc := List.getElem_mem _
  unfold rankBinList at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨q, _, hq'⟩
  split_ifs at hq' with hq
  · rw [(List.mem_replicate.mp hq').2]; exact hq
  · simp at hq'

lemma rankBinList_pairwise_le (hc : BinCounts S h D) :
    (rankBinList S h D hc).Pairwise (· ≤ ·) := by
  unfold rankBinList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro q _
    split_ifs with hq
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.Pairwise.nil
  · exact (sortedBins_pairwise_lt S h D).imp (fun {q₁ q₂} hlt x hx y hy => by
      split_ifs at hx with hq₁
      · split_ifs at hy with hq₂
        · rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
          exact le_of_lt hlt
        · simp at hy
      · simp at hx)

lemma rankBin_mono (hc : BinCounts S h D) : Monotone (rankBin S h D hc) := by
  intro t₁ t₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (rankBinList_pairwise_le S h D hc)
      t₁.1 t₂.1 (by rw [rankBinList_length]; exact t₁.2) (by rw [rankBinList_length]; exact t₂.2) hlt

lemma card_rankBin_eq (hc : BinCounts S h D) (q : {q : ℕ // q ∈ allBins S h D}) :
    (Finset.univ.filter (fun t : Fin (totalCount S h D hc) => rankBin S h D hc t = q.1)).card =
      hc q := by
  have hcount : (rankBinList S h D hc).count q.1 = hc q := by
    unfold rankBinList
    rw [List.count_flatMap]
    have hnd := sortedBins_nodup S h D
    have hmem : q.1 ∈ sortedBins S h D := (mem_sortedBins_iff S h D).mpr q.2
    have hsum_eq : ∀ l : List ℕ, l.Nodup →
        (l.map (List.count q.1 ∘ fun q' =>
          if hq' : q' ∈ allBins S h D then List.replicate (hc ⟨q', hq'⟩) q' else [])).sum =
        if q.1 ∈ l then hc q else 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd'
        rcases List.nodup_cons.mp hnd' with ⟨hanot, hndtl⟩
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih hndtl, List.mem_cons]
        by_cases haq : q.1 = a
        · subst haq; simp [q.2, hanot]
        · have h0 : (if hq' : a ∈ allBins S h D then
              List.replicate (hc ⟨a, hq'⟩) a else []).count q.1 = 0 := by
            split_ifs with hq'
            · rw [List.count_replicate]; simp [Ne.symm haq]
            · simp
          rw [h0, zero_add]; simp [haq]
    rw [hsum_eq _ hnd, if_pos hmem]
  rw [← hcount, List.count_eq_length_filter]
  have hlen := rankBinList_length S h D hc
  have hbij : (Finset.univ.filter (fun t : Fin (totalCount S h D hc) =>
      rankBin S h D hc t = q.1)).card =
      ((List.finRange (rankBinList S h D hc).length).filter
        (fun i => (rankBinList S h D hc)[i.1] == q.1)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine Finset.card_bij (fun t _ => (⟨t.1, by rw [hlen]; exact t.2⟩ : Fin (rankBinList S h D hc).length)) ?_ ?_ ?_
    · intro t ht
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_finRange _, beq_iff_eq.mpr (Finset.mem_filter.mp ht).2⟩
    · intro t₁ _ t₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi
      rw [List.mem_toFinset, List.mem_filter] at hi
      refine ⟨⟨i.1, by rw [← hlen]; exact i.2⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, beq_iff_eq.mp hi.2⟩
  rw [hbij]
  have hgen : ∀ (l : List ℕ) (p : ℕ → Bool),
      ((List.finRange l.length).filter (fun i => p l[i.1])).length = (l.filter p).length := by
    intro l p
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, List.finRange_succ, List.filter_cons, List.filter_map]
      cases hpa : p a
      · simp [Function.comp_def, hpa, ih]
      · simp [Function.comp_def, hpa, ih]
  exact hgen (rankBinList S h D hc) (fun x => x == q.1)

/-- Configurations of subsets `(B_q ⊆ logBin D q)_{q ∈ allBins}` with prescribed counts `hc`. -/
abbrev BinConfig (hc : BinCounts S h D) :=
  ∀ q : {q : ℕ // q ∈ allBins S h D}, {B : Finset ℕ // B ∈ (logBin D q.1).powersetCard (hc q)}

lemma binConfig_subset {S : FlagSystem k r} {h D : ℝ} {hc : BinCounts S h D}
    (B : BinConfig S h D hc) (q : {q : ℕ // q ∈ allBins S h D}) : (B q).1 ⊆ logBin D q.1 :=
  (Finset.mem_powersetCard.mp (B q).2).1

lemma binConfig_card_eq {S : FlagSystem k r} {h D : ℝ} {hc : BinCounts S h D}
    (B : BinConfig S h D hc) (q : {q : ℕ // q ∈ allBins S h D}) : (B q).1.card = hc q :=
  (Finset.mem_powersetCard.mp (B q).2).2

lemma binConfig_val_congr {S : FlagSystem k r} {h D : ℝ} {hc : BinCounts S h D}
    (B : BinConfig S h D hc) {q₁ q₂ : {q : ℕ // q ∈ allBins S h D}} (hEq : q₁.1 = q₂.1) :
    (B q₁).1 = (B q₂).1 := by
  have : q₁ = q₂ := Subtype.ext hEq
  subst this; rfl

/-- The flat list of elements of a `BinConfig`, sorted decreasingly within each bin and
concatenated in increasing order of `q` (hence globally strictly decreasing). -/
noncomputable def configElemList {hc : BinCounts S h D} (B : BinConfig S h D hc) : List ℕ :=
  (sortedBins S h D).flatMap (fun q =>
    if hq : q ∈ allBins S h D then (B ⟨q, hq⟩).1.sort (· ≥ ·) else [])

lemma configElemList_length {hc : BinCounts S h D} (B : BinConfig S h D hc) :
    (configElemList S h D B).length = totalCount S h D hc := by
  unfold configElemList totalCount
  rw [List.length_flatMap]
  have h1 : ((sortedBins S h D).map (fun q =>
      (if hq : q ∈ allBins S h D then (B ⟨q, hq⟩).1.sort (· ≥ ·) else []).length)).sum =
      ∑ q ∈ allBins S h D, if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe,
      show ((sortedBins S h D : Multiset ℕ)) = (allBins S h D).val from Finset.sort_eq _ _]
    simp only [Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    have hq' : q ∈ allBins S h D := hq
    simp only [dif_pos hq', Finset.length_sort]
    exact binConfig_card_eq B ⟨q, hq'⟩
  rw [h1]
  rw [← Finset.sum_attach (allBins S h D) (fun q => if hq : q ∈ allBins S h D then hc ⟨q, hq⟩ else 0)]
  refine Finset.sum_congr rfl (fun q _ => by simp [q.2])

/-- The `t`-th element `a_t` of a configuration `B`. -/
noncomputable def configElem {hc : BinCounts S h D} (B : BinConfig S h D hc)
    (t : Fin (totalCount S h D hc)) : ℕ :=
  (configElemList S h D B)[t.1]'(by rw [configElemList_length]; exact t.2)

/-- Union of all bin sets of a configuration `B`. -/
noncomputable def configUnion {hc : BinCounts S h D} (B : BinConfig S h D hc) : Finset ℕ :=
  Finset.univ.biUnion (fun q : {q : ℕ // q ∈ allBins S h D} => (B q).1)

lemma configElem_mem_bin {hc : BinCounts S h D} (B : BinConfig S h D hc)
    (t : Fin (totalCount S h D hc)) :
    configElem S h D B t ∈ (B ⟨rankBin S h D hc t, rankBin_mem_allBins S h D hc t⟩).1 := by
  have hgen : ∀ (l : List ℕ) (f g : ℕ → List ℕ),
      (∀ q ∈ l, (f q).length = (g q).length) →
      (∀ q ∈ l, ∀ x ∈ f q, ∀ y ∈ g q,
        y = q ∧ (∀ hq : q ∈ allBins S h D, x ∈ (B ⟨q, hq⟩).1)) →
      ∀ (i : ℕ) (hi : i < (l.flatMap f).length) (hi' : i < (l.flatMap g).length),
        ∀ hq : (l.flatMap g)[i] ∈ allBins S h D,
          (l.flatMap f)[i] ∈ (B ⟨(l.flatMap g)[i], hq⟩).1 := by
    intro l f g hlen hprop
    induction l with
    | nil => intro i hi; simp at hi
    | cons a tl ih =>
      intro i hi hi' hq
      have hi_app : i < (f a ++ tl.flatMap f).length := by simpa [List.flatMap_cons] using hi
      have hi'_app : i < (g a ++ tl.flatMap g).length := by simpa [List.flatMap_cons] using hi'
      have hla := hlen a List.mem_cons_self
      by_cases hlt : i < (f a).length
      · have hlt' : i < (g a).length := by omega
        have hEqf : (List.flatMap f (a :: tl))[i]'hi = (f a)[i]'hlt := by
          simp only [List.flatMap_cons]; exact List.getElem_append_left hlt
        have hEqg : (List.flatMap g (a :: tl))[i]'hi' = (g a)[i]'hlt' := by
          simp only [List.flatMap_cons]; exact List.getElem_append_left hlt'
        have hx := List.getElem_mem hlt
        have hy := List.getElem_mem hlt'
        have ⟨hyEq, hxmem⟩ := hprop a List.mem_cons_self _ hx _ hy
        have hq' : a ∈ allBins S h D := by rwa [← hyEq, ← hEqg]
        have hspec := hxmem hq'
        rw [hEqf, binConfig_val_congr B (q₂ := ⟨a, hq'⟩) (hEqg.trans hyEq)]
        exact hspec
      · have hge : (f a).length ≤ i := Nat.le_of_not_lt hlt
        have hge' : (g a).length ≤ i := by omega
        have hi_tl : i - (f a).length < (tl.flatMap f).length := by
          rw [List.length_append] at hi_app; omega
        have hi'_tl : i - (g a).length < (tl.flatMap g).length := by
          rw [List.length_append] at hi'_app; omega
        have hEqf : (List.flatMap f (a :: tl))[i]'hi = (tl.flatMap f)[i - (f a).length]'hi_tl := by
          simp only [List.flatMap_cons]; exact List.getElem_append_right hge
        have hEqg : (List.flatMap g (a :: tl))[i]'hi' = (tl.flatMap g)[i - (g a).length]'hi'_tl := by
          simp only [List.flatMap_cons]; exact List.getElem_append_right hge'
        have hq_tl : (tl.flatMap g)[i - (g a).length]'hi'_tl ∈ allBins S h D := by rwa [← hEqg]
        have hres := ih
          (fun q hqm => hlen q (List.mem_cons_of_mem _ hqm))
          (fun q hqm => hprop q (List.mem_cons_of_mem _ hqm))
          (i - (g a).length) (by omega) hi'_tl hq_tl
        rw [hEqf, binConfig_val_congr B (q₂ := ⟨(tl.flatMap g)[i - (g a).length]'hi'_tl, hq_tl⟩) hEqg]
        have hsub : i - (f a).length = i - (g a).length := by omega
        simpa only [hsub] using hres
  have hlen1 : t.1 < (configElemList S h D B).length := by rw [configElemList_length]; exact t.2
  have hlen2 : t.1 < (rankBinList S h D hc).length := by rw [rankBinList_length]; exact t.2
  exact hgen (sortedBins S h D)
    (fun q => if hq : q ∈ allBins S h D then (B ⟨q, hq⟩).1.sort (· ≥ ·) else [])
    (fun q => if hq : q ∈ allBins S h D then List.replicate (hc ⟨q, hq⟩) q else [])
    (fun q _ => by split_ifs with hq <;> simp [binConfig_card_eq])
    (fun q _ x hx y hy => by
      split_ifs at hx with hq
      · split_ifs at hy
        exact ⟨(List.mem_replicate.mp hy).2, fun _ => (Finset.mem_sort _).mp hx⟩
      · simp at hx)
    t.1 hlen1 hlen2 (rankBin_mem_allBins S h D hc t)

lemma configElemList_pairwise_gt (hD : 0 ≤ D) {hc : BinCounts S h D} (B : BinConfig S h D hc) :
    (configElemList S h D B).Pairwise (· > ·) := by
  unfold configElemList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro q _
    split_ifs with hq
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hge := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (B ⟨q, hq⟩).1 (· ≥ ·)) i j hi hj hij
      have hne := List.pairwise_iff_getElem.mp (Finset.sort_nodup (B ⟨q, hq⟩).1 (· ≥ ·)) i j hi hj hij
      exact lt_of_le_of_ne hge (Ne.symm hne)
    · exact List.Pairwise.nil
  · exact (sortedBins_pairwise_lt S h D).imp (fun {q₁ q₂} hlt a ha b hb => by
      split_ifs at ha with hq₁
      · split_ifs at hb with hq₂
        · have ha' : a ∈ logBin D q₁ := binConfig_subset B ⟨q₁, hq₁⟩ ((Finset.mem_sort _).mp ha)
          have hb' : b ∈ logBin D q₂ := binConfig_subset B ⟨q₂, hq₂⟩ ((Finset.mem_sort _).mp hb)
          exact logBin_gt_of_lt hD hlt ha' hb'
        · simp at hb
      · simp at ha)

lemma configElem_strictAnti (hD : 0 ≤ D) {hc : BinCounts S h D} (B : BinConfig S h D hc) :
    StrictAnti (configElem S h D B) := by
  intro t₁ t₂ hlt
  exact List.pairwise_iff_getElem.mp (configElemList_pairwise_gt S h D hD B)
    t₁.1 t₂.1 (by rw [configElemList_length]; exact t₁.2)
    (by rw [configElemList_length]; exact t₂.2) hlt

/-- Bijection `Fin (totalCount hc) ≃ configUnion B` given by `configElem B`. -/
noncomputable def configElemEquiv (hD : 0 ≤ D) {hc : BinCounts S h D} (B : BinConfig S h D hc) :
    Fin (totalCount S h D hc) ≃ configUnion S h D B := by
  refine Equiv.ofBijective
    (fun t => ⟨configElem S h D B t, Finset.mem_biUnion.mpr
      ⟨⟨rankBin S h D hc t, rankBin_mem_allBins S h D hc t⟩, Finset.mem_univ _,
        configElem_mem_bin S h D B t⟩⟩) ⟨?_, ?_⟩
  · intro t₁ t₂ heq
    exact (configElem_strictAnti S h D hD B).injective (congrArg Subtype.val heq)
  · intro ⟨a, ha⟩
    rcases Finset.mem_biUnion.mp ha with ⟨q, _, haq⟩
    have hmem : a ∈ configElemList S h D B := by
      unfold configElemList
      rw [List.mem_flatMap]
      refine ⟨q.1, (mem_sortedBins_iff S h D).mpr q.2, ?_⟩
      rw [dif_pos q.2, Finset.mem_sort]
      exact haq
    rcases List.getElem_of_mem hmem with ⟨i, hi, hiEq⟩
    exact ⟨⟨i, by rw [← configElemList_length S h D B]; exact hi⟩, Subtype.ext hiEq⟩

/-- Product weight of a rank-indexed word `θ : Fin (totalCount hc) → (Fin k → Bool)`. -/
noncomputable def rankWordWeight [NeZero r] (hc : BinCounts S h D)
    (θ : Fin (totalCount S h D hc) → (Fin k → Bool)) : ℝ :=
  ∏ t : Fin (totalCount S h D hc), S.μ (binStage S h D (rankBin S h D hc t)) (θ t)

lemma rankWordWeight_nonneg [NeZero r] (hc : BinCounts S h D)
    (θ : Fin (totalCount S h D hc) → (Fin k → Bool)) :
    0 ≤ rankWordWeight S h D hc θ :=
  Finset.prod_nonneg (fun _ _ => S.hμ_nonneg _ _)

/-- Rank-indexed equality predicate (FGK (5.20)):
`∑_t a_t (θ'(t) - θ(t)) ∈ diagSubspace k`. -/
def rankEq {hc : BinCounts S h D} (B : BinConfig S h D hc)
    (θ θ' : Fin (totalCount S h D hc) → (Fin k → Bool)) : Prop :=
  ∑ t : Fin (totalCount S h D hc),
    (configElem S h D B t : ℚ) • (boolToRat (θ' t) - boolToRat (θ t)) ∈ diagSubspace k

/-- Equivalence between `sumMoment` on `configUnion B` and the rank-indexed `(θ, θ')` sum. -/
lemma sumMoment_configUnion_eq [NeZero r] (hD : 1 < D) {hc : BinCounts S h D}
    (B : BinConfig S h D hc) (ε : ℝ) :
    sumMoment S (elemStage S h D) (configUnion S h D B) ε =
      ∑ θ : Fin (totalCount S h D hc) → (Fin k → Bool),
        rankWordWeight S h D hc θ *
          (∑ θ' : Fin (totalCount S h D hc) → (Fin k → Bool),
            if rankEq S h D B θ θ' then rankWordWeight S h D hc θ' else 0) ^ ε := by
  let e := configElemEquiv S h D (by linarith) B
  let eWord : (configUnion S h D B → (Fin k → Bool)) ≃
      (Fin (totalCount S h D hc) → (Fin k → Bool)) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  have hw_eq : ∀ ψ : configUnion S h D B → (Fin k → Bool),
      wordWeight S (elemStage S h D) (configUnion S h D B) ψ =
        rankWordWeight S h D hc (eWord ψ) := by
    intro ψ
    unfold wordWeight rankWordWeight
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    have hmem_bin := configElem_mem_bin S h D B t
    have hmem_log : configElem S h D B t ∈ logBin D (rankBin S h D hc t) :=
      binConfig_subset B ⟨rankBin S h D hc t, rankBin_mem_allBins S h D hc t⟩ hmem_bin
    have hst : elemStage S h D (e t).1 = binStage S h D (rankBin S h D hc t) :=
      elemStage_eq_binStage hD (rankBin_mem_allBins S h D hc t) hmem_log
    have hψ : eWord ψ t = ψ (e t) := by simp [eWord, Equiv.arrowCongr]
    rw [hst, hψ]
  have heq_iff : ∀ ψ ψ' : configUnion S h D B → (Fin k → Bool),
      wordClass (configUnion S h D B) ψ' = wordClass (configUnion S h D B) ψ ↔
        rankEq S h D B (eWord ψ) (eWord ψ') := by
    intro ψ ψ'
    unfold wordClass wordSum rankEq
    rw [Submodule.Quotient.eq, ← Finset.sum_sub_distrib, ← Equiv.sum_comp e]
    have hterm : ∀ t : Fin (totalCount S h D hc),
        ((e t).1 : ℚ) • boolToRat (ψ' (e t)) - ((e t).1 : ℚ) • boolToRat (ψ (e t)) =
          (configElem S h D B t : ℚ) • (boolToRat (eWord ψ' t) - boolToRat (eWord ψ t)) := by
      intro t
      have h1 : eWord ψ' t = ψ' (e t) := by simp [eWord, Equiv.arrowCongr]
      have h2 : eWord ψ t = ψ (e t) := by simp [eWord, Equiv.arrowCongr]
      rw [h1, h2, ← smul_sub]; rfl
    simp_rw [hterm]
  unfold sumMoment sumClassPMF
  rw [← Equiv.sum_comp eWord.symm]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  have hw1 : wordWeight S (elemStage S h D) (configUnion S h D B) (eWord.symm θ) =
      rankWordWeight S h D hc θ := by rw [hw_eq, Equiv.apply_symm_apply]
  rw [hw1]
  congr 2
  rw [← Equiv.sum_comp eWord.symm]
  refine Finset.sum_congr rfl (fun θ' _ => ?_)
  have hiff := heq_iff (eWord.symm θ) (eWord.symm θ')
  simp only [Equiv.apply_symm_apply] at hiff
  have hw2 : wordWeight S (elemStage S h D) (configUnion S h D B) (eWord.symm θ') =
      rankWordWeight S h D hc θ' := by rw [hw_eq, Equiv.apply_symm_apply]
  rw [hw2]
  simp only [hiff]

/-! ## Conditional deletion probability given bin counts -/

/-- Odds weight of a `BinConfig`: `∏_q subsetOdds (B_q)`. -/
noncomputable def configOdds {hc : BinCounts S h D} (B : BinConfig S h D hc) : ℝ :=
  ∏ q : {q : ℕ // q ∈ allBins S h D}, subsetOdds (B q).1

/-- Normalizer `∏_q Z_{J_q, hc q}`. -/
noncomputable def countsNorm (hc : BinCounts S h D) : ℝ :=
  ∏ q : {q : ℕ // q ∈ allBins S h D}, binZ (logBin D q.1) (hc q)

lemma sum_configOdds_eq_countsNorm (hc : BinCounts S h D) :
    ∑ B : BinConfig S h D hc, configOdds S h D B = countsNorm S h D hc := by
  unfold configOdds countsNorm
  rw [← Fintype.prod_sum (fun (q : {q : ℕ // q ∈ allBins S h D})
    (B : {B : Finset ℕ // B ∈ (logBin D q.1).powersetCard (hc q)}) => subsetOdds B.1)]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  unfold binZ
  exact Finset.sum_coe_sort ((logBin D q.1).powersetCard (hc q)) subsetOdds

lemma configOdds_nonneg (h2 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 2 ≤ a)
    {hc : BinCounts S h D} (B : BinConfig S h D hc) :
    0 ≤ configOdds S h D B :=
  Finset.prod_nonneg (fun q _ => subsetOdds_nonneg (fun a ha => h2 q.1 q.2 a (binConfig_subset B q ha)))

lemma countsNorm_pos (h2 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 2 ≤ a)
    {hc : BinCounts S h D} (hle : ∀ q, hc q ≤ (logBin D q.1).card) :
    0 < countsNorm S h D hc :=
  Finset.prod_pos (fun q _ => binZ_pos (h2 q.1 q.2) (hle q))

/-- Core deletion bound for a fixed pair `(θ, θ')` whose pivot ranks `τ : Fin s → Fin N`
have linearly independent difference vectors modulo `diagSubspace k`. -/
theorem cond_rankEq_prob_le (hD : 1 < D) (hh : 0 ≤ h)
    (hD_big : 8 ≤ D ^ (S.c (Fin.last r) + h))
    {hc : BinCounts S h D}
    (hgood : ∀ q : {q : ℕ // q ∈ allBins S h D}, 2 * hc q ≤ (logBin D q.1).card)
    {θ θ' : Fin (totalCount S h D hc) → (Fin k → Bool)}
    {s : ℕ} (τ : Fin s → Fin (totalCount S h D hc))
    (hτ_strict : StrictMono τ)
    (hτ_indep : LinearIndependent ℚ (fun i : Fin s =>
      (Submodule.Quotient.mk (boolToRat (θ' (τ i)) - boolToRat (θ (τ i))) :
        (Fin k → ℚ) ⧸ diagSubspace k))) :
    (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then
        configOdds S h D B / countsNorm S h D hc else 0) ≤
      ∏ q : {q : ℕ // q ∈ allBins S h D},
        (36 * (hc q : ℝ) / (D * Real.exp (-(q.1 : ℝ)))) ^
          (Finset.univ.filter (fun i : Fin s => rankBin S h D hc (τ i) = q.1)).card := by
  have hlo : ∀ q ∈ allBins S h D, 8 ≤ D * Real.exp (-((q + 1 : ℕ) : ℝ)) := by
    intro q hq
    rcases mem_allBins_iff.mp hq with ⟨j, hj⟩
    have hq_spec := (mem_stageBins_iff hD hh).mp hj
    have hc_le : S.c (Fin.last r) ≤ S.c j.succ := flag_c_antitone S (Fin.le_last _)
    have hpow_le : D ^ (S.c (Fin.last r) + h) ≤ D ^ (S.c j.succ + h) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hD) (by linarith)
    exact le_trans hD_big (le_trans hpow_le hq_spec.1)
  have h2 : ∀ q ∈ allBins S h D, ∀ a ∈ logBin D q, 2 ≤ a :=
    fun q hq => (logBin_bounds (hlo q hq)).2.1
  let m : BinCounts S h D :=
    fun q => (Finset.univ.filter (fun i : Fin s => rankBin S h D hc (τ i) = q.1)).card
  have hm_le : ∀ q, m q ≤ hc q := by
    intro q
    rw [← card_rankBin_eq S h D hc q]
    have hcard_img : ((Finset.univ.filter (fun i : Fin s =>
        rankBin S h D hc (τ i) = q.1)).image τ).card = m q :=
      Finset.card_image_of_injective _ hτ_strict.injective
    rw [← hcard_img]
    apply Finset.card_le_card
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  let hcRem : BinCounts S h D := fun q => hc q - m q
  let pivSet (B : BinConfig S h D hc) (q : {q : ℕ // q ∈ allBins S h D}) : Finset ℕ :=
    (Finset.univ.filter (fun i : Fin s => rankBin S h D hc (τ i) = q.1)).image
      (fun i => configElem S h D B (τ i))
  have hpiv_sub : ∀ (B : BinConfig S h D hc) q, pivSet B q ⊆ (B q).1 := by
    intro B q a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hEq : rankBin S h D hc (τ i) = q.1 := (Finset.mem_filter.mp hi).2
    have hmem := configElem_mem_bin S h D B (τ i)
    rwa [binConfig_val_congr B (q₂ := q) hEq] at hmem
  have hpiv_card : ∀ (B : BinConfig S h D hc) q, (pivSet B q).card = m q := fun B q =>
    Finset.card_image_of_injective _
      ((configElem_strictAnti S h D (by linarith) B).injective.comp hτ_strict.injective)
  let delMap (B : BinConfig S h D hc) : BinConfig S h D hcRem := fun q =>
    ⟨(B q).1 \ pivSet B q,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans (binConfig_subset B q), by
        rw [Finset.card_sdiff_of_subset (hpiv_sub B q), binConfig_card_eq B q, hpiv_card B q]⟩⟩
  have hdel_inj : Set.InjOn delMap {B : BinConfig S h D hc | rankEq S h D B θ θ'} := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hnonpiv_eq : ∀ t : Fin (totalCount S h D hc),
        (∀ i : Fin s, τ i ≠ t) → configElem S h D B₁ t = configElem S h D B₂ t := by
      intro t hnot
      set q : {q : ℕ // q ∈ allBins S h D} := ⟨rankBin S h D hc t, rankBin_mem_allBins S h D hc t⟩
      let Snon : Finset (Fin (totalCount S h D hc)) :=
        Finset.univ.filter (fun u => rankBin S h D hc u = q.1 ∧ ∀ i : Fin s, τ i ≠ u)
      have himg : ∀ B : BinConfig S h D hc,
          Snon.image (configElem S h D B) = (delMap B q).1 := by
        intro B
        ext a
        simp only [Finset.mem_image, Snon, Finset.mem_filter, Finset.mem_univ, true_and,
          delMap, Finset.mem_sdiff, pivSet]
        constructor
        · rintro ⟨u, ⟨huq, hunot⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · have hm := configElem_mem_bin S h D B u
            rwa [binConfig_val_congr B (q₂ := q) huq] at hm
          · rintro ⟨i, _, hiEq⟩
            exact hunot i ((configElem_strictAnti S h D (by linarith) B).injective hiEq)
        · rintro ⟨haB, hanot⟩
          have haU : a ∈ configUnion S h D B := Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, haB⟩
          set u := (configElemEquiv S h D (by linarith) B).symm ⟨a, haU⟩
          have huEq : configElem S h D B u = a :=
            congrArg Subtype.val ((configElemEquiv S h D (by linarith) B).apply_symm_apply ⟨a, haU⟩)
          have huq : rankBin S h D hc u = q.1 := by
            have h1 := configElem_mem_bin S h D B u
            rw [huEq] at h1
            have hlog1 := binConfig_subset B ⟨rankBin S h D hc u, rankBin_mem_allBins S h D hc u⟩ h1
            have hlog2 := binConfig_subset B q haB
            by_contra hne
            exact Finset.disjoint_left.mp (logBin_disjoint (by linarith) hne) hlog1 hlog2
          refine ⟨u, ⟨huq, ?_⟩, huEq⟩
          intro i hi; apply hanot
          exact ⟨i, by rw [hi]; exact huq, by rw [hi, huEq]⟩
      have hsame_img : Snon.image (configElem S h D B₁) = Snon.image (configElem S h D B₂) := by
        rw [himg B₁, himg B₂, congrFun hEq q]
      have hcnt : ∀ (B : BinConfig S h D hc), ∀ u ∈ Snon,
          (Snon.filter (fun v => v < u)).card =
            ((Snon.image (configElem S h D B)).filter
              (fun a => configElem S h D B u < a)).card := by
        intro B u hu
        refine Finset.card_bij (fun v _ => configElem S h D B v) ?_ ?_ ?_
        · intro v hv; rw [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_image_of_mem _ hv.1, configElem_strictAnti S h D (by linarith) B hv.2⟩
        · intro _ _ _ _ heq; exact (configElem_strictAnti S h D (by linarith) B).injective heq
        · intro a ha; rw [Finset.mem_filter] at ha
          rcases Finset.mem_image.mp ha.1 with ⟨v, hv, rfl⟩
          refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩, rfl⟩
          by_contra hge; push Not at hge
          have := (configElem_strictAnti S h D (by linarith) B).antitone hge; omega
      have ht_mem : t ∈ Snon := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hnot⟩
      have hc1 := hcnt B₁ t ht_mem
      have hc2 := hcnt B₂ t ht_mem
      rw [← hsame_img] at hc2
      set M := Snon.image (configElem S h D B₁)
      have ha1 : configElem S h D B₁ t ∈ M := Finset.mem_image_of_mem _ ht_mem
      have ha2 : configElem S h D B₂ t ∈ M := by rw [hsame_img]; exact Finset.mem_image_of_mem _ ht_mem
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : M.filter (fun a => configElem S h D B₂ t < a) ⊂
            M.filter (fun a => configElem S h D B₁ t < a) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨configElem S h D B₂ t, Finset.mem_filter.mpr ⟨ha2, hlt⟩, by simp⟩
          · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, lt_trans hlt ha.2⟩
        have := Finset.card_lt_card hsub; omega
      · have hsub : M.filter (fun a => configElem S h D B₁ t < a) ⊂
            M.filter (fun a => configElem S h D B₂ t < a) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨configElem S h D B₁ t, Finset.mem_filter.mpr ⟨ha1, hgt⟩, by simp⟩
          · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, lt_trans hgt ha.2⟩
        have := Finset.card_lt_card hsub; omega
    have hpiv_eq : ∀ i : Fin s, configElem S h D B₁ (τ i) = configElem S h D B₂ (τ i) := by
      have hdiff : ∑ t : Fin (totalCount S h D hc),
          ((configElem S h D B₁ t : ℚ) - (configElem S h D B₂ t : ℚ)) •
            (boolToRat (θ' t) - boolToRat (θ t)) ∈ diagSubspace k := by
        have hsub := Submodule.sub_mem (diagSubspace k) hB₁ hB₂
        rw [← Finset.sum_sub_distrib] at hsub
        simpa only [sub_smul] using hsub
      have honly : ∑ t : Fin (totalCount S h D hc),
            ((configElem S h D B₁ t : ℚ) - (configElem S h D B₂ t : ℚ)) •
              (boolToRat (θ' t) - boolToRat (θ t)) =
          ∑ i : Fin s,
            ((configElem S h D B₁ (τ i) : ℚ) - (configElem S h D B₂ (τ i) : ℚ)) •
              (boolToRat (θ' (τ i)) - boolToRat (θ (τ i))) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ))]
        · rw [Finset.sum_image (fun i _ j _ heq => hτ_strict.injective heq)]
        · intro t _ hnot
          have hnt : ∀ i : Fin s, τ i ≠ t := fun i hi =>
            hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          rw [hnonpiv_eq t hnt, sub_self, zero_smul]
      rw [honly] at hdiff
      have huniq := pivot_solution_unique hτ_indep
        (R := -(∑ i : Fin s, (configElem S h D B₂ (τ i) : ℚ) •
          (boolToRat (θ' (τ i)) - boolToRat (θ (τ i)))))
        (x := fun i => configElem S h D B₁ (τ i))
        (y := fun i => configElem S h D B₂ (τ i))
        (by
          have h1 : (∑ i : Fin s, (configElem S h D B₁ (τ i) : ℚ) •
              (boolToRat (θ' (τ i)) - boolToRat (θ (τ i)))) +
            -(∑ i : Fin s, (configElem S h D B₂ (τ i) : ℚ) •
              (boolToRat (θ' (τ i)) - boolToRat (θ (τ i)))) =
            ∑ i : Fin s, ((configElem S h D B₁ (τ i) : ℚ) - (configElem S h D B₂ (τ i) : ℚ)) •
              (boolToRat (θ' (τ i)) - boolToRat (θ (τ i))) := by
            rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => (sub_smul _ _ _).symm)
          rw [h1]; exact hdiff)
        (by rw [add_neg_cancel]; exact Submodule.zero_mem _)
      exact congrFun huniq
    funext q; apply Subtype.ext
    have hpivEq : pivSet B₁ q = pivSet B₂ q := Finset.image_congr (fun i _ => hpiv_eq i)
    have hreconst : ∀ B : BinConfig S h D hc, (B q).1 = (delMap B q).1 ∪ pivSet B q :=
      fun B => (Finset.sdiff_union_of_subset (hpiv_sub B q)).symm
    rw [hreconst B₁, hreconst B₂, congrFun hEq q, hpivEq]
  let aMin : {q : ℕ // q ∈ allBins S h D} → ℕ :=
    fun q => Nat.floor (D * Real.exp (-((q.1 + 1 : ℕ) : ℝ))) + 1
  have hweight_le : ∀ B : BinConfig S h D hc,
      configOdds S h D B ≤
        (∏ q : {q : ℕ // q ∈ allBins S h D}, (oddsWeight (aMin q)) ^ (m q)) *
        configOdds S h D (delMap B) := by
    intro B
    unfold configOdds
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun q _ => subsetOdds_nonneg (fun a ha => h2 q.1 q.2 a (binConfig_subset B q ha)))
      (fun q _ => ?_)
    have hsplit : (B q).1 = (delMap B q).1 ∪ pivSet B q :=
      (Finset.sdiff_union_of_subset (hpiv_sub B q)).symm
    have hprod : subsetOdds (B q).1 = subsetOdds (delMap B q).1 * subsetOdds (pivSet B q) := by
      unfold subsetOdds; rw [hsplit, Finset.prod_union Finset.sdiff_disjoint]
    rw [hprod, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (subsetOdds_nonneg (fun a ha => h2 q.1 q.2 a (binConfig_subset (delMap B) q ha)))
    unfold subsetOdds
    calc ∏ a ∈ pivSet B q, oddsWeight a
        ≤ ∏ _a ∈ pivSet B q, oddsWeight (aMin q) := by
          refine Finset.prod_le_prod
            (fun a ha => le_of_lt (oddsWeight_pos (h2 q.1 q.2 a (binConfig_subset B q (hpiv_sub B q ha)))))
            (fun a ha => ?_)
          have ha_log : a ∈ logBin D q.1 := binConfig_subset B q (hpiv_sub B q ha)
          have hamin2 : 2 ≤ aMin q := by
            have : 8 ≤ Nat.floor (D * Real.exp (-((q.1 + 1 : ℕ) : ℝ))) := Nat.le_floor (hlo q.1 q.2)
            dsimp [aMin]; omega
          exact oddsWeight_anti hamin2 (Finset.mem_Ioc.mp ha_log).1
      _ = (oddsWeight (aMin q)) ^ (m q) := by rw [Finset.prod_const, hpiv_card B q]
  have hnorm_pos := countsNorm_pos S h D h2 (hc := hc) (fun q => by have := hgood q; omega)
  have hsum_num : (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then configOdds S h D B else 0) ≤
      (∏ q : {q : ℕ // q ∈ allBins S h D}, (oddsWeight (aMin q)) ^ (m q)) *
      countsNorm S h D hcRem := by
    calc (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then configOdds S h D B else 0)
        = ∑ B ∈ Finset.univ.filter (fun B => rankEq S h D B θ θ'), configOdds S h D B := by
          rw [Finset.sum_filter]
      _ ≤ ∑ B ∈ Finset.univ.filter (fun B => rankEq S h D B θ θ'),
            (∏ q, (oddsWeight (aMin q)) ^ (m q)) * configOdds S h D (delMap B) :=
          Finset.sum_le_sum (fun B _ => hweight_le B)
      _ = (∏ q, (oddsWeight (aMin q)) ^ (m q)) *
            ∑ B ∈ Finset.univ.filter (fun B => rankEq S h D B θ θ'),
              configOdds S h D (delMap B) := by rw [← Finset.mul_sum]
      _ ≤ (∏ q, (oddsWeight (aMin q)) ^ (m q)) *
            ∑ T : BinConfig S h D hcRem, configOdds S h D T := by
          apply mul_le_mul_of_nonneg_left _
            (Finset.prod_nonneg (fun q _ => pow_nonneg (le_of_lt (oddsWeight_pos (by
              have : 8 ≤ Nat.floor (D * Real.exp (-((q.1 + 1 : ℕ) : ℝ))) := Nat.le_floor (hlo q.1 q.2)
              dsimp [aMin]; omega))) _))
          have hsum_img : ∑ B ∈ Finset.univ.filter (fun B => rankEq S h D B θ θ'), configOdds S h D (delMap B) =
              ∑ T ∈ (Finset.univ.filter (fun B => rankEq S h D B θ θ')).image delMap, configOdds S h D T :=
            (Finset.sum_image (fun B₁ hB₁ B₂ hB₂ heq => hdel_inj (Finset.mem_filter.mp hB₁).2 (Finset.mem_filter.mp hB₂).2 heq)).symm
          rw [hsum_img]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun T _ _ => configOdds_nonneg S h D h2 T)
      _ = (∏ q, (oddsWeight (aMin q)) ^ (m q)) * countsNorm S h D hcRem := by
          rw [sum_configOdds_eq_countsNorm]
  have hdiv : (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then
        configOdds S h D B / countsNorm S h D hc else 0) =
      (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then configOdds S h D B else 0) /
        countsNorm S h D hc := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun B _ => by split_ifs <;> simp)
  rw [hdiv]
  calc (∑ B : BinConfig S h D hc, if rankEq S h D B θ θ' then configOdds S h D B else 0) /
        countsNorm S h D hc
      ≤ ((∏ q, (oddsWeight (aMin q)) ^ (m q)) * countsNorm S h D hcRem) / countsNorm S h D hc :=
        div_le_div_of_nonneg_right hsum_num (le_of_lt hnorm_pos)
    _ = ∏ q : {q : ℕ // q ∈ allBins S h D},
          ((oddsWeight (aMin q)) ^ (m q) *
            (binZ (logBin D q.1) (hc q - m q) / binZ (logBin D q.1) (hc q))) := by
        unfold countsNorm hcRem
        rw [mul_div_assoc, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    _ ≤ ∏ q : {q : ℕ // q ∈ allBins S h D},
          (36 * (hc q : ℝ) / (D * Real.exp (-(q.1 : ℝ)))) ^ (m q) := by
        refine Finset.prod_le_prod (fun q _ => ?_) (fun q _ => ?_)
        · have hw : 0 < oddsWeight (aMin q) := oddsWeight_pos (by
            have : 8 ≤ Nat.floor (D * Real.exp (-((q.1 + 1 : ℕ) : ℝ))) := Nat.le_floor (hlo q.1 q.2)
            dsimp [aMin]; omega)
          have hz1 : 0 < binZ (logBin D q.1) (hc q - m q) :=
            binZ_pos (h2 q.1 q.2) (by have := hgood q; omega)
          have hz2 : 0 < binZ (logBin D q.1) (hc q) :=
            binZ_pos (h2 q.1 q.2) (by have := hgood q; omega)
          positivity
        · exact logBin_deletion_bound (hlo q.1 q.2) (hm_le q) (hgood q)

end FixedCounts

end EqualSumsRandomSets
