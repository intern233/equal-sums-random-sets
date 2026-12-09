import EqualSumsRandomSets.PrefixTreeCore
import EqualSumsRandomSets.UpperCertLowRank.Master

/-!
# Unconditional Prefix-Tree Bounds

Instantiates `UniversalFifteenCapHyp` from `PrefixTreeCore` with the unconditional
machine-verified theorem `universal_coord_fifteen_cap` from `UpperCertLowRank.Master`,
yielding unconditional pointwise 15-projection prefix-tree budgets.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-- Unconditional proof of `UniversalFifteenCapHyp`, combining high-rank (`d ≥ 5`),
low-rank (`1 ≤ d ≤ 4`, all 32 rank-4 orbit chunks + ranks 1–3), and degenerate (`|X| ≤ 1`)
cases. -/
theorem universal_fifteen_cap_proved : UniversalFifteenCapHyp := by
  intro r a11 a12 a21 a22 b11 b12 b21 b22 hda1 hda2 hda hdb1 hdb2 hdb hdAB
    hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard p hp0 hp1
  exact universal_coord_fifteen_cap hda1 hda2 hda hdb1 hdb2 hdb hdAB
    hsAB hsA hsB hsa1 hsa2 hsb1 hsb2 hcard p hp0 hp1

/-- Unconditional pointwise prefix-tree budget at any active scale `0 ≤ s < sub.splitScale scale`. -/
theorem prefixTree_pointwise_budget {L : ℕ} {scale : Fin L → ℝ}
    (hpos : ∀ i, 0 < scale i) (hmono : StrictMono scale)
    {sub : PrefixTree L} (hV : sub.Valid scale) {s : ℝ} (hs : 0 ≤ s) (hact : s < sub.splitScale scale)
    (p : {f // f ∈ boolAffineForms ((PrefixTree.boundaryReps 7 sub).image (PrefixTree.projGt scale s))} → ℝ)
    (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    gBudget * (∑ k ∈ Finset.Icc 1 6, ∑ v : Fin k → Bool,
      if s < sub.nodeScale scale (vecToWord v) then priceCoeff k (bitsRev (vecToWord v)) else 0) +
      (1 / 5 : ℝ) * PrefixTree.subFifteenDeficit5 scale sub s p ≤ gBudget :=
  PrefixTree.pointwise_budget_at_scale universal_fifteen_cap_proved hpos hmono hV hs hact p hp0 hp1

end EqualSumsRandomSets
