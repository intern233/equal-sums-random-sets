import EqualSumsRandomSets.UpperCertTransfer.Ratios0
import EqualSumsRandomSets.UpperCertTransfer.Ratios1
import EqualSumsRandomSets.UpperCertTransfer.Ratios2
import EqualSumsRandomSets.UpperCertTransfer.Ratios3

namespace EqualSumsRandomSets

def ratiosTree : BTree (ℕ × ℕ × ℕ) :=
  .node (.node ratiosTree0 ratiosTree1) (.node ratiosTree2 ratiosTree3)

theorem checkRatiosAll_ok : BTree.all checkOneRatio ratiosTree = true := by
  simp only [ratiosTree, BTree.all, checkRatios0_ok, checkRatios1_ok, checkRatios2_ok, checkRatios3_ok, Bool.and_self]

def checkHistTree : ℕ → ℕ → BTree (ℕ × ℕ) → Bool
  | 0, h, .leaf (r0, r1) => checkOneHistWithTree ratiosTree h r0 r1
  | d + 1, base, .node l r =>
    checkHistTree d base l && checkHistTree d (base + 2 ^ d) r
  | _, _, _ => false

lemma checkHistTree_sound :
    ∀ (d base : ℕ) (t : BTree (ℕ × ℕ)),
      checkHistTree d base t = true →
      ∀ h, base ≤ h → h < base + 2 ^ d →
        ∃ r0 r1, checkOneHistWithTree ratiosTree h r0 r1 = true
  | 0, base, .leaf (r0, r1), hc, h, h1, h2 => by
    have heq : h = base := by omega
    subst heq; exact ⟨r0, r1, hc⟩
  | 0, _, .node _ _, hc, _, _, _ => by simp [checkHistTree] at hc
  | d + 1, _, .leaf _, hc, _, _, _ => by simp [checkHistTree] at hc
  | d + 1, base, .node l r, hc, h, h1, h2 => by
    simp only [checkHistTree, Bool.and_eq_true] at hc
    by_cases hlt : h < base + 2 ^ d
    · exact checkHistTree_sound d base l hc.1 h h1 hlt
    · exact checkHistTree_sound d (base + 2 ^ d) r hc.2 h (by omega) (by rw [pow_succ] at h2; omega)

end EqualSumsRandomSets
