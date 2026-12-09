import EqualSumsRandomSets.TypicalIntegers
import EqualSumsRandomSets.TypicalPerms
import EqualSumsRandomSets.TypicalPolys

/-!
# Typical-Object Transfers

Aggregator module re-exporting the unconditional upper-tail, tightness, small fractional
moment, and logarithmic expectation bounds for:

1. Hooley's `Δ(n)` on integers `1 ≤ n ≤ X` (plus the conditional lower bound under FGK Theorem 3),
   in `EqualSumsRandomSets.TypicalIntegers`;
2. Cycle-length divisor concentration `Δ_cyc(π)` on uniform permutations `π ∈ S_N`,
   in `EqualSumsRandomSets.TypicalPerms`;
3. Divisor concentration `Δ_q(f)` on monic degree-`N` polynomials over any finite field `Fq`,
   uniformly in `q ≥ 2`, in `EqualSumsRandomSets.TypicalPolys`.
-/
