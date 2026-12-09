import EqualSumsRandomSets.UpperCertLowRank.OrbitsData

/-!
# Fast Kernel-Decidable `B_4` Symmetry & Normalized Orbit Sweep (`Orbits4Common`)
-/

namespace EqualSumsRandomSets

def perm4Tuple : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 1, 3, 2)
  | 2 => (0, 2, 1, 3)
  | 3 => (0, 2, 3, 1)
  | 4 => (0, 3, 1, 2)
  | 5 => (0, 3, 2, 1)
  | 6 => (1, 0, 2, 3)
  | 7 => (1, 0, 3, 2)
  | 8 => (1, 2, 0, 3)
  | 9 => (1, 2, 3, 0)
  | 10 => (1, 3, 0, 2)
  | 11 => (1, 3, 2, 0)
  | 12 => (2, 0, 1, 3)
  | 13 => (2, 0, 3, 1)
  | 14 => (2, 1, 0, 3)
  | 15 => (2, 1, 3, 0)
  | 16 => (2, 3, 0, 1)
  | 17 => (2, 3, 1, 0)
  | 18 => (3, 0, 1, 2)
  | 19 => (3, 0, 2, 1)
  | 20 => (3, 1, 0, 2)
  | 21 => (3, 1, 2, 0)
  | 22 => (3, 2, 0, 1)
  | 23 => (3, 2, 1, 0)
  | _ => (0, 1, 2, 3)

def bit4 (v : ℕ) : ℕ → ℕ
  | 0 => v % 2
  | 1 => (v / 2) % 2
  | 2 => (v / 4) % 2
  | _ => v / 8

def pow2_16 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | _ => 32768

def applySymm4Loop (p0 p1 p2 p3 t0 t1 t2 t3 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, v, m, acc =>
    if m == 0 then acc
    else
      let acc' :=
        if m % 2 == 1 then
          let b0 := (bit4 v p0 + t0) % 2
          let b1 := (bit4 v p1 + t1) % 2
          let b2 := (bit4 v p2 + t2) % 2
          let b3 := (bit4 v p3 + t3) % 2
          acc + pow2_16 (b0 + 2 * b1 + 4 * b2 + 8 * b3)
        else acc
      applySymm4Loop p0 p1 p2 p3 t0 t1 t2 t3 k (v + 1) (m / 2) acc'

def applySymm4 (pIdx tr mask : ℕ) : ℕ :=
  let (p0, p1, p2, p3) := perm4Tuple pIdx
  applySymm4Loop p0 p1 p2 p3 (tr % 2) ((tr / 2) % 2) ((tr / 4) % 2) (tr / 8) 16 0 mask 0

/-- Sweep all masks of the form `m + lower(rem)` where `lower(rem) < 2^rem`, verifying that every
normalized mask (`5 ≤ pop ∧ 1 ≤ c0 ≤ c1 ≤ c2 ≤ c3 ∧ 2 * c3 ≤ pop`) matches the head witness
`(repIdx, pIdx, tr)` with `repIdx < 371`, `pIdx < 24`, `tr < 16`, and `applySymm4 pIdx tr rep = m`. -/
def sweepNorm4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (List (ℕ × ℕ × ℕ))
  | 0, m, pop, c0, c1, c2, c3, wits =>
    if 5 ≤ pop && 1 ≤ c0 && c0 ≤ c1 && c1 ≤ c2 && c2 ≤ c3 && 2 * c3 ≤ pop then
      match wits with
      | (repIdx, pIdx, tr) :: rest =>
        let rep := (BTree.getMSB 9 rep4Tree repIdx).1
        if rep != 0 && pIdx < 24 && tr < 16 && applySymm4 pIdx tr rep == m then some rest
        else none
      | [] => none
    else some wits
  | rem + 1, m, pop, c0, c1, c2, c3, wits =>
    if pop + rem + 1 < 5 || 2 * c3 > 16 || 2 * c3 > pop + rem + 1 ||
       c0 > c1 + rem + 1 || c1 > c2 + rem + 1 || c2 > c3 + rem + 1 then
      some wits
    else
      match sweepNorm4 rem m pop c0 c1 c2 c3 wits with
      | none => none
      | some wits1 =>
        let v := rem
        sweepNorm4 rem (m + pow2_16 v) (pop + 1)
          (c0 + v % 2) (c1 + (v / 2) % 2) (c2 + (v / 4) % 2) (c3 + v / 8) wits1

end EqualSumsRandomSets
