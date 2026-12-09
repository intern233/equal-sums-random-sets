import EqualSumsRandomSets.SubflagElimination

/-!
# Rooted Binary Renewal Forest: Combinatorics and Adapted Integral Basis

Formalizes the `(n, m)` rooted binary renewal forest from the manuscript (pp. 8–11, 33–34)
and `forest_lattice.md`:
- `n` trees rooted at decision times `0, 1, …, n - 1`, horizon `T ≥ 1`.
- Each decision vertex at remaining budget `u = T - t ≥ 1` branches into a long child
  at budget `u - n` (`time + n`) and a short child at budget `u - m` (`time + m`), stopping
  when budget reaches `0` (`time ≥ T`).
- Inductive types `TreeLeaf n m u` and `TreeNode n m u` provide structural recursion for
  all tree functions, automatic `DecidableEq`, clean `Fintype` instances, the Perron
  exponential leaf-count lower bound `forestLeafCard_ge_pow`, and the explicit difference
  formulas proving `forestBasis_linearIndependent` and all `FlagSystem` / `IntegralAdaptedBasis`
  properties.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Inductive `TreeLeaf` and `TreeNode` types and `Fintype` instances -/

/-- Stopped paths (leaves) in a single `(n, m)` renewal tree with remaining budget `u`. -/
inductive TreeLeaf (n m : ℕ) : ℕ → Type
  | stop : TreeLeaf n m 0
  | long {u : ℕ} : TreeLeaf n m (u + 1 - n) → TreeLeaf n m (u + 1)
  | short {u : ℕ} : TreeLeaf n m (u + 1 - m) → TreeLeaf n m (u + 1)
  deriving DecidableEq

/-- Internal decision vertices in a single `(n, m)` renewal tree with remaining budget `u`. -/
inductive TreeNode (n m : ℕ) : ℕ → Type
  | here {u : ℕ} : TreeNode n m (u + 1)
  | goLong {u : ℕ} : TreeNode n m (u + 1 - n) → TreeNode n m (u + 1)
  | goShort {u : ℕ} : TreeNode n m (u + 1 - m) → TreeNode n m (u + 1)
  deriving DecidableEq

/-- `TreeLeaf n m 0 ≃ Unit`. -/
def treeLeafZeroEquiv (n m : ℕ) : TreeLeaf n m 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => .stop
  left_inv := fun x => by cases x; rfl
  right_inv := fun () => rfl

/-- `TreeLeaf n m (u + 1) ≃ TreeLeaf n m (u + 1 - n) ⊕ TreeLeaf n m (u + 1 - m)`. -/
def treeLeafSuccEquiv (n m u : ℕ) :
    TreeLeaf n m (u + 1) ≃ TreeLeaf n m (u + 1 - n) ⊕ TreeLeaf n m (u + 1 - m) where
  toFun
    | .long x => Sum.inl x
    | .short x => Sum.inr x
  invFun
    | Sum.inl x => .long x
    | Sum.inr x => .short x
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun s => by cases s <;> rfl

/-- `TreeNode n m 0 ≃ Empty`. -/
def treeNodeZeroEquiv (n m : ℕ) : TreeNode n m 0 ≃ Empty where
  toFun := fun v => nomatch v
  invFun := fun e => Empty.elim e
  left_inv := fun v => nomatch v
  right_inv := fun e => Empty.elim e

/-- `TreeNode n m (u + 1) ≃ Unit ⊕ (TreeNode n m (u + 1 - n) ⊕ TreeNode n m (u + 1 - m))`. -/
def treeNodeSuccEquiv (n m u : ℕ) :
    TreeNode n m (u + 1) ≃
      Unit ⊕ (TreeNode n m (u + 1 - n) ⊕ TreeNode n m (u + 1 - m)) where
  toFun
    | .here => Sum.inl ()
    | .goLong v => Sum.inr (Sum.inl v)
    | .goShort v => Sum.inr (Sum.inr v)
  invFun
    | Sum.inl () => .here
    | Sum.inr (Sum.inl v) => .goLong v
    | Sum.inr (Sum.inr v) => .goShort v
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun s => by rcases s with ⟨⟩ | (v | v) <;> rfl

/-- Explicit `Fintype` instance on `TreeLeaf n m u` (given `1 ≤ m < n`). -/
def fintypeTreeLeaf (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ∀ u, Fintype (TreeLeaf n m u)
  | 0 => Fintype.ofEquiv Unit (treeLeafZeroEquiv n m).symm
  | u + 1 =>
    @Fintype.ofEquiv _ _
      (@instFintypeSum _ _
        (fintypeTreeLeaf n m hm hmn (u + 1 - n))
        (fintypeTreeLeaf n m hm hmn (u + 1 - m)))
      (treeLeafSuccEquiv n m u).symm
termination_by u => u
decreasing_by all_goals omega

/-- Explicit `Fintype` instance on `TreeNode n m u` (given `1 ≤ m < n`). -/
def fintypeTreeNode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ∀ u, Fintype (TreeNode n m u)
  | 0 => Fintype.ofEquiv Empty (treeNodeZeroEquiv n m).symm
  | u + 1 =>
    @Fintype.ofEquiv _ _
      (@instFintypeSum _ _ _
        (@instFintypeSum _ _
          (fintypeTreeNode n m hm hmn (u + 1 - n))
          (fintypeTreeNode n m hm hmn (u + 1 - m))))
      (treeNodeSuccEquiv n m u).symm
termination_by u => u
decreasing_by all_goals omega

/-- Leaves of the `n`-tree forest at horizon `T`. -/
abbrev ForestLeaf (n m T : ℕ) :=
  Σ r : Fin n, TreeLeaf n m (T - r.1)

/-- Internal decision vertices of the `n`-tree forest at horizon `T`. -/
abbrev ForestNode (n m T : ℕ) :=
  Σ r : Fin n, TreeNode n m (T - r.1)

/-- Explicit `Fintype` on `ForestLeaf n m T`. -/
@[instance_reducible]
def fintypeForestLeaf (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) : Fintype (ForestLeaf n m T) :=
  letI := fun (r : Fin n) => fintypeTreeLeaf n m hm hmn (T - r.1)
  Sigma.instFintype

/-- Explicit `Fintype` on `ForestNode n m T`. -/
@[instance_reducible]
def fintypeForestNode (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) : Fintype (ForestNode n m T) :=
  letI := fun (r : Fin n) => fintypeTreeNode n m hm hmn (T - r.1)
  Sigma.instFintype

/-- Number of stopped paths (rows) in the `(n, m)` forest at horizon `T`. -/
def forestLeafCard (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ℕ :=
  @Fintype.card (ForestLeaf n m T) (fintypeForestLeaf n m T hm hmn)

/-- Number of internal decision vertices in the `(n, m)` forest at horizon `T`. -/
def forestNodeCard (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ℕ :=
  @Fintype.card (ForestNode n m T) (fintypeForestNode n m T hm hmn)

/-! ## 2. Leaf-count recurrence and Perron exponential lower bound -/

lemma card_treeLeaf_zero (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    @Fintype.card (TreeLeaf n m 0) (fintypeTreeLeaf n m hm hmn 0) = 1 := by
  rw [@Fintype.card_congr _ _ (fintypeTreeLeaf n m hm hmn 0) _ (treeLeafZeroEquiv n m),
      Fintype.card_unit]

lemma card_treeLeaf_succ (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (u : ℕ) :
    @Fintype.card (TreeLeaf n m (u + 1)) (fintypeTreeLeaf n m hm hmn (u + 1)) =
      @Fintype.card (TreeLeaf n m (u + 1 - n)) (fintypeTreeLeaf n m hm hmn (u + 1 - n)) +
      @Fintype.card (TreeLeaf n m (u + 1 - m)) (fintypeTreeLeaf n m hm hmn (u + 1 - m)) := by
  have h1 := @Fintype.card_congr _ _ (fintypeTreeLeaf n m hm hmn (u + 1))
    (@instFintypeSum _ _ (fintypeTreeLeaf n m hm hmn (u + 1 - n))
      (fintypeTreeLeaf n m hm hmn (u + 1 - m)))
    (treeLeafSuccEquiv n m u)
  rw [h1]
  exact @Fintype.card_sum _ _ (fintypeTreeLeaf n m hm hmn (u + 1 - n))
    (fintypeTreeLeaf n m hm hmn (u + 1 - m))

lemma card_treeLeaf_pos (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ u, 1 ≤ @Fintype.card (TreeLeaf n m u) (fintypeTreeLeaf n m hm hmn u)
  | 0 => by rw [card_treeLeaf_zero]
  | u + 1 => by
    rw [card_treeLeaf_succ]
    have h1 := card_treeLeaf_pos n m hm hmn (u + 1 - n)
    omega
termination_by u => u
decreasing_by omega

lemma card_treeLeaf_ge_pow (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam_poly : lam ^ n ≤ 1 + lam ^ (n - m)) :
    ∀ u : ℕ, lam ^ u / lam ^ n ≤
      (@Fintype.card (TreeLeaf n m u) (fintypeTreeLeaf n m hm hmn u) : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have hden_pos : 0 < lam ^ n := pow_pos hlam_pos n
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u ≤ n
    · have h1 : lam ^ u / lam ^ n ≤ 1 := by
        rw [div_le_one hden_pos]; exact pow_le_pow_right₀ hlam1 hu
      have h2 : (1 : ℝ) ≤ (@Fintype.card (TreeLeaf n m u) (fintypeTreeLeaf n m hm hmn u) : ℝ) := by
        exact_mod_cast card_treeLeaf_pos n m hm hmn u
      linarith
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
      rw [card_treeLeaf_succ, Nat.cast_add]
      have hL := ih (u' + 1 - n) (by omega)
      have hS := ih (u' + 1 - m) (by omega)
      have hsub : u' + 1 - m = (u' + 1 - n) + (n - m) := by omega
      have hadd : (u' + 1 - n) + n = u' + 1 := by omega
      calc lam ^ (u' + 1) / lam ^ n
          = lam ^ (u' + 1 - n) * lam ^ n / lam ^ n := by rw [← pow_add, hadd]
        _ ≤ lam ^ (u' + 1 - n) * (1 + lam ^ (n - m)) / lam ^ n := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul_of_nonneg_left hlam_poly (by positivity)
        _ = lam ^ (u' + 1 - n) / lam ^ n + lam ^ (u' + 1 - m) / lam ^ n := by
            rw [hsub, pow_add]; ring
        _ ≤ _ := add_le_add hL hS

/-- Exponential lower bound on the number of rows `K_T` of the `(n, m)` forest. -/
theorem forestLeafCard_ge_pow (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam_poly : lam ^ n ≤ 1 + lam ^ (n - m)) :
    (1 / lam ^ n) * lam ^ T ≤ (forestLeafCard n m T hm hmn : ℝ) := by
  have hsum : forestLeafCard n m T hm hmn =
      ∑ r : Fin n, @Fintype.card (TreeLeaf n m (T - r.1)) (fintypeTreeLeaf n m hm hmn (T - r.1)) := by
    let _ : ∀ r : Fin n, Fintype (TreeLeaf n m (T - r.1)) := fun r => fintypeTreeLeaf n m hm hmn (T - r.1)
    unfold forestLeafCard fintypeForestLeaf
    exact Fintype.card_sigma
  let r0 : Fin n := ⟨0, by omega⟩
  have hge0 : @Fintype.card (TreeLeaf n m T) (fintypeTreeLeaf n m hm hmn T) ≤
      forestLeafCard n m T hm hmn := by
    rw [hsum]
    have hmem := Finset.single_le_sum
      (f := fun r : Fin n =>
        @Fintype.card (TreeLeaf n m (T - r.1)) (fintypeTreeLeaf n m hm hmn (T - r.1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r0)
    simpa [r0] using hmem
  have h0 := card_treeLeaf_ge_pow n m hm hmn hlam1 hlam_poly T
  have hrew : (1 / lam ^ n) * lam ^ T = lam ^ T / lam ^ n := by ring
  rw [hrew]
  exact le_trans h0 (by exact_mod_cast hge0)

/-! ## 3. Node budgets, roles, short-edge indicators, and test leaves -/

/-- Remaining budget `u_v ≥ 1` of an internal node `v` inside a `u`-tree. -/
def treeNodeBudget {n m : ℕ} : ∀ {u : ℕ}, TreeNode n m u → ℕ
  | u + 1, .here => u + 1
  | _, .goLong vL => treeNodeBudget vL
  | _, .goShort vS => treeNodeBudget vS

lemma treeNodeBudget_pos {n m : ℕ} : ∀ {u : ℕ} (v : TreeNode n m u), 1 ≤ treeNodeBudget v
  | u + 1, .here => by change 1 ≤ u + 1; omega
  | _, .goLong vL => treeNodeBudget_pos vL
  | _, .goShort vS => treeNodeBudget_pos vS

lemma treeNodeBudget_le {n m : ℕ} : ∀ {u : ℕ} (v : TreeNode n m u), treeNodeBudget v ≤ u
  | _, .here => le_rfl
  | _, .goLong vL => le_trans (treeNodeBudget_le vL) (Nat.sub_le _ _)
  | _, .goShort vS => le_trans (treeNodeBudget_le vS) (Nat.sub_le _ _)

/-- Decision time `t(v) = T - budget(v) < T` of an internal node in the forest. -/
def forestNodeTime {n m T : ℕ} (v : ForestNode n m T) : ℕ :=
  T - treeNodeBudget v.2

lemma forestNodeTime_lt {n m T : ℕ} (v : ForestNode n m T) : forestNodeTime v < T := by
  have hpos := treeNodeBudget_pos v.2
  have hle := treeNodeBudget_le v.2
  unfold forestNodeTime; omega

/-- Position role of a vertex in its tree: root, long child `A`, or short child `B`. -/
inductive NodeRole
  | root
  | longChild
  | shortChild
  deriving DecidableEq, Repr

/-- Role of an internal node `v` inside a `u`-tree, given the role of the tree's root. -/
def treeNodeRole {n m : ℕ} : ∀ {u : ℕ}, NodeRole → TreeNode n m u → NodeRole
  | _, rRoot, .here => rRoot
  | _, _, .goLong vL => treeNodeRole .longChild vL
  | _, _, .goShort vS => treeNodeRole .shortChild vS

/-- Role of an internal node in the forest (roots of the `n` trees have role `.root`). -/
def forestNodeRole {n m T : ℕ} (v : ForestNode n m T) : NodeRole :=
  treeNodeRole .root v.2

/-- Short-edge indicator `b_v(x)`: `true` iff stopped path `x` passes through `v` and takes
the short branch at `v`. -/
def treeShortInd {n m : ℕ} : ∀ {u : ℕ}, TreeNode n m u → TreeLeaf n m u → Bool
  | _, .here, .long _ => false
  | _, .here, .short _ => true
  | _, .goLong vL, .long xL => treeShortInd vL xL
  | _, .goLong _, .short _ => false
  | _, .goShort _, .long _ => false
  | _, .goShort vS, .short xS => treeShortInd vS xS

/-- Always-long stopped path in a `u`-tree. -/
def treeAllLong (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ∀ u : ℕ, TreeLeaf n m u
  | 0 => .stop
  | u + 1 => .long (treeAllLong n m hm hmn (u + 1 - n))
termination_by u => u
decreasing_by omega

/-- Test leaf taking the ancestors to `v`, then the `long` branch at `v`, then all-long. -/
def treeLongAt (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ}, TreeNode n m u → TreeLeaf n m u
  | u + 1, .here => .long (treeAllLong n m hm hmn (u + 1 - n))
  | _, .goLong vL => .long (treeLongAt n m hm hmn vL)
  | _, .goShort vS => .short (treeLongAt n m hm hmn vS)

/-- Test leaf taking the ancestors to `v`, then the `short` branch at `v`, then all-long. -/
def treeShortAt (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ}, TreeNode n m u → TreeLeaf n m u
  | u + 1, .here => .short (treeAllLong n m hm hmn (u + 1 - m))
  | _, .goLong vL => .long (treeShortAt n m hm hmn vL)
  | _, .goShort vS => .short (treeShortAt n m hm hmn vS)

lemma treeShortInd_allLong (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ} (v : TreeNode n m u),
      treeShortInd v (treeAllLong n m hm hmn u) = false
  | _, .here => by unfold treeAllLong treeShortInd; rfl
  | _, .goLong vL => by unfold treeAllLong treeShortInd; exact treeShortInd_allLong n m hm hmn vL
  | _, .goShort _ => by unfold treeAllLong treeShortInd; rfl

lemma treeShortInd_shortAt_self (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ} (v : TreeNode n m u),
      treeShortInd v (treeShortAt n m hm hmn v) = true
  | _, .here => rfl
  | _, .goLong vL => treeShortInd_shortAt_self n m hm hmn vL
  | _, .goShort vS => treeShortInd_shortAt_self n m hm hmn vS

lemma treeShortInd_longAt_self (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ} (v : TreeNode n m u),
      treeShortInd v (treeLongAt n m hm hmn v) = false
  | _, .here => rfl
  | _, .goLong vL => treeShortInd_longAt_self n m hm hmn vL
  | _, .goShort vS => treeShortInd_longAt_self n m hm hmn vS

/-- Every other node `w ≠ v` has identical short-edge indicator on `shortAt v` and `longAt v`. -/
lemma treeShortInd_shortAt_eq_longAt_of_ne (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∀ {u : ℕ} (v w : TreeNode n m u), w ≠ v →
      treeShortInd w (treeShortAt n m hm hmn v) =
      treeShortInd w (treeLongAt n m hm hmn v)
  | _, .here, .here, hne => absurd rfl hne
  | _, .here, .goLong wL, _ => (treeShortInd_allLong n m hm hmn wL).symm
  | _, .here, .goShort wS, _ => treeShortInd_allLong n m hm hmn wS
  | _, .goLong _, .here, _ => rfl
  | _, .goLong vL, .goLong wL, hne =>
      treeShortInd_shortAt_eq_longAt_of_ne n m hm hmn vL wL (fun h => hne (by rw [h]))
  | _, .goLong _, .goShort _, _ => rfl
  | _, .goShort _, .here, _ => rfl
  | _, .goShort _, .goLong _, _ => rfl
  | _, .goShort vS, .goShort wS, hne =>
      treeShortInd_shortAt_eq_longAt_of_ne n m hm hmn vS wS (fun h => hne (by rw [h]))

/-- Distinct leaves in the same tree are separated by some internal node's short-edge indicator. -/
lemma treeShortInd_sep {n m : ℕ} :
    ∀ {u : ℕ} (x y : TreeLeaf n m u), x ≠ y →
      ∃ v : TreeNode n m u, treeShortInd v x ≠ treeShortInd v y
  | _, .stop, .stop, hne => absurd rfl hne
  | _, .long _, .short _, _ => ⟨.here, by simp [treeShortInd]⟩
  | _, .short _, .long _, _ => ⟨.here, by simp [treeShortInd]⟩
  | _, .long xL, .long yL, hne => by
      obtain ⟨vL, hvL⟩ := treeShortInd_sep xL yL (fun h => hne (by rw [h]))
      exact ⟨.goLong vL, hvL⟩
  | _, .short xS, .short yS, hne => by
      obtain ⟨vS, hvS⟩ := treeShortInd_sep xS yS (fun h => hne (by rw [h]))
      exact ⟨.goShort vS, hvS⟩

/-! ## 4. Embedding into `Fin k`, adapted basis, and flag subspaces -/

/-- Canonical enumeration of forest leaves. -/
noncomputable def forestLeafEquiv (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fin (forestLeafCard n m T hm hmn) ≃ ForestLeaf n m T :=
  (@Fintype.equivFin (ForestLeaf n m T) (fintypeForestLeaf n m T hm hmn)).symm

/-- Canonical enumeration of forest internal nodes. -/
noncomputable def forestNodeEquiv (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fin (forestNodeCard n m T hm hmn) ≃ ForestNode n m T :=
  (@Fintype.equivFin (ForestNode n m T) (fintypeForestNode n m T hm hmn)).symm

/-- Total number of non-constant basis columns: `(n - 1)` root indicators + all internal nodes. -/
def forestDim (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) : ℕ :=
  (n - 1) + forestNodeCard n m T hm hmn

/-- Forest short-edge indicator on `ForestLeaf`. -/
def forestShortInd {n m T : ℕ} (v : ForestNode n m T) (x : ForestLeaf n m T) : Bool :=
  if h : x.1 = v.1 then
    treeShortInd v.2 (h ▸ x.2)
  else false

/-- Adapted Boolean basis columns for the `(n, m)` forest at horizon `T`. -/
noncomputable def forestBasis (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fin (forestDim n m T hm hmn) → (Fin (forestLeafCard n m T hm hmn) → Bool) := fun t x =>
  if h : t.1 < n - 1 then
    decide ((forestLeafEquiv n m T hm hmn x).1.1 = t.1 + 1)
  else
    forestShortInd
      (forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩)
      (forestLeafEquiv n m T hm hmn x)

/-- Stage assignment `Fin d → Fin ((n - 1) + T)`:
root indicator `r` (`0 ≤ r < n - 1`) sits at stage `r`;
internal node `v` sits at stage `(n - 1) + forestNodeTime v`. -/
noncomputable def forestStage (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fin (forestDim n m T hm hmn) → Fin ((n - 1) + T) := fun t =>
  if h : t.1 < n - 1 then ⟨t.1, by omega⟩
  else
    let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
    ⟨(n - 1) + forestNodeTime v, by have := forestNodeTime_lt v; omega⟩

/-- Flag subspaces `V_j` (`0 ≤ j ≤ (n - 1) + T`). -/
noncomputable def forestFlagV (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    Fin ((n - 1) + T + 1) → Submodule ℚ (Fin (forestLeafCard n m T hm hmn) → ℚ) := fun j =>
  Submodule.span ℚ
    (insert (constOne (forestLeafCard n m T hm hmn))
      ((fun t => boolToRat (forestBasis n m T hm hmn t)) ''
        {t : Fin (forestDim n m T hm hmn) | (forestStage n m T hm hmn t).1 < j.1}))

/-- Test leaf: all-long leaf in tree `r : Fin n`. -/
def forestRootLongLeaf (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (r : Fin n) :
    ForestLeaf n m T :=
  ⟨r, treeAllLong n m hm hmn (T - r.1)⟩

/-- Test leaf: long branch at `v`, then all-long. -/
def forestLongAt (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (v : ForestNode n m T) :
    ForestLeaf n m T :=
  ⟨v.1, treeLongAt n m hm hmn v.2⟩

/-- Test leaf: short branch at `v`, then all-long. -/
def forestShortAt (n m T : ℕ) (hm : 1 ≤ m) (hmn : m < n) (v : ForestNode n m T) :
    ForestLeaf n m T :=
  ⟨v.1, treeShortAt n m hm hmn v.2⟩

lemma forestBasis_eval_root0 {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (c0 : ℚ) (c : Fin (forestDim n m T hm hmn) → ℚ) :
    (c0 • constOne (forestLeafCard n m T hm hmn) +
      ∑ t : Fin (forestDim n m T hm hmn), c t • boolToRat (forestBasis n m T hm hmn t))
      ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩)) = c0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  have hsum0 : ∑ t : Fin (forestDim n m T hm hmn),
      c t * boolToRat (forestBasis n m T hm hmn t)
        ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hbf : forestBasis n m T hm hmn t
        ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩)) = false := by
      unfold forestBasis; split_ifs with ht
      · rw [Equiv.apply_symm_apply]; simp [forestRootLongLeaf]
      · rw [Equiv.apply_symm_apply]
        unfold forestShortInd forestRootLongLeaf; dsimp only
        split_ifs with heq
        · generalize hv_eq : forestNodeEquiv n m T hm hmn
            ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩ = v at heq ⊢
          rcases v with ⟨rv, vv⟩
          dsimp only at heq
          subst heq
          exact treeShortInd_allLong n m hm hmn vv
        · rfl
    simp [boolToRat, hbf]
  rw [hsum0, add_zero]

lemma forestBasis_eval_rootInit {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (c0 : ℚ) (c : Fin (forestDim n m T hm hmn) → ℚ)
    (t : Fin (forestDim n m T hm hmn)) (ht : t.1 < n - 1) :
    (c0 • constOne (forestLeafCard n m T hm hmn) +
      ∑ u : Fin (forestDim n m T hm hmn), c u • boolToRat (forestBasis n m T hm hmn u))
      ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩)) =
      c0 + c t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single t]
  · have hbt : forestBasis n m T hm hmn t
        ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩)) = true := by
      unfold forestBasis; rw [dif_pos ht, Equiv.apply_symm_apply]; simp [forestRootLongLeaf]
    simp [boolToRat, hbt]
  · intro u _ hut
    have hbu : forestBasis n m T hm hmn u
        ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩)) = false := by
      unfold forestBasis; split_ifs with hu
      · rw [Equiv.apply_symm_apply]
        rw [decide_eq_false_iff_not]
        dsimp only [forestRootLongLeaf]
        intro h; exact hut (Fin.ext (by omega))
      · rw [Equiv.apply_symm_apply]
        unfold forestShortInd forestRootLongLeaf; dsimp only
        split_ifs with heq
        · generalize hv_eq : forestNodeEquiv n m T hm hmn
            ⟨u.1 - (n - 1), by have := u.2; unfold forestDim at this; omega⟩ = v at heq ⊢
          rcases v with ⟨rv, vv⟩
          dsimp only at heq
          subst heq
          exact treeShortInd_allLong n m hm hmn vv
        · rfl
    simp [boolToRat, hbu]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma forestBasis_eval_nodeDiff {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (c0 : ℚ) (c : Fin (forestDim n m T hm hmn) → ℚ)
    (t : Fin (forestDim n m T hm hmn)) (ht : ¬ t.1 < n - 1) :
    let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
    (c0 • constOne (forestLeafCard n m T hm hmn) +
      ∑ u : Fin (forestDim n m T hm hmn), c u • boolToRat (forestBasis n m T hm hmn u))
      ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v)) -
    (c0 • constOne (forestLeafCard n m T hm hmn) +
      ∑ u : Fin (forestDim n m T hm hmn), c u • boolToRat (forestBasis n m T hm hmn u))
      ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v)) = c t := by
  intro v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOne, mul_one, Finset.sum_apply]
  have hdiff :
      (c0 + ∑ u : Fin (forestDim n m T hm hmn), c u * boolToRat (forestBasis n m T hm hmn u)
        ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v))) -
      (c0 + ∑ u : Fin (forestDim n m T hm hmn), c u * boolToRat (forestBasis n m T hm hmn u)
        ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v))) =
      ∑ u : Fin (forestDim n m T hm hmn), c u *
        (boolToRat (forestBasis n m T hm hmn u)
          ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v)) -
         boolToRat (forestBasis n m T hm hmn u)
          ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v))) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hdiff, Finset.sum_eq_single t]
  · have hb1 : forestBasis n m T hm hmn t
        ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v)) = true := by
      unfold forestBasis; rw [dif_neg ht, Equiv.apply_symm_apply]
      unfold forestShortInd forestShortAt
      rw [dif_pos rfl]
      exact treeShortInd_shortAt_self n m hm hmn v.2
    have hb0 : forestBasis n m T hm hmn t
        ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v)) = false := by
      unfold forestBasis; rw [dif_neg ht, Equiv.apply_symm_apply]
      unfold forestShortInd forestLongAt
      rw [dif_pos rfl]
      exact treeShortInd_longAt_self n m hm hmn v.2
    simp [boolToRat, hb1, hb0]
  · intro u _ hut
    have heq_b : forestBasis n m T hm hmn u
        ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v)) =
        forestBasis n m T hm hmn u
          ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v)) := by
      unfold forestBasis; split_ifs with hu
      · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
      · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        set w := forestNodeEquiv n m T hm hmn ⟨u.1 - (n - 1), by have := u.2; unfold forestDim at this; omega⟩
        have hwv : w ≠ v := fun h => by
          have hinj := (forestNodeEquiv n m T hm hmn).injective h
          have hv := congrArg Fin.val hinj; dsimp at hv
          exact hut (Fin.ext (by omega))
        unfold forestShortInd forestShortAt forestLongAt
        dsimp only
        split_ifs with hr
        · rcases v with ⟨rv, vv⟩; rcases w with ⟨rw', vw⟩
          dsimp only at hr
          subst hr
          have hne_tree : vw ≠ vv := fun h => hwv (by rw [h])
          exact treeShortInd_shortAt_eq_longAt_of_ne n m hm hmn vv vw hne_tree
        · rfl
    simp [boolToRat, heq_b]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma forestBasis_linearIndependent {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    LinearIndependent ℚ
      (Option.elim' (constOne (forestLeafCard n m T hm hmn))
        (fun t => boolToRat (forestBasis n m T hm hmn t))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : g none • constOne (forestLeafCard n m T hm hmn) +
      ∑ t : Fin (forestDim n m T hm hmn), g (some t) • boolToRat (forestBasis n m T hm hmn t) = 0 := by
    simpa [Fintype.sum_option] using hg
  have h0 : g none = 0 := by
    have := congrFun hcomb
      ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨0, by omega⟩))
    rw [forestBasis_eval_root0] at this; exact this
  intro x
  cases x with
  | none => exact h0
  | some t =>
    by_cases ht : t.1 < n - 1
    · have := congrFun hcomb
        ((forestLeafEquiv n m T hm hmn).symm (forestRootLongLeaf n m T hm hmn ⟨t.1 + 1, by omega⟩))
      rw [forestBasis_eval_rootInit hm hmn _ _ t ht, h0, zero_add] at this; exact this
    · let v := forestNodeEquiv n m T hm hmn ⟨t.1 - (n - 1), by have := t.2; unfold forestDim at this; omega⟩
      have h1 := congrFun hcomb ((forestLeafEquiv n m T hm hmn).symm (forestShortAt n m T hm hmn v))
      have h2 := congrFun hcomb ((forestLeafEquiv n m T hm hmn).symm (forestLongAt n m T hm hmn v))
      have hd := forestBasis_eval_nodeDiff hm hmn (g none) (fun u => g (some u)) t ht
      change _ - _ = g (some t) at hd
      rw [h1, h2] at hd; simp only [Pi.zero_apply, sub_self] at hd
      exact hd.symm

/-- Every time `0 ≤ t < T` has at least one decision vertex in the forest. -/
lemma exists_treeNode_at_budget (n m : ℕ) :
    ∀ (u q : ℕ), q * n < u → ∃ v : TreeNode n m u, treeNodeBudget v = u - q * n := by
  intro u q
  induction q generalizing u with
  | zero =>
    intro h
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    exact ⟨.here, by change u' + 1 = u'.succ - 0 * n; omega⟩
  | succ q ih =>
    intro h
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    have hq : q * n < u' + 1 - n := by
      have : (q + 1) * n = q * n + n := by ring
      omega
    obtain ⟨vL, hvL⟩ := ih (u' + 1 - n) hq
    refine ⟨.goLong vL, ?_⟩
    change treeNodeBudget vL = u'.succ - (q + 1) * n
    rw [hvL]
    have : (q + 1) * n = q * n + n := by ring
    omega

lemma exists_forestNode_at_time {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) (t : ℕ) (ht : t < T) :
    ∃ v : ForestNode n m T, forestNodeTime v = t := by
  let r : Fin n := ⟨t % n, Nat.mod_lt _ (by omega)⟩
  let q := t / n
  have hdiv : q * n + r.1 = t := by
    have := Nat.div_add_mod t n
    dsimp [q, r]; rw [mul_comm] at this; exact this
  have hlt : q * n < T - r.1 := by omega
  obtain ⟨vt, hvt⟩ := exists_treeNode_at_budget n m (T - r.1) q hlt
  refine ⟨⟨r, vt⟩, ?_⟩
  unfold forestNodeTime; dsimp only; rw [hvt]; omega

lemma forestFlagV_zero {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    forestFlagV n m T hm hmn 0 = diagSubspace (forestLeafCard n m T hm hmn) := by
  unfold forestFlagV diagSubspace
  have hemp : {t : Fin (forestDim n m T hm hmn) |
      (forestStage n m T hm hmn t).1 < (0 : Fin ((n - 1) + T + 1)).1} = ∅ := by ext t; simp
  rw [hemp, Set.image_empty]; simp

lemma forestFlagV_mono {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) (j : Fin ((n - 1) + T)) :
    forestFlagV n m T hm hmn j.castSucc < forestFlagV n m T hm hmn j.succ := by
  apply lt_of_le_of_ne
  · refine Submodule.span_mono (Set.insert_subset_insert (Set.image_mono ?_))
    intro t ht; exact Nat.lt_succ_of_lt ht
  · intro heq
    have hex : ∃ t0 : Fin (forestDim n m T hm hmn), forestStage n m T hm hmn t0 = j := by
      by_cases hj : j.1 < n - 1
      · refine ⟨⟨j.1, by unfold forestDim; omega⟩, ?_⟩
        ext; unfold forestStage; rw [dif_pos hj]
      · have ht_lt : j.1 - (n - 1) < T := by have := j.2; omega
        obtain ⟨v, hv⟩ := exists_forestNode_at_time (T := T) hm hmn (j.1 - (n - 1)) ht_lt
        let idx := (forestNodeEquiv n m T hm hmn).symm v
        refine ⟨⟨(n - 1) + idx.1, by unfold forestDim; have := idx.2; omega⟩, ?_⟩
        ext; unfold forestStage
        rw [dif_neg (by dsimp; omega)]
        have hidx : (⟨(n - 1) + idx.1 - (n - 1), by have := idx.2; omega⟩ :
            Fin (forestNodeCard n m T hm hmn)) = idx := Fin.ext (by dsimp; omega)
        dsimp only
        rw [hidx, Equiv.apply_symm_apply, hv]; omega
    rcases hex with ⟨t0, ht0⟩
    have hmem : boolToRat (forestBasis n m T hm hmn t0) ∈ forestFlagV n m T hm hmn j.castSucc := by
      rw [heq]
      refine Submodule.subset_span (Or.inr ⟨t0, ?_, rfl⟩)
      change (forestStage n m T hm hmn t0).1 < j.succ.1
      rw [ht0]; exact Nat.lt_succ_self j.1
    classical
    let SubIdx := {o : Option (Fin (forestDim n m T hm hmn)) //
      match o with | none => True | some t => (forestStage n m T hm hmn t).1 < j.1}
    have hspan_eq : forestFlagV n m T hm hmn j.castSucc =
        Submodule.span ℚ (Set.range (fun (x : SubIdx) =>
          Option.elim' (constOne (forestLeafCard n m T hm hmn))
            (fun t => boolToRat (forestBasis n m T hm hmn t)) x.1)) := by
      unfold forestFlagV
      congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range,
        Fin.val_castSucc]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨⟨none, trivial⟩, rfl⟩
        · exact ⟨⟨some t, ht⟩, rfl⟩
      · rintro ⟨⟨o, ho⟩, rfl⟩
        cases o with
        | none => exact Or.inl rfl
        | some t => exact Or.inr ⟨t, ho, rfl⟩
    rw [hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨cf, hcf⟩
    let cv : Fin (forestDim n m T hm hmn) → ℚ := fun t =>
      if ht : (forestStage n m T hm hmn t).1 < j.1 then cf ⟨some t, ht⟩ else 0
    have hcomb : cf ⟨none, trivial⟩ • constOne (forestLeafCard n m T hm hmn) +
        ∑ t : Fin (forestDim n m T hm hmn), cv t • boolToRat (forestBasis n m T hm hmn t) =
        boolToRat (forestBasis n m T hm hmn t0) := by
      rw [← hcf, Finsupp.sum_fintype cf
        (fun i a_1 => a_1 • Option.elim' (constOne (forestLeafCard n m T hm hmn))
          (fun t => boolToRat (forestBasis n m T hm hmn t)) i.1)
        (fun _ => zero_smul ℚ _)]
      let eSub : SubIdx ≃ Unit ⊕ {t : Fin (forestDim n m T hm hmn) // (forestStage n m T hm hmn t).1 < j.1} :=
        { toFun := fun ⟨o, ho⟩ => match o, ho with | none, _ => Sum.inl () | some t, ht => Sum.inr ⟨t, ht⟩
          invFun := fun s => match s with | Sum.inl () => ⟨none, trivial⟩ | Sum.inr ⟨t, ht⟩ => ⟨some t, ht⟩
          left_inv := fun ⟨o, _⟩ => by cases o <;> rfl
          right_inv := fun s => by cases s with | inl u => cases u; rfl | inr _ => rfl }
      rw [Fintype.sum_equiv eSub _
        (fun s => cf (eSub.symm s) • Option.elim' (constOne (forestLeafCard n m T hm hmn))
          (fun t => boolToRat (forestBasis n m T hm hmn t)) (eSub.symm s).1)
        (fun x => by simp)]
      conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_unique]
      congr 1
      have hfilt : ∑ t : Fin (forestDim n m T hm hmn), cv t • boolToRat (forestBasis n m T hm hmn t) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (forestDim n m T hm hmn) =>
            (forestStage n m T hm hmn t).1 < j.1),
            cv t • boolToRat (forestBasis n m T hm hmn t) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
        have hnt : ¬ (forestStage n m T hm hmn t).1 < j.1 :=
          fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
        dsimp only [cv]; rw [dif_neg hnt, zero_smul]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (a₂ : {t : Fin (forestDim n m T hm hmn) //
          (forestStage n m T hm hmn t).1 < j.1}) _ => a₂.1) ?_ ?_ ?_ ?_
      · intro a₂ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₂.2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro a₂ _; dsimp only [eSub, cv]; rw [dif_pos a₂.2]; rfl
    have hzero : cf ⟨none, trivial⟩ • constOne (forestLeafCard n m T hm hmn) +
        ∑ t : Fin (forestDim n m T hm hmn), (cv t - if t = t0 then 1 else 0) •
          boolToRat (forestBasis n m T hm hmn t) = 0 := by
      have h1 : ∑ t : Fin (forestDim n m T hm hmn), (cv t - if t = t0 then (1 : ℚ) else 0) •
            boolToRat (forestBasis n m T hm hmn t) =
          (∑ t : Fin (forestDim n m T hm hmn), cv t • boolToRat (forestBasis n m T hm hmn t)) -
            boolToRat (forestBasis n m T hm hmn t0) := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single t0]
        · simp
        · intro t _ htt0; simp [htt0]
        · intro h; exact absurd (Finset.mem_univ t0) h
      rw [h1, ← add_sub_assoc, hcomb, sub_self]
    have hcoef := (Fintype.linearIndependent_iff.mp (forestBasis_linearIndependent (T := T) hm hmn))
      (Option.elim' (cf ⟨none, trivial⟩) (fun t => cv t - if t = t0 then 1 else 0))
      (by simpa [Fintype.sum_option] using hzero) (some t0)
    simp only [Option.elim'_some, ↓reduceIte, cv, ht0, lt_irrefl, ↓reduceDIte, zero_sub,
      neg_eq_zero] at hcoef
    exact one_ne_zero hcoef

lemma forestFlagV_bool {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n) (j : Fin ((n - 1) + T + 1)) :
    forestFlagV n m T hm hmn j =
      Submodule.span ℚ (boolToRat '' (boolPoints (forestFlagV n m T hm hmn j) :
        Set (Fin (forestLeafCard n m T hm hmn) → Bool))) := by
  classical
  apply le_antisymm
  · unfold forestFlagV
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · refine Submodule.subset_span ⟨fun _ => true, ?_, by ext x; simp [boolToRat, constOne]⟩
      rw [Finset.mem_coe, boolPoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        have : boolToRat (fun _ : Fin (forestLeafCard n m T hm hmn) => true) = constOne _ := by
          ext x; simp [boolToRat, constOne]
        rw [this]; exact Submodule.subset_span (Or.inl rfl)⟩
    · refine Submodule.subset_span ⟨forestBasis n m T hm hmn t, ?_, rfl⟩
      rw [Finset.mem_coe, boolPoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Submodule.subset_span (Or.inr ⟨t, ht, rfl⟩)⟩
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, boolPoints, Finset.mem_filter] at hv
    exact hv.2

lemma forestFlagV_sep {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (x y : Fin (forestLeafCard n m T hm hmn)) (hxy : x ≠ y) :
    ∃ v ∈ forestFlagV n m T hm hmn (Fin.last ((n - 1) + T)), v x ≠ v y := by
  have hne : forestLeafEquiv n m T hm hmn x ≠ forestLeafEquiv n m T hm hmn y :=
    fun h => hxy ((forestLeafEquiv n m T hm hmn).injective h)
  by_cases hr : (forestLeafEquiv n m T hm hmn x).1 ≠ (forestLeafEquiv n m T hm hmn y).1
  · by_cases hx0 : (forestLeafEquiv n m T hm hmn x).1.1 = 0
    · let t : Fin (forestDim n m T hm hmn) :=
        ⟨(forestLeafEquiv n m T hm hmn y).1.1 - 1,
          by unfold forestDim; have := (forestLeafEquiv n m T hm hmn y).1.2; omega⟩
      refine ⟨boolToRat (forestBasis n m T hm hmn t),
        Submodule.subset_span (Or.inr ⟨t, (forestStage n m T hm hmn t).2, rfl⟩), ?_⟩
      have ht_lt : t.1 < n - 1 := by
        have := (forestLeafEquiv n m T hm hmn y).1.2; dsimp [t]; omega
      have hbx : forestBasis n m T hm hmn t x = false := by
        unfold forestBasis; rw [dif_pos ht_lt]; simp [hx0]
      have hby : forestBasis n m T hm hmn t y = true := by
        unfold forestBasis; rw [dif_pos ht_lt]
        have hy0 : (forestLeafEquiv n m T hm hmn y).1.1 ≠ 0 := fun h => hr (Fin.ext (by omega))
        simp only [decide_eq_true_eq, t]; omega
      simp [boolToRat, hbx, hby]
    · let t : Fin (forestDim n m T hm hmn) :=
        ⟨(forestLeafEquiv n m T hm hmn x).1.1 - 1,
          by unfold forestDim; have := (forestLeafEquiv n m T hm hmn x).1.2; omega⟩
      refine ⟨boolToRat (forestBasis n m T hm hmn t),
        Submodule.subset_span (Or.inr ⟨t, (forestStage n m T hm hmn t).2, rfl⟩), ?_⟩
      have ht_lt : t.1 < n - 1 := by
        have := (forestLeafEquiv n m T hm hmn x).1.2; dsimp [t]; omega
      have hbx : forestBasis n m T hm hmn t x = true := by
        unfold forestBasis; rw [dif_pos ht_lt]; simp only [decide_eq_true_eq, t]; omega
      have hby : forestBasis n m T hm hmn t y = false := by
        unfold forestBasis; rw [dif_pos ht_lt]
        simp only [decide_eq_false_iff_not]; intro h; apply hr; exact Fin.ext (by dsimp [t] at h; omega)
      simp [boolToRat, hbx, hby]
  · push Not at hr
    rcases hx_eq : forestLeafEquiv n m T hm hmn x with ⟨rx, lx⟩
    rcases hy_eq : forestLeafEquiv n m T hm hmn y with ⟨ry, ly⟩
    rw [hx_eq, hy_eq] at hr hne
    dsimp only at hr
    subst hr
    have hne_l : lx ≠ ly := fun h => hne (by rw [h])
    obtain ⟨v, hv⟩ := treeShortInd_sep lx ly hne_l
    let idx := (forestNodeEquiv n m T hm hmn).symm ⟨rx, v⟩
    let t : Fin (forestDim n m T hm hmn) := ⟨(n - 1) + idx.1, by unfold forestDim; have := idx.2; omega⟩
    refine ⟨boolToRat (forestBasis n m T hm hmn t),
      Submodule.subset_span (Or.inr ⟨t, (forestStage n m T hm hmn t).2, rfl⟩), ?_⟩
    have hnot : ¬ t.1 < n - 1 := by dsimp [t]; omega
    have hidx : (⟨t.1 - (n - 1), by have := idx.2; dsimp [t]; omega⟩ :
        Fin (forestNodeCard n m T hm hmn)) = idx := Fin.ext (by dsimp [t]; omega)
    have hbx : forestBasis n m T hm hmn t x = treeShortInd v lx := by
      unfold forestBasis; rw [dif_neg hnot, hidx, Equiv.apply_symm_apply, hx_eq]
      simp [forestShortInd]
    have hby : forestBasis n m T hm hmn t y = treeShortInd v ly := by
      unfold forestBasis; rw [dif_neg hnot, hidx, Equiv.apply_symm_apply, hy_eq]
      simp [forestShortInd]
    rw [boolToRat, boolToRat, hbx, hby]
    cases h1 : treeShortInd v lx <;> cases h2 : treeShortInd v ly <;> simp_all

lemma forestFlagV_last_span {n m T : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (v : Fin (forestLeafCard n m T hm hmn) → ℚ)
    (hv : v ∈ forestFlagV n m T hm hmn (Fin.last ((n - 1) + T))) :
    ∃ (c0 : ℚ) (cv : Fin (forestDim n m T hm hmn) → ℚ),
      v = c0 • constOne (forestLeafCard n m T hm hmn) +
        ∑ t : Fin (forestDim n m T hm hmn), cv t • boolToRat (forestBasis n m T hm hmn t) := by
  have hVlast : forestFlagV n m T hm hmn (Fin.last ((n - 1) + T)) =
      Submodule.span ℚ (Set.range
        (Option.elim' (constOne (forestLeafCard n m T hm hmn))
          (fun t => boolToRat (forestBasis n m T hm hmn t)))) := by
    unfold forestFlagV
    congr 1; ext w
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Fin.val_last, Set.mem_range]
    constructor
    · rintro (rfl | ⟨t, _, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some t, rfl⟩
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some t => exact Or.inr ⟨t, (forestStage n m T hm hmn t).2, rfl⟩
  rw [hVlast, Finsupp.mem_span_range_iff_exists_finsupp] at hv
  rcases hv with ⟨cf, hcf⟩
  refine ⟨cf none, fun t => cf (some t), ?_⟩
  rw [← hcf, Finsupp.sum_fintype cf
    (fun i a_1 => a_1 • Option.elim' (constOne (forestLeafCard n m T hm hmn))
      (fun t => boolToRat (forestBasis n m T hm hmn t)) i)
    (fun _ => zero_smul ℚ _)]
  exact Fintype.sum_option _

end EqualSumsRandomSets
