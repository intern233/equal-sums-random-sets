import EqualSumsRandomSets.SubflagElimination

/-!
# Renewal-Path Combinatorics and Semigroup Backward Sampling

Core combinatorics, exponential path-count lower bound, allowed-set backward sampling,
and exact numerical-semigroup conditional entropy for the `(a, b)` renewal-path flag.
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Valid paths and exponential path-count lower bound -/

/-- Single transition on `Fin b`: label `false` advances `(z + 1) % b`;
label `true` (permitted at state `b - 1`) jumps to `b - a`. -/
def rpNextState (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) (x : Bool) : Fin b :=
  if x then ⟨b - a, by omega⟩ else ⟨(z.1 + 1) % b, Nat.mod_lt _ (by omega)⟩

/-- State reached after `t` steps along `(z, xs)`. -/
def rpPathState (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) (xs : Fin n → Bool) :
    ℕ → Fin b
  | 0 => z
  | t + 1 =>
    if h : t < n then rpNextState a b ha hab (rpPathState a b n ha hab z xs t) (xs ⟨t, h⟩)
    else rpPathState a b n ha hab z xs t

/-- A pair `(z, xs)` is a valid `(a, b)` renewal path if label `true` only occurs at state `b - 1`. -/
def IsValidRPPath (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) (xs : Fin n → Bool) : Prop :=
  ∀ i : Fin n, xs i = true → (rpPathState a b n ha hab z xs i.1).1 = b - 1

instance instDecidableIsValidRPPath (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (z : Fin b) (xs : Fin n → Bool) :
    Decidable (IsValidRPPath a b n ha hab z xs) := by
  unfold IsValidRPPath; infer_instance

/-- Finite type of valid length-`n` paths in the `(a, b)` directed graph. -/
abbrev ValidRPPath (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) :=
  { p : Fin b × (Fin n → Bool) // IsValidRPPath a b n ha hab p.1 p.2 }

/-- Finite type of valid length-`n` paths starting from a fixed state `z`. -/
abbrev ValidRPPathFrom (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) :=
  { xs : Fin n → Bool // IsValidRPPath a b n ha hab z xs }

/-- Number of valid length-`n` paths in the `(a, b)` graph. -/
def rpPathCard (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) : ℕ :=
  Fintype.card (ValidRPPath a b n ha hab)

lemma rpPathState_cons (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b)
    (x0 : Bool) (tail : Fin n → Bool) (t : ℕ) :
    rpPathState a b (n + 1) ha hab z (Fin.cons x0 tail) (t + 1) =
      rpPathState a b n ha hab (rpNextState a b ha hab z x0) tail t := by
  induction t with
  | zero => simp [rpPathState]
  | succ t ih =>
    conv_lhs => unfold rpPathState
    conv_rhs => unfold rpPathState
    by_cases ht : t < n
    · have ht1 : t + 1 < n + 1 := by omega
      rw [dif_pos ht1, dif_pos ht, ih]
      simp [Fin.cons]
    · have ht1 : ¬ (t + 1 < n + 1) := by omega
      rw [dif_neg ht1, dif_neg ht, ih]

lemma isValidRPPath_cons_iff (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b)
    (x0 : Bool) (tail : Fin n → Bool) :
    IsValidRPPath a b (n + 1) ha hab z (Fin.cons x0 tail) ↔
      (x0 = true → z.1 = b - 1) ∧
        IsValidRPPath a b n ha hab (rpNextState a b ha hab z x0) tail := by
  constructor
  · intro h
    refine ⟨fun hx0 => h 0 hx0, fun i hi => ?_⟩
    have h' := h i.succ (by simpa using hi)
    rwa [Fin.val_succ, rpPathState_cons] at h'
  · rintro ⟨h0, htail⟩ i hi
    refine Fin.cases ?_ ?_ i hi
    · intro hx0; exact h0 hx0
    · intro j hj
      rw [Fin.val_succ, rpPathState_cons]
      exact htail j (by simpa using hj)

/-- Step recurrence for the number of valid paths from state `z`. -/
lemma card_validRPPathFrom_succ (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) :
    Fintype.card (ValidRPPathFrom a b (n + 1) ha hab z) =
      if z.1 = b - 1 then
        Fintype.card (ValidRPPathFrom a b n ha hab ⟨0, by omega⟩) +
          Fintype.card (ValidRPPathFrom a b n ha hab ⟨b - a, by omega⟩)
      else
        Fintype.card (ValidRPPathFrom a b n ha hab ⟨(z.1 + 1) % b, Nat.mod_lt _ (by omega)⟩) := by
  have heq : ValidRPPathFrom a b (n + 1) ha hab z ≃
      { p : Bool × (Fin n → Bool) // (p.1 = true → z.1 = b - 1) ∧
        IsValidRPPath a b n ha hab (rpNextState a b ha hab z p.1) p.2 } :=
    { toFun := fun ⟨xs, hxs⟩ =>
        ⟨(xs 0, Fin.tail xs), by
          have hcons : Fin.cons (xs 0) (Fin.tail xs) = xs := Fin.cons_self_tail xs
          exact (isValidRPPath_cons_iff a b n ha hab z (xs 0) (Fin.tail xs)).mp (hcons ▸ hxs)⟩
      invFun := fun ⟨⟨x0, tail⟩, h⟩ =>
        ⟨Fin.cons x0 tail, (isValidRPPath_cons_iff a b n ha hab z x0 tail).mpr h⟩
      left_inv := fun ⟨xs, _⟩ => Subtype.ext (Fin.cons_self_tail xs)
      right_inv := fun ⟨⟨x0, tail⟩, _⟩ => Subtype.ext (by ext <;> simp) }
  rw [Fintype.card_congr heq]
  split_ifs with hz
  · have hst0 : rpNextState a b ha hab z false = ⟨0, by omega⟩ := by
      ext; simp only [rpNextState, Bool.false_eq_true, ↓reduceIte, hz]
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1, Nat.mod_self]
    have hsum : { p : Bool × (Fin n → Bool) // (p.1 = true → z.1 = b - 1) ∧
        IsValidRPPath a b n ha hab (rpNextState a b ha hab z p.1) p.2 } ≃
        ValidRPPathFrom a b n ha hab ⟨0, by omega⟩ ⊕
          ValidRPPathFrom a b n ha hab ⟨b - a, by omega⟩ :=
      { toFun := fun ⟨⟨x0, tail⟩, _, htail⟩ =>
          match x0, htail with
          | false, htail => Sum.inl ⟨tail, hst0 ▸ htail⟩
          | true, htail => Sum.inr ⟨tail, htail⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨tail, htail⟩ => ⟨(false, tail), by simp, by rwa [hst0]⟩
          | Sum.inr ⟨tail, htail⟩ => ⟨(true, tail), fun _ => hz, htail⟩
        left_inv := fun ⟨⟨x0, tail⟩, h1, h2⟩ => by cases x0 <;> rfl
        right_inv := fun s => by cases s <;> rfl }
    rw [Fintype.card_congr hsum, Fintype.card_sum]
  · have honly : { p : Bool × (Fin n → Bool) // (p.1 = true → z.1 = b - 1) ∧
        IsValidRPPath a b n ha hab (rpNextState a b ha hab z p.1) p.2 } ≃
        ValidRPPathFrom a b n ha hab ⟨(z.1 + 1) % b, Nat.mod_lt _ (by omega)⟩ :=
      { toFun := fun ⟨⟨x0, tail⟩, h0, htail⟩ =>
          have hx0 : x0 = false := by cases x0 with | false => rfl | true => exact absurd (h0 rfl) hz
          ⟨tail, by simpa [hx0, rpNextState] using htail⟩
        invFun := fun ⟨tail, htail⟩ => ⟨(false, tail), by simp, by simpa [rpNextState] using htail⟩
        left_inv := fun ⟨⟨x0, tail⟩, h0, _⟩ => by
          cases x0 with
          | false => rfl
          | true => exact absurd (h0 rfl) hz
        right_inv := fun ⟨tail, _⟩ => rfl }
    rw [Fintype.card_congr honly]

/-- Exponential lower bound on the number of valid `(a, b)` paths from each state `z`. -/
lemma card_validRPPathFrom_ge (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam_poly : lam ^ b ≤ 1 + lam ^ (b - a)) :
    ∀ (n : ℕ) (z : Fin b),
      lam ^ n * lam ^ z.1 / lam ^ (b - 1) ≤ (Fintype.card (ValidRPPathFrom a b n ha hab z) : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have hden_pos : 0 < lam ^ (b - 1) := pow_pos hlam_pos _
  intro n
  induction n with
  | zero =>
    intro z
    have hcard : Fintype.card (ValidRPPathFrom a b 0 ha hab z) = 1 := by
      have : Unique (ValidRPPathFrom a b 0 ha hab z) :=
        { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
          uniq := fun ⟨xs, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
      exact Fintype.card_unique
    rw [hcard, Nat.cast_one, pow_zero, one_mul, div_le_one hden_pos]
    exact pow_le_pow_right₀ hlam1 (by omega)
  | succ n ih =>
    intro z
    rw [card_validRPPathFrom_succ a b n ha hab z]
    split_ifs with hz
    · push_cast
      have h0 := ih ⟨0, by omega⟩
      have hba := ih ⟨b - a, by omega⟩
      calc lam ^ (n + 1) * lam ^ z.1 / lam ^ (b - 1)
          = lam ^ n * lam ^ b / lam ^ (b - 1) := by
            rw [hz, pow_succ, mul_assoc, ← pow_succ']
            have : b - 1 + 1 = b := by omega
            rw [this]
        _ ≤ lam ^ n * (1 + lam ^ (b - a)) / lam ^ (b - 1) := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul_of_nonneg_left hlam_poly (by positivity)
        _ = lam ^ n * lam ^ 0 / lam ^ (b - 1) + lam ^ n * lam ^ (b - a) / lam ^ (b - 1) := by
            rw [pow_zero]; ring
        _ ≤ _ := add_le_add h0 hba
    · have hzlt : z.1 + 1 < b := by omega
      have hmod : (z.1 + 1) % b = z.1 + 1 := Nat.mod_eq_of_lt hzlt
      have hstep := ih ⟨(z.1 + 1) % b, Nat.mod_lt _ (by omega)⟩
      simpa [hmod, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hstep

/-- Exponential lower bound on the total number of valid length-`n` paths. -/
theorem rpPathCard_ge_pow (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam_poly : lam ^ b ≤ 1 + lam ^ (b - a)) :
    (1 / lam ^ (b - 1)) * lam ^ n ≤ (rpPathCard a b n ha hab : ℝ) := by
  have heq : ValidRPPath a b n ha hab ≃ Σ z : Fin b, ValidRPPathFrom a b n ha hab z :=
    { toFun := fun ⟨⟨z, xs⟩, h⟩ => ⟨z, ⟨xs, h⟩⟩
      invFun := fun ⟨z, ⟨xs, h⟩⟩ => ⟨(z, xs), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hsum : rpPathCard a b n ha hab = ∑ z : Fin b, Fintype.card (ValidRPPathFrom a b n ha hab z) := by
    unfold rpPathCard; rw [Fintype.card_congr heq, Fintype.card_sigma]
  let z0 : Fin b := ⟨0, by omega⟩
  have hge0 : Fintype.card (ValidRPPathFrom a b n ha hab z0) ≤ rpPathCard a b n ha hab := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun z => Fintype.card (ValidRPPathFrom a b n ha hab z))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
  have h0 := card_validRPPathFrom_ge a b ha hab hlam1 hlam_poly n z0
  have h0' : (1 / lam ^ (b - 1)) * lam ^ n = lam ^ n * lam ^ z0.1 / lam ^ (b - 1) := by
    simp [z0]; ring
  rw [h0']
  exact le_trans h0 (by exact_mod_cast hge0)

/-! ## 2. Test paths for the adapted integral basis -/

/-- All-`false` path starting at state `z`. -/
def rpZeroPath (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) : ValidRPPath a b n ha hab :=
  ⟨(z, fun _ => false), fun _ h => by simp at h⟩

/-- Predecessor state along the `false`-cycle `(z + b - 1) % b`. -/
def rpPredState (b : ℕ) (hb : 0 < b) (z : Fin b) : Fin b :=
  ⟨(z.1 + (b - 1)) % b, Nat.mod_lt _ hb⟩

lemma rpNext_predState (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (z : Fin b) :
    rpNextState a b ha hab (rpPredState b (by omega) z) false = z := by
  ext
  simp only [rpNextState, Bool.false_eq_true, ↓reduceIte, rpPredState]
  rw [Nat.mod_add_mod]
  have h1 : z.1 + (b - 1) + 1 = z.1 + b := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt z.2]

/-- Initial state such that `i` steps of `false` land at state `b - 1`. -/
def rpStartForStep (b : ℕ) (hb : 0 < b) (i : ℕ) : Fin b :=
  Nat.iterate (rpPredState b hb) i ⟨b - 1, by omega⟩

lemma rpPathState_oneStep (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (i : Fin n) :
    ∀ t ≤ i.1,
      rpPathState a b n ha hab (rpStartForStep b (by omega) i.1) (fun j => decide (j = i)) t =
        Nat.iterate (rpPredState b (by omega)) (i.1 - t) ⟨b - 1, by omega⟩ := by
  intro t
  induction t with
  | zero => intro _; simp [rpPathState, rpStartForStep]
  | succ t ih =>
    intro ht
    have ht_lt_n : t < n := by omega
    have hne : (⟨t, ht_lt_n⟩ : Fin n) ≠ i := fun h => by
      have : t = i.1 := congrArg Fin.val h; omega
    simp only [rpPathState, dif_pos ht_lt_n, decide_eq_false hne]
    rw [ih (by omega)]
    have hsub : i.1 - t = (i.1 - (t + 1)) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply', rpNext_predState]

/-- Valid path with `false` everywhere except `true` at step `i`. -/
def rpOneStepPath (a b n : ℕ) (ha : 1 ≤ a) (hab : a < b) (i : Fin n) : ValidRPPath a b n ha hab :=
  ⟨(rpStartForStep b (by omega) i.1, fun j => decide (j = i)), by
    intro j hj
    have hji : j = i := of_decide_eq_true hj
    subst hji
    have hst := rpPathState_oneStep a b n ha hab j j.1 le_rfl
    rw [Nat.sub_self, Function.iterate_zero_apply] at hst
    rw [hst]⟩

/-! ## 3. Allowed-set backward sampling and semigroup indicator -/

/-- Nonempty subsets of `{false, true}` representing allowed cumulative values. -/
inductive AllowedSet
  | zero
  | one
  | both
  deriving DecidableEq, Repr

/-- Membership of an integer in an `AllowedSet`. -/
def AllowedSet.memInt : AllowedSet → ℤ → Prop
  | .zero, u => u = 0
  | .one, u => u = 1
  | .both, u => u = 0 ∨ u = 1

/-- Whether the allowed set has both elements `{0, 1}`. -/
def AllowedSet.isFree : AllowedSet → Bool
  | .both => true
  | _ => false

/-- Minimum integer element of an `AllowedSet` (`0` for `zero`/`both`, `1` for `one`). -/
def AllowedSet.minInt : AllowedSet → ℤ
  | .one => 1
  | _ => 0

lemma AllowedSet.minInt_memInt (s : AllowedSet) : s.memInt s.minInt := by
  cases s <;> simp [AllowedSet.memInt, AllowedSet.minInt]

/-- Backward choice of coefficient `a ∈ {-1, 0, 1}` given `(s0, s1)` and draw `(d, u)`. -/
def rpChooseCoeff (s0 s1 : AllowedSet) (du : Fin 3 × Bool) : ℤ :=
  match s0, s1 with
  | .both, .both => if du.1 = 0 then 0 else if du.1 = 1 then 1 else -1
  | .both, .zero => if du.2 then 0 else -1
  | .both, .one  => if du.2 then 1 else 0
  | .zero, .both => if du.2 then 1 else 0
  | .one,  .both => if du.2 then 0 else -1
  | .zero, .zero => 0
  | .zero, .one  => 1
  | .one,  .zero => -1
  | .one,  .one  => 0

/-- Updated allowed set `s0 ∩ (s1 - a)` at state `b - 1`. -/
def rpNextAllowed (s0 s1 : AllowedSet) (a : ℤ) : AllowedSet :=
  match s0, s1 with
  | .both, .both => if a = 0 then .both else if a = 1 then .zero else .one
  | .both, .zero => if a = 0 then .zero else .one
  | .both, .one  => if a = 1 then .zero else .one
  | .zero, _     => .zero
  | .one,  _     => .one

lemma rpChooseCoeff_mem_Icc (s0 s1 : AllowedSet) (du : Fin 3 × Bool) :
    rpChooseCoeff s0 s1 du ∈ Finset.Icc (-1 : ℤ) 1 := by
  rcases du with ⟨d, b⟩
  fin_cases d <;> cases b <;> cases s0 <;> cases s1 <;> decide

lemma rpNextAllowed_memInt (s0 s1 : AllowedSet) (du : Fin 3 × Bool) (u : ℤ)
    (hu : (rpNextAllowed s0 s1 (rpChooseCoeff s0 s1 du)).memInt u) :
    s0.memInt u ∧ s1.memInt (u + rpChooseCoeff s0 s1 du) := by
  rcases du with ⟨d, b⟩
  fin_cases d <;> cases b <;> cases s0 <;> cases s1 <;>
    simp [rpChooseCoeff, rpNextAllowed, AllowedSet.memInt] at hu ⊢ <;>
    omega

lemma rpNextAllowed_isFree (s0 s1 : AllowedSet) (du : Fin 3 × Bool) :
    (rpNextAllowed s0 s1 (rpChooseCoeff s0 s1 du)).isFree =
      (s0.isFree && s1.isFree && decide (du.1 = 0)) := by
  rcases du with ⟨d, b⟩
  fin_cases d <;> cases b <;> cases s0 <;> cases s1 <;>
    simp [rpChooseCoeff, rpNextAllowed, AllowedSet.isFree]

/-- Backward evolution of the `b`-tuple of allowed sets over `m` steps. -/
def rpBackState (a b s : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (ω : Fin (s + 1) → Fin 3 × Bool) : ℕ → (Fin b → AllowedSet)
  | 0 => fun _ => .both
  | m + 1 =>
    let S := rpBackState a b s ha hab ω m
    let c := if h : m < s + 1 then
      rpChooseCoeff (S ⟨0, by omega⟩) (S ⟨b - a, by omega⟩) (ω ⟨m, h⟩) else 0
    fun z =>
      if hz : z.1 + 1 < b then S ⟨z.1 + 1, hz⟩
      else rpNextAllowed (S ⟨0, by omega⟩) (S ⟨b - a, by omega⟩) c

/-- Coefficient chosen at backward step `m` (`m < s + 1`). -/
def rpBackCoeff (a b s : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (ω : Fin (s + 1) → Fin 3 × Bool) (m : ℕ) (hm : m < s + 1) : ℤ :=
  let S := rpBackState a b s ha hab ω m
  rpChooseCoeff (S ⟨0, by omega⟩) (S ⟨b - a, by omega⟩) (ω ⟨m, hm⟩)

lemma rpBackState_depends_prefix (a b s : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (ω₁ ω₂ : Fin (s + 1) → Fin 3 × Bool) (m : ℕ)
    (hpref : ∀ j : Fin (s + 1), j.1 < m → ω₁ j = ω₂ j) :
    rpBackState a b s ha hab ω₁ m = rpBackState a b s ha hab ω₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : rpBackState a b s ha hab ω₁ m = rpBackState a b s ha hab ω₂ m :=
      ih (fun j hj => hpref j (Nat.lt_succ_of_lt hj))
    ext z
    simp only [rpBackState]
    by_cases hms : m < s + 1
    · have hω : ω₁ ⟨m, hms⟩ = ω₂ ⟨m, hms⟩ := hpref ⟨m, hms⟩ (Nat.lt_succ_self m)
      simp only [dif_pos hms, hm, hω]
    · simp only [dif_neg hms, hm]

/-- Computable membership test for the numerical semigroup `⟨a, b⟩`. -/
def inSemigroup (a b k : ℕ) : Bool :=
  (List.range (k + 1)).any fun i =>
    (List.range (k + 1)).any fun j => decide (i * a + j * b = k)

lemma inSemigroup_iff (a b k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    inSemigroup a b k = true ↔ ∃ i j : ℕ, i * a + j * b = k := by
  unfold inSemigroup
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, j, _, h⟩; exact ⟨i, j, h⟩
  · rintro ⟨i, j, h⟩
    refine ⟨i, by nlinarith, j, by nlinarith, h⟩

lemma inSemigroup_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    inSemigroup a b 0 = true :=
  (inSemigroup_iff a b 0 ha hb).mpr ⟨0, 0, by simp⟩

lemma inSemigroup_pos_iff (a b k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 0 < k) :
    inSemigroup a b k = true ↔
      (a ≤ k ∧ inSemigroup a b (k - a) = true) ∨ (b ≤ k ∧ inSemigroup a b (k - b) = true) := by
  rw [inSemigroup_iff a b k ha hb]
  constructor
  · rintro ⟨i, j, h⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        right
        refine ⟨by nlinarith, (inSemigroup_iff a b _ ha hb).mpr ⟨0, j', ?_⟩⟩
        have : (j' + 1) * b = j' * b + b := by ring
        omega
    | succ i' =>
      left
      refine ⟨by nlinarith, (inSemigroup_iff a b _ ha hb).mpr ⟨i', j, ?_⟩⟩
      have : (i' + 1) * a = i' * a + a := by ring
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases (inSemigroup_iff a b _ ha hb).mp h2 with ⟨i, j, h⟩
      refine ⟨i + 1, j, ?_⟩
      have : (i + 1) * a = i * a + a := by ring
      omega
    · rcases (inSemigroup_iff a b _ ha hb).mp h2 with ⟨i, j, h⟩
      refine ⟨i, j + 1, ?_⟩
      have : (j + 1) * b = j * b + b := by ring
      omega

/-- Exact characterization of when state `z` is free after `m` backward steps. -/
lemma rpBackState_isFree_iff (a b s : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (ω : Fin (s + 1) → Fin 3 × Bool) :
    ∀ (m : ℕ) (hm : m ≤ s + 1) (z : Fin b),
      (rpBackState a b s ha hab ω m z).isFree = true ↔
        ∀ (k : ℕ) (hk : (b - 1 - z.1) + k < m),
          inSemigroup a b k = true → (ω ⟨m - 1 - ((b - 1 - z.1) + k), by omega⟩).1 = 0 := by
  have hb1 : 1 ≤ b := by omega
  intro m
  induction m with
  | zero =>
    intro _ z
    simp [rpBackState, AllowedSet.isFree]
  | succ m ih =>
    intro hm z
    have hms : m < s + 1 := by omega
    have hz_lt : z.1 < b := z.2
    simp only [rpBackState, dif_pos hms]
    by_cases hz : z.1 + 1 < b
    · rw [dif_pos hz, ih (by omega) ⟨z.1 + 1, hz⟩]
      constructor
      · intro h k hk hsem
        have hk' : b - 1 - (z.1 + 1) + k < m := by omega
        have heq : (⟨m - 1 - (b - 1 - (z.1 + 1) + k), by omega⟩ : Fin (s + 1)) =
            ⟨m + 1 - 1 - (b - 1 - z.1 + k), by omega⟩ := by ext; dsimp; omega
        rw [← heq]; exact h k hk' hsem
      · intro h k hk hsem
        dsimp only at hk
        have hk' : b - 1 - z.1 + k < m + 1 := by omega
        have heq : (⟨m + 1 - 1 - (b - 1 - z.1 + k), by omega⟩ : Fin (s + 1)) =
            ⟨m - 1 - (b - 1 - (z.1 + 1) + k), by omega⟩ := by ext; dsimp; omega
        rw [← heq]; exact h k hk' hsem
    · have hzeq : z.1 = b - 1 := by omega
      rw [dif_neg hz, rpNextAllowed_isFree]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (by omega) ⟨0, by omega⟩, ih (by omega) ⟨b - a, by omega⟩]
      constructor
      · rintro ⟨⟨h0, hba⟩, htop⟩ k hk hsem
        cases k with
        | zero =>
          have heq : (⟨m + 1 - 1 - (b - 1 - z.1 + 0), by omega⟩ : Fin (s + 1)) = ⟨m, hms⟩ := by
            ext; dsimp; omega
          rw [heq]; exact htop
        | succ k' =>
          rcases (inSemigroup_pos_iff a b (k' + 1) ha hb1 (Nat.succ_pos _)).mp hsem with
            ⟨hka, hsema⟩ | ⟨hkb, hsemb⟩
          · have hk' : b - 1 - (b - a) + (k' + 1 - a) < m := by omega
            have heq : (⟨m - 1 - (b - 1 - (b - a) + (k' + 1 - a)), by omega⟩ : Fin (s + 1)) =
                ⟨m + 1 - 1 - (b - 1 - z.1 + (k' + 1)), by omega⟩ := by ext; dsimp; omega
            rw [← heq]; exact hba (k' + 1 - a) hk' hsema
          · have hk' : b - 1 - 0 + (k' + 1 - b) < m := by omega
            have heq : (⟨m - 1 - (b - 1 - 0 + (k' + 1 - b)), by omega⟩ : Fin (s + 1)) =
                ⟨m + 1 - 1 - (b - 1 - z.1 + (k' + 1)), by omega⟩ := by ext; dsimp; omega
            rw [← heq]; exact h0 (k' + 1 - b) hk' hsemb
      · intro hall
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro k hk hsem
          dsimp only at hk
          have hsem' : inSemigroup a b (k + b) = true :=
            (inSemigroup_pos_iff a b (k + b) ha hb1 (by omega)).mpr
              (Or.inr ⟨by omega, by simpa using hsem⟩)
          have hk' : b - 1 - z.1 + (k + b) < m + 1 := by omega
          have heq : (⟨m + 1 - 1 - (b - 1 - z.1 + (k + b)), by omega⟩ : Fin (s + 1)) =
              ⟨m - 1 - (b - 1 - 0 + k), by omega⟩ := by ext; dsimp; omega
          rw [← heq]; exact hall (k + b) hk' hsem'
        · intro k hk hsem
          dsimp only at hk
          have hsem' : inSemigroup a b (k + a) = true :=
            (inSemigroup_pos_iff a b (k + a) ha hb1 (by omega)).mpr
              (Or.inl ⟨by omega, by simpa using hsem⟩)
          have hk' : b - 1 - z.1 + (k + a) < m + 1 := by omega
          have heq : (⟨m + 1 - 1 - (b - 1 - z.1 + (k + a)), by omega⟩ : Fin (s + 1)) =
              ⟨m - 1 - (b - 1 - (b - a) + k), by omega⟩ := by ext; dsimp; omega
          rw [← heq]; exact hall (k + a) hk' hsem'
        · have hk0 : b - 1 - z.1 + 0 < m + 1 := by omega
          have heq : (⟨m + 1 - 1 - (b - 1 - z.1 + 0), by omega⟩ : Fin (s + 1)) = ⟨m, hms⟩ := by
            ext; dsimp; omega
          rw [← heq]; exact hall 0 hk0 (inSemigroup_zero a b ha hb1)

/-- Number of elements of the numerical semigroup `⟨a, b⟩` that are `≤ m` (`0` if `m < 0`). -/
def semigroupCount (a b : ℕ) (m : ℤ) : ℕ :=
  if m < 0 then 0
  else ((Finset.range (m.toNat + 1)).filter (fun k => inSemigroup a b k)).card

/-- Ternary entropy `H*(p) = -p log p - (1 - p) log ((1 - p) / 2)`. -/
noncomputable def ternaryEnt (p : ℝ) : ℝ :=
  shannonTerm p + 2 * shannonTerm ((1 - p) / 2)

/-- Exact conditional entropy at backward lag `ℓ` in the `(a, b)` renewal-path process. -/
noncomputable def rpLagEnt (a b : ℕ) (p : ℝ) (ℓ : ℕ) : ℝ :=
  (p ^ semigroupCount a b ((ℓ : ℤ) - a) + p ^ semigroupCount a b ((ℓ : ℤ) - b) -
    2 * p ^ (semigroupCount a b ℓ - 1)) * Real.log 2 +
    p ^ (semigroupCount a b ℓ - 1) * ternaryEnt p

/-! ## 4. Product probability space and conditional entropy calculation -/

/-- Single-step draw probability on `Fin 3 × Bool`. -/
noncomputable def rpDrawWeight (p : ℝ) (du : Fin 3 × Bool) : ℝ :=
  (if du.1 = 0 then p else (1 - p) / 2) * (1 / 2)

lemma rpDrawWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (du : Fin 3 × Bool) :
    0 ≤ rpDrawWeight p du := by
  unfold rpDrawWeight; split_ifs <;> linarith

lemma sum_rpDrawWeight (p : ℝ) : ∑ du : Fin 3 × Bool, rpDrawWeight p du = 1 := by
  rw [Fintype.sum_prod_type]
  simp [rpDrawWeight, Fin.sum_univ_three]
  ring

/-- Product probability law on `Fin m → Fin 3 × Bool`. -/
noncomputable def rpProdLaw (p : ℝ) (m : ℕ) (ω : Fin m → Fin 3 × Bool) : ℝ :=
  ∏ i : Fin m, rpDrawWeight p (ω i)

lemma rpProdLaw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ)
    (ω : Fin m → Fin 3 × Bool) : 0 ≤ rpProdLaw p m ω :=
  Finset.prod_nonneg fun _ _ => rpDrawWeight_nonneg hp0 hp1 _

lemma sum_rpProdLaw (p : ℝ) (m : ℕ) :
    ∑ ω : Fin m → Fin 3 × Bool, rpProdLaw p m ω = 1 := by
  unfold rpProdLaw
  rw [← Fintype.prod_sum (fun (_ : Fin m) (du : Fin 3 × Bool) => rpDrawWeight p du)]
  simp [sum_rpDrawWeight]

/-- Probability under `rpProdLaw p m` that every index in `T : Finset (Fin m)` draws `0`. -/
lemma sum_rpProdLaw_allZero {p : ℝ} (m : ℕ) (T : Finset (Fin m)) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Fin 3 × Bool => ∀ i ∈ T, (ω i).1 = 0),
      rpProdLaw p m ω = p ^ T.card := by
  let f : Fin m → (Fin 3 × Bool) → ℝ := fun i du =>
    if i ∈ T then (if du.1 = 0 then rpDrawWeight p du else 0) else rpDrawWeight p du
  have hsum : ∀ (ω : Fin m → Fin 3 × Bool),
      (if ∀ i ∈ T, (ω i).1 = 0 then rpProdLaw p m ω else 0) =
        ∏ i : Fin m, f i (ω i) := by
    intro ω
    by_cases h : ∀ i ∈ T, (ω i).1 = 0
    · rw [if_pos h]; unfold rpProdLaw
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      by_cases hi : i ∈ T
      · rw [if_pos hi, if_pos (h i hi)]
      · rw [if_neg hi]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i0, hi0, hne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [f, hi0, hne])
  rw [Finset.sum_filter]
  simp_rw [hsum]
  rw [← Fintype.prod_sum f]
  have hfac : ∀ i : Fin m, (∑ du : Fin 3 × Bool, f i du) = if i ∈ T then p else 1 := by
    intro i
    dsimp only [f]
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      simp [rpDrawWeight, Fin.sum_univ_three]
      ring
    · simp only [hi, ↓reduceIte, sum_rpDrawWeight]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  apply congrArg Finset.card
  ext i; simp

lemma clampCoord_eq_iff {x : ℤ} (hx : x ∈ Finset.Icc (-1 : ℤ) 1) (y : Finset.Icc (-1 : ℤ) 1) :
    clampCoord x = y ↔ x = y.1 := by
  unfold clampCoord
  rw [dif_pos hx, Subtype.ext_iff]

/-- Pushforward entropy of `rpChooseCoeff s0 s1` under `rpDrawWeight p`. -/
lemma finEntropy_chooseCoeff (p : ℝ) (s0 s1 : AllowedSet) :
    finEntropy (pushforwardLaw (rpDrawWeight p)
      (fun du => clampCoord (rpChooseCoeff s0 s1 du))) =
      if s0.isFree && s1.isFree then ternaryEnt p
      else if s0.isFree || s1.isFree then Real.log 2
      else 0 := by
  have hset : (Finset.univ : Finset (Finset.Icc (-1 : ℤ) 1)) =
      {⟨-1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have hpush : ∀ (y : Finset.Icc (-1 : ℤ) 1),
      pushforwardLaw (rpDrawWeight p) (fun du => clampCoord (rpChooseCoeff s0 s1 du)) y =
        ∑ d : Fin 3, ∑ u : Bool,
          if rpChooseCoeff s0 s1 (d, u) = y.1 then rpDrawWeight p (d, u) else 0 := by
    intro y
    unfold pushforwardLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [clampCoord_eq_iff (rpChooseCoeff_mem_Icc s0 s1 (d, u)) y]
  unfold finEntropy
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hpush]
  have hsh0 : shannonTerm 0 = 0 := by simp [shannonTerm]
  have hsh1 : shannonTerm 1 = 0 := by simp [shannonTerm]
  have hsh_half : shannonTerm (1 / 2 : ℝ) * 2 = Real.log 2 := by
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    simp only [shannonTerm, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hlog]
    ring
  have hhalf_eq : (1 / 2 : ℝ) + p * (-1 / 2) = (1 - p) / 2 := by ring
  cases s0 <;> cases s1
  all_goals
    simp only [AllowedSet.isFree, Bool.and_self, Bool.and_false, Bool.false_and,
      Bool.or_self, Bool.or_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true,
      Fin.sum_univ_three, Fintype.sum_bool, rpChooseCoeff, rpDrawWeight,
      Fin.isValue, Fin.reduceEq]
    norm_num
    ring_nf
    try simp only [hsh0, hsh1, zero_mul, add_zero, zero_add]
  · exact hsh_half
  · exact hsh_half
  · exact hsh_half
  · exact hsh_half
  · rw [hhalf_eq]; unfold ternaryEnt; ring

/-- General product-law conditional entropy formula: conditioning on the first `ℓ` coordinates
when `X ω = g (prefix ℓ ω) (ω ℓ)`. -/
lemma rvCondEntropy_rpPrefix {γ : Type*} [Fintype γ] [DecidableEq γ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s ℓ : ℕ} (hℓ : ℓ < s + 1)
    (g : (Fin ℓ → Fin 3 × Bool) → (Fin 3 × Bool) → γ) :
    let F : (Fin (s + 1) → Fin 3 × Bool) → (Fin ℓ → Fin 3 × Bool) :=
      fun ω i => ω ⟨i.1, by omega⟩
    rvCondEntropy (rpProdLaw p (s + 1)) (fun ω => g (F ω) (ω ⟨ℓ, hℓ⟩)) F =
      ∑ z : Fin ℓ → Fin 3 × Bool,
        rpProdLaw p ℓ z * finEntropy (pushforwardLaw (rpDrawWeight p) (g z)) := by
  intro F
  have h1p : 0 < 1 - p := by linarith
  have hw_pos : ∀ du, 0 < rpDrawWeight p du := fun du => by
    unfold rpDrawWeight; split_ifs <;> positivity
  let splitEquiv : (Fin (s + 1) → Fin 3 × Bool) ≃
      (Fin ℓ → Fin 3 × Bool) × (Fin 3 × Bool) × (Fin (s - ℓ) → Fin 3 × Bool) :=
    { toFun := fun ω =>
        (fun i => ω ⟨i.1, by omega⟩, ω ⟨ℓ, hℓ⟩, fun j => ω ⟨ℓ + 1 + j.1, by omega⟩)
      invFun := fun ⟨z, d, w⟩ i =>
        if h1 : i.1 < ℓ then z ⟨i.1, h1⟩
        else if h2 : i.1 = ℓ then d
        else w ⟨i.1 - (ℓ + 1), by omega⟩
      left_inv := fun ω => by
        funext i; dsimp only
        by_cases h1 : i.1 < ℓ
        · rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : i.1 = ℓ
          · rw [dif_pos h2]; congr 1; exact Fin.ext h2.symm
          · rw [dif_neg h2]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨z, d, w⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.2]
        · simp
        · funext j; simp [show ¬ (ℓ + 1 + j.1 < ℓ) by omega, show ¬ (ℓ + 1 + j.1 = ℓ) by omega] }
  have hprod_split : ∀ ω : Fin (s + 1) → Fin 3 × Bool,
      rpProdLaw p (s + 1) ω =
        rpProdLaw p ℓ (splitEquiv ω).1 *
        rpDrawWeight p (splitEquiv ω).2.1 *
        rpProdLaw p (s - ℓ) (splitEquiv ω).2.2 := by
    intro ω
    unfold rpProdLaw
    let I1 : Finset (Fin (s + 1)) := Finset.univ.filter fun i => i.1 < ℓ
    let I2 : Finset (Fin (s + 1)) := {⟨ℓ, hℓ⟩}
    let I3 : Finset (Fin (s + 1)) := Finset.univ.filter fun i => ℓ < i.1
    have hdisj12 : Disjoint I1 I2 := by
      rw [Finset.disjoint_singleton_right]; simp [I1]
    have hdisj123 : Disjoint (I1 ∪ I2) I3 := by
      rw [Finset.disjoint_left]
      intro i hi12 hi3
      simp only [I1, I2, I3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff] at hi12 hi3
      omega
    have hunion : (Finset.univ : Finset (Fin (s + 1))) = (I1 ∪ I2) ∪ I3 := by
      ext i
      simp only [I1, I2, I3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, Fin.ext_iff, true_and, true_iff]
      omega
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj123, Finset.prod_union hdisj12, Finset.prod_singleton]
    congr 1
    · congr 1
      refine Finset.prod_bij (fun i (hi : i ∈ I1) => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin ℓ))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => by have := congrArg Fin.val h; dsimp at this; exact Fin.ext this)
        (fun j _ => ⟨⟨j.1, by omega⟩, by simp [I1, j.2], by ext; rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun i (hi : i ∈ I3) =>
          (⟨i.1 - (ℓ + 1), by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (s - ℓ)))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨ℓ + 1 + j.1, by omega⟩,
          by simp only [I3, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          by ext; dsimp; omega⟩)
        (fun i hi => by
          have h1 : ℓ < i.1 := (Finset.mem_filter.mp hi).2
          dsimp [splitEquiv]; congr 2; exact Fin.ext (by dsimp; omega))
  have hpushF : ∀ z : Fin ℓ → Fin 3 × Bool,
      pushforwardLaw (rpProdLaw p (s + 1)) F z = rpProdLaw p ℓ z := by
    intro z
    unfold pushforwardLaw
    rw [← Equiv.sum_comp splitEquiv.symm]
    have hFsymm : ∀ x, F (splitEquiv.symm x) = x.1 := fun ⟨z', d, w⟩ => by
      funext i; simp [F, splitEquiv, i.2]
    simp_rw [hprod_split, Equiv.apply_symm_apply, hFsymm]
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ z' : Fin ℓ → Fin 3 × Bool,
        (∑ x : (Fin 3 × Bool) × (Fin (s - ℓ) → Fin 3 × Bool),
          if z' = z then rpProdLaw p ℓ z' * rpDrawWeight p x.1 * rpProdLaw p (s - ℓ) x.2 else 0) =
          if z' = z then rpProdLaw p ℓ z' else 0 := by
      intro z'
      rw [Fintype.sum_prod_type]
      by_cases hz : z' = z
      · simp only [hz, ↓reduceIte]
        simp_rw [← Finset.mul_sum, sum_rpProdLaw, mul_one, ← Finset.mul_sum,
          sum_rpDrawWeight, mul_one]
      · simp [hz]
    rw [Finset.sum_congr rfl fun z' _ => hcollapse z']
    simp
  have hcond : ∀ (z : Fin ℓ → Fin 3 × Bool) (y : γ),
      rvCondLaw (rpProdLaw p (s + 1)) (fun ω => g (F ω) (ω ⟨ℓ, hℓ⟩)) F z y =
        pushforwardLaw (rpDrawWeight p) (g z) y := by
    intro z y
    have hpos : 0 < rpProdLaw p ℓ z := Finset.prod_pos fun _ _ => hw_pos _
    unfold rvCondLaw
    rw [hpushF z, if_neg (ne_of_gt hpos)]
    have hnum : (∑ ω : Fin (s + 1) → Fin 3 × Bool,
          if g (F ω) (ω ⟨ℓ, hℓ⟩) = y ∧ F ω = z then rpProdLaw p (s + 1) ω else 0) =
        rpProdLaw p ℓ z * pushforwardLaw (rpDrawWeight p) (g z) y := by
      rw [← Equiv.sum_comp splitEquiv.symm]
      have hFsymm : ∀ x, F (splitEquiv.symm x) = x.1 := fun ⟨z', d, w⟩ => by
        funext i; simp [F, splitEquiv, i.2]
      have hdsymm : ∀ x, (splitEquiv.symm x) ⟨ℓ, hℓ⟩ = x.2.1 := fun ⟨z', d, w⟩ => by
        simp [splitEquiv]
      simp_rw [hprod_split, Equiv.apply_symm_apply, hFsymm, hdsymm]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ z' : Fin ℓ → Fin 3 × Bool,
          (∑ x : (Fin 3 × Bool) × (Fin (s - ℓ) → Fin 3 × Bool),
            if g z' x.1 = y ∧ z' = z then
              rpProdLaw p ℓ z' * rpDrawWeight p x.1 * rpProdLaw p (s - ℓ) x.2
            else 0) =
          if z' = z then rpProdLaw p ℓ z' * pushforwardLaw (rpDrawWeight p) (g z') y else 0 := by
        intro z'
        by_cases hz : z' = z
        · simp only [hz, and_true, ↓reduceIte]
          rw [Fintype.sum_prod_type]
          unfold pushforwardLaw
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hgy : g z d = y
          · simp only [hgy, ↓reduceIte]
            rw [← Finset.mul_sum, sum_rpProdLaw, mul_one]
          · simp [hgy]
        · simp [hz]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hnum, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  unfold rvCondEntropy
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hpushF z]
  congr 1
  unfold finEntropy
  refine Finset.sum_congr rfl fun y _ => by rw [hcond z y]

/-- Exact backward-step conditional entropy equals `rpLagEnt a b p ℓ`. -/
theorem rpBackCoeff_condEntropy {a b s ℓ : ℕ} (ha : 1 ≤ a) (hab : a < b) (hℓ : ℓ < s + 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F : (Fin (s + 1) → Fin 3 × Bool) → (Fin ℓ → Fin 3 × Bool) :=
      fun ω i => ω ⟨i.1, by omega⟩
    rvCondEntropy (rpProdLaw p (s + 1))
      (fun ω => clampCoord (rpBackCoeff a b s ha hab ω ℓ hℓ)) F =
      rpLagEnt a b p ℓ := by
  intro F
  let extend : (Fin ℓ → Fin 3 × Bool) → (Fin (s + 1) → Fin 3 × Bool) :=
    fun z i => if h : i.1 < ℓ then z ⟨i.1, h⟩ else (0, false)
  let s0Of (z : Fin ℓ → Fin 3 × Bool) : AllowedSet :=
    rpBackState a b s ha hab (extend z) ℓ ⟨0, by omega⟩
  let s1Of (z : Fin ℓ → Fin 3 × Bool) : AllowedSet :=
    rpBackState a b s ha hab (extend z) ℓ ⟨b - a, by omega⟩
  have hcoeff_eq : ∀ ω : Fin (s + 1) → Fin 3 × Bool,
      clampCoord (rpBackCoeff a b s ha hab ω ℓ hℓ) =
        clampCoord (rpChooseCoeff (s0Of (F ω)) (s1Of (F ω)) (ω ⟨ℓ, hℓ⟩)) := by
    intro ω
    have hst : rpBackState a b s ha hab ω ℓ = rpBackState a b s ha hab (extend (F ω)) ℓ :=
      rpBackState_depends_prefix a b s ha hab ω (extend (F ω)) ℓ (fun j hj => by
        simp [extend, F, hj])
    simp [rpBackCoeff, s0Of, s1Of, hst]
  have hcongr : rvCondEntropy (rpProdLaw p (s + 1))
        (fun ω => clampCoord (rpBackCoeff a b s ha hab ω ℓ hℓ)) F =
      rvCondEntropy (rpProdLaw p (s + 1))
        (fun ω => clampCoord (rpChooseCoeff (s0Of (F ω)) (s1Of (F ω)) (ω ⟨ℓ, hℓ⟩))) F := by
    simp_rw [hcoeff_eq]
  rw [hcongr, rvCondEntropy_rpPrefix hp0 hp1 hℓ
    (fun z du => clampCoord (rpChooseCoeff (s0Of z) (s1Of z) du))]
  simp_rw [finEntropy_chooseCoeff p]
  let T0 : Finset (Fin ℓ) := Finset.univ.filter fun i =>
    b ≤ ℓ - i.1 ∧ inSemigroup a b (ℓ - i.1 - b) = true
  let T1 : Finset (Fin ℓ) := Finset.univ.filter fun i =>
    a ≤ ℓ - i.1 ∧ inSemigroup a b (ℓ - i.1 - a) = true
  have hs0_iff : ∀ z : Fin ℓ → Fin 3 × Bool,
      (s0Of z).isFree = true ↔ ∀ i ∈ T0, (z i).1 = 0 := by
    intro z
    rw [show (s0Of z).isFree = (rpBackState a b s ha hab (extend z) ℓ ⟨0, by omega⟩).isFree from rfl,
      rpBackState_isFree_iff a b s ha hab (extend z) ℓ (by omega) ⟨0, by omega⟩]
    constructor
    · intro h i hi
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hk : b - 1 - 0 + (ℓ - i.1 - b) < ℓ := by omega
      have h' := h (ℓ - i.1 - b) hk hi.2
      have hidx : ℓ - 1 - (b - 1 + (ℓ - i.1 - b)) = i.1 := by omega
      simp only [extend, Nat.sub_zero] at h'
      rw [dif_pos (by omega)] at h'
      have hfin : (⟨ℓ - 1 - (b - 1 + (ℓ - i.1 - b)), by omega⟩ : Fin ℓ) = i := Fin.ext hidx
      rwa [hfin] at h'
    · intro h k hk hsem
      dsimp only at hk
      have hidx_lt : ℓ - 1 - (b - 1 + k) < ℓ := by omega
      let i : Fin ℓ := ⟨ℓ - 1 - (b - 1 + k), hidx_lt⟩
      have hi : i ∈ T0 := by
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, i]
        have h1 : b ≤ ℓ - (ℓ - 1 - (b - 1 + k)) := by omega
        exact ⟨h1, by convert hsem using 2; omega⟩
      have h' := h i hi
      simp only [extend, Nat.sub_zero]
      rw [dif_pos hidx_lt]
      exact h'
  have hs1_iff : ∀ z : Fin ℓ → Fin 3 × Bool,
      (s1Of z).isFree = true ↔ ∀ i ∈ T1, (z i).1 = 0 := by
    intro z
    rw [show (s1Of z).isFree = (rpBackState a b s ha hab (extend z) ℓ ⟨b - a, by omega⟩).isFree from rfl,
      rpBackState_isFree_iff a b s ha hab (extend z) ℓ (by omega) ⟨b - a, by omega⟩]
    constructor
    · intro h i hi
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hk : b - 1 - (b - a) + (ℓ - i.1 - a) < ℓ := by omega
      have h' := h (ℓ - i.1 - a) hk hi.2
      have hidx : ℓ - 1 - (b - 1 - (b - a) + (ℓ - i.1 - a)) = i.1 := by omega
      simp only [extend] at h'
      rw [dif_pos (by omega)] at h'
      have hfin : (⟨ℓ - 1 - (b - 1 - (b - a) + (ℓ - i.1 - a)), by omega⟩ : Fin ℓ) = i := Fin.ext hidx
      rwa [hfin] at h'
    · intro h k hk hsem
      dsimp only at hk
      have hidx_lt : ℓ - 1 - (b - 1 - (b - a) + k) < ℓ := by omega
      let i : Fin ℓ := ⟨ℓ - 1 - (b - 1 - (b - a) + k), hidx_lt⟩
      have hi : i ∈ T1 := by
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, i]
        have h1 : a ≤ ℓ - (ℓ - 1 - (b - 1 - (b - a) + k)) := by omega
        exact ⟨h1, by convert hsem using 2; omega⟩
      have h' := h i hi
      simp only [extend]
      rw [dif_pos hidx_lt]
      exact h'
  have hcard_T0 : T0.card = semigroupCount a b ((ℓ : ℤ) - b) := by
    unfold semigroupCount
    by_cases hlb : (ℓ : ℤ) - b < 0
    · rw [if_pos hlb]
      have hemp : T0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi; simp only [T0, Finset.mem_filter] at hi; omega
      rw [hemp, Finset.card_empty]
    · rw [if_neg hlb]
      refine Finset.card_bij (fun i _ => ℓ - i.1 - b) ?_ ?_ ?_
      · intro i hi
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨ℓ - b - k, by omega⟩, ?_, by dsimp; omega⟩
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by convert hk.2 using 2; omega⟩
  have hcard_T1 : T1.card = semigroupCount a b ((ℓ : ℤ) - a) := by
    unfold semigroupCount
    by_cases hla : (ℓ : ℤ) - a < 0
    · rw [if_pos hla]
      have hemp : T1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi; simp only [T1, Finset.mem_filter] at hi; omega
      rw [hemp, Finset.card_empty]
    · rw [if_neg hla]
      refine Finset.card_bij (fun i _ => ℓ - i.1 - a) ?_ ?_ ?_
      · intro i hi
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨ℓ - a - k, by omega⟩, ?_, by dsimp; omega⟩
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by convert hk.2 using 2; omega⟩
  have hcard_union : (T0 ∪ T1).card = semigroupCount a b ℓ - 1 := by
    unfold semigroupCount
    rw [if_neg (by omega)]
    have hS_split : ((Finset.range (ℓ + 1)).filter (fun k => inSemigroup a b k)) =
        insert 0 (((Finset.range (ℓ + 1)).filter (fun k => 0 < k ∧ inSemigroup a b k))) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · intro ⟨hk1, hk2⟩
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨hk1, hpos, hk2⟩
      · rintro (rfl | ⟨hk1, _, hk2⟩)
        · exact ⟨by omega, inSemigroup_zero a b ha (by omega)⟩
        · exact ⟨hk1, hk2⟩
    have h0_notMem : (0 : ℕ) ∉ (Finset.range (ℓ + 1)).filter (fun k => 0 < k ∧ inSemigroup a b k) := by
      simp
    rw [show ((ℓ : ℤ).toNat) = ℓ from rfl, hS_split, Finset.card_insert_of_notMem h0_notMem,
      Nat.add_sub_cancel]
    refine Finset.card_bij (fun i _ => ℓ - i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_union, T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, (inSemigroup_pos_iff a b (ℓ - i.1) ha (by omega) (by omega)).mpr ?_⟩
      rcases hi with h0 | h1
      · exact Or.inr h0
      · exact Or.inl h1
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨ℓ - k, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_union, T0, T1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos := (inSemigroup_pos_iff a b k ha (by omega) hk.2.1).mp hk.2.2
      have hsub : ℓ - (ℓ - k) = k := by omega
      rw [hsub]
      rcases hpos with h1 | h0
      · exact Or.inr h1
      · exact Or.inl h0
  have hpoint : ∀ z : Fin ℓ → Fin 3 × Bool,
      rpProdLaw p ℓ z *
        (if (s0Of z).isFree && (s1Of z).isFree then ternaryEnt p
         else if (s0Of z).isFree || (s1Of z).isFree then Real.log 2 else 0) =
      ((if (s1Of z).isFree then rpProdLaw p ℓ z else 0) +
       (if (s0Of z).isFree then rpProdLaw p ℓ z else 0) -
       2 * (if (s0Of z).isFree && (s1Of z).isFree then rpProdLaw p ℓ z else 0)) * Real.log 2 +
      (if (s0Of z).isFree && (s1Of z).isFree then rpProdLaw p ℓ z else 0) * ternaryEnt p := by
    intro z
    cases (s0Of z).isFree <;> cases (s1Of z).isFree <;>
      simp only [Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        ite_true, ite_false, Bool.false_eq_true] <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum0 : (∑ z : Fin ℓ → Fin 3 × Bool, if (s0Of z).isFree = true then rpProdLaw p ℓ z else 0) =
      p ^ semigroupCount a b ((ℓ : ℤ) - b) := by
    rw [← Finset.sum_filter, ← hcard_T0, ← sum_rpProdLaw_allZero ℓ T0]
    refine Finset.sum_congr (by ext z; simp [hs0_iff]) (fun _ _ => rfl)
  have hsum1 : (∑ z : Fin ℓ → Fin 3 × Bool, if (s1Of z).isFree = true then rpProdLaw p ℓ z else 0) =
      p ^ semigroupCount a b ((ℓ : ℤ) - a) := by
    rw [← Finset.sum_filter, ← hcard_T1, ← sum_rpProdLaw_allZero ℓ T1]
    refine Finset.sum_congr (by ext z; simp [hs1_iff]) (fun _ _ => rfl)
  have hsum01 : (∑ z : Fin ℓ → Fin 3 × Bool,
        if ((s0Of z).isFree && (s1Of z).isFree) = true then rpProdLaw p ℓ z else 0) =
      p ^ (semigroupCount a b ℓ - 1) := by
    rw [← Finset.sum_filter, ← hcard_union, ← sum_rpProdLaw_allZero ℓ (T0 ∪ T1)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hs0_iff, hs1_iff,
      Finset.mem_union]
    exact ⟨fun ⟨h0, h1⟩ i hi => hi.elim (h0 i) (h1 i),
      fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩⟩
  rw [hsum0, hsum1, hsum01]
  rfl

lemma rpLagEnt_nonneg {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℓ : ℕ) : 0 ≤ rpLagEnt a b p ℓ := by
  have h := rpBackCoeff_condEntropy (s := ℓ) ha hab (Nat.lt_succ_self ℓ) hp0 hp1
  rw [← h]
  exact rvCondEntropy_nonneg (rpProdLaw_nonneg hp0.le hp1.le _) _ _

end EqualSumsRandomSets
