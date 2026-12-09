import EqualSumsRandomSets.UpperCertCore

/-!
# Upper-Bound Certificate Tables, Node Deficits, and Universal Scalar Cap

Embeds the exact integer certificate tables (`pairCapsList`, `sevenCapsList`, `fifteenCapsList`,
`greatSixPrices`), defines the restriction maps `restrictForm` and `nodeDeficit`, and proves the
universal scalar entropy cap `scalar_nodeDeficit_bound_of_d4` for every subset `X ⊆ (Fin r → Bool)`
with `|X| ≤ 128` using Kupavskii–Weltge (2022) Theorem 1, Kupavskii–Tsarev (2024) Theorem 3,
`logCapNat`, and the `d = 4` orbit table (discharged unconditionally in `UpperCertLowRank/Orbits.lean`).
-/

namespace EqualSumsRandomSets

open scoped BigOperators
open Finset

/-! ## 1. Rank-4 Table, `bBound`, and Scalar Entropy Cap -/

/-- Exact rank-4 `|B_0|` upper bound table from full-rank `{0, 1}^4` orbit enumeration. -/
def d4Table (m : ℕ) : ℕ :=
  if m ≤ 5 then 16
  else if m ≤ 6 then 12
  else if m ≤ 7 then 10
  else if m ≤ 8 then 9
  else if m ≤ 9 then 8
  else if m ≤ 10 then 7
  else if m ≤ 12 then 6
  else 5

/-- Predicate stating the exact `d = 4` Boolean-affine-form count bound (discharged in `Orbits.lean`). -/
def D4TableHyp : Prop :=
  ∀ (X4 : Finset (Fin 4 → Bool)), boolAffineRank X4 = 4 →
    (boolAffineForms X4).card ≤ 2 * d4Table X4.card - 1

/-- Upper bound `bBound m d` on the number `|B_0|` of `0`-anchored Boolean affine forms on an
`m`-point Boolean set of affine rank `d`. -/
def bBound (m d : ℕ) : ℕ :=
  let b0 := min (2 ^ d) (((d + 1) * 2 ^ d) / m)
  let b1 := if d + 2 ≤ m then min b0 (max (d + 1) ((d * 2 ^ d + 2 * d) / m)) else b0
  if d = 4 then min b1 (d4Table m) else b1

/-- Minimum possible affine rank `⌈log₂ m⌉ = (m - 1).bitLen` of an `m`-point Boolean set. -/
def minRank (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else fastLog2 (m - 1) + 1

lemma minRank_le_boolAffineRank {r : ℕ} {X : Finset (Fin r → Bool)} (hX : 2 ≤ X.card) :
    minRank X.card ≤ boolAffineRank X := by
  unfold minRank
  have hnot : ¬ X.card ≤ 1 := by omega
  rw [if_neg hnot]
  have hpow := card_le_two_pow_boolAffineRank X
  by_contra hlt
  rw [fastLog2_eq_log2] at hlt; have hle : boolAffineRank X ≤ Nat.log2 (X.card - 1) := by omega
  have h2 : 2 ^ boolAffineRank X ≤ 2 ^ Nat.log2 (X.card - 1) := Nat.pow_le_pow_right (by norm_num) hle
  have h3 : 2 ^ Nat.log2 (X.card - 1) ≤ X.card - 1 := Nat.log2_self_le (by omega)
  omega

/-- Single-rank scalar entropy cap `logCapNat(2 * bBound m d - 1) - U_CAP * d` (in units of `10^(-7)`). -/
def scalarAtRank (m d : ℕ) : ℤ :=
  (logCapNat (2 * bBound m d - 1) : ℤ) - (U_CAP * d : ℤ)

/-- Maximum scalar entropy cap over `d ∈ [max (minRank m) low, min (m - 1) high]`. -/
def scalarCap (m low high : ℕ) : ℤ :=
  if m ≤ 1 then 0
  else
    let lo := max (minRank m) low
    let hi := min (m - 1) high
    if hi < lo then -10000000000000000
    else
      (List.range (hi - lo + 1)).foldl (fun acc t => max acc (scalarAtRank m (lo + t)))
        (-10000000000000000)

/-- Default full-range scalar cap `scalar(m)` (`low = 0, high = 128`). -/
def scalarCapFull (m : ℕ) : ℤ := scalarCap m 0 128

private lemma foldl_max_ge (l : List ℕ) (f : ℕ → ℤ) (init : ℤ) :
    init ≤ l.foldl (fun acc t => max acc (f t)) init ∧
    ∀ t ∈ l, f t ≤ l.foldl (fun acc t => max acc (f t)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨(le_max_left init (f a)).trans h1, fun t ht => ?_⟩
    rcases ht with rfl | htl
    · exact (le_max_right init (f t)).trans h1
    · exact h2 t htl

lemma scalarAtRank_le_scalarCap {m d low high : ℕ} (hm : 2 ≤ m)
    (hlo : max (minRank m) low ≤ d) (hhi : d ≤ min (m - 1) high) :
    scalarAtRank m d ≤ scalarCap m low high := by
  unfold scalarCap
  have hm1 : ¬ m ≤ 1 := by omega
  have hle : ¬ min (m - 1) high < max (minRank m) low := by omega
  rw [if_neg hm1, if_neg hle]
  have hmem : d - max (minRank m) low ∈ List.range (min (m - 1) high - max (minRank m) low + 1) :=
    List.mem_range.mpr (by omega)
  have h := (foldl_max_ge (List.range (min (m - 1) high - max (minRank m) low + 1))
    (fun t => scalarAtRank m (max (minRank m) low + t)) (-10000000000000000)).2 _ hmem
  rwa [show max (minRank m) low + (d - max (minRank m) low) = d by omega] at h

/-- **Universal Scalar Entropy Bound** for `2 ≤ |X| ≤ 128` and `low ≤ boolAffineRank X ≤ high`. -/
theorem scalar_entropy_bound_of_d4 (hd4_table : D4TableHyp)
    {r : ℕ} (X : Finset (Fin r → Bool)) (hm2 : 2 ≤ X.card) (hm128 : X.card ≤ 128)
    {low high : ℕ} (hlow : low ≤ boolAffineRank X) (hhigh : boolAffineRank X ≤ high)
    (p : {f // f ∈ boolAffineForms X} → ℝ) (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    finEntropy p - (boolAffineRank X : ℝ) ≤ (scalarCap X.card low high : ℝ) / (U_CAP : ℝ) := by
  set m := X.card
  set d := boolAffineRank X
  have hd_min : minRank m ≤ d := minRank_le_boolAffineRank hm2
  have hd_max : d ≤ m - 1 := boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega))
  obtain ⟨b, hb1, hcard_eq, hb_pow, hb_kw, hb_kt⟩ := boolAffineForms_card_bounds X hm2
  have hb_le : b ≤ bBound m d := by
    unfold bBound
    have hb0 : b ≤ min (2 ^ d) (((d + 1) * 2 ^ d) / m) :=
      le_min hb_pow (Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using hb_kw))
    have hb1' : b ≤ if d + 2 ≤ m then min (min (2 ^ d) (((d + 1) * 2 ^ d) / m))
        (max (d + 1) ((d * 2 ^ d + 2 * d) / m)) else min (2 ^ d) (((d + 1) * 2 ^ d) / m) := by
      split_ifs with hdm
      · refine le_min hb0 ?_
        rcases hb_kt hdm with h | h
        · exact le_max_of_le_left h
        · exact le_max_of_le_right (Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using h))
      · exact hb0
    by_cases hd4 : d = 4
    · rw [if_pos hd4]
      refine le_min hb1' ?_
      obtain ⟨idx, hproj_inj, hrank_img, _, _, ⟨e, _⟩⟩ :=
        exists_cube_iso_of_boolAffineRank X (Finset.card_pos.mp (by omega))
      set Y := X.image (fun x (j : Fin (boolAffineRank X)) => x (idx j))
      have hcard_img : Y.card = X.card := Finset.card_image_of_injOn hproj_inj
      have hforms_eq : (boolAffineForms Y).card = (boolAffineForms X).card := by
        simpa [Fintype.card_coe] using Fintype.card_congr e
      have hcast4 : ∀ (k : ℕ), k = 4 → ∀ (Z : Finset (Fin k → Bool)), boolAffineRank Z = k →
          (boolAffineForms Z).card ≤ 2 * d4Table Z.card - 1 := by
        rintro _ rfl Z hZ; exact hd4_table Z hZ
      have hbd4 := hcast4 (boolAffineRank X) hd4 Y hrank_img
      rw [hcard_img, hforms_eq, hcard_eq] at hbd4; dsimp only [m]; omega
    · rw [if_neg hd4]
      exact hb1'
  have hcard_le : (boolAffineForms X).card ≤ 2 * bBound m d - 1 := by omega
  have hcard_pos : 1 ≤ (boolAffineForms X).card := by omega
  have hent := finEntropy_le_log_card hp0 hp1
  rw [Fintype.card_coe] at hent
  have hlog1 : Real.log ((boolAffineForms X).card : ℝ) ≤ Real.log ((2 * bBound m d - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le)
  have hlog2 := log_le_logCapNat (by omega : 1 ≤ 2 * bBound m d - 1)
  have hUpos : (0 : ℝ) < (U_CAP : ℝ) := by exact_mod_cast U_CAP_pos
  have hrank_le : (scalarAtRank m d : ℝ) ≤ (scalarCap m low high : ℝ) := by
    exact_mod_cast scalarAtRank_le_scalarCap hm2 (max_le hd_min hlow) (le_min hd_max hhigh)
  have hat_eq : (scalarAtRank m d : ℝ) / (U_CAP : ℝ) =
      (logCapNat (2 * bBound m d - 1) : ℝ) / (U_CAP : ℝ) - (d : ℝ) := by
    unfold scalarAtRank; push_cast
    rw [sub_div, mul_div_cancel_left₀ _ hUpos.ne']
  have hdiv_le : (scalarAtRank m d : ℝ) / (U_CAP : ℝ) ≤ (scalarCap m low high : ℝ) / (U_CAP : ℝ) :=
    div_le_div_of_nonneg_right hrank_le hUpos.le
  linarith

/-! ## 2. Restriction Maps, Pushforwards, and `nodeDeficit` -/

/-- Canonical restriction map `boolAffineForms X → boolAffineForms S` for `S ⊆ X`. -/
noncomputable def restrictForm {r : ℕ} {X S : Finset (Fin r → Bool)} (hSX : S ⊆ X)
    (f : {f // f ∈ boolAffineForms X}) : {f // f ∈ boolAffineForms S} :=
  ⟨canonForm S f.1, canonForm_mem_boolAffineForms
    (by obtain ⟨L, c, hLc⟩ := (mem_boolAffineForms.mp f.2).2.2
        exact ⟨L, c, fun x hx => hLc x (hSX hx)⟩)⟩

lemma restrictForm_refl {r : ℕ} (X : Finset (Fin r → Bool)) :
    restrictForm (Finset.Subset.refl X) = id := by
  funext f; exact Subtype.ext (canonForm_eq_self_of_mem f.2)

lemma restrictForm_comp {r : ℕ} {X S T : Finset (Fin r → Bool)} (hTS : T ⊆ S) (hSX : S ⊆ X) :
    restrictForm hTS ∘ restrictForm hSX = restrictForm (hTS.trans hSX) := by
  funext f; exact Subtype.ext (canonForm_of_subset hTS f.1)

lemma pushforwardLaw_id {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    pushforwardLaw p id = p := by
  funext a; unfold pushforwardLaw
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro hn; exact absurd (Finset.mem_univ a) hn

lemma pushforwardLaw_sum_eq_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} (hp1 : ∑ a, p a = 1) (f : α → β) :
    ∑ b, pushforwardLaw p f b = 1 := by
  unfold pushforwardLaw
  rw [Finset.sum_comm]
  have h1 : ∀ a : α, ∑ b : β, (if f a = b then p a else 0) = p a := fun a => by
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp_rw [h1]; exact hp1

/-- Node entropy deficit `H((π_S)_* p) - rank(S)` for `|S| ≥ 2`, and `0` for `|S| ≤ 1`. -/
noncomputable def nodeDeficit {r : ℕ} {X S : Finset (Fin r → Bool)} (hSX : S ⊆ X)
    (p : {f // f ∈ boolAffineForms X} → ℝ) : ℝ :=
  if S.card ≤ 1 then 0
  else finEntropy (pushforwardLaw p (restrictForm hSX)) - (boolAffineRank S : ℝ)

lemma nodeDeficit_eq_zero_of_le_one {r : ℕ} {X S : Finset (Fin r → Bool)} (hSX : S ⊆ X)
    (h1 : S.card ≤ 1) (p : {f // f ∈ boolAffineForms X} → ℝ) :
    nodeDeficit hSX p = 0 := by
  simp [nodeDeficit, h1]

lemma nodeDeficit_self {r : ℕ} {X : Finset (Fin r → Bool)} (h2 : 2 ≤ X.card)
    (p : {f // f ∈ boolAffineForms X} → ℝ) :
    nodeDeficit (Finset.Subset.refl X) p = finEntropy p - (boolAffineRank X : ℝ) := by
  unfold nodeDeficit
  rw [if_neg (by omega), restrictForm_refl, pushforwardLaw_id]

lemma nodeDeficit_pushforward {r : ℕ} {X S T : Finset (Fin r → Bool)}
    (hTS : T ⊆ S) (hSX : S ⊆ X) (p : {f // f ∈ boolAffineForms X} → ℝ) :
    nodeDeficit hTS (pushforwardLaw p (restrictForm hSX)) = nodeDeficit (hTS.trans hSX) p := by
  unfold nodeDeficit
  rw [pushforwardLaw_comp, restrictForm_comp]

lemma scalar_nodeDeficit_bound_of_d4 (hd4_table : D4TableHyp)
    {r : ℕ} {X S : Finset (Fin r → Bool)} (hSX : S ⊆ X) (hm128 : S.card ≤ 128)
    {low high : ℕ} (hlow : 2 ≤ S.card → low ≤ boolAffineRank S)
    (hhigh : 2 ≤ S.card → boolAffineRank S ≤ high)
    {p : {f // f ∈ boolAffineForms X} → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit hSX p ≤ (scalarCap S.card low high : ℝ) / (U_CAP : ℝ) := by
  by_cases h1 : S.card ≤ 1
  · rw [nodeDeficit_eq_zero_of_le_one hSX h1]
    simp [scalarCap, h1]
  · have h2 : 2 ≤ S.card := by omega
    unfold nodeDeficit
    rw [if_neg h1]
    exact scalar_entropy_bound_of_d4 hd4_table S h2 hm128 (hlow h2) (hhigh h2)
      (pushforwardLaw p (restrictForm hSX))
      (pushforwardLaw_nonneg hp0 _) (pushforwardLaw_sum_eq_one hp1 _)

lemma scalar_nodeDeficit_full_of_d4 (hd4_table : D4TableHyp)
    {r : ℕ} {X S : Finset (Fin r → Bool)} (hSX : S ⊆ X) (hm128 : S.card ≤ 128)
    {p : {f // f ∈ boolAffineForms X} → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1) :
    nodeDeficit hSX p ≤ (scalarCapFull S.card : ℝ) / (U_CAP : ℝ) :=
  scalar_nodeDeficit_bound_of_d4 hd4_table hSX hm128 (fun _ => Nat.zero_le _)
    (fun h2 => (boolAffineRank_le_card_sub_one (Finset.card_pos.mp (by omega))).trans (by omega))
    hp0 hp1

/-- Contracted binary-tree split condition: any internal node (`|A| + |B| ≥ 2`) has both sides nonempty. -/
def IsValidSplit {r : ℕ} (A B : Finset (Fin r → Bool)) : Prop :=
  2 ≤ A.card + B.card → 1 ≤ A.card ∧ 1 ≤ B.card

lemma IsValidSplit.symm {r : ℕ} {A B : Finset (Fin r → Bool)} (h : IsValidSplit A B) :
    IsValidSplit B A := fun h2 => let ⟨ha, hb⟩ := h (by omega); ⟨hb, ha⟩

/-! ## 3. Embedded Pair, Seven, Fifteen, and Depth-6 Price Tables -/

/-- Exact 64 pair caps from `shape_joint_caps.json` (`(a, b, cap)` with `a ≤ b`). -/
def pairCapsList : List (ℕ × ℕ × ℤ) := [
  (1, 1, 986123),
  (1, 2, 348549),
  (1, 3, -3518289),
  (1, 4, -8610087),
  (1, 5, -14244310),
  (1, 6, -18630737),
  (1, 7, -23405177),
  (1, 8, -23518289),
  (1, 9, -27954421),
  (1, 10, -30677547),
  (1, 11, -33062678),
  (1, 12, -33832288),
  (1, 13, -36456298),
  (1, 14, -37582529),
  (1, 15, -38583364),
  (2, 2, -1335369),
  (2, 3, -5578611),
  (2, 4, -10833458),
  (2, 5, -16172527),
  (2, 6, -19905910),
  (2, 7, -24001294),
  (2, 8, -24589699),
  (2, 9, -28260415),
  (2, 10, -30406014),
  (2, 11, -32846165),
  (2, 12, -33679981),
  (2, 13, -36379893),
  (2, 14, -37597241),
  (3, 3, -9784805),
  (3, 4, -14774394),
  (3, 5, -19065304),
  (3, 6, -23015171),
  (3, 7, -26116720),
  (3, 8, -27408837),
  (3, 9, -30502026),
  (3, 10, -32702645),
  (3, 11, -35207002),
  (3, 12, -36116720),
  (3, 13, -38907749),
  (4, 4, -17886783),
  (4, 5, -23026143),
  (4, 6, -25982175),
  (4, 7, -29787436),
  (4, 8, -30502026),
  (4, 9, -33650235),
  (4, 10, -35915060),
  (4, 11, -38495319),
  (4, 12, -39496154),
  (5, 5, -26355178),
  (5, 6, -30014922),
  (5, 7, -33242656),
  (5, 8, -34012266),
  (5, 9, -37224681),
  (5, 10, -39565408),
  (5, 11, -42236784),
  (6, 6, -32644172),
  (6, 7, -36379893),
  (6, 8, -37213709),
  (6, 9, -40502026),
  (6, 10, -42933870),
  (7, 7, -39726853),
  (7, 8, -39784805),
  (7, 9, -44016005),
  (8, 8, -39784805)
]

/-- Exact 123 seven-projector caps from `grand_equal_caps.json`. -/
def sevenCapsList : List (ℕ × ℕ × ℕ × ℕ × ℤ) := [
  (0, 1, 0, 1, 986124),
  (0, 1, 1, 1, 348550),
  (0, 1, 1, 2, -2713511),
  (0, 1, 1, 3, -9262609),
  (0, 1, 1, 4, -17178738),
  (0, 1, 1, 5, -25742832),
  (0, 1, 1, 6, -31495015),
  (0, 1, 1, 7, -37851695),
  (0, 1, 1, 8, -38553212),
  (0, 1, 1, 9, -44281461),
  (0, 1, 1, 10, -47719177),
  (0, 1, 2, 2, -7209969),
  (0, 1, 2, 3, -14147262),
  (0, 1, 2, 4, -22331980),
  (0, 1, 2, 5, -29036805),
  (0, 1, 2, 6, -34352428),
  (0, 1, 2, 7, -39036217),
  (0, 1, 2, 8, -40916739),
  (0, 1, 2, 9, -45302045),
  (0, 1, 3, 3, -20925340),
  (0, 1, 3, 4, -27638672),
  (0, 1, 3, 5, -33511822),
  (0, 1, 3, 6, -38050094),
  (0, 1, 3, 7, -42443760),
  (0, 1, 3, 8, -44450467),
  (0, 1, 4, 4, -32333301),
  (0, 1, 4, 5, -38061066),
  (0, 1, 4, 6, -42309215),
  (0, 1, 4, 7, -46829066),
  (0, 1, 5, 5, -42682218),
  (0, 1, 5, 6, -47056552),
  (1, 1, 1, 1, -1335368),
  (1, 1, 1, 2, -4801710),
  (1, 1, 1, 3, -11374355),
  (1, 1, 1, 4, -19122486),
  (1, 1, 1, 5, -26122465),
  (1, 1, 1, 6, -32091132),
  (1, 1, 1, 7, -37453977),
  (1, 1, 1, 8, -38859206),
  (1, 1, 1, 9, -44009928),
  (1, 1, 2, 2, -8917897),
  (1, 1, 2, 3, -16091010),
  (1, 1, 2, 4, -22711613),
  (1, 1, 2, 5, -29632922),
  (1, 1, 2, 6, -33954710),
  (1, 1, 2, 7, -39342211),
  (1, 1, 2, 8, -40645206),
  (1, 1, 3, 3, -21662960),
  (1, 1, 3, 4, -28234789),
  (1, 1, 3, 5, -33114104),
  (1, 1, 3, 6, -38356088),
  (1, 1, 3, 7, -42172227),
  (1, 1, 4, 4, -31935583),
  (1, 1, 4, 5, -38367060),
  (1, 1, 4, 6, -42037682),
  (1, 1, 5, 5, -42410685),
  (1, 2, 1, 2, -7871553),
  (1, 2, 1, 3, -14668262),
  (1, 2, 1, 4, -21125816),
  (1, 2, 1, 5, -28342279),
  (1, 2, 1, 6, -33317111),
  (1, 2, 1, 7, -39383668),
  (1, 2, 1, 8, -40211370),
  (1, 2, 2, 2, -12485342),
  (1, 2, 2, 3, -18094340),
  (1, 2, 2, 4, -24931427),
  (1, 2, 2, 5, -30858901),
  (1, 2, 2, 6, -35884401),
  (1, 2, 2, 7, -40694375),
  (1, 2, 3, 3, -23882774),
  (1, 2, 3, 4, -29460768),
  (1, 2, 3, 5, -35043795),
  (1, 2, 3, 6, -39708252),
  (1, 2, 4, 4, -33865274),
  (1, 2, 4, 5, -39719224),
  (1, 3, 1, 3, -19232223),
  (1, 3, 1, 4, -26574894),
  (1, 3, 1, 5, -32797522),
  (1, 3, 1, 6, -38476066),
  (1, 3, 1, 7, -43965096),
  (1, 3, 2, 2, -17289787),
  (1, 3, 2, 3, -23543418),
  (1, 3, 2, 4, -29386670),
  (1, 3, 2, 5, -36017856),
  (1, 3, 2, 6, -40465829),
  (1, 3, 3, 3, -28338017),
  (1, 3, 3, 4, -34619723),
  (1, 3, 3, 5, -39625223),
  (1, 3, 4, 4, -38446702),
  (1, 4, 1, 4, -32255097),
  (1, 4, 1, 5, -39181437),
  (1, 4, 1, 6, -44282454),
  (1, 4, 2, 2, -24391974),
  (1, 4, 2, 3, -29223621),
  (1, 4, 2, 4, -35770585),
  (1, 4, 2, 5, -41824244),
  (1, 4, 3, 3, -34721932),
  (1, 4, 3, 4, -40426111),
  (1, 5, 1, 5, -45530250),
  (1, 5, 2, 2, -30614602),
  (1, 5, 2, 3, -36149961),
  (1, 5, 2, 4, -42119398),
  (1, 5, 3, 3, -41070745),
  (1, 6, 2, 2, -36293146),
  (1, 6, 2, 3, -41250978),
  (1, 7, 2, 2, -41782176),
  (2, 2, 2, 2, -15074849),
  (2, 2, 2, 3, -21360498),
  (2, 2, 2, 4, -27203750),
  (2, 2, 2, 5, -33834936),
  (2, 2, 2, 6, -38282909),
  (2, 2, 3, 3, -26155097),
  (2, 2, 3, 4, -32436803),
  (2, 2, 3, 5, -37442303),
  (2, 2, 4, 4, -36263782),
  (2, 3, 2, 3, -26192145),
  (2, 3, 2, 4, -32739109),
  (2, 3, 2, 5, -38792768),
  (2, 3, 3, 3, -31690456),
  (2, 3, 3, 4, -37394635),
  (2, 4, 2, 4, -38708546),
  (2, 4, 3, 3, -37659893),
  (3, 3, 3, 3, -36611240)
]

/-- Exact 26 fifteen-projector caps from `great_joint_caps.json`. -/
def fifteenCapsList : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × ℤ) := [
  ((0, 0, 0, 1), (0, 0, 0, 1), 4930616),
  ((0, 0, 0, 1), (0, 1, 0, 1), 1742746),
  ((0, 0, 0, 1), (0, 1, 1, 1), -13567559),
  ((0, 0, 0, 1), (0, 1, 1, 2), -44178769),
  ((0, 0, 0, 1), (0, 1, 2, 2), -81693340),
  ((0, 0, 0, 1), (1, 1, 1, 1), -36049849),
  ((0, 0, 0, 1), (1, 1, 1, 2), -68405611),
  ((0, 0, 0, 1), (1, 1, 2, 2), -105913221),
  ((0, 0, 0, 1), (1, 2, 1, 2), -100676883),
  ((0, 0, 0, 1), (1, 2, 2, 2), -131326208),
  ((0, 1, 0, 1), (0, 1, 0, 1), -6676844),
  ((0, 1, 0, 1), (0, 1, 1, 1), -24008554),
  ((0, 1, 0, 1), (0, 1, 1, 2), -53089755),
  ((0, 1, 0, 1), (0, 1, 2, 2), -91412080),
  ((0, 1, 0, 1), (1, 1, 1, 1), -44589489),
  ((0, 1, 0, 1), (1, 1, 1, 2), -78124351),
  ((0, 1, 0, 1), (1, 1, 2, 2), -107811386),
  ((0, 1, 0, 1), (1, 2, 1, 2), -102575048),
  ((0, 1, 1, 1), (0, 1, 1, 1), -39357769),
  ((0, 1, 1, 1), (0, 1, 1, 2), -70926980),
  ((0, 1, 1, 1), (0, 1, 2, 2), -101428730),
  ((0, 1, 1, 1), (1, 1, 1, 1), -62426714),
  ((0, 1, 1, 1), (1, 1, 1, 2), -88141001),
  ((0, 1, 1, 2), (0, 1, 1, 2), -91856629),
  ((0, 1, 1, 2), (1, 1, 1, 1), -84144169),
  ((1, 1, 1, 1), (1, 1, 1, 1), -75374249)
]

/-- Exact 126 depth-6 word prices from `great_six_witness.json`. -/
def greatSixPrices : Array ℕ := #[
  64651, 170759, 310513, 455971, 351510, 275277, 497231, 568114, 461913, 386903, 447674, 467404, 385356, 370352,
  618427, 566142, 485459, 339749, 519722, 414887, 495692, 344103, 601872, 651851, 451060, 282510, 488832, 332772,
  434082, 272444, 406130, 517980, 363984, 181123, 335352, 296753, 220560, 140412, 409510, 385224, 333511, 133653,
  336080, 81177, 302573, 159900, 349632, 376733, 344330, 231612, 278854, 383044, 315573, 0, 328461, 335775,
  330575, 20101, 266817, 339112, 290770, 43988, 59998, 59998, 59998, 59998, 59998, 59998, 59998, 59998,
  59998, 59998, 59998, 59998, 59998, 59998, 59998, 0, 59998, 59998, 59998, 59998, 59998, 59998,
  59998, 0, 59998, 59998, 59998, 0, 59998, 0, 59998, 0, 59998, 59998, 59998, 59998,
  59998, 59998, 59998, 59998, 59998, 59998, 59998, 59998, 59998, 59998, 0, 0, 59998, 59998,
  59998, 59998, 59998, 59998, 0, 0, 59998, 59998, 0, 0, 0, 0, 0, 0
]

/-- Canonical sorted pair `(min a b, max a b)`. -/
def sortPair (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

lemma sortPair_comm (a b : ℕ) : sortPair a b = sortPair b a := by
  unfold sortPair; split_ifs <;> first | rfl | (congr 1 <;> omega)

/-- Canonical key for 4 grandchild counts `((a,b),(c,d))`. -/
def key7 (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (p1, p2) := sortPair a b
  let (q1, q2) := sortPair c d
  if (p1 < q1) || (p1 == q1 && p2 ≤ q2) then (p1, p2, q1, q2) else (q1, q2, p1, p2)

/-- Canonical key for 8 great-grandchild counts. -/
def key15 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) :=
  let kL := key7 a1 a2 a3 a4
  let kR := key7 b1 b2 b3 b4
  let le4 (x y : ℕ × ℕ × ℕ × ℕ) : Bool :=
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 &&
      (x.2.2.1 < y.2.2.1 || (x.2.2.1 == y.2.2.1 && x.2.2.2 ≤ y.2.2.2)))))
  if le4 kL kR then (kL, kR) else (kR, kL)

def lookupPair (a b : ℕ) : Option ℤ :=
  let (x, y) := sortPair a b
  match pairCapsList.find? (fun e => e.1 == x && e.2.1 == y) with
  | some e => some e.2.2
  | none => none

lemma lookupPair_comm (a b : ℕ) : lookupPair a b = lookupPair b a := by
  unfold lookupPair; rw [sortPair_comm]

def lookupSeven (a b c d : ℕ) : Option ℤ :=
  let k := key7 a b c d
  match sevenCapsList.find? (fun e => e.1 == k.1 && e.2.1 == k.2.1 && e.2.2.1 == k.2.2.1 && e.2.2.2.1 == k.2.2.2) with
  | some e => some e.2.2.2.2
  | none => none

def lookupFifteen (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) : Option ℤ :=
  let k := key15 a1 a2 a3 a4 b1 b2 b3 b4
  match fifteenCapsList.find? (fun e => e.1 == k.1 && e.2.1 == k.2) with
  | some e => some e.2.2
  | none => none

def getPairCap (a b : ℕ) : ℤ :=
  if a == 0 || b == 0 then scalarCapFull (a + b)
  else match lookupPair a b with
    | some v => v
    | none => scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b

lemma getPairCap_comm (a b : ℕ) : getPairCap a b = getPairCap b a := by
  unfold getPairCap
  rw [Bool.or_comm, add_comm a b, lookupPair_comm]
  split_ifs with h
  · rfl
  · cases lookupPair b a <;> [ring; rfl]

def cap7Fallback (a b c d : ℕ) : ℤ :=
  if min (a + b) (c + d) == 0 then 0
  else
    let m := a + b + c + d
    let sSum := scalarCapFull m + scalarCapFull (a + b) + scalarCapFull (c + d) +
      scalarCapFull a + scalarCapFull b + scalarCapFull c + scalarCapFull d
    let pLoss := scalarCapFull m + scalarCapFull (a + b) + scalarCapFull (c + d) - getPairCap (a + b) (c + d)
    let lLoss := scalarCapFull (a + b) + scalarCapFull a + scalarCapFull b - getPairCap a b
    let rLoss := scalarCapFull (c + d) + scalarCapFull c + scalarCapFull d - getPairCap c d
    sSum - max pLoss (lLoss + rLoss)

def getSevenCap (a b c d : ℕ) : ℤ :=
  let y := cap7Fallback a b c d
  match lookupSeven a b c d with
  | some v => min y v
  | none => y

def cap15Fallback (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) : ℤ :=
  let m := a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4
  2 * getSevenCap (a1 + a2) (a3 + a4) (b1 + b2) (b3 + b4) +
  3 * (scalarCapFull m + getSevenCap a1 a2 a3 a4 + getSevenCap b1 b2 b3 b4)

def getFifteenCap (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) : ℤ :=
  let y := cap15Fallback a1 a2 a3 a4 b1 b2 b3 b4
  match lookupFifteen a1 a2 a3 a4 b1 b2 b3 b4 with
  | some v => min y v
  | none => y

/-- Universal pair-cap hypothesis (proved unconditionally in `UpperCertLowRank/Master.lean`). -/
def UniversalPairCapHyp : Prop :=
  ∀ {r : ℕ} (X XL XR : Finset (Fin r → Bool))
    (hpart : X = XL ∪ XR), Disjoint XL XR → IsValidSplit XL XR →
    X.card ≤ 128 → ∀ (p : {f // f ∈ boolAffineForms X} → ℝ),
    (∀ f, 0 ≤ p f) → ∑ f, p f = 1 →
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hpart ▸ Finset.subset_union_left) p +
    nodeDeficit (hpart ▸ Finset.subset_union_right) p ≤
      (getPairCap XL.card XR.card : ℝ) / (U_CAP : ℝ)

/-- Universal seven-projector cap hypothesis (proved unconditionally in `UpperCertLowRank/Master.lean`). -/
def UniversalSevenCapHyp : Prop :=
  ∀ {r : ℕ} (X XL XR X1 X2 X3 X4 : Finset (Fin r → Bool))
    (hX : X = XL ∪ XR) (hXL : XL = X1 ∪ X2) (hXR : XR = X3 ∪ X4),
    Disjoint XL XR → Disjoint X1 X2 → Disjoint X3 X4 →
    IsValidSplit XL XR → IsValidSplit X1 X2 → IsValidSplit X3 X4 →
    X.card ≤ 128 → ∀ (p : {f // f ∈ boolAffineForms X} → ℝ),
    (∀ f, 0 ≤ p f) → ∑ f, p f = 1 →
    nodeDeficit (Finset.Subset.refl X) p +
    nodeDeficit (hX ▸ Finset.subset_union_left) p +
    nodeDeficit (hX ▸ Finset.subset_union_right) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXL ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_left)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_left).trans (hX ▸ Finset.subset_union_right)) p +
    nodeDeficit ((hXR ▸ Finset.subset_union_right).trans (hX ▸ Finset.subset_union_right)) p ≤
      (getSevenCap X1.card X2.card X3.card X4.card : ℝ) / (U_CAP : ℝ)

end EqualSumsRandomSets
