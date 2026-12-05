module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic

import Mathlib.Tactic.Ring

/-!
# Odd-Part Staircase Overpartitions $\mathcal{S}_{t\text{-odd}}$ (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the
odd-part staircase overpartition family $\mathcal{S}_{t\text{-odd}}$ from Section 5 of Robert
X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.oddStaircaseParts`,
  `Papers.arxiv_2103_02135.IsOddStaircase`,
  `Papers.arxiv_2103_02135.OddStaircaseOverline`: odd staircase partitions
  `(2k - 1, ..., 3, 1)` where `1` may be overlined (`S ⊆ {1}` in
  `Nat.Partition.overpartitions`), with `DecidableEq` and `Fintype` instances.
- `Papers.arxiv_2103_02135.oddStaircaseOverlineEquivInt`,
  `Papers.arxiv_2103_02135.card_oddStaircaseOverline`,
  `Papers.arxiv_2103_02135.card_oddStaircaseOverline_zero`,
  `Papers.arxiv_2103_02135.card_oddStaircaseOverline_sq`,
  `Papers.arxiv_2103_02135.sq_mod_three_ne_two`,
  `Papers.arxiv_2103_02135.mod_three_ne_two_of_oddStaircaseOverline`,
  `Papers.arxiv_2103_02135.oddStaircaseOverline_example_neg_three`:
  bijection onto `{ m : ℤ // m.natAbs ^ 2 = w }`, generating-function counts (`1` at `0`, `2`
  at `k ^ 2 > 0`), the mod-`3` obstruction `w % 3 ≠ 2`, and the `(5, 3, \overline{1})` witness
  at `m = -3`.

## Source correspondence

Corresponds to `main.tex`, Section 1 & Section 5:
- `\mathcal{S}_{t-odd}` (line 134, lines 688, 698, 724–727): `IsOddStaircase`,
  `OddStaircaseOverline`, `oddStaircaseOverlineEquivInt`, `card_oddStaircaseOverline_zero`,
  `card_oddStaircaseOverline_sq`, `oddStaircaseOverline_example_neg_three`.
- Square mod-`3` obstruction (lines 731–732): `sq_mod_three_ne_two`,
  `mod_three_ne_two_of_oddStaircaseOverline`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Odd Staircase Overpartitions $\mathcal{S}_{t\text{-odd}}$ -/

/-- The multiset of odd staircase parts `(1, 3, ..., 2k - 1)` of length `k`. -/
def oddStaircaseParts (k : ℕ) : Multiset ℕ :=
  ((List.range k).map (fun i ↦ 2 * i + 1) : Multiset ℕ)

/-- Definitional unfolding of `oddStaircaseParts`. -/
theorem oddStaircaseParts_def (k : ℕ) :
    oddStaircaseParts k = ((List.range k).map (fun i ↦ 2 * i + 1) : Multiset ℕ) := by
  rfl

/-- The empty odd staircase (`k = 0`) has no parts. -/
@[simp]
theorem oddStaircaseParts_zero : oddStaircaseParts 0 = 0 := by rfl

/-- Every part in `oddStaircaseParts k` is strictly positive. -/
theorem oddStaircaseParts_pos {k a : ℕ} (ha : a ∈ oddStaircaseParts k) : 0 < a := by
  rw [oddStaircaseParts_def, Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨i, _, rfl⟩ := ha
  omega

/-- The sum of the parts in `oddStaircaseParts k` is `k ^ 2`. -/
@[simp]
theorem sum_oddStaircaseParts (k : ℕ) : (oddStaircaseParts k).sum = k ^ 2 := by
  rw [oddStaircaseParts_def, Multiset.sum_coe]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih]
    ring

/-- The number of parts in `oddStaircaseParts k` is `k`. -/
@[simp]
theorem card_oddStaircaseParts (k : ℕ) : (oddStaircaseParts k).card = k := by
  rw [oddStaircaseParts_def, Multiset.coe_card, List.length_map, List.length_range]

/-- The part `1` appears in `oddStaircaseParts k` if and only if `0 < k`. -/
@[simp]
theorem one_mem_oddStaircaseParts_iff {k : ℕ} : 1 ∈ oddStaircaseParts k ↔ 0 < k := by
  rw [oddStaircaseParts_def, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    omega
  · intro hk
    exact ⟨0, List.mem_range.mpr hk, rfl⟩

/-- A partition `p` of `w` is an odd-part staircase if its parts are `1, 3, ..., 2k - 1` for
some `k : ℕ`. -/
@[expose] def IsOddStaircase {w : ℕ} (p : Nat.Partition w) : Prop :=
  ∃ k : ℕ, p.parts = oddStaircaseParts k

/-- Definitional unfolding of `IsOddStaircase`. -/
theorem isOddStaircase_def {w : ℕ} (p : Nat.Partition w) :
    IsOddStaircase p ↔ ∃ k : ℕ, p.parts = oddStaircaseParts k :=
  Iff.rfl

/-- Characterization of `IsOddStaircase p`. -/
@[simp, grind =]
theorem isOddStaircase_iff {w : ℕ} {p : Nat.Partition w} :
    IsOddStaircase p ↔ ∃ k : ℕ, p.parts = oddStaircaseParts k :=
  Iff.rfl

/-- `IsOddStaircase p` holds if and only if `p.parts = oddStaircaseParts p.parts.card`. -/
theorem isOddStaircase_iff_card {w : ℕ} (p : Nat.Partition w) :
    IsOddStaircase p ↔ p.parts = oddStaircaseParts p.parts.card := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨p.parts.card, h⟩⟩
  have hcard : p.parts.card = k := by rw [hk, card_oddStaircaseParts]
  rw [hcard, hk]

/-- Decidability of `IsOddStaircase p`. -/
instance instDecidableIsOddStaircase {w : ℕ} (p : Nat.Partition w) :
    Decidable (IsOddStaircase p) :=
  decidable_of_iff (p.parts = oddStaircaseParts p.parts.card) (isOddStaircase_iff_card p).symm

/-- Elements of $\mathcal{S}_{t\text{-odd}}^w$: overpartitions `(p, S)` in
`Nat.Partition.overpartitions w` whose underlying partition `p` is an odd-part staircase and
whose overlined set satisfies `S ⊆ {1}`. -/
@[expose] def OddStaircaseOverline (w : ℕ) : Type :=
  { x : Nat.Partition w × Finset ℕ //
    x ∈ Nat.Partition.overpartitions w ∧ x.2 ⊆ {1} ∧ IsOddStaircase x.1 }

/-- Extensionality for `OddStaircaseOverline w`. -/
@[ext]
theorem OddStaircaseOverline.ext {w : ℕ} {x y : OddStaircaseOverline w}
    (hp : x.1.1.parts = y.1.1.parts) (hs : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext (Nat.Partition.ext hp) hs)

/-- Decidable equality on `OddStaircaseOverline w`. -/
instance instDecidableEqOddStaircaseOverline (w : ℕ) : DecidableEq (OddStaircaseOverline w) :=
  inferInstanceAs (DecidableEq
    { x : Nat.Partition w × Finset ℕ //
      x ∈ Nat.Partition.overpartitions w ∧ x.2 ⊆ {1} ∧ IsOddStaircase x.1 })

/-- Finiteness of `OddStaircaseOverline w`. -/
instance instFintypeOddStaircaseOverline (w : ℕ) : Fintype (OddStaircaseOverline w) :=
  let s : Finset (Nat.Partition w × Finset ℕ) :=
    (Nat.Partition.overpartitions w).filter fun x ↦ x.2 ⊆ {1} ∧ IsOddStaircase x.1
  Fintype.ofEquiv (↥s)
    { toFun := fun x ↦
        ⟨x.1, by have hx := Finset.mem_filter.mp x.2; exact ⟨hx.1, hx.2.1, hx.2.2⟩⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2.1, x.2.2.1, x.2.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

private theorem subset_singleton_one_eq {S : Finset ℕ} (hS : S ⊆ {1}) :
    (1 ∈ S → S = {1}) ∧ (1 ∉ S → S = ∅) := by
  refine ⟨fun h1 ↦ Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr h1),
    fun h1 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_⟩
  have ha1 : a = 1 := Finset.mem_singleton.mp (hS ha)
  exact h1 (ha1 ▸ ha)

/-- Bijection between $\mathcal{S}_{t\text{-odd}}^w$ and `{ m : ℤ // m.natAbs ^ 2 = w }`,
matching the generating function $q^0 + 2 \sum_{k=1}^\infty q^{k^2} = \sum_{m=-\infty}^\infty
q^{m^2}$. -/
def oddStaircaseOverlineEquivInt (w : ℕ) :
    OddStaircaseOverline w ≃ { m : ℤ // m.natAbs ^ 2 = w } where
  toFun x :=
    let k := x.1.1.parts.card
    ⟨if 1 ∈ x.1.2 then -(k : ℤ) else (k : ℤ), by
      have hk : x.1.1.parts = oddStaircaseParts k := (isOddStaircase_iff_card x.1.1).mp x.2.2.2
      have hsum : k ^ 2 = w := by
        calc k ^ 2 = (oddStaircaseParts k).sum := (sum_oddStaircaseParts k).symm
          _ = x.1.1.parts.sum := congrArg Multiset.sum hk.symm
          _ = w := x.1.1.parts_sum
      split_ifs <;> simp [hsum]⟩
  invFun m :=
    let k := m.1.natAbs
    let p : Nat.Partition w :=
      { parts := oddStaircaseParts k
        parts_pos := fun ha ↦ oddStaircaseParts_pos ha
        parts_sum := (sum_oddStaircaseParts k).trans m.2 }
    let S : Finset ℕ := if m.1 < 0 then {1} else ∅
    ⟨(p, S),
      Nat.Partition.mem_overpartitions.mpr fun a ha ↦ by
        by_cases hm : m.1 < 0
        · simp only [S, hm, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          exact Multiset.mem_toFinset.mpr (one_mem_oddStaircaseParts_iff.mpr (by omega))
        · simp only [S, hm, ↓reduceIte, Finset.notMem_empty] at ha,
      by dsimp only [S]; split_ifs <;> simp,
      ⟨k, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨p, S⟩, hx, hS, hodd⟩
    have hpk : p.parts = oddStaircaseParts p.parts.card := (isOddStaircase_iff_card p).mp hodd
    have hxov : S ⊆ p.parts.toFinset := Nat.Partition.mem_overpartitions.mp hx
    refine OddStaircaseOverline.ext ?_ ?_
    · dsimp only
      split_ifs <;> simp [hpk.symm]
    · dsimp only
      by_cases h1 : 1 ∈ S
      · have hpos : 0 < p.parts.card := by
          have hmem : 1 ∈ oddStaircaseParts p.parts.card :=
            hpk ▸ Multiset.mem_toFinset.mp (hxov h1)
          exact one_mem_oddStaircaseParts_iff.mp hmem
        simp only [h1, ↓reduceIte]
        rw [ite_eq_left (by omega : -(p.parts.card : ℤ) < 0)]
        exact ((subset_singleton_one_eq hS).1 h1).symm
      · simp only [h1, ↓reduceIte]
        rw [ite_eq_right (by omega : ¬ (p.parts.card : ℤ) < 0)]
        exact ((subset_singleton_one_eq hS).2 h1).symm
  right_inv m := by
    rcases m with ⟨m, hm⟩
    refine Subtype.ext ?_
    dsimp only
    by_cases hmneg : m < 0
    · simp only [hmneg, ↓reduceIte, Finset.mem_singleton, card_oddStaircaseParts]
      omega
    · simp only [hmneg, ↓reduceIte, Finset.notMem_empty, card_oddStaircaseParts]
      omega

/-- Forward evaluation of `oddStaircaseOverlineEquivInt` as a signed integer length. -/
@[simp, grind =]
theorem oddStaircaseOverlineEquivInt_apply (w : ℕ) (x : OddStaircaseOverline w) :
    (oddStaircaseOverlineEquivInt w x).1 =
      if 1 ∈ x.1.2 then -(x.1.1.parts.card : ℤ) else (x.1.1.parts.card : ℤ) := by
  rfl

/-- Underlying partition parts of `(oddStaircaseOverlineEquivInt w).symm m`. -/
@[simp, grind =]
theorem oddStaircaseOverlineEquivInt_symm_parts (w : ℕ)
    (m : { m : ℤ // m.natAbs ^ 2 = w }) :
    ((oddStaircaseOverlineEquivInt w).symm m).1.1.parts = oddStaircaseParts m.1.natAbs := by
  rfl

/-- Overlined subset of `(oddStaircaseOverlineEquivInt w).symm m`. -/
@[simp, grind =]
theorem oddStaircaseOverlineEquivInt_symm_overline (w : ℕ)
    (m : { m : ℤ // m.natAbs ^ 2 = w }) :
    ((oddStaircaseOverlineEquivInt w).symm m).1.2 = if m.1 < 0 then {1} else ∅ := by
  rfl

private theorem natAbs_sq_eq_iff (k : ℕ) (m : ℤ) :
    m.natAbs ^ 2 = k ^ 2 ↔ m = (k : ℤ) ∨ m = -(k : ℤ) := by
  have hsq : m.natAbs ^ 2 = k ^ 2 ↔ m.natAbs = k := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hz : (m.natAbs : ℤ) ^ 2 = (k : ℤ) ^ 2 := by exact_mod_cast h
    have hmul : ((m.natAbs : ℤ) - k) * ((m.natAbs : ℤ) + k) = 0 := by
      calc ((m.natAbs : ℤ) - k) * ((m.natAbs : ℤ) + k)
          = (m.natAbs : ℤ) ^ 2 - (k : ℤ) ^ 2 := by ring
        _ = 0 := by rw [hz, sub_self]
    rcases Int.mul_eq_zero.mp hmul with h1 | h1 <;> omega
  rw [hsq]
  omega

/-- Exact count of `OddStaircaseOverline w` via `{ m : ℤ // m.natAbs ^ 2 = w }`. -/
theorem card_oddStaircaseOverline (w : ℕ) :
    Fintype.card (OddStaircaseOverline w) =
      if Nat.sqrt w ^ 2 = w then if w = 0 then 1 else 2 else 0 := by
  by_cases hsq : Nat.sqrt w ^ 2 = w
  · rw [ite_eq_left hsq]
    set k := Nat.sqrt w
    have hk_eq : k ^ 2 = w := hsq
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · have hw0 : w = 0 := by rw [← hk_eq, hk0]; decide
      subst hw0
      rw [ite_eq_left rfl]
      have huniqInt : Unique { m : ℤ // m.natAbs ^ 2 = 0 } :=
        { default := ⟨0, rfl⟩
          uniq := fun ⟨m, hm⟩ ↦ Subtype.ext (by
            have hm0 : m.natAbs ^ 2 = 0 ^ 2 := by simpa using hm
            rcases (natAbs_sq_eq_iff 0 m).mp hm0 with rfl | rfl <;> rfl) }
      have huniq : Unique (OddStaircaseOverline 0) :=
        (oddStaircaseOverlineEquivInt 0).unique
      exact Fintype.card_unique
    · have hwpos : w ≠ 0 := by rw [← hk_eq]; exact Nat.ne_of_gt (Nat.pow_pos hk)
      rw [ite_eq_right hwpos, ← hk_eq]
      let g : Bool → { m : ℤ // m.natAbs ^ 2 = k ^ 2 } := fun b ↦
        if b then ⟨(k : ℤ), by simp⟩ else ⟨-(k : ℤ), by simp⟩
      have hg : Function.Bijective g := by
        refine ⟨fun a b hab ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
        · cases a <;> cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at hab ⊢
          · have hv := congrArg Subtype.val hab; dsimp only at hv; omega
          · have hv := congrArg Subtype.val hab; dsimp only at hv; omega
        · rcases (natAbs_sq_eq_iff k m).mp hm with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
      have hf : Function.Bijective (fun b ↦ (oddStaircaseOverlineEquivInt (k ^ 2)).symm (g b)) :=
        (oddStaircaseOverlineEquivInt (k ^ 2)).symm.bijective.comp hg
      rw [← Fintype.card_of_bijective hf, Fintype.card_bool]
  · rw [ite_eq_right hsq]
    have hempty : IsEmpty (OddStaircaseOverline w) :=
      ⟨fun x ↦ hsq (by
        have h := (oddStaircaseOverlineEquivInt w x).2
        set r := (oddStaircaseOverlineEquivInt w x).1.natAbs
        rw [← h, show r ^ 2 = r * r from sq r, Nat.sqrt_eq, ← sq])⟩
    exact Fintype.card_eq_zero

/-- At `w = 0`, there is uniquely one element in $\mathcal{S}_{t\text{-odd}}^0$. -/
theorem card_oddStaircaseOverline_zero : Fintype.card (OddStaircaseOverline 0) = 1 := by
  rw [card_oddStaircaseOverline]
  decide

/-- At `w = k ^ 2` with `k > 0`, there are exactly two elements in
$\mathcal{S}_{t\text{-odd}}^{k^2}$ (corresponding to `1` unoverlined and `1` overlined). -/
theorem card_oddStaircaseOverline_sq {k : ℕ} (hk : 0 < k) :
    Fintype.card (OddStaircaseOverline (k ^ 2)) = 2 := by
  rw [card_oddStaircaseOverline, show k ^ 2 = k * k from sq k, Nat.sqrt_eq, ← sq,
    ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt (sq_pos_of_pos hk))]

/-- Squares of natural numbers never leave remainder `2` modulo `3`. -/
theorem sq_mod_three_ne_two (k : ℕ) : k ^ 2 % 3 ≠ 2 := by
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hsq : k ^ 2 % 3 = (k % 3) ^ 2 % 3 := by simp [sq, Nat.mul_mod]
  rw [hsq]
  rcases hr with h | h | h <;> (rw [h]; decide)

/-- Every element of $\mathcal{S}_{t\text{-odd}}^w$ has weight $w \not\equiv 2 \pmod{3}$. -/
theorem mod_three_ne_two_of_oddStaircaseOverline {w : ℕ} (x : OddStaircaseOverline w) :
    w % 3 ≠ 2 := by
  have h := sq_mod_three_ne_two (oddStaircaseOverlineEquivInt w x).1.natAbs
  rwa [(oddStaircaseOverlineEquivInt w x).2] at h

/-- Concrete witness at `m = -3`: `(oddStaircaseOverlineEquivInt 9).symm ⟨-3, _⟩` is the
odd-staircase overpartition `5 + 3 + \overline{1}` (`parts = [1, 3, 5]`, `overline = {1}`). -/
theorem oddStaircaseOverline_example_neg_three :
    let x := (oddStaircaseOverlineEquivInt 9).symm ⟨-3, by decide⟩
    x.1.1.parts = ([1, 3, 5] : Multiset ℕ) ∧ x.1.2 = ({1} : Finset ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [oddStaircaseOverlineEquivInt_symm_parts, oddStaircaseParts_def]; decide
  · rw [oddStaircaseOverlineEquivInt_symm_overline]; decide

end Papers.arxiv_2103_02135
