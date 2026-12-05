module
/- Source paper attribution (adapted work):
   Authors: Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Title: "On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction
   Approach", arXiv:2106.11449 (arXiv:2106.11449v1), https://arxiv.org/abs/2106.11449
   Copyright © 2021 Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5 disclaimer of warranties in CC BY 4.0).
   Adaptation notice: This file is part of an AI-generated Lean 4 formalization adapted and
   modified from the mathematical statements and proofs of the source preprint.
   Non-endorsement: Nothing in this formalization implies endorsement by the original authors. -/

public import Papers.arxiv_2106_11449.OrderReduction

/-!
# Worked Examples, Alternating-Sum Conjecture Analysis, and Cardinality Bounds

This module formalizes the worked Section 3 Diophantine systems, alternating-sum conjecture
predicates, positive witnesses, counterexamples, and repaired conditional cardinality bounds for
Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat, *On the Solutions of Three Variable Frobenius
Related Problems Using Order Reduction Approach* (`arXiv:2106.11449v1`).

## Main declarations

- **Alternating-sum operation and conjecture predicates**:
  `Papers.«arxiv-2106.11449».intAlternatingSum`,
  `Papers.«arxiv-2106.11449».HeShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».HeShiueVenkatIndexedConjectureAt`,
  `Papers.«arxiv-2106.11449».HeShiueVenkatConjecture`,
  `Papers.«arxiv-2106.11449».heShiueVenkatConjectureAt_of_indexed`.
- **Worked systems**: `Papers.«arxiv-2106.11449».boundarySolFinset1_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».boundarySolFinset2_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».boundarySolFinset3_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».threeVarSliceFinset_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».boundarySolFinset1_one_two_three_14`,
  `Papers.«arxiv-2106.11449».boundarySolFinset2_one_two_three_14`,
  `Papers.«arxiv-2106.11449».boundarySolFinset3_one_two_three_14`,
  `Papers.«arxiv-2106.11449».card_boundarySolUnionFinset_one_two_three_14`,
  `Papers.«arxiv-2106.11449».isLeast_sum_boundarySolFinset1_one_two_three_14`,
  `Papers.«arxiv-2106.11449».interiorAlgFinsetOneTwoThree14`,
  `Papers.«arxiv-2106.11449».threeVarSliceFinset_one_two_three_14`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_one_two_three_14_eq_union`,
  `Papers.«arxiv-2106.11449».boundarySolFinset1_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».boundarySolFinset2_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».boundarySolFinset3_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».threeVarSliceCards_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_five_seven_eleven_71`.
- **Conjecture witnesses, refutations, and conditional bounds**:
  `Papers.«arxiv-2106.11449».heShiueVenkatConjectureAt_six_nine_twenty_84`,
  `Papers.«arxiv-2106.11449».heShiueVenkatIndexedConjectureAt_one_two_three_14`,
  `Papers.«arxiv-2106.11449».heShiueVenkatConjectureAt_one_two_three_14`,
  `Papers.«arxiv-2106.11449».heShiueVenkatConjectureAt_five_seven_eleven_71`,
  `Papers.«arxiv-2106.11449».not_heShiueVenkatConjectureAt_three_five_seven_15`,
  `Papers.«arxiv-2106.11449».not_heShiueVenkatConjectureAt_five_seven_eleven_33`,
  `Papers.«arxiv-2106.11449».not_heShiueVenkatConjecture`,
  `Papers.«arxiv-2106.11449».boundarySolCountSum`,
  `Papers.«arxiv-2106.11449».consequence_counterexample_one_two_three_1`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_distinct_of_heShiueVenkat`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_distinct_nonvacuous_six_nine_twenty_84`.

## Source correspondence

- `arXiv:2106.11449v1`, Section 3, Example 3.3 (`\label{ex:3.1}`, lines 643–708) and worked
  examples `(1, 2, 3, 14)` (lines 710–725, 771–776, 809–860) and `(5, 7, 11, 71)` (lines 864–894):
  slice, boundary, algorithmic, and total-solution characterizations.
- `arXiv:2106.11449v1`, Section 3, Conjecture (`\label{conjecture}`, lines 799–805) and
  Consequence of the Conjecture (lines 900–905):
  `Papers.«arxiv-2106.11449».HeShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».HeShiueVenkatIndexedConjectureAt`,
  `Papers.«arxiv-2106.11449».HeShiueVenkatConjecture`, positive witnesses on all three worked
  systems, refutations at `(3, 5, 7, 15)` and `(5, 7, 11, 33)`, and conditional upper bounds in
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt`, and
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_distinct_of_heShiueVenkat`.

## Formalization notes

- **Section 3, lines 773, 819, 896 (`arXiv:2106.11449v1`)**: Minor typographical slips in the
  examples (`(0.1.4)` for `(0, 1, 4)` in line 773, `\widehat S₃` for `\widehat S₁` in line 819,
  and `(13, 1, -1)` for `(15, 1, -1)` in line 896) are corrected quietly.
- **Section 3, Conjecture (`\label{conjecture}`, lines 799–805, `arXiv:2106.11449v1`)**:
  (1) Line 804's indexed condition `sᵢ ∈ \widehat Sᵢ` fails on `(14, 0, 0) ∈ \widehat S₂` at
  `(1, 2, 3, 14)`
  (`Papers.«arxiv-2106.11449».not_forall_sol_eq_intAlternatingSum_indexed_one_two_three_14`) and
  fails even for interior solutions at `(6, 9, 20, 84)` and `(5, 7, 11, 71)` (though the
  interior-indexed form holds at `(1, 2, 3, 14)` and the union form `sᵢ ∈ \widehat S` holds on all
  three examples).
  (2) Even in the union form, the global conjecture is false for pairwise coprime primes
  `0 < p < q < l` with all three boundary sets nonempty, witnessed at `(3, 5, 7, 15)` (missing
  `(1, 1, 1)`) and `(5, 7, 11, 33)` (missing `(3, 1, 1)`)
  (`Papers.«arxiv-2106.11449».not_heShiueVenkatConjecture`).
- **Section 3, Consequence of the Conjecture (lines 900–905, `arXiv:2106.11449v1`)**:
  The bound `N ≤ 3 \binom{\hat N}{3}` omits combinations with repeated boundary triples.
  At `(p, q, l, n) = (1, 2, 3, 1)`, `HeShiueVenkatConjectureAt 1 2 3 1` holds with `\hat N = 2`
  and `N = 1 > 0 = 3 \binom{2}{3}`
  (`Papers.«arxiv-2106.11449».consequence_counterexample_one_two_three_1`). The sharp repaired
  conditional bound is `N ≤ M + 2 \binom{M}{2} + 3 \binom{M}{3} ≤`
  `\hat N + 2 \binom{\hat N}{2} + 3 \binom{\hat N}{3}`
  (`Papers.«arxiv-2106.11449».threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt`), while
  `N ≤ \hat N + 3 \binom{\hat N}{3}` holds when interior solutions use pairwise distinct triples
  (`Papers.«arxiv-2106.11449».threeVarSolCount_le_distinct_of_heShiueVenkat`).
-/

public section

namespace Papers.arxiv_2106_11449

open scoped Finset

/-! ### Alternating-sum operation and conjecture predicates -/

/-- Alternating sum `s₁ - s₂ + s₃` in `ℤ³` for triples `s₁, s₂, s₃ ∈ ℕ³`. -/
def intAlternatingSum (s₁ s₂ s₃ : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((s₁.1 : ℤ) - s₂.1 + s₃.1, (s₁.2.1 : ℤ) - s₂.2.1 + s₃.2.1, (s₁.2.2 : ℤ) - s₂.2.2 + s₃.2.2)

theorem intAlternatingSum_def (s₁ s₂ s₃ : ℕ × ℕ × ℕ) :
    intAlternatingSum s₁ s₂ s₃ =
      ((s₁.1 : ℤ) - s₂.1 + s₃.1, (s₁.2.1 : ℤ) - s₂.2.1 + s₃.2.1,
        (s₁.2.2 : ℤ) - s₂.2.2 + s₃.2.2) := by rfl

@[simp, grind =]
theorem intAlternatingSum_self (s : ℕ × ℕ × ℕ) :
    intAlternatingSum s s s = ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) := by
  rw [intAlternatingSum_def]; simp

/-- Symmetry of `intAlternatingSum` in its outer arguments `s₁` and `s₃`. -/
theorem intAlternatingSum_comm (s₁ s₂ s₃ : ℕ × ℕ × ℕ) :
    intAlternatingSum s₁ s₂ s₃ = intAlternatingSum s₃ s₂ s₁ := by
  rw [intAlternatingSum_def, intAlternatingSum_def]; ext <;> ring

/-- Alternating-sum representation property at `(p, q, l, n)` using triples from
`boundarySolUnionSet p q l n`. -/
def HeShiueVenkatConjectureAt (p q l n : ℕ) : Prop :=
  ∀ s ∈ threeVarSolSet p q l n,
    ∃ s₁ ∈ boundarySolUnionSet p q l n,
    ∃ s₂ ∈ boundarySolUnionSet p q l n,
    ∃ s₃ ∈ boundarySolUnionSet p q l n,
      ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃

theorem heShiueVenkatConjectureAt_def (p q l n : ℕ) :
    HeShiueVenkatConjectureAt p q l n =
      (∀ s ∈ threeVarSolSet p q l n,
        ∃ s₁ ∈ boundarySolUnionSet p q l n,
        ∃ s₂ ∈ boundarySolUnionSet p q l n,
        ∃ s₃ ∈ boundarySolUnionSet p q l n,
          ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃) := by rfl

/-- Indexed alternating-sum representation property at `(p, q, l, n)`: every strictly positive
solution `s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n` is `s₁ - s₂ + s₃` for some
`s₁ ∈ boundarySolSet1`, `s₂ ∈ boundarySolSet2`, `s₃ ∈ boundarySolSet3`. -/
def HeShiueVenkatIndexedConjectureAt (p q l n : ℕ) : Prop :=
  ∀ s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n,
    ∃ s₁ ∈ boundarySolSet1 p q l n,
    ∃ s₂ ∈ boundarySolSet2 p q l n,
    ∃ s₃ ∈ boundarySolSet3 p q l n,
      ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃

theorem heShiueVenkatIndexedConjectureAt_def (p q l n : ℕ) :
    HeShiueVenkatIndexedConjectureAt p q l n =
      (∀ s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n,
        ∃ s₁ ∈ boundarySolSet1 p q l n,
        ∃ s₂ ∈ boundarySolSet2 p q l n,
        ∃ s₃ ∈ boundarySolSet3 p q l n,
          ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃) := by rfl

/-- Global alternating-sum conjecture for all `0 < p ≤ q ≤ l`, `0 < n`, and `gcd(p, q, l) = 1`. -/
def HeShiueVenkatConjecture : Prop :=
  ∀ p q l n : ℕ, 0 < p → p ≤ q → q ≤ l → 0 < n → Nat.gcd (Nat.gcd p q) l = 1 →
    HeShiueVenkatConjectureAt p q l n

theorem heShiueVenkatConjecture_def :
    HeShiueVenkatConjecture =
      (∀ p q l n : ℕ, 0 < p → p ≤ q → q ≤ l → 0 < n → Nat.gcd (Nat.gcd p q) l = 1 →
        HeShiueVenkatConjectureAt p q l n) := by rfl

/-- The indexed alternating-sum property implies `HeShiueVenkatConjectureAt p q l n`. -/
theorem heShiueVenkatConjectureAt_of_indexed {p q l n : ℕ}
    (h : HeShiueVenkatIndexedConjectureAt p q l n) :
    HeShiueVenkatConjectureAt p q l n := by
  rw [heShiueVenkatConjectureAt_def]
  intro s hs
  by_cases hbd : s ∈ boundarySolUnionSet p q l n
  · exact ⟨s, hbd, s, hbd, s, hbd, (intAlternatingSum_self s).symm⟩
  · obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, heq⟩ :=
      (heShiueVenkatIndexedConjectureAt_def p q l n ▸ h) s ⟨hs, hbd⟩
    rw [boundarySolUnionSet_def]
    exact ⟨s₁, Or.inl (Or.inl hs₁), s₂, Or.inl (Or.inr hs₂), s₃, Or.inr hs₃, heq⟩

/-! ### Section 3 worked examples -/

/-- For `6x + 9y + 20z = 84`, `\widehat S₁ = ∅`. -/
theorem boundarySolFinset1_six_nine_twenty_84 : boundarySolFinset1 6 9 20 84 = ∅ := by
  rw [boundarySolFinset1_eq_compute (by decide) (by decide)]; decide

/-- For `6x + 9y + 20z = 84`, `\widehat S₂ = {(14, 0, 0), (4, 0, 3)}`. -/
theorem boundarySolFinset2_six_nine_twenty_84 :
    boundarySolFinset2 6 9 20 84 = {(14, 0, 0), (4, 0, 3)} := by
  rw [boundarySolFinset2_eq_compute (by decide) (by decide)]; decide

/-- For `6x + 9y + 20z = 84`, `\widehat S₃` has the five boundary triples with `z = 0`. -/
theorem boundarySolFinset3_six_nine_twenty_84 :
    boundarySolFinset3 6 9 20 84 =
      {(14, 0, 0), (11, 2, 0), (8, 4, 0), (5, 6, 0), (2, 8, 0)} := by
  rw [boundarySolFinset3_eq_compute (by decide) (by decide)]; decide

/-- Alternating-sum recovery `(8, 4, 0) - (11, 2, 0) + (4, 0, 3) = (1, 2, 3)` for
`6x + 9y + 20z = 84`. -/
theorem intAlternatingSum_six_nine_twenty_84 :
    intAlternatingSum (8, 4, 0) (11, 2, 0) (4, 0, 3) = ((1 : ℤ), 2, 3) := by
  rw [intAlternatingSum_def]; norm_num

/-- Exhaustive slices `z = 0, 1, 2, 3` of `6x + 9y + 20z = 84`. -/
theorem threeVarSliceFinset_six_nine_twenty_84 :
    threeVarSliceFinset 6 9 20 84 0 =
        {(14, 0, 0), (11, 2, 0), (8, 4, 0), (5, 6, 0), (2, 8, 0)} ∧
      threeVarSliceFinset 6 9 20 84 1 = ∅ ∧
      threeVarSliceFinset 6 9 20 84 2 = ∅ ∧
      threeVarSliceFinset 6 9 20 84 3 = {(4, 0, 3), (1, 2, 3)} := by
  simp only [threeVarSliceFinset_eq_compute (p := 6) (q := 9) (by decide) (by decide) 20 84]
  decide

/-- Exact 7-element nonnegative solution set of `6x + 9y + 20z = 84`. -/
theorem threeVarSolFinset_six_nine_twenty_84 :
    threeVarSolFinset 6 9 20 84 =
      {(14, 0, 0), (11, 2, 0), (8, 4, 0), (5, 6, 0), (2, 8, 0), (4, 0, 3), (1, 2, 3)} := by
  rw [threeVarSolFinset_eq_compute (by decide) (by decide) (by decide)]; decide

/-- For `x + 2y + 3z = 14`, `\widehat S₁ = {(0, 7, 0), (0, 4, 2), (0, 1, 4)}`. -/
theorem boundarySolFinset1_one_two_three_14 :
    boundarySolFinset1 1 2 3 14 = {(0, 7, 0), (0, 4, 2), (0, 1, 4)} := by
  rw [boundarySolFinset1_eq_compute (by decide) (by decide)]; decide

/-- For `x + 2y + 3z = 14`, `\widehat S₂` has five boundary triples with `y = 0`. -/
theorem boundarySolFinset2_one_two_three_14 :
    boundarySolFinset2 1 2 3 14 =
      {(14, 0, 0), (11, 0, 1), (8, 0, 2), (5, 0, 3), (2, 0, 4)} := by
  rw [boundarySolFinset2_eq_compute (by decide) (by decide)]; decide

/-- For `x + 2y + 3z = 14`, `\widehat S₃` has eight boundary triples with `z = 0`. -/
theorem boundarySolFinset3_one_two_three_14 :
    boundarySolFinset3 1 2 3 14 =
      {(0, 7, 0), (2, 6, 0), (4, 5, 0), (6, 4, 0),
        (8, 3, 0), (10, 2, 0), (12, 1, 0), (14, 0, 0)} := by
  rw [boundarySolFinset3_eq_compute (by decide) (by decide)]; decide

/-- Exact boundary union cardinality `#\widehat S = 14` for `x + 2y + 3z = 14`. -/
theorem card_boundarySolUnionFinset_one_two_three_14 :
    #(boundarySolUnionFinset 1 2 3 14) = 14 := by
  rw [boundarySolUnionFinset_def, boundarySolFinset1_one_two_three_14,
    boundarySolFinset2_one_two_three_14, boundarySolFinset3_one_two_three_14]
  decide

/-- `(0, 1, 4)` minimizes `x + y + z` on `\widehat S₁` for `x + 2y + 3z = 14`. -/
theorem isLeast_sum_boundarySolFinset1_one_two_three_14 :
    (0, 1, 4) ∈ boundarySolFinset1 1 2 3 14 ∧
      ∀ s ∈ boundarySolFinset1 1 2 3 14, (0 : ℕ) + 1 + 4 ≤ s.1 + s.2.1 + s.2.2 := by
  rw [boundarySolFinset1_one_two_three_14]; decide

/-- Algorithmic interior finset generated from `(0, 1, 4) ∈ \widehat S₁` by subtracting elements
`s₂ ∈ \widehat S₂` with `s₂.2.2 < 4` and adding `s₃ ∈ \widehat S₃` whenever all three resulting
coordinates are strictly positive. -/
def interiorAlgFinsetOneTwoThree14 : Finset (ℕ × ℕ × ℕ) :=
  (((boundarySolFinset2 1 2 3 14).filter (fun s₂ ↦ s₂.2.2 < 4)) ×ˢ
      boundarySolFinset3 1 2 3 14).biUnion fun p ↦
    let v := intAlternatingSum (0, 1, 4) p.1 p.2
    if 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 then {(v.1.toNat, v.2.1.toNat, v.2.2.toNat)} else ∅

theorem interiorAlgFinsetOneTwoThree14_def :
    interiorAlgFinsetOneTwoThree14 =
      (((boundarySolFinset2 1 2 3 14).filter (fun s₂ ↦ s₂.2.2 < 4)) ×ˢ
          boundarySolFinset3 1 2 3 14).biUnion fun p ↦
        let v := intAlternatingSum (0, 1, 4) p.1 p.2
        if 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 then
          {(v.1.toNat, v.2.1.toNat, v.2.2.toNat)}
        else ∅ := by rfl

/-- The 4-step subtraction/addition algorithm yields the exact 10 strictly positive solutions of
`x + 2y + 3z = 14`. -/
theorem interiorAlgFinsetOneTwoThree14_eq :
    interiorAlgFinsetOneTwoThree14 =
      {(1, 5, 1), (3, 4, 1), (5, 3, 1), (7, 2, 1), (9, 1, 1),
        (2, 3, 2), (4, 2, 2), (6, 1, 2), (1, 2, 3), (3, 1, 3)} := by
  simp only [interiorAlgFinsetOneTwoThree14_def, boundarySolFinset2_one_two_three_14,
    boundarySolFinset3_one_two_three_14, intAlternatingSum_def]
  decide

/-- Exhaustive slices `z = 0, 1, 2, 3, 4` of `x + 2y + 3z = 14`. -/
theorem threeVarSliceFinset_one_two_three_14 :
    threeVarSliceFinset 1 2 3 14 0 =
        {(0, 7, 0), (2, 6, 0), (4, 5, 0), (6, 4, 0),
          (8, 3, 0), (10, 2, 0), (12, 1, 0), (14, 0, 0)} ∧
      threeVarSliceFinset 1 2 3 14 1 =
        {(11, 0, 1), (9, 1, 1), (7, 2, 1), (5, 3, 1), (3, 4, 1), (1, 5, 1)} ∧
      threeVarSliceFinset 1 2 3 14 2 =
        {(8, 0, 2), (6, 1, 2), (4, 2, 2), (2, 3, 2), (0, 4, 2)} ∧
      threeVarSliceFinset 1 2 3 14 3 = {(5, 0, 3), (3, 1, 3), (1, 2, 3)} ∧
      threeVarSliceFinset 1 2 3 14 4 = {(2, 0, 4), (0, 1, 4)} := by
  simp only [threeVarSliceFinset_eq_compute (p := 1) (q := 2) (by decide) (by decide) 3 14]
  decide

/-- The full solution finset of `x + 2y + 3z = 14` equals the union of `boundarySolUnionFinset`
and the 10 interior solutions produced by the 4-step algorithm. -/
theorem threeVarSolFinset_one_two_three_14_eq_union :
    threeVarSolFinset 1 2 3 14 =
      boundarySolUnionFinset 1 2 3 14 ∪ interiorAlgFinsetOneTwoThree14 := by
  rw [threeVarSolFinset_eq_compute (by decide) (by decide) (by decide),
    boundarySolUnionFinset_def, boundarySolFinset1_one_two_three_14,
    boundarySolFinset2_one_two_three_14, boundarySolFinset3_one_two_three_14,
    interiorAlgFinsetOneTwoThree14_eq]
  decide

/-- For `5x + 7y + 11z = 71`, `\widehat S₁ = {(0, 7, 2)}`. -/
theorem boundarySolFinset1_five_seven_eleven_71 :
    boundarySolFinset1 5 7 11 71 = {(0, 7, 2)} := by
  rw [boundarySolFinset1_eq_compute (by decide) (by decide)]; decide

/-- For `5x + 7y + 11z = 71`, `\widehat S₂ = {(1, 0, 6), (12, 0, 1)}`. -/
theorem boundarySolFinset2_five_seven_eleven_71 :
    boundarySolFinset2 5 7 11 71 = {(1, 0, 6), (12, 0, 1)} := by
  rw [boundarySolFinset2_eq_compute (by decide) (by decide)]; decide

/-- For `5x + 7y + 11z = 71`, `\widehat S₃ = {(3, 8, 0), (10, 3, 0)}`. -/
theorem boundarySolFinset3_five_seven_eleven_71 :
    boundarySolFinset3 5 7 11 71 = {(3, 8, 0), (10, 3, 0)} := by
  rw [boundarySolFinset3_eq_compute (by decide) (by decide)]; decide

/-- Alternating-sum verification for the four interior solutions and one non-nonnegative combination
of `5x + 7y + 11z = 71`. -/
theorem intAlternatingSum_five_seven_eleven_71 :
    intAlternatingSum (1, 0, 6) (0, 7, 2) (3, 8, 0) = ((4 : ℤ), 1, 4) ∧
      intAlternatingSum (10, 3, 0) (3, 8, 0) (0, 7, 2) = ((7 : ℤ), 2, 2) ∧
      intAlternatingSum (12, 0, 1) (10, 3, 0) (0, 7, 2) = ((2 : ℤ), 4, 3) ∧
      intAlternatingSum (12, 0, 1) (10, 3, 0) (3, 8, 0) = ((5 : ℤ), 5, 1) ∧
      intAlternatingSum (12, 0, 1) (0, 7, 2) (3, 8, 0) = ((15 : ℤ), 1, -1) := by
  simp only [intAlternatingSum_def]; decide

/-- Exhaustive slice counts `[2, 2, 2, 1, 1, 0, 1]` for `z = 0, ..., 6` in `5x + 7y + 11z = 71`. -/
theorem threeVarSliceCards_five_seven_eleven_71 :
    (#(threeVarSliceFinset 5 7 11 71 0), #(threeVarSliceFinset 5 7 11 71 1),
      #(threeVarSliceFinset 5 7 11 71 2), #(threeVarSliceFinset 5 7 11 71 3),
      #(threeVarSliceFinset 5 7 11 71 4), #(threeVarSliceFinset 5 7 11 71 5),
      #(threeVarSliceFinset 5 7 11 71 6)) = (2, 2, 2, 1, 1, 0, 1) := by
  simp only [threeVarSliceFinset_eq_compute (p := 5) (q := 7) (by decide) (by decide) 11 71]
  decide

/-- Exact 9-element nonnegative solution set of `5x + 7y + 11z = 71`. -/
theorem threeVarSolFinset_five_seven_eleven_71 :
    threeVarSolFinset 5 7 11 71 =
      {(0, 7, 2), (1, 0, 6), (12, 0, 1), (3, 8, 0), (10, 3, 0),
        (4, 1, 4), (7, 2, 2), (2, 4, 3), (5, 5, 1)} := by
  rw [threeVarSolFinset_eq_compute (by decide) (by decide) (by decide)]; decide

/-- Exact solution count `N(5, 7, 11, 71) = 9`. -/
theorem threeVarSolCount_five_seven_eleven_71 : threeVarSolCount 5 7 11 71 = 9 := by
  rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide),
    threeVarSolFinset_five_seven_eleven_71]
  decide

/-! ### Conjecture verification on worked examples and counterexamples -/

/-- `HeShiueVenkatConjectureAt 6 9 20 84` holds. -/
theorem heShiueVenkatConjectureAt_six_nine_twenty_84 :
    HeShiueVenkatConjectureAt 6 9 20 84 := by
  rw [heShiueVenkatConjectureAt_def]
  intro s hs
  rw [mem_threeVarSolSet_iff,
    ← mem_threeVarSolFinset_iff_of_pos (by decide) (by decide) (by decide),
    threeVarSolFinset_six_nine_twenty_84] at hs
  by_cases hbd : s ∈ boundarySolUnionSet 6 9 20 84
  · exact ⟨s, hbd, s, hbd, s, hbd, (intAlternatingSum_self s).symm⟩
  · have hmem : s ∈ boundarySolUnionFinset 6 9 20 84 ∨ s = (1, 2, 3) := by
      rw [boundarySolUnionFinset_def, boundarySolFinset1_six_nine_twenty_84,
        boundarySolFinset2_six_nine_twenty_84, boundarySolFinset3_six_nine_twenty_84]
      fin_cases hs <;> decide
    have h123 : s = (1, 2, 3) := hmem.resolve_left fun hc ↦
      hbd ((mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide)).mp hc)
    subst h123
    exact ⟨(8, 4, 0), by simp, (11, 2, 0), by simp, (4, 0, 3), by simp,
      intAlternatingSum_six_nine_twenty_84.symm⟩

/-- `HeShiueVenkatIndexedConjectureAt 1 2 3 14` holds. -/
theorem heShiueVenkatIndexedConjectureAt_one_two_three_14 :
    HeShiueVenkatIndexedConjectureAt 1 2 3 14 := by
  rw [heShiueVenkatIndexedConjectureAt_def]
  intro s hs
  rw [Set.mem_sdiff, mem_threeVarSolSet_iff,
    ← mem_threeVarSolFinset_iff_of_pos (by decide) (by decide) (by decide),
    ← mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide),
    threeVarSolFinset_one_two_three_14_eq_union] at hs
  have hint : s ∈ interiorAlgFinsetOneTwoThree14 := (Finset.mem_union.mp hs.1).resolve_left hs.2
  rw [interiorAlgFinsetOneTwoThree14_def, Finset.mem_biUnion] at hint
  rcases hint with ⟨⟨s₂, s₃⟩, hp, hmem⟩
  rw [Finset.mem_product, Finset.mem_filter] at hp
  dsimp only at hmem
  split_ifs at hmem with hpos
  · rw [Finset.mem_singleton] at hmem; subst hmem
    refine ⟨(0, 1, 4), by simp, s₂,
      (mem_boundarySolFinset2_iff_of_pos (by decide) (by decide)).mp hp.1.1 |>
        mem_boundarySolSet2_iff.mpr,
      s₃, (mem_boundarySolFinset3_iff_of_pos (by decide) (by decide)).mp hp.2 |>
        mem_boundarySolSet3_iff.mpr, ?_⟩
    rw [Int.toNat_of_nonneg hpos.1.le, Int.toNat_of_nonneg hpos.2.1.le,
      Int.toNat_of_nonneg hpos.2.2.le]
  · simp at hmem

/-- `HeShiueVenkatConjectureAt 1 2 3 14` holds. -/
theorem heShiueVenkatConjectureAt_one_two_three_14 :
    HeShiueVenkatConjectureAt 1 2 3 14 :=
  heShiueVenkatConjectureAt_of_indexed heShiueVenkatIndexedConjectureAt_one_two_three_14

/-- `HeShiueVenkatConjectureAt 5 7 11 71` holds. -/
theorem heShiueVenkatConjectureAt_five_seven_eleven_71 :
    HeShiueVenkatConjectureAt 5 7 11 71 := by
  rw [heShiueVenkatConjectureAt_def]
  intro s hs
  rw [mem_threeVarSolSet_iff,
    ← mem_threeVarSolFinset_iff_of_pos (by decide) (by decide) (by decide),
    threeVarSolFinset_five_seven_eleven_71] at hs
  by_cases hbd : s ∈ boundarySolUnionSet 5 7 11 71
  · exact ⟨s, hbd, s, hbd, s, hbd, (intAlternatingSum_self s).symm⟩
  · have hmem : s ∈ boundarySolUnionFinset 5 7 11 71 ∨
        s ∈ ({(4, 1, 4), (7, 2, 2), (2, 4, 3), (5, 5, 1)} : Finset (ℕ × ℕ × ℕ)) := by
      rw [boundarySolUnionFinset_def, boundarySolFinset1_five_seven_eleven_71,
        boundarySolFinset2_five_seven_eleven_71, boundarySolFinset3_five_seven_eleven_71]
      fin_cases hs <;> decide
    have hint := hmem.resolve_left fun hc ↦
      hbd ((mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide)).mp hc)
    fin_cases hint
    · exact ⟨(1, 0, 6), by simp, (0, 7, 2), by simp, (3, 8, 0), by simp,
        intAlternatingSum_five_seven_eleven_71.1.symm⟩
    · exact ⟨(10, 3, 0), by simp, (3, 8, 0), by simp, (0, 7, 2), by simp,
        intAlternatingSum_five_seven_eleven_71.2.1.symm⟩
    · exact ⟨(12, 0, 1), by simp, (10, 3, 0), by simp, (0, 7, 2), by simp,
        intAlternatingSum_five_seven_eleven_71.2.2.1.symm⟩
    · exact ⟨(12, 0, 1), by simp, (10, 3, 0), by simp, (3, 8, 0), by simp,
        intAlternatingSum_five_seven_eleven_71.2.2.2.1.symm⟩

/-- Even for `x + 2y + 3z = 14`, the boundary solution `(14, 0, 0) ∈ \widehat S₂` cannot be
written as `s₁ - s₂ + s₃` with `s₁ ∈ \widehat S₁`, `s₂ ∈ \widehat S₂`, `s₃ ∈ \widehat S₃`. -/
theorem not_forall_sol_eq_intAlternatingSum_indexed_one_two_three_14 :
    ¬ ∀ s ∈ threeVarSolSet 1 2 3 14,
        ∃ s₁ ∈ boundarySolSet1 1 2 3 14,
        ∃ s₂ ∈ boundarySolSet2 1 2 3 14,
        ∃ s₃ ∈ boundarySolSet3 1 2 3 14,
          ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃ := by
  intro h
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, heq⟩ :=
    h (14, 0, 0) (mem_threeVarSolSet_iff.mpr (by decide))
  rw [mem_boundarySolSet1_iff,
    ← mem_boundarySolFinset1_iff_of_pos (p := 1) (by decide) (by decide),
    boundarySolFinset1_one_two_three_14] at hs₁
  rw [mem_boundarySolSet2_iff] at hs₂
  rw [intAlternatingSum_def] at heq
  have hy := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) heq
  simp only [hs₂.1, Int.natCast_zero, sub_zero] at hy
  fin_cases hs₁ <;> dsimp only at hy <;> omega

/-- At `(3, 5, 7, 15)` (pairwise coprime primes `3 < 5 < 7`), all three boundary sets are
nonempty, yet `(1, 1, 1) ∈ threeVarSolSet 3 5 7 15` is not an alternating sum from
`boundarySolUnionSet 3 5 7 15`. -/
theorem boundarySol_nonempty_three_five_seven_15 :
    (boundarySolSet1 3 5 7 15).Nonempty ∧
      (boundarySolSet2 3 5 7 15).Nonempty ∧
      (boundarySolSet3 3 5 7 15).Nonempty :=
  ⟨⟨(0, 3, 0), by simp⟩, ⟨(5, 0, 0), by simp⟩, ⟨(0, 3, 0), by simp⟩⟩

theorem not_heShiueVenkatConjectureAt_three_five_seven_15 :
    ¬ HeShiueVenkatConjectureAt 3 5 7 15 := by
  rw [heShiueVenkatConjectureAt_def]
  intro h
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, heq⟩ := h (1, 1, 1) (mem_threeVarSolSet_iff.mpr (by decide))
  have hU : boundarySolUnionFinset 3 5 7 15 = {(0, 3, 0), (5, 0, 0)} := by
    rw [boundarySolUnionFinset_def, boundarySolFinset1_eq_compute (by decide) (by decide),
      boundarySolFinset2_eq_compute (by decide) (by decide),
      boundarySolFinset3_eq_compute (by decide) (by decide)]
    decide
  rw [← mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide), hU]
    at hs₁ hs₂ hs₃
  have hz : ∀ t ∈ ({(0, 3, 0), (5, 0, 0)} : Finset (ℕ × ℕ × ℕ)), t.2.2 = 0 := by decide
  rw [intAlternatingSum_def] at heq
  have hz_eq := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) heq
  dsimp only at hz_eq
  rw [hz s₁ hs₁, hz s₂ hs₂, hz s₃ hs₃] at hz_eq
  omega

/-- At `(5, 7, 11, 33)` (pairwise coprime primes `5 < 7 < 11`), all three boundary sets are
nonempty, yet `(3, 1, 1) ∈ threeVarSolSet 5 7 11 33` is not an alternating sum from
`boundarySolUnionSet 5 7 11 33`. -/
theorem boundarySol_nonempty_five_seven_eleven_33 :
    (boundarySolSet1 5 7 11 33).Nonempty ∧
      (boundarySolSet2 5 7 11 33).Nonempty ∧
      (boundarySolSet3 5 7 11 33).Nonempty :=
  ⟨⟨(0, 0, 3), by simp⟩, ⟨(0, 0, 3), by simp⟩, ⟨(1, 4, 0), by simp⟩⟩

theorem not_heShiueVenkatConjectureAt_five_seven_eleven_33 :
    ¬ HeShiueVenkatConjectureAt 5 7 11 33 := by
  rw [heShiueVenkatConjectureAt_def]
  intro h
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, heq⟩ := h (3, 1, 1) (mem_threeVarSolSet_iff.mpr (by decide))
  have hU : boundarySolUnionFinset 5 7 11 33 = {(0, 0, 3), (1, 4, 0)} := by
    rw [boundarySolUnionFinset_def, boundarySolFinset1_eq_compute (by decide) (by decide),
      boundarySolFinset2_eq_compute (by decide) (by decide),
      boundarySolFinset3_eq_compute (by decide) (by decide)]
    decide
  rw [← mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide), hU]
    at hs₁ hs₂ hs₃
  rw [intAlternatingSum_def] at heq
  have hy := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) heq
  dsimp only at hy
  have hy0 : ∀ t ∈ ({(0, 0, 3), (1, 4, 0)} : Finset (ℕ × ℕ × ℕ)), t.2.1 = 0 ∨ t.2.1 = 4 := by
    decide
  rcases hy0 s₁ hs₁ with h1 | h1 <;> rcases hy0 s₂ hs₂ with h2 | h2 <;>
    rcases hy0 s₃ hs₃ with h3 | h3 <;> omega

/-- Unconditional disproof of `HeShiueVenkatConjecture`. -/
theorem not_heShiueVenkatConjecture : ¬ HeShiueVenkatConjecture := by
  rw [heShiueVenkatConjecture_def]
  intro h
  exact not_heShiueVenkatConjectureAt_five_seven_eleven_33
    (h 5 7 11 33 (by decide) (by decide) (by decide) (by decide) (by decide))

/-! ### Consequence of the conjecture: counterexample and repaired sharp upper bounds -/

/-- Sum `\hat N = N₁ + N₂ + N₃` of the cardinalities of `\widehat S₁`, `\widehat S₂`, and
`\widehat S₃`. -/
def boundarySolCountSum (p q l n : ℕ) : ℕ :=
  #(boundarySolFinset1 p q l n) + #(boundarySolFinset2 p q l n) + #(boundarySolFinset3 p q l n)

theorem boundarySolCountSum_def (p q l n : ℕ) :
    boundarySolCountSum p q l n =
      #(boundarySolFinset1 p q l n) + #(boundarySolFinset2 p q l n) +
        #(boundarySolFinset3 p q l n) := by rfl

/-- The union cardinality `#(boundarySolUnionFinset p q l n)` is at most
`boundarySolCountSum p q l n`. -/
theorem card_boundarySolUnionFinset_le_boundarySolCountSum (p q l n : ℕ) :
    #(boundarySolUnionFinset p q l n) ≤ boundarySolCountSum p q l n := by
  rw [boundarySolUnionFinset_def, boundarySolCountSum_def]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-- Counterexample to the omitted singleton/pair terms in `N ≤ 3 * Nat.choose \hat N 3`: at
`(p, q, l, n) = (1, 2, 3, 1)`, `HeShiueVenkatConjectureAt 1 2 3 1` holds with
`boundarySolCountSum 1 2 3 1 = 2` and `threeVarSolCount 1 2 3 1 = 1 > 0 = 3 * Nat.choose 2 3`. -/
theorem consequence_counterexample_one_two_three_1 :
    HeShiueVenkatConjectureAt 1 2 3 1 ∧
      boundarySolCountSum 1 2 3 1 = 2 ∧
      threeVarSolCount 1 2 3 1 = 1 ∧
      ¬ (threeVarSolCount 1 2 3 1 ≤ 3 * Nat.choose (boundarySolCountSum 1 2 3 1) 3) := by
  have hS : threeVarSolFinset 1 2 3 1 = {(1, 0, 0)} := by
    rw [threeVarSolFinset_eq_compute (by decide) (by decide) (by decide)]; decide
  have h1 : boundarySolFinset1 1 2 3 1 = ∅ := by
    rw [boundarySolFinset1_eq_compute (by decide) (by decide)]; decide
  have h2 : boundarySolFinset2 1 2 3 1 = {(1, 0, 0)} := by
    rw [boundarySolFinset2_eq_compute (by decide) (by decide)]; decide
  have h3 : boundarySolFinset3 1 2 3 1 = {(1, 0, 0)} := by
    rw [boundarySolFinset3_eq_compute (by decide) (by decide)]; decide
  have hsum : boundarySolCountSum 1 2 3 1 = 2 := by
    rw [boundarySolCountSum_def, h1, h2, h3]; decide
  have hcnt : threeVarSolCount 1 2 3 1 = 1 := by
    rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide), hS]; decide
  have hconj : HeShiueVenkatConjectureAt 1 2 3 1 := by
    rw [heShiueVenkatConjectureAt_def]
    intro s hs
    rw [mem_threeVarSolSet_iff,
      ← mem_threeVarSolFinset_iff_of_pos (by decide) (by decide) (by decide), hS,
      Finset.mem_singleton] at hs
    subst hs
    have hmem : (1, 0, 0) ∈ boundarySolUnionSet 1 2 3 1 := by simp
    exact ⟨(1, 0, 0), hmem, (1, 0, 0), hmem, (1, 0, 0), hmem, by simp⟩
  refine ⟨hconj, hsum, hcnt, ?_⟩
  rw [hsum, hcnt]; decide

private def castTripleInt (s : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ))

private lemma castTripleInt_injective : Function.Injective castTripleInt := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  simp only [castTripleInt, Prod.mk.injEq, Int.natCast_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

private def sumZ (t : Finset (ℕ × ℕ × ℕ)) : ℤ × ℤ × ℤ :=
  (∑ u ∈ t, (u.1 : ℤ), ∑ u ∈ t, (u.2.1 : ℤ), ∑ u ∈ t, (u.2.2 : ℤ))

private def pairAltSums (t : Finset (ℕ × ℕ × ℕ)) : Finset (ℤ × ℤ × ℤ) :=
  t.image fun x ↦
    (3 * (x.1 : ℤ) - (sumZ t).1, 3 * (x.2.1 : ℤ) - (sumZ t).2.1, 3 * (x.2.2 : ℤ) - (sumZ t).2.2)

private def tripleAltSums (t : Finset (ℕ × ℕ × ℕ)) : Finset (ℤ × ℤ × ℤ) :=
  t.image fun x ↦
    ((sumZ t).1 - 2 * (x.1 : ℤ), (sumZ t).2.1 - 2 * (x.2.1 : ℤ), (sumZ t).2.2 - 2 * (x.2.2 : ℤ))

private lemma mem_pairAltSums_of_ne {s₁ s₂ : ℕ × ℕ × ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂) :
    intAlternatingSum s₁ s₂ s₁ ∈ (S.powersetCard 2).biUnion pairAltSums := by
  rw [Finset.mem_biUnion]
  refine ⟨{s₁, s₂}, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
    ⟨hs₁, Finset.singleton_subset_iff.mpr hs₂⟩, Finset.card_pair hne⟩, ?_⟩
  rw [pairAltSums, Finset.mem_image]
  refine ⟨s₁, Finset.mem_insert_self _ _, ?_⟩
  rw [sumZ, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne, intAlternatingSum_def]
  ext <;> dsimp only <;> ring

private lemma mem_tripleAltSums_of_pairwise_ne {s₁ s₂ s₃ : ℕ × ℕ × ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs₃ : s₃ ∈ S) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) :
    intAlternatingSum s₁ s₂ s₃ ∈ (S.powersetCard 3).biUnion tripleAltSums := by
  rw [Finset.mem_biUnion]
  have hsub : {s₁, s₂, s₃} ⊆ S := Finset.insert_subset_iff.mpr
    ⟨hs₁, Finset.insert_subset_iff.mpr ⟨hs₂, Finset.singleton_subset_iff.mpr hs₃⟩⟩
  have hcard : #{s₁, s₂, s₃} = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  refine ⟨{s₁, s₂, s₃}, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
  rw [tripleAltSums, Finset.mem_image]
  refine ⟨s₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  have hsum1 : ∑ u ∈ ({s₁, s₂, s₃} : Finset (ℕ × ℕ × ℕ)), (u.1 : ℤ) =
      (s₁.1 : ℤ) + s₂.1 + s₃.1 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  have hsum2 : ∑ u ∈ ({s₁, s₂, s₃} : Finset (ℕ × ℕ × ℕ)), (u.2.1 : ℤ) =
      (s₁.2.1 : ℤ) + s₂.2.1 + s₃.2.1 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  have hsum3 : ∑ u ∈ ({s₁, s₂, s₃} : Finset (ℕ × ℕ × ℕ)), (u.2.2 : ℤ) =
      (s₁.2.2 : ℤ) + s₂.2.2 + s₃.2.2 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  rw [sumZ, hsum1, hsum2, hsum3, intAlternatingSum_def]
  ext <;> dsimp only <;> ring

private lemma card_biUnion_pairAltSums_le (S : Finset (ℕ × ℕ × ℕ)) :
    #((S.powersetCard 2).biUnion pairAltSums) ≤ 2 * Nat.choose (#S) 2 := by
  calc #((S.powersetCard 2).biUnion pairAltSums)
      ≤ ∑ t ∈ S.powersetCard 2, #(pairAltSums t) := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ S.powersetCard 2, 2 := Finset.sum_le_sum fun t ht ↦
        Finset.card_image_le.trans_eq (Finset.mem_powersetCard.mp ht).2
    _ = 2 * Nat.choose (#S) 2 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma card_biUnion_tripleAltSums_le (S : Finset (ℕ × ℕ × ℕ)) :
    #((S.powersetCard 3).biUnion tripleAltSums) ≤ 3 * Nat.choose (#S) 3 := by
  calc #((S.powersetCard 3).biUnion tripleAltSums)
      ≤ ∑ t ∈ S.powersetCard 3, #(tripleAltSums t) := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ S.powersetCard 3, 3 := Finset.sum_le_sum fun t ht ↦
        Finset.card_image_le.trans_eq (Finset.mem_powersetCard.mp ht).2
    _ = 3 * Nat.choose (#S) 3 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, mul_comm]

/-- Sharp repaired conditional upper bound in terms of `M = #(boundarySolUnionFinset p q l n)`:
if `0 < p, q, l` and `HeShiueVenkatConjectureAt p q l n` holds, then
`threeVarSolCount p q l n ≤ M + 2 * Nat.choose M 2 + 3 * Nat.choose M 3`. -/
theorem threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt {p q l n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (hconj : HeShiueVenkatConjectureAt p q l n) :
    let M := #(boundarySolUnionFinset p q l n)
    threeVarSolCount p q l n ≤ M + 2 * Nat.choose M 2 + 3 * Nat.choose M 3 := by
  intro M
  set U := boundarySolUnionFinset p q l n
  let A₁ : Finset (ℤ × ℤ × ℤ) := U.image castTripleInt
  let A₂ : Finset (ℤ × ℤ × ℤ) := (U.powersetCard 2).biUnion pairAltSums
  let A₃ : Finset (ℤ × ℤ × ℤ) := (U.powersetCard 3).biUnion tripleAltSums
  have hsub : (threeVarSolFinset p q l n).image castTripleInt ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro v hv
    rw [Finset.mem_image] at hv; rcases hv with ⟨s, hs, rfl⟩
    rw [mem_threeVarSolFinset_iff_of_pos hp hq hl] at hs
    obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, heq⟩ :=
      (heShiueVenkatConjectureAt_def p q l n ▸ hconj) s (mem_threeVarSolSet_iff.mpr hs)
    rw [← mem_boundarySolUnionFinset_iff_of_pos hp hq hl] at hs₁ hs₂ hs₃
    change castTripleInt s = intAlternatingSum s₁ s₂ s₃ at heq; rw [heq]
    by_cases h12 : s₁ = s₂
    · subst h12
      have hval : intAlternatingSum s₁ s₁ s₃ = castTripleInt s₃ := by
        rw [intAlternatingSum_def, castTripleInt]; ext <;> dsimp only <;> ring
      rw [hval]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₃))
    · by_cases h23 : s₂ = s₃
      · subst h23
        have hval : intAlternatingSum s₁ s₂ s₂ = castTripleInt s₁ := by
          rw [intAlternatingSum_def, castTripleInt]; ext <;> dsimp only <;> ring
        rw [hval]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₁))
      · by_cases h13 : s₁ = s₃
        · subst h13
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (mem_pairAltSums_of_ne hs₁ hs₂ h12))
        · exact Finset.mem_union_right _
            (mem_tripleAltSums_of_pairwise_ne hs₁ hs₂ hs₃ h12 h13 h23)
  rw [threeVarSolCount_eq_card_finset hp hq hl,
    ← Finset.card_image_of_injective (threeVarSolFinset p q l n) castTripleInt_injective]
  calc #((threeVarSolFinset p q l n).image castTripleInt)
      ≤ #(A₁ ∪ A₂ ∪ A₃) := Finset.card_le_card hsub
    _ ≤ #A₁ + #A₂ + #A₃ :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ M + 2 * Nat.choose M 2 + 3 * Nat.choose M 3 :=
        Nat.add_le_add (Nat.add_le_add Finset.card_image_le (card_biUnion_pairAltSums_le U))
          (card_biUnion_tripleAltSums_le U)

/-- Sharp repaired conditional upper bound in terms of `\hat N = boundarySolCountSum p q l n`:
if `0 < p, q, l` and `HeShiueVenkatConjectureAt p q l n` holds, then
`threeVarSolCount p q l n ≤ \hat N + 2 * Nat.choose \hat N 2 + 3 * Nat.choose \hat N 3`. -/
theorem threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt {p q l n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (hconj : HeShiueVenkatConjectureAt p q l n) :
    let Nhat := boundarySolCountSum p q l n
    threeVarSolCount p q l n ≤ Nhat + 2 * Nat.choose Nhat 2 + 3 * Nat.choose Nhat 3 := by
  intro Nhat
  dsimp only [Nhat]
  have hM := card_boundarySolUnionFinset_le_boundarySolCountSum p q l n
  have h1 := threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt hp hq hl hconj
  dsimp only at h1
  have h2 := Nat.choose_le_choose 2 hM
  have h3 := Nat.choose_le_choose 3 hM
  omega

/-- Distinct-triple conditional upper bound: for `0 < p, q, l`, if every non-boundary solution
`s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n` equals `intAlternatingSum s₁ s₂ s₃`
for pairwise distinct `s₁, s₂, s₃ ∈ boundarySolUnionSet p q l n`, then
`threeVarSolCount p q l n ≤ M + 3 * Nat.choose M 3 ≤ \hat N + 3 * Nat.choose \hat N 3`. -/
theorem threeVarSolCount_le_distinct_of_heShiueVenkat {p q l n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (hdist : ∀ s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n,
      ∃ s₁ ∈ boundarySolUnionSet p q l n,
      ∃ s₂ ∈ boundarySolUnionSet p q l n,
      ∃ s₃ ∈ boundarySolUnionSet p q l n,
        s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
          ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃) :
    let M := #(boundarySolUnionFinset p q l n)
    let Nhat := boundarySolCountSum p q l n
    threeVarSolCount p q l n ≤ M + 3 * Nat.choose M 3 ∧
      threeVarSolCount p q l n ≤ Nhat + 3 * Nat.choose Nhat 3 := by
  intro M Nhat
  dsimp only [M, Nhat]
  set U := boundarySolUnionFinset p q l n
  let A₁ : Finset (ℤ × ℤ × ℤ) := U.image castTripleInt
  let A₃ : Finset (ℤ × ℤ × ℤ) := (U.powersetCard 3).biUnion tripleAltSums
  have hsub : (threeVarSolFinset p q l n).image castTripleInt ⊆ A₁ ∪ A₃ := by
    intro v hv
    rw [Finset.mem_image] at hv; rcases hv with ⟨s, hs, rfl⟩
    by_cases hbd : s ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hbd)
    · rw [mem_threeVarSolFinset_iff_of_pos hp hq hl] at hs
      rw [mem_boundarySolUnionFinset_iff_of_pos hp hq hl] at hbd
      obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23, heq⟩ :=
        hdist s ⟨mem_threeVarSolSet_iff.mpr hs, hbd⟩
      rw [← mem_boundarySolUnionFinset_iff_of_pos hp hq hl] at hs₁ hs₂ hs₃
      change castTripleInt s = intAlternatingSum s₁ s₂ s₃ at heq; rw [heq]
      exact Finset.mem_union_right _ (mem_tripleAltSums_of_pairwise_ne hs₁ hs₂ hs₃ h12 h13 h23)
  have hboundM : threeVarSolCount p q l n ≤ #U + 3 * Nat.choose (#U) 3 := by
    rw [threeVarSolCount_eq_card_finset hp hq hl,
      ← Finset.card_image_of_injective (threeVarSolFinset p q l n) castTripleInt_injective]
    calc #((threeVarSolFinset p q l n).image castTripleInt)
        ≤ #(A₁ ∪ A₃) := Finset.card_le_card hsub
      _ ≤ #A₁ + #A₃ := Finset.card_union_le _ _
      _ ≤ #U + 3 * Nat.choose (#U) 3 :=
          Nat.add_le_add Finset.card_image_le (card_biUnion_tripleAltSums_le U)
  have hM := card_boundarySolUnionFinset_le_boundarySolCountSum p q l n
  have h3 := Nat.choose_le_choose 3 hM
  dsimp only [U] at hboundM
  exact ⟨hboundM, by omega⟩

/-- Non-vacuity witness for `threeVarSolCount_le_distinct_of_heShiueVenkat` at
`(p, q, l, n) = (6, 9, 20, 84)`: the interior solution set contains `(1, 2, 3)`, and every
interior solution is the alternating sum of three pairwise distinct boundary solutions
`(8, 4, 0)`, `(11, 2, 0)`, `(4, 0, 3)`. -/
theorem threeVarSolCount_le_distinct_nonvacuous_six_nine_twenty_84 :
    (0 < (6 : ℕ)) ∧ (0 < (9 : ℕ)) ∧ (0 < (20 : ℕ)) ∧
      (1, 2, 3) ∈ threeVarSolSet 6 9 20 84 \ boundarySolUnionSet 6 9 20 84 ∧
      (∀ s ∈ threeVarSolSet 6 9 20 84 \ boundarySolUnionSet 6 9 20 84,
        ∃ s₁ ∈ boundarySolUnionSet 6 9 20 84,
        ∃ s₂ ∈ boundarySolUnionSet 6 9 20 84,
        ∃ s₃ ∈ boundarySolUnionSet 6 9 20 84,
          s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
            ((s.1 : ℤ), (s.2.1 : ℤ), (s.2.2 : ℤ)) = intAlternatingSum s₁ s₂ s₃) := by
  refine ⟨by decide, by decide, by decide, by simp, ?_⟩
  intro s hs
  rw [Set.mem_sdiff, mem_threeVarSolSet_iff,
    ← mem_threeVarSolFinset_iff_of_pos (by decide) (by decide) (by decide),
    ← mem_boundarySolUnionFinset_iff_of_pos (by decide) (by decide) (by decide),
    threeVarSolFinset_six_nine_twenty_84] at hs
  rcases hs with ⟨hs1, hs2⟩
  have hmem : s ∈ boundarySolUnionFinset 6 9 20 84 ∨ s = (1, 2, 3) := by
    rw [boundarySolUnionFinset_def, boundarySolFinset1_six_nine_twenty_84,
      boundarySolFinset2_six_nine_twenty_84, boundarySolFinset3_six_nine_twenty_84]
    fin_cases hs1 <;> decide
  have h123 : s = (1, 2, 3) := hmem.resolve_left hs2
  subst h123
  exact ⟨(8, 4, 0), by simp, (11, 2, 0), by simp, (4, 0, 3), by simp,
    by decide, by decide, by decide, intAlternatingSum_six_nine_twenty_84.symm⟩

end Papers.arxiv_2106_11449
