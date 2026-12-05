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

public import Papers.arxiv_2106_11449.Preliminaries

import Mathlib.Tactic.LinearCombination

/-!
# Order Reduction Algorithm and Boundary Solution Sets

This module formalizes the reduced two-variable equations, integer and nonnegative boundary
solution sets, `K₁, K₂, K₃` parametrizations, and affine-combination closure results for
Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat, *On the Solutions of Three Variable Frobenius
Related Problems Using Order Reduction Approach* (`arXiv:2106.11449v1`).

## Main declarations

- **Integer reduced equations and boundary sets**: `Papers.«arxiv-2106.11449».reducedSolSet1`,
  `Papers.«arxiv-2106.11449».reducedSolSet2`, `Papers.«arxiv-2106.11449».reducedSolSet3`,
  `Papers.«arxiv-2106.11449».exists_reduced_diophantine_iff_gcd_dvd`,
  `Papers.«arxiv-2106.11449».exists_reduced_diophantine_of_pairwise_coprime`,
  `Papers.«arxiv-2106.11449».threeVar_int_comb_eq`.
- **Nonnegative boundary sets, finsets, and parameterizations**:
  `Papers.«arxiv-2106.11449».boundarySolSet1`, `Papers.«arxiv-2106.11449».boundarySolSet2`,
  `Papers.«arxiv-2106.11449».boundarySolSet3`, `Papers.«arxiv-2106.11449».boundarySolUnionSet`,
  `Papers.«arxiv-2106.11449».boundarySolFinset1`, `Papers.«arxiv-2106.11449».boundarySolFinset2`,
  `Papers.«arxiv-2106.11449».boundarySolFinset3`,
  `Papers.«arxiv-2106.11449».boundarySolUnionFinset`,
  `Papers.«arxiv-2106.11449».mem_boundarySolSet1_iff_exists_k_rat`,
  `Papers.«arxiv-2106.11449».mem_boundarySolSet2_iff_exists_k_rat`,
  `Papers.«arxiv-2106.11449».mem_boundarySolSet3_iff_exists_k_rat`.
- **Affine-combination hyperplane identity and integer closure**:
  `Papers.«arxiv-2106.11449».threeVarSolSet_rat_comb_eq`,
  `Papers.«arxiv-2106.11449».boundarySol_rat_comb_eq`,
  `Papers.«arxiv-2106.11449».boundarySolUnion_rat_comb_eq`,
  `Papers.«arxiv-2106.11449».threeVarSolSet_int_comb_mem`,
  `Papers.«arxiv-2106.11449».boundarySol_int_comb_mem`,
  `Papers.«arxiv-2106.11449».boundarySolUnion_int_comb_mem`,
  `Papers.«arxiv-2106.11449».threeVarSolSet_comb_mem_of_sum_eq_one`,
  `Papers.«arxiv-2106.11449».threeVarSolSet_alternating_mem`,
  `Papers.«arxiv-2106.11449».not_mem_nat_rat_comb_one_two_three_14`.

## Source correspondence

- `arXiv:2106.11449v1`, Section 3 (lines 573–623): reduced two-variable system `\eqref{0.11}`,
  gcd solvability conditions, boundary sets `S₁, S₂, S₃`, nonnegative sets `\widehat S₁`,
  `\widehat S₂`, `\widehat S₃`, and `K₁, K₂, K₃` parametrizations in
  `Papers.«arxiv-2106.11449».exists_reduced_diophantine_iff_gcd_dvd`,
  `Papers.«arxiv-2106.11449».exists_reduced_diophantine_of_pairwise_coprime`,
  `Papers.«arxiv-2106.11449».reducedSolSet1`–`3`,
  `Papers.«arxiv-2106.11449».boundarySolSet1`–`3`,
  `Papers.«arxiv-2106.11449».boundarySolFinset1`–`3`, and
  `Papers.«arxiv-2106.11449».mem_boundarySolSet1_iff_exists_k_rat`–`3`.
- `arXiv:2106.11449v1`, Section 3, Proposition 3.2 (`\label{pro:3.1}`, lines 602–630, 779–792):
  rational hyperplane identity in `Papers.«arxiv-2106.11449».threeVarSolSet_rat_comb_eq`,
  `Papers.«arxiv-2106.11449».boundarySol_rat_comb_eq`, and
  `Papers.«arxiv-2106.11449».boundarySolUnion_rat_comb_eq`; repaired integer closure in
  `Papers.«arxiv-2106.11449».threeVarSolSet_int_comb_mem`,
  `Papers.«arxiv-2106.11449».threeVarSolSet_comb_mem_of_sum_eq_one`, and
  `Papers.«arxiv-2106.11449».threeVarSolSet_alternating_mem`.

## Formalization notes

- **Section 3, lines 576–616 (`arXiv:2106.11449v1`)**: Line 600 assigns `S₁, S₂, S₃` to the
  first, second, and third equations of `\eqref{0.11}` (`px + qy = n`, `qy + lz = n`,
  `px + lz = n`), whereas lines 612–616, 658–686, 710–716, and 872–880 consistently index
  `S₁ / \widehat S₁` by `x = 0` (`qy + lz = n`), `S₂ / \widehat S₂` by `y = 0` (`px + lz = n`),
  and `S₃ / \widehat S₃` by `z = 0` (`px + qy = n`). We follow the latter canonical coordinate
  convention.
- **Section 3, Proposition 3.2 (`\label{pro:3.1}`, lines 624–629, `arXiv:2106.11449v1`)**:
  Nonnegativity of `(a s₁ + b s₂ + c s₃) / (a + b + c)` over `ℚ` does not ensure integrality; at
  `(p, q, l, n) = (1, 2, 3, 14)`, `s₁ = (0, 7, 0) ∈ \widehat S₁`, `s₂ = (11, 0, 1) ∈ \widehat S₂`,
  `s₃ = (0, 7, 0) ∈ \widehat S₃`, and `(a, b, c) = (1, 1, 0)` produce `(11/2, 7/2, 1/2) ∉ ℕ³`
  (`Papers.«arxiv-2106.11449».not_mem_nat_rat_comb_one_two_three_14`). Repaired statements include
  divisibility by `a + b + c` in `ℤ` (`Papers.«arxiv-2106.11449».threeVarSolSet_int_comb_mem`).
-/

public section

namespace Papers.arxiv_2106_11449

open scoped Finset

/-! ### Reduced two-variable system and integer boundary sets -/

/-- Integer boundary solution set `S₁` consisting of triples `(0, y, z) ∈ ℤ³` satisfying
`q * y + l * z = n`. -/
def reducedSolSet1 (p q l n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {s | s.1 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n}

theorem reducedSolSet1_def (p q l n : ℕ) :
    reducedSolSet1 p q l n =
      {s | s.1 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n} := by rfl

@[simp, grind =]
theorem mem_reducedSolSet1_iff {p q l n : ℕ} {s : ℤ × ℤ × ℤ} :
    s ∈ reducedSolSet1 p q l n ↔ s.1 = 0 ∧ (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n := by
  rw [reducedSolSet1_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩⟩

/-- Integer boundary solution set `S₂`: triples `(x, 0, z) ∈ ℤ³` with `p * x + l * z = n`. -/
def reducedSolSet2 (p q l n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {s | s.2.1 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n}

theorem reducedSolSet2_def (p q l n : ℕ) :
    reducedSolSet2 p q l n =
      {s | s.2.1 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n} := by rfl

@[simp, grind =]
theorem mem_reducedSolSet2_iff {p q l n : ℕ} {s : ℤ × ℤ × ℤ} :
    s ∈ reducedSolSet2 p q l n ↔ s.2.1 = 0 ∧ (p : ℤ) * s.1 + (l : ℤ) * s.2.2 = n := by
  rw [reducedSolSet2_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩⟩

/-- Integer boundary solution set `S₃`: triples `(x, y, 0) ∈ ℤ³` with `p * x + q * y = n`. -/
def reducedSolSet3 (p q l n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {s | s.2.2 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n}

theorem reducedSolSet3_def (p q l n : ℕ) :
    reducedSolSet3 p q l n =
      {s | s.2.2 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 + (l : ℤ) * s.2.2 = n} := by rfl

@[simp, grind =]
theorem mem_reducedSolSet3_iff {p q l n : ℕ} {s : ℤ × ℤ × ℤ} :
    s ∈ reducedSolSet3 p q l n ↔ s.2.2 = 0 ∧ (p : ℤ) * s.1 + (q : ℤ) * s.2.1 = n := by
  rw [reducedSolSet3_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [h1] using h2⟩⟩

private theorem exists_twoVar_int_iff_nat_gcd_dvd (a b n : ℕ) :
    (∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = n) ↔ Nat.gcd a b ∣ n := by
  rw [exists_linear_diophantine_iff_gcd_dvd, Int.gcd_natCast_natCast, Int.natCast_dvd_natCast]

/-- `reducedSolSet1 p q l n` is nonempty over `ℤ` if and only if `Nat.gcd q l ∣ n`. -/
theorem reducedSolSet1_nonempty_iff (p q l n : ℕ) :
    (reducedSolSet1 p q l n).Nonempty ↔ Nat.gcd q l ∣ n := by
  rw [← exists_twoVar_int_iff_nat_gcd_dvd]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.2.1, s.2.2, (mem_reducedSolSet1_iff.mp hs).2⟩,
    fun ⟨y, z, hyz⟩ ↦ ⟨(0, y, z), mem_reducedSolSet1_iff.mpr ⟨rfl, hyz⟩⟩⟩

/-- `reducedSolSet2 p q l n` is nonempty over `ℤ` if and only if `Nat.gcd p l ∣ n`. -/
theorem reducedSolSet2_nonempty_iff (p q l n : ℕ) :
    (reducedSolSet2 p q l n).Nonempty ↔ Nat.gcd p l ∣ n := by
  rw [← exists_twoVar_int_iff_nat_gcd_dvd]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, s.2.2, (mem_reducedSolSet2_iff.mp hs).2⟩,
    fun ⟨x, z, hxz⟩ ↦ ⟨(x, 0, z), mem_reducedSolSet2_iff.mpr ⟨rfl, hxz⟩⟩⟩

/-- `reducedSolSet3 p q l n` is nonempty over `ℤ` if and only if `Nat.gcd p q ∣ n`. -/
theorem reducedSolSet3_nonempty_iff (p q l n : ℕ) :
    (reducedSolSet3 p q l n).Nonempty ↔ Nat.gcd p q ∣ n := by
  rw [← exists_twoVar_int_iff_nat_gcd_dvd]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, s.2.1, (mem_reducedSolSet3_iff.mp hs).2⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨(x, y, 0), mem_reducedSolSet3_iff.mpr ⟨rfl, hxy⟩⟩⟩

/-- Solvability of at least one reduced two-variable equation `q*y + l*z = n`,
`p*x + l*z = n`, or `p*x + q*y = n` over `ℤ` iff `gcd q l ∣ n ∨ gcd p l ∣ n ∨ gcd p q ∣ n`. -/
theorem exists_reduced_diophantine_iff_gcd_dvd (p q l n : ℕ) :
    ((∃ y z : ℤ, (q : ℤ) * y + (l : ℤ) * z = n) ∨
      (∃ x z : ℤ, (p : ℤ) * x + (l : ℤ) * z = n) ∨
      (∃ x y : ℤ, (p : ℤ) * x + (q : ℤ) * y = n)) ↔
      Nat.gcd q l ∣ n ∨ Nat.gcd p l ∣ n ∨ Nat.gcd p q ∣ n := by
  simp only [exists_twoVar_int_iff_nat_gcd_dvd]

/-- Nonemptiness of at least one integer boundary set `S₁`, `S₂`, `S₃` iff
`Nat.gcd q l ∣ n ∨ Nat.gcd p l ∣ n ∨ Nat.gcd p q ∣ n`. -/
theorem exists_reducedSolSet_nonempty_iff_gcd_dvd (p q l n : ℕ) :
    ((reducedSolSet1 p q l n).Nonempty ∨ (reducedSolSet2 p q l n).Nonempty ∨
      (reducedSolSet3 p q l n).Nonempty) ↔
      Nat.gcd q l ∣ n ∨ Nat.gcd p l ∣ n ∨ Nat.gcd p q ∣ n := by
  simp only [reducedSolSet1_nonempty_iff, reducedSolSet2_nonempty_iff, reducedSolSet3_nonempty_iff]

/-- Pairwise coprime `(p, q, l)` guarantee integer solvability of all three reduced equations. -/
theorem exists_reduced_diophantine_of_pairwise_coprime {p q l : ℕ}
    (hpq : Nat.Coprime p q) (hql : Nat.Coprime q l) (hpl : Nat.Coprime p l) (n : ℕ) :
    (∃ y z : ℤ, (q : ℤ) * y + (l : ℤ) * z = n) ∧
      (∃ x z : ℤ, (p : ℤ) * x + (l : ℤ) * z = n) ∧
      (∃ x y : ℤ, (p : ℤ) * x + (q : ℤ) * y = n) := by
  simp only [exists_twoVar_int_iff_nat_gcd_dvd, hql.gcd_eq_one, hpl.gcd_eq_one, hpq.gcd_eq_one,
    one_dvd, and_self]

/-- Integer hyperplane identity for linear combinations of three solutions in `ℤ³`. -/
theorem threeVar_int_comb_eq {p q l n : ℕ} (a b c : ℤ) {s₁ s₂ s₃ : ℤ × ℤ × ℤ}
    (h₁ : (p : ℤ) * s₁.1 + (q : ℤ) * s₁.2.1 + (l : ℤ) * s₁.2.2 = n)
    (h₂ : (p : ℤ) * s₂.1 + (q : ℤ) * s₂.2.1 + (l : ℤ) * s₂.2.2 = n)
    (h₃ : (p : ℤ) * s₃.1 + (q : ℤ) * s₃.2.1 + (l : ℤ) * s₃.2.2 = n) :
    (p : ℤ) * (a * s₁.1 + b * s₂.1 + c * s₃.1) +
      (q : ℤ) * (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) +
      (l : ℤ) * (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) = (a + b + c) * n := by
  linear_combination a * h₁ + b * h₂ + c * h₃

/-! ### Nonnegative boundary solution sets, finsets, and `K₁, K₂, K₃` parametrizations -/

/-- Nonnegative boundary solution set `\widehat S₁`: triples `(0, y, z) ∈ ℕ³` solving
`q * y + l * z = n`. -/
def boundarySolSet1 (p q l n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | s ∈ threeVarSolSet p q l n ∧ s.1 = 0}

theorem boundarySolSet1_def (p q l n : ℕ) :
    boundarySolSet1 p q l n = {s | s ∈ threeVarSolSet p q l n ∧ s.1 = 0} := by rfl

@[simp, grind =]
theorem mem_boundarySolSet1_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet1 p q l n ↔ s.1 = 0 ∧ q * s.2.1 + l * s.2.2 = n := by
  rw [boundarySolSet1_def, Set.mem_ofPred_eq, mem_threeVarSolSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2] using h1⟩, fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1] using h2, h1⟩⟩

/-- Nonnegative boundary solution set `\widehat S₂`: triples `(x, 0, z) ∈ ℕ³` solving
`p * x + l * z = n`. -/
def boundarySolSet2 (p q l n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | s ∈ threeVarSolSet p q l n ∧ s.2.1 = 0}

theorem boundarySolSet2_def (p q l n : ℕ) :
    boundarySolSet2 p q l n = {s | s ∈ threeVarSolSet p q l n ∧ s.2.1 = 0} := by rfl

@[simp, grind =]
theorem mem_boundarySolSet2_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet2 p q l n ↔ s.2.1 = 0 ∧ p * s.1 + l * s.2.2 = n := by
  rw [boundarySolSet2_def, Set.mem_ofPred_eq, mem_threeVarSolSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2] using h1⟩, fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1] using h2, h1⟩⟩

/-- Nonnegative boundary solution set `\widehat S₃`: triples `(x, y, 0) ∈ ℕ³` solving
`p * x + q * y = n`. -/
def boundarySolSet3 (p q l n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | s ∈ threeVarSolSet p q l n ∧ s.2.2 = 0}

theorem boundarySolSet3_def (p q l n : ℕ) :
    boundarySolSet3 p q l n = {s | s ∈ threeVarSolSet p q l n ∧ s.2.2 = 0} := by rfl

@[simp, grind =]
theorem mem_boundarySolSet3_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet3 p q l n ↔ s.2.2 = 0 ∧ p * s.1 + q * s.2.1 = n := by
  rw [boundarySolSet3_def, Set.mem_ofPred_eq, mem_threeVarSolSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [h2] using h1⟩, fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1] using h2, h1⟩⟩

/-- Union `\widehat S = \widehat S₁ ∪ \widehat S₂ ∪ \widehat S₃` of all nonnegative boundary
solutions of `p * x + q * y + l * z = n`. -/
def boundarySolUnionSet (p q l n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  boundarySolSet1 p q l n ∪ boundarySolSet2 p q l n ∪ boundarySolSet3 p q l n

theorem boundarySolUnionSet_def (p q l n : ℕ) :
    boundarySolUnionSet p q l n =
      boundarySolSet1 p q l n ∪ boundarySolSet2 p q l n ∪ boundarySolSet3 p q l n := by rfl

@[simp, grind =]
theorem mem_boundarySolUnionSet_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolUnionSet p q l n ↔
      p * s.1 + q * s.2.1 + l * s.2.2 = n ∧ (s.1 = 0 ∨ s.2.1 = 0 ∨ s.2.2 = 0) := by
  rw [boundarySolUnionSet_def, Set.mem_union, Set.mem_union, mem_boundarySolSet1_iff,
    mem_boundarySolSet2_iff, mem_boundarySolSet3_iff]
  constructor
  · rintro ((⟨h0, hs⟩ | ⟨h0, hs⟩) | ⟨h0, hs⟩)
    · exact ⟨by simpa [h0] using hs, Or.inl h0⟩
    · exact ⟨by simpa [h0] using hs, Or.inr (Or.inl h0)⟩
    · exact ⟨by simpa [h0] using hs, Or.inr (Or.inr h0)⟩
  · rintro ⟨hs, h0 | h0 | h0⟩
    · exact Or.inl (Or.inl ⟨h0, by simpa [h0] using hs⟩)
    · exact Or.inl (Or.inr ⟨h0, by simpa [h0] using hs⟩)
    · exact Or.inr ⟨h0, by simpa [h0] using hs⟩

/-- Inclusion `boundarySolUnionSet p q l n ⊆ threeVarSolSet p q l n`. -/
theorem boundarySolUnionSet_subset_threeVarSolSet (p q l n : ℕ) :
    boundarySolUnionSet p q l n ⊆ threeVarSolSet p q l n := fun _ hs ↦
  mem_threeVarSolSet_iff.mpr (mem_boundarySolUnionSet_iff.mp hs).1

private lemma boundarySolSet1_subset {p q l n : ℕ} {s : ℕ × ℕ × ℕ}
    (hs : s ∈ boundarySolSet1 p q l n) : s ∈ threeVarSolSet p q l n := by
  rw [mem_boundarySolSet1_iff] at hs; exact mem_threeVarSolSet_iff.mpr (by simpa [hs.1] using hs.2)

private lemma boundarySolSet2_subset {p q l n : ℕ} {s : ℕ × ℕ × ℕ}
    (hs : s ∈ boundarySolSet2 p q l n) : s ∈ threeVarSolSet p q l n := by
  rw [mem_boundarySolSet2_iff] at hs; exact mem_threeVarSolSet_iff.mpr (by simpa [hs.1] using hs.2)

private lemma boundarySolSet3_subset {p q l n : ℕ} {s : ℕ × ℕ × ℕ}
    (hs : s ∈ boundarySolSet3 p q l n) : s ∈ threeVarSolSet p q l n := by
  rw [mem_boundarySolSet3_iff] at hs; exact mem_threeVarSolSet_iff.mpr (by simpa [hs.1] using hs.2)

/-- Interior (strictly positive) solutions form the complement
`threeVarSolSet \ boundarySolUnionSet`. -/
theorem mem_diff_boundarySolUnionSet_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSolSet p q l n \ boundarySolUnionSet p q l n ↔
      p * s.1 + q * s.2.1 + l * s.2.2 = n ∧ 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 := by
  rw [Set.mem_sdiff, mem_threeVarSolSet_iff, mem_boundarySolUnionSet_iff]
  constructor
  · rintro ⟨hs, hnot⟩; refine ⟨hs, ?_, ?_, ?_⟩ <;> by_contra h0 <;> exact hnot ⟨hs, by omega⟩
  · rintro ⟨hs, hx, hy, hz⟩; exact ⟨hs, fun ⟨_, h0⟩ ↦ by omega⟩

/-- Finite set of bounded nonnegative boundary solutions `\widehat S₁` (`s.1 = 0`). -/
def boundarySolFinset1 (p q l n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (threeVarSolFinset p q l n).filter (fun s ↦ s.1 = 0)

theorem boundarySolFinset1_def (p q l n : ℕ) :
    boundarySolFinset1 p q l n = (threeVarSolFinset p q l n).filter (fun s ↦ s.1 = 0) := by rfl

@[simp, grind =]
theorem mem_boundarySolFinset1_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset1 p q l n ↔
      s.1 = 0 ∧ s.2.1 < n + 1 ∧ s.2.2 < n + 1 ∧ q * s.2.1 + l * s.2.2 = n := by
  rw [boundarySolFinset1_def, Finset.mem_filter, mem_threeVarSolFinset_iff]
  exact ⟨fun ⟨⟨_, hy, hz, hs⟩, hx⟩ ↦ ⟨hx, hy, hz, by simpa [hx] using hs⟩,
    fun ⟨hx, hy, hz, hs⟩ ↦ ⟨⟨by omega, hy, hz, by simpa [hx] using hs⟩, hx⟩⟩

/-- For `0 < q` and `0 < l`, `boundarySolFinset1 p q l n` contains all triples `(0, y, z) ∈ ℕ³`
solving `q * y + l * z = n`. -/
theorem mem_boundarySolFinset1_iff_of_pos {p q l : ℕ} (hq : 0 < q) (hl : 0 < l)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset1 p q l n ↔ s.1 = 0 ∧ q * s.2.1 + l * s.2.2 = n := by
  rw [mem_boundarySolFinset1_iff]; refine ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hx, hs⟩ ↦ ?_⟩
  have hy := Nat.le_mul_of_pos_left s.2.1 hq
  have hz := Nat.le_mul_of_pos_left s.2.2 hl
  exact ⟨hx, by omega, by omega, hs⟩

/-- Finite set of bounded nonnegative boundary solutions `\widehat S₂` (`s.2.1 = 0`). -/
def boundarySolFinset2 (p q l n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (threeVarSolFinset p q l n).filter (fun s ↦ s.2.1 = 0)

theorem boundarySolFinset2_def (p q l n : ℕ) :
    boundarySolFinset2 p q l n = (threeVarSolFinset p q l n).filter (fun s ↦ s.2.1 = 0) := by rfl

@[simp, grind =]
theorem mem_boundarySolFinset2_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset2 p q l n ↔
      s.2.1 = 0 ∧ s.1 < n + 1 ∧ s.2.2 < n + 1 ∧ p * s.1 + l * s.2.2 = n := by
  rw [boundarySolFinset2_def, Finset.mem_filter, mem_threeVarSolFinset_iff]
  exact ⟨fun ⟨⟨hx, _, hz, hs⟩, hy⟩ ↦ ⟨hy, hx, hz, by simpa [hy] using hs⟩,
    fun ⟨hy, hx, hz, hs⟩ ↦ ⟨⟨hx, by omega, hz, by simpa [hy] using hs⟩, hy⟩⟩

/-- For `0 < p` and `0 < l`, `boundarySolFinset2 p q l n` contains all triples `(x, 0, z) ∈ ℕ³`
solving `p * x + l * z = n`. -/
theorem mem_boundarySolFinset2_iff_of_pos {p q l : ℕ} (hp : 0 < p) (hl : 0 < l)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset2 p q l n ↔ s.2.1 = 0 ∧ p * s.1 + l * s.2.2 = n := by
  rw [mem_boundarySolFinset2_iff]; refine ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hy, hs⟩ ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left s.1 hp
  have hz := Nat.le_mul_of_pos_left s.2.2 hl
  exact ⟨hy, by omega, by omega, hs⟩

/-- Finite set of bounded nonnegative boundary solutions `\widehat S₃` (`s.2.2 = 0`). -/
def boundarySolFinset3 (p q l n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (threeVarSolFinset p q l n).filter (fun s ↦ s.2.2 = 0)

theorem boundarySolFinset3_def (p q l n : ℕ) :
    boundarySolFinset3 p q l n = (threeVarSolFinset p q l n).filter (fun s ↦ s.2.2 = 0) := by rfl

@[simp, grind =]
theorem mem_boundarySolFinset3_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset3 p q l n ↔
      s.2.2 = 0 ∧ s.1 < n + 1 ∧ s.2.1 < n + 1 ∧ p * s.1 + q * s.2.1 = n := by
  rw [boundarySolFinset3_def, Finset.mem_filter, mem_threeVarSolFinset_iff]
  exact ⟨fun ⟨⟨hx, hy, _, hs⟩, hz⟩ ↦ ⟨hz, hx, hy, by simpa [hz] using hs⟩,
    fun ⟨hz, hx, hy, hs⟩ ↦ ⟨⟨hx, hy, by omega, by simpa [hz] using hs⟩, hz⟩⟩

/-- For `0 < p` and `0 < q`, `boundarySolFinset3 p q l n` contains all triples `(x, y, 0) ∈ ℕ³`
solving `p * x + q * y = n`. -/
theorem mem_boundarySolFinset3_iff_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolFinset3 p q l n ↔ s.2.2 = 0 ∧ p * s.1 + q * s.2.1 = n := by
  rw [mem_boundarySolFinset3_iff]; refine ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hz, hs⟩ ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left s.1 hp
  have hy := Nat.le_mul_of_pos_left s.2.1 hq
  exact ⟨hz, by omega, by omega, hs⟩

/-- Union finset `\widehat S = \widehat S₁ ∪ \widehat S₂ ∪ \widehat S₃` of bounded nonnegative
boundary solutions. -/
def boundarySolUnionFinset (p q l n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  boundarySolFinset1 p q l n ∪ boundarySolFinset2 p q l n ∪ boundarySolFinset3 p q l n

theorem boundarySolUnionFinset_def (p q l n : ℕ) :
    boundarySolUnionFinset p q l n =
      boundarySolFinset1 p q l n ∪ boundarySolFinset2 p q l n ∪ boundarySolFinset3 p q l n := by
  rfl

/-- Inclusion `boundarySolUnionFinset p q l n ⊆ threeVarSolFinset p q l n`. -/
theorem boundarySolUnionFinset_subset_threeVarSolFinset (p q l n : ℕ) :
    boundarySolUnionFinset p q l n ⊆ threeVarSolFinset p q l n := by
  intro s hs
  rw [boundarySolUnionFinset_def, Finset.mem_union, Finset.mem_union, boundarySolFinset1_def,
    boundarySolFinset2_def, boundarySolFinset3_def] at hs
  rcases hs with (hs | hs) | hs <;> exact (Finset.mem_filter.mp hs).1

/-- For `0 < p`, `0 < q`, `0 < l`, membership in `boundarySolUnionFinset p q l n` is equivalent to
membership in `boundarySolUnionSet p q l n`. -/
theorem mem_boundarySolUnionFinset_iff_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolUnionFinset p q l n ↔ s ∈ boundarySolUnionSet p q l n := by
  rw [boundarySolUnionFinset_def, boundarySolUnionSet_def, Finset.mem_union, Finset.mem_union,
    Set.mem_union, Set.mem_union, mem_boundarySolFinset1_iff_of_pos hq hl,
    mem_boundarySolFinset2_iff_of_pos hp hl, mem_boundarySolFinset3_iff_of_pos hp hq,
    mem_boundarySolSet1_iff, mem_boundarySolSet2_iff, mem_boundarySolSet3_iff]

/-- Coercion of `boundarySolUnionFinset p q l n` equals `boundarySolUnionSet p q l n` when
`0 < p, q, l`. -/
theorem coe_boundarySolUnionFinset_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) : (boundarySolUnionFinset p q l n : Set (ℕ × ℕ × ℕ)) = boundarySolUnionSet p q l n := by
  ext s; exact mem_boundarySolUnionFinset_iff_of_pos hp hq hl

/-- Coercions of `boundarySolFinset1`, `boundarySolFinset2`, and `boundarySolFinset3` equal
`boundarySolSet1`, `boundarySolSet2`, and `boundarySolSet3` when the active coefficients are
positive. -/
theorem coe_boundarySolFinset1_of_pos {p q l : ℕ} (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    (boundarySolFinset1 p q l n : Set (ℕ × ℕ × ℕ)) = boundarySolSet1 p q l n := by
  ext s; simp [mem_boundarySolFinset1_iff_of_pos hq hl]

theorem coe_boundarySolFinset2_of_pos {p q l : ℕ} (hp : 0 < p) (hl : 0 < l) (n : ℕ) :
    (boundarySolFinset2 p q l n : Set (ℕ × ℕ × ℕ)) = boundarySolSet2 p q l n := by
  ext s; simp [mem_boundarySolFinset2_iff_of_pos hp hl]

theorem coe_boundarySolFinset3_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (boundarySolFinset3 p q l n : Set (ℕ × ℕ × ℕ)) = boundarySolSet3 p q l n := by
  ext s; simp [mem_boundarySolFinset3_iff_of_pos hp hq]

/-- Cardinality of `boundarySolFinset1 p q l n` equals `twoVarSolCount q l n` when `0 < q, l`. -/
theorem card_boundarySolFinset1_eq_twoVarSolCount {p q l : ℕ} (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) : #(boundarySolFinset1 p q l n) = twoVarSolCount q l n := by
  rw [twoVarSolCount_eq_card_finset hq hl]
  refine Finset.card_bij (fun s _ ↦ (s.2.1, s.2.2))
    (fun s hs ↦ (mem_twoVarSolFinset_iff_of_pos hq hl).mpr
      ((mem_boundarySolFinset1_iff_of_pos hq hl).mp hs).2)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [mem_boundarySolFinset1_iff_of_pos hq hl] at hs₁ hs₂
      rcases s₁ with ⟨_, _, _⟩; rcases s₂ with ⟨_, _, _⟩
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨hs₁.1.trans hs₂.1.symm, heq.1, heq.2⟩)
    (fun u hu ↦ ⟨(0, u.1, u.2), (mem_boundarySolFinset1_iff_of_pos hq hl).mpr
      ⟨rfl, (mem_twoVarSolFinset_iff_of_pos hq hl).mp hu⟩, rfl⟩)

/-- Cardinality of `boundarySolFinset2 p q l n` equals `twoVarSolCount p l n` when `0 < p, l`. -/
theorem card_boundarySolFinset2_eq_twoVarSolCount {p q l : ℕ} (hp : 0 < p) (hl : 0 < l)
    (n : ℕ) : #(boundarySolFinset2 p q l n) = twoVarSolCount p l n := by
  rw [twoVarSolCount_eq_card_finset hp hl]
  refine Finset.card_bij (fun s _ ↦ (s.1, s.2.2))
    (fun s hs ↦ (mem_twoVarSolFinset_iff_of_pos hp hl).mpr
      ((mem_boundarySolFinset2_iff_of_pos hp hl).mp hs).2)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [mem_boundarySolFinset2_iff_of_pos hp hl] at hs₁ hs₂
      rcases s₁ with ⟨_, _, _⟩; rcases s₂ with ⟨_, _, _⟩
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1, hs₁.1.trans hs₂.1.symm, heq.2⟩)
    (fun u hu ↦ ⟨(u.1, 0, u.2), (mem_boundarySolFinset2_iff_of_pos hp hl).mpr
      ⟨rfl, (mem_twoVarSolFinset_iff_of_pos hp hl).mp hu⟩, rfl⟩)

/-- Cardinality of `boundarySolFinset3 p q l n` equals `twoVarSolCount p q n` when `0 < p, q`. -/
theorem card_boundarySolFinset3_eq_twoVarSolCount {p q l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) : #(boundarySolFinset3 p q l n) = twoVarSolCount p q n := by
  rw [twoVarSolCount_eq_card_finset hp hq]
  refine Finset.card_bij (fun s _ ↦ (s.1, s.2.1))
    (fun s hs ↦ (mem_twoVarSolFinset_iff_of_pos hp hq).mpr
      ((mem_boundarySolFinset3_iff_of_pos hp hq).mp hs).2)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      rw [mem_boundarySolFinset3_iff_of_pos hp hq] at hs₁ hs₂
      rcases s₁ with ⟨_, _, _⟩; rcases s₂ with ⟨_, _, _⟩
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1, heq.2, hs₁.1.trans hs₂.1.symm⟩)
    (fun u hu ↦ ⟨(u.1, u.2, 0), (mem_boundarySolFinset3_iff_of_pos hp hq).mpr
      ⟨rfl, (mem_twoVarSolFinset_iff_of_pos hp hq).mp hu⟩, rfl⟩)

private lemma twoVar_nat_eq_iff_param_rat {a b n x₀ y₀ : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₀ : a * x₀ + b * y₀ = n) (x y : ℕ) :
    a * x + b * y = n ↔
      ∃ k : ℤ,
        -(x₀ * (Nat.gcd a b : ℚ)) / b ≤ k ∧
        (k : ℚ) ≤ (y₀ * (Nat.gcd a b : ℚ)) / a ∧
        (x : ℤ) = x₀ + k * (b / Nat.gcd a b) ∧
        (y : ℤ) = y₀ - k * (a / Nat.gcd a b) := by
  have ha_int : (0 : ℤ) < a := by exact_mod_cast ha
  have hb_int : (0 : ℤ) < b := by exact_mod_cast hb
  have h₀_int : (a : ℤ) * x₀ + (b : ℤ) * y₀ = n := by exact_mod_cast h₀
  constructor
  · intro hxy
    have hxy_int : (a : ℤ) * x + (b : ℤ) * y = n := by exact_mod_cast hxy
    obtain ⟨k, hkx, hky⟩ :=
      (linear_diophantine_eq_iff_exists_mul_div_gcd (Or.inl ha_int.ne') h₀_int x y).mp hxy_int
    have hnn : 0 ≤ (x₀ : ℤ) + ((b : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) * k ∧
        0 ≤ (y₀ : ℤ) - ((a : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) * k :=
      ⟨hkx ▸ Int.natCast_nonneg x, hky ▸ Int.natCast_nonneg y⟩
    rw [nonneg_add_sub_div_gcd_iff_rat ha_int hb_int, Int.gcd_natCast_natCast] at hnn
    rw [Int.gcd_natCast_natCast] at hkx hky
    exact ⟨k, hnn.1, hnn.2, by rw [hkx, mul_comm], by rw [hky, mul_comm]⟩
  · rintro ⟨k, -, -, hkx, hky⟩
    have hxy_int : (a : ℤ) * x + (b : ℤ) * y = n :=
      (linear_diophantine_eq_iff_exists_mul_div_gcd (Or.inl ha_int.ne') h₀_int x y).mpr
        ⟨k, by rw [hkx, Int.gcd_natCast_natCast, mul_comm],
          by rw [hky, Int.gcd_natCast_natCast, mul_comm]⟩
    exact_mod_cast hxy_int

/-- Exact `K₁` particular-solution parametrization equivalence for `boundarySolSet1`. -/
theorem mem_boundarySolSet1_iff_exists_k_rat {p q l n y₂₀ z₂₀ : ℕ}
    (hq : 0 < q) (hl : 0 < l) (h₀ : q * y₂₀ + l * z₂₀ = n) {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet1 p q l n ↔
      ∃ k₂ : ℤ,
        -(y₂₀ * (Nat.gcd q l : ℚ)) / l ≤ k₂ ∧
        (k₂ : ℚ) ≤ (z₂₀ * (Nat.gcd q l : ℚ)) / q ∧
        (s.1 : ℤ) = 0 ∧
        (s.2.1 : ℤ) = y₂₀ + k₂ * (l / Nat.gcd q l) ∧
        (s.2.2 : ℤ) = z₂₀ - k₂ * (q / Nat.gcd q l) := by
  rw [mem_boundarySolSet1_iff, twoVar_nat_eq_iff_param_rat hq hl h₀ s.2.1 s.2.2]
  exact ⟨fun ⟨hx, k₂, h1, h2, h3, h4⟩ ↦ ⟨k₂, h1, h2, by exact_mod_cast hx, h3, h4⟩,
    fun ⟨k₂, h1, h2, hx, h3, h4⟩ ↦ ⟨by exact_mod_cast hx, k₂, h1, h2, h3, h4⟩⟩

/-- Exact `K₂` particular-solution parametrization equivalence for `boundarySolSet2`. -/
theorem mem_boundarySolSet2_iff_exists_k_rat {p q l n x₃₀ z₃₀ : ℕ}
    (hp : 0 < p) (hl : 0 < l) (h₀ : p * x₃₀ + l * z₃₀ = n) {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet2 p q l n ↔
      ∃ k₃ : ℤ,
        -(x₃₀ * (Nat.gcd p l : ℚ)) / l ≤ k₃ ∧
        (k₃ : ℚ) ≤ (z₃₀ * (Nat.gcd p l : ℚ)) / p ∧
        (s.1 : ℤ) = x₃₀ + k₃ * (l / Nat.gcd p l) ∧
        (s.2.1 : ℤ) = 0 ∧
        (s.2.2 : ℤ) = z₃₀ - k₃ * (p / Nat.gcd p l) := by
  rw [mem_boundarySolSet2_iff, twoVar_nat_eq_iff_param_rat hp hl h₀ s.1 s.2.2]
  exact ⟨fun ⟨hy, k₃, h1, h2, h3, h4⟩ ↦ ⟨k₃, h1, h2, h3, by exact_mod_cast hy, h4⟩,
    fun ⟨k₃, h1, h2, h3, hy, h4⟩ ↦ ⟨by exact_mod_cast hy, k₃, h1, h2, h3, h4⟩⟩

/-- Exact `K₃` particular-solution parametrization equivalence for `boundarySolSet3`. -/
theorem mem_boundarySolSet3_iff_exists_k_rat {p q l n x₁₀ y₁₀ : ℕ}
    (hp : 0 < p) (hq : 0 < q) (h₀ : p * x₁₀ + q * y₁₀ = n) {s : ℕ × ℕ × ℕ} :
    s ∈ boundarySolSet3 p q l n ↔
      ∃ k₁ : ℤ,
        -(x₁₀ * (Nat.gcd p q : ℚ)) / q ≤ k₁ ∧
        (k₁ : ℚ) ≤ (y₁₀ * (Nat.gcd p q : ℚ)) / p ∧
        (s.1 : ℤ) = x₁₀ + k₁ * (q / Nat.gcd p q) ∧
        (s.2.1 : ℤ) = y₁₀ - k₁ * (p / Nat.gcd p q) ∧
        (s.2.2 : ℤ) = 0 := by
  rw [mem_boundarySolSet3_iff, twoVar_nat_eq_iff_param_rat hp hq h₀ s.1 s.2.1]
  exact ⟨fun ⟨hz, k₁, h1, h2, h3, h4⟩ ↦ ⟨k₁, h1, h2, h3, h4, by exact_mod_cast hz⟩,
    fun ⟨k₁, h1, h2, h3, h4, hz⟩ ↦ ⟨by exact_mod_cast hz, k₁, h1, h2, h3, h4⟩⟩

/-! ### Rational hyperplane identity, repaired integer closure, and erratum witness -/

/-- Rational hyperplane identity: every affine combination
`(a * s₁ + b * s₂ + c * s₃) / (a + b + c)` of three solutions in `threeVarSolSet p q l n` with
`a + b + c ≠ 0` solves `p * vx + q * vy + l * vz = n` over `ℚ`. -/
theorem threeVarSolSet_rat_comb_eq {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ threeVarSolSet p q l n)
    (h₂ : s₂ ∈ threeVarSolSet p q l n) (h₃ : s₃ ∈ threeVarSolSet p q l n) :
    (p : ℚ) * (((a * s₁.1 + b * s₂.1 + c * s₃.1 : ℤ) : ℚ) / (a + b + c)) +
      (q : ℚ) * (((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1 : ℤ) : ℚ) / (a + b + c)) +
      (l : ℚ) * (((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2 : ℤ) : ℚ) / (a + b + c)) = n := by
  rw [mem_threeVarSolSet_iff] at h₁ h₂ h₃
  have hs₁ : (p : ℤ) * (s₁.1 : ℤ) + (q : ℤ) * (s₁.2.1 : ℤ) + (l : ℤ) * (s₁.2.2 : ℤ) = n := by
    exact_mod_cast h₁
  have hs₂ : (p : ℤ) * (s₂.1 : ℤ) + (q : ℤ) * (s₂.2.1 : ℤ) + (l : ℤ) * (s₂.2.2 : ℤ) = n := by
    exact_mod_cast h₂
  have hs₃ : (p : ℤ) * (s₃.1 : ℤ) + (q : ℤ) * (s₃.2.1 : ℤ) + (l : ℤ) * (s₃.2.2 : ℤ) = n := by
    exact_mod_cast h₃
  have hint := threeVar_int_comb_eq a b c (s₁ := (s₁.1, s₁.2.1, s₁.2.2))
    (s₂ := (s₂.1, s₂.2.1, s₂.2.2)) (s₃ := (s₃.1, s₃.2.1, s₃.2.2)) hs₁ hs₂ hs₃
  have hq : (((p : ℤ) * (a * s₁.1 + b * s₂.1 + c * s₃.1) +
      (q : ℤ) * (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) +
      (l : ℤ) * (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) : ℤ) : ℚ) =
      (((a + b + c) * n : ℤ) : ℚ) := by exact_mod_cast hint
  have habc_rat : (a : ℚ) + b + c ≠ 0 := by exact_mod_cast habc
  rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, div_eq_iff habc_rat]
  push_cast at hq ⊢; linarith

/-- Rational hyperplane identity specialized to `s₁ ∈ boundarySolSet1`, `s₂ ∈ boundarySolSet2`,
and `s₃ ∈ boundarySolSet3`. -/
theorem boundarySol_rat_comb_eq {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ boundarySolSet1 p q l n)
    (h₂ : s₂ ∈ boundarySolSet2 p q l n) (h₃ : s₃ ∈ boundarySolSet3 p q l n) :
    (p : ℚ) * (((a * s₁.1 + b * s₂.1 + c * s₃.1 : ℤ) : ℚ) / (a + b + c)) +
      (q : ℚ) * (((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1 : ℤ) : ℚ) / (a + b + c)) +
      (l : ℚ) * (((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2 : ℤ) : ℚ) / (a + b + c)) = n :=
  threeVarSolSet_rat_comb_eq habc (boundarySolSet1_subset h₁) (boundarySolSet2_subset h₂)
    (boundarySolSet3_subset h₃)

/-- Rational hyperplane identity specialized to `s₁, s₂, s₃ ∈ boundarySolUnionSet p q l n`. -/
theorem boundarySolUnion_rat_comb_eq {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ boundarySolUnionSet p q l n)
    (h₂ : s₂ ∈ boundarySolUnionSet p q l n) (h₃ : s₃ ∈ boundarySolUnionSet p q l n) :
    (p : ℚ) * (((a * s₁.1 + b * s₂.1 + c * s₃.1 : ℤ) : ℚ) / (a + b + c)) +
      (q : ℚ) * (((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1 : ℤ) : ℚ) / (a + b + c)) +
      (l : ℚ) * (((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2 : ℤ) : ℚ) / (a + b + c)) = n :=
  threeVarSolSet_rat_comb_eq habc (boundarySolUnionSet_subset_threeVarSolSet p q l n h₁)
    (boundarySolUnionSet_subset_threeVarSolSet p q l n h₂)
    (boundarySolUnionSet_subset_threeVarSolSet p q l n h₃)

/-- Repaired nonnegative integer solution closure: if `a + b + c ≠ 0` divides each component of
`a * s₁ + b * s₂ + c * s₃` in `ℤ` and each integer quotient is nonnegative, then the quotient
triple lies in `threeVarSolSet p q l n`. -/
theorem threeVarSolSet_int_comb_mem {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ threeVarSolSet p q l n)
    (h₂ : s₂ ∈ threeVarSolSet p q l n) (h₃ : s₃ ∈ threeVarSolSet p q l n)
    (hxd : a + b + c ∣ a * s₁.1 + b * s₂.1 + c * s₃.1)
    (hyd : a + b + c ∣ a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1)
    (hzd : a + b + c ∣ a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2)
    (hx0 : 0 ≤ (a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c))
    (hy0 : 0 ≤ (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c))
    (hz0 : 0 ≤ (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)) :
    (((a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c)).toNat,
      ((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c)).toNat,
      ((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)).toNat) ∈ threeVarSolSet p q l n := by
  rw [mem_threeVarSolSet_iff] at h₁ h₂ h₃ ⊢
  have hs₁ : (p : ℤ) * (s₁.1 : ℤ) + (q : ℤ) * (s₁.2.1 : ℤ) + (l : ℤ) * (s₁.2.2 : ℤ) = n := by
    exact_mod_cast h₁
  have hs₂ : (p : ℤ) * (s₂.1 : ℤ) + (q : ℤ) * (s₂.2.1 : ℤ) + (l : ℤ) * (s₂.2.2 : ℤ) = n := by
    exact_mod_cast h₂
  have hs₃ : (p : ℤ) * (s₃.1 : ℤ) + (q : ℤ) * (s₃.2.1 : ℤ) + (l : ℤ) * (s₃.2.2 : ℤ) = n := by
    exact_mod_cast h₃
  have hint := threeVar_int_comb_eq a b c (s₁ := (s₁.1, s₁.2.1, s₁.2.2))
    (s₂ := (s₂.1, s₂.2.1, s₂.2.2)) (s₃ := (s₃.1, s₃.2.1, s₃.2.2)) hs₁ hs₂ hs₃
  have hmul : (a + b + c) * ((p : ℤ) * ((a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c)) +
      (q : ℤ) * ((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c)) +
      (l : ℤ) * ((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c))) = (a + b + c) * n := by
    linear_combination hint + (p : ℤ) * (Int.mul_ediv_cancel' hxd) +
      (q : ℤ) * (Int.mul_ediv_cancel' hyd) + (l : ℤ) * (Int.mul_ediv_cancel' hzd)
  have hdiv := mul_left_cancel₀ habc hmul
  zify; rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hz0]; exact hdiv

/-- Repaired nonnegative integer solution closure specialized to `s₁ ∈ boundarySolSet1`,
`s₂ ∈ boundarySolSet2`, and `s₃ ∈ boundarySolSet3`. -/
theorem boundarySol_int_comb_mem {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ boundarySolSet1 p q l n)
    (h₂ : s₂ ∈ boundarySolSet2 p q l n) (h₃ : s₃ ∈ boundarySolSet3 p q l n)
    (hxd : a + b + c ∣ a * s₁.1 + b * s₂.1 + c * s₃.1)
    (hyd : a + b + c ∣ a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1)
    (hzd : a + b + c ∣ a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2)
    (hx0 : 0 ≤ (a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c))
    (hy0 : 0 ≤ (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c))
    (hz0 : 0 ≤ (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)) :
    (((a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c)).toNat,
      ((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c)).toNat,
      ((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)).toNat) ∈ threeVarSolSet p q l n :=
  threeVarSolSet_int_comb_mem habc (boundarySolSet1_subset h₁) (boundarySolSet2_subset h₂)
    (boundarySolSet3_subset h₃) hxd hyd hzd hx0 hy0 hz0

/-- Repaired nonnegative integer solution closure specialized to
`s₁, s₂, s₃ ∈ boundarySolUnionSet`. -/
theorem boundarySolUnion_int_comb_mem {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c ≠ 0)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ boundarySolUnionSet p q l n)
    (h₂ : s₂ ∈ boundarySolUnionSet p q l n) (h₃ : s₃ ∈ boundarySolUnionSet p q l n)
    (hxd : a + b + c ∣ a * s₁.1 + b * s₂.1 + c * s₃.1)
    (hyd : a + b + c ∣ a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1)
    (hzd : a + b + c ∣ a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2)
    (hx0 : 0 ≤ (a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c))
    (hy0 : 0 ≤ (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c))
    (hz0 : 0 ≤ (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)) :
    (((a * s₁.1 + b * s₂.1 + c * s₃.1) / (a + b + c)).toNat,
      ((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1) / (a + b + c)).toNat,
      ((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) / (a + b + c)).toNat) ∈ threeVarSolSet p q l n :=
  threeVarSolSet_int_comb_mem habc (boundarySolUnionSet_subset_threeVarSolSet p q l n h₁)
    (boundarySolUnionSet_subset_threeVarSolSet p q l n h₂)
    (boundarySolUnionSet_subset_threeVarSolSet p q l n h₃) hxd hyd hzd hx0 hy0 hz0

/-- Unit-sum specialization `a + b + c = 1`: any nonnegative affine combination
`a * s₁ + b * s₂ + c * s₃` of solutions in `threeVarSolSet p q l n` belongs to
`threeVarSolSet p q l n`. -/
theorem threeVarSolSet_comb_mem_of_sum_eq_one {p q l n : ℕ} {a b c : ℤ} (habc : a + b + c = 1)
    {s₁ s₂ s₃ : ℕ × ℕ × ℕ} (h₁ : s₁ ∈ threeVarSolSet p q l n)
    (h₂ : s₂ ∈ threeVarSolSet p q l n) (h₃ : s₃ ∈ threeVarSolSet p q l n)
    (hx0 : 0 ≤ a * s₁.1 + b * s₂.1 + c * s₃.1)
    (hy0 : 0 ≤ a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1)
    (hz0 : 0 ≤ a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2) :
    ((a * s₁.1 + b * s₂.1 + c * s₃.1).toNat,
      (a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1).toNat,
      (a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2).toNat) ∈ threeVarSolSet p q l n := by
  have h := threeVarSolSet_int_comb_mem (habc ▸ one_ne_zero) h₁ h₂ h₃
    (habc ▸ one_dvd _) (habc ▸ one_dvd _) (habc ▸ one_dvd _)
    (by simpa [habc] using hx0) (by simpa [habc] using hy0) (by simpa [habc] using hz0)
  simpa [habc] using h

/-- Alternating-sum specialization `(a, b, c) = (1, -1, 1)`: whenever `s₁, s₂, s₃ ∈ threeVarSolSet`
and `s₂ ≤ s₁ + s₃` componentwise, `s₁ - s₂ + s₃` belongs to `threeVarSolSet p q l n`. -/
theorem threeVarSolSet_alternating_mem {p q l n : ℕ} {s₁ s₂ s₃ : ℕ × ℕ × ℕ}
    (h₁ : s₁ ∈ threeVarSolSet p q l n) (h₂ : s₂ ∈ threeVarSolSet p q l n)
    (h₃ : s₃ ∈ threeVarSolSet p q l n)
    (hx : s₂.1 ≤ s₁.1 + s₃.1) (hy : s₂.2.1 ≤ s₁.2.1 + s₃.2.1) (hz : s₂.2.2 ≤ s₁.2.2 + s₃.2.2) :
    (s₁.1 + s₃.1 - s₂.1, s₁.2.1 + s₃.2.1 - s₂.2.1, s₁.2.2 + s₃.2.2 - s₂.2.2) ∈
      threeVarSolSet p q l n := by
  have h := threeVarSolSet_comb_mem_of_sum_eq_one (a := 1) (b := -1) (c := 1) (by ring) h₁ h₂ h₃
    (by omega) (by omega) (by omega)
  have hx_eq : (1 * (s₁.1 : ℤ) + -1 * (s₂.1 : ℤ) + 1 * (s₃.1 : ℤ)).toNat = s₁.1 + s₃.1 - s₂.1 := by
    omega
  have hy_eq : (1 * (s₁.2.1 : ℤ) + -1 * (s₂.2.1 : ℤ) + 1 * (s₃.2.1 : ℤ)).toNat =
      s₁.2.1 + s₃.2.1 - s₂.2.1 := by omega
  have hz_eq : (1 * (s₁.2.2 : ℤ) + -1 * (s₂.2.2 : ℤ) + 1 * (s₃.2.2 : ℤ)).toNat =
      s₁.2.2 + s₃.2.2 - s₂.2.2 := by omega
  rwa [hx_eq, hy_eq, hz_eq] at h

/-- Non-integrality counterexample at `(p, q, l, n) = (1, 2, 3, 14)`: choosing
`s₁ = (0, 7, 0) ∈ \widehat S₁`, `s₂ = (11, 0, 1) ∈ \widehat S₂`, `s₃ = (0, 7, 0) ∈ \widehat S₃`,
and `(a, b, c) = (1, 1, 0)` yields the nonnegative rational solution `(11/2, 7/2, 1/2)` whose
first coordinate is not an integer. -/
theorem not_mem_nat_rat_comb_one_two_three_14 :
    let s₁ : ℕ × ℕ × ℕ := (0, 7, 0)
    let s₂ : ℕ × ℕ × ℕ := (11, 0, 1)
    let s₃ : ℕ × ℕ × ℕ := (0, 7, 0)
    let a : ℤ := 1
    let b : ℤ := 1
    let c : ℤ := 0
    s₁ ∈ boundarySolSet1 1 2 3 14 ∧ s₂ ∈ boundarySolSet2 1 2 3 14 ∧
      s₃ ∈ boundarySolSet3 1 2 3 14 ∧ a + b + c ≠ 0 ∧
      (((a * s₁.1 + b * s₂.1 + c * s₃.1 : ℤ) : ℚ) / (a + b + c) = 11 / 2) ∧
      (((a * s₁.2.1 + b * s₂.2.1 + c * s₃.2.1 : ℤ) : ℚ) / (a + b + c) = 7 / 2) ∧
      (((a * s₁.2.2 + b * s₂.2.2 + c * s₃.2.2 : ℤ) : ℚ) / (a + b + c) = 1 / 2) ∧
      (0 : ℚ) ≤ 11 / 2 ∧ (0 : ℚ) ≤ 7 / 2 ∧ (0 : ℚ) ≤ 1 / 2 ∧
      (1 : ℚ) * (11 / 2) + (2 : ℚ) * (7 / 2) + (3 : ℚ) * (1 / 2) = 14 ∧
      ¬ ∃ x : ℕ, (x : ℚ) = 11 / 2 := by
  refine ⟨by simp, by simp, by simp, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, hx⟩
  have hx2 : (2 * x : ℚ) = 11 := by linear_combination 2 * hx
  have hx_nat : 2 * x = 11 := by exact_mod_cast hx2
  omega

/-! ### Computational finset characterizations -/

private lemma twoVar_compute_iff {a b m x y : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a * x + b * y = m ↔
      y ∈ (Finset.range (m / b + 1)).filter (fun y ↦ a ∣ m - b * y) ∧ x = (m - b * y) / a := by
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    have hby : y * b ≤ m := by nlinarith
    have hy : y < m / b + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).mpr hby)
    have hmul : m - b * y = a * x := by omega
    exact ⟨⟨hy, ⟨x, hmul⟩⟩, (Nat.div_eq_of_eq_mul_right ha hmul).symm⟩
  · rintro ⟨⟨hy, ⟨k, hk⟩⟩, rfl⟩
    have hle : y ≤ m / b := Nat.lt_succ_iff.mp hy
    have h1 := (Nat.le_div_iff_mul_le hb).mp hle
    have hby : b * y ≤ m := by nlinarith
    rw [hk, Nat.mul_div_cancel_left k ha]; omega

/-- Explicit computational image formula for `boundarySolFinset1 p q l n` when `0 < q, l`. -/
theorem boundarySolFinset1_eq_compute {p q l : ℕ} (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    boundarySolFinset1 p q l n =
      ((Finset.range (n / l + 1)).filter (fun z ↦ q ∣ n - l * z)).image
        (fun z ↦ (0, (n - l * z) / q, z)) := by
  ext ⟨x, y, z⟩
  simp only [mem_boundarySolFinset1_iff_of_pos hq hl, twoVar_compute_iff hq hl,
    Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hx, hmem, hy⟩ ↦ ⟨z, hmem, hx.symm, hy.symm, rfl⟩,
    fun ⟨w, hmem, hx, hy, hz⟩ ↦ ⟨hx.symm, hz ▸ hmem, by subst hz; exact hy.symm⟩⟩

/-- Explicit computational image formula for `boundarySolFinset2 p q l n` when `0 < p, l`. -/
theorem boundarySolFinset2_eq_compute {p q l : ℕ} (hp : 0 < p) (hl : 0 < l) (n : ℕ) :
    boundarySolFinset2 p q l n =
      ((Finset.range (n / l + 1)).filter (fun z ↦ p ∣ n - l * z)).image
        (fun z ↦ ((n - l * z) / p, 0, z)) := by
  ext ⟨x, y, z⟩
  simp only [mem_boundarySolFinset2_iff_of_pos hp hl, twoVar_compute_iff hp hl,
    Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hy, hmem, hx⟩ ↦ ⟨z, hmem, hx.symm, hy.symm, rfl⟩,
    fun ⟨w, hmem, hx, hy, hz⟩ ↦ ⟨hy.symm, hz ▸ hmem, by subst hz; exact hx.symm⟩⟩

/-- Explicit computational image formula for `boundarySolFinset3 p q l n` when `0 < p, q`. -/
theorem boundarySolFinset3_eq_compute {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    boundarySolFinset3 p q l n =
      ((Finset.range (n / q + 1)).filter (fun y ↦ p ∣ n - q * y)).image
        (fun y ↦ ((n - q * y) / p, y, 0)) := by
  ext ⟨x, y, z⟩
  simp only [mem_boundarySolFinset3_iff_of_pos hp hq, twoVar_compute_iff hp hq,
    Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hz, hmem, hx⟩ ↦ ⟨y, hmem, hx.symm, rfl, hz.symm⟩,
    fun ⟨w, hmem, hx, hy, hz⟩ ↦ ⟨hz.symm, hy ▸ hmem, by subst hy; exact hx.symm⟩⟩

/-- Explicit computational image formula for `threeVarSliceFinset p q l n z` when `0 < p, q`. -/
theorem threeVarSliceFinset_eq_compute {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (l n z : ℕ) :
    threeVarSliceFinset p q l n z =
      if l * z ≤ n then
        ((Finset.range ((n - l * z) / q + 1)).filter (fun y ↦ p ∣ (n - l * z) - q * y)).image
          (fun y ↦ (((n - l * z) - q * y) / p, y, z))
      else ∅ := by
  split_ifs with hlz
  · ext ⟨x, y, w⟩
    simp only [mem_threeVarSliceFinset_iff_of_pos hp hq, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hsum⟩
      obtain ⟨hmem, hx⟩ := (twoVar_compute_iff hp hq).mp (show p * x + q * y = n - l * w by omega)
      exact ⟨y, hmem, hx.symm, rfl, rfl⟩
    · rintro ⟨u, hmem, hx, hy, hz⟩
      subst hy hz
      have hxy := (twoVar_compute_iff hp hq).mpr ⟨hmem, hx.symm⟩
      exact ⟨rfl, by omega⟩
  · ext s; simp only [mem_threeVarSliceFinset_iff_of_pos hp hq, Finset.notMem_empty, iff_false]
    rintro ⟨-, hsum⟩; omega

/-- Explicit computational union formula for `threeVarSolFinset p q l n` when `0 < p, q, l`. -/
theorem threeVarSolFinset_eq_compute {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) :
    threeVarSolFinset p q l n =
      (Finset.range (n / l + 1)).biUnion fun z ↦
        ((Finset.range ((n - l * z) / q + 1)).filter (fun y ↦ p ∣ (n - l * z) - q * y)).image
          (fun y ↦ (((n - l * z) - q * y) / p, y, z)) := by
  rw [threeVarSolFinset_eq_biUnion_slices hp hq hl]
  refine Finset.biUnion_congr rfl fun z hz ↦ ?_
  have h1 := (Nat.le_div_iff_mul_le hl).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz))
  have hle : l * z ≤ n := by nlinarith
  simp [threeVarSliceFinset_eq_compute hp hq l n z, hle]

end Papers.arxiv_2106_11449
