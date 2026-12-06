module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolin Hannusch, Roland S. Major, "The
   search of Type I codes", arXiv:2110.09244 (v1), https://arxiv.org/abs/2110.09244. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DivisibleCode
public import PaperLib.InformationTheory.Coding.RainsShadowBound
public import PaperLib.InformationTheory.Coding.SelfDualNeighbors
public import PaperLib.InformationTheory.Coding.SystematicStandardForm
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Binary.Generators
public import TauCeti.InformationTheory.Coding.Binary.TypeII
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# General Properties, Overlap Tables, and Subcode Chains of Binary Type I Codes

This module formalizes Section 1 (Preliminaries and Motivation), Section 2.1 (General properties),
and Section 2.3 (The $\mu$ table and doubly-even self-orthogonal subcode chains) of Carolin
Hannusch and Roland S. Major, *"The search of Type I codes"* (`arXiv:2110.09244v1`).

All declarations in this module — including the Section 1 minimum-distance recalls
`hammingMinDist_le_rainsUpperBound`, `hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode`, and
`hammingMinDist_le_rainsUpperBound_of_isTypeII` (via `Coding.hammingMinDist_le_rainsUpperBound`),
`exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual`, all results in Sections 2.1
and 2.3, and the universal disproof `not_forall_two_le_card_singlyEvenRows_of_isTypeI` — use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_09244.IsBinaryNKDCode`: predicate stating that a binary linear code `C` has
  length `n`, dimension `k`, and minimum Hamming distance `d`.
* `Papers.arxiv_2110_09244.IsSinglyEvenWord`, `Papers.arxiv_2110_09244.IsDoublyEvenWord`:
  abbreviations for `Coding.IsSinglyEvenWord` and `Coding.IsDoublyEvenWord`.
* `Papers.arxiv_2110_09244.IsTypeI`: abbreviation for `Coding.IsTypeI` (self-dual binary linear
  codes that are not doubly-even, equivalently containing a singly-even codeword).
* `Papers.arxiv_2110_09244.rainsUpperBound`,
  `Papers.arxiv_2110_09244.hammingMinDist_le_rainsUpperBound`,
  `Papers.arxiv_2110_09244.hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode`,
  `Papers.arxiv_2110_09244.hammingMinDist_le_rainsUpperBound_of_isTypeII`: Rains' shadow upper
  bound on the minimum distance of a binary self-dual code of length `n`.
* `Papers.arxiv_2110_09244.standardGeneratorMatrix`,
  `Papers.arxiv_2110_09244.IsStandardGeneratorMatrix`,
  `Papers.arxiv_2110_09244.exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual`
  (generator matrices in systematic standard form $G = (I_k \mid A)$ and permutation equivalence
  of every binary self-dual code to one generated in standard form).
* `Papers.arxiv_2110_09244.singlyEvenRows`,
  `Papers.arxiv_2110_09244.four_dvd_hammingNorm_add_iff_mod_four_eq`,
  `Papers.arxiv_2110_09244.even_card_singlyEvenRows_of_four_dvd`,
  `Papers.arxiv_2110_09244.odd_card_singlyEvenRows_of_mod_four_eq_two`: row parity counts in
  standard generator matrices of binary self-dual codes.
* `Papers.arxiv_2110_09244.one_le_card_singlyEvenRows_of_isTypeI`,
  `Papers.arxiv_2110_09244.two_le_card_singlyEvenRows_of_isTypeI`,
  `Papers.arxiv_2110_09244.not_forall_two_le_card_singlyEvenRows_of_isTypeI`,
  `Papers.arxiv_2110_09244.counterexampleCode2`,
  `Papers.arxiv_2110_09244.counterexampleCode10`: repaired bounds for Type I codes (`≥ 1`
  unconditionally and `≥ 2` when `4 ∣ n`), universal disproof of the unguarded statement under
  standard Lean axioms, and explicit counterexamples at lengths `2` and `10`.
* `Papers.arxiv_2110_09244.overlapMu`, `Papers.arxiv_2110_09244.allowedRowOverlaps`,
  `Papers.arxiv_2110_09244.allowedRowOverlaps_comm`,
  `Papers.arxiv_2110_09244.overlapMu_row_mem_allowedRowOverlaps`,
  `Papers.arxiv_2110_09244.table1_allowedRowOverlaps_56_28_12`: coordinate overlap $\mu(x, y)$,
  distance-induced overlap bounds for rows of $A$, and Table 1 for $(56, 28, 12)$.
* `Papers.arxiv_2110_09244.exists_doublyEven_selfOrthogonal_subcode_chain`:
  existence of a strict chain
  $\langle \mathbf{1}\rangle = C_1 \subset C_2 \subset \dots \subset C_{k-1} \subset C$ of
  doubly-even self-orthogonal subcodes of a Type I code of length divisible by $4$.

## Source correspondence

* Section 1 (lines 49–64): `IsBinaryNKDCode`, `IsSinglyEvenWord`,
  `IsDoublyEvenWord`, `IsTypeI`, `rainsUpperBound`, `hammingMinDist_le_rainsUpperBound`,
  `hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode`,
  `hammingMinDist_le_rainsUpperBound_of_isTypeII`, `standardGeneratorMatrix`,
  `IsStandardGeneratorMatrix`,
  `exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual`.
* Section 2.1 (Proposition 1 and Corollary 2.1, lines 67–84):
  `singlyEvenRows`, `four_dvd_hammingNorm_add_iff_mod_four_eq`,
  `even_card_singlyEvenRows_of_four_dvd`, `odd_card_singlyEvenRows_of_mod_four_eq_two`,
  `one_le_card_singlyEvenRows_of_isTypeI`, `two_le_card_singlyEvenRows_of_isTypeI`,
  `not_forall_two_le_card_singlyEvenRows_of_isTypeI`.
* Section 2.3 (Table 1 and Proposition 3, lines 124–167):
  `overlapMu`, `hammingNorm_add_bounds_of_isSelfDual`, `overlapMu_bounds_of_isSelfDual`,
  `allowedRowOverlaps`, `allowedRowOverlaps_comm`, `overlapMu_row_mem_allowedRowOverlaps`,
  `table1_allowedRowOverlaps_56_28_12`, `one_mem_doublyEvenSubcode_of_four_dvd`,
  `exists_doublyEven_selfOrthogonal_subcode_chain`.

## Formalization Notes

* Corollary 2.1 (Section 2.1, line 81) states without an explicit length divisibility hypothesis
  that a generator matrix $G$ of a Type I code in standard form has at least two singly-even rows.
  Because Proposition 1 assumes $n \equiv 0 \pmod{4}$ and the sum of the rows of
  $G = (I_k \mid A)$ is $\mathbf{1}$ of weight $n$, the number of singly-even rows of $G$ is
  congruent to $n / 2$ modulo $2$ (`odd_card_singlyEvenRows_of_mod_four_eq_two`). Thus, when
  $n \equiv 2 \pmod{4}$, a standard generator matrix can have a single singly-even row
  (`counterexampleCode2` for $(2, 1, 2)$ and `counterexampleCode10` for $(10, 5, 2)$), yielding
  the universal disproof `not_forall_two_le_card_singlyEvenRows_of_isTypeI` under standard Lean
  axioms. Carrying over $4 \mid n$ gives `two_le_card_singlyEvenRows_of_isTypeI`, while
  `one_le_card_singlyEvenRows_of_isTypeI` holds unconditionally for all lengths.
-/

public section

namespace Papers.arxiv_2110_09244

open Matrix TauCeti

/-! ### Section 1: Preliminaries and Motivation -/

section Preliminaries

/-- A binary word is singly-even if its Hamming weight is even and not divisible by `4`. -/
@[nolint defsWithUnderscore]
public abbrev IsSinglyEvenWord := @Coding.IsSinglyEvenWord

/-- A binary word is doubly-even if its Hamming weight is divisible by `4`. -/
@[nolint defsWithUnderscore]
public abbrev IsDoublyEvenWord := @Coding.IsDoublyEvenWord

/-- A binary linear code is a Type I code if it is Euclidean self-dual and not doubly-even. -/
@[nolint defsWithUnderscore]
public abbrev IsTypeI := @Coding.IsTypeI

/-- Rains' shadow upper bound on the minimum distance of a binary self-dual code of length `n`. -/
@[nolint defsWithUnderscore]
public abbrev rainsUpperBound := Coding.rainsUpperBound

variable {ι ρ : Type*} [Fintype ι]

/-- A binary linear code `C` on coordinate type `ι` is an `(n, k, d)`-code if the coordinate
length is `n`, the dimension over `𝔽₂` is `k`, and the minimum Hamming distance is `d`. -/
@[nolint defsWithUnderscore]
def IsBinaryNKDCode (C : LinearCode (ZMod 2) ι) (n k d : ℕ) : Prop :=
  Fintype.card ι = n ∧ Module.finrank (ZMod 2) C = k ∧
    (C : Set (ι → ZMod 2)).hammingMinDist = d

/-- Definitional expansion of `IsBinaryNKDCode`. -/
theorem isBinaryNKDCode_def (C : LinearCode (ZMod 2) ι) (n k d : ℕ) :
    IsBinaryNKDCode C n k d =
      (Fintype.card ι = n ∧ Module.finrank (ZMod 2) C = k ∧
        (C : Set (ι → ZMod 2)).hammingMinDist = d) := (rfl)

@[simp, grind =]
theorem isBinaryNKDCode_iff {C : LinearCode (ZMod 2) ι} {n k d : ℕ} :
    IsBinaryNKDCode C n k d ↔
      Fintype.card ι = n ∧ Module.finrank (ZMod 2) C = k ∧
        (C : Set (ι → ZMod 2)).hammingMinDist = d := Iff.rfl

/-- An `(n, k, d)`-code has ambient length `Fintype.card ι = n`. -/
theorem IsBinaryNKDCode.card_eq {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (h : IsBinaryNKDCode C n k d) : Fintype.card ι = n := h.1

/-- An `(n, k, d)`-code has dimension `Module.finrank (ZMod 2) C = k`. -/
theorem IsBinaryNKDCode.finrank_eq {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (h : IsBinaryNKDCode C n k d) : Module.finrank (ZMod 2) C = k := h.2.1

/-- An `(n, k, d)`-code has minimum Hamming distance `d`. -/
theorem IsBinaryNKDCode.hammingMinDist_eq {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (h : IsBinaryNKDCode C n k d) : (C : Set (ι → ZMod 2)).hammingMinDist = d := h.2.2

/-- Every nonzero codeword of an `(n, k, d)`-code has Hamming weight at least `d`. -/
theorem IsBinaryNKDCode.le_hammingNorm {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (h : IsBinaryNKDCode C n k d) {x : ι → ZMod 2} (hx : x ∈ C) (hx0 : x ≠ 0) :
    d ≤ hammingNorm x := by
  rw [← h.hammingMinDist_eq]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0

/-- For a self-dual binary `(n, k, d)`-code, the length and dimension satisfy `2 * k = n`. -/
theorem two_mul_eq_of_isSelfDual {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (hC : C.IsSelfDual) (h : IsBinaryNKDCode C n k d) : 2 * k = n := by
  rw [← h.finrank_eq, ← h.card_eq]; exact hC.two_mul_finrank_eq_card

/-- Projection form of `two_mul_eq_of_isSelfDual`. -/
theorem IsBinaryNKDCode.two_mul_eq_of_isSelfDual {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (h : IsBinaryNKDCode C n k d) (hC : C.IsSelfDual) : 2 * k = n :=
  Papers.arxiv_2110_09244.two_mul_eq_of_isSelfDual hC h

/-- Definitional expansion of `IsSinglyEvenWord`. -/
theorem isSinglyEvenWord_def (x : ι → ZMod 2) :
    IsSinglyEvenWord x = (Even (hammingNorm x) ∧ ¬ 4 ∣ hammingNorm x) :=
  Coding.isSinglyEvenWord_def x

/-- Characterization of `IsSinglyEvenWord` modulo `4`. -/
theorem isSinglyEvenWord_iff {x : ι → ZMod 2} :
    IsSinglyEvenWord x ↔ hammingNorm x % 4 = 2 :=
  Coding.isSinglyEvenWord_iff_mod_four_eq_two

/-- Every singly-even binary word has even Hamming weight. -/
theorem IsSinglyEvenWord.even {x : ι → ZMod 2} (h : IsSinglyEvenWord x) :
    Even (hammingNorm x) := Coding.IsSinglyEvenWord.even h

/-- A singly-even binary word is nonzero. -/
theorem IsSinglyEvenWord.ne_zero {x : ι → ZMod 2} (h : IsSinglyEvenWord x) : x ≠ 0 :=
  Coding.IsSinglyEvenWord.ne_zero h

/-- A singly-even binary word does not have weight divisible by `4`. -/
theorem IsSinglyEvenWord.not_four_dvd {x : ι → ZMod 2} (h : IsSinglyEvenWord x) :
    ¬ (4 ∣ hammingNorm x) := Coding.IsSinglyEvenWord.not_four_dvd h

/-- Definitional expansion of `IsDoublyEvenWord`. -/
theorem isDoublyEvenWord_def (x : ι → ZMod 2) :
    IsDoublyEvenWord x = (4 ∣ hammingNorm x) := Coding.isDoublyEvenWord_def x

/-- Characterization of `IsDoublyEvenWord`. -/
theorem isDoublyEvenWord_iff {x : ι → ZMod 2} :
    IsDoublyEvenWord x ↔ 4 ∣ hammingNorm x := Coding.isDoublyEvenWord_iff

/-- Every doubly-even binary word has even Hamming weight. -/
theorem IsDoublyEvenWord.even {x : ι → ZMod 2} (h : IsDoublyEvenWord x) :
    Even (hammingNorm x) := Coding.IsDoublyEvenWord.even h

/-- The zero binary word is doubly-even. -/
theorem isDoublyEvenWord_zero : IsDoublyEvenWord (0 : ι → ZMod 2) := Coding.isDoublyEvenWord_zero

/-- An even-weight binary word is singly-even if and only if it is not doubly-even. -/
theorem isSinglyEvenWord_iff_not_isDoublyEvenWord_of_even {x : ι → ZMod 2}
    (heven : Even (hammingNorm x)) : IsSinglyEvenWord x ↔ ¬ IsDoublyEvenWord x :=
  Coding.isSinglyEvenWord_iff_not_isDoublyEvenWord_of_even heven

/-- An even-weight binary word is doubly-even if and only if it is not singly-even. -/
theorem isDoublyEvenWord_iff_not_isSinglyEvenWord_of_even {x : ι → ZMod 2}
    (heven : Even (hammingNorm x)) : IsDoublyEvenWord x ↔ ¬ IsSinglyEvenWord x :=
  Coding.isDoublyEvenWord_iff_not_isSinglyEvenWord_of_even heven

/-- Definitional expansion of `IsTypeI`. -/
theorem isTypeI_def (C : LinearCode (ZMod 2) ι) :
    IsTypeI C = (C.IsSelfDual ∧ ¬ BinaryCode.IsDoublyEven C) := Coding.isTypeI_def C

/-- Characterization of `IsTypeI`. -/
theorem isTypeI_iff {C : LinearCode (ZMod 2) ι} :
    IsTypeI C ↔ C.IsSelfDual ∧ ¬ BinaryCode.IsDoublyEven C := Coding.isTypeI_iff

/-- Every Type I code is Euclidean self-dual. -/
theorem IsTypeI.isSelfDual {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) : C.IsSelfDual :=
  Coding.IsTypeI.isSelfDual hC

/-- No Type I code is doubly-even. -/
theorem IsTypeI.not_isDoublyEven {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    ¬ BinaryCode.IsDoublyEven C := Coding.IsTypeI.not_isDoublyEven hC

/-- Every Type I code is Euclidean self-orthogonal. -/
theorem IsTypeI.isSelfOrthogonal {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    C.IsSelfOrthogonal := Coding.IsTypeI.isSelfOrthogonal hC

/-- Every Type I code is an even binary code. -/
theorem IsTypeI.isEven {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    BinaryCode.IsEven C := Coding.IsTypeI.isEven hC

/-- Every Type I code contains the all-ones word `1`. -/
theorem IsTypeI.one_mem {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    (1 : ι → ZMod 2) ∈ C := Coding.IsTypeI.one_mem hC

/-- A binary linear code is Type I if and only if it is self-dual and contains a singly-even
codeword. -/
theorem isTypeI_iff_exists_isSinglyEvenWord {C : LinearCode (ZMod 2) ι} :
    IsTypeI C ↔ C.IsSelfDual ∧ ∃ c ∈ C, IsSinglyEvenWord c :=
  Coding.isTypeI_iff_exists_isSinglyEvenWord

/-- Every Type I code contains at least one singly-even codeword. -/
theorem IsTypeI.exists_isSinglyEvenWord {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    ∃ c ∈ C, IsSinglyEvenWord c := Coding.IsTypeI.exists_isSinglyEvenWord hC

/-- Every binary self-dual code is either a Type I code or a Type II code. -/
theorem isTypeI_or_isTypeII_of_isSelfDual {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    IsTypeI C ∨ BinaryCode.IsTypeII C := Coding.isTypeI_or_isTypeII_of_isSelfDual hC

/-- No binary linear code is simultaneously Type I and Type II. -/
theorem not_isTypeI_and_isTypeII (C : LinearCode (ZMod 2) ι) :
    ¬ (IsTypeI C ∧ BinaryCode.IsTypeII C) := Coding.not_isTypeI_and_isTypeII C

/-- Definitional expansion of `rainsUpperBound`. -/
theorem rainsUpperBound_def (n : ℕ) :
    rainsUpperBound n = if n % 24 = 22 then 4 * (n / 24) + 6 else 4 * (n / 24) + 4 :=
  Coding.rainsUpperBound_def n

/-- Specialization of `rainsUpperBound` when `n % 24 = 22`. -/
theorem rainsUpperBound_of_mod_eq {n : ℕ} (h : n % 24 = 22) :
    rainsUpperBound n = 4 * (n / 24) + 6 := Coding.rainsUpperBound_of_mod_eq h

/-- Specialization of `rainsUpperBound` when `n % 24 ≠ 22`. -/
theorem rainsUpperBound_of_mod_ne {n : ℕ} (h : n % 24 ≠ 22) :
    rainsUpperBound n = 4 * (n / 24) + 4 := Coding.rainsUpperBound_of_mod_ne h

/-- For length `n = 56`, Rains' bound is `12`. -/
theorem rainsUpperBound_56 : rainsUpperBound 56 = 12 := Coding.rainsUpperBound_56

/-- For length `n = 70`, Rains' bound is `14`. -/
theorem rainsUpperBound_70 : rainsUpperBound 70 = 14 := Coding.rainsUpperBound_70

/-- For length `n = 72`, Rains' bound is `16`. -/
theorem rainsUpperBound_72 : rainsUpperBound 72 = 16 := Coding.rainsUpperBound_72

/-- Rains' shadow upper bound on the minimum Hamming distance of any binary self-dual code
(via `Coding.hammingMinDist_le_rainsUpperBound`). -/
theorem hammingMinDist_le_rainsUpperBound {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ rainsUpperBound (Fintype.card ι) :=
  Coding.hammingMinDist_le_rainsUpperBound hC

/-- Rains' shadow upper bound for a binary self-dual `(n, k, d)`-code. -/
theorem hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode
    {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (hC : C.IsSelfDual) (hNKD : IsBinaryNKDCode C n k d) :
    d ≤ rainsUpperBound n := by
  rw [← hNKD.hammingMinDist_eq, ← hNKD.card_eq]
  exact hammingMinDist_le_rainsUpperBound hC

/-- Mallows–Sloane upper bound for a binary Type II code (derived from Rains' shadow bound). -/
theorem hammingMinDist_le_rainsUpperBound_of_isTypeII
    {C : LinearCode (ZMod 2) ι} (hC : BinaryCode.IsTypeII C) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ 4 * (Fintype.card ι / 24) + 4 :=
  Coding.hammingMinDist_le_rainsUpperBound_of_isTypeII hC

/-! ### Standard-form generator matrices $G = (I_k \mid A)$ -/

/-- The standard-form generator matrix $G = (I_k \mid A)$ associated to a square binary matrix
`A : Matrix ρ ρ (ZMod 2)`. -/
@[nolint defsWithUnderscore]
def standardGeneratorMatrix [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) :
    Matrix ρ (ρ ⊕ ρ) (ZMod 2) :=
  Matrix.fromCols (1 : Matrix ρ ρ (ZMod 2)) A

/-- Definitional expansion of `standardGeneratorMatrix`. -/
theorem standardGeneratorMatrix_def [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) :
    standardGeneratorMatrix A = Matrix.fromCols (1 : Matrix ρ ρ (ZMod 2)) A := (rfl)

@[simp, grind =]
theorem standardGeneratorMatrix_inl [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) (r c : ρ) :
    standardGeneratorMatrix A r (Sum.inl c) = (1 : Matrix ρ ρ (ZMod 2)) r c := (rfl)

@[simp, grind =]
theorem standardGeneratorMatrix_inr [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) (r c : ρ) :
    standardGeneratorMatrix A r (Sum.inr c) = A r c := (rfl)

@[simp]
theorem submatrix_inl_standardGeneratorMatrix [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) :
    (standardGeneratorMatrix A).submatrix id Sum.inl = 1 := (rfl)

@[simp]
theorem submatrix_inr_standardGeneratorMatrix [DecidableEq ρ] (A : Matrix ρ ρ (ZMod 2)) :
    (standardGeneratorMatrix A).submatrix id Sum.inr = A := (rfl)

/-- The rows of `standardGeneratorMatrix A` are linearly independent over `𝔽₂`. -/
theorem linearIndependent_row_standardGeneratorMatrix [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) :
    LinearIndependent (ZMod 2) (standardGeneratorMatrix A).row :=
  Matrix.linearIndependent_row_one_fromCols A

/-- The code generated by `standardGeneratorMatrix A` has dimension `Fintype.card ρ`. -/
theorem finrank_generatedBy_standardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) :
    Module.finrank (ZMod 2) (standardGeneratorMatrix A).generatedBy = Fintype.card ρ :=
  (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (standardGeneratorMatrix A))
    (linearIndependent_row_standardGeneratorMatrix A)).symm

/-- Every binary self-dual code `C` of dimension `k` is permutation equivalent to a code generated
by a standard-form generator matrix `(I_k | A)`. -/
theorem exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual
    {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    ∃ A : Matrix (Fin (Module.finrank (ZMod 2) C))
        (Fin (Module.finrank (ZMod 2) C)) (ZMod 2),
      TauCeti.IsPermutationEquivalent C (standardGeneratorMatrix A).generatedBy :=
  PaperLib.Coding.exists_isPermutationEquivalent_square_fromCols_one_of_isSelfDual hC

/-- A matrix `G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)` is a generator matrix of `C` in standard form
$G = (I_k \mid A)$ if `G` generates `C` and its left `ρ × ρ` block is the identity matrix. -/
@[nolint defsWithUnderscore]
def IsStandardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    (C : LinearCode (ZMod 2) (ρ ⊕ ρ)) (G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)) : Prop :=
  C.IsGeneratorMatrix G ∧ G.submatrix id Sum.inl = 1

/-- Definitional expansion of `IsStandardGeneratorMatrix`. -/
theorem isStandardGeneratorMatrix_def [Fintype ρ] [DecidableEq ρ]
    (C : LinearCode (ZMod 2) (ρ ⊕ ρ)) (G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)) :
    IsStandardGeneratorMatrix C G = (C.IsGeneratorMatrix G ∧ G.submatrix id Sum.inl = 1) := (rfl)

@[simp, grind =]
theorem isStandardGeneratorMatrix_iff [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)} :
    IsStandardGeneratorMatrix C G ↔ C.IsGeneratorMatrix G ∧ G.submatrix id Sum.inl = 1 := Iff.rfl

/-- A standard generator matrix for `C` is a generator matrix for `C`. -/
theorem IsStandardGeneratorMatrix.isGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hG : IsStandardGeneratorMatrix C G) : C.IsGeneratorMatrix G := hG.1

/-- The left block of a standard generator matrix is the identity matrix. -/
theorem IsStandardGeneratorMatrix.submatrix_inl [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hG : IsStandardGeneratorMatrix C G) : G.submatrix id Sum.inl = 1 := hG.2

/-- Every `standardGeneratorMatrix A` is a standard generator matrix for the code it generates. -/
theorem isStandardGeneratorMatrix_standardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) :
    IsStandardGeneratorMatrix (standardGeneratorMatrix A).generatedBy
      (standardGeneratorMatrix A) :=
  ⟨Matrix.isGeneratorMatrix_generatedBy _, rfl⟩

/-- Any standard generator matrix `G` decomposes as `standardGeneratorMatrix` applied to its right
block. -/
theorem IsStandardGeneratorMatrix.eq_standardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hG : IsStandardGeneratorMatrix C G) :
    G = standardGeneratorMatrix (G.submatrix id Sum.inr) := by
  ext r (c | c)
  · exact congrFun (congrFun hG.2 r) c
  · rfl

/-- The rows of any standard generator matrix are linearly independent. -/
theorem IsStandardGeneratorMatrix.linearIndependent_row [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hG : IsStandardGeneratorMatrix C G) :
    LinearIndependent (ZMod 2) G.row := by
  rw [hG.eq_standardGeneratorMatrix]; exact linearIndependent_row_standardGeneratorMatrix _

/-- The Hamming weight of row `r` of `standardGeneratorMatrix A` is
`1 + hammingNorm (A.row r)`. -/
@[simp]
theorem hammingNorm_row_standardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) (r : ρ) :
    hammingNorm ((standardGeneratorMatrix A).row r) = 1 + hammingNorm (A.row r) := by
  rw [← sum_val_eq_hammingNorm, ← sum_val_eq_hammingNorm, Fintype.sum_sum_type]
  congr 1
  have h1 : (∑ x : ρ, ((1 : Matrix ρ ρ (ZMod 2)) r x).val) =
      ∑ x : ρ, if r = x then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.one_apply]; split_ifs <;> rfl
  change (∑ x : ρ, ((1 : Matrix ρ ρ (ZMod 2)) r x).val) = 1
  simp [h1]

/-- The Gram matrix of `standardGeneratorMatrix A` is `1 + A * A.transpose`. -/
theorem mul_transpose_standardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) :
    standardGeneratorMatrix A * (standardGeneratorMatrix A).transpose = 1 + A * A.transpose :=
  PaperLib.Coding.mul_transpose_fromCols_one A

/-- The code generated by `standardGeneratorMatrix A` is self-orthogonal if and only if
`A * A.transpose = 1`. -/
theorem isSelfOrthogonal_generatedBy_standardGeneratorMatrix_iff [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ (ZMod 2)} :
    (standardGeneratorMatrix A).generatedBy.IsSelfOrthogonal ↔ A * A.transpose = 1 :=
  PaperLib.Coding.isSelfOrthogonal_generatedBy_fromCols_one_binary_iff

/-- The code generated by `standardGeneratorMatrix A` is self-dual if and only if
`A * A.transpose = 1`. -/
theorem isSelfDual_generatedBy_standardGeneratorMatrix_iff [Fintype ρ] [DecidableEq ρ]
    {A : Matrix ρ ρ (ZMod 2)} :
    (standardGeneratorMatrix A).generatedBy.IsSelfDual ↔ A * A.transpose = 1 :=
  PaperLib.Coding.isSelfDual_generatedBy_fromCols_one_binary_iff

/-- In any binary self-dual code `C` with standard generator matrix `G = (I_k \mid A)`, the sum of
all rows of `G` equals the all-ones word `1`. -/
theorem sum_row_eq_one_of_isStandardGeneratorMatrix [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hC : C.IsSelfDual) (hG : IsStandardGeneratorMatrix C G) :
    ∑ r, G.row r = (1 : ρ ⊕ ρ → ZMod 2) := by
  have hone : (1 : ρ ⊕ ρ → ZMod 2) ∈ G.generatedBy := by
    rw [(LinearCode.isGeneratorMatrix_def C G).mp hG.isGeneratorMatrix]
    exact BinaryCode.one_mem_of_isSelfDual hC
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hone
  have ha_eq : a = fun _ ↦ 1 := by
    ext c
    have hc := congrFun ha (Sum.inl c)
    have hleft : (a ᵥ* G) (Sum.inl c) = a c := by
      change ∑ r, a r * (G.submatrix id Sum.inl) r c = a c
      rw [hG.submatrix_inl]; simp [Matrix.one_apply]
    simpa [hleft] using hc
  rw [ha_eq] at ha; ext i
  simpa [Matrix.vecMul, dotProduct, Fintype.sum_apply] using congrFun ha i

end Preliminaries

/-! ### Section 2.1: General properties -/

section GeneralProperties

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

private lemma hammingNorm_one_eq_card : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by
  rw [← sum_val_eq_hammingNorm]; simp [show (1 : ZMod 2).val = 1 from rfl]

/-- The finite set of row indices of `G` whose rows are singly-even words (Hamming weight
congruent to `2` modulo `4`). -/
@[nolint defsWithUnderscore]
def singlyEvenRows (G : Matrix ρ ι (ZMod 2)) : Finset ρ :=
  Finset.univ.filter fun r ↦ IsSinglyEvenWord (G.row r)

/-- Definitional expansion of `singlyEvenRows`. -/
theorem singlyEvenRows_def (G : Matrix ρ ι (ZMod 2)) :
    singlyEvenRows G = Finset.univ.filter fun r ↦ IsSinglyEvenWord (G.row r) := (rfl)

@[simp, grind =]
theorem mem_singlyEvenRows {G : Matrix ρ ι (ZMod 2)} {r : ρ} :
    r ∈ singlyEvenRows G ↔ IsSinglyEvenWord (G.row r) := by simp [singlyEvenRows]

/-- Modular weight-addition equivalence for orthogonal even binary words `c₁, c₂`:
`4 ∣ hammingNorm (c₁ + c₂)` if and only if `hammingNorm c₁ % 4 = hammingNorm c₂ % 4`. -/
theorem four_dvd_hammingNorm_add_iff_mod_four_eq {c₁ c₂ : ι → ZMod 2}
    (h₁ : Even (hammingNorm c₁)) (h₂ : Even (hammingNorm c₂)) (horth : c₁ ⬝ᵥ c₂ = 0) :
    4 ∣ hammingNorm (c₁ + c₂) ↔ hammingNorm c₁ % 4 = hammingNorm c₂ % 4 := by
  have hsum := hammingNorm_add_add_two_mul_hammingNorm_mul c₁ c₂
  have hmu : Even (hammingNorm (c₁ * c₂)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, ← dotProduct_eq_hammingNorm_mul]; exact horth
  obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂; obtain ⟨m, hm⟩ := hmu; omega

/-- For an even-weight binary word `x`, `((hammingNorm x / 2 : ℕ) : ZMod 2)` is `1` if `x` is
singly-even and `0` otherwise. -/
private lemma natCast_div_two_hammingNorm_eq_ite_isSinglyEvenWord {x : ι → ZMod 2}
    (hx : Even (hammingNorm x)) :
    ((hammingNorm x / 2 : ℕ) : ZMod 2) = if IsSinglyEvenWord x then 1 else 0 := by
  obtain ⟨m, hm⟩ := hx
  have hdiv : hammingNorm x / 2 = m := by omega
  rw [hdiv]
  split_ifs with hmod
  · rw [isSinglyEvenWord_iff] at hmod
    have hodd : ¬ Even m := fun ⟨k, hk⟩ ↦ by omega
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (m : ZMod 2) with hz | hz
    · exact absurd (ZMod.natCast_eq_zero_iff_even.mp hz) hodd
    · exact hz
  · rw [isSinglyEvenWord_iff] at hmod
    exact ZMod.natCast_eq_zero_iff_even.mpr ⟨m / 2, by omega⟩

/-- In a binary self-orthogonal code `C`, the half-weight modulo `2` of a finite sum of codewords
`∑ r, g r` equals the number of singly-even summands modulo `2`. -/
theorem natCast_div_two_hammingNorm_sum_eq_card_filter_isSinglyEvenWord
    {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfOrthogonal)
    (g : ρ → ι → ZMod 2) (hg : ∀ r, g r ∈ C) :
    ((hammingNorm (∑ r, g r) / 2 : ℕ) : ZMod 2) =
      ((Finset.univ.filter fun r ↦ IsSinglyEvenWord (g r)).card : ZMod 2) := by
  let g' : ρ → C := fun r ↦ ⟨g r, hg r⟩
  have hcoe : (↑(∑ r, g' r) : ι → ZMod 2) = ∑ r, g r := Submodule.coe_sum _ g' _
  have hmap := map_sum (BinaryCode.halfWeightLinearMap C hC) g' Finset.univ
  rw [BinaryCode.halfWeightLinearMap_apply, hcoe] at hmap
  rw [hmap, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [BinaryCode.halfWeightLinearMap_apply]
  have hev := BinaryCode.isEven_iff.mp (BinaryCode.isEven_of_isSelfOrthogonal hC) (g r) (hg r)
  rw [natCast_div_two_hammingNorm_eq_ite_isSinglyEvenWord hev]
  split_ifs <;> rfl

/-- If $n \equiv 0 \pmod{4}$ and $C$ is a binary self-dual code with generator matrix $G$ in
standard form, then the number of rows in $G$ with singly-even weight is even. -/
theorem even_card_singlyEvenRows_of_four_dvd [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hC : C.IsSelfDual) (hG : IsStandardGeneratorMatrix C G)
    (hn : 4 ∣ Fintype.card (ρ ⊕ ρ)) :
    Even (singlyEvenRows G).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, singlyEvenRows_def]
  have hmem : ∀ r, G.row r ∈ C := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG.isGeneratorMatrix]
    exact G.row_mem_generatedBy
  rw [← natCast_div_two_hammingNorm_sum_eq_card_filter_isSinglyEvenWord hC.isSelfOrthogonal
    G.row hmem, sum_row_eq_one_of_isStandardGeneratorMatrix hC hG, hammingNorm_one_eq_card,
    ZMod.natCast_eq_zero_iff_even]
  obtain ⟨q, hq⟩ := hn; exact ⟨q, by omega⟩

/-- Specialization of `even_card_singlyEvenRows_of_four_dvd` to `standardGeneratorMatrix A`. -/
theorem even_card_singlyEvenRows_standardGeneratorMatrix_of_four_dvd [DecidableEq ρ]
    {A : Matrix ρ ρ (ZMod 2)}
    (hC : (standardGeneratorMatrix A).generatedBy.IsSelfDual)
    (hn : 4 ∣ Fintype.card (ρ ⊕ ρ)) :
    Even (singlyEvenRows (standardGeneratorMatrix A)).card :=
  even_card_singlyEvenRows_of_four_dvd hC (isStandardGeneratorMatrix_standardGeneratorMatrix A) hn

/-- Complementary parity when $n \equiv 2 \pmod{4}$: if $C$ is a binary self-dual code of length
$n \equiv 2 \pmod{4}$ and $G$ is a generator matrix of $C$ in standard form, then the number of
rows in $G$ with singly-even weight is odd. -/
theorem odd_card_singlyEvenRows_of_mod_four_eq_two [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hC : C.IsSelfDual) (hG : IsStandardGeneratorMatrix C G)
    (hn : Fintype.card (ρ ⊕ ρ) % 4 = 2) :
    Odd (singlyEvenRows G).card := by
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even, singlyEvenRows_def]
  have hmem : ∀ r, G.row r ∈ C := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG.isGeneratorMatrix]
    exact G.row_mem_generatedBy
  rw [← natCast_div_two_hammingNorm_sum_eq_card_filter_isSinglyEvenWord hC.isSelfOrthogonal
    G.row hmem, sum_row_eq_one_of_isStandardGeneratorMatrix hC hG, hammingNorm_one_eq_card,
    ZMod.natCast_eq_zero_iff_even]
  intro ⟨q, hq⟩; omega

/-- Any generator matrix `G` of a Type I code `C` (of any length) has at least one singly-even
row. -/
theorem one_le_card_singlyEvenRows_of_isTypeI
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hC : IsTypeI C) (hG : C.IsGeneratorMatrix G) :
    1 ≤ (singlyEvenRows G).card := by
  by_contra h0
  have hempty : singlyEvenRows G = ∅ := Finset.card_eq_zero.mp (by omega)
  apply hC.not_isDoublyEven
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [← hgen, BinaryCode.isDoublyEven_generatedBy_iff]
  refine ⟨fun r ↦ ?_, (Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero G).mp
    (hgen ▸ hC.isSelfOrthogonal)⟩
  have hr_even : Even (hammingNorm (G.row r)) :=
    BinaryCode.isEven_iff.mp hC.isEven _ (hgen ▸ G.row_mem_generatedBy r)
  have hr_not : ¬ IsSinglyEvenWord (G.row r) := by
    simpa [hempty] using (mem_singlyEvenRows (G := G) (r := r)).not
  exact isDoublyEvenWord_iff.mp
    ((isDoublyEvenWord_iff_not_isSinglyEvenWord_of_even hr_even).mpr hr_not)

/-- If $G$ is a generator matrix of a Type I code $C$ in standard form and $4 \mid n$, then $G$
has at least two singly-even rows. -/
theorem two_le_card_singlyEvenRows_of_isTypeI [DecidableEq ρ]
    {C : LinearCode (ZMod 2) (ρ ⊕ ρ)} {G : Matrix ρ (ρ ⊕ ρ) (ZMod 2)}
    (hC : IsTypeI C) (hG : IsStandardGeneratorMatrix C G)
    (hn : 4 ∣ Fintype.card (ρ ⊕ ρ)) :
    2 ≤ (singlyEvenRows G).card := by
  have h1 := one_le_card_singlyEvenRows_of_isTypeI hC hG.isGeneratorMatrix
  obtain ⟨m, hm⟩ := even_card_singlyEvenRows_of_four_dvd hC.isSelfDual hG hn
  omega

/-! ### Counterexamples when $4 \nmid n$ -/

/-- Helper lemma: any self-orthogonal binary code containing a codeword of Hamming weight `2` has
minimum Hamming distance `2`. -/
private lemma hammingMinDist_eq_two_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) {c : ι → ZMod 2} (hc : c ∈ C) (hcw : hammingNorm c = 2) :
    (C : Set (ι → ZMod 2)).hammingMinDist = 2 := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [hammingNorm_zero] at hcw; contradiction
  have hadd : C.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hCbot : C = ⊥ := Submodule.toAddSubgroup_injective (by simpa using hbot)
    exact hc0 ((Submodule.mem_bot (ZMod 2)).mp (hCbot ▸ hc))
  apply le_antisymm
  · exact le_trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0) hcw.le
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
    intro x hx hx0
    have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    obtain ⟨m, hm⟩ := BinaryCode.isEven_iff.mp (BinaryCode.isEven_of_isSelfOrthogonal hC) x hx
    omega

/-- The $1 \times 1$ matrix $A_2 = (1)$ defining the $(2, 1, 2)$ Type I repetition code in
standard form $G_2 = (1 \mid 1)$. -/
@[nolint defsWithUnderscore]
def counterexampleMatrixA2 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1

/-- The $(2, 1, 2)$ binary Type I code generated by $G_2 = (I_1 \mid A_2)$. -/
@[nolint defsWithUnderscore]
def counterexampleCode2 : LinearCode (ZMod 2) (Fin 1 ⊕ Fin 1) :=
  (standardGeneratorMatrix counterexampleMatrixA2).generatedBy

/-- `standardGeneratorMatrix counterexampleMatrixA2` is a standard generator matrix for
`counterexampleCode2`. -/
theorem isStandardGeneratorMatrix_counterexampleCode2 :
    IsStandardGeneratorMatrix counterexampleCode2
      (standardGeneratorMatrix counterexampleMatrixA2) :=
  isStandardGeneratorMatrix_standardGeneratorMatrix counterexampleMatrixA2

/-- `counterexampleCode2` is self-dual. -/
theorem isSelfDual_counterexampleCode2 : counterexampleCode2.IsSelfDual := by
  rw [counterexampleCode2, isSelfDual_generatedBy_standardGeneratorMatrix_iff]; decide

/-- The unique row of `standardGeneratorMatrix counterexampleMatrixA2` has singly-even weight `2`,
so `counterexampleMatrixA2` has exactly `1` singly-even row. -/
@[simp]
theorem card_singlyEvenRows_counterexampleMatrixA2 :
    (singlyEvenRows (standardGeneratorMatrix counterexampleMatrixA2)).card = 1 := by decide

/-- `counterexampleCode2` is a Type I code. -/
theorem isTypeI_counterexampleCode2 : IsTypeI counterexampleCode2 := by
  rw [isTypeI_iff_exists_isSinglyEvenWord]
  exact ⟨isSelfDual_counterexampleCode2, (standardGeneratorMatrix counterexampleMatrixA2).row 0,
    Matrix.row_mem_generatedBy _ 0, by decide⟩

/-- `counterexampleCode2` is a binary $(2, 1, 2)$-code. -/
theorem isBinaryNKDCode_counterexampleCode2 :
    IsBinaryNKDCode counterexampleCode2 2 1 2 :=
  ⟨by decide, finrank_generatedBy_standardGeneratorMatrix counterexampleMatrixA2,
    hammingMinDist_eq_two_of_isSelfOrthogonal isTypeI_counterexampleCode2.isSelfOrthogonal
      (Matrix.row_mem_generatedBy (standardGeneratorMatrix counterexampleMatrixA2) 0) (by decide)⟩

/-- Counterexample at $n = 2$ when $4 \nmid n$: `counterexampleCode2` is a Type I $(2, 1, 2)$-code
with standard generator matrix having fewer than `2` singly-even rows. -/
theorem not_two_le_card_singlyEvenRows_counterexampleMatrixA2 :
    ¬ (2 ≤ (singlyEvenRows (standardGeneratorMatrix counterexampleMatrixA2)).card) := by
  rw [card_singlyEvenRows_counterexampleMatrixA2]; decide

/-- The $5 \times 5$ right block $A_{10}$ for the multi-row Type I $(10, 5, 2)$-code
$C_2 \oplus E_8$ in standard form $G_{10} = (I_5 \mid A_{10})$: row `0` has weight `2`
(singly-even) and rows `1..4` have weight `4` (doubly-even). -/
@[nolint defsWithUnderscore]
def counterexampleMatrixA10 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 0, 0, 0;
     0, 0, 1, 1, 1;
     0, 1, 0, 1, 1;
     0, 1, 1, 0, 1;
     0, 1, 1, 1, 0]

/-- The $(10, 5, 2)$ binary Type I code generated by $G_{10} = (I_5 \mid A_{10})$. -/
@[nolint defsWithUnderscore]
def counterexampleCode10 : LinearCode (ZMod 2) (Fin 5 ⊕ Fin 5) :=
  (standardGeneratorMatrix counterexampleMatrixA10).generatedBy

/-- `standardGeneratorMatrix counterexampleMatrixA10` is a standard generator matrix for
`counterexampleCode10`. -/
theorem isStandardGeneratorMatrix_counterexampleCode10 :
    IsStandardGeneratorMatrix counterexampleCode10
      (standardGeneratorMatrix counterexampleMatrixA10) :=
  isStandardGeneratorMatrix_standardGeneratorMatrix counterexampleMatrixA10

/-- `counterexampleCode10` is self-dual. -/
theorem isSelfDual_counterexampleCode10 : counterexampleCode10.IsSelfDual := by
  rw [counterexampleCode10, isSelfDual_generatedBy_standardGeneratorMatrix_iff]; decide

/-- `standardGeneratorMatrix counterexampleMatrixA10` has exactly `1` singly-even row (row `0` has
weight `2` and rows `1..4` have weight `4`). -/
@[simp]
theorem card_singlyEvenRows_counterexampleMatrixA10 :
    (singlyEvenRows (standardGeneratorMatrix counterexampleMatrixA10)).card = 1 := by decide

/-- `counterexampleCode10` is a Type I code. -/
theorem isTypeI_counterexampleCode10 : IsTypeI counterexampleCode10 := by
  rw [isTypeI_iff_exists_isSinglyEvenWord]
  exact ⟨isSelfDual_counterexampleCode10, (standardGeneratorMatrix counterexampleMatrixA10).row 0,
    Matrix.row_mem_generatedBy _ 0, by decide⟩

/-- `counterexampleCode10` is a binary $(10, 5, 2)$-code. -/
theorem isBinaryNKDCode_counterexampleCode10 :
    IsBinaryNKDCode counterexampleCode10 10 5 2 :=
  ⟨by decide, finrank_generatedBy_standardGeneratorMatrix counterexampleMatrixA10,
    hammingMinDist_eq_two_of_isSelfOrthogonal isTypeI_counterexampleCode10.isSelfOrthogonal
      (Matrix.row_mem_generatedBy (standardGeneratorMatrix counterexampleMatrixA10) 0)
      (by decide)⟩

/-- Non-degenerate multi-row counterexample at $n = 10$ when $4 \nmid n$: `counterexampleCode10`
is a Type I $(10, 5, 2)$-code with standard generator matrix having fewer than `2` singly-even
rows. -/
theorem not_two_le_card_singlyEvenRows_counterexampleMatrixA10 :
    ¬ (2 ≤ (singlyEvenRows (standardGeneratorMatrix counterexampleMatrixA10)).card) := by
  rw [card_singlyEvenRows_counterexampleMatrixA10]; decide

/-- Universal disproof of the unguarded two-singly-even-rows claim when `4 ∣ n` is omitted:
there exist `k`, a Type I code `C` of length `2 * k`, and a standard generator matrix `G` of `C`
having fewer than `2` singly-even rows. -/
theorem not_forall_two_le_card_singlyEvenRows_of_isTypeI :
    ¬ ∀ (k : ℕ) (C : LinearCode (ZMod 2) (Fin k ⊕ Fin k))
        (G : Matrix (Fin k) (Fin k ⊕ Fin k) (ZMod 2)),
        IsTypeI C → IsStandardGeneratorMatrix C G →
          2 ≤ (singlyEvenRows G).card :=
  fun h ↦ not_two_le_card_singlyEvenRows_counterexampleMatrixA10
    (h 5 counterexampleCode10 (standardGeneratorMatrix counterexampleMatrixA10)
      isTypeI_counterexampleCode10 isStandardGeneratorMatrix_counterexampleCode10)

end GeneralProperties

/-! ### Section 2.3: The $\mu$ table and doubly-even self-orthogonal subcode chains -/

section MuTableAndChain

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

private instance (n : ℕ) : Decidable (Even n) :=
  decidable_of_iff (n % 2 = 0) Nat.even_iff.symm

/-- The coordinate overlap $\mu(x, y)$ of two binary words `x` and `y`: the number of coordinates
that are nonzero (`1`) in both `x` and `y`. -/
@[nolint defsWithUnderscore]
def overlapMu (x y : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card

/-- Definitional expansion of `overlapMu`. -/
theorem overlapMu_def (x y : ι → ZMod 2) :
    overlapMu x y = (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card := (rfl)

example : overlapMu (![1, 1, 0, 0] : Fin 4 → ZMod 2) ![1, 0, 1, 0] = 1 := by decide

/-- The overlap $\mu(x, y)$ equals the Hamming weight of the coordinatewise product `x * y`. -/
@[simp, grind =]
theorem overlapMu_eq_hammingNorm_mul (x y : ι → ZMod 2) :
    overlapMu x y = hammingNorm (x * y) := by
  rw [overlapMu_def, hammingNorm]; congr 1; ext i; simp

/-- Coordinate overlap $\mu(x, y)$ is symmetric. -/
theorem overlapMu_comm (x y : ι → ZMod 2) : overlapMu x y = overlapMu y x := by
  rw [overlapMu_eq_hammingNorm_mul, overlapMu_eq_hammingNorm_mul, mul_comm]

/-- Coordinate overlap $\mu(x, y)$ is at most `hammingNorm x`. -/
theorem overlapMu_le_left (x y : ι → ZMod 2) : overlapMu x y ≤ hammingNorm x := by
  rw [overlapMu_def, hammingNorm]
  exact Finset.card_le_card (fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)

/-- Coordinate overlap $\mu(x, y)$ is at most `hammingNorm y`. -/
theorem overlapMu_le_right (x y : ι → ZMod 2) : overlapMu x y ≤ hammingNorm y := by
  rw [overlapMu_comm]; exact overlapMu_le_left y x

/-- Inclusion-exclusion upper bound on weights: `w(x) + w(y) ≤ n + μ(x, y)`. -/
theorem hammingNorm_add_hammingNorm_le_card_add_overlapMu (x y : ι → ZMod 2) :
    hammingNorm x + hammingNorm y ≤ Fintype.card ι + overlapMu x y := by
  rw [overlapMu_eq_hammingNorm_mul, ← sum_val_eq_hammingNorm, ← sum_val_eq_hammingNorm,
    ← sum_val_eq_hammingNorm, ← Finset.sum_add_distrib]
  have hcard : Fintype.card ι + ∑ i : ι, ((x * y) i).val =
      ∑ i : ι, (1 + ((x * y) i).val) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [hcard]
  exact Finset.sum_le_sum fun i _ ↦
    (by decide : ∀ a b : ZMod 2, a.val + b.val ≤ 1 + (a * b).val) (x i) (y i)

/-- The weight-addition identity $w(x + y) + 2\mu(x, y) = w(x) + w(y)$. -/
theorem hammingNorm_add_add_two_mul_overlapMu (x y : ι → ZMod 2) :
    hammingNorm (x + y) + 2 * overlapMu x y = hammingNorm x + hammingNorm y :=
  hammingNorm_add_add_two_mul_card_support_inter x y

/-- The binary dot product equals $\mu(x, y)$ modulo `2`. -/
theorem dotProduct_eq_overlapMu (x y : ι → ZMod 2) :
    x ⬝ᵥ y = (overlapMu x y : ZMod 2) :=
  dotProduct_eq_card_support_inter x y

/-- In a binary self-orthogonal code `C`, the coordinate overlap $\mu(x, y)$ of any two codewords
`x, y ∈ C` is even. -/
theorem even_overlapMu_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) {x y : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) :
    Even (overlapMu x y) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← dotProduct_eq_overlapMu]
  exact Submodule.isSelfOrthogonal_iff.mp hC x hx y hy

/-- In a binary self-dual `(n, k, d)`-code `C`, any two codewords `x, y ∈ C` with `x ≠ y` and
`x + y ≠ 1` satisfy `d ≤ w(x + y) ≤ n - d`. -/
theorem hammingNorm_add_bounds_of_isSelfDual {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (hC : C.IsSelfDual) (hNKD : IsBinaryNKDCode C n k d)
    {x y : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hxy1 : x + y ≠ 1) :
    d ≤ hammingNorm (x + y) ∧ hammingNorm (x + y) ≤ n - d := by
  have hsum_mem : x + y ∈ C := C.add_mem hx hy
  have hsum_ne : x + y ≠ 0 := fun h0 ↦ hxy <| funext fun i ↦
    ((by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) (x i) (y i)).mp (congrFun h0 i)
  have hlow : d ≤ hammingNorm (x + y) := hNKD.le_hammingNorm hsum_mem hsum_ne
  have hcomp_mem : x + y + 1 ∈ C := C.add_mem hsum_mem (BinaryCode.one_mem_of_isSelfDual hC)
  have hcomp_ne : x + y + 1 ≠ 0 := fun h0 ↦ hxy1 <| funext fun i ↦
    ((by decide : ∀ a : ZMod 2, a + 1 = 0 ↔ a = 1) ((x + y) i)).mp (congrFun h0 i)
  have hcomp_low : d ≤ hammingNorm (x + y + 1) := hNKD.le_hammingNorm hcomp_mem hcomp_ne
  have hcomp_wt := Coding.hammingNorm_add_one_add_hammingNorm (x + y)
  rw [hNKD.card_eq] at hcomp_wt
  exact ⟨hlow, by omega⟩

/-- Distance-induced bounds on the overlap $\mu(x, y)$ of two codewords `x, y ∈ C` (`x ≠ y`,
`x + y ≠ 1`) in a binary self-dual `(n, k, d)`-code `C`:
$2\mu(x, y) + d \le w(x) + w(y)$ and $w(x) + w(y) + d \le n + 2\mu(x, y)$. -/
theorem overlapMu_bounds_of_isSelfDual {C : LinearCode (ZMod 2) ι} {n k d : ℕ}
    (hC : C.IsSelfDual) (hNKD : IsBinaryNKDCode C n k d)
    {x y : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hxy1 : x + y ≠ 1) :
    2 * overlapMu x y + d ≤ hammingNorm x + hammingNorm y ∧
      hammingNorm x + hammingNorm y + d ≤ n + 2 * overlapMu x y := by
  obtain ⟨hlow, hhigh⟩ := hammingNorm_add_bounds_of_isSelfDual hC hNKD hx hy hxy hxy1
  have hwt := hammingNorm_add_add_two_mul_overlapMu x y
  have hle_n : hammingNorm (x + y) ≤ n := hNKD.card_eq ▸ hammingNorm_le_card_fintype
  omega

/-- For distinct rows `i ≠ j` of `standardGeneratorMatrix A`, the coordinate overlap of the full
rows equals the coordinate overlap of the right-block rows `A.row i` and `A.row j`. -/
theorem overlapMu_row_standardGeneratorMatrix_of_ne [DecidableEq ρ]
    (A : Matrix ρ ρ (ZMod 2)) {i j : ρ} (hij : i ≠ j) :
    overlapMu ((standardGeneratorMatrix A).row i) ((standardGeneratorMatrix A).row j) =
      overlapMu (A.row i) (A.row j) := by
  rw [overlapMu_eq_hammingNorm_mul, overlapMu_eq_hammingNorm_mul, ← sum_val_eq_hammingNorm,
    ← sum_val_eq_hammingNorm, Fintype.sum_sum_type]
  have hinl : ∑ x : ρ,
      (((standardGeneratorMatrix A).row i * (standardGeneratorMatrix A).row j) (Sum.inl x)).val =
        0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [Pi.mul_apply, Matrix.row_apply, standardGeneratorMatrix_inl, Matrix.one_apply]
    by_cases hix : i = x
    · subst hix; simp [hij.symm]
    · simp [hix]
  rw [hinl, zero_add]; rfl

/-- The finite set of admissible overlap values $\mu(r_1, r_2)$ for two distinct rows $r_1, r_2$
of $A$ with weights $w_1 = w(r_1)$ and $w_2 = w(r_2)$ in a standard generator matrix
$G = (I_k \mid A)$ of a binary self-dual $(n, k, d)$-code:
$\mu$ is even (by orthogonality of distinct rows of $G$), $0 \le \mu \le \min(w_1, w_2)$,
$w_1 + w_2 - \mu \le k$, and $d \le (w_1 + 1) + (w_2 + 1) - 2\mu \le n - d$. -/
@[nolint defsWithUnderscore]
def allowedRowOverlaps (n k d w₁ w₂ : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun μ ↦
    Even μ ∧ μ ≤ w₁ ∧ μ ≤ w₂ ∧ w₁ + w₂ ≤ k + μ ∧
      2 * μ + d ≤ w₁ + w₂ + 2 ∧ w₁ + w₂ + 2 + d ≤ n + 2 * μ

/-- Definitional expansion of `allowedRowOverlaps`. -/
theorem allowedRowOverlaps_def (n k d w₁ w₂ : ℕ) :
    allowedRowOverlaps n k d w₁ w₂ =
      (Finset.range (k + 1)).filter fun μ ↦
        Even μ ∧ μ ≤ w₁ ∧ μ ≤ w₂ ∧ w₁ + w₂ ≤ k + μ ∧
          2 * μ + d ≤ w₁ + w₂ + 2 ∧ w₁ + w₂ + 2 + d ≤ n + 2 * μ := (rfl)

@[simp, grind =]
theorem mem_allowedRowOverlaps {n k d w₁ w₂ μ : ℕ} :
    μ ∈ allowedRowOverlaps n k d w₁ w₂ ↔
      μ < k + 1 ∧ Even μ ∧ μ ≤ w₁ ∧ μ ≤ w₂ ∧ w₁ + w₂ ≤ k + μ ∧
        2 * μ + d ≤ w₁ + w₂ + 2 ∧ w₁ + w₂ + 2 + d ≤ n + 2 * μ := by
  simp [allowedRowOverlaps]

/-- Admissible row-overlap sets are symmetric in the two row weights `w₁` and `w₂`. -/
theorem allowedRowOverlaps_comm {n k d w₁ w₂ : ℕ} :
    allowedRowOverlaps n k d w₁ w₂ = allowedRowOverlaps n k d w₂ w₁ := by
  ext μ
  simp only [mem_allowedRowOverlaps]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;>
    exact ⟨h1, h2, h4, h3, by omega, by omega, by omega⟩

/-- If $G = (I_k \mid A)$ generates a binary self-dual $(n, k, d)$-code with $k \ge 3$, then for
any two distinct rows $i \ne j$ of $A$, their overlap $\mu(A_i, A_j)$ belongs to
`allowedRowOverlaps n k d (hammingNorm (A.row i)) (hammingNorm (A.row j))`. -/
theorem overlapMu_row_mem_allowedRowOverlaps [DecidableEq ρ]
    {A : Matrix ρ ρ (ZMod 2)} {n k d : ℕ}
    (hC : (standardGeneratorMatrix A).generatedBy.IsSelfDual)
    (hNKD : IsBinaryNKDCode (standardGeneratorMatrix A).generatedBy n k d)
    (hk3 : 3 ≤ k) {i j : ρ} (hij : i ≠ j) :
    overlapMu (A.row i) (A.row j) ∈
      allowedRowOverlaps n k d (hammingNorm (A.row i)) (hammingNorm (A.row j)) := by
  have hk_eq : Fintype.card ρ = k := by
    rw [← finrank_generatedBy_standardGeneratorMatrix A, hNKD.finrank_eq]
  let G := standardGeneratorMatrix A
  have hGi : G.row i ∈ G.generatedBy := G.row_mem_generatedBy i
  have hGj : G.row j ∈ G.generatedBy := G.row_mem_generatedBy j
  have hne : G.row i ≠ G.row j := fun h ↦ by
    have hi := congrFun h (Sum.inl i); simp [G, hij.symm] at hi
  have hsum_ne_one : G.row i + G.row j ≠ 1 := fun h1 ↦ by
    have hcard : 3 ≤ (Finset.univ : Finset ρ).card := by rw [Finset.card_univ, hk_eq]; exact hk3
    have hsub : ({i, j} : Finset ρ).card ≤ 2 := Finset.card_le_two
    obtain ⟨m, _, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : ({i, j} : Finset ρ).card < (Finset.univ : Finset ρ).card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
    have hmi : i ≠ m := Ne.symm hm_not.1
    have hmj : j ≠ m := Ne.symm hm_not.2
    have hm_eq := congrFun h1 (Sum.inl m)
    simp [G, hmi, hmj] at hm_eq
  have hmu_eq : overlapMu (G.row i) (G.row j) = overlapMu (A.row i) (A.row j) :=
    overlapMu_row_standardGeneratorMatrix_of_ne A hij
  have heven : Even (overlapMu (A.row i) (A.row j)) :=
    hmu_eq ▸ even_overlapMu_of_isSelfOrthogonal hC.isSelfOrthogonal hGi hGj
  have hle1 : overlapMu (A.row i) (A.row j) ≤ hammingNorm (A.row i) := overlapMu_le_left _ _
  have hle2 : overlapMu (A.row i) (A.row j) ≤ hammingNorm (A.row j) := overlapMu_le_right _ _
  have hwi_le : hammingNorm (A.row i) ≤ k := hk_eq ▸ hammingNorm_le_card_fintype
  have hie : hammingNorm (A.row i) + hammingNorm (A.row j) ≤
      k + overlapMu (A.row i) (A.row j) :=
    hk_eq ▸ hammingNorm_add_hammingNorm_le_card_add_overlapMu (A.row i) (A.row j)
  obtain ⟨hdist1, hdist2⟩ := overlapMu_bounds_of_isSelfDual hC hNKD hGi hGj hne hsum_ne_one
  rw [hmu_eq, hammingNorm_row_standardGeneratorMatrix,
    hammingNorm_row_standardGeneratorMatrix] at hdist1 hdist2
  rw [mem_allowedRowOverlaps]
  exact ⟨by omega, heven, hle1, hle2, hie, by omega, by omega⟩

/-- Verification of the $\mu$-table for $(n, k, d) = (56, 28, 12)$: the sets of possible overlap
values $\mu(r_1, r_2)$ for rows $r_1, r_2$ of $A$ with odd weights
$w_1, w_2 \in \{11, 13, \dots, 27\}$ in a standard generator matrix $G = (I_{28} \mid A)$ of a
binary self-dual $(56, 28, 12)$-code. -/
theorem table1_allowedRowOverlaps_56_28_12 :
    allowedRowOverlaps 56 28 12 27 27 = ∅ ∧ allowedRowOverlaps 56 28 12 27 25 = ∅ ∧
    allowedRowOverlaps 56 28 12 27 23 = ∅ ∧ allowedRowOverlaps 56 28 12 27 21 = ∅ ∧
    allowedRowOverlaps 56 28 12 27 19 = {18} ∧ allowedRowOverlaps 56 28 12 27 17 = {16} ∧
    allowedRowOverlaps 56 28 12 27 15 = {14} ∧ allowedRowOverlaps 56 28 12 27 13 = {12} ∧
    allowedRowOverlaps 56 28 12 27 11 = {10} ∧ allowedRowOverlaps 56 28 12 25 25 = ∅ ∧
    allowedRowOverlaps 56 28 12 25 23 = ∅ ∧ allowedRowOverlaps 56 28 12 25 21 = {18} ∧
    allowedRowOverlaps 56 28 12 25 19 = {16} ∧ allowedRowOverlaps 56 28 12 25 17 = {14, 16} ∧
    allowedRowOverlaps 56 28 12 25 15 = {12, 14} ∧ allowedRowOverlaps 56 28 12 25 13 = {10, 12} ∧
    allowedRowOverlaps 56 28 12 25 11 = {8, 10} ∧ allowedRowOverlaps 56 28 12 23 23 = {18} ∧
    allowedRowOverlaps 56 28 12 23 21 = {16} ∧ allowedRowOverlaps 56 28 12 23 19 = {14, 16} ∧
    allowedRowOverlaps 56 28 12 23 17 = {12, 14} ∧
    allowedRowOverlaps 56 28 12 23 15 = {10, 12, 14} ∧
    allowedRowOverlaps 56 28 12 23 13 = {8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 23 11 = {6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 21 21 = {14, 16} ∧ allowedRowOverlaps 56 28 12 21 19 = {12, 14} ∧
    allowedRowOverlaps 56 28 12 21 17 = {10, 12, 14} ∧
    allowedRowOverlaps 56 28 12 21 15 = {8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 21 13 = {6, 8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 21 11 = {4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 19 19 = {10, 12, 14} ∧
    allowedRowOverlaps 56 28 12 19 17 = {8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 19 15 = {6, 8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 19 13 = {4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 19 11 = {2, 4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 17 17 = {6, 8, 10, 12} ∧
    allowedRowOverlaps 56 28 12 17 15 = {4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 17 13 = {2, 4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 17 11 = {0, 2, 4, 6, 8} ∧
    allowedRowOverlaps 56 28 12 15 15 = {2, 4, 6, 8, 10} ∧
    allowedRowOverlaps 56 28 12 15 13 = {0, 2, 4, 6, 8} ∧
    allowedRowOverlaps 56 28 12 15 11 = {0, 2, 4, 6, 8} ∧
    allowedRowOverlaps 56 28 12 13 13 = {0, 2, 4, 6, 8} ∧
    allowedRowOverlaps 56 28 12 13 11 = {0, 2, 4, 6} ∧
    allowedRowOverlaps 56 28 12 11 11 = {0, 2, 4, 6} := by
  repeat' apply And.intro (by decide)
  decide

/-! ### Proposition 3: Chain of doubly-even self-orthogonal subcodes -/

/-- When $4 \mid n$, the all-ones word `1` belongs to the maximal doubly-even subcode of any
binary self-dual code `C`. -/
theorem one_mem_doublyEvenSubcode_of_four_dvd {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hn : 4 ∣ Fintype.card ι) :
    (1 : ι → ZMod 2) ∈ BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal :=
  Coding.one_mem_doublyEvenSubcode_of_four_dvd hC hn

/-- For any Type I code `C`, its maximal doubly-even subcode
`BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal` has codimension `1` in `C`. -/
theorem finrank_doublyEvenSubcode_add_one_of_isTypeI {C : LinearCode (ZMod 2) ι}
    (hC : IsTypeI C) :
    Module.finrank (ZMod 2) (BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal) + 1 =
      Module.finrank (ZMod 2) C :=
  Coding.finrank_doublyEvenSubcode_add_one_of_isTypeI hC

/-- For any Type I code `C`, its maximal doubly-even subcode is strictly contained in `C`. -/
theorem doublyEvenSubcode_lt_of_isTypeI {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal < C :=
  Coding.doublyEvenSubcode_lt_of_isTypeI hC

/-- A Type I code of length divisible by `4` has length at least `4`. -/
theorem four_le_card_of_isTypeI_of_four_dvd {C : LinearCode (ZMod 2) ι}
    (hC : IsTypeI C) (hn : 4 ∣ Fintype.card ι) : 4 ≤ Fintype.card ι :=
  Coding.four_le_card_of_isTypeI_of_four_dvd hC hn

/-- A Type I code of length divisible by `4` has dimension `k ≥ 2`. -/
theorem two_le_finrank_of_isTypeI_of_four_dvd {C : LinearCode (ZMod 2) ι}
    (hC : IsTypeI C) (hn : 4 ∣ Fintype.card ι) : 2 ≤ Module.finrank (ZMod 2) C :=
  Coding.two_le_finrank_of_isTypeI_of_four_dvd hC hn

/-- Step operator extending a proper subcode `E < D` by one dimension inside `D`. -/
private noncomputable def extendSubcodeStep (D E : LinearCode (ZMod 2) ι) :
    LinearCode (ZMod 2) ι := by
  classical
  exact if h : ∃ x ∈ D, x ∉ E then E ⊔ Submodule.span (ZMod 2) {Classical.choose h} else D

private lemma extendSubcodeStep_spec {D E : LinearCode (ZMod 2) ι}
    (hED : E ≤ D) (hdim : Module.finrank (ZMod 2) E < Module.finrank (ZMod 2) D) :
    E < extendSubcodeStep D E ∧ extendSubcodeStep D E ≤ D ∧
      Module.finrank (ZMod 2) (extendSubcodeStep D E) = Module.finrank (ZMod 2) E + 1 := by
  classical
  have hex : ∃ x ∈ D, x ∉ E := by
    by_contra hnot; push Not at hnot
    have := Submodule.finrank_mono (fun x hx ↦ hnot x hx : D ≤ E); omega
  have hdite : extendSubcodeStep D E = E ⊔ Submodule.span (ZMod 2) {Classical.choose hex} := by
    unfold extendSubcodeStep; split_ifs; rfl
  rw [hdite]; set x := Classical.choose hex
  have hxD : x ∈ D := (Classical.choose_spec hex).1
  have hxE : x ∉ E := (Classical.choose_spec hex).2
  have hx0 : x ≠ 0 := fun h0 ↦ hxE (h0 ▸ E.zero_mem)
  have hsup_le : E ⊔ Submodule.span (ZMod 2) {x} ≤ D :=
    sup_le hED (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxD))
  have hlt : E < E ⊔ Submodule.span (ZMod 2) {x} :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      hxE (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
  have hinf : E ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hzE, hzx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzx
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl
    · simp
    · rw [one_smul] at hzE; exact absurd hzE hxE
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span (ZMod 2) {x})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hfin
  exact ⟨hlt, hsup_le, hfin⟩

/-- Recursive construction of a chain of subcodes inside `D` starting at `chain 1 = L`. -/
private noncomputable def subcodeChainAux (D L : LinearCode (ZMod 2) ι) :
    ℕ → LinearCode (ZMod 2) ι
  | 0 => ⊥
  | 1 => L
  | i + 2 => extendSubcodeStep D (subcodeChainAux D L (i + 1))

private lemma subcodeChainAux_le_and_finrank {D L : LinearCode (ZMod 2) ι}
    (hLD : L ≤ D) (hLdim : Module.finrank (ZMod 2) L = 1) :
    ∀ i, 1 ≤ i → i ≤ Module.finrank (ZMod 2) D →
      subcodeChainAux D L i ≤ D ∧ Module.finrank (ZMod 2) (subcodeChainAux D L i) = i := by
  intro i hi1 hile; obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  induction m with
  | zero => exact ⟨hLD, hLdim⟩
  | succ m ih =>
    obtain ⟨hm_le, hm_dim⟩ := ih (by omega) (by omega)
    obtain ⟨_, hstep_le, hstep_dim⟩ := extendSubcodeStep_spec hm_le (by omega)
    exact ⟨hstep_le, by rw [subcodeChainAux, hstep_dim, hm_dim]⟩

/-- For any binary Type I code $C$ of length divisible by $4$ and dimension
$k = \dim_{\mathbb{F}_2} C$, there exists a strict chain of subcodes
$$\langle \mathbf{1}\rangle = C_1 \subset C_2 \subset \dots \subset C_{k-1} \subset C$$
such that for every $1 \le i \le k - 1$, $C_i$ has dimension $i$ and is doubly-even and
self-orthogonal, with $C_{k-1}$ equal to the maximal doubly-even subcode of $C$. -/
theorem exists_doublyEven_selfOrthogonal_subcode_chain {C : LinearCode (ZMod 2) ι}
    (hC : IsTypeI C) (hn : 4 ∣ Fintype.card ι) :
    let k := Module.finrank (ZMod 2) C
    ∃ chain : ℕ → LinearCode (ZMod 2) ι,
      chain 1 = Submodule.span (ZMod 2) {(1 : ι → ZMod 2)} ∧
      chain (k - 1) = BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal ∧
      chain (k - 1) < C ∧
      (∀ i, 1 ≤ i → i < k - 1 → chain i < chain (i + 1)) ∧
      (∀ i, 1 ≤ i → i ≤ k - 1 →
        Module.finrank (ZMod 2) (chain i) = i ∧
          BinaryCode.IsDoublyEven (chain i) ∧ (chain i).IsSelfOrthogonal) := by
  intro k
  let D := BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal
  let L : LinearCode (ZMod 2) ι := Submodule.span (ZMod 2) {(1 : ι → ZMod 2)}
  have hk2 : 2 ≤ k := two_le_finrank_of_isTypeI_of_four_dvd hC hn
  have hD_dim : Module.finrank (ZMod 2) D = k - 1 := by
    have hcodim := finrank_doublyEvenSubcode_add_one_of_isTypeI hC
    change Module.finrank (ZMod 2) D + 1 = k at hcodim; omega
  have hone_ne : (1 : ι → ZMod 2) ≠ 0 := by
    have h4 := four_le_card_of_isTypeI_of_four_dvd hC hn
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    intro h0; have h10 : (1 : ZMod 2) = 0 := congrFun h0 i₀; revert h10; decide
  have hLD : L ≤ D := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (one_mem_doublyEvenSubcode_of_four_dvd hC.isSelfDual hn))
  have hLdim : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hone_ne
  have htop := subcodeChainAux_le_and_finrank hLD hLdim (k - 1) (by omega) (by omega)
  have htop_eq : subcodeChainAux D L (k - 1) = D :=
    Submodule.eq_of_le_of_finrank_eq htop.1 (htop.2.trans hD_dim.symm)
  refine ⟨subcodeChainAux D L, rfl, htop_eq,
    by rw [htop_eq]; exact doublyEvenSubcode_lt_of_isTypeI hC,
    fun i hi1 hilt ↦ ?_, fun i hi1 hile ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    obtain ⟨hle, hdim⟩ := subcodeChainAux_le_and_finrank hLD hLdim (m + 1) (by omega) (by omega)
    exact (extendSubcodeStep_spec hle (by omega)).1
  · obtain ⟨hle, hdim⟩ := subcodeChainAux_le_and_finrank hLD hLdim i hi1 (by omega)
    have hde := (BinaryCode.isDoublyEven_doublyEvenSubcode C hC.isSelfOrthogonal).mono hle
    exact ⟨hdim, hde, hde.isSelfOrthogonal⟩

end MuTableAndChain

end Papers.arxiv_2110_09244
