module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06952.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Conway Number Summation and Autocorrelation Structure Lemmas

This module proves the prefix/suffix word-splitting lemmas, the bijection relating counts of
words with prescribed autocorrelation modulo $2^m$ to counts of word pairs with prescribed
Conway number, and the forward-propagation structure theorems for autocorrelations congruent to
$1 \pmod{2^m}$ of lengths $2m$, $2m+1$, and $2m+2$, together with explicit counterexamples for
two literal source misstatements.

## Main declarations

- `hasPrefix`, `hasSuffix`, `splitLeft`, `splitRight`, `joinWords`, `joinHalves`, `insertMid`,
  `wordSplitEquiv`: prefix/suffix predicates and word splitting/joining API.
- `conwayNumber_mod_two_pow`, `autocorrelation_mod_two_pow`,
  `autocorrelation_joinHalves_mod_pow`, `autocorrelation_insertMid_mod_pow`: modular tail formula
  for Conway numbers and autocorrelations.
- `lem_autocorr_sum_empty`, `lem_autocorr_sum_prefix_suffix`, `lem_autocorr_sum_counterexample`:
  bijective correspondence between autocorrelation residues modulo $2^m$ and pair Conway numbers,
  plus a counterexample to the swapped pair order in the nonempty prefix/suffix case.
- `conwayMatch_autocorr_iterate`, `autocorrelation_eq_sum_sub`, `lem_correctAutocorrelation_i`,
  `lem_correctAutocorrelation_i_counterexample`, `lem_correctAutocorrelation_ii`,
  `lem_correctAutocorrelation_iii`: forward propagation of autocorrelation matches and
  classification of autocorrelations congruent to $1 \pmod{2^m}$ for lengths $2m$, $2m+1$, $2m+2$.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- `` (lines 766-814): `lem_autocorr_sum_empty`,
  `lem_autocorr_sum_prefix_suffix`, and `lem_autocorr_sum_counterexample`.
- `` (lines 819-884): `conwayMatch_autocorr_iterate`,
  `lem_correctAutocorrelation_i`, `lem_correctAutocorrelation_i_counterexample`,
  `lem_correctAutocorrelation_ii`, and `lem_correctAutocorrelation_iii`.

## Formalization Notes

- In `` (`penney-ante-final.tex:769-780`), the statement writes
  $C(A_1, A_2)$ while the proof (`penney-ante-final.tex:799-810`) uses $C(A_2, A_1)$; for
  nonempty $X, Y$, `lem_autocorr_sum_counterexample` exhibits $m = 2, X = Y = H, k = 1$ with
  counts $1 \ne 3$.
- In `` part (i) (`penney-ante-final.tex:829`), the decimal
  formula states $2^{2m} + 1$ rather than the $(2m)$-bit string $2^{2m-1} + 1$; repaired in
  `lem_correctAutocorrelation_i` with witness `lem_correctAutocorrelation_i_counterexample`.
-/

public section

open Finset

namespace Papers.arxiv_2107_06952

section PrefixSuffix

/-- Predicate that `X : Fin p → Bool` is a prefix of `A : Fin n → Bool` (for `p ≤ n`). -/
def hasPrefix {p n : ℕ} (hp : p ≤ n) (X : Fin p → Bool) (A : Fin n → Bool) : Prop :=
  ∀ j : Fin p, A ⟨j.1, by omega⟩ = X j

/-- Definitional expansion of `hasPrefix`. -/
lemma hasPrefix_def {p n : ℕ} (hp : p ≤ n) (X : Fin p → Bool) (A : Fin n → Bool) :
    hasPrefix hp X A = ∀ j : Fin p, A ⟨j.1, by omega⟩ = X j := by rfl

/-- Characterization of `hasPrefix`. -/
@[simp, grind =]
lemma hasPrefix_iff {p n : ℕ} (hp : p ≤ n) (X : Fin p → Bool) (A : Fin n → Bool) :
    hasPrefix hp X A ↔ ∀ j : Fin p, A ⟨j.1, by omega⟩ = X j := by rfl

/-- Decidability of `hasPrefix`. -/
instance instDecidableHasPrefix {p n : ℕ} (hp : p ≤ n) (X : Fin p → Bool) (A : Fin n → Bool) :
    Decidable (hasPrefix hp X A) := by
  rw [hasPrefix_def]
  exact inferInstanceAs (Decidable (∀ j : Fin p, A ⟨j.1, by omega⟩ = X j))

/-- Every word has the empty prefix. -/
lemma hasPrefix_zero {n : ℕ} (h0 : 0 ≤ n) (X : Fin 0 → Bool) (A : Fin n → Bool) :
    hasPrefix h0 X A := by
  rw [hasPrefix_iff]
  exact fun j ↦ Fin.elim0 j

/-- Predicate that `Y : Fin q → Bool` is a suffix of `A : Fin n → Bool` (for `q ≤ n`). -/
def hasSuffix {q n : ℕ} (hq : q ≤ n) (Y : Fin q → Bool) (A : Fin n → Bool) : Prop :=
  ∀ j : Fin q, A ⟨n - q + j.1, by omega⟩ = Y j

/-- Definitional expansion of `hasSuffix`. -/
lemma hasSuffix_def {q n : ℕ} (hq : q ≤ n) (Y : Fin q → Bool) (A : Fin n → Bool) :
    hasSuffix hq Y A = ∀ j : Fin q, A ⟨n - q + j.1, by omega⟩ = Y j := by rfl

/-- Characterization of `hasSuffix`. -/
@[simp, grind =]
lemma hasSuffix_iff {q n : ℕ} (hq : q ≤ n) (Y : Fin q → Bool) (A : Fin n → Bool) :
    hasSuffix hq Y A ↔ ∀ j : Fin q, A ⟨n - q + j.1, by omega⟩ = Y j := by rfl

/-- Decidability of `hasSuffix`. -/
instance instDecidableHasSuffix {q n : ℕ} (hq : q ≤ n) (Y : Fin q → Bool) (A : Fin n → Bool) :
    Decidable (hasSuffix hq Y A) := by
  rw [hasSuffix_def]
  exact inferInstanceAs (Decidable (∀ j : Fin q, A ⟨n - q + j.1, by omega⟩ = Y j))

/-- Every word has the empty suffix. -/
lemma hasSuffix_zero {n : ℕ} (h0 : 0 ≤ n) (Y : Fin 0 → Bool) (A : Fin n → Bool) :
    hasSuffix h0 Y A := by
  rw [hasSuffix_iff]
  exact fun j ↦ Fin.elim0 j

/-- The length-`m` prefix of a word `A : Fin n → Bool` (for `m ≤ n`). -/
def splitLeft {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ A ⟨j.1, by omega⟩

/-- Definitional expansion of `splitLeft`. -/
lemma splitLeft_def {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) :
    splitLeft hm A = fun j : Fin m ↦ A ⟨j.1, by omega⟩ := by rfl

/-- Pointwise evaluation of `splitLeft`. -/
@[simp]
lemma splitLeft_apply {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) (j : Fin m) :
    splitLeft hm A j = A ⟨j.1, by omega⟩ := by rfl

/-- The length-`m` suffix of a word `A : Fin n → Bool` (for `m ≤ n`). -/
def splitRight {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ A ⟨n - m + j.1, by omega⟩

/-- Definitional expansion of `splitRight`. -/
lemma splitRight_def {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) :
    splitRight hm A = fun j : Fin m ↦ A ⟨n - m + j.1, by omega⟩ := by rfl

/-- Pointwise evaluation of `splitRight`. -/
@[simp]
lemma splitRight_apply {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) (j : Fin m) :
    splitRight hm A j = A ⟨n - m + j.1, by omega⟩ := by rfl

/-- `hasPrefix hp X A` holds if and only if `splitLeft hp A = X`. -/
lemma hasPrefix_iff_splitLeft {p n : ℕ} (hp : p ≤ n) (X : Fin p → Bool) (A : Fin n → Bool) :
    hasPrefix hp X A ↔ splitLeft hp A = X := by
  simp only [hasPrefix_iff, funext_iff, splitLeft_apply]

/-- `hasSuffix hq Y A` holds if and only if `splitRight hq A = Y`. -/
lemma hasSuffix_iff_splitRight {q n : ℕ} (hq : q ≤ n) (Y : Fin q → Bool) (A : Fin n → Bool) :
    hasSuffix hq Y A ↔ splitRight hq A = Y := by
  simp only [hasSuffix_iff, funext_iff, splitRight_apply]

/-- Prefix matching reduces to prefix matching on any prefix of length `m ≥ p`. -/
lemma hasPrefix_splitLeft_iff {p m n : ℕ} (hp : p ≤ m) (hm : m ≤ n)
    (X : Fin p → Bool) (A : Fin n → Bool) :
    hasPrefix (hp.trans hm) X A ↔ hasPrefix hp X (splitLeft hm A) := by
  simp [hasPrefix_iff, splitLeft_apply]

/-- Suffix matching reduces to suffix matching on any suffix of length `m ≥ q`. -/
lemma hasSuffix_splitRight_iff {q m n : ℕ} (hq : q ≤ m) (hm : m ≤ n)
    (Y : Fin q → Bool) (A : Fin n → Bool) :
    hasSuffix (hq.trans hm) Y A ↔ hasSuffix hq Y (splitRight hm A) := by
  simp only [hasSuffix_iff, splitRight_apply]
  refine forall_congr' fun j ↦ ?_
  have heq : (⟨n - q + j.1, by omega⟩ : Fin n) = ⟨n - m + (m - q + j.1), by omega⟩ := by
    ext; dsimp; omega
  rw [heq]

/-- Concatenation of two binary words `A₁ : Fin m₁ → Bool` and `A₂ : Fin m₂ → Bool`. -/
def joinWords {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) : Fin (m₁ + m₂) → Bool :=
  Fin.append A₁ A₂

/-- Definitional expansion of `joinWords`. -/
lemma joinWords_def {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) :
    joinWords A₁ A₂ = Fin.append A₁ A₂ := by rfl

/-- Evaluation of `joinWords` on the left block. -/
@[simp]
lemma joinWords_castAdd {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) (i : Fin m₁) :
    joinWords A₁ A₂ (Fin.castAdd m₂ i) = A₁ i := by rw [joinWords_def, Fin.append_left]

/-- Evaluation of `joinWords` on the right block. -/
@[simp]
lemma joinWords_natAdd {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) (j : Fin m₂) :
    joinWords A₁ A₂ (Fin.natAdd m₁ j) = A₂ j := by rw [joinWords_def, Fin.append_right]

/-- Evaluation of `joinWords` at an index `< m₁`. -/
lemma joinWords_apply_lt {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool)
    {i : Fin (m₁ + m₂)} (hi : i.1 < m₁) :
    joinWords A₁ A₂ i = A₁ ⟨i.1, hi⟩ := by
  have heq : i = Fin.castAdd m₂ ⟨i.1, hi⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  rw [joinWords_castAdd]

/-- Evaluation of `joinWords` at an index `≥ m₁`. -/
lemma joinWords_apply_ge {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool)
    {i : Fin (m₁ + m₂)} (hi : m₁ ≤ i.1) :
    joinWords A₁ A₂ i = A₂ ⟨i.1 - m₁, by omega⟩ := by
  have heq : i = Fin.natAdd m₁ ⟨i.1 - m₁, by omega⟩ := Fin.ext (by dsimp; omega)
  conv_lhs => rw [heq]
  rw [joinWords_natAdd]

/-- Taking the length-`p` left prefix of `joinWords A₁ A₂` for `p ≤ m₁`. -/
lemma splitLeft_joinWords_le {p m₁ m₂ : ℕ} (hp : p ≤ m₁) (A₁ : Fin m₁ → Bool)
    (A₂ : Fin m₂ → Bool) :
    splitLeft (by omega : p ≤ m₁ + m₂) (joinWords A₁ A₂) = splitLeft hp A₁ := by
  ext j; rw [splitLeft_apply, splitLeft_apply, joinWords_apply_lt A₁ A₂ (by dsimp; omega)]

/-- Taking the length-`m₁` left prefix of `joinWords A₁ A₂`. -/
@[simp]
lemma splitLeft_joinWords {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) :
    splitLeft (by omega : m₁ ≤ m₁ + m₂) (joinWords A₁ A₂) = A₁ := by
  ext j; rw [splitLeft_apply, joinWords_apply_lt A₁ A₂ j.2]

/-- Taking the length-`q` right suffix of `joinWords A₁ A₂` for `q ≤ m₂`. -/
lemma splitRight_joinWords_le {q m₁ m₂ : ℕ} (hq : q ≤ m₂) (A₁ : Fin m₁ → Bool)
    (A₂ : Fin m₂ → Bool) :
    splitRight (by omega : q ≤ m₁ + m₂) (joinWords A₁ A₂) = splitRight hq A₂ := by
  ext j; rw [splitRight_apply, splitRight_apply, joinWords_apply_ge A₁ A₂ (by dsimp; omega)]
  exact congrArg A₂ (Fin.ext (by dsimp; omega))

/-- Taking the length-`m₂` right suffix of `joinWords A₁ A₂`. -/
@[simp]
lemma splitRight_joinWords {m₁ m₂ : ℕ} (A₁ : Fin m₁ → Bool) (A₂ : Fin m₂ → Bool) :
    splitRight (by omega : m₂ ≤ m₁ + m₂) (joinWords A₁ A₂) = A₂ := by
  ext j; rw [splitRight_apply, joinWords_apply_ge A₁ A₂ (by dsimp; omega)]
  exact congrArg A₂ (Fin.ext (by dsimp; omega))

/-- Concatenation of two equal-length words `A₁ A₂ : Fin m → Bool` into `Fin (2 * m) → Bool`. -/
def joinHalves {m : ℕ} (A₁ A₂ : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ joinWords A₁ A₂ (i.cast (by omega))

/-- Definitional expansion of `joinHalves`. -/
lemma joinHalves_def {m : ℕ} (A₁ A₂ : Fin m → Bool) :
    joinHalves A₁ A₂ = fun i : Fin (2 * m) ↦ joinWords A₁ A₂ (i.cast (by omega)) := by rfl

/-- Evaluation of `joinHalves` on the left half. -/
lemma joinHalves_apply_lt {m : ℕ} (A₁ A₂ : Fin m → Bool) {i : Fin (2 * m)} (hi : i.1 < m) :
    joinHalves A₁ A₂ i = A₁ ⟨i.1, hi⟩ := by
  rw [joinHalves_def]; exact joinWords_apply_lt A₁ A₂ hi

/-- Evaluation of `joinHalves` on the right half. -/
lemma joinHalves_apply_ge {m : ℕ} (A₁ A₂ : Fin m → Bool) {i : Fin (2 * m)} (hi : m ≤ i.1) :
    joinHalves A₁ A₂ i = A₂ ⟨i.1 - m, by omega⟩ := by
  rw [joinHalves_def]; exact joinWords_apply_ge A₁ A₂ hi

/-- The left half of `joinHalves A₁ A₂` is `A₁`. -/
@[simp]
lemma splitLeft_joinHalves {m : ℕ} (A₁ A₂ : Fin m → Bool) :
    splitLeft (by omega : m ≤ 2 * m) (joinHalves A₁ A₂) = A₁ := by
  ext j; rw [splitLeft_apply, joinHalves_apply_lt A₁ A₂ j.2]

/-- The right half of `joinHalves A₁ A₂` is `A₂`. -/
@[simp]
lemma splitRight_joinHalves {m : ℕ} (A₁ A₂ : Fin m → Bool) :
    splitRight (by omega : m ≤ 2 * m) (joinHalves A₁ A₂) = A₂ := by
  ext j; rw [splitRight_apply, joinHalves_apply_ge A₁ A₂ (by dsimp; omega)]
  exact congrArg A₂ (Fin.ext (by dsimp; omega))

/-- Reconstructing `A : Fin (2 * m) → Bool` from its left and right halves. -/
@[simp]
lemma joinHalves_splitLeft_splitRight {m : ℕ} (A : Fin (2 * m) → Bool) :
    joinHalves (splitLeft (by omega : m ≤ 2 * m) A)
      (splitRight (by omega : m ≤ 2 * m) A) = A := by
  ext i
  by_cases hi : i.1 < m
  · rw [joinHalves_apply_lt _ _ hi, splitLeft_apply]
  · rw [joinHalves_apply_ge _ _ (Nat.le_of_not_lt hi), splitRight_apply]
    exact congrArg A (Fin.ext (by dsimp; omega))

/-- Prefix matching on `joinHalves A₁ A₂` reduces to prefix matching on `A₁`. -/
lemma hasPrefix_joinHalves_iff {p m : ℕ} (hp : p ≤ m) (X : Fin p → Bool)
    (A₁ A₂ : Fin m → Bool) :
    hasPrefix (by omega : p ≤ 2 * m) X (joinHalves A₁ A₂) ↔ hasPrefix hp X A₁ := by
  have h1 := hasPrefix_splitLeft_iff hp (by omega : m ≤ 2 * m) X (joinHalves A₁ A₂)
  rw [splitLeft_joinHalves] at h1
  exact h1

/-- Suffix matching on `joinHalves A₁ A₂` reduces to suffix matching on `A₂`. -/
lemma hasSuffix_joinHalves_iff {q m : ℕ} (hq : q ≤ m) (Y : Fin q → Bool)
    (A₁ A₂ : Fin m → Bool) :
    hasSuffix (by omega : q ≤ 2 * m) Y (joinHalves A₁ A₂) ↔ hasSuffix hq Y A₂ := by
  have h1 := hasSuffix_splitRight_iff hq (by omega : m ≤ 2 * m) Y (joinHalves A₁ A₂)
  rw [splitRight_joinHalves] at h1
  exact h1

/-- Equivalence splitting `Fin (2 * m) → Bool` into left and right length-`m` halves. -/
def wordSplitEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun A := (splitLeft (by omega) A, splitRight (by omega) A)
  invFun P := joinHalves P.1 P.2
  left_inv := joinHalves_splitLeft_splitRight
  right_inv P := by
    dsimp only
    exact Prod.ext (splitLeft_joinHalves P.1 P.2) (splitRight_joinHalves P.1 P.2)

/-- Forward evaluation of `wordSplitEquiv`. -/
@[simp]
lemma wordSplitEquiv_apply (m : ℕ) (A : Fin (2 * m) → Bool) :
    wordSplitEquiv m A = (splitLeft (by omega) A, splitRight (by omega) A) := by rfl

/-- Inverse evaluation of `wordSplitEquiv`. -/
@[simp]
lemma wordSplitEquiv_symm_apply (m : ℕ) (P : (Fin m → Bool) × (Fin m → Bool)) :
    (wordSplitEquiv m).symm P = joinHalves P.1 P.2 := by rfl

/-- Concatenation `A₁ M A₂` inserting `M : Fin k → Bool` between `A₁ A₂ : Fin m → Bool`. -/
def insertMid {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool) (A₂ : Fin m → Bool) :
    Fin (2 * m + k) → Bool :=
  fun i ↦ joinWords A₁ (joinWords M A₂) (i.cast (by omega))

/-- Definitional expansion of `insertMid`. -/
lemma insertMid_def {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool) (A₂ : Fin m → Bool) :
    insertMid A₁ M A₂ =
      fun i : Fin (2 * m + k) ↦ joinWords A₁ (joinWords M A₂) (i.cast (by omega)) := by rfl

/-- Pointwise evaluation of `insertMid`. -/
@[simp]
lemma insertMid_apply {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool) (A₂ : Fin m → Bool)
    (i : Fin (2 * m + k)) :
    insertMid A₁ M A₂ i = joinWords A₁ (joinWords M A₂) ⟨i.1, by omega⟩ := by
  rw [insertMid_def]
  rfl

/-- The length-`m` left prefix of `insertMid A₁ M A₂` is `A₁`. -/
@[simp]
lemma splitLeft_insertMid {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool)
    (A₂ : Fin m → Bool) :
    splitLeft (by omega : m ≤ 2 * m + k) (insertMid A₁ M A₂) = A₁ := by
  ext j
  rw [splitLeft_apply, insertMid_apply]
  exact joinWords_apply_lt A₁ (joinWords M A₂) j.2

/-- The length-`m` right suffix of `insertMid A₁ M A₂` is `A₂`. -/
@[simp]
lemma splitRight_insertMid {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool)
    (A₂ : Fin m → Bool) :
    splitRight (by omega : m ≤ 2 * m + k) (insertMid A₁ M A₂) = A₂ := by
  ext j
  rw [splitRight_apply, insertMid_apply,
    joinWords_apply_ge A₁ (joinWords M A₂) (by dsimp; omega),
    joinWords_apply_ge M A₂ (by dsimp; omega)]
  exact congrArg A₂ (Fin.ext (by dsimp; omega))

/-- The length-`(m + 1)` left prefix of `insertMid A₁ M A₂` for `k = 1` is `joinWords A₁ M`. -/
lemma splitLeft_insertMid_one {m : ℕ} (A₁ : Fin m → Bool) (M : Fin 1 → Bool)
    (A₂ : Fin m → Bool) :
    splitLeft (by omega : m + 1 ≤ 2 * m + 1) (insertMid A₁ M A₂) = joinWords A₁ M := by
  ext j
  rw [splitLeft_apply, insertMid_apply]
  by_cases hj : j.1 < m
  · rw [joinWords_apply_lt A₁ (joinWords M A₂) (by dsimp; omega), joinWords_apply_lt A₁ M hj]
  · have hge : m ≤ j.1 := Nat.le_of_not_lt hj
    rw [joinWords_apply_ge A₁ (joinWords M A₂) (by dsimp; omega),
      joinWords_apply_lt M A₂ (by dsimp; omega), joinWords_apply_ge A₁ M hge]

/-- The length-`(m + 1)` right suffix of `insertMid A₁ M A₂` for `k = 1` is `joinWords M A₂`
reindexed to `Fin (m + 1)`. -/
lemma splitRight_insertMid_one {m : ℕ} (A₁ : Fin m → Bool) (M : Fin 1 → Bool)
    (A₂ : Fin m → Bool) :
    splitRight (by omega : m + 1 ≤ 2 * m + 1) (insertMid A₁ M A₂) =
      fun j ↦ joinWords M A₂ (j.cast (by omega)) := by
  ext j
  rw [splitRight_apply, insertMid_apply,
    joinWords_apply_ge A₁ (joinWords M A₂) (by dsimp; omega)]
  exact congrArg (joinWords M A₂) (Fin.ext (by dsimp; omega))

/-- The length-`(m + 1)` left prefix of `insertMid A₁ M A₂` for `k = 2`. -/
lemma splitLeft_insertMid_two {m : ℕ} (A₁ : Fin m → Bool) (M : Fin 2 → Bool)
    (A₂ : Fin m → Bool) :
    splitLeft (by omega : m + 1 ≤ 2 * m + 2) (insertMid A₁ M A₂) =
      joinWords A₁ (fun _ : Fin 1 ↦ M ⟨0, by omega⟩) := by
  ext j
  rw [splitLeft_apply, insertMid_apply]
  by_cases hj : j.1 < m
  · rw [joinWords_apply_lt A₁ (joinWords M A₂) (by dsimp; omega),
      joinWords_apply_lt A₁ (fun _ : Fin 1 ↦ M ⟨0, by omega⟩) hj]
  · have hge : m ≤ j.1 := Nat.le_of_not_lt hj
    rw [joinWords_apply_ge A₁ (joinWords M A₂) (by dsimp; omega),
      joinWords_apply_lt M A₂ (by dsimp; omega),
      joinWords_apply_ge A₁ (fun _ : Fin 1 ↦ M ⟨0, by omega⟩) hge]
    exact congrArg M (Fin.ext (by dsimp; omega))

/-- The length-`(m + 1)` right suffix of `insertMid A₁ M A₂` for `k = 2`. -/
lemma splitRight_insertMid_two {m : ℕ} (A₁ : Fin m → Bool) (M : Fin 2 → Bool)
    (A₂ : Fin m → Bool) :
    splitRight (by omega : m + 1 ≤ 2 * m + 2) (insertMid A₁ M A₂) =
      fun j ↦ joinWords (fun _ : Fin 1 ↦ M ⟨1, by omega⟩) A₂ (j.cast (by omega)) := by
  ext j
  rw [splitRight_apply, insertMid_apply,
    joinWords_apply_ge A₁ (joinWords M A₂) (by dsimp; omega)]
  by_cases hj : j.1 < 1
  · rw [joinWords_apply_lt M A₂ (by dsimp; omega),
      joinWords_apply_lt (fun _ : Fin 1 ↦ M ⟨1, by omega⟩) A₂ (by dsimp; exact hj)]
    exact congrArg M (Fin.ext (by dsimp; omega))
  · rw [joinWords_apply_ge M A₂ (by dsimp; omega),
      joinWords_apply_ge (fun _ : Fin 1 ↦ M ⟨1, by omega⟩) A₂ (by dsimp; omega)]
    exact congrArg A₂ (Fin.ext (by dsimp; omega))

end PrefixSuffix

section AutocorrelationSum

/-- Tail Conway-match bits at shifts `n - m + s` depend only on the `m`-bit suffix of `A` and
the `m`-bit prefix of `B`. -/
lemma conwayMatch_tail_iff {m n : ℕ} (hm : m ≤ n) (A B : Fin n → Bool) (s : Fin m) :
    conwayMatch A B ⟨n - m + s.1, by omega⟩ ↔
      conwayMatch (splitRight hm A) (splitLeft hm B) s := by
  rw [conwayMatch_iff, conwayMatch_iff]
  have heq : n - (n - m + s.1) = m - s.1 := by omega
  constructor
  · intro h j
    have hj := h ⟨j.1, by dsimp; omega⟩
    rw [splitRight_apply, splitLeft_apply]
    exact (congrArg A (Fin.ext (by dsimp; omega))).symm.trans hj
  · intro h j
    have hj := h ⟨j.1, by dsimp; omega⟩
    rw [splitRight_apply, splitLeft_apply] at hj
    exact (congrArg A (Fin.ext (by dsimp; omega))).trans hj

/-- For `1 ≤ m ≤ n`, `conwayMatch A B ⟨n - m, _⟩` holds iff the length-`m` suffix of `A` equals
the length-`m` prefix of `B`. -/
lemma conwayMatch_tail_zero_iff {m n : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) (A B : Fin n → Bool) :
    conwayMatch A B ⟨n - m, by omega⟩ ↔ splitRight hm A = splitLeft hm B := by
  have h := conwayMatch_tail_iff hm A B ⟨0, hm1⟩
  have hidx : (⟨n - m + 0, by omega⟩ : Fin n) = ⟨n - m, by omega⟩ := Fin.ext (by dsimp)
  rw [hidx] at h
  exact h.trans (conwayMatch_zero_iff hm1 _ _)

private lemma conwayNumber_split_eq {m n : ℕ} (hm : m ≤ n) (A B : Fin n → Bool) :
    ∃ q, conwayNumber A B = 2 ^ m * q + conwayNumber (splitRight hm A) (splitLeft hm B) := by
  rw [conwayNumber_def, conwayNumber_def]
  have hcomp :
      ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1) =
        (∑ i : Fin (n - m),
          conwayDelta A B ⟨i.1, by omega⟩ * 2 ^ (n - 1 - i.1)) +
        (∑ s : Fin m,
          conwayDelta A B ⟨n - m + s.1, by omega⟩ * 2 ^ (m - 1 - s.1)) := by
    rw [← Equiv.sum_comp (finCongr (by omega : n - m + m = n)), Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : finCongr (by omega : n - m + m = n) (Fin.natAdd (n - m) s) =
        ⟨n - m + s.1, by omega⟩ := Fin.ext rfl
    have hexp : n - 1 - (n - m + s.1) = m - 1 - s.1 := by omega
    rw [hs, hexp]
  have hdvd : 2 ^ m ∣ ∑ i : Fin (n - m),
      conwayDelta A B ⟨i.1, by omega⟩ * 2 ^ (n - 1 - i.1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  have htail :
      (∑ s : Fin m, conwayDelta A B ⟨n - m + s.1, by omega⟩ * 2 ^ (m - 1 - s.1)) =
        ∑ s : Fin m, conwayDelta (splitRight hm A) (splitLeft hm B) s * 2 ^ (m - 1 - s.1) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [conwayDelta_def, conwayMatch_tail_iff hm A B s]
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_⟩
  rw [hcomp, hq, htail]

/-- The last `m` bits of `conwayNumber A B` equal
`conwayNumber (splitRight hm A) (splitLeft hm B)`. -/
lemma conwayNumber_mod_two_pow {m n : ℕ} (hm : m ≤ n) (A B : Fin n → Bool) :
    conwayNumber A B % 2 ^ m = conwayNumber (splitRight hm A) (splitLeft hm B) := by
  obtain ⟨q, hq⟩ := conwayNumber_split_eq hm A B
  rw [hq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (conwayNumber_lt_two_pow _ _)

/-- The last `m` bits of `autocorrelation A` equal
`conwayNumber (splitRight hm A) (splitLeft hm A)`. -/
lemma autocorrelation_mod_two_pow {m n : ℕ} (hm : m ≤ n) (A : Fin n → Bool) :
    autocorrelation A % 2 ^ m = conwayNumber (splitRight hm A) (splitLeft hm A) := by
  rw [autocorrelation_def]
  exact conwayNumber_mod_two_pow hm A A

/-- The autocorrelation of `joinHalves A₁ A₂` modulo `2 ^ m` equals `conwayNumber A₂ A₁`. -/
lemma autocorrelation_joinHalves_mod_pow {m : ℕ} (A₁ A₂ : Fin m → Bool) :
    autocorrelation (joinHalves A₁ A₂) % 2 ^ m = conwayNumber A₂ A₁ := by
  rw [autocorrelation_mod_two_pow (by omega : m ≤ 2 * m),
    splitRight_joinHalves, splitLeft_joinHalves]

/-- The autocorrelation of `insertMid A₁ M A₂` modulo `2 ^ m` equals `conwayNumber A₂ A₁`. -/
lemma autocorrelation_insertMid_mod_pow {m k : ℕ} (A₁ : Fin m → Bool) (M : Fin k → Bool)
    (A₂ : Fin m → Bool) :
    autocorrelation (insertMid A₁ M A₂) % 2 ^ m = conwayNumber A₂ A₁ := by
  rw [autocorrelation_mod_two_pow (by omega : m ≤ 2 * m + k),
    splitRight_insertMid, splitLeft_insertMid]

/-- Bijection between length-`2m` words with prefix `X`, suffix `Y`, and autocorrelation
congruent to `k` modulo `2^m` and pairs `(A₁, A₂)` of length-`m` words with `A₁` having prefix
`X`, `A₂` having suffix `Y`, and `conwayNumber A₂ A₁ = k`. -/
theorem lem_autocorr_sum_prefix_suffix {m p q : ℕ} (hm : 1 ≤ m) (hp : p < m) (hq : q < m)
    (X : Fin p → Bool) (Y : Fin q → Bool) {k : ℕ} (hk : k < 2 ^ m) :
    (Finset.univ.filter fun A : Fin (2 * m) → Bool ↦
      hasPrefix (by omega) X A ∧ hasSuffix (by omega) Y A ∧
        autocorrelation A % 2 ^ m = k).card =
    (Finset.univ.filter fun P : (Fin m → Bool) × (Fin m → Bool) ↦
      hasPrefix (by omega) X P.1 ∧ hasSuffix (by omega) Y P.2 ∧
        conwayNumber P.2 P.1 = k).card := by
  refine Finset.card_bij (fun A _ ↦ wordSplitEquiv m A) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    rcases hA with ⟨hpre, hsuf, hmod⟩
    rw [wordSplitEquiv_apply]
    refine ⟨?_, ?_, ?_⟩
    · exact (hasPrefix_splitLeft_iff (by omega : p ≤ m) (by omega : m ≤ 2 * m) X A).mp hpre
    · exact (hasSuffix_splitRight_iff (by omega : q ≤ m) (by omega : m ≤ 2 * m) Y A).mp hsuf
    · rw [← autocorrelation_mod_two_pow (by omega : m ≤ 2 * m) A]
      exact hmod
  · intro A₁ _ A₂ _ hEq
    exact (wordSplitEquiv m).injective hEq
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rcases hP with ⟨hpre, hsuf, hcn⟩
    refine ⟨joinHalves P.1 P.2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · exact (hasPrefix_joinHalves_iff (by omega : p ≤ m) X P.1 P.2).mpr hpre
      · exact (hasSuffix_joinHalves_iff (by omega : q ≤ m) Y P.1 P.2).mpr hsuf
      · obtain ⟨q₀, hq₀⟩ := conwayNumber_split_eq (by omega : m ≤ 2 * m)
          (joinHalves P.1 P.2) (joinHalves P.1 P.2)
        rw [splitRight_joinHalves, splitLeft_joinHalves] at hq₀
        rw [autocorrelation_def, hq₀, Nat.mul_add_mod, hcn]
        exact Nat.mod_eq_of_lt hk
    · simp [wordSplitEquiv_apply]

/-- For `1 ≤ m` and `k < 2 ^ m`, the number of pairs `(A₁, A₂)` of length-`m` words with
`conwayNumber A₁ A₂ = k` equals the number of length-`2m` words with autocorrelation congruent
to `k` modulo `2 ^ m`. -/
theorem lem_autocorr_sum_empty {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 ^ m) :
    (Finset.univ.filter fun P : (Fin m → Bool) × (Fin m → Bool) ↦
      conwayNumber P.1 P.2 = k).card =
    (Finset.univ.filter fun A : Fin (2 * m) → Bool ↦
      autocorrelation A % 2 ^ m = k).card := by
  have hswap :
      (Finset.univ.filter fun P : (Fin m → Bool) × (Fin m → Bool) ↦
        conwayNumber P.1 P.2 = k).card =
      (Finset.univ.filter fun P : (Fin m → Bool) × (Fin m → Bool) ↦
        hasPrefix (by omega) (fun j : Fin 0 ↦ Fin.elim0 j) P.1 ∧
        hasSuffix (by omega) (fun j : Fin 0 ↦ Fin.elim0 j) P.2 ∧
        conwayNumber P.2 P.1 = k).card := by
    refine Finset.card_bij (fun P _ ↦ (P.2, P.1)) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact ⟨hasPrefix_zero (by omega) _ _, hasSuffix_zero (by omega) _ _, hP⟩
    · intro P₁ _ P₂ _ hEq
      ext <;> simp_all [Prod.ext_iff]
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact ⟨(P.2, P.1), by simp [hP.2.2], Prod.ext rfl rfl⟩
  rw [hswap]
  have hps := lem_autocorr_sum_prefix_suffix hm (by omega : 0 < m) (by omega : 0 < m)
    (fun j : Fin 0 ↦ Fin.elim0 j) (fun j : Fin 0 ↦ Fin.elim0 j) hk
  refine hps.symm.trans ?_
  refine congrArg Finset.card (Finset.filter_congr fun A _ ↦ ?_)
  simp only [hasPrefix_zero, hasSuffix_zero, true_and]

private lemma conwayNumber_fin2_eq (a b : Fin 2 → Bool) :
    conwayNumber a b =
      (if a 0 = b 0 ∧ a 1 = b 1 then 2 else 0) + (if a 1 = b 0 then 1 else 0) := by
  rw [conwayNumber_def, Fin.sum_univ_two]
  have hm0 : conwayMatch a b 0 ↔ a 0 = b 0 ∧ a 1 = b 1 := by
    rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
      conwayMatch_zero_iff (by omega) a b, funext_iff, Fin.forall_fin_two]
    rfl
  have hm1 : conwayMatch a b 1 ↔ a 1 = b 0 := by
    rw [conwayMatch_iff]
    exact ⟨fun h ↦ h ⟨0, by decide⟩, fun h j ↦ by fin_cases j; exact h⟩
  simp only [conwayDelta_def, hm0, hm1]
  change (if a 0 = b 0 ∧ a 1 = b 1 then 1 else 0) * 2 ^ (2 - 1 - 0) +
    (if a 1 = b 0 then 1 else 0) * 2 ^ (2 - 1 - 1) = _
  split_ifs <;> norm_num

/-- Explicit counterexample showing that swapping `C(A₂, A₁)` to `C(A₁, A₂)` in the nonempty
prefix/suffix correspondence fails: for `m = 2`, `X = H`, `Y = H`, `k = 1`, the `(A₁, A₂)` filter
with `conwayNumber P.1 P.2 = 1` has cardinality `1`, whereas the length-`4` word filter with
`autocorrelation A % 4 = 1` has cardinality `3`. -/
theorem lem_autocorr_sum_counterexample :
    (Finset.univ.filter fun P : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
      hasPrefix (by omega) ![true] P.1 ∧ hasSuffix (by omega) ![true] P.2 ∧
        conwayNumber P.1 P.2 = 1).card = 1 ∧
    (Finset.univ.filter fun A : Fin 4 → Bool ↦
      hasPrefix (by omega) ![true] A ∧ hasSuffix (by omega) ![true] A ∧
        autocorrelation A % 4 = 1).card = 3 ∧
    (Finset.univ.filter fun P : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
      hasPrefix (by omega) ![true] P.1 ∧ hasSuffix (by omega) ![true] P.2 ∧
        conwayNumber P.1 P.2 = 1).card ≠
    (Finset.univ.filter fun A : Fin 4 → Bool ↦
      hasPrefix (by omega) ![true] A ∧ hasSuffix (by omega) ![true] A ∧
        autocorrelation A % 4 = 1).card := by
  have hcard1 :
      (Finset.univ.filter fun P : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
        hasPrefix (by omega) ![true] P.1 ∧ hasSuffix (by omega) ![true] P.2 ∧
          conwayNumber P.1 P.2 = 1).card = 1 := by
    have hset :
        (Finset.univ.filter fun P : (Fin 2 → Bool) × (Fin 2 → Bool) ↦
          hasPrefix (by omega) ![true] P.1 ∧ hasSuffix (by omega) ![true] P.2 ∧
            conwayNumber P.1 P.2 = 1) =
        {(![true, false], ![false, true])} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hasPrefix_iff, hasSuffix_iff, Fin.forall_fin_one, conwayNumber_fin2_eq]
      constructor
      · rcases P with ⟨a, b⟩
        rintro ⟨hp, hs, hcn⟩
        change a 0 = true at hp
        change b 1 = true at hs
        cases ha1 : a 1 <;> cases hb0 : b 0 <;> simp [hp, hs, ha1, hb0] at hcn
        rw [Prod.ext_iff]
        constructor <;> (ext i; fin_cases i <;> simp [hp, hs, ha1, hb0])
      · rintro rfl; decide
    rw [hset, Finset.card_singleton]
  have hcard2 :
      (Finset.univ.filter fun A : Fin 4 → Bool ↦
        hasPrefix (by omega) ![true] A ∧ hasSuffix (by omega) ![true] A ∧
          autocorrelation A % 4 = 1).card = 3 := by
    let w1 : Fin 4 → Bool := ![true, false, false, true]
    let w2 : Fin 4 → Bool := ![true, false, true, true]
    let w3 : Fin 4 → Bool := ![true, true, false, true]
    have hset :
        (Finset.univ.filter fun A : Fin 4 → Bool ↦
          hasPrefix (by omega) ![true] A ∧ hasSuffix (by omega) ![true] A ∧
            autocorrelation A % 4 = 1) = {w1, w2, w3} := by
      ext A
      have hmod : autocorrelation A % 4 =
          conwayNumber (splitRight (by omega : 2 ≤ 4) A) (splitLeft (by omega : 2 ≤ 4) A) :=
        autocorrelation_mod_two_pow (by omega : 2 ≤ 4) A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hasPrefix_iff, hasSuffix_iff, Fin.forall_fin_one, hmod,
        conwayNumber_fin2_eq, splitRight_apply, splitLeft_apply]
      constructor
      · rintro ⟨hp, hs, hcn⟩
        change A 0 = true at hp
        change A 3 = true at hs
        cases h1 : A 1 <;> cases h2 : A 2 <;> simp [hp, h1, h2, hs] at hcn
        · left; ext i; fin_cases i <;> simp [w1, hp, h1, h2, hs]
        · right; left; ext i; fin_cases i <;> simp [w2, hp, h1, h2, hs]
        · right; right; ext i; fin_cases i <;> simp [w3, hp, h1, h2, hs]
      · rintro (rfl | rfl | rfl) <;> decide
    rw [hset, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  exact ⟨hcard1, hcard2, by omega⟩

end AutocorrelationSum

section ForwardPropagation

/-- Forward propagation of autocorrelation matches: if `1 ≤ s`, `conwayMatch A A ⟨s, hs⟩`, and
`q * s < n`, then `conwayMatch A A ⟨q * s, hq⟩`. -/
lemma conwayMatch_autocorr_iterate {n s : ℕ} {A : Fin n → Bool}
    (hs1 : 1 ≤ s) {hs : s < n} (hmatch : conwayMatch A A ⟨s, hs⟩)
    (q : ℕ) (hq : q * s < n) :
    conwayMatch A A ⟨q * s, hq⟩ := by
  induction q with
  | zero =>
    rw [show (⟨0 * s, hq⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
      conwayMatch_zero_iff (by omega)]
  | succ q ih =>
    have hmul : (q + 1) * s = q * s + s := Nat.succ_mul q s
    have hprev := ih (by omega : q * s < n)
    rw [conwayMatch_iff] at hmatch hprev ⊢
    intro j
    have hj : j.1 < n - (q + 1) * s := j.2
    have hstep := hmatch ⟨q * s + j.1, by dsimp; omega⟩
    have hrec := hprev ⟨j.1, by dsimp; omega⟩
    rw [show (⟨(q + 1) * s + j.1, by omega⟩ : Fin n) = ⟨s + (q * s + j.1), by omega⟩ from
      Fin.ext (by dsimp; omega)]
    exact hstep.trans hrec

private lemma conwayMatch_iff_last_of_conwayNumber_eq_one {m : ℕ} {S P : Fin m → Bool}
    (h1 : conwayNumber S P = 1) (j : Fin m) :
    conwayMatch S P j ↔ j.1 = m - 1 := by
  have hm0 : m ≠ 0 := by intro hm; subst hm; rw [conwayNumber_def] at h1; simp at h1
  have hlt : ∀ k : Fin m, k.1 < m - 1 → ¬ conwayMatch S P k := by
    intro k hk hmatch
    have hdelta : conwayDelta S P k = 1 := (conwayDelta_eq_one_iff S P k).mpr hmatch
    have hpow : 2 ≤ 2 ^ (m - 1 - k.1) := by
      have : 2 ^ 1 ≤ 2 ^ (m - 1 - k.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hle : conwayDelta S P k * 2 ^ (m - 1 - k.1) ≤ conwayNumber S P := by
      rw [conwayNumber_def]
      exact Finset.single_le_sum (f := fun i : Fin m ↦ conwayDelta S P i * 2 ^ (m - 1 - i.1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    rw [hdelta, one_mul, h1] at hle; omega
  have hlast : conwayMatch S P ⟨m - 1, by omega⟩ := by
    by_contra hnot
    have hzero : conwayNumber S P = 0 := by
      rw [conwayNumber_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk2 : k.1 < m := k.2
      have hnk : ¬ conwayMatch S P k := by
        by_cases hk : k.1 < m - 1
        · exact hlt k hk
        · exact (Fin.ext (by dsimp; omega) : k = ⟨m - 1, by omega⟩) ▸ hnot
      rw [(conwayDelta_eq_zero_iff S P k).mpr hnk, zero_mul]
    rw [hzero] at h1; omega
  exact ⟨fun hj ↦ by have := j.2; by_contra hne; exact hlt j (by omega) hj,
    fun hj ↦ (Fin.ext hj : j = ⟨m - 1, by omega⟩) ▸ hlast⟩

/-- Characterization of tail Conway matches when `autocorrelation A % 2 ^ m = 1` (with `m ≤ n`):
for `n - m ≤ i < n`, `conwayMatch A A i` holds if and only if `i = n - 1`. -/
lemma autocorrelation_eq_sum_sub {m n : ℕ} (hm : m ≤ n) {A : Fin n → Bool}
    (hmod : autocorrelation A % 2 ^ m = 1) (i : Fin n) (hi : n - m ≤ i.1) :
    conwayMatch A A i ↔ i.1 = n - 1 := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; rw [pow_zero, Nat.mod_one] at hmod; omega
  rw [autocorrelation_mod_two_pow hm A] at hmod
  let j : Fin m := ⟨i.1 - (n - m), by omega⟩
  have hi_eq : i = ⟨n - m + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
  rw [hi_eq, conwayMatch_tail_iff hm A A j,
    conwayMatch_iff_last_of_conwayNumber_eq_one hmod j]
  dsimp [j]; omega

private lemma not_conwayMatch_of_lt_m {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n)
    {A : Fin n → Bool} (hmod : autocorrelation A % 2 ^ m = 1)
    {i : Fin n} (hi1 : 1 ≤ i.1) (him : i.1 < m) :
    ¬ conwayMatch A A i := by
  intro hmatch
  let q : ℕ := (n - 2) / i.1
  have hq_le : q * i.1 ≤ n - 2 := Nat.div_mul_le_self (n - 2) i.1
  have hdiv : n - 2 = i.1 * q + (n - 2) % i.1 := (Nat.div_add_mod (n - 2) i.1).symm
  have hrem : (n - 2) % i.1 < i.1 := Nat.mod_lt (n - 2) (by omega)
  have hmul : i.1 * q = q * i.1 := mul_comm _ _
  have hq_lt : q * i.1 < n := by omega
  have hiter := conwayMatch_autocorr_iterate hi1
    (show conwayMatch A A ⟨i.1, i.2⟩ from hmatch) q hq_lt
  have heq := (autocorrelation_eq_sum_sub hn hmod ⟨q * i.1, hq_lt⟩ (by dsimp; omega)).mp hiter
  dsimp at heq; omega

private lemma autocorrelation_sum_two_terms {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hother : ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → ¬ conwayMatch A A i)
    (hlast : conwayMatch A A ⟨n - 1, by omega⟩) :
    autocorrelation A = 2 ^ (n - 1) + 1 := by
  rw [autocorrelation_def, conwayNumber_def]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hsub : ∑ i : Fin n, conwayDelta A A i * 2 ^ (n - 1 - i.1) =
      ∑ i ∈ ({a, b} : Finset (Fin n)), conwayDelta A A i * 2 ^ (n - 1 - i.1) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hnot := hother i (fun h0 ↦ hi.1 (Fin.ext h0)) (fun h1 ↦ hi.2 (Fin.ext h1))
    rw [(conwayDelta_eq_zero_iff A A i).mpr hnot, zero_mul]
  rw [hsub, Finset.sum_pair hab,
    (conwayDelta_eq_one_iff A A a).mpr ((conwayMatch_zero_iff (by omega) A A).mpr rfl),
    (conwayDelta_eq_one_iff A A b).mpr hlast, one_mul, one_mul]
  have ha_val : n - 1 - a.1 = n - 1 := by dsimp [a]
  have hb_val : n - 1 - b.1 = 0 := by dsimp [b]; omega
  rw [ha_val, hb_val, pow_zero]

private lemma autocorrelation_sum_three_terms {n mpos : ℕ} (hn : 2 ≤ n) (hm0 : 0 < mpos)
    (hmlt : mpos < n - 1) {A : Fin n → Bool}
    (hother : ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ mpos → i.1 ≠ n - 1 → ¬ conwayMatch A A i)
    (hlast : conwayMatch A A ⟨n - 1, by omega⟩) :
    autocorrelation A = 2 ^ (n - 1) + 1 ∨
    autocorrelation A = 2 ^ (n - 1) + 2 ^ (n - 1 - mpos) + 1 := by
  rw [autocorrelation_def, conwayNumber_def]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨mpos, by omega⟩
  let c : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hac : a ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
  have hbc : b ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
  have hsub : ∑ i : Fin n, conwayDelta A A i * 2 ^ (n - 1 - i.1) =
      ∑ i ∈ ({a, b, c} : Finset (Fin n)), conwayDelta A A i * 2 ^ (n - 1 - i.1) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hnot := hother i (fun h0 ↦ hi.1 (Fin.ext h0))
      (fun hm ↦ hi.2.1 (Fin.ext hm)) (fun h1 ↦ hi.2.2 (Fin.ext h1))
    rw [(conwayDelta_eq_zero_iff A A i).mpr hnot, zero_mul]
  rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    (conwayDelta_eq_one_iff A A a).mpr ((conwayMatch_zero_iff (by omega) A A).mpr rfl),
    (conwayDelta_eq_one_iff A A c).mpr hlast, one_mul, one_mul]
  have ha_val : n - 1 - a.1 = n - 1 := by dsimp [a]
  have hb_val : n - 1 - b.1 = n - 1 - mpos := by dsimp [b]
  have hc_val : n - 1 - c.1 = 0 := by dsimp [c]; omega
  rw [ha_val, hb_val, hc_val, pow_zero]
  by_cases hmid : conwayMatch A A b
  · right; rw [(conwayDelta_eq_one_iff A A b).mpr hmid, one_mul]; omega
  · left; rw [(conwayDelta_eq_zero_iff A A b).mpr hmid, zero_mul]; omega

/-- For `2 ≤ m` and `A : Fin (2 * m) → Bool`, if `autocorrelation A % 2 ^ m = 1`, then
`autocorrelation A = 2 ^ (2 * m - 1) + 1`. -/
theorem lem_correctAutocorrelation_i {m : ℕ} (hm : 2 ≤ m) {A : Fin (2 * m) → Bool}
    (hmod : autocorrelation A % 2 ^ m = 1) :
    autocorrelation A = 2 ^ (2 * m - 1) + 1 := by
  have hlast : conwayMatch A A ⟨2 * m - 1, by omega⟩ :=
    (autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m) hmod
      ⟨2 * m - 1, by omega⟩ (by dsimp; omega)).mpr (by dsimp)
  have hother : ∀ i : Fin (2 * m), i.1 ≠ 0 → i.1 ≠ 2 * m - 1 → ¬ conwayMatch A A i := by
    intro i hi0 hilast
    by_cases him : i.1 < m
    · exact not_conwayMatch_of_lt_m hm (by omega : m ≤ 2 * m) hmod (by omega) him
    · intro hmatch
      have heq := (autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m) hmod i (by omega)).mp hmatch
      exact hilast heq
  exact autocorrelation_sum_two_terms (by omega) hother hlast

/-- Explicit counterexample showing that the literal decimal value `2 ^ (2 * m) + 1` in the
source statement fails for `m = 2`: `A = HTTH` has `autocorrelation A % 4 = 1` and
`autocorrelation A = 2 ^ (2 * 2 - 1) + 1 = 9 ≠ 17 = 2 ^ (2 * 2) + 1`. -/
theorem lem_correctAutocorrelation_i_counterexample :
    let A : Fin (2 * 2) → Bool := ![true, false, false, true]
    autocorrelation A % 2 ^ 2 = 1 ∧
    autocorrelation A = 2 ^ (2 * 2 - 1) + 1 ∧
    autocorrelation A ≠ 2 ^ (2 * 2) + 1 := by
  intro A
  have hval : autocorrelation A = 9 := by
    rw [autocorrelation_def, conwayNumber_def, Fin.sum_univ_four]
    have d0 : conwayDelta A A 0 = 1 :=
      (conwayDelta_eq_one_iff A A 0).mpr ((conwayMatch_zero_iff (by omega) A A).mpr rfl)
    have d1 : conwayDelta A A 1 = 0 := by
      rw [conwayDelta_eq_zero_iff, conwayMatch_iff]
      intro h; have h0 := h ⟨0, by decide⟩; simp [A] at h0
    have d2 : conwayDelta A A 2 = 0 := by
      rw [conwayDelta_eq_zero_iff, conwayMatch_iff]
      intro h; have h0 := h ⟨0, by decide⟩; simp [A] at h0
    have d3 : conwayDelta A A 3 = 1 := by
      rw [conwayDelta_eq_one_iff, conwayMatch_iff]
      intro j; fin_cases j; simp [A]
    change conwayDelta A A 0 * 2 ^ (4 - 1 - 0) + conwayDelta A A 1 * 2 ^ (4 - 1 - 1) +
      conwayDelta A A 2 * 2 ^ (4 - 1 - 2) + conwayDelta A A 3 * 2 ^ (4 - 1 - 3) = 9
    rw [d0, d1, d2, d3]; norm_num
  rw [hval]; decide

/-- For `2 ≤ m` and `A : Fin (2 * m + 1) → Bool`, if `autocorrelation A % 2 ^ m = 1`, then
`autocorrelation A = 2 ^ (2 * m) + 1` or `autocorrelation A = 2 ^ (2 * m) + 2 ^ m + 1`. -/
theorem lem_correctAutocorrelation_ii {m : ℕ} (hm : 2 ≤ m) {A : Fin (2 * m + 1) → Bool}
    (hmod : autocorrelation A % 2 ^ m = 1) :
    autocorrelation A = 2 ^ (2 * m) + 1 ∨
    autocorrelation A = 2 ^ (2 * m) + 2 ^ m + 1 := by
  have hlast : conwayMatch A A ⟨2 * m + 1 - 1, by omega⟩ :=
    (autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m + 1) hmod
      ⟨2 * m + 1 - 1, by omega⟩ (by dsimp; omega)).mpr (by dsimp)
  have hother : ∀ i : Fin (2 * m + 1), i.1 ≠ 0 → i.1 ≠ m → i.1 ≠ (2 * m + 1) - 1 →
      ¬ conwayMatch A A i := by
    intro i hi0 him hilast
    by_cases himlt : i.1 < m
    · exact not_conwayMatch_of_lt_m hm (by omega : m ≤ 2 * m + 1) hmod (by omega) himlt
    · exact fun h ↦ hilast ((autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m + 1)
        hmod i (by omega)).mp h)
  have hres := autocorrelation_sum_three_terms (by omega) (by omega : 0 < m)
    (by omega : m < 2 * m + 1 - 1) hother hlast
  rw [show (2 * m + 1) - 1 = 2 * m by omega, show 2 * m - m = m by omega] at hres
  exact hres

/-- For `2 ≤ m` and `A : Fin (2 * m + 2) → Bool`, if `autocorrelation A % 2 ^ m = 1`, then
`autocorrelation A = 2 ^ (2 * m + 1) + 1` or `autocorrelation A = 2 ^ (2 * m + 1) + 2 ^ m + 1`. -/
theorem lem_correctAutocorrelation_iii {m : ℕ} (hm : 2 ≤ m) {A : Fin (2 * m + 2) → Bool}
    (hmod : autocorrelation A % 2 ^ m = 1) :
    autocorrelation A = 2 ^ (2 * m + 1) + 1 ∨
    autocorrelation A = 2 ^ (2 * m + 1) + 2 ^ m + 1 := by
  have hlast : conwayMatch A A ⟨2 * m + 2 - 1, by omega⟩ :=
    (autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m + 2) hmod
      ⟨2 * m + 2 - 1, by omega⟩ (by dsimp; omega)).mpr (by dsimp)
  have hnot_m : ¬ conwayMatch A A ⟨m, by omega⟩ := by
    intro hmatch
    have hiter := conwayMatch_autocorr_iterate (by omega : 1 ≤ m) hmatch 2
      (by omega : 2 * m < 2 * m + 2)
    have heq := (autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m + 2) hmod
      ⟨2 * m, by omega⟩ (by dsimp; omega)).mp hiter
    dsimp at heq; omega
  have hother : ∀ i : Fin (2 * m + 2), i.1 ≠ 0 → i.1 ≠ m + 1 → i.1 ≠ (2 * m + 2) - 1 →
      ¬ conwayMatch A A i := by
    intro i hi0 him1 hilast
    by_cases himlt : i.1 < m
    · exact not_conwayMatch_of_lt_m hm (by omega : m ≤ 2 * m + 2) hmod (by omega) himlt
    · by_cases him : i.1 = m
      · rw [show i = ⟨m, by omega⟩ from Fin.ext him]; exact hnot_m
      · exact fun h ↦ hilast ((autocorrelation_eq_sum_sub (by omega : m ≤ 2 * m + 2)
          hmod i (by omega)).mp h)
  have hres := autocorrelation_sum_three_terms (by omega) (by omega : 0 < m + 1)
    (by omega : m + 1 < 2 * m + 2 - 1) hother hlast
  rw [show (2 * m + 2) - 1 = 2 * m + 1 by omega, show 2 * m + 1 - (m + 1) = m by omega] at hres
  exact hres

end ForwardPropagation

end Papers.arxiv_2107_06952
