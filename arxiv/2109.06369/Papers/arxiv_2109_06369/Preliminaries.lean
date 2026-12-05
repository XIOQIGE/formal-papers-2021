module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Casteels, "Scaffoldings of Totally
   Positive Matrices and Line Insertion", arXiv:2109.06369, https://arxiv.org/abs/2109.06369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.SignRegularity.Basic

/-!
# Preliminaries for Totally Positive Matrix Scaffoldings (`arXiv:2109.06369v1`)

This module formalizes Section 2 (matrix/vector positivity predicates, contiguous suffix/prefix
submatrices and their single-line extensions, and the anti-transpose involution) from Karel
Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`).

## Main declarations

* Positivity & contiguous submatrices: `IsPositiveMatrix`, `IsStronglyPositive`,
  `suffixSubmatrix`, `extSuffixSubmatrix`, `prefixSubmatrix`, `extPrefixSubmatrix`, together with
  `StrictMono` index lemmas and positive-minor corollaries under `Matrix.IsTotallyPositive`.
* Anti-transpose: `antitranspose`, `antitranspose_apply`, `antitranspose_eq_transpose_rev`,
  `antitranspose_antitranspose`, `antitranspose_isTotallyPositive`,
  `isTotallyPositive_antitranspose_iff`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`):
  - Section 2: `IsPositiveMatrix`, `IsStronglyPositive`, `suffixSubmatrix`, `extSuffixSubmatrix`,
    `prefixSubmatrix`, `extPrefixSubmatrix`.
  - `\label{AntitransposeProp}`: `antitranspose`, `antitranspose_isTotallyPositive`,
    `isTotallyPositive_antitranspose_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369
open scoped Matrix BigOperators

/-! ### 1. Matrix and vector positivity predicates and contiguous submatrices -/

section PositivityPredicates

/-- A real `m × n` matrix `A` is positive if every entry is strictly positive. -/
def IsPositiveMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 < A i j

theorem isPositiveMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix A ↔ ∀ i j, 0 < A i j := Iff.rfl

@[simp, grind =] theorem isPositiveMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix A ↔ ∀ i j, 0 < A i j := Iff.rfl

theorem IsPositiveMatrix.pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsPositiveMatrix A) (i : Fin m) (j : Fin n) : 0 < A i j := hA i j

theorem IsPositiveMatrix.ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsPositiveMatrix A) (i : Fin m) (j : Fin n) : A i j ≠ 0 := (hA i j).ne'

theorem IsPositiveMatrix.of_isTotallyPositive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) : IsPositiveMatrix A := fun i j ↦ hA.entry_pos i j

theorem IsPositiveMatrix.transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsPositiveMatrix A) : IsPositiveMatrix Aᵀ := fun i j ↦ hA j i

theorem isPositiveMatrix_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix Aᵀ ↔ IsPositiveMatrix A := ⟨fun h i j ↦ h j i, IsPositiveMatrix.transpose⟩

/-- A real `n`-vector `v` is strongly positive if every component is strictly positive. -/
def IsStronglyPositive {n : ℕ} (v : Fin n → ℝ) : Prop := ∀ j, 0 < v j

theorem isStronglyPositive_def {n : ℕ} (v : Fin n → ℝ) :
    IsStronglyPositive v ↔ ∀ j, 0 < v j := Iff.rfl

@[simp, grind =] theorem isStronglyPositive_iff {n : ℕ} (v : Fin n → ℝ) :
    IsStronglyPositive v ↔ ∀ j, 0 < v j := Iff.rfl

theorem IsStronglyPositive.pos {n : ℕ} {v : Fin n → ℝ} (hv : IsStronglyPositive v) (j : Fin n) :
    0 < v j := hv j

end PositivityPredicates

section ContiguousSubmatrices

variable {m n : ℕ} {R : Type*}

/-- Row index map for `A[{i..}, {j..}]` of size `min (m - i) (n - j)`. -/
def suffixRow (m n i j : ℕ) (a : Fin (min (m - i) (n - j))) : Fin m := ⟨i + a.1, by omega⟩

/-- Column index map for `A[{i..}, {j..}]` of size `min (m - i) (n - j)`. -/
def suffixCol (m n i j : ℕ) (b : Fin (min (m - i) (n - j))) : Fin n := ⟨j + b.1, by omega⟩

theorem strictMono_suffixRow (m n i j : ℕ) : StrictMono (suffixRow m n i j) :=
  fun _ _ hab ↦ Fin.lt_def.mpr (by simp [suffixRow]; omega)

theorem strictMono_suffixCol (m n i j : ℕ) : StrictMono (suffixCol m n i j) :=
  fun _ _ hab ↦ Fin.lt_def.mpr (by simp [suffixCol]; omega)

/-- The largest contiguous square submatrix `A[{i..}, {j..}]` with top-left corner `(i, j)`.
When `i ≥ m` or `j ≥ n`, the size `min (m - i) (n - j)` is `0` (empty `0 × 0` matrix). -/
def suffixSubmatrix (A : Matrix (Fin m) (Fin n) R) (i j : ℕ) :
    Matrix (Fin (min (m - i) (n - j))) (Fin (min (m - i) (n - j))) R :=
  A.submatrix (suffixRow m n i j) (suffixCol m n i j)

theorem suffixSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (i j : ℕ) :
    suffixSubmatrix A i j = A.submatrix (suffixRow m n i j) (suffixCol m n i j) := rfl

@[simp, grind =] theorem suffixSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (i j : ℕ)
    (a b : Fin (min (m - i) (n - j))) :
    suffixSubmatrix A i j a b = A ⟨i + a.1, by omega⟩ ⟨j + b.1, by omega⟩ := rfl

theorem suffixSubmatrix_eq_contiguousSubmatrix (A : Matrix (Fin m) (Fin n) R) (i j : ℕ)
    (hi : i ≤ m) (hj : j ≤ n) : suffixSubmatrix A i j =
      A.contiguousSubmatrix (min (m - i) (n - j)) (i₀ := i) (j₀ := j) (by omega) (by omega) := by
  ext a b; rfl

theorem det_suffixSubmatrix_pos [CommRing R] [PartialOrder R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyPositive) (i j : ℕ) : 0 < (suffixSubmatrix A i j).det :=
  hA (strictMono_suffixRow m n i j) (strictMono_suffixCol m n i j)

/-- Row index map for `A[{i₀, i..}, {j₀, j..}]` of size `1 + min (m - i) (n - j)`. -/
def extSuffixRow {m : ℕ} (n : ℕ) (i₀ : Fin m) (i j : ℕ) : Fin (1 + min (m - i) (n - j)) → Fin m
  | ⟨0, _⟩ => i₀ | ⟨a + 1, _⟩ => ⟨i + a, by omega⟩

/-- Column index map for `A[{i₀, i..}, {j₀, j..}]` of size `1 + min (m - i) (n - j)`. -/
def extSuffixCol (m : ℕ) {n : ℕ} (i : ℕ) (j₀ : Fin n) (j : ℕ) :
    Fin (1 + min (m - i) (n - j)) → Fin n
  | ⟨0, _⟩ => j₀ | ⟨b + 1, _⟩ => ⟨j + b, by omega⟩

@[simp, grind =] theorem extSuffixRow_zero {m : ℕ} (n : ℕ) (i₀ : Fin m) (i j : ℕ) :
    extSuffixRow n i₀ i j 0 = i₀ := rfl
@[simp, grind =] theorem extSuffixRow_succ {m : ℕ} (n : ℕ) (i₀ : Fin m) (i j a : ℕ)
    (ha : a + 1 < 1 + min (m - i) (n - j)) :
    extSuffixRow n i₀ i j ⟨a + 1, ha⟩ = ⟨i + a, by omega⟩ := rfl
@[simp, grind =] theorem extSuffixCol_zero (m : ℕ) {n : ℕ} (i : ℕ) (j₀ : Fin n) (j : ℕ) :
    extSuffixCol m i j₀ j 0 = j₀ := rfl
@[simp, grind =] theorem extSuffixCol_succ (m : ℕ) {n : ℕ} (i : ℕ) (j₀ : Fin n) (j b : ℕ)
    (hb : b + 1 < 1 + min (m - i) (n - j)) :
    extSuffixCol m i j₀ j ⟨b + 1, hb⟩ = ⟨j + b, by omega⟩ := rfl

theorem strictMono_extSuffixRow {m : ℕ} (n : ℕ) {i₀ : Fin m} {i : ℕ} (hi : i₀.1 < i) (j : ℕ) :
    StrictMono (extSuffixRow n i₀ i j) := by
  rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab <;> simp only [extSuffixRow]
  · exact absurd hab (Nat.lt_irrefl _)
  · exact Fin.lt_def.mpr (by change i₀.1 < i + b; omega)
  · exact absurd hab (Nat.not_lt_zero _)
  · exact Fin.lt_def.mpr (by change i + a < i + b; have : a + 1 < b + 1 := hab; omega)

theorem strictMono_extSuffixCol (m : ℕ) {n : ℕ} (i : ℕ) {j₀ : Fin n} {j : ℕ} (hj : j₀.1 < j) :
    StrictMono (extSuffixCol m i j₀ j) := by
  rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ hab <;> simp only [extSuffixCol]
  · exact absurd hab (Nat.lt_irrefl _)
  · exact Fin.lt_def.mpr (by change j₀.1 < j + b; omega)
  · exact absurd hab (Nat.not_lt_zero _)
  · exact Fin.lt_def.mpr (by change j + a < j + b; have : a + 1 < b + 1 := hab; omega)

/-- The extended suffix submatrix `A[{i₀, i..}, {j₀, j..}]` for `i₀.1 < i` and `j₀.1 < j`. -/
def extSuffixSubmatrix (A : Matrix (Fin m) (Fin n) R) (i₀ : Fin m) (i : ℕ) (j₀ : Fin n) (j : ℕ)
    (_hi : i₀.1 < i) (_hj : j₀.1 < j) :
    Matrix (Fin (1 + min (m - i) (n - j))) (Fin (1 + min (m - i) (n - j))) R :=
  A.submatrix (extSuffixRow n i₀ i j) (extSuffixCol m i j₀ j)

theorem extSuffixSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (i₀ : Fin m) (i : ℕ)
    (j₀ : Fin n) (j : ℕ) (hi : i₀.1 < i) (hj : j₀.1 < j) : extSuffixSubmatrix A i₀ i j₀ j hi hj =
      A.submatrix (extSuffixRow n i₀ i j) (extSuffixCol m i j₀ j) := rfl

@[simp, grind =] theorem extSuffixSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (i₀ : Fin m)
    (i : ℕ) (j₀ : Fin n) (j : ℕ) (hi : i₀.1 < i) (hj : j₀.1 < j)
    (a b : Fin (1 + min (m - i) (n - j))) : extSuffixSubmatrix A i₀ i j₀ j hi hj a b =
      A (extSuffixRow n i₀ i j a) (extSuffixCol m i j₀ j b) := rfl

theorem det_extSuffixSubmatrix_pos [CommRing R] [PartialOrder R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyPositive) (i₀ : Fin m) (i : ℕ) (j₀ : Fin n) (j : ℕ)
    (hi : i₀.1 < i) (hj : j₀.1 < j) : 0 < (extSuffixSubmatrix A i₀ i j₀ j hi hj).det :=
  hA (strictMono_extSuffixRow n hi j) (strictMono_extSuffixCol m i hj)

/-- When `i₀ + 1 = i` and `j₀ + 1 = j`, `extSuffixSubmatrix` equals `suffixSubmatrix` at
`(i₀, j₀)` up to the canonical size cast. -/
theorem extSuffixSubmatrix_eq_suffixSubmatrix [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (i₀ : Fin m) (j₀ : Fin n) :
    (extSuffixSubmatrix A i₀ (i₀.1 + 1) j₀ (j₀.1 + 1) (Nat.lt_succ_self _)
        (Nat.lt_succ_self _)).det = (suffixSubmatrix A i₀.1 j₀.1).det := by
  have hsz : 1 + min (m - (i₀.1 + 1)) (n - (j₀.1 + 1)) = min (m - i₀.1) (n - j₀.1) := by omega
  let e := (Fin.castOrderIso hsz).toEquiv
  rw [← Matrix.det_submatrix_equiv_self e.symm]; congr 1; ext ⟨a, ha⟩ ⟨b, hb⟩
  have hrow : extSuffixRow n i₀ (i₀.1 + 1) (j₀.1 + 1) (e.symm ⟨a, ha⟩) = ⟨i₀.1 + a, by omega⟩ := by
    cases a with
    | zero => rfl
    | succ a => change extSuffixRow n i₀ _ _ ⟨a + 1, _⟩ = _; ext; simp [extSuffixRow]; omega
  have hcol : extSuffixCol m (i₀.1 + 1) j₀ (j₀.1 + 1) (e.symm ⟨b, hb⟩) = ⟨j₀.1 + b, by omega⟩ := by
    cases b with
    | zero => rfl
    | succ b => change extSuffixCol m _ j₀ _ ⟨b + 1, _⟩ = _; ext; simp [extSuffixCol]; omega
  simp only [Matrix.submatrix_apply, extSuffixSubmatrix_apply, suffixSubmatrix_apply, hrow, hcol]

/-- Row index map for `A[{..i}, {..j}]` of size `min (i + 1) (j + 1)`. -/
def prefixRow {m : ℕ} (i : Fin m) (j : ℕ) (a : Fin (min (i.1 + 1) (j + 1))) : Fin m :=
  ⟨i.1 + 1 - min (i.1 + 1) (j + 1) + a.1, by omega⟩

/-- Column index map for `A[{..i}, {..j}]` of size `min (i + 1) (j + 1)`. -/
def prefixCol {n : ℕ} (i : ℕ) (j : Fin n) (b : Fin (min (i + 1) (j.1 + 1))) : Fin n :=
  ⟨j.1 + 1 - min (i + 1) (j.1 + 1) + b.1, by omega⟩

theorem strictMono_prefixRow {m : ℕ} (i : Fin m) (j : ℕ) : StrictMono (prefixRow i j) :=
  fun _ _ hab ↦ Fin.lt_def.mpr (by simp [prefixRow]; omega)

theorem strictMono_prefixCol {n : ℕ} (i : ℕ) (j : Fin n) : StrictMono (prefixCol i j) :=
  fun _ _ hab ↦ Fin.lt_def.mpr (by simp [prefixCol]; omega)

/-- The largest contiguous square submatrix `A[{..i}, {..j}]` with bottom-right corner `(i, j)`. -/
def prefixSubmatrix (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    Matrix (Fin (min (i.1 + 1) (j.1 + 1))) (Fin (min (i.1 + 1) (j.1 + 1))) R :=
  A.submatrix (prefixRow i j.1) (prefixCol i.1 j)

theorem prefixSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    prefixSubmatrix A i j = A.submatrix (prefixRow i j.1) (prefixCol i.1 j) := rfl

@[simp, grind =] theorem prefixSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (j : Fin n) (a b : Fin (min (i.1 + 1) (j.1 + 1))) : prefixSubmatrix A i j a b =
      A ⟨i.1 + 1 - min (i.1 + 1) (j.1 + 1) + a.1, by omega⟩
        ⟨j.1 + 1 - min (i.1 + 1) (j.1 + 1) + b.1, by omega⟩ := rfl

theorem prefixSubmatrix_eq_contiguousSubmatrix (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : prefixSubmatrix A i j =
      A.contiguousSubmatrix (min (i.1 + 1) (j.1 + 1)) (i₀ := i.1 + 1 - min (i.1 + 1) (j.1 + 1))
        (j₀ := j.1 + 1 - min (i.1 + 1) (j.1 + 1)) (by omega) (by omega) := by ext a b; rfl

theorem det_prefixSubmatrix_pos [CommRing R] [PartialOrder R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyPositive) (i : Fin m) (j : Fin n) : 0 < (prefixSubmatrix A i j).det :=
  hA (strictMono_prefixRow i j.1) (strictMono_prefixCol i.1 j)

/-- Row index map for `A[{..p, i₀}, {..q, j₀}]` of size `min p q + 1`, where `p ≤ i₀.1`. -/
def extPrefixRow {m : ℕ} (p q : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1) : Fin (min p q + 1) → Fin m :=
  fun a ↦ if h : a.1 < min p q then ⟨p - min p q + a.1, by omega⟩ else i₀

/-- Column index map for `A[{..p, i₀}, {..q, j₀}]` of size `min p q + 1`, where `q ≤ j₀.1`. -/
def extPrefixCol {n : ℕ} (p q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) : Fin (min p q + 1) → Fin n :=
  fun b ↦ if h : b.1 < min p q then ⟨q - min p q + b.1, by omega⟩ else j₀

@[simp, grind =] theorem extPrefixRow_last {m : ℕ} (p q : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1) :
    extPrefixRow p q i₀ hp (Fin.last (min p q)) = i₀ := by simp [extPrefixRow]
@[simp, grind =] theorem extPrefixRow_of_lt {m : ℕ} (p q : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1)
    {a : Fin (min p q + 1)} (ha : a.1 < min p q) :
    extPrefixRow p q i₀ hp a = ⟨p - min p q + a.1, by omega⟩ := dite_eq_left ha
@[simp, grind =] theorem extPrefixCol_last {n : ℕ} (p q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) :
    extPrefixCol p q j₀ hq (Fin.last (min p q)) = j₀ := by simp [extPrefixCol]
@[simp, grind =] theorem extPrefixCol_of_lt {n : ℕ} (p q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1)
    {b : Fin (min p q + 1)} (hb : b.1 < min p q) :
    extPrefixCol p q j₀ hq b = ⟨q - min p q + b.1, by omega⟩ := dite_eq_left hb

theorem strictMono_extPrefixRow {m : ℕ} (p q : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1) :
    StrictMono (extPrefixRow p q i₀ hp) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; have : a < b := hab; simp only [extPrefixRow]
  split_ifs <;> exact Fin.lt_def.mpr (by (try dsimp); omega)

theorem strictMono_extPrefixCol {n : ℕ} (p q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) :
    StrictMono (extPrefixCol p q j₀ hq) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; have : a < b := hab; simp only [extPrefixCol]
  split_ifs <;> exact Fin.lt_def.mpr (by (try dsimp); omega)

/-- The extended prefix submatrix `A[{..p, i₀}, {..q, j₀}]` for `p ≤ i₀.1` and `q ≤ j₀.1`. -/
def extPrefixSubmatrix (A : Matrix (Fin m) (Fin n) R) (p : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1)
    (q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) :
    Matrix (Fin (min p q + 1)) (Fin (min p q + 1)) R :=
  A.submatrix (extPrefixRow p q i₀ hp) (extPrefixCol p q j₀ hq)

theorem extPrefixSubmatrix_def (A : Matrix (Fin m) (Fin n) R) (p : ℕ) (i₀ : Fin m)
    (hp : p ≤ i₀.1) (q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) :
    extPrefixSubmatrix A p i₀ hp q j₀ hq =
      A.submatrix (extPrefixRow p q i₀ hp) (extPrefixCol p q j₀ hq) := rfl

@[simp, grind =] theorem extPrefixSubmatrix_apply (A : Matrix (Fin m) (Fin n) R) (p : ℕ)
    (i₀ : Fin m) (hp : p ≤ i₀.1) (q : ℕ) (j₀ : Fin n) (hq : q ≤ j₀.1) (a b : Fin (min p q + 1)) :
    extPrefixSubmatrix A p i₀ hp q j₀ hq a b =
      A (extPrefixRow p q i₀ hp a) (extPrefixCol p q j₀ hq b) := rfl

theorem det_extPrefixSubmatrix_pos [CommRing R] [PartialOrder R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsTotallyPositive) (p : ℕ) (i₀ : Fin m) (hp : p ≤ i₀.1) (q : ℕ) (j₀ : Fin n)
    (hq : q ≤ j₀.1) : 0 < (extPrefixSubmatrix A p i₀ hp q j₀ hq).det :=
  hA (strictMono_extPrefixRow p q i₀ hp) (strictMono_extPrefixCol p q j₀ hq)

/-- When `p = i₀.1` and `q = j₀.1`, `extPrefixSubmatrix` equals `prefixSubmatrix A i₀ j₀`
up to the canonical size cast. -/
theorem extPrefixSubmatrix_eq_prefixSubmatrix [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (i₀ : Fin m) (j₀ : Fin n) : (extPrefixSubmatrix A i₀.1 i₀ le_rfl j₀.1 j₀ le_rfl).det =
      (prefixSubmatrix A i₀ j₀).det := by
  have hsz : min i₀.1 j₀.1 + 1 = min (i₀.1 + 1) (j₀.1 + 1) := by omega
  let e := (Fin.castOrderIso hsz).toEquiv
  rw [← Matrix.det_submatrix_equiv_self e.symm]; congr 1; ext ⟨a, ha⟩ ⟨b, hb⟩
  have hrow : extPrefixRow i₀.1 j₀.1 i₀ le_rfl (e.symm ⟨a, ha⟩) =
      ⟨i₀.1 + 1 - min (i₀.1 + 1) (j₀.1 + 1) + a, by omega⟩ := by
    change extPrefixRow i₀.1 j₀.1 i₀ le_rfl ⟨a, _⟩ = _
    simp only [extPrefixRow]; split_ifs <;> simp only [Fin.ext_iff] <;> omega
  have hcol : extPrefixCol i₀.1 j₀.1 j₀ le_rfl (e.symm ⟨b, hb⟩) =
      ⟨j₀.1 + 1 - min (i₀.1 + 1) (j₀.1 + 1) + b, by omega⟩ := by
    change extPrefixCol i₀.1 j₀.1 j₀ le_rfl ⟨b, _⟩ = _
    simp only [extPrefixCol]; split_ifs <;> simp only [Fin.ext_iff] <;> omega
  simp only [Matrix.submatrix_apply, extPrefixSubmatrix_apply, prefixSubmatrix_apply, hrow, hcol]

end ContiguousSubmatrices

/-! ### 2. Anti-transpose and preservation of total positivity -/

section Antitranspose

variable {m n : ℕ} {R : Type*}

/-- The anti-transpose `A^τ = H_n Aᵀ H_m` of an `m × n` matrix `A`. -/
def antitranspose [CommRing R] (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.exchangeMatrix n R * Aᵀ * Matrix.exchangeMatrix m R

theorem antitranspose_def [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    antitranspose A = Matrix.exchangeMatrix n R * Aᵀ * Matrix.exchangeMatrix m R := rfl

theorem antitranspose_eq_transpose_rev [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    antitranspose A = Aᵀ.submatrix Fin.rev Fin.rev := by
  rw [antitranspose_def, Matrix.exchangeMatrix_mul, Matrix.mul_exchangeMatrix]; ext j i; rfl

@[simp, grind =] theorem antitranspose_apply [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) : antitranspose A j i = A (Fin.rev i) (Fin.rev j) := by
  rw [antitranspose_eq_transpose_rev]; rfl

@[simp, grind =] theorem antitranspose_antitranspose [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    antitranspose (antitranspose A) = A := by ext i j; simp

@[simp] theorem antitranspose_transpose [CommRing R] (A : Matrix (Fin m) (Fin n) R) :
    (antitranspose A)ᵀ = antitranspose Aᵀ := by ext i j; simp

/-- If `A` is totally positive, then `antitranspose A` is also totally positive. -/
theorem antitranspose_isTotallyPositive [CommRing R] [PartialOrder R]
    {A : Matrix (Fin m) (Fin n) R} (hA : A.IsTotallyPositive) :
    (antitranspose A).IsTotallyPositive := by
  rw [antitranspose_eq_transpose_rev, Matrix.isTotallyPositive_rev_iff]; exact hA.transpose

@[simp, grind =] theorem isTotallyPositive_antitranspose_iff [CommRing R] [PartialOrder R]
    (A : Matrix (Fin m) (Fin n) R) :
    (antitranspose A).IsTotallyPositive ↔ A.IsTotallyPositive :=
  ⟨fun h ↦ antitranspose_antitranspose A ▸ antitranspose_isTotallyPositive h,
    antitranspose_isTotallyPositive⟩

end Antitranspose

end Papers.arxiv_2109_06369
