module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.Defs

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Type 1 and Type 2 Extended Difference Row Constructors and Path Count Carrier

Canonical constructors and classification predicates for Type 1 and Type 2 extended difference rows
of even order `n = 2 * m`, together with the normal maximum-inner-distance row count
`evenMiDPathCount`, from Sections 3.3 and 3.4 of Omar Aceval Garcia, *On the Number of Maximum
Inner Distance Latin Squares* (`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `type1Pos`, `IsType1PosExtDiff`, `IsType1ExtDiff`: positive-tail and signed Type 1 extended
  difference rows of order `2 * m`.
- `type2Pos`, `IsType2PosExtDiff`, `IsType2ExtDiff`: positive-tail and signed Type 2 extended
  difference rows of order `2 * m` parameterized by tail height `h` and leading `1`-run length `l`.
- `evenMiDPathCount`: combinatorial count `P(n)` of normal rows of maximum inner distance of order
  `n` (equivalently, Hamiltonian paths starting at vertex `0` in `maxDistGraph n`).

## Source correspondence

- Section 3.3 (`main.tex`, lines 703–782):
  - Theorem 3.6 (`\label{classification of paths}`, lines 703–721): `type1Pos`,
    `IsType1PosExtDiff`, `IsType1ExtDiff`, `type2Pos`, `IsType2PosExtDiff`, `IsType2ExtDiff`.
  - Theorem 3.7 (`\label{number of paths}`, lines 780–782) and Theorem 3.17
    (`\label{main result}`, lines 1117–1125): `evenMiDPathCount`.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Type 1 Extended Difference Rows -/

section Type1Defs

/-- Positive-tail Type 1 extended difference row of even order `2 * m` with tail entry `h`:
`(1, …, 1, 0, 1, …, 0, 1, 1, …, 1, h)` having `m - h + 1` leading `1`s, `h - 1` pairs `(0, 1)`,
and `m - h` trailing `1`s across the first `2 * m - 1` entries. -/
def type1Pos (m h : ℕ) : Fin (2 * m) → ℤ :=
  fun j ↦
    if j.val < 2 * m - 1 then
      if m + 1 - h ≤ j.val ∧ j.val < m + h - 1 ∧ (j.val - (m + 1 - h)) % 2 = 0 then 0 else 1
    else (h : ℤ)

/-- Definitional unfolding of `type1Pos`. -/
lemma type1Pos_def (m h : ℕ) :
    type1Pos m h = fun j ↦
      if j.val < 2 * m - 1 then
        if m + 1 - h ≤ j.val ∧ j.val < m + h - 1 ∧ (j.val - (m + 1 - h)) % 2 = 0 then 0 else 1
      else (h : ℤ) := by rfl

/-- Evaluating `type1Pos m h` at `j`. -/
@[simp, grind =] lemma type1Pos_apply (m h : ℕ) (j : Fin (2 * m)) :
    type1Pos m h j =
      if j.val < 2 * m - 1 then
        if m + 1 - h ≤ j.val ∧ j.val < m + h - 1 ∧ (j.val - (m + 1 - h)) % 2 = 0 then 0 else 1
      else (h : ℤ) := by rfl

/-- Evaluating `type1Pos m h` on the first `2 * m - 1` entries. -/
lemma type1Pos_of_lt {m h : ℕ} {j : Fin (2 * m)} (hj : j.val < 2 * m - 1) :
    type1Pos m h j =
      if m + 1 - h ≤ j.val ∧ j.val < m + h - 1 ∧ (j.val - (m + 1 - h)) % 2 = 0 then 0 else 1 := by
  simp [hj]

/-- Evaluating `type1Pos m h` at the final index `2 * m - 1`. -/
lemma type1Pos_last {m : ℕ} (hm : 0 < m) (h : ℕ) :
    type1Pos m h ⟨2 * m - 1, by omega⟩ = (h : ℤ) := by
  simp

/-- Predicate characterizing Type 1 extended difference rows of order `2 * m` with positive tail
entry `h > 0`: either `extDiffNeg (rowA (2 * m))` (`(0, -1, 0, …, -1, 0, m - 1)`) or `type1Pos m h`
for `1 ≤ h ≤ m - 1` of parity `h % 2 = (if 2 ∣ m then 1 else 0)`. -/
def IsType1PosExtDiff (m : ℕ) (d : Fin (2 * m) → ℤ) : Prop :=
  d = extDiffNeg (rowA (2 * m)) ∨
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = (if 2 ∣ m then 1 else 0) ∧ d = type1Pos m h

/-- Characterization of `IsType1PosExtDiff`. -/
@[grind =] lemma isType1PosExtDiff_iff {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType1PosExtDiff m d ↔
      d = extDiffNeg (rowA (2 * m)) ∨
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ m - 1 ∧ h % 2 = (if 2 ∣ m then 1 else 0) ∧ d = type1Pos m h := by
  rfl

/-- Predicate characterizing all Type 1 extended difference rows of order `2 * m` (either `h > 0`
or `h < 0` via negation). -/
def IsType1ExtDiff (m : ℕ) (d : Fin (2 * m) → ℤ) : Prop :=
  IsType1PosExtDiff m d ∨ IsType1PosExtDiff m (extDiffNeg d)

/-- Characterization of `IsType1ExtDiff`. -/
@[grind =] lemma isType1ExtDiff_iff {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType1ExtDiff m d ↔ IsType1PosExtDiff m d ∨ IsType1PosExtDiff m (extDiffNeg d) := by rfl

/-- `IsType1ExtDiff` is closed under `extDiffNeg`. -/
@[simp] lemma isType1ExtDiff_extDiffNeg {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType1ExtDiff m (extDiffNeg d) ↔ IsType1ExtDiff m d := by
  simp [isType1ExtDiff_iff, or_comm]

/-- `rowA (2 * m)` is a Type 1 extended difference row. -/
theorem isType1ExtDiff_rowA (m : ℕ) : IsType1ExtDiff m (rowA (2 * m)) :=
  Or.inr (Or.inl rfl)

end Type1Defs

/-! ### Type 2 Extended Difference Rows -/

section Type2Defs

/-- Positive-tail Type 2 extended difference row of even order `2 * m` with tail entry `h` and `l`
leading `1`s: `(1^l, 0, (-1)^{l+1}, (0, -1)^{h-1}, (-1)^{m-h-l-1}, 0, 1^{m-h-l-1}, h)`. -/
def type2Pos (m h l : ℕ) : Fin (2 * m) → ℤ :=
  fun j ↦
    if j.val < 2 * m - 1 then
      if j.val < l then 1
      else if j.val = l then 0
      else if j.val < 2 * l + 2 then -1
      else if j.val < 2 * l + 2 * h then (if j.val % 2 = 0 then 0 else -1)
      else if j.val < m + h + l - 1 then -1
      else if j.val = m + h + l - 1 then 0
      else 1
    else (h : ℤ)

/-- Definitional unfolding of `type2Pos`. -/
lemma type2Pos_def (m h l : ℕ) :
    type2Pos m h l = fun j ↦
      if j.val < 2 * m - 1 then
        if j.val < l then 1
        else if j.val = l then 0
        else if j.val < 2 * l + 2 then -1
        else if j.val < 2 * l + 2 * h then (if j.val % 2 = 0 then 0 else -1)
        else if j.val < m + h + l - 1 then -1
        else if j.val = m + h + l - 1 then 0
        else 1
      else (h : ℤ) := by rfl

/-- Evaluating `type2Pos m h l` at `j`. -/
@[simp, grind =] lemma type2Pos_apply (m h l : ℕ) (j : Fin (2 * m)) :
    type2Pos m h l j =
      if j.val < 2 * m - 1 then
        if j.val < l then 1
        else if j.val = l then 0
        else if j.val < 2 * l + 2 then -1
        else if j.val < 2 * l + 2 * h then (if j.val % 2 = 0 then 0 else -1)
        else if j.val < m + h + l - 1 then -1
        else if j.val = m + h + l - 1 then 0
        else 1
      else (h : ℤ) := by rfl

/-- Evaluating `type2Pos m h l` on the first `2 * m - 1` entries. -/
lemma type2Pos_of_lt {m h l : ℕ} {j : Fin (2 * m)} (hj : j.val < 2 * m - 1) :
    type2Pos m h l j =
      if j.val < l then 1
      else if j.val = l then 0
      else if j.val < 2 * l + 2 then -1
      else if j.val < 2 * l + 2 * h then (if j.val % 2 = 0 then 0 else -1)
      else if j.val < m + h + l - 1 then -1
      else if j.val = m + h + l - 1 then 0
      else 1 := by
  simp [hj]

/-- Evaluating `type2Pos m h l` at the final index `2 * m - 1`. -/
lemma type2Pos_last {m : ℕ} (hm : 0 < m) (h l : ℕ) :
    type2Pos m h l ⟨2 * m - 1, by omega⟩ = (h : ℤ) := by
  simp

/-- Predicate characterizing Type 2 extended difference rows of order `2 * m` with positive tail
entry `1 ≤ h ≤ m - 2` and leading `1`-count `l ≤ m - 1 - h`. -/
def IsType2PosExtDiff (m : ℕ) (d : Fin (2 * m) → ℤ) : Prop :=
  ∃ h l : ℕ, 1 ≤ h ∧ h ≤ m - 2 ∧ l ≤ m - 1 - h ∧ d = type2Pos m h l

/-- Characterization of `IsType2PosExtDiff`. -/
@[grind =] lemma isType2PosExtDiff_iff {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType2PosExtDiff m d ↔
      ∃ h l : ℕ, 1 ≤ h ∧ h ≤ m - 2 ∧ l ≤ m - 1 - h ∧ d = type2Pos m h l := by rfl

/-- Predicate characterizing all Type 2 extended difference rows of order `2 * m` (either `h > 0`
or `h < 0` via negation). -/
def IsType2ExtDiff (m : ℕ) (d : Fin (2 * m) → ℤ) : Prop :=
  IsType2PosExtDiff m d ∨ IsType2PosExtDiff m (extDiffNeg d)

/-- Characterization of `IsType2ExtDiff`. -/
@[grind =] lemma isType2ExtDiff_iff {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType2ExtDiff m d ↔ IsType2PosExtDiff m d ∨ IsType2PosExtDiff m (extDiffNeg d) := by rfl

/-- `IsType2ExtDiff` is closed under `extDiffNeg`. -/
@[simp] lemma isType2ExtDiff_extDiffNeg {m : ℕ} {d : Fin (2 * m) → ℤ} :
    IsType2ExtDiff m (extDiffNeg d) ↔ IsType2ExtDiff m d := by
  simp [isType2ExtDiff_iff, or_comm]

end Type2Defs

/-! ### Normal Maximum-Inner-Distance Row Count `P(n)` -/

section PathCountDef

/-- `P(n)`: the number of normal rows of maximum inner distance of order `n` (equivalently,
Hamiltonian paths starting at vertex `0` in `maxDistGraph n`). -/
noncomputable def evenMiDPathCount (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.card {r : Fin n → Fin n // IsNormalMiDRow hn r} else 0

/-- Definitional unfolding of `evenMiDPathCount`. -/
lemma evenMiDPathCount_def (n : ℕ) :
    evenMiDPathCount n =
      if hn : 0 < n then Nat.card {r : Fin n → Fin n // IsNormalMiDRow hn r} else 0 := by rfl

/-- Evaluating `evenMiDPathCount n` when `0 < n`. -/
@[simp] lemma evenMiDPathCount_of_pos {n : ℕ} (hn : 0 < n) :
    evenMiDPathCount n = Nat.card {r : Fin n → Fin n // IsNormalMiDRow hn r} := by
  simp [evenMiDPathCount, hn]

/-- Evaluating `evenMiDPathCount 0`. -/
@[simp] lemma evenMiDPathCount_zero : evenMiDPathCount 0 = 0 := by rfl

end PathCountDef

end Papers.arxiv_2112_13912
