module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Core Chessboard, Line, Configuration, and Absorber Definitions

Shared definitions and `@[simp]` / definitional API lemmas for the $n$-queens formalization of
Luria and Simkin (`arXiv:2105.11431v2`, Sections 1–4):

- **Board and lines**: `Board`, `LineKind`, `Line`, `lineSquares`, `linesOfSquare`, `ShareLine`,
  `ShareDiag`, `ShareNonToroidalLine`.
- **Diagonals and far diagonals**: `diag1`, `diag2`, `torDiag1`, `torDiag2`, `farDiag1`, `farDiag2`.
- **Configurations and counting**: `IsPartialNQueens`, `IsNQueensConfig`,
  `IsPartialToroidalNQueens`, `queenCount`.
- **Availability, absorbers, and balance**: `availablePositions`, `availableCountOnLine`,
  `absorbers`, `IsSafeAbsorber`, `safeAbsorbers`, `IsAbsorbing`, `IsBalanced`.

## Source correspondence

* `torus.tex`:
  - Subsection `Notation and terminology` (board, diagonals, partial/complete configurations).
  - Section `` (available positions $\mathcal{A}(t)$, absorbers
    $\mathcal{B}_Q(r, c)$ at `torus.tex:207-211`).
  - Section `` (lines $\mathcal{L}$, line counts $S_\ell(t)$).
  - Section `` (Definition `` for
    $\ell$-absorbing configurations, far diagonals $\ell^{\mathrm{far}}_1, \ell^{\mathrm{far}}_2$,
    safe absorbers $\mathcal{S}_R(r, c)$, and balanced positions).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

/-! ### Board and Lines -/

/-- The $n \times n$ chessboard identified with `Fin n × Fin n` (zero-indexed). -/
abbrev Board (n : ℕ) := Fin n × Fin n

/-- The four kinds of toroidal lines on the chessboard: rows, columns, sum toroidal diagonals,
and difference toroidal diagonals. -/
inductive LineKind : Type
  | row
  | col
  | torAdd
  | torSub
  deriving DecidableEq

/-- Canonical `Fintype` instance on `LineKind`. -/
instance instFintypeLineKind : Fintype LineKind where
  elems := {.row, .col, .torAdd, .torSub}
  complete := fun k => by cases k <;> simp

/-- There are exactly 4 kinds of toroidal lines. -/
@[simp]
theorem card_lineKind : Fintype.card LineKind = 4 := by
  change ({LineKind.row, LineKind.col, LineKind.torAdd, LineKind.torSub} : Finset LineKind).card
    = 4
  decide

/-- A toroidal line on the $n \times n$ board, indexed by its kind and parameter in `Fin n`. -/
abbrev Line (n : ℕ) := LineKind × Fin n

/-- The set of squares on the $n \times n$ board lying on line `ℓ`. -/
def lineSquares (n : ℕ) (ℓ : Line n) : Finset (Board n) :=
  match ℓ with
  | (.row, r) => Finset.univ.filter fun p : Board n => p.1 = r
  | (.col, c) => Finset.univ.filter fun p : Board n => p.2 = c
  | (.torAdd, s) => Finset.univ.filter fun p : Board n => p.1 + p.2 = s
  | (.torSub, d) => Finset.univ.filter fun p : Board n => p.1 - p.2 = d

/-- Definitional characterization of `lineSquares` for rows. -/
theorem lineSquares_row (n : ℕ) (r : Fin n) :
    lineSquares n (.row, r) = Finset.univ.filter fun p : Board n => p.1 = r := by rfl

/-- Definitional characterization of `lineSquares` for columns. -/
theorem lineSquares_col (n : ℕ) (c : Fin n) :
    lineSquares n (.col, c) = Finset.univ.filter fun p : Board n => p.2 = c := by rfl

/-- Definitional characterization of `lineSquares` for sum toroidal diagonals. -/
theorem lineSquares_torAdd (n : ℕ) (s : Fin n) :
    lineSquares n (.torAdd, s) = Finset.univ.filter fun p : Board n => p.1 + p.2 = s := by rfl

/-- Definitional characterization of `lineSquares` for difference toroidal diagonals. -/
theorem lineSquares_torSub (n : ℕ) (d : Fin n) :
    lineSquares n (.torSub, d) = Finset.univ.filter fun p : Board n => p.1 - p.2 = d := by rfl

@[simp, grind =]
theorem mem_lineSquares_row {n : ℕ} {r : Fin n} {p : Board n} :
    p ∈ lineSquares n (.row, r) ↔ p.1 = r := by
  simp [lineSquares_row]

@[simp, grind =]
theorem mem_lineSquares_col {n : ℕ} {c : Fin n} {p : Board n} :
    p ∈ lineSquares n (.col, c) ↔ p.2 = c := by
  simp [lineSquares_col]

@[simp, grind =]
theorem mem_lineSquares_torAdd {n : ℕ} {s : Fin n} {p : Board n} :
    p ∈ lineSquares n (.torAdd, s) ↔ p.1 + p.2 = s := by
  simp [lineSquares_torAdd]

@[simp, grind =]
theorem mem_lineSquares_torSub {n : ℕ} {d : Fin n} {p : Board n} :
    p ∈ lineSquares n (.torSub, d) ↔ p.1 - p.2 = d := by
  simp [lineSquares_torSub]

/-- The four lines passing through square `p`. -/
def linesOfSquare {n : ℕ} (p : Board n) : Finset (Line n) :=
  {(.row, p.1), (.col, p.2), (.torAdd, p.1 + p.2), (.torSub, p.1 - p.2)}

/-- Definitional unfolding of `linesOfSquare`. -/
theorem linesOfSquare_def {n : ℕ} (p : Board n) :
    linesOfSquare p =
      {(.row, p.1), (.col, p.2), (.torAdd, p.1 + p.2), (.torSub, p.1 - p.2)} := by rfl

@[simp, grind =]
theorem mem_linesOfSquare_iff {n : ℕ} {p : Board n} {ℓ : Line n} :
    ℓ ∈ linesOfSquare p ↔
      ℓ = (.row, p.1) ∨ ℓ = (.col, p.2) ∨ ℓ = (.torAdd, p.1 + p.2) ∨
        ℓ = (.torSub, p.1 - p.2) := by
  simp [linesOfSquare]

/-- Membership in `lineSquares n ℓ` expressed as a disjunction over the four line kinds. -/
theorem mem_lineSquares_iff {n : ℕ} {ℓ : Line n} {p : Board n} :
    p ∈ lineSquares n ℓ ↔
      ℓ = (.row, p.1) ∨ ℓ = (.col, p.2) ∨ ℓ = (.torAdd, p.1 + p.2) ∨
        ℓ = (.torSub, p.1 - p.2) := by
  rcases ℓ with ⟨k, i⟩
  cases k <;> simp [eq_comm]

/-- Dual membership bridge between `lineSquares` and `linesOfSquare`. -/
theorem mem_lineSquares_iff_mem_linesOfSquare {n : ℕ} {ℓ : Line n} {p : Board n} :
    p ∈ lineSquares n ℓ ↔ ℓ ∈ linesOfSquare p := by
  rw [mem_lineSquares_iff, mem_linesOfSquare_iff]

/-- Two squares share a toroidal line if they share a row, column, or toroidal diagonal. -/
def ShareLine {n : ℕ} (p q : Board n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2

/-- Decidable instance for `ShareLine`. -/
instance instDecidableRelShareLine {n : ℕ} : DecidableRel (@ShareLine n) :=
  fun p q => inferInstanceAs (Decidable
    (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2))

/-- Definitional unfolding of `ShareLine`. -/
theorem shareLine_def {n : ℕ} (p q : Board n) :
    ShareLine p q ↔ p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2 :=
  Iff.rfl

/-- Definitional characterization of `ShareLine`. -/
theorem shareLine_iff {n : ℕ} (p q : Board n) :
    ShareLine p q ↔ p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2 :=
  Iff.rfl

@[simp]
theorem shareLine_refl {n : ℕ} (p : Board n) : ShareLine p p := Or.inl rfl

/-- Symmetry of `ShareLine`. -/
theorem shareLine_symm {n : ℕ} {p q : Board n} (h : ShareLine p q) : ShareLine q p := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- Commutativity of `ShareLine`. -/
theorem shareLine_comm {n : ℕ} (p q : Board n) : ShareLine p q ↔ ShareLine q p :=
  ⟨shareLine_symm, shareLine_symm⟩

/-- Two squares share a non-toroidal diagonal. -/
def ShareDiag {n : ℕ} (p q : Board n) : Prop :=
  (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2 ∨ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2

/-- Decidable instance for `ShareDiag`. -/
instance instDecidableRelShareDiag {n : ℕ} : DecidableRel (@ShareDiag n) :=
  fun p q => inferInstanceAs (Decidable
    ((p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2 ∨ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2))

/-- Definitional unfolding of `ShareDiag`. -/
theorem shareDiag_def {n : ℕ} (p q : Board n) :
    ShareDiag p q ↔ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2 ∨ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 :=
  Iff.rfl

/-- Equivalence characterization of `ShareDiag`. -/
theorem shareDiag_iff {n : ℕ} (p q : Board n) :
    ShareDiag p q ↔ (p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2 ∨ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 :=
  Iff.rfl

@[simp]
theorem shareDiag_refl {n : ℕ} (p : Board n) : ShareDiag p p := Or.inl rfl

/-- Symmetry of `ShareDiag`. -/
theorem shareDiag_symm {n : ℕ} {p q : Board n} (h : ShareDiag p q) : ShareDiag q p := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Commutativity of `ShareDiag`. -/
theorem shareDiag_comm {n : ℕ} (p q : Board n) : ShareDiag p q ↔ ShareDiag q p :=
  ⟨shareDiag_symm, shareDiag_symm⟩

/-- Two squares share a classical (non-toroidal) queen line. -/
def ShareNonToroidalLine {n : ℕ} (p q : Board n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ ShareDiag p q

/-- Decidable instance for `ShareNonToroidalLine`. -/
instance instDecidableRelShareNonToroidalLine {n : ℕ} : DecidableRel (@ShareNonToroidalLine n) :=
  fun p q => inferInstanceAs (Decidable (p.1 = q.1 ∨ p.2 = q.2 ∨ ShareDiag p q))

/-- Definitional unfolding of `ShareNonToroidalLine`. -/
theorem shareNonToroidalLine_def {n : ℕ} (p q : Board n) :
    ShareNonToroidalLine p q ↔ p.1 = q.1 ∨ p.2 = q.2 ∨ ShareDiag p q := Iff.rfl

/-- Equivalence characterization of `ShareNonToroidalLine`. -/
theorem shareNonToroidalLine_iff {n : ℕ} (p q : Board n) :
    ShareNonToroidalLine p q ↔ p.1 = q.1 ∨ p.2 = q.2 ∨ ShareDiag p q := Iff.rfl

@[simp]
theorem shareNonToroidalLine_refl {n : ℕ} (p : Board n) : ShareNonToroidalLine p p := Or.inl rfl

/-- Symmetry of `ShareNonToroidalLine`. -/
theorem shareNonToroidalLine_symm {n : ℕ} {p q : Board n} (h : ShareNonToroidalLine p q) :
    ShareNonToroidalLine q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (shareDiag_symm h))

/-- Commutativity of `ShareNonToroidalLine`. -/
theorem shareNonToroidalLine_comm {n : ℕ} (p q : Board n) :
    ShareNonToroidalLine p q ↔ ShareNonToroidalLine q p :=
  ⟨shareNonToroidalLine_symm, shareNonToroidalLine_symm⟩

/-! ### Diagonals and Far Diagonals -/

/-- The non-toroidal sum diagonal passing through `p`. -/
def diag1 {n : ℕ} (p : Board n) : Finset (Board n) :=
  Finset.univ.filter fun q : Board n => (q.1 : ℤ) + q.2 = (p.1 : ℤ) + p.2

/-- The non-toroidal difference diagonal passing through `p`. -/
def diag2 {n : ℕ} (p : Board n) : Finset (Board n) :=
  Finset.univ.filter fun q : Board n => (q.1 : ℤ) - q.2 = (p.1 : ℤ) - p.2

/-- The toroidal sum diagonal passing through `p`. -/
def torDiag1 {n : ℕ} (p : Board n) : Finset (Board n) :=
  lineSquares n (.torAdd, p.1 + p.2)

/-- The toroidal difference diagonal passing through `p`. -/
def torDiag2 {n : ℕ} (p : Board n) : Finset (Board n) :=
  lineSquares n (.torSub, p.1 - p.2)

/-- The far sum diagonal passing through `p`: $\ell^{\mathrm{far}}_1(p) =
\ell^{\mathrm{tor}}_1(p) \setminus \ell_1(p)$. -/
def farDiag1 {n : ℕ} (p : Board n) : Finset (Board n) :=
  torDiag1 p \ diag1 p

/-- The far difference diagonal passing through `p`: $\ell^{\mathrm{far}}_2(p) =
\ell^{\mathrm{tor}}_2(p) \setminus \ell_2(p)$. -/
def farDiag2 {n : ℕ} (p : Board n) : Finset (Board n) :=
  torDiag2 p \ diag2 p

/-- Definitional unfolding of `diag1`. -/
theorem diag1_def {n : ℕ} (p : Board n) :
    diag1 p = Finset.univ.filter fun q : Board n => (q.1 : ℤ) + q.2 = (p.1 : ℤ) + p.2 := by rfl

/-- Definitional unfolding of `diag2`. -/
theorem diag2_def {n : ℕ} (p : Board n) :
    diag2 p = Finset.univ.filter fun q : Board n => (q.1 : ℤ) - q.2 = (p.1 : ℤ) - p.2 := by rfl

/-- Definitional unfolding of `torDiag1`. -/
theorem torDiag1_def {n : ℕ} (p : Board n) :
    torDiag1 p = lineSquares n (.torAdd, p.1 + p.2) := by rfl

/-- Definitional unfolding of `torDiag2`. -/
theorem torDiag2_def {n : ℕ} (p : Board n) :
    torDiag2 p = lineSquares n (.torSub, p.1 - p.2) := by rfl

/-- Definitional unfolding of `farDiag1`. -/
theorem farDiag1_def {n : ℕ} (p : Board n) : farDiag1 p = torDiag1 p \ diag1 p := by rfl

/-- Definitional unfolding of `farDiag2`. -/
theorem farDiag2_def {n : ℕ} (p : Board n) : farDiag2 p = torDiag2 p \ diag2 p := by rfl

@[simp, grind =]
theorem mem_diag1_iff {n : ℕ} {p q : Board n} :
    q ∈ diag1 p ↔ (q.1 : ℤ) + q.2 = (p.1 : ℤ) + p.2 := by simp [diag1]

@[simp, grind =]
theorem mem_diag2_iff {n : ℕ} {p q : Board n} :
    q ∈ diag2 p ↔ (q.1 : ℤ) - q.2 = (p.1 : ℤ) - p.2 := by simp [diag2]

@[simp, grind =]
theorem mem_torDiag1_iff {n : ℕ} {p q : Board n} :
    q ∈ torDiag1 p ↔ q.1 + q.2 = p.1 + p.2 := by simp [torDiag1]

@[simp, grind =]
theorem mem_torDiag2_iff {n : ℕ} {p q : Board n} :
    q ∈ torDiag2 p ↔ q.1 - q.2 = p.1 - p.2 := by simp [torDiag2]

@[simp, grind =]
theorem mem_farDiag1_iff {n : ℕ} {p q : Board n} :
    q ∈ farDiag1 p ↔ q.1 + q.2 = p.1 + p.2 ∧ (q.1 : ℤ) + q.2 ≠ (p.1 : ℤ) + p.2 := by
  simp [farDiag1]

@[simp, grind =]
theorem mem_farDiag2_iff {n : ℕ} {p q : Board n} :
    q ∈ farDiag2 p ↔ q.1 - q.2 = p.1 - p.2 ∧ (q.1 : ℤ) - q.2 ≠ (p.1 : ℤ) - p.2 := by
  simp [farDiag2]

/-- Every square lies on its own non-toroidal sum diagonal. -/
theorem self_mem_diag1 {n : ℕ} (p : Board n) : p ∈ diag1 p := by simp
/-- Every square lies on its own non-toroidal difference diagonal. -/
theorem self_mem_diag2 {n : ℕ} (p : Board n) : p ∈ diag2 p := by simp
/-- Every square lies on its own toroidal sum diagonal. -/
theorem self_mem_torDiag1 {n : ℕ} (p : Board n) : p ∈ torDiag1 p := by simp
/-- Every square lies on its own toroidal difference diagonal. -/
theorem self_mem_torDiag2 {n : ℕ} (p : Board n) : p ∈ torDiag2 p := by simp

/-- Every non-toroidal sum diagonal is a subset of the corresponding toroidal sum diagonal. -/
theorem diag1_subset_torDiag1 {n : ℕ} (p : Board n) : diag1 p ⊆ torDiag1 p := by
  intro q hq; rw [mem_diag1_iff] at hq; rw [mem_torDiag1_iff]
  have : NeZero n := ⟨Nat.ne_of_gt p.1.pos⟩
  have hnat : q.1.val + q.2.val = p.1.val + p.2.val := by omega
  exact Fin.ext (by simp [Fin.val_add, hnat])

/-- Every non-toroidal difference diagonal is a subset of its toroidal counterpart. -/
theorem diag2_subset_torDiag2 {n : ℕ} (p : Board n) : diag2 p ⊆ torDiag2 p := by
  intro q hq; rw [mem_diag2_iff] at hq; rw [mem_torDiag2_iff]
  have : NeZero n := ⟨Nat.ne_of_gt p.1.pos⟩
  have hnat : q.1.val + p.2.val = p.1.val + q.2.val := by omega
  exact sub_eq_sub_iff_add_eq_add.mpr (Fin.ext (by simp [Fin.val_add, hnat]))

/-- Every far sum diagonal is a subset of the toroidal sum diagonal. -/
theorem farDiag1_subset_torDiag1 {n : ℕ} (p : Board n) : farDiag1 p ⊆ torDiag1 p :=
  Finset.sdiff_subset

/-- Every far difference diagonal is a subset of the toroidal difference diagonal. -/
theorem farDiag2_subset_torDiag2 {n : ℕ} (p : Board n) : farDiag2 p ⊆ torDiag2 p :=
  Finset.sdiff_subset

/-- Non-toroidal and far sum diagonals are disjoint. -/
theorem disjoint_diag1_farDiag1 {n : ℕ} (p : Board n) : Disjoint (diag1 p) (farDiag1 p) :=
  disjoint_sdiff_self_right

/-- Non-toroidal and far difference diagonals are disjoint. -/
theorem disjoint_diag2_farDiag2 {n : ℕ} (p : Board n) : Disjoint (diag2 p) (farDiag2 p) :=
  disjoint_sdiff_self_right

/-- Union decomposition of a toroidal sum diagonal into non-toroidal and far parts. -/
theorem diag1_union_farDiag1 {n : ℕ} (p : Board n) : diag1 p ∪ farDiag1 p = torDiag1 p :=
  Finset.union_sdiff_of_subset (diag1_subset_torDiag1 p)

/-- Union decomposition of a toroidal difference diagonal into non-toroidal and far parts. -/
theorem diag2_union_farDiag2 {n : ℕ} (p : Board n) : diag2 p ∪ farDiag2 p = torDiag2 p :=
  Finset.union_sdiff_of_subset (diag2_subset_torDiag2 p)

/-! ### Configurations and Counts -/

/-- A subset $Q \subseteq [n]^2$ is a partial $n$-queens configuration if no two distinct
elements share a row, column, or non-toroidal diagonal. -/
def IsPartialNQueens (n : ℕ) (Q : Finset (Board n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareNonToroidalLine p q

/-- Decidable instance for `IsPartialNQueens`. -/
instance instDecidablePredIsPartialNQueens (n : ℕ) : DecidablePred (IsPartialNQueens n) :=
  fun Q => inferInstanceAs
    (Decidable (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareNonToroidalLine p q))

/-- Definitional unfolding of `IsPartialNQueens`. -/
theorem isPartialNQueens_def (n : ℕ) (Q : Finset (Board n)) :
    IsPartialNQueens n Q ↔ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareNonToroidalLine p q := Iff.rfl

/-- Equivalence characterization of `IsPartialNQueens`. -/
theorem isPartialNQueens_iff {n : ℕ} {Q : Finset (Board n)} :
    IsPartialNQueens n Q ↔ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareNonToroidalLine p q := Iff.rfl

@[simp]
theorem isPartialNQueens_empty (n : ℕ) : IsPartialNQueens n ∅ := by
  simp [isPartialNQueens_iff]

@[simp]
theorem isPartialNQueens_singleton (n : ℕ) (p : Board n) : IsPartialNQueens n {p} := by
  intro q hq r hr hne
  simp only [Finset.mem_singleton] at hq hr
  exact absurd (hq.trans hr.symm) hne

/-- Downward closure of `IsPartialNQueens` under subsets. -/
theorem IsPartialNQueens.subset {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (h : IsPartialNQueens n Q₂) (hsub : Q₁ ⊆ Q₂) : IsPartialNQueens n Q₁ :=
  fun p hp q hq hne => h p (hsub hp) q (hsub hq) hne

/-- Erasing a queen preserves `IsPartialNQueens`. -/
theorem IsPartialNQueens.erase {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialNQueens n Q) (p : Board n) : IsPartialNQueens n (Q.erase p) :=
  h.subset (Finset.erase_subset p Q)

/-- Inserting a non-attacked queen preserves `IsPartialNQueens`. -/
theorem IsPartialNQueens.insert {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialNQueens n Q) {p : Board n}
    (hp : ∀ q ∈ Q, q ≠ p → ¬ShareNonToroidalLine p q) :
    IsPartialNQueens n (insert p Q) := by
  intro u hu v hv hne
  simp only [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl hne
  · exact hp v hv hne.symm
  · exact fun hshare => hp u hu hne (shareNonToroidalLine_symm hshare)
  · exact h u hu v hv hne

/-- A complete $n$-queens configuration is a partial $n$-queens configuration of size $n$. -/
def IsNQueensConfig (n : ℕ) (Q : Finset (Board n)) : Prop :=
  IsPartialNQueens n Q ∧ Q.card = n

/-- Decidable instance for `IsNQueensConfig`. -/
instance instDecidablePredIsNQueensConfig (n : ℕ) : DecidablePred (IsNQueensConfig n) :=
  fun Q => inferInstanceAs (Decidable (IsPartialNQueens n Q ∧ Q.card = n))

/-- Definitional unfolding of `IsNQueensConfig`. -/
theorem isNQueensConfig_def (n : ℕ) (Q : Finset (Board n)) :
    IsNQueensConfig n Q ↔ IsPartialNQueens n Q ∧ Q.card = n := Iff.rfl

@[simp]
theorem isNQueensConfig_iff {n : ℕ} {Q : Finset (Board n)} :
    IsNQueensConfig n Q ↔ IsPartialNQueens n Q ∧ Q.card = n := Iff.rfl

/-- A complete $n$-queens configuration is partial. -/
theorem IsNQueensConfig.isPartialNQueens {n : ℕ} {Q : Finset (Board n)}
    (h : IsNQueensConfig n Q) : IsPartialNQueens n Q := h.1

/-- A complete $n$-queens configuration has cardinality $n$. -/
theorem IsNQueensConfig.card_eq {n : ℕ} {Q : Finset (Board n)}
    (h : IsNQueensConfig n Q) : Q.card = n := h.2

/-- A subset $Q \subseteq [n]^2$ is a partial toroidal $n$-queens configuration if no two
distinct elements share a row, column, or toroidal diagonal. -/
def IsPartialToroidalNQueens (n : ℕ) (Q : Finset (Board n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareLine p q

/-- Decidable instance for `IsPartialToroidalNQueens`. -/
instance instDecidablePredIsPartialToroidalNQueens (n : ℕ) :
    DecidablePred (IsPartialToroidalNQueens n) :=
  fun Q => inferInstanceAs (Decidable (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareLine p q))

/-- Definitional unfolding of `IsPartialToroidalNQueens`. -/
theorem isPartialToroidalNQueens_def (n : ℕ) (Q : Finset (Board n)) :
    IsPartialToroidalNQueens n Q ↔ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareLine p q := Iff.rfl

/-- Equivalence characterization of `IsPartialToroidalNQueens`. -/
theorem isPartialToroidalNQueens_iff {n : ℕ} {Q : Finset (Board n)} :
    IsPartialToroidalNQueens n Q ↔ ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareLine p q := Iff.rfl

@[simp]
theorem isPartialToroidalNQueens_empty (n : ℕ) : IsPartialToroidalNQueens n ∅ := by
  simp [isPartialToroidalNQueens_iff]

/-- Downward closure of `IsPartialToroidalNQueens` under subsets. -/
theorem IsPartialToroidalNQueens.subset {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q₂) (hsub : Q₁ ⊆ Q₂) : IsPartialToroidalNQueens n Q₁ :=
  fun p hp q hq hne => h p (hsub hp) q (hsub hq) hne

/-- Erasing a queen preserves `IsPartialToroidalNQueens`. -/
theorem IsPartialToroidalNQueens.erase {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q) (p : Board n) : IsPartialToroidalNQueens n (Q.erase p) :=
  h.subset (Finset.erase_subset p Q)

/-- Inserting a square sharing no toroidal line with `Q` preserves `IsPartialToroidalNQueens`. -/
theorem IsPartialToroidalNQueens.insert {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q) {p : Board n}
    (hp : ∀ q ∈ Q, q ≠ p → ¬ShareLine p q) :
    IsPartialToroidalNQueens n (insert p Q) := by
  intro u hu v hv hne
  simp only [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl hne
  · exact hp v hv hne.symm
  · exact fun hshare => hp u hu hne (shareLine_symm hshare)
  · exact h u hu v hv hne

/-- The number $\mathcal{Q}(n)$ of $n$-queens configurations. -/
def queenCount (n : ℕ) : ℕ :=
  Fintype.card {Q : Finset (Board n) // IsNQueensConfig n Q}

/-- Definitional unfolding of `queenCount`. -/
theorem queenCount_def (n : ℕ) :
    queenCount n = Fintype.card {Q : Finset (Board n) // IsNQueensConfig n Q} := by rfl

/-! ### Available Positions, Absorbers, Safe Absorbers, and Balance -/

/-- The set of available squares $\mathcal{A}(Q)$: squares not sharing a row, column, or
toroidal diagonal with any queen in $Q$. -/
def availablePositions {n : ℕ} (Q : Finset (Board n)) : Finset (Board n) :=
  Finset.univ.filter fun p : Board n => ∀ q ∈ Q, ¬ShareLine p q

/-- Definitional unfolding of `availablePositions`. -/
theorem availablePositions_def {n : ℕ} (Q : Finset (Board n)) :
    availablePositions Q = Finset.univ.filter fun p : Board n => ∀ q ∈ Q, ¬ShareLine p q := by
  rfl

@[simp, grind =]
theorem mem_availablePositions_iff {n : ℕ} {Q : Finset (Board n)} {p : Board n} :
    p ∈ availablePositions Q ↔ ∀ q ∈ Q, ¬ShareLine p q := by simp [availablePositions]

@[simp]
theorem availablePositions_empty (n : ℕ) :
    availablePositions (∅ : Finset (Board n)) = Finset.univ := by ext p; simp

/-- The number $S_\ell(Q)$ of available squares for `Q` along line `ℓ`. -/
def availableCountOnLine {n : ℕ} (Q : Finset (Board n)) (ℓ : Line n) : ℕ :=
  (lineSquares n ℓ ∩ availablePositions Q).card

/-- Definitional unfolding of `availableCountOnLine`. -/
theorem availableCountOnLine_def {n : ℕ} (Q : Finset (Board n)) (ℓ : Line n) :
    availableCountOnLine Q ℓ = (lineSquares n ℓ ∩ availablePositions Q).card := by rfl

/-- The set $\mathcal{B}_Q(r, c)$ of absorbers for `(r, c)` in `Q`: queens `(x, y) ∈ Q`
such that `(x, y)` does not share a diagonal with `(r, c)` and none of the four non-toroidal
diagonals through `(r, y)` and `(x, c)` are occupied by `Q`. -/
def absorbers {n : ℕ} (Q : Finset (Board n)) (rc : Board n) : Finset (Board n) :=
  Q.filter fun xy : Board n =>
    ¬ShareDiag xy rc ∧
      Disjoint (diag1 (rc.1, xy.2)) Q ∧
      Disjoint (diag2 (rc.1, xy.2)) Q ∧
      Disjoint (diag1 (xy.1, rc.2)) Q ∧
      Disjoint (diag2 (xy.1, rc.2)) Q

/-- Definitional unfolding of `absorbers`. -/
theorem absorbers_def {n : ℕ} (Q : Finset (Board n)) (rc : Board n) :
    absorbers Q rc = Q.filter fun xy : Board n =>
      ¬ShareDiag xy rc ∧
        Disjoint (diag1 (rc.1, xy.2)) Q ∧
        Disjoint (diag2 (rc.1, xy.2)) Q ∧
        Disjoint (diag1 (xy.1, rc.2)) Q ∧
        Disjoint (diag2 (xy.1, rc.2)) Q := by rfl

@[simp, grind =]
theorem mem_absorbers_iff {n : ℕ} {Q : Finset (Board n)} {rc xy : Board n} :
    xy ∈ absorbers Q rc ↔
      xy ∈ Q ∧ ¬ShareDiag xy rc ∧
        Disjoint (diag1 (rc.1, xy.2)) Q ∧
        Disjoint (diag2 (rc.1, xy.2)) Q ∧
        Disjoint (diag1 (xy.1, rc.2)) Q ∧
        Disjoint (diag2 (xy.1, rc.2)) Q := by simp [absorbers]

/-- Absorbers for `(r, c)` in `Q` form a subset of `Q`. -/
theorem absorbers_subset {n : ℕ} (Q : Finset (Board n)) (rc : Board n) :
    absorbers Q rc ⊆ Q := Finset.filter_subset _ Q

/-- Predicate characterizing safe absorbers for `(r, c)` in a subset `R` of the board. -/
def IsSafeAbsorber {n : ℕ} (R : Finset (Board n)) (rc xy : Board n) : Prop :=
  xy ∈ R ∧ ¬ShareDiag xy rc ∧
    ∃ a₁ ∈ farDiag1 (rc.1, xy.2),
    ∃ a₂ ∈ farDiag2 (rc.1, xy.2),
    ∃ b₁ ∈ farDiag1 (xy.1, rc.2),
    ∃ b₂ ∈ farDiag2 (xy.1, rc.2),
      a₁ ∈ R ∧ a₂ ∈ R ∧ b₁ ∈ R ∧ b₂ ∈ R ∧
        ∀ z ∈ R, z ∉ ({xy, a₁, a₂, b₁, b₂} : Finset (Board n)) →
          ¬ShareLine z xy ∧ ¬ShareLine z a₁ ∧ ¬ShareLine z a₂ ∧
            ¬ShareLine z b₁ ∧ ¬ShareLine z b₂

/-- Definitional unfolding of `IsSafeAbsorber`. -/
theorem isSafeAbsorber_def {n : ℕ} (R : Finset (Board n)) (rc xy : Board n) :
    IsSafeAbsorber R rc xy ↔
      xy ∈ R ∧ ¬ShareDiag xy rc ∧
        ∃ a₁ ∈ farDiag1 (rc.1, xy.2),
        ∃ a₂ ∈ farDiag2 (rc.1, xy.2),
        ∃ b₁ ∈ farDiag1 (xy.1, rc.2),
        ∃ b₂ ∈ farDiag2 (xy.1, rc.2),
          a₁ ∈ R ∧ a₂ ∈ R ∧ b₁ ∈ R ∧ b₂ ∈ R ∧
            ∀ z ∈ R, z ∉ ({xy, a₁, a₂, b₁, b₂} : Finset (Board n)) →
              ¬ShareLine z xy ∧ ¬ShareLine z a₁ ∧ ¬ShareLine z a₂ ∧
                ¬ShareLine z b₁ ∧ ¬ShareLine z b₂ := Iff.rfl

/-- The set $\mathcal{S}_R(r, c)$ of safe absorbers for `(r, c)` in `R`. -/
noncomputable def safeAbsorbers {n : ℕ} (R : Finset (Board n)) (rc : Board n) :
    Finset (Board n) := by
  classical exact R.filter fun xy : Board n => IsSafeAbsorber R rc xy

/-- Definitional unfolding of `safeAbsorbers`. -/
theorem safeAbsorbers_def {n : ℕ} (R : Finset (Board n)) (rc : Board n) :
    safeAbsorbers R rc =
      @Finset.filter (Board n) (fun xy => IsSafeAbsorber R rc xy)
        (Classical.decPred _) R := by
  classical rfl

@[simp, grind =]
theorem mem_safeAbsorbers_iff {n : ℕ} {R : Finset (Board n)} {rc xy : Board n} :
    xy ∈ safeAbsorbers R rc ↔
      xy ∈ R ∧ ¬ShareDiag xy rc ∧
        ∃ a₁ ∈ farDiag1 (rc.1, xy.2),
        ∃ a₂ ∈ farDiag2 (rc.1, xy.2),
        ∃ b₁ ∈ farDiag1 (xy.1, rc.2),
        ∃ b₂ ∈ farDiag2 (xy.1, rc.2),
          a₁ ∈ R ∧ a₂ ∈ R ∧ b₁ ∈ R ∧ b₂ ∈ R ∧
            ∀ z ∈ R, z ∉ ({xy, a₁, a₂, b₁, b₂} : Finset (Board n)) →
              ¬ShareLine z xy ∧ ¬ShareLine z a₁ ∧ ¬ShareLine z a₂ ∧
                ¬ShareLine z b₁ ∧ ¬ShareLine z b₂ := by
  classical
  simp only [safeAbsorbers, Finset.mem_filter, isSafeAbsorber_def]
  tauto

/-- Safe absorbers for `(r, c)` in `R` form a subset of `R`. -/
theorem safeAbsorbers_subset {n : ℕ} (R : Finset (Board n)) (rc : Board n) :
    safeAbsorbers R rc ⊆ R := by
  intro xy hxy
  exact (mem_safeAbsorbers_iff.mp hxy).1

/-- A configuration $Q$ is $\ell$-absorbing (`IsAbsorbing n ℓ Q`) if every square $(r, c) \in [n]^2$
has at least $\ell$ absorbers in $Q$. -/
def IsAbsorbing (n : ℕ) (ℓ : ℝ) (Q : Finset (Board n)) : Prop :=
  ∀ rc : Board n, ℓ ≤ ((absorbers Q rc).card : ℝ)

/-- Definitional unfolding of `IsAbsorbing`. -/
theorem isAbsorbing_def (n : ℕ) (ℓ : ℝ) (Q : Finset (Board n)) :
    IsAbsorbing n ℓ Q ↔ ∀ rc : Board n, ℓ ≤ ((absorbers Q rc).card : ℝ) := Iff.rfl

@[simp]
theorem isAbsorbing_iff {n : ℕ} {ℓ : ℝ} {Q : Finset (Board n)} :
    IsAbsorbing n ℓ Q ↔ ∀ rc : Board n, ℓ ≤ ((absorbers Q rc).card : ℝ) := Iff.rfl

/-- A square $(x, y) \in [n]^2$ is balanced (`IsBalanced n xy`) if both far diagonals through
$(x, y)$ have cardinality at least $n / 10$. -/
def IsBalanced (n : ℕ) (xy : Board n) : Prop :=
  (n : ℝ) / 10 ≤ ((farDiag1 xy).card : ℝ) ∧ (n : ℝ) / 10 ≤ ((farDiag2 xy).card : ℝ)

/-- Definitional unfolding of `IsBalanced`. -/
theorem isBalanced_def (n : ℕ) (xy : Board n) :
    IsBalanced n xy ↔
      (n : ℝ) / 10 ≤ ((farDiag1 xy).card : ℝ) ∧ (n : ℝ) / 10 ≤ ((farDiag2 xy).card : ℝ) :=
  Iff.rfl

@[simp]
theorem isBalanced_iff {n : ℕ} {xy : Board n} :
    IsBalanced n xy ↔
      (n : ℝ) / 10 ≤ ((farDiag1 xy).card : ℝ) ∧ (n : ℝ) / 10 ≤ ((farDiag2 xy).card : ℝ) :=
  Iff.rfl

end Papers.arxiv_2105_11431
