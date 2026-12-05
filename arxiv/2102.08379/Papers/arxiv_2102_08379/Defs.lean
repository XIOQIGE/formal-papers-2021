module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials Consisting of
   Quadratic Factors with Roots Modulo Any Positive Integer", arXiv:2102.08379 (v1),
   https://arxiv.org/abs/2102.08379, DOI: https://doi.org/10.1080/00029890.2022.2005408.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Definitions and Rational-Root Obstruction for Quadratic-Factor Polynomials

Core definitions and basic API for integer polynomials of the form
`∏ i : Fin n, (X ^ 2 - C (a i))`, solvability modulo every positive integer, rational roots,
and the arithmetic conditions characterizing when roots exist modulo every positive integer,
from Bhawesh Mishra's `arXiv:2102.08379v1` (proved under standard Lean axioms).

## Main declarations

- `quadFactorPoly`: product of monic quadratic factors `X ^ 2 - C (a i)` without linear terms.
- `HasRootModPos`: solvability of `f.eval x ≡ 0 [ZMOD m]` for every positive integer `m`.
- `HasRationalRoot`: existence of a root of `f` in `ℚ`.
- `isSquare_intCast_rat_iff`: characterization of integer squares in `ℚ` via `ℤ`.
- `Theorem1ConditionOne`: existence of an odd-cardinality subset `T` whose product is a
  square and where every odd prime dividing `a j` (`j ∈ T`) has some `a i` (`i ≠ j`) as a
  quadratic residue modulo `p`.
- `Theorem1ConditionTwo`: existence of an index `i` with `a i = 8 * m + 1` for some `m ≠ 0`.
- `no_rational_root_of_squarefree_ne_one`: when each `a i` is square-free and `≠ 1`,
  `quadFactorPoly a` has no rational root.

## Source correspondence

- `quadFactorPoly`, `HasRootModPos`, `HasRationalRoot`, `Theorem1ConditionOne`, and
  `Theorem1ConditionTwo` formalize the objects and conditions in Section 1 (Introduction
  and the main theorem) of `Intersective_2.tex` (`arXiv:2102.08379v1`).
- `no_rational_root_of_squarefree_ne_one` formalizes the observation immediately following the
  main theorem in Section 1 (`Intersective_2.tex`, line 85).
-/

public section

namespace Papers.arxiv_2102_08379

/-- The integer polynomial `∏ i : Fin n, (X ^ 2 - C (a i))` formed from a family `a` of
constant terms. -/
noncomputable def quadFactorPoly {n : ℕ} (a : Fin n → ℤ) : Polynomial ℤ :=
  ∏ i : Fin n, (Polynomial.X ^ 2 - Polynomial.C (a i))

/-- Unfolding lemma for `quadFactorPoly`. -/
theorem quadFactorPoly_def {n : ℕ} (a : Fin n → ℤ) :
    quadFactorPoly a = ∏ i : Fin n, (Polynomial.X ^ 2 - Polynomial.C (a i)) := by
  rfl

/-- Evaluation of `quadFactorPoly a` at an integer `x`. -/
@[simp]
theorem quadFactorPoly_eval {n : ℕ} (a : Fin n → ℤ) (x : ℤ) :
    (quadFactorPoly a).eval x = ∏ i : Fin n, (x ^ 2 - a i) := by
  simp [quadFactorPoly_def, Polynomial.eval_prod]

/-- Explicit three-factor expansion of `quadFactorPoly ![a₀, a₁, a₂]`. -/
theorem quadFactorPoly_three (a₀ a₁ a₂ : ℤ) :
    quadFactorPoly ![a₀, a₁, a₂] =
      (Polynomial.X ^ 2 - Polynomial.C a₀) * (Polynomial.X ^ 2 - Polynomial.C a₁) *
        (Polynomial.X ^ 2 - Polynomial.C a₂) := by
  rw [quadFactorPoly_def, Fin.prod_univ_three]
  rfl

/-- Explicit five-factor expansion of `quadFactorPoly ![a₀, a₁, a₂, a₃, a₄]`. -/
theorem quadFactorPoly_five (a₀ a₁ a₂ a₃ a₄ : ℤ) :
    quadFactorPoly ![a₀, a₁, a₂, a₃, a₄] =
      (Polynomial.X ^ 2 - Polynomial.C a₀) * (Polynomial.X ^ 2 - Polynomial.C a₁) *
        (Polynomial.X ^ 2 - Polynomial.C a₂) * (Polynomial.X ^ 2 - Polynomial.C a₃) *
        (Polynomial.X ^ 2 - Polynomial.C a₄) := by
  rw [quadFactorPoly_def, Fin.prod_univ_five]
  rfl

/-- A polynomial `f : Polynomial ℤ` has roots modulo every positive integer. -/
def HasRootModPos (f : Polynomial ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD m]

/-- Unfolding lemma for `HasRootModPos`. -/
theorem HasRootModPos_def (f : Polynomial ℤ) :
    HasRootModPos f ↔ ∀ m : ℕ, 0 < m → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD m] :=
  Iff.rfl

/-- `HasRootModPos f` expressed in terms of divisibility `m ∣ f.eval x`. -/
theorem HasRootModPos_iff_dvd (f : Polynomial ℤ) :
    HasRootModPos f ↔ ∀ m : ℕ, 0 < m → ∃ x : ℤ, (m : ℤ) ∣ f.eval x := by
  simp only [HasRootModPos_def, Int.modEq_zero_iff_dvd]

private theorem aeval_intCast_zmod (m : ℕ) (x : ℤ) (f : Polynomial ℤ) :
    Polynomial.aeval (x : ZMod m) f = ((f.eval x : ℤ) : ZMod m) := by
  simp [Polynomial.aeval_def]

/-- `HasRootModPos f` expressed as existence of a root of `f` in `ZMod m` for every `m > 0`. -/
theorem HasRootModPos_iff_zmod (f : Polynomial ℤ) :
    HasRootModPos f ↔ ∀ m : ℕ, 0 < m → ∃ x : ZMod m, Polynomial.aeval x f = 0 := by
  rw [HasRootModPos_iff_dvd]
  refine forall₂_congr fun m _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod m), ?_⟩
    rw [aeval_intCast_zmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hx
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨x, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← aeval_intCast_zmod]
    exact hy

/-- A polynomial `f : Polynomial ℤ` has a root in `ℚ`. -/
def HasRationalRoot (f : Polynomial ℤ) : Prop :=
  ∃ x : ℚ, Polynomial.aeval x f = 0

/-- Unfolding lemma for `HasRationalRoot`. -/
theorem HasRationalRoot_def (f : Polynomial ℤ) :
    HasRationalRoot f ↔ ∃ x : ℚ, Polynomial.aeval x f = 0 :=
  Iff.rfl

/-- An integer is a square in `ℚ` if and only if it is a square in `ℤ`. -/
theorem isSquare_intCast_rat_iff (a : ℤ) : IsSquare (a : ℚ) ↔ IsSquare a :=
  Rat.isSquare_intCast_iff

/-- `quadFactorPoly a` has a rational root if and only if at least one `a i` is a square
in `ℤ`. -/
theorem quadFactorPoly_hasRationalRoot_iff {n : ℕ} (a : Fin n → ℤ) :
    HasRationalRoot (quadFactorPoly a) ↔ ∃ i : Fin n, IsSquare (a i) := by
  rw [HasRationalRoot_def]
  constructor
  · rintro ⟨x, hx⟩
    rw [quadFactorPoly_def, map_prod] at hx
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    simp only [eq_intCast, Polynomial.aeval_sub, map_pow, Polynomial.aeval_X,
      map_intCast] at hi
    refine ⟨i, (isSquare_intCast_rat_iff (a i)).mp ⟨x, ?_⟩⟩
    rw [← sq]
    exact (sub_eq_zero.mp hi).symm
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := (isSquare_intCast_rat_iff (a i)).mpr hi
    refine ⟨x, ?_⟩
    rw [quadFactorPoly_def, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [eq_intCast, Polynomial.aeval_sub, map_pow, Polynomial.aeval_X, map_intCast]
    rw [← sq] at hx
    rw [← hx, sub_self]

/-- Existence of an odd-cardinality subset `T` whose product is a square in `ℤ` and such that
every odd prime factor `p` of `a j` (`j ∈ T`) has some `a i` (`i ≠ j`) with Legendre symbol
`1` modulo `p`. -/
def Theorem1ConditionOne {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∃ T : Finset (Fin n), Odd T.card ∧ IsSquare (∏ j ∈ T, a j) ∧
    ∀ j ∈ T, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ a j →
      ∃ i : Fin n, i ≠ j ∧ legendreSym p (a i) = 1

/-- Unfolding lemma for `Theorem1ConditionOne`. -/
theorem theorem1ConditionOne_def {n : ℕ} (a : Fin n → ℤ) :
    Theorem1ConditionOne a ↔
      ∃ T : Finset (Fin n), Odd T.card ∧ IsSquare (∏ j ∈ T, a j) ∧
        ∀ j ∈ T, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ a j →
          ∃ i : Fin n, i ≠ j ∧ legendreSym p (a i) = 1 :=
  Iff.rfl

/-- Existence of an index `i` such that `a i = 8 * m + 1` for some nonzero integer `m`. -/
def Theorem1ConditionTwo {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1

/-- Unfolding lemma for `Theorem1ConditionTwo`. -/
theorem theorem1ConditionTwo_def {n : ℕ} (a : Fin n → ℤ) :
    Theorem1ConditionTwo a ↔ ∃ i : Fin n, ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1 :=
  Iff.rfl

/-- If every `a i` is square-free and different from `1`, then `quadFactorPoly a` has no
rational root. -/
theorem no_rational_root_of_squarefree_ne_one {n : ℕ} {a : Fin n → ℤ}
    (hsq : ∀ i, Squarefree (a i)) (hne1 : ∀ i, a i ≠ 1) :
    ¬ HasRationalRoot (quadFactorPoly a) := by
  rw [quadFactorPoly_hasRationalRoot_iff]
  rintro ⟨i, r, hr⟩
  have hu : IsUnit r := hsq i r (hr ▸ dvd_rfl)
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> exact hne1 i (by simpa using hr)

end Papers.arxiv_2102_08379
