module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, Gary Kochenberger,
   "Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions", arXiv:2107.11695,
   https://arxiv.org/abs/2107.11695. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Papers.arxiv_2107_11695.PenaltyBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Max 3-SAT to QUBO Transformation, Worked Example, and Algorithm 1

Formalization of Section 2 (`QUBO transformation of Max 3-SAT`), Subsection 2.1 (`Example`),
and Section 4 (`Solution Technique`, Algorithm 1) of Verma, Lewis, and Kochenberger,
*Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions* (`arXiv:2107.11695`).

## Main declarations

- `Papers.arxiv_2107_11695.ThreeClause`, `Papers.arxiv_2107_11695.ThreeClause.isSatisfied`,
  `Papers.arxiv_2107_11695.ThreeClause.rewardPoly`: 3-SAT clauses built on
  `BooleanFunction.Literal` and `BooleanFunction.evalClause`, together with the four explicit
  cubic reward polynomials `(i)–(iv)` from Section 2 and their exact truth-table equivalence.
- `Papers.arxiv_2107_11695.exampleClauses`, `Papers.arxiv_2107_11695.exampleQMatrix`,
  `Papers.arxiv_2107_11695.exampleOptVec`: complete formalization of the 4-variable, 4-clause
  example in Subsection 2.1, its algebraic expansion, its $5 \times 5$ upper-triangular QUBO
  matrix $Q$, and global optimality of $(0, 1, 1, 1, 0)$ with objective value $4$.
- `Papers.arxiv_2107_11695.Max3SATCubicDecomp`,
  `Papers.arxiv_2107_11695.compiledUpperTriangularQUBO`,
  `Papers.arxiv_2107_11695.algo1_max_qubo_iff_max_sat`: end-to-end compilation of a Max 3-SAT
  instance into an upper-triangular QUBO matrix on `Fin (n + k)` (Algorithm 1) and proof that
  maximizing the compiled QUBO recovers the maximum number of satisfied clauses.

## Source correspondence

- Section 2 (``, lines 128–150): four clause reward functions `(i)–(iv)`
  (lines 134–137), truth-table property, cubic sum objective $\sum_{i=1}^m g(X)_i$, and
  QUBO reduction with at most $n + m$ variables.
- Subsection 2.1 (`Example`, lines 151–183): 4-variable, 4-clause instance, simplified cubic
  objective (line 162), Rosenberg substitution with $M = 10$ (lines 166–169), $5 \times 5$
  upper-triangular matrix $Q$ (lines 174–180), and optimal solution $(0, 1, 1, 1, 0)$ with
  objective value $4$ (line 183).
- Section 4 (`Solution Technique`, Algorithm 1 ``, lines 223–251): complete QUBO
  assembly and exact optimality equivalence.

## Formalization Notes

None in this module; see `PenaltyBound.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11695

open PaperLib

/-! ### 3-SAT Clauses and Cubic Pseudo-Boolean Reward Functions -/

section ClauseRewards

/-- A 3-SAT clause on `n` Boolean variables consisting of three literals on pairwise distinct
variables. -/
@[ext]
structure ThreeClause (n : ℕ) where
  /-- First literal. -/
  l₁ : BooleanFunction.Literal n
  /-- Second literal. -/
  l₂ : BooleanFunction.Literal n
  /-- Third literal. -/
  l₃ : BooleanFunction.Literal n
  /-- Distinctness of the first and second literal variables. -/
  h₁₂ : l₁.var ≠ l₂.var
  /-- Distinctness of the first and third literal variables. -/
  h₁₃ : l₁.var ≠ l₃.var
  /-- Distinctness of the second and third literal variables. -/
  h₂₃ : l₂.var ≠ l₃.var

/-- Finite set of literals `{l₁, l₂, l₃}` of a `ThreeClause`. -/
def ThreeClause.toFinset {n : ℕ} (c : ThreeClause n) : Finset (BooleanFunction.Literal n) :=
  {c.l₁, c.l₂, c.l₃}

/-- Boolean satisfaction of a `ThreeClause` under `b : Fin n → Bool`, evaluated via
`BooleanFunction.evalClause`. -/
def ThreeClause.isSatisfied {n : ℕ} (c : ThreeClause n) (b : Fin n → Bool) : Bool :=
  BooleanFunction.evalClause c.toFinset b

/-- Characterization of `ThreeClause.isSatisfied` in terms of the three literals. -/
theorem ThreeClause.isSatisfied_eq_true_iff {n : ℕ} (c : ThreeClause n) (b : Fin n → Bool) :
    c.isSatisfied b = true ↔
      c.l₁.eval b = true ∨ c.l₂.eval b = true ∨ c.l₃.eval b = true := by
  rw [ThreeClause.isSatisfied, BooleanFunction.evalClause_eq_true_iff, ThreeClause.toFinset]
  simp

/-- Clause reward polynomial `(i)` (0 negations: `x_i ∨ x_j ∨ x_k`) from Section 2 (line 134). -/
def clauseRewardZeroNeg (xᵢ xⱼ xₖ : ℝ) : ℝ :=
  xᵢ + xⱼ + xₖ - xᵢ * xⱼ - xᵢ * xₖ - xⱼ * xₖ + xᵢ * xⱼ * xₖ

/-- Clause reward polynomial `(ii)` (1 negation: `x_i ∨ x_j ∨ ¬x_k`) from Section 2 (line 135). -/
def clauseRewardOneNeg (xᵢ xⱼ xₖ : ℝ) : ℝ :=
  1 - xₖ + xᵢ * xₖ + xⱼ * xₖ - xᵢ * xⱼ * xₖ

/-- Clause reward polynomial `(iii)` (2 negations: `x_i ∨ ¬x_j ∨ ¬x_k`) from Section 2
(line 136). -/
def clauseRewardTwoNeg (xᵢ xⱼ xₖ : ℝ) : ℝ :=
  1 - xⱼ * xₖ + xᵢ * xⱼ * xₖ

/-- Clause reward polynomial `(iv)` (3 negations: `¬x_i ∨ ¬x_j ∨ ¬x_k`) from Section 2
(line 137). -/
def clauseRewardThreeNeg (xᵢ xⱼ xₖ : ℝ) : ℝ :=
  1 - xᵢ * xⱼ * xₖ

/-- Multilinear indicator `1 - x_v` for a positive literal and `x_v` for a negated literal,
vanishing precisely when the literal is satisfied. -/
def litUnsatPoly {n : ℕ} (l : BooleanFunction.Literal n) (x : Fin n → ℝ) : ℝ :=
  if l.polarity then 1 - x l.var else x l.var

/-- Unified multilinear cubic reward polynomial `1 - ∏_{r=1}^3 litUnsatPoly l_r x` for a
3-SAT clause. -/
def ThreeClause.rewardPoly {n : ℕ} (c : ThreeClause n) (x : Fin n → ℝ) : ℝ :=
  1 - litUnsatPoly c.l₁ x * litUnsatPoly c.l₂ x * litUnsatPoly c.l₃ x

/-- Definitional unfolding of `ThreeClause.rewardPoly`. -/
lemma ThreeClause.rewardPoly_def {n : ℕ} (c : ThreeClause n) (x : Fin n → ℝ) :
    c.rewardPoly x = 1 - litUnsatPoly c.l₁ x * litUnsatPoly c.l₂ x * litUnsatPoly c.l₃ x := rfl

/-- Case `(i)` (0 negations): `ThreeClause.rewardPoly` matches `clauseRewardZeroNeg`. -/
theorem ThreeClause.rewardPoly_eq_zeroNeg {n : ℕ} (c : ThreeClause n)
    (hp₁ : c.l₁.polarity = true) (hp₂ : c.l₂.polarity = true) (hp₃ : c.l₃.polarity = true)
    (x : Fin n → ℝ) :
    c.rewardPoly x = clauseRewardZeroNeg (x c.l₁.var) (x c.l₂.var) (x c.l₃.var) := by
  simp only [ThreeClause.rewardPoly_def, litUnsatPoly, hp₁, hp₂, hp₃, ↓reduceIte,
    clauseRewardZeroNeg]
  ring

/-- Case `(ii)` (1 negation on the third literal): `ThreeClause.rewardPoly` matches
`clauseRewardOneNeg`. -/
theorem ThreeClause.rewardPoly_eq_oneNeg {n : ℕ} (c : ThreeClause n)
    (hp₁ : c.l₁.polarity = true) (hp₂ : c.l₂.polarity = true) (hp₃ : c.l₃.polarity = false)
    (x : Fin n → ℝ) :
    c.rewardPoly x = clauseRewardOneNeg (x c.l₁.var) (x c.l₂.var) (x c.l₃.var) := by
  simp only [ThreeClause.rewardPoly_def, litUnsatPoly, hp₁, hp₂, hp₃, ↓reduceIte,
    Bool.false_eq_true, clauseRewardOneNeg]
  ring

/-- Case `(iii)` (2 negations on the second and third literals): `ThreeClause.rewardPoly` matches
`clauseRewardTwoNeg`. -/
theorem ThreeClause.rewardPoly_eq_twoNeg {n : ℕ} (c : ThreeClause n)
    (hp₁ : c.l₁.polarity = true) (hp₂ : c.l₂.polarity = false) (hp₃ : c.l₃.polarity = false)
    (x : Fin n → ℝ) :
    c.rewardPoly x = clauseRewardTwoNeg (x c.l₁.var) (x c.l₂.var) (x c.l₃.var) := by
  simp only [ThreeClause.rewardPoly_def, litUnsatPoly, hp₁, hp₂, hp₃, ↓reduceIte,
    Bool.false_eq_true, clauseRewardTwoNeg]
  ring

/-- Case `(iv)` (3 negations): `ThreeClause.rewardPoly` matches `clauseRewardThreeNeg`. -/
theorem ThreeClause.rewardPoly_eq_threeNeg {n : ℕ} (c : ThreeClause n)
    (hp₁ : c.l₁.polarity = false) (hp₂ : c.l₂.polarity = false) (hp₃ : c.l₃.polarity = false)
    (x : Fin n → ℝ) :
    c.rewardPoly x = clauseRewardThreeNeg (x c.l₁.var) (x c.l₂.var) (x c.l₃.var) := by
  simp only [ThreeClause.rewardPoly_def, litUnsatPoly, hp₁, hp₂, hp₃,
    Bool.false_eq_true, ↓reduceIte, clauseRewardThreeNeg]

/-- Canonical `{0, 1}` real indicator vector `boolToRealVec b i = if b i then 1 else 0` of a
Boolean assignment `b : Fin n → Bool`. -/
def boolToRealVec {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if b i then 1 else 0

/-- `boolToRealVec b` is always a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_boolToRealVec {n : ℕ} (b : Fin n → Bool) :
    UnitCommitment.IsBinaryVec (boolToRealVec b) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    dsimp only [boolToRealVec]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Recover a Boolean assignment `Fin n → Bool` from any binary real vector `x ∈ {0, 1}^n`. -/
noncomputable def realToBoolVec {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool := by
  classical exact fun i ↦ decide (x i = 1)

/-- Round-trip property `boolToRealVec (realToBoolVec x) = x` for binary vectors `x`. -/
theorem boolToRealVec_realToBoolVec {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    boolToRealVec (realToBoolVec x) = x := by
  classical
  ext i
  rcases (UnitCommitment.isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [boolToRealVec, realToBoolVec, h0]
  · simp [boolToRealVec, realToBoolVec, h1]

/-- Round-trip property `realToBoolVec (boolToRealVec b) = b` for Boolean assignments `b`. -/
@[simp]
theorem realToBoolVec_boolToRealVec {n : ℕ} (b : Fin n → Bool) :
    realToBoolVec (boolToRealVec b) = b := by
  classical
  ext i
  cases hb : b i <;> simp [boolToRealVec, realToBoolVec, hb]

/-- Evaluation of `litUnsatPoly` on `boolToRealVec b`: `0` when the literal is satisfied, `1`
otherwise. -/
theorem litUnsatPoly_boolToRealVec {n : ℕ} (l : BooleanFunction.Literal n) (b : Fin n → Bool) :
    litUnsatPoly l (boolToRealVec b) = if l.eval b then 0 else 1 := by
  dsimp only [litUnsatPoly, boolToRealVec]
  rw [BooleanFunction.Literal.eval_def]
  cases hp : l.polarity <;> cases hb : b l.var <;> simp

/-- **Truth-Table Correctness of Clause Reward Polynomials**: for every 3-SAT clause `c` and
Boolean assignment `b`, `c.rewardPoly (boolToRealVec b)` equals `1` if `c` is satisfied and `0`
otherwise. -/
theorem ThreeClause.rewardPoly_boolToRealVec {n : ℕ} (c : ThreeClause n) (b : Fin n → Bool) :
    c.rewardPoly (boolToRealVec b) = if c.isSatisfied b then 1 else 0 := by
  rw [ThreeClause.rewardPoly_def, litUnsatPoly_boolToRealVec, litUnsatPoly_boolToRealVec,
    litUnsatPoly_boolToRealVec]
  by_cases hsat : c.isSatisfied b = true
  · rw [hsat]
    simp only [↓reduceIte]
    rcases (c.isSatisfied_eq_true_iff b).mp hsat with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · have hfalse : c.isSatisfied b = false := Bool.eq_false_iff.mpr hsat
    rw [hfalse]
    have hnot : ¬ (c.l₁.eval b = true ∨ c.l₂.eval b = true ∨ c.l₃.eval b = true) :=
      fun h ↦ hsat ((c.isSatisfied_eq_true_iff b).mpr h)
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have e1 : c.l₁.eval b = false := Bool.eq_false_iff.mpr h1
    have e2 : c.l₂.eval b = false := Bool.eq_false_iff.mpr h2
    have e3 : c.l₃.eval b = false := Bool.eq_false_iff.mpr h3
    simp [e1, e2, e3]

/-- Number of clauses in `Φ : List (ThreeClause n)` satisfied by `b : Fin n → Bool`. -/
def satisfiedClauseCount {n : ℕ} (Φ : List (ThreeClause n)) (b : Fin n → Bool) : ℕ :=
  (Φ.filter fun c ↦ c.isSatisfied b).length

/-- `satisfiedClauseCount` never exceeds `Φ.length`. -/
theorem satisfiedClauseCount_le_length {n : ℕ} (Φ : List (ThreeClause n)) (b : Fin n → Bool) :
    satisfiedClauseCount Φ b ≤ Φ.length :=
  List.length_filter_le _ _

/-- **Max 3-SAT Pseudo-Boolean Objective Identity**: the sum of clause reward polynomials over all
`m = Φ.length` clauses evaluated at `boolToRealVec b` equals the number of satisfied clauses. -/
theorem sum_rewardPoly_boolToRealVec {n : ℕ} (Φ : List (ThreeClause n)) (b : Fin n → Bool) :
    (∑ i : Fin Φ.length, (Φ[i]).rewardPoly (boolToRealVec b)) =
      (satisfiedClauseCount Φ b : ℝ) := by
  induction Φ with
  | nil => simp [satisfiedClauseCount]
  | cons c cs ih =>
    have h1 : (∑ i : Fin (c :: cs).length, (c :: cs)[i].rewardPoly (boolToRealVec b)) =
        ∑ i : Fin (cs.length + 1), (c :: cs)[i.1].rewardPoly (boolToRealVec b) := rfl
    rw [h1, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ThreeClause.rewardPoly_boolToRealVec]
    change (if c.isSatisfied b = true then 1 else 0) +
        ∑ i : Fin cs.length, cs[i].rewardPoly (boolToRealVec b) =
      ↑(satisfiedClauseCount (c :: cs) b)
    rw [ih]
    simp only [satisfiedClauseCount, List.filter_cons]
    cases hsat : c.isSatisfied b
    · simp
    · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

end ClauseRewards

/-! ### Subsection 2.1 Worked Example (4 Variables, 4 Clauses, 5 × 5 Matrix Q) -/

section Subsection21Example

/-- The four clauses `(x_1 ∨ x_2 ∨ x_3) ∧ (¬x_1 ∨ ¬x_2 ∨ x_3) ∧ (¬x_1 ∨ x_2 ∨ ¬x_3) ∧
(x_1 ∨ x_2 ∨ ¬x_4)` from Subsection 2.1 (line 154 of `arXiv:2107.11695`), `0`-indexed on `Fin 4`. -/
def exampleClauses : List (ThreeClause 4) :=
  [ ⟨⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, by decide, by decide, by decide⟩,
    ⟨⟨2, true⟩, ⟨0, false⟩, ⟨1, false⟩, by decide, by decide, by decide⟩,
    ⟨⟨1, true⟩, ⟨0, false⟩, ⟨2, false⟩, by decide, by decide, by decide⟩,
    ⟨⟨0, true⟩, ⟨1, true⟩, ⟨3, false⟩, by decide, by decide, by decide⟩ ]

/-- Exact simplified polynomial objective from Subsection 2.1 (line 162):
`3 + x_1 + x_2 + x_3 - x_4 - 2 x_1 x_2 - 2 x_1 x_3 + x_1 x_4 - x_2 x_3 + x_2 x_4 +
3 x_1 x_2 x_3 - x_1 x_2 x_4`. -/
theorem exampleClauses_sum_rewardPoly (x : Fin 4 → ℝ) :
    (∑ i : Fin exampleClauses.length, (exampleClauses[i]).rewardPoly x) =
      3 + x 0 + x 1 + x 2 - x 3 - 2 * x 0 * x 1 - 2 * x 0 * x 2 + x 0 * x 3 -
        x 1 * x 2 + x 1 * x 3 + 3 * x 0 * x 1 * x 2 - x 0 * x 1 * x 3 := by
  have hsum : (∑ i : Fin exampleClauses.length, (exampleClauses[i]).rewardPoly x) =
      (exampleClauses[0]).rewardPoly x + (exampleClauses[1]).rewardPoly x +
        (exampleClauses[2]).rewardPoly x + (exampleClauses[3]).rewardPoly x := by
    have h4 : (∑ i : Fin exampleClauses.length, (exampleClauses[i]).rewardPoly x) =
        ∑ i : Fin 4, (exampleClauses[i.1]).rewardPoly x := rfl
    rw [h4, Fin.sum_univ_four]
    rfl
  rw [hsum]
  simp only [exampleClauses, List.getElem_cons_zero, List.getElem_cons_succ,
    ThreeClause.rewardPoly_def, litUnsatPoly, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The `5 × 5` upper-triangular QUBO matrix `Q` for `(x_1, x_2, x_3, x_4, y_{12})` from
Subsection 2.1 (lines 174–180 of `arXiv:2107.11695`). -/
def exampleQMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1  | 0, 1 => -12 | 0, 2 => -2 | 0, 3 => 1  | 0, 4 => 20
    | 1, 1 => 1  | 1, 2 => -1  | 1, 3 => 1  | 1, 4 => 20
    | 2, 2 => 1  | 2, 4 => 3
    | 3, 3 => -1 | 3, 4 => -1
    | 4, 4 => -30
    | _, _ => 0

/-- Exact equivalence between `3 + zᵀ Q z` (with `exampleQMatrix`) and the Rosenberg-penalized
objective with `x_1 x_2 = y_{12}` and `M = 10` (lines 166–180) on binary `z ∈ {0, 1}^5`. -/
theorem exampleQMatrix_eq_penalized_obj {z : Fin 5 → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    quboMaxObj exampleQMatrix 3 z =
      (∑ i : Fin exampleClauses.length,
        (exampleClauses[i]).rewardPoly (fun j : Fin 4 ↦ z j.castSucc)) -
        3 * z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + 3 * z 4 * z 2 - z 4 * z 3 -
        10 * rosenbergPenalty (z 0) (z 1) (z 4) := by
  rw [quboMaxObj_eq_sum, exampleClauses_sum_rewardPoly]
  have hsq0 : z 0 * z 0 = z 0 := by simpa [sq] using hz.sq_eq 0
  have hsq1 : z 1 * z 1 = z 1 := by simpa [sq] using hz.sq_eq 1
  have hsq2 : z 2 * z 2 = z 2 := by simpa [sq] using hz.sq_eq 2
  have hsq3 : z 3 * z 3 = z 3 := by simpa [sq] using hz.sq_eq 3
  have hsq4 : z 4 * z 4 = z 4 := by simpa [sq] using hz.sq_eq 4
  have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [Fin.sum_univ_five, Fin.isValue, exampleQMatrix, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, hv2, hv3, hv4, rosenbergPenalty_apply]
  have h0 : z (Fin.castSucc 0) = z 0 := rfl
  have h1 : z (Fin.castSucc 1) = z 1 := rfl
  have h2 : z (Fin.castSucc 2) = z 2 := rfl
  have h3 : z (Fin.castSucc 3) = z 3 := rfl
  rw [h0, h1, h2, h3]
  linear_combination 1 * hsq0 + 1 * hsq1 + 1 * hsq2 - 1 * hsq3 - 30 * hsq4

/-- Optimal assignment `(x_1, x_2, x_3, x_4, y_{12}) = (0, 1, 1, 1, 0)` from Subsection 2.1
(line 183). -/
def exampleOptVec : Fin 5 → ℝ := ![0, 1, 1, 1, 0]

/-- Verification that `exampleOptVec = (0, 1, 1, 1, 0)` achieves QUBO objective `4` (all four
clauses satisfied) and is a global binary maximizer of `3 + zᵀ Q z`. -/
theorem exampleOptVec_isQUBOMaxSol :
    quboMaxObj exampleQMatrix 3 exampleOptVec = 4 ∧
      IsQUBOMaxSol exampleQMatrix 3 exampleOptVec := by
  have hbin : UnitCommitment.IsBinaryVec exampleOptVec :=
    (UnitCommitment.isBinaryVec_iff exampleOptVec).mpr fun i ↦ by
      fin_cases i <;> simp [exampleOptVec]
  have hval : quboMaxObj exampleQMatrix 3 exampleOptVec = 4 := by
    rw [quboMaxObj_eq_sum]
    simp only [Fin.sum_univ_five, Fin.isValue, exampleQMatrix, Matrix.of_apply, exampleOptVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    norm_num
  refine ⟨hval, hbin, fun z' hz' ↦ ?_⟩
  rw [hval]
  let terms : Fin 2 → CubicTerm (Fin 4)
    | 0 => ⟨0, 1, 2, by decide, by decide, by decide⟩
    | 1 => ⟨0, 1, 3, by decide, by decide, by decide⟩
  let coeff : Fin 2 → ℝ
    | 0 => 3
    | 1 => -1
  let cov : PairCoverAssignment (Fin 4) (Fin 2) terms :=
    { pairs := {s(0, 1)}
      nonDiag := by decide
      assign := fun _ ↦ s(0, 1)
      assign_mem := fun _ ↦ Finset.mem_singleton_self _
      thirdVar := fun | 0 => 2 | 1 => 3
      thirdVar_notMem := by decide
      eval_eq := fun t x ↦ by fin_cases t <;> simp [terms] }
  let quadPart : (Fin 4 → ℝ) → ℝ := fun x ↦
    3 + x 0 + x 1 + x 2 - x 3 - 2 * x 0 * x 1 - 2 * x 0 * x 2 + x 0 * x 3 - x 1 * x 2 + x 1 * x 3
  let x' : Fin 4 → ℝ := fun j ↦ z' j.castSucc
  let y' : Sym2 (Fin 4) → ℝ := fun _ ↦ z' 4
  have hx' : UnitCommitment.IsBinaryVec x' :=
    (UnitCommitment.isBinaryVec_iff x').mpr fun j ↦ (UnitCommitment.isBinaryVec_iff z').mp hz' _
  have hy' : UnitCommitment.IsBinaryVec y' :=
    (UnitCommitment.isBinaryVec_iff y').mpr fun _ ↦ (UnitCommitment.isBinaryVec_iff z').mp hz' 4
  have hbound : exactPenaltyBound cov coeff ≤ 10 := by
    rw [exactPenaltyBound_def]
    dsimp only [cov]
    rw [Finset.fold_singleton, pairPenaltyThreshold_def, posPairWeight_def, negPairWeight_def]
    simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue, coeff]
    norm_num
  have hros_le := rosenbergObj_le_cubicObj_of_ge quadPart terms coeff cov hbound hx' hy'
  have hobj_eq : quboMaxObj exampleQMatrix 3 z' =
      rosenbergObj quadPart terms coeff cov 10 x' y' := by
    rw [exampleQMatrix_eq_penalized_obj hz', exampleClauses_sum_rewardPoly, rosenbergObj_def]
    dsimp only [quadPart, cov, x', y']
    rw [Finset.sum_singleton]
    simp only [Fin.sum_univ_two, Fin.isValue, coeff, pairRosenbergPenalty_mk,
      rosenbergPenalty_apply]
    have h0 : z' (Fin.castSucc 0) = z' 0 := rfl
    have h1 : z' (Fin.castSucc 1) = z' 1 := rfl
    have h2 : z' (Fin.castSucc 2) = z' 2 := rfl
    have h3 : z' (Fin.castSucc 3) = z' 3 := rfl
    rw [h0, h1, h2, h3]
    ring
  have hcub_eq : cubicObj quadPart terms coeff x' =
      ∑ i : Fin exampleClauses.length, (exampleClauses[i]).rewardPoly x' := by
    rw [cubicObj_def, exampleClauses_sum_rewardPoly]
    dsimp only [quadPart]
    simp only [Fin.sum_univ_two, Fin.isValue, terms, coeff, CubicTerm.eval_def]
    ring
  rw [hobj_eq]
  calc
    rosenbergObj quadPart terms coeff cov 10 x' y' ≤ cubicObj quadPart terms coeff x' := hros_le
    _ = ∑ i : Fin exampleClauses.length, (exampleClauses[i]).rewardPoly x' := hcub_eq
    _ = ∑ i : Fin exampleClauses.length,
          (exampleClauses[i]).rewardPoly (boolToRealVec (realToBoolVec x')) := by
          rw [boolToRealVec_realToBoolVec hx']
    _ = (satisfiedClauseCount exampleClauses (realToBoolVec x') : ℝ) :=
          sum_rewardPoly_boolToRealVec exampleClauses (realToBoolVec x')
    _ ≤ (exampleClauses.length : ℝ) := by
          exact_mod_cast satisfiedClauseCount_le_length exampleClauses (realToBoolVec x')
    _ = 4 := by norm_num [exampleClauses]

end Subsection21Example

/-! ### Algorithm 1: End-to-End Compilation of Max 3-SAT into an Upper-Triangular QUBO -/

section Algorithm1

/-- Multilinear decomposition of the Max 3-SAT clause reward sum `∑ c ∈ Φ, c.rewardPoly x`
into a constant offset `constOffset`, a quadratic/linear matrix `quadMatrix`, and a family of
cubic monomials `terms : τ → CubicTerm (Fin n)` with coefficients `coeff : τ → ℝ` (Steps 1–5 of
Algorithm 1 in Section 4 of `arXiv:2107.11695`). -/
structure Max3SATCubicDecomp {n : ℕ} (Φ : List (ThreeClause n)) (τ : Type*) [Fintype τ] where
  /-- Constant offset `c_0`. -/
  constOffset : ℝ
  /-- Quadratic and linear coefficient matrix `Q_0` on `Fin n`. -/
  quadMatrix : Matrix (Fin n) (Fin n) ℝ
  /-- Distinct cubic monomials occurring in `∑ c ∈ Φ, c.rewardPoly x`. -/
  terms : τ → CubicTerm (Fin n)
  /-- Real coefficients `a_{ijk}` of the cubic monomials. -/
  coeff : τ → ℝ
  /-- Exact algebraic identity with the Max 3-SAT clause reward sum on `{0, 1}^n`. -/
  decomp_eq : ∀ {x : Fin n → ℝ}, UnitCommitment.IsBinaryVec x →
    (∑ i : Fin Φ.length, (Φ[i]).rewardPoly x) =
      cubicObj (quboMaxObj quadMatrix constOffset) terms coeff x

/-- Constant term `1` (positive) or `0` (negated) of `litUnsatPoly l x`. -/
def litConst {n : ℕ} (l : BooleanFunction.Literal n) : ℝ :=
  if l.polarity then 1 else 0

/-- Linear coefficient `-1` (positive) or `1` (negated) of `litUnsatPoly l x`. -/
def litCoeff {n : ℕ} (l : BooleanFunction.Literal n) : ℝ :=
  if l.polarity then -1 else 1

private lemma litUnsatPoly_eq_affine {n : ℕ} (l : BooleanFunction.Literal n) (x : Fin n → ℝ) :
    litUnsatPoly l x = litConst l + litCoeff l * x l.var := by
  cases hp : l.polarity <;> simp [litUnsatPoly, litConst, litCoeff, hp]
  ring

/-- Cubic monomial extracted from a 3-SAT clause. -/
def ThreeClause.toCubicTerm {n : ℕ} (c : ThreeClause n) : CubicTerm (Fin n) :=
  ⟨c.l₁.var, c.l₂.var, c.l₃.var, c.h₁₂, c.h₁₃, c.h₂₃⟩

/-- Constant offset of a single 3-SAT clause reward polynomial. -/
def clauseConstOffset {n : ℕ} (c : ThreeClause n) : ℝ :=
  1 - litConst c.l₁ * litConst c.l₂ * litConst c.l₃

/-- Quadratic and linear matrix of a single 3-SAT clause reward polynomial on `{0, 1}^n`. -/
def clauseQuadMatrix {n : ℕ} (c : ThreeClause n) : Matrix (Fin n) (Fin n) ℝ :=
  let a₁ := litConst c.l₁; let s₁ := litCoeff c.l₁; let v₁ := c.l₁.var
  let a₂ := litConst c.l₂; let s₂ := litCoeff c.l₂; let v₂ := c.l₂.var
  let a₃ := litConst c.l₃; let s₃ := litCoeff c.l₃; let v₃ := c.l₃.var
  Matrix.of fun i j ↦
    (if i = v₁ ∧ j = v₁ then -s₁ * a₂ * a₃ else 0) +
    (if i = v₂ ∧ j = v₂ then -a₁ * s₂ * a₃ else 0) +
    (if i = v₃ ∧ j = v₃ then -a₁ * a₂ * s₃ else 0) +
    (if i = v₁ ∧ j = v₂ then -s₁ * s₂ * a₃ else 0) +
    (if i = v₁ ∧ j = v₃ then -s₁ * a₂ * s₃ else 0) +
    (if i = v₂ ∧ j = v₃ then -a₁ * s₂ * s₃ else 0)

/-- Cubic coefficient of a single 3-SAT clause reward polynomial. -/
def clauseCubicCoeff {n : ℕ} (c : ThreeClause n) : ℝ :=
  -litCoeff c.l₁ * litCoeff c.l₂ * litCoeff c.l₃

private lemma sum_ite_pair_mul {n : ℕ} (u w : Fin n) (val : ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (if i = u ∧ j = w then val else 0) * x i * x j) =
      val * x u * x w := by
  rw [Finset.sum_eq_single u, Finset.sum_eq_single w]
  · simp
  · intro j _ hjw; simp [hjw]
  · intro hw; exact False.elim (hw (Finset.mem_univ w))
  · intro i _ hiu
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hiu]
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

private lemma clause_rewardPoly_eq_decomp {n : ℕ} (c : ThreeClause n)
    {x : Fin n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    c.rewardPoly x =
      quboMaxObj (clauseQuadMatrix c) (clauseConstOffset c) x +
        clauseCubicCoeff c * c.toCubicTerm.eval x := by
  rw [quboMaxObj_eq_sum, ThreeClause.rewardPoly_def, litUnsatPoly_eq_affine,
    litUnsatPoly_eq_affine, litUnsatPoly_eq_affine, ThreeClause.toCubicTerm, CubicTerm.eval_def]
  simp only [clauseQuadMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    sum_ite_pair_mul, clauseConstOffset, clauseCubicCoeff]
  have h1 : x c.l₁.var * x c.l₁.var = x c.l₁.var := by simpa [sq] using hx.sq_eq c.l₁.var
  have h2 : x c.l₂.var * x c.l₂.var = x c.l₂.var := by simpa [sq] using hx.sq_eq c.l₂.var
  have h3 : x c.l₃.var * x c.l₃.var = x c.l₃.var := by simpa [sq] using hx.sq_eq c.l₃.var
  linear_combination
    (litCoeff c.l₁ * litConst c.l₂ * litConst c.l₃) * h1 +
    (litConst c.l₁ * litCoeff c.l₂ * litConst c.l₃) * h2 +
    (litConst c.l₁ * litConst c.l₂ * litCoeff c.l₃) * h3

/-- Canonical clause-by-clause multilinear decomposition of any Max 3-SAT instance `Φ`
(Steps 1–5 of Algorithm 1 in Section 4 of `arXiv:2107.11695`), showing that `Max3SATCubicDecomp`
is inhabited for every clause list `Φ`. -/
def Max3SATCubicDecomp.ofList {n : ℕ} (Φ : List (ThreeClause n)) :
    Max3SATCubicDecomp Φ (Fin Φ.length) where
  constOffset := ∑ t : Fin Φ.length, clauseConstOffset (Φ[t])
  quadMatrix := ∑ t : Fin Φ.length, clauseQuadMatrix (Φ[t])
  terms t := (Φ[t]).toCubicTerm
  coeff t := clauseCubicCoeff (Φ[t])
  decomp_eq {x} hx := by
    rw [cubicObj_def, quboMaxObj_eq_sum]
    simp only [Matrix.sum_apply, Finset.sum_mul]
    have hsum_comm :
        (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin Φ.length,
          clauseQuadMatrix (Φ[t]) i j * x i * x j) =
          ∑ t : Fin Φ.length, ∑ i : Fin n, ∑ j : Fin n,
            clauseQuadMatrix (Φ[t]) i j * x i * x j := by
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hsum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc := clause_rewardPoly_eq_decomp (Φ[t]) hx
    rw [quboMaxObj_eq_sum] at hc
    linarith

/-- Symmetric indicator returning `1` when `(i, j)` equals the canonical ordered representative
`(min u v, max u v)` of an unordered variable pair `p = s(u, v)` and `0` otherwise. -/
def pairIndicator {n : ℕ} (p : Sym2 (Fin n)) (i j : Fin n) : ℝ :=
  Sym2.lift ⟨fun u v ↦ if i = min u v ∧ j = max u v then 1 else 0, fun u v ↦ by
    dsimp only
    rw [min_comm, max_comm]⟩ p

/-- Raw `(n + k) × (n + k)` QUBO matrix assembled by Algorithm 1 from `D.quadMatrix`, the
substituted cubic terms `coeff t * y_{assign t} * x_{thirdVar t}`, and the Rosenberg penalty
terms `-M * (x_u x_v - 2 x_u y_p - 2 x_v y_p + 3 y_p)` (Steps 6–9 of Algorithm 1). -/
noncomputable def compiledRawQUBOMatrix {n k : ℕ} {τ : Type*} [Fintype τ]
    {Φ : List (ThreeClause n)} (D : Max3SATCubicDecomp Φ τ)
    (C : PairCoverAssignment (Fin n) τ D.terms)
    (pairEnum : C.pairs ≃ Fin k) (M : ℝ) :
    Matrix (Fin (n + k)) (Fin (n + k)) ℝ := by
  classical
  exact Matrix.of fun a b ↦
    if ha : a.1 < n then
      if hb : b.1 < n then
        let i : Fin n := ⟨a.1, ha⟩
        let j : Fin n := ⟨b.1, hb⟩
        D.quadMatrix i j - M * ∑ p : C.pairs, pairIndicator p.1 i j
      else
        let i : Fin n := ⟨a.1, ha⟩
        let idx : Fin k := ⟨b.1 - n, by omega⟩
        let p : C.pairs := pairEnum.symm idx
        (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p.1 ∧ C.thirdVar t = i), D.coeff t) +
          2 * M * (if i ∈ p.1 then 1 else 0)
    else
      if hb : b.1 < n then
        0
      else
        if a = b then -3 * M else 0

/-- Upper-triangular QUBO matrix output by Algorithm 1 (``) on `n + k` binary
variables. -/
noncomputable def compiledUpperTriangularQUBO {n k : ℕ} {τ : Type*} [Fintype τ]
    {Φ : List (ThreeClause n)} (D : Max3SATCubicDecomp Φ τ)
    (C : PairCoverAssignment (Fin n) τ D.terms)
    (pairEnum : C.pairs ≃ Fin k) (M : ℝ) :
    Matrix (Fin (n + k)) (Fin (n + k)) ℝ :=
  upperTriangularize (compiledRawQUBOMatrix D C pairEnum M)

/-- Split an `(n + k)`-dimensional vector `z` into original variables `x : Fin n → ℝ` and
auxiliary pair variables `y : Sym2 (Fin n) → ℝ`. -/
def splitVars {n k : ℕ} (pairs : Finset (Sym2 (Fin n))) (pairEnum : pairs ≃ Fin k)
    (z : Fin (n + k) → ℝ) : (Fin n → ℝ) × (Sym2 (Fin n) → ℝ) :=
  (fun i ↦ z ⟨i.1, Nat.lt_add_right k i.2⟩,
   fun p ↦ if hp : p ∈ pairs then z ⟨n + (pairEnum ⟨p, hp⟩).1, by omega⟩ else 0)

/-- Combine `x : Fin n → ℝ` and `y : Sym2 (Fin n) → ℝ` into a single `(n + k)`-dimensional
vector `z : Fin (n + k) → ℝ`. -/
def joinVars {n k : ℕ} (pairs : Finset (Sym2 (Fin n))) (pairEnum : pairs ≃ Fin k)
    (x : Fin n → ℝ) (y : Sym2 (Fin n) → ℝ) : Fin (n + k) → ℝ :=
  fun a ↦
    if ha : a.1 < n then x ⟨a.1, ha⟩
    else y (pairEnum.symm ⟨a.1 - n, by omega⟩).1

/-- `splitVars` is a left inverse to `joinVars`. -/
theorem splitVars_joinVars {n k : ℕ} (pairs : Finset (Sym2 (Fin n))) (pairEnum : pairs ≃ Fin k)
    (x : Fin n → ℝ) (y : Sym2 (Fin n) → ℝ) :
    splitVars pairs pairEnum (joinVars pairs pairEnum x y) =
      (x, fun p ↦ if p ∈ pairs then y p else 0) := by
  ext i
  · simp [splitVars, joinVars]
  · dsimp only [splitVars, joinVars]
    split_ifs with hp hlt
    · omega
    · congr 1
      have hidx : (⟨n + (pairEnum ⟨i, hp⟩).1 - n, by omega⟩ : Fin k) = pairEnum ⟨i, hp⟩ := by
        ext; simp
      rw [hidx, Equiv.symm_apply_apply]
    · rfl

/-- Exact evaluation identity: for every binary `z ∈ {0, 1}^{n + k}`, the upper-triangular QUBO
objective `quboMaxObj (compiledUpperTriangularQUBO D C pairEnum M) D.constOffset z` equals
`rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M x y`. -/
theorem quboMaxObj_compiledUpperTriangularQUBO_eq {n k : ℕ} {τ : Type*} [Fintype τ]
    {Φ : List (ThreeClause n)} (D : Max3SATCubicDecomp Φ τ)
    (C : PairCoverAssignment (Fin n) τ D.terms)
    (pairEnum : C.pairs ≃ Fin k) (M : ℝ)
    {z : Fin (n + k) → ℝ} (hz : UnitCommitment.IsBinaryVec z) :
    quboMaxObj (compiledUpperTriangularQUBO D C pairEnum M) D.constOffset z =
      rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M
        (splitVars C.pairs pairEnum z).1 (splitVars C.pairs pairEnum z).2 := by
  classical
  rw [compiledUpperTriangularQUBO, quboMaxObj_upperTriangularize_eq_of_isBinaryVec _ _ hz,
    quboMaxObj_eq_sum, rosenbergObj_def, quboMaxObj_eq_sum]
  let x := (splitVars C.pairs pairEnum z).1
  let y := (splitVars C.pairs pairEnum z).2
  have hsplit_sum : ∀ f : Fin (n + k) → ℝ,
      (∑ a : Fin (n + k), f a) =
        (∑ i : Fin n, f ⟨i.1, Nat.lt_add_right k i.2⟩) +
          ∑ r : Fin k, f ⟨n + r.1, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1
  rw [hsplit_sum]
  simp_rw [hsplit_sum]
  have hnn : (∑ i : Fin n, ∑ j : Fin n,
      compiledRawQUBOMatrix D C pairEnum M ⟨i.1, Nat.lt_add_right k i.2⟩
        ⟨j.1, Nat.lt_add_right k j.2⟩ * x i * x j) =
      (∑ i : Fin n, ∑ j : Fin n, D.quadMatrix i j * x i * x j) -
        M * ∑ p ∈ C.pairs, pairProd p x := by
    have hentry : ∀ i j : Fin n,
        compiledRawQUBOMatrix D C pairEnum M ⟨i.1, Nat.lt_add_right k i.2⟩
          ⟨j.1, Nat.lt_add_right k j.2⟩ =
          D.quadMatrix i j - M * ∑ p : C.pairs, pairIndicator p.1 i j := by
      intro i j
      simp [compiledRawQUBOMatrix, i.2, j.2]
    simp_rw [hentry, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hp_prod : ∀ p : C.pairs,
        (∑ i : Fin n, ∑ j : Fin n, pairIndicator p.1 i j * x i * x j) = pairProd p.1 x := by
      rintro ⟨p, _⟩
      induction p using Sym2.ind with
      | _ u v =>
        dsimp only [pairIndicator]
        simp only [Sym2.lift_mk, pairProd_mk]
        rw [Finset.sum_eq_single (min u v), Finset.sum_eq_single (max u v)]
        · simp only [and_self, ↓reduceIte, one_mul]
          rcases le_total u v with huv | hvu
          · rw [min_eq_left huv, max_eq_right huv]
          · rw [min_eq_right hvu, max_eq_left hvu, mul_comm]
        · intro j _ hjmax; simp [hjmax]
        · intro hmax; exact False.elim (hmax (Finset.mem_univ _))
        · intro i _ himin
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [himin]
        · intro hmin; exact False.elim (hmin (Finset.mem_univ _))
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          M * (∑ p : C.pairs, pairIndicator p.1 i j) * x i * x j)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ p : C.pairs,
              M * (pairIndicator p.1 i j * x i * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ i : Fin n, ∑ p : C.pairs, ∑ j : Fin n,
            M * (pairIndicator p.1 i j * x i * x j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ p : C.pairs, ∑ i : Fin n, ∑ j : Fin n,
            M * (pairIndicator p.1 i j * x i * x j) := Finset.sum_comm
      _ = M * ∑ p : C.pairs,
            ∑ i : Fin n, ∑ j : Fin n, pairIndicator p.1 i j * x i * x j := by
            simp_rw [← Finset.mul_sum]
      _ = M * ∑ p : C.pairs, pairProd p.1 x := by simp_rw [hp_prod]
      _ = M * ∑ p ∈ C.pairs, pairProd p x := by
            rw [Finset.sum_coe_sort C.pairs (fun p ↦ pairProd p x)]
  have hnk : (∑ i : Fin n, ∑ r : Fin k,
      compiledRawQUBOMatrix D C pairEnum M ⟨i.1, Nat.lt_add_right k i.2⟩
        ⟨n + r.1, by omega⟩ * x i * z ⟨n + r.1, by omega⟩) =
      (∑ t : τ, D.coeff t * (y (C.assign t) * x (C.thirdVar t))) +
        2 * M * ∑ p ∈ C.pairs,
          Sym2.lift ⟨fun u v ↦ x u + x v, fun u v ↦ add_comm (x u) (x v)⟩ p * y p := by
    have hentry : ∀ (i : Fin n) (r : Fin k),
        compiledRawQUBOMatrix D C pairEnum M ⟨i.1, Nat.lt_add_right k i.2⟩
          ⟨n + r.1, by omega⟩ =
          (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = (pairEnum.symm r).1 ∧ C.thirdVar t = i),
            D.coeff t) + 2 * M * (if i ∈ (pairEnum.symm r).1 then 1 else 0) := by
      intro i r
      have hnot : ¬ (n + r.1 < n) := by omega
      simp [compiledRawQUBOMatrix, i.2, hnot]
    simp_rw [hentry, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm, ← Equiv.sum_comp pairEnum]
      have hfib : (∑ t : τ, D.coeff t * (y (C.assign t) * x (C.thirdVar t))) =
          ∑ p ∈ C.pairs, ∑ i : Fin n,
            (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p ∧ C.thirdVar t = i), D.coeff t) *
              x i * y p := by
        have hpart : ∀ f : τ → ℝ, (∑ t : τ, f t) =
            ∑ p ∈ C.pairs, ∑ i : Fin n,
              ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p ∧ C.thirdVar t = i), f t := by
          intro f
          have hinner : ∀ p : Sym2 (Fin n),
              (∑ i : Fin n,
                ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p ∧ C.thirdVar t = i), f t) =
                ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), f t := by
            intro p
            rw [← Finset.sum_biUnion]
            · congr 1
              ext t
              simp
            · intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_filter]
              intro t _ h1 h2
              exact hij (h1.2.symm.trans h2.2)
          simp_rw [hinner]
          rw [← Finset.sum_biUnion]
          · congr 1
            ext t
            simp [C.assign_mem t]
          · intro p _ q _ hpq
            dsimp only [Function.onFun]
            rw [Finset.disjoint_filter]
            intro t _ h1 h2
            exact hpq (h1.symm.trans h2)
        rw [hpart]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rcases (Finset.mem_filter.mp ht).2 with ⟨rfl, rfl⟩
        ring
      rw [hfib, ← Finset.sum_coe_sort C.pairs (fun p ↦ ∑ i : Fin n,
        (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p ∧ C.thirdVar t = i), D.coeff t) *
          x i * y p)]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hyp : z ⟨n + (pairEnum p).1, by omega⟩ = y p.1 := by
        simp only [y, splitVars, p.2, ↓reduceDIte]
      rw [hyp]
      simp only [Equiv.symm_apply_apply]
    · rw [Finset.sum_comm, ← Equiv.sum_comp pairEnum,
        ← Finset.sum_coe_sort C.pairs (fun p ↦
          Sym2.lift ⟨fun u v ↦ x u + x v, fun u v ↦ add_comm (x u) (x v)⟩ p * y p),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hyp : z ⟨n + (pairEnum p).1, by omega⟩ = y p.1 := by
        simp only [y, splitVars, p.2, ↓reduceDIte]
      simp_rw [hyp]
      simp only [Equiv.symm_apply_apply]
      rcases p with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa using C.nonDiag s(u, v) hp
        simp only [Sym2.lift_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hrest : (∑ i ∈ (Finset.univ.erase u).erase v,
            2 * M * (if i ∈ s(u, v) then (1 : ℝ) else 0) * x i * y s(u, v)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
          have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hnotmem : i ∉ s(u, v) := by simp [Sym2.mem_iff, hiu, hiv]
          simp [hnotmem]
        rw [hrest]
        simp [Sym2.mem_iff]
        ring
  have hkn : (∑ r : Fin k, ∑ j : Fin n,
      compiledRawQUBOMatrix D C pairEnum M ⟨n + r.1, by omega⟩
        ⟨j.1, Nat.lt_add_right k j.2⟩ * z ⟨n + r.1, by omega⟩ * x j) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ (n + r.1 < n) := by omega
    simp [compiledRawQUBOMatrix, hnot, j.2]
  have hkk : (∑ r : Fin k, ∑ s : Fin k,
      compiledRawQUBOMatrix D C pairEnum M ⟨n + r.1, by omega⟩
        ⟨n + s.1, by omega⟩ * z ⟨n + r.1, by omega⟩ * z ⟨n + s.1, by omega⟩) =
      -3 * M * ∑ p ∈ C.pairs, y p := by
    have hentry : ∀ r s : Fin k,
        compiledRawQUBOMatrix D C pairEnum M ⟨n + r.1, by omega⟩ ⟨n + s.1, by omega⟩ =
          if r = s then -3 * M else 0 := by
      intro r s
      have hr : ¬ (n + r.1 < n) := by omega
      have hs : ¬ (n + s.1 < n) := by omega
      have heq : ((⟨n + r.1, by omega⟩ : Fin (n + k)) = ⟨n + s.1, by omega⟩) ↔ r = s := by
        simp [Fin.ext_iff]
      simp [compiledRawQUBOMatrix, hr, hs, heq]
    simp_rw [hentry]
    have hdiag : ∀ r : Fin k,
        (-3 * M) * z ⟨n + r.1, by omega⟩ * z ⟨n + r.1, by omega⟩ =
          (-3 * M) * z ⟨n + r.1, by omega⟩ := by
      intro r
      have hsq := hz.sq_eq ⟨n + r.1, by omega⟩
      calc
        (-3 * M) * z ⟨n + r.1, by omega⟩ * z ⟨n + r.1, by omega⟩
            = (-3 * M) * (z ⟨n + r.1, by omega⟩ ^ 2) := by ring
        _ = (-3 * M) * z ⟨n + r.1, by omega⟩ := by rw [hsq]
    have hsum_r : ∀ r : Fin k,
        (∑ s : Fin k, (if r = s then -3 * M else 0) * z ⟨n + r.1, by omega⟩ *
          z ⟨n + s.1, by omega⟩) = (-3 * M) * z ⟨n + r.1, by omega⟩ := by
      intro r
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        exact hdiag r
      · intro s _ hsr; simp [Ne.symm hsr]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    simp_rw [hsum_r, ← Finset.mul_sum, ← Equiv.sum_comp pairEnum,
      ← Finset.sum_coe_sort C.pairs (fun p ↦ y p)]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [y, splitVars, p.2, ↓reduceDIte]
  have hpen_expand : M * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) =
      M * (∑ p ∈ C.pairs, pairProd p x) -
        2 * M * (∑ p ∈ C.pairs,
          Sym2.lift ⟨fun u v ↦ x u + x v, fun u v ↦ add_comm (x u) (x v)⟩ p * y p) -
        (-3 * M * ∑ p ∈ C.pairs, y p) := by
    have hterm : ∀ p ∈ C.pairs, pairRosenbergPenalty p x (y p) =
        pairProd p x -
          2 * (Sym2.lift ⟨fun u v ↦ x u + x v, fun u v ↦ add_comm (x u) (x v)⟩ p * y p) +
          3 * y p := by
      intro p _
      induction p using Sym2.ind with
      | _ u v =>
        simp only [pairRosenbergPenalty_mk, pairProd_mk, Sym2.lift_mk, rosenbergPenalty_apply]
        ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp_rw [Finset.sum_add_distrib]
  have hx_fold : ∀ i : Fin n, z ⟨i.1, Nat.lt_add_right k i.2⟩ = x i := fun _ ↦ rfl
  simp_rw [hx_fold]
  rw [hnn, hnk, hkn, hkk, hpen_expand]
  ring

/-- **Main End-to-End Correctness Theorem for Algorithm 1 (``)**: for any Max 3-SAT
instance `Φ : List (ThreeClause n)` with multilinear decomposition `D`, pair-cover `C`, and
penalty `M > exactPenaltyBound C D.coeff`, a binary vector `z` maximizes the compiled
upper-triangular QUBO objective `quboMaxObj (compiledUpperTriangularQUBO D C pairEnum M)
D.constOffset` if and only if `(splitVars C.pairs pairEnum z).2` agrees with `pairProd p x` on
`C.pairs` and `realToBoolVec (splitVars C.pairs pairEnum z).1` maximizes
`satisfiedClauseCount Φ` over all Boolean assignments `Fin n → Bool`. -/
theorem algo1_max_qubo_iff_max_sat {n k : ℕ} {τ : Type*} [Fintype τ]
    {Φ : List (ThreeClause n)} (D : Max3SATCubicDecomp Φ τ)
    (C : PairCoverAssignment (Fin n) τ D.terms)
    (pairEnum : C.pairs ≃ Fin k) {M : ℝ} (hM : exactPenaltyBound C D.coeff < M)
    {z : Fin (n + k) → ℝ} (hz : UnitCommitment.IsBinaryVec z) :
    IsQUBOMaxSol (compiledUpperTriangularQUBO D C pairEnum M) D.constOffset z ↔
      (∀ p ∈ C.pairs, (splitVars C.pairs pairEnum z).2 p =
        pairProd p (splitVars C.pairs pairEnum z).1) ∧
      ∀ b' : Fin n → Bool,
        satisfiedClauseCount Φ b' ≤
          satisfiedClauseCount Φ (realToBoolVec (splitVars C.pairs pairEnum z).1) := by
  let x := (splitVars C.pairs pairEnum z).1
  let y := (splitVars C.pairs pairEnum z).2
  have hx : UnitCommitment.IsBinaryVec x :=
    (UnitCommitment.isBinaryVec_iff x).mpr fun i ↦ (UnitCommitment.isBinaryVec_iff z).mp hz _
  have hy : UnitCommitment.IsBinaryVec y := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro p
    dsimp only [y, splitVars]
    split_ifs with hp
    · exact (UnitCommitment.isBinaryVec_iff z).mp hz _
    · exact Or.inl rfl
  rw [isQUBOMaxSol_iff]
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun ⟨hfeq, hsat_max⟩ ↦ ⟨hz, fun z' hz' ↦ ?_⟩⟩
  · have hros_max : ∀ x' y', UnitCommitment.IsBinaryVec x' → UnitCommitment.IsBinaryVec y' →
        rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M x' y' ≤
          rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M x y := by
      intro x' y' hx' hy'
      let z' := joinVars C.pairs pairEnum x' y'
      have hz' : UnitCommitment.IsBinaryVec z' := by
        rw [UnitCommitment.isBinaryVec_iff]
        intro a
        dsimp only [z', joinVars]
        split_ifs with ha
        · exact (UnitCommitment.isBinaryVec_iff x').mp hx' _
        · exact (UnitCommitment.isBinaryVec_iff y').mp hy' _
      have hsp := splitVars_joinVars C.pairs pairEnum x' y'
      have h1 := hmax z' hz'
      rw [quboMaxObj_compiledUpperTriangularQUBO_eq D C pairEnum M hz',
        quboMaxObj_compiledUpperTriangularQUBO_eq D C pairEnum M hz] at h1
      have hy'_eq : (splitVars C.pairs pairEnum z').2 = fun p ↦ if p ∈ C.pairs then y' p else 0 :=
        congr_arg Prod.snd hsp
      have hx'_eq : (splitVars C.pairs pairEnum z').1 = x' := congr_arg Prod.fst hsp
      have hros_eq : rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M
          (splitVars C.pairs pairEnum z').1 (splitVars C.pairs pairEnum z').2 =
          rosenbergObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff C M x' y' := by
        rw [hx'_eq, hy'_eq]
        simp only [rosenbergObj_def]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [C.assign_mem t]
        · congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp [hp]
      rwa [hros_eq] at h1
    obtain ⟨hfeq, hcub_max⟩ :=
      (isMax_rosenbergObj_iff_of_gt (quboMaxObj D.quadMatrix D.constOffset)
        D.terms D.coeff C hM hx hy).mp hros_max
    refine ⟨hfeq, fun b' ↦ ?_⟩
    have h1 := hcub_max (boolToRealVec b') (isBinaryVec_boolToRealVec b')
    rw [← D.decomp_eq (isBinaryVec_boolToRealVec b'), ← D.decomp_eq hx,
      sum_rewardPoly_boolToRealVec] at h1
    have hx_round : (∑ i : Fin Φ.length, (Φ[i]).rewardPoly x) =
        (satisfiedClauseCount Φ (realToBoolVec x) : ℝ) := by
      conv_lhs => rw [← boolToRealVec_realToBoolVec hx]
      exact sum_rewardPoly_boolToRealVec Φ (realToBoolVec x)
    rw [hx_round] at h1
    exact Nat.cast_le.mp h1
  · rw [quboMaxObj_compiledUpperTriangularQUBO_eq D C pairEnum M hz',
      quboMaxObj_compiledUpperTriangularQUBO_eq D C pairEnum M hz]
    let x' := (splitVars C.pairs pairEnum z').1
    let y' := (splitVars C.pairs pairEnum z').2
    have hx' : UnitCommitment.IsBinaryVec x' :=
      (UnitCommitment.isBinaryVec_iff x').mpr fun i ↦ (UnitCommitment.isBinaryVec_iff z').mp hz' _
    have hy' : UnitCommitment.IsBinaryVec y' := by
      rw [UnitCommitment.isBinaryVec_iff]
      intro p
      dsimp only [y', splitVars]
      split_ifs with hp
      · exact (UnitCommitment.isBinaryVec_iff z').mp hz' _
      · exact Or.inl rfl
    have hcub_max : ∀ x'' : Fin n → ℝ, UnitCommitment.IsBinaryVec x'' →
        cubicObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff x'' ≤
          cubicObj (quboMaxObj D.quadMatrix D.constOffset) D.terms D.coeff x := by
      intro x'' hx''
      rw [← D.decomp_eq hx'', ← D.decomp_eq hx]
      conv_lhs => rw [← boolToRealVec_realToBoolVec hx'']
      conv_rhs => rw [← boolToRealVec_realToBoolVec hx]
      rw [sum_rewardPoly_boolToRealVec, sum_rewardPoly_boolToRealVec]
      exact Nat.cast_le.mpr (hsat_max (realToBoolVec x''))
    exact ((isMax_rosenbergObj_iff_of_gt (quboMaxObj D.quadMatrix D.constOffset)
      D.terms D.coeff C hM hx hy).mpr ⟨hfeq, hcub_max⟩) x' y' hx' hy'

end Algorithm1

end Papers.arxiv_2107_11695
