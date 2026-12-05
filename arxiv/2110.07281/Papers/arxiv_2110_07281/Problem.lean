module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Target Problem, Primal-Dual Optimality, and Active Support for Non-Negative Elastic-Net

This module formalizes the primal and dual formulations of the non-negative Elastic-Net problem,
its connection to standard unconstrained Elastic-Net via variable splitting, exact primal-dual
duality and first-order optimality conditions, unique solvability, and the closed-form solution
on the active support.

## Main declarations

* `Papers.arxiv_2110_07281.colAtom`, `Papers.arxiv_2110_07281.restrictVec`,
  `Papers.arxiv_2110_07281.restrictCols`,
  `Papers.arxiv_2110_07281.posDef_one_add_transpose_mul_self`: dictionary columns,
  coordinate restrictions, column submatrices, and positive-definite Gram matrices.
* `Papers.arxiv_2110_07281.primalObj`, `Papers.arxiv_2110_07281.dualObj`,
  `Papers.arxiv_2110_07281.IsPrimalMinimizer`,
  `Papers.arxiv_2110_07281.IsDualMaximizer`: primal and dual objectives and optimality predicates.
* `Papers.arxiv_2110_07281.standardElasticNetObj`,
  `Papers.arxiv_2110_07281.IsStandardElasticNetMinimizer`,
  `Papers.arxiv_2110_07281.isStandardElasticNetMinimizer_iff_isPrimalMinimizer`: reduction of
  unconstrained Elastic-Net to the non-negative Elastic-Net formulation.
* `Papers.arxiv_2110_07281.primalObj_sub_dualObj_eq`,
  `Papers.arxiv_2110_07281.dualObj_le_primalObj`,
  `Papers.arxiv_2110_07281.primalObj_eq_dualObj_iff`,
  `Papers.arxiv_2110_07281.isPrimalMinimizer_and_isDualMaximizer_iff_kkt`: exact primal-dual
  duality gap identity, weak duality, and KKT optimality equivalence.
* `Papers.arxiv_2110_07281.existsUnique_isPrimalMinimizer`,
  `Papers.arxiv_2110_07281.existsUnique_isDualMaximizer`,
  `Papers.arxiv_2110_07281.primalMinimizer`, `Papers.arxiv_2110_07281.dualMaximizer`,
  `Papers.arxiv_2110_07281.strong_duality`: existence, uniqueness, and strong duality.
* `Papers.arxiv_2110_07281.activeSupport`,
  `Papers.arxiv_2110_07281.primalMinimizer_activeSupport_eq`: closed-form active-support
  expression via `(A_Jᵀ A_J + ε I)⁻¹ (A_Jᵀ y - λ_J)`.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/introduction.tex` and `sections/target_problem.tex`):

* `\label{eq:sparse-problem}` (`sections/introduction.tex`), `\label{eq:primal}`
  (`sections/target_problem.tex`): `Papers.arxiv_2110_07281.standardElasticNetObj`,
  `Papers.arxiv_2110_07281.isStandardElasticNetMinimizer_iff_isPrimalMinimizer`,
  `Papers.arxiv_2110_07281.primalObj`, `Papers.arxiv_2110_07281.IsPrimalMinimizer`,
  `Papers.arxiv_2110_07281.existsUnique_isPrimalMinimizer`,
  `Papers.arxiv_2110_07281.primalMinimizer`.
* `\label{eq:dual}` (`sections/target_problem.tex`): `Papers.arxiv_2110_07281.dualObj`,
  `Papers.arxiv_2110_07281.IsDualMaximizer`,
  `Papers.arxiv_2110_07281.existsUnique_isDualMaximizer`,
  `Papers.arxiv_2110_07281.dualMaximizer`, `Papers.arxiv_2110_07281.strong_duality`.
* `\label{eq:optcond0}`, `\label{eq:optcond}` (`sections/target_problem.tex`):
  `Papers.arxiv_2110_07281.isPrimalMinimizer_and_isDualMaximizer_iff_kkt`,
  `Papers.arxiv_2110_07281.dualMaximizer_eq_residual`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_posPart`.
* `\label{eq:pvopt nonzero}` (`sections/target_problem.tex`):
  `Papers.arxiv_2110_07281.activeSupport`,
  `Papers.arxiv_2110_07281.activeSupport_linear_system`,
  `Papers.arxiv_2110_07281.primalMinimizer_activeSupport_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-! ### 1. Columns, coordinate restrictions, and positive-definite Gram matrices -/

section Helpers

variable {m n : Type*}

/-- The `j`-th column (atom) `a_j` of dictionary `A : Matrix m n ℝ` as a vector in
`EuclideanSpace ℝ m`. -/
def colAtom (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ A i j

/-- Definitional equation for `colAtom`. -/
theorem colAtom_def (A : Matrix m n ℝ) (j : n) :
    colAtom A j = WithLp.toLp 2 fun i ↦ A i j :=
  rfl

@[simp, grind =]
theorem colAtom_apply (A : Matrix m n ℝ) (j : n) (i : m) :
    colAtom A j i = A i j :=
  rfl

@[simp]
theorem inner_eq_sum [Fintype n] (x y : EuclideanSpace ℝ n) :
    inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_colAtom_eq_transpose_mulVec [Fintype m] (A : Matrix m n ℝ) (j : n)
    (u : EuclideanSpace ℝ m) :
    inner ℝ (colAtom A j) u = (Aᵀ *ᵥ u.ofLp) j := by
  simp [inner_eq_sum, mulVec, dotProduct]

/-- Restriction of a vector `x : EuclideanSpace ℝ n` to a finite subset `S : Finset n`. -/
def restrictVec (x : EuclideanSpace ℝ n) (S : Finset n) : EuclideanSpace ℝ ↥S :=
  WithLp.toLp 2 (x.ofLp ∘ (↑· : ↥S → n))

/-- Definitional equation for `restrictVec`. -/
theorem restrictVec_def (x : EuclideanSpace ℝ n) (S : Finset n) :
    restrictVec x S = WithLp.toLp 2 (x.ofLp ∘ (↑· : ↥S → n)) :=
  rfl

@[simp, grind =]
theorem restrictVec_apply (x : EuclideanSpace ℝ n) (S : Finset n) (i : ↥S) :
    restrictVec x S i = x i.1 :=
  rfl

/-- Submatrix of `A : Matrix m n ℝ` keeping only the columns indexed by `S : Finset n`. -/
def restrictCols (A : Matrix m n ℝ) (S : Finset n) : Matrix m ↥S ℝ :=
  A.submatrix id (↑· : ↥S → n)

/-- Definitional equation for `restrictCols`. -/
theorem restrictCols_def (A : Matrix m n ℝ) (S : Finset n) :
    restrictCols A S = A.submatrix id (↑· : ↥S → n) :=
  rfl

@[simp, grind =]
theorem restrictCols_apply (A : Matrix m n ℝ) (S : Finset n) (i : m) (j : ↥S) :
    restrictCols A S i j = A i j.1 :=
  rfl

/-- Componentwise nonnegative part `[v]_+ = max(0, v)` on `EuclideanSpace ℝ n`. -/
def posPart (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  v ⊔ 0

/-- Definitional equation for `posPart`. -/
theorem posPart_def (v : EuclideanSpace ℝ n) :
    posPart v = v ⊔ 0 :=
  rfl

@[simp, grind =]
theorem posPart_apply (v : EuclideanSpace ℝ n) (i : n) :
    posPart v i = max (v i) 0 :=
  rfl

/-- Every coordinate of `posPart v` is nonnegative. -/
theorem posPart_nonneg (v : EuclideanSpace ℝ n) (i : n) : 0 ≤ posPart v i :=
  le_max_right (v i) 0

/-- `posPart v` lies in the nonnegative orthant. -/
theorem zero_le_posPart (v : EuclideanSpace ℝ n) : 0 ≤ posPart v :=
  fun i ↦ posPart_nonneg v i

/-- Whenever `M : Matrix k k ℝ` is positive definite and `0 < eps`, `Bᵀ * B + eps • M` is
positive definite for every matrix `B : Matrix m k ℝ`. -/
theorem posDef_transpose_mul_self_add_smul_posDef {k : Type*} [Fintype m] [Finite k]
    (B : Matrix m k ℝ) {M : Matrix k k ℝ} (hM : M.PosDef) {eps : ℝ}
    (heps : 0 < eps) :
    (Bᵀ * B + eps • M).PosDef := by
  have := Fintype.ofFinite k
  have hHerm : (Bᵀ * B + eps • M).IsHermitian := by
    have h1 : (Bᵀ * B).IsHermitian := by
      simpa using isHermitian_conjTranspose_mul_self B
    have h2 : (eps • M).IsHermitian := hM.isHermitian.smul (by simp [IsSelfAdjoint])
    exact h1.add h2
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hv_pos : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa using hM.dotProduct_mulVec_pos hv
  have hgram_nonneg : 0 ≤ v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
    have hmul : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hmul]
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hadd : star v ⬝ᵥ ((Bᵀ * B + eps • M) *ᵥ v) =
      v ⬝ᵥ ((Bᵀ * B) *ᵥ v) + eps * (v ⬝ᵥ (M *ᵥ v)) := by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hadd]
  nlinarith

private lemma posDef_one_real {k : Type*} [Finite k] [DecidableEq k] :
    (1 : Matrix k k ℝ).PosDef := by
  have := Fintype.ofFinite k
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_one fun v hv ↦ ?_
  rw [star_trivial, one_mulVec]
  simp only [dotProduct, ← sq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hle : v i ^ 2 ≤ ∑ j : k, v j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hle

/-- For every matrix `B : Matrix m k ℝ` and scalar `0 < eps`, `Bᵀ * B + eps • 1` is positive
definite. -/
theorem posDef_transpose_mul_self_add_smul_one {k : Type*} [Fintype m] [Finite k]
    [DecidableEq k] (B : Matrix m k ℝ) {eps : ℝ} (heps : 0 < eps) :
    (Bᵀ * B + eps • (1 : Matrix k k ℝ)).PosDef :=
  posDef_transpose_mul_self_add_smul_posDef B posDef_one_real heps

/-- For every matrix `B : Matrix m k ℝ`, `1 + Bᵀ * B` is positive definite. -/
theorem posDef_one_add_transpose_mul_self {k : Type*} [Fintype m] [Finite k] [DecidableEq k]
    (B : Matrix m k ℝ) :
    ((1 : Matrix k k ℝ) + Bᵀ * B).PosDef := by
  simpa [add_comm, one_smul] using posDef_transpose_mul_self_add_smul_one B one_pos

end Helpers

/-! ### 2. Primal, dual, and standard Elastic-Net objectives -/

section Objectives

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The non-negative Elastic-Net primal objective:
`P(x) = (1/2) ‖y - A x‖₂² + ⟪λ, x⟫ + (ε/2) ‖x‖₂²`. -/
def primalObj (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x + eps / 2 * ‖x‖ ^ 2

/-- Definitional equation for `primalObj`. -/
theorem primalObj_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) :
    primalObj A y lam eps x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x + eps / 2 * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem primalObj_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) :
    primalObj A y lam eps x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + inner ℝ lam x + eps / 2 * ‖x‖ ^ 2 :=
  rfl

/-- Coordinate-sum expansion of `primalObj`. -/
theorem primalObj_eq_sum (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) :
    primalObj A y lam eps x =
      1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 +
        ∑ i, lam i * x i + eps / 2 * ∑ i, (x i) ^ 2 := by
  simp [primalObj, EuclideanSpace.real_norm_sq_eq]

/-- Continuity of `primalObj A y lam eps` on `EuclideanSpace ℝ n`. -/
theorem continuous_primalObj (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    Continuous (primalObj A y lam eps) := by
  rw [show primalObj A y lam eps = fun x ↦
      1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 +
        ∑ i, lam i * x i + eps / 2 * ∑ i, (x i) ^ 2 from
    funext (primalObj_eq_sum A y lam eps)]
  have hcoord : ∀ i : n, Continuous fun x : EuclideanSpace ℝ n ↦ x i :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i
  fun_prop

/-- The dual Elastic-Net objective:
`D(u) = (1/2) ‖y‖₂² - (1/2) ‖y - u‖₂² - (1/(2ε)) ‖[Aᵀ u - λ]_+‖₂²`. -/
def dualObj (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (u : EuclideanSpace ℝ m) : ℝ :=
  1 / 2 * ‖y‖ ^ 2 - 1 / 2 * ‖y - u‖ ^ 2 -
    1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2

/-- Definitional equation for `dualObj`. -/
theorem dualObj_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (u : EuclideanSpace ℝ m) :
    dualObj A y lam eps u =
      1 / 2 * ‖y‖ ^ 2 - 1 / 2 * ‖y - u‖ ^ 2 -
        1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem dualObj_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (u : EuclideanSpace ℝ m) :
    dualObj A y lam eps u =
      1 / 2 * ‖y‖ ^ 2 - 1 / 2 * ‖y - u‖ ^ 2 -
        1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 :=
  rfl

/-- Coordinate-sum expansion of `dualObj`. -/
theorem dualObj_eq_sum (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (u : EuclideanSpace ℝ m) :
    dualObj A y lam eps u =
      1 / 2 * ∑ j, (y j) ^ 2 - 1 / 2 * ∑ j, (y j - u j) ^ 2 -
        1 / (2 * eps) * ∑ i, (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2 := by
  simp [dualObj, EuclideanSpace.real_norm_sq_eq]

/-- Predicate that `x : EuclideanSpace ℝ n` is a global minimizer of the non-negative
Elastic-Net primal problem `(P)`. -/
def IsPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) : Prop :=
  0 ≤ x ∧ ∀ z : EuclideanSpace ℝ n, 0 ≤ z → primalObj A y lam eps x ≤ primalObj A y lam eps z

/-- Definitional equation for `IsPrimalMinimizer`. -/
theorem isPrimalMinimizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (x : EuclideanSpace ℝ n) :
    IsPrimalMinimizer A y lam eps x =
      (0 ≤ x ∧ ∀ z : EuclideanSpace ℝ n, 0 ≤ z →
        primalObj A y lam eps x ≤ primalObj A y lam eps z) :=
  rfl

@[simp, grind =]
theorem isPrimalMinimizer_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {x : EuclideanSpace ℝ n} :
    IsPrimalMinimizer A y lam eps x ↔
      0 ≤ x ∧ ∀ z : EuclideanSpace ℝ n, 0 ≤ z →
        primalObj A y lam eps x ≤ primalObj A y lam eps z :=
  Iff.rfl

/-- Predicate that `u : EuclideanSpace ℝ m` is a global maximizer of the dual problem `(D)`. -/
def IsDualMaximizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (u : EuclideanSpace ℝ m) : Prop :=
  ∀ v : EuclideanSpace ℝ m, dualObj A y lam eps v ≤ dualObj A y lam eps u

/-- Definitional equation for `IsDualMaximizer`. -/
theorem isDualMaximizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (u : EuclideanSpace ℝ m) :
    IsDualMaximizer A y lam eps u =
      (∀ v : EuclideanSpace ℝ m, dualObj A y lam eps v ≤ dualObj A y lam eps u) :=
  rfl

@[simp, grind =]
theorem isDualMaximizer_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam : EuclideanSpace ℝ n} {eps : ℝ} {u : EuclideanSpace ℝ m} :
    IsDualMaximizer A y lam eps u ↔
      ∀ v : EuclideanSpace ℝ m, dualObj A y lam eps v ≤ dualObj A y lam eps u :=
  Iff.rfl

/-- Standard unconstrained Elastic-Net objective:
`F(x) = (1/2) ‖y - A x‖₂² + λ₀ ‖x‖₁ + (ε/2) ‖x‖₂²`. -/
def standardElasticNetObj (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam0 eps : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 +
    lam0 * (∑ i, |x i|) + eps / 2 * ‖x‖ ^ 2

/-- Definitional equation for `standardElasticNetObj`. -/
theorem standardElasticNetObj_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam0 eps : ℝ)
    (x : EuclideanSpace ℝ n) :
    standardElasticNetObj A y lam0 eps x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 +
        lam0 * (∑ i, |x i|) + eps / 2 * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem standardElasticNetObj_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam0 eps : ℝ)
    (x : EuclideanSpace ℝ n) :
    standardElasticNetObj A y lam0 eps x =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 +
        lam0 * (∑ i, |x i|) + eps / 2 * ‖x‖ ^ 2 :=
  rfl

/-- Predicate that `x : EuclideanSpace ℝ n` globally minimizes `standardElasticNetObj`. -/
def IsStandardElasticNetMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam0 eps : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  ∀ z : EuclideanSpace ℝ n,
    standardElasticNetObj A y lam0 eps x ≤ standardElasticNetObj A y lam0 eps z

/-- Definitional equation for `IsStandardElasticNetMinimizer`. -/
theorem isStandardElasticNetMinimizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam0 eps : ℝ) (x : EuclideanSpace ℝ n) :
    IsStandardElasticNetMinimizer A y lam0 eps x =
      (∀ z : EuclideanSpace ℝ n,
        standardElasticNetObj A y lam0 eps x ≤ standardElasticNetObj A y lam0 eps z) :=
  rfl

@[simp, grind =]
theorem isStandardElasticNetMinimizer_iff {A : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {lam0 eps : ℝ} {x : EuclideanSpace ℝ n} :
    IsStandardElasticNetMinimizer A y lam0 eps x ↔
      ∀ z : EuclideanSpace ℝ n,
        standardElasticNetObj A y lam0 eps x ≤ standardElasticNetObj A y lam0 eps z :=
  Iff.rfl

end Objectives

section SplitDefs

variable {m n : Type*}

/-- Augmented dictionary `[A, -A]` on `n ⊕ n` used to rewrite standard unconstrained Elastic-Net as
a non-negative Elastic-Net instance. -/
def augmentedDict (A : Matrix m n ℝ) : Matrix m (n ⊕ n) ℝ :=
  Matrix.of fun i ↦ Sum.elim (A i) (-A i)

/-- Definitional equation for `augmentedDict`. -/
theorem augmentedDict_def (A : Matrix m n ℝ) :
    augmentedDict A = Matrix.of fun i ↦ Sum.elim (A i) (-A i) :=
  rfl

@[simp, grind =]
theorem augmentedDict_apply_inl (A : Matrix m n ℝ) (i : m) (j : n) :
    augmentedDict A i (.inl j) = A i j :=
  rfl

@[simp, grind =]
theorem augmentedDict_apply_inr (A : Matrix m n ℝ) (i : m) (j : n) :
    augmentedDict A i (.inr j) = -A i j :=
  rfl

/-- Non-negative positive/negative splitting `(x_+, x_-)` of a vector `x : EuclideanSpace ℝ n`. -/
def posNegSplit (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ (n ⊕ n) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ max (x i) 0) (fun i ↦ max (-x i) 0))

/-- Definitional equation for `posNegSplit`. -/
theorem posNegSplit_def (x : EuclideanSpace ℝ n) :
    posNegSplit x = WithLp.toLp 2 (Sum.elim (fun i ↦ max (x i) 0) (fun i ↦ max (-x i) 0)) :=
  rfl

@[simp, grind =]
theorem posNegSplit_apply_inl (x : EuclideanSpace ℝ n) (i : n) :
    posNegSplit x (.inl i) = max (x i) 0 :=
  rfl

@[simp, grind =]
theorem posNegSplit_apply_inr (x : EuclideanSpace ℝ n) (i : n) :
    posNegSplit x (.inr i) = max (-x i) 0 :=
  rfl

/-- Every component of `posNegSplit x` is nonnegative. -/
theorem zero_le_posNegSplit (x : EuclideanSpace ℝ n) : 0 ≤ posNegSplit x := by
  rintro (i | i) <;> simp

/-- Recombination `z^+ - z^-` of a split vector `z : EuclideanSpace ℝ (n ⊕ n)`. -/
def posNegRecombine (z : EuclideanSpace ℝ (n ⊕ n)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i ↦ z (.inl i) - z (.inr i)

/-- Definitional equation for `posNegRecombine`. -/
theorem posNegRecombine_def (z : EuclideanSpace ℝ (n ⊕ n)) :
    posNegRecombine z = WithLp.toLp 2 fun i ↦ z (.inl i) - z (.inr i) :=
  rfl

@[simp, grind =]
theorem posNegRecombine_apply (z : EuclideanSpace ℝ (n ⊕ n)) (i : n) :
    posNegRecombine z i = z (.inl i) - z (.inr i) :=
  rfl

@[simp]
theorem posNegRecombine_posNegSplit (x : EuclideanSpace ℝ n) :
    posNegRecombine (posNegSplit x) = x := by
  ext i
  rcases le_total (x i) 0 with hx | hx <;> simp [hx]

end SplitDefs

section SplitEquiv

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private lemma augmentedDict_mulVec (A : Matrix m n ℝ) (z : EuclideanSpace ℝ (n ⊕ n)) :
    augmentedDict A *ᵥ z.ofLp = A *ᵥ (posNegRecombine z).ofLp := by
  ext j
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, augmentedDict_apply_inl,
    augmentedDict_apply_inr, posNegRecombine_apply, neg_mul, mul_sub]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact equality between `primalObj` at `posNegSplit x` and `standardElasticNetObj` at `x`. -/
theorem primalObj_posNegSplit_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam0 eps : ℝ)
    (x : EuclideanSpace ℝ n) :
    primalObj (augmentedDict A) y (WithLp.toLp 2 fun _ ↦ lam0) eps (posNegSplit x) =
      standardElasticNetObj A y lam0 eps x := by
  rw [primalObj_eq_sum, augmentedDict_mulVec, posNegRecombine_posNegSplit,
    standardElasticNetObj_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, posNegSplit_apply_inl, posNegSplit_apply_inr]
  have habs : ∑ i : n, (lam0 * max (x i) 0 + lam0 * max (-x i) 0) = lam0 * ∑ i : n, |x i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (x i) 0 with hx | hx
    · have hnx : 0 ≤ -x i := by linarith
      simp [max_eq_right hx, max_eq_left hnx, abs_of_nonpos hx]
    · have hnx : -x i ≤ 0 := by linarith
      simp [max_eq_left hx, max_eq_right hnx, abs_of_nonneg hx]
  have hsq : ∑ i : n, ((max (x i) 0) ^ 2 + (max (-x i) 0) ^ 2) = ∑ i : n, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (x i) 0 with hx | hx
    · have hnx : 0 ≤ -x i := by linarith
      simp [max_eq_right hx, max_eq_left hnx]
    · have hnx : -x i ≤ 0 := by linarith
      simp [max_eq_left hx, max_eq_right hnx]
  have hsum_sq :
      (∑ a₁ : n, max (x a₁) 0 ^ 2 + ∑ a₂ : n, max (-x a₂) 0 ^ 2) = ∑ i : n, x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact hsq
  calc 1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 +
        (∑ a₁ : n, lam0 * max (x a₁) 0 + ∑ a₂ : n, lam0 * max (-x a₂) 0) +
        eps / 2 * (∑ a₁ : n, max (x a₁) 0 ^ 2 + ∑ a₂ : n, max (-x a₂) 0 ^ 2)
      = 1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 +
          ∑ i : n, (lam0 * max (x i) 0 + lam0 * max (-x i) 0) +
          eps / 2 * (∑ a₁ : n, max (x a₁) 0 ^ 2 + ∑ a₂ : n, max (-x a₂) 0 ^ 2) := by
        rw [← Finset.sum_add_distrib]
    _ = 1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 + lam0 * ∑ i : n, |x i| +
          eps / 2 * ∑ i : n, x i ^ 2 := by
        rw [habs, hsum_sq]
    _ = 1 / 2 * ∑ x_1, (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp x_1 ^ 2 +
          lam0 * ∑ x_1, |x.ofLp x_1| + eps / 2 * ‖x‖ ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq]

/-- Recombining any nonnegative `z` does not increase the objective when `0 ≤ λ₀` and `0 ≤ ε`. -/
theorem standardElasticNetObj_posNegRecombine_le (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam0 eps : ℝ} (hlam0 : 0 ≤ lam0) (heps : 0 ≤ eps) {z : EuclideanSpace ℝ (n ⊕ n)}
    (hz : 0 ≤ z) :
    standardElasticNetObj A y lam0 eps (posNegRecombine z) ≤
      primalObj (augmentedDict A) y (WithLp.toLp 2 fun _ ↦ lam0) eps z := by
  rw [primalObj_eq_sum, augmentedDict_mulVec, standardElasticNetObj_apply,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, PiLp.sub_apply, posNegRecombine_apply]
  have hl1 : lam0 * ∑ i : n, |z (.inl i) - z (.inr i)| ≤
      ∑ i : n, (lam0 * z (.inl i) + lam0 * z (.inr i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi1 : 0 ≤ z (.inl i) := hz (.inl i)
    have hi2 : 0 ≤ z (.inr i) := hz (.inr i)
    have habs : |z (.inl i) - z (.inr i)| ≤ z (.inl i) + z (.inr i) := by
      calc |z (.inl i) - z (.inr i)| ≤ |z (.inl i)| + |z (.inr i)| := abs_sub _ _
        _ = z (.inl i) + z (.inr i) := by rw [abs_of_nonneg hi1, abs_of_nonneg hi2]
    calc lam0 * |z (.inl i) - z (.inr i)| ≤ lam0 * (z (.inl i) + z (.inr i)) :=
          mul_le_mul_of_nonneg_left habs hlam0
      _ = lam0 * z (.inl i) + lam0 * z (.inr i) := mul_add _ _ _
  have hl2 : eps / 2 * ∑ i : n, (z (.inl i) - z (.inr i)) ^ 2 ≤
      eps / 2 * ∑ i : n, (z (.inl i) ^ 2 + z (.inr i) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by linarith)
    have hi1 : 0 ≤ z (.inl i) := hz (.inl i)
    have hi2 : 0 ≤ z (.inr i) := hz (.inr i)
    nlinarith
  have hl1' : lam0 * ∑ i : n, |z (.inl i) - z (.inr i)| ≤
      ∑ i : n, lam0 * z (.inl i) + ∑ i : n, lam0 * z (.inr i) := by
    rw [← Finset.sum_add_distrib]
    exact hl1
  have hl2' : eps / 2 * ∑ i : n, (z (.inl i) - z (.inr i)) ^ 2 ≤
      eps / 2 * (∑ i : n, z (.inl i) ^ 2 + ∑ i : n, z (.inr i) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact hl2
  linarith

/-- Equivalence between standard unconstrained Elastic-Net minimization and the augmented
non-negative Elastic-Net formulation `(P)`. -/
theorem isStandardElasticNetMinimizer_iff_isPrimalMinimizer (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam0 eps : ℝ} (hlam0 : 0 ≤ lam0) (heps : 0 ≤ eps)
    (x : EuclideanSpace ℝ n) :
    IsStandardElasticNetMinimizer A y lam0 eps x ↔
      IsPrimalMinimizer (augmentedDict A) y (WithLp.toLp 2 fun _ ↦ lam0) eps (posNegSplit x) := by
  refine ⟨fun hx ↦ ⟨zero_le_posNegSplit x, fun z hz ↦ ?_⟩, fun hz z ↦ ?_⟩
  · rw [primalObj_posNegSplit_eq]
    exact (hx (posNegRecombine z)).trans
      (standardElasticNetObj_posNegRecombine_le A y hlam0 heps hz)
  · rw [← primalObj_posNegSplit_eq A y lam0 eps x, ← primalObj_posNegSplit_eq A y lam0 eps z]
    exact hz.2 (posNegSplit z) (zero_le_posNegSplit z)

end SplitEquiv

/-! ### 3. Primal-dual gap identity, strong duality, and KKT optimality -/

section Duality

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
private lemma zero_le_iff_apply {x : EuclideanSpace ℝ n} :
    (0 : EuclideanSpace ℝ n) ≤ x ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

private lemma scalar_posPart_gap (s x eps : ℝ) (heps : eps ≠ 0) :
    -s * x + eps / 2 * x ^ 2 + 1 / (2 * eps) * (max s 0) ^ 2 =
      eps / 2 * (x - 1 / eps * max s 0) ^ 2 + max 0 (-s) * x := by
  rcases le_total s 0 with hs | hs
  · have hns : 0 ≤ -s := neg_nonneg.mpr hs
    rw [max_eq_right hs, max_eq_right hns]
    ring_nf
  · have hns : -s ≤ 0 := neg_nonpos.mpr hs
    rw [max_eq_left hs, max_eq_left hns]
    field_simp [heps]
    ring

/-- Exact algebraic primal-dual duality gap identity for `(P)` and `(D)`:
`P(x) - D(u) = (1/2) ‖y - A x - u‖₂² + (ε/2) ‖x - ε⁻¹ [Aᵀ u - λ]_+‖₂²
  + ∑ i, max(0, λ_i - (Aᵀ u)_i) x_i`. -/
theorem primalObj_sub_dualObj_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : eps ≠ 0)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    primalObj A y lam eps x - dualObj A y lam eps u =
      1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u‖ ^ 2 +
        eps / 2 * ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 +
        ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i := by
  rw [primalObj_eq_sum, dualObj_eq_sum]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply,
    posPart_apply, smul_eq_mul]
  have hdata :
      1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 -
          (1 / 2 * ∑ j, (y j) ^ 2 - 1 / 2 * ∑ j, (y j - u j) ^ 2) =
        1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j - u j) ^ 2 -
          ∑ i, (Aᵀ *ᵥ u.ofLp) i * x i := by
    have hadj : ∑ j, (A *ᵥ x.ofLp) j * u j = ∑ i, (Aᵀ *ᵥ u.ofLp) i * x i := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [transpose_apply]
      ring
    have hsq : ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 - ∑ j, (y j) ^ 2 + ∑ j, (y j - u j) ^ 2 =
        ∑ j, (y j - (A *ᵥ x.ofLp) j - u j) ^ 2 - 2 * ∑ j, (A *ᵥ x.ofLp) j * u j := by
      calc ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 - ∑ j, (y j) ^ 2 + ∑ j, (y j - u j) ^ 2
          = ∑ j, ((y j - (A *ᵥ x.ofLp) j) ^ 2 - (y j) ^ 2 + (y j - u j) ^ 2) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ j, ((y j - (A *ᵥ x.ofLp) j - u j) ^ 2 - 2 * ((A *ᵥ x.ofLp) j * u j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ j, (y j - (A *ᵥ x.ofLp) j - u j) ^ 2 - 2 * ∑ j, (A *ᵥ x.ofLp) j * u j := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    linarith
  have hcoord :
      (∑ i, lam i * x i - ∑ i, (Aᵀ *ᵥ u.ofLp) i * x i) + eps / 2 * ∑ i, (x i) ^ 2 +
          1 / (2 * eps) * ∑ i, (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2 =
        eps / 2 * ∑ i, (x i - 1 / eps * max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2 +
          ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i := by
    calc (∑ i, lam i * x i - ∑ i, (Aᵀ *ᵥ u.ofLp) i * x i) + eps / 2 * ∑ i, (x i) ^ 2 +
          1 / (2 * eps) * ∑ i, (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2
        = ∑ i, (lam i * x i - (Aᵀ *ᵥ u.ofLp) i * x i + eps / 2 * (x i) ^ 2 +
            1 / (2 * eps) * (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2) := by
          simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = ∑ i, (eps / 2 * (x i - 1 / eps * max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2 +
            max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := scalar_posPart_gap ((Aᵀ *ᵥ u.ofLp) i - lam i) (x i) eps heps
          rw [show -((Aᵀ *ᵥ u.ofLp) i - lam i) = lam i - (Aᵀ *ᵥ u.ofLp) i by ring] at h
          linarith
      _ = eps / 2 * ∑ i, (x i - 1 / eps * max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0) ^ 2 +
            ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- Weak duality: for every `x ≥ 0`, every `u`, and `0 < ε`, `D(u) ≤ P(x)`. -/
theorem dualObj_le_primalObj (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ n} (hx : 0 ≤ x) (u : EuclideanSpace ℝ m) :
    dualObj A y lam eps u ≤ primalObj A y lam eps x := by
  have hgap := primalObj_sub_dualObj_eq A y lam heps.ne' x u
  have h1 : 0 ≤ 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u‖ ^ 2 := by positivity
  have h2 : 0 ≤ eps / 2 * ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 :=
    by positivity
  have h3 : 0 ≤ ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_left _ _) (hx i)
  linarith

/-- Exact zero-duality-gap characterization for `x ≥ 0` and `0 < ε`:
`P(x) = D(u)` iff `u = y - A x` and `x = ε⁻¹ [Aᵀ u - λ]_+`. -/
theorem primalObj_eq_dualObj_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ n} (hx : 0 ≤ x) (u : EuclideanSpace ℝ m) :
    primalObj A y lam eps x = dualObj A y lam eps u ↔
      u = y - WithLp.toLp 2 (A *ᵥ x.ofLp) ∧
        x = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam) := by
  have hgap := primalObj_sub_dualObj_eq A y lam heps.ne' x u
  have h1 : 0 ≤ 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u‖ ^ 2 := by positivity
  have h2 : 0 ≤ eps / 2 * ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 :=
    by positivity
  have h3 : 0 ≤ ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_max_left _ _) (hx i)
  constructor
  · intro heq
    have hsq1 : ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u‖ ^ 2 = 0 := by linarith
    have heps2_pos : 0 < eps / 2 := by positivity
    have hmul2 :
        eps / 2 * ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 = 0 := by
      linarith
    have hsq2 : ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul2).resolve_left heps2_pos.ne'
    have hn1 : y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
    have hn2 : x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq2)
    exact ⟨(sub_eq_zero.mp hn1).symm, sub_eq_zero.mp hn2⟩
  · rintro ⟨hu, hx_eq⟩
    have ht1 : 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ x.ofLp) - u‖ ^ 2 = 0 := by simp [hu]
    have ht2 :
        eps / 2 * ‖x - (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 = 0 := by
      rw [← hx_eq, sub_self, norm_zero]
      norm_num
    have ht3 : ∑ i, max 0 (lam i - (Aᵀ *ᵥ u.ofLp) i) * x i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases le_total (lam i - (Aᵀ *ᵥ u.ofLp) i) 0 with hle | hlt
      · simp [max_eq_left hle]
      · have hx_i : x i = 0 := by
          have hsub : (Aᵀ *ᵥ u.ofLp) i - lam i ≤ 0 := by linarith
          have hcoord := congr_fun (congrArg WithLp.ofLp hx_eq) i
          simp only [PiLp.smul_apply, PiLp.sub_apply, posPart_apply, smul_eq_mul] at hcoord
          rw [max_eq_right hsub, mul_zero] at hcoord
          exact hcoord
        simp [hx_i]
    linarith

/-- Second-order Taylor expansion of `primalObj A y lam eps` around any point `x`:
`P(z) - P(x) = (1/2) ‖A(z - x)‖₂² + (ε/2) ‖z - x‖₂²
  + ∑ i, (ε x_i - ((Aᵀ (y - A x))_i - λ_i)) (z_i - x_i)`. -/
theorem primalObj_sub_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (x z : EuclideanSpace ℝ n) :
    primalObj A y lam eps z - primalObj A y lam eps x =
      1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 + eps / 2 * ‖z - x‖ ^ 2 +
        ∑ i, (eps * x i - ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) *
          (z i - x i) := by
  rw [primalObj_eq_sum, primalObj_eq_sum]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  have hlin_data : ∑ j, (y j - (A *ᵥ x.ofLp) j) * (A *ᵥ (z - x).ofLp) j =
      ∑ i, (Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i * (z i - x i) := by
    simp only [mulVec, dotProduct, PiLp.sub_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [transpose_apply]
    ring
  have hdata :
      1 / 2 * ∑ j, (y j - (A *ᵥ z.ofLp) j) ^ 2 - 1 / 2 * ∑ j, (y j - (A *ᵥ x.ofLp) j) ^ 2 =
        1 / 2 * ∑ j, (A *ᵥ (z - x).ofLp) j ^ 2 -
          ∑ j, (y j - (A *ᵥ x.ofLp) j) * (A *ᵥ (z - x).ofLp) j := by
    have hmul : ∀ j, (A *ᵥ (z - x).ofLp) j = (A *ᵥ z.ofLp) j - (A *ᵥ x.ofLp) j := fun j ↦ by
      simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    simp only [hmul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hreg :
      (∑ i, lam i * z i - ∑ i, lam i * x i) +
          (eps / 2 * ∑ i, z i ^ 2 - eps / 2 * ∑ i, x i ^ 2) =
        eps / 2 * ∑ i, (z i - x i) ^ 2 +
          ∑ i, (eps * x i + lam i) * (z i - x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum :
      ∑ i, (eps * x i + lam i) * (z i - x i) -
          ∑ i, (Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i * (z i - x i) =
        ∑ i, (eps * x i - ((Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) i - lam i)) *
          (z i - x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- Coercive existence of a global minimizer for the non-negative Elastic-Net problem `(P)` when
`0 ≤ λ` and `0 < ε`. -/
theorem exists_isPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    ∃ x : EuclideanSpace ℝ n, IsPrimalMinimizer A y lam eps x := by
  let R : ℝ := Real.sqrt (2 * primalObj A y lam eps 0 / eps) + 1
  let K : Set (EuclideanSpace ℝ n) := {x | 0 ≤ x} ∩ Metric.closedBall 0 R
  have hclosed_orth : IsClosed {x : EuclideanSpace ℝ n | 0 ≤ x} := by
    have heq : {x : EuclideanSpace ℝ n | 0 ≤ x} =
        ⋂ i : n, {x : EuclideanSpace ℝ n | 0 ≤ x i} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact Iff.rfl
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i)
  have hcompact : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ n) R).inter_left
    hclosed_orth
  have hP0_nonneg : 0 ≤ primalObj A y lam eps 0 := by
    rw [primalObj_apply]
    simp
  have hR_nonneg : 0 ≤ R := by simp only [R]; positivity
  have h0K : (0 : EuclideanSpace ℝ n) ∈ K :=
    ⟨show (0 : EuclideanSpace ℝ n) ≤ 0 from le_rfl,
      by simp only [Metric.mem_closedBall, dist_self]; exact hR_nonneg⟩
  obtain ⟨x, hxK, hxmin⟩ :=
    hcompact.exists_isMinOn ⟨0, h0K⟩ (continuous_primalObj A y lam eps).continuousOn
  refine ⟨x, hxK.1, fun z hz ↦ ?_⟩
  by_cases hzR : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) R
  · exact hxmin ⟨hz, hzR⟩
  · have hnorm_gt : R < ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hzR
      exact hzR
    have hsq : 2 * primalObj A y lam eps 0 / eps < ‖z‖ ^ 2 := by
      have hsqrt_le : Real.sqrt (2 * primalObj A y lam eps 0 / eps) < R := by simp [R]
      have h1 : Real.sqrt (2 * primalObj A y lam eps 0 / eps) ^ 2 < R ^ 2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) hR_nonneg).mpr hsqrt_le
      have h2 : R ^ 2 < ‖z‖ ^ 2 := (sq_lt_sq₀ hR_nonneg (norm_nonneg z)).mpr hnorm_gt
      have harg_nonneg : 0 ≤ 2 * primalObj A y lam eps 0 / eps :=
        div_nonneg (mul_nonneg two_pos.le hP0_nonneg) heps.le
      rw [Real.sq_sqrt harg_nonneg] at h1
      exact h1.trans h2
    have hP0_lt : primalObj A y lam eps 0 < primalObj A y lam eps z := by
      have hnonneg_sq : 0 ≤ 1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ^ 2 := by positivity
      have hnonneg_lin : 0 ≤ inner ℝ lam z := by
        rw [inner_eq_sum]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (hz i)
      have heps_sq : primalObj A y lam eps 0 < eps / 2 * ‖z‖ ^ 2 := by
        calc primalObj A y lam eps 0
            = eps / 2 * (2 * primalObj A y lam eps 0 / eps) := by field_simp [heps.ne']
          _ < eps / 2 * ‖z‖ ^ 2 := mul_lt_mul_of_pos_left hsq (by linarith)
      have hPz : primalObj A y lam eps z =
          1 / 2 * ‖y - WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ^ 2 + inner ℝ lam z + eps / 2 * ‖z‖ ^ 2 :=
        primalObj_apply A y lam eps z
      linarith
    exact (hxmin h0K).trans hP0_lt.le

/-- Any minimizer `x` of `(P)` satisfies the fixed-point KKT relation
`x = ε⁻¹ [Aᵀ (y - A x) - λ]_+`. -/
theorem primal_kkt_of_isPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ n} (hx : IsPrimalMinimizer A y lam eps x) :
    x = (1 / eps) •
      posPart (WithLp.toLp 2 (Aᵀ *ᵥ (y - WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp) - lam) := by
  let u : EuclideanSpace ℝ m := y - WithLp.toLp 2 (A *ᵥ x.ofLp)
  let g : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i)
  have hvar : ∀ z : EuclideanSpace ℝ n, 0 ≤ z → 0 ≤ ∑ i, g i * (z i - x i) := by
    intro z hz
    by_contra hneg
    obtain ⟨c, hlt⟩ : ∃ c : ℝ, ∑ i, g i * (z i - x i) = -c ∧ 0 < c :=
      ⟨-(∑ i, g i * (z i - x i)), by ring, neg_pos.mpr (not_le.mp hneg)⟩
    let q : ℝ := 1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (z - x).ofLp)‖ ^ 2 + eps / 2 * ‖z - x‖ ^ 2
    have hq_nonneg : 0 ≤ q := by positivity
    have hdenom_pos : 0 < 2 * (q + 1) := by positivity
    let t : ℝ := min (1 / 2) (c / (2 * (q + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hlt.2 hdenom_pos)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_bound : t ≤ c / (2 * (q + 1)) := min_le_right _ _
    let xt : EuclideanSpace ℝ n := x + t • (z - x)
    have hxt_nonneg : 0 ≤ xt := zero_le_iff_apply.mpr fun i ↦ by
      have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (sub_nonneg.mpr ht_le_one) (hx.1 i)
      have h2 : 0 ≤ t * z i := mul_nonneg ht_pos.le (hz i)
      have hcomp : xt i = x i + t * (z i - x i) := rfl
      linarith
    have hdiff := primalObj_sub_eq A y lam eps x xt
    have hxt_sub : xt - x = t • (z - x) := add_sub_cancel_left x (t • (z - x))
    have hquad_xt :
        1 / 2 * ‖WithLp.toLp 2 (A *ᵥ (xt - x).ofLp)‖ ^ 2 + eps / 2 * ‖xt - x‖ ^ 2 = t ^ 2 * q := by
      rw [hxt_sub]
      have hmul : WithLp.toLp 2 (A *ᵥ (t • (z - x)).ofLp) =
          t • WithLp.toLp 2 (A *ᵥ (z - x).ofLp) := by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      rw [hmul, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [q]
      ring
    have hlin_xt :
        ∑ i, (eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i)) * (xt i - x i) = -t * c := by
      calc ∑ i, (eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i)) * (xt i - x i)
          = ∑ i, g i * (t * (z i - x i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [g, u, xt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        _ = t * ∑ i, g i * (z i - x i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = -t * c := by rw [hlt.1]; ring
    have hP_le : primalObj A y lam eps x ≤ primalObj A y lam eps xt := hx.2 xt hxt_nonneg
    have htq_lt : t * q < c / 2 := by
      have hlt_q1 : q < q + 1 := lt_add_one q
      calc t * q ≤ (c / (2 * (q + 1))) * q := mul_le_mul_of_nonneg_right ht_bound hq_nonneg
        _ < (c / (2 * (q + 1))) * (q + 1) :=
            mul_lt_mul_of_pos_left hlt_q1 (div_pos hlt.2 hdenom_pos)
        _ = c / 2 := by field_simp [hdenom_pos.ne']
    have hstrict : t ^ 2 * q - t * c < 0 := by nlinarith
    have hdiff' : primalObj A y lam eps xt - primalObj A y lam eps x = t ^ 2 * q - t * c := by
      rw [hdiff, hquad_xt, hlin_xt]
      ring
    linarith
  let xstar : EuclideanSpace ℝ n :=
    (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)
  have hxstar_nonneg : 0 ≤ xstar := zero_le_iff_apply.mpr fun i ↦ by
    have hcomp : xstar i = 1 / eps * posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam) i := rfl
    rw [hcomp]
    exact mul_nonneg (by positivity) (posPart_nonneg _ i)
  have hsum_ge := hvar xstar hxstar_nonneg
  have hterm_le : ∀ i : n, g i * (xstar i - x i) ≤ 0 := fun i ↦ by
    by_cases hle : (Aᵀ *ᵥ u.ofLp) i - lam i ≤ 0
    · have hxi_star : xstar i = 0 := by simp [xstar, posPart_apply, hle]
      have hgi : 0 ≤ g i := by
        have h1 : 0 ≤ eps * x i := mul_nonneg heps.le (hx.1 i)
        change 0 ≤ eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i)
        linarith
      rw [hxi_star, zero_sub, mul_neg, neg_nonpos]
      exact mul_nonneg hgi (hx.1 i)
    · have hlt : 0 < (Aᵀ *ᵥ u.ofLp) i - lam i := not_le.mp hle
      have hxi_star : xstar i = 1 / eps * ((Aᵀ *ᵥ u.ofLp) i - lam i) := by
        simp [xstar, posPart_apply, hlt.le]
      have hgi_eq : g i = eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i) := rfl
      have hdiff : xstar i - x i = -(1 / eps) * g i := by
        rw [hxi_star, hgi_eq]
        field_simp [heps.ne']
        ring
      rw [hdiff]
      have hsq_nonneg : 0 ≤ (1 / eps) * g i ^ 2 := by positivity
      linarith [show g i * (-(1 / eps) * g i) = -((1 / eps) * g i ^ 2) by ring]
  have hterm_eq : ∀ i : n, g i * (xstar i - x i) = 0 := fun i ↦ by
    have hsingle := Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hterm_le j)) (Finset.mem_univ i)
    simp only [Finset.sum_neg_distrib] at hsingle
    linarith [hterm_le i]
  ext i
  have hi := hterm_eq i
  by_cases hle : (Aᵀ *ᵥ u.ofLp) i - lam i ≤ 0
  · have hxi_star : xstar i = 0 := by simp [xstar, posPart_apply, hle]
    rw [hxi_star]
    by_contra hx0
    have hx_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hx0)
    have hgi_pos : 0 < g i := by
      have h1 : 0 < eps * x i := mul_pos heps hx_pos
      change 0 < eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i)
      linarith
    have hneg_prod : g i * (xstar i - x i) < 0 := by
      rw [hxi_star, zero_sub, mul_neg, neg_lt_zero]
      exact mul_pos hgi_pos hx_pos
    exact hneg_prod.ne hi
  · have hlt : 0 < (Aᵀ *ᵥ u.ofLp) i - lam i := not_le.mp hle
    have hxi_star : xstar i = 1 / eps * ((Aᵀ *ᵥ u.ofLp) i - lam i) := by
      simp [xstar, posPart_apply, hlt.le]
    have hgi_eq : g i = eps * x i - ((Aᵀ *ᵥ u.ofLp) i - lam i) := rfl
    have hdiff : xstar i - x i = -(1 / eps) * g i := by
      rw [hxi_star, hgi_eq]
      field_simp [heps.ne']
      ring
    have hprod : g i * (xstar i - x i) = -(1 / eps) * g i ^ 2 := by
      rw [hdiff]
      ring
    have hsq_zero : (1 / eps) * g i ^ 2 = 0 := by linarith
    have hgi_zero : g i = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_zero).resolve_left (by positivity))
    rw [hgi_zero, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm

/-- Primal-dual KKT optimality equivalence: for `0 ≤ λ` and `0 < ε`, `(x, u)` is a
primal-dual optimal pair iff `u = y - A x` and `x = ε⁻¹ [Aᵀ u - λ]_+`. -/
theorem isPrimalMinimizer_and_isDualMaximizer_iff_kkt (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (IsPrimalMinimizer A y lam eps x ∧ IsDualMaximizer A y lam eps u) ↔
      u = y - WithLp.toLp 2 (A *ᵥ x.ofLp) ∧
        x = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam) := by
  constructor
  · rintro ⟨hx, hu⟩
    obtain ⟨x0, hx0⟩ := exists_isPrimalMinimizer A y hlam heps
    let u0 : EuclideanSpace ℝ m := y - WithLp.toLp 2 (A *ᵥ x0.ofLp)
    have hx0_kkt : x0 = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u0.ofLp) - lam) :=
      primal_kkt_of_isPrimalMinimizer A y lam heps hx0
    have hgap0 : primalObj A y lam eps x0 = dualObj A y lam eps u0 :=
      (primalObj_eq_dualObj_iff A y lam heps hx0.1 u0).mpr ⟨rfl, hx0_kkt⟩
    have hP_le : primalObj A y lam eps x ≤ primalObj A y lam eps x0 := hx.2 x0 hx0.1
    have hD_le : dualObj A y lam eps u0 ≤ dualObj A y lam eps u := hu u0
    have hPD : dualObj A y lam eps u ≤ primalObj A y lam eps x :=
      dualObj_le_primalObj A y lam heps hx.1 u
    have heq : primalObj A y lam eps x = dualObj A y lam eps u := by linarith
    exact (primalObj_eq_dualObj_iff A y lam heps hx.1 u).mp heq
  · rintro ⟨hu, hx_eq⟩
    have hx_nonneg : 0 ≤ x := zero_le_iff_apply.mpr fun i ↦ by
      rw [hx_eq]
      exact mul_nonneg (by positivity) (posPart_nonneg _ i)
    have hgap : primalObj A y lam eps x = dualObj A y lam eps u :=
      (primalObj_eq_dualObj_iff A y lam heps hx_nonneg u).mpr ⟨hu, hx_eq⟩
    refine ⟨⟨hx_nonneg, fun z hz ↦ ?_⟩, fun v ↦ ?_⟩
    · rw [hgap]
      exact dualObj_le_primalObj A y lam heps hz u
    · rw [← hgap]
      exact dualObj_le_primalObj A y lam heps hx_nonneg v

/-- Unique existence of the primal minimizer `x⋆` when `0 ≤ λ` and `0 < ε`. -/
theorem existsUnique_isPrimalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    ∃! x : EuclideanSpace ℝ n, IsPrimalMinimizer A y lam eps x := by
  obtain ⟨x0, hx0⟩ := exists_isPrimalMinimizer A y hlam heps
  let u0 : EuclideanSpace ℝ m := y - WithLp.toLp 2 (A *ᵥ x0.ofLp)
  have hx0_kkt : x0 = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u0.ofLp) - lam) :=
    primal_kkt_of_isPrimalMinimizer A y lam heps hx0
  have hu0 : IsDualMaximizer A y lam eps u0 :=
    ((isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps x0 u0).mpr ⟨rfl, hx0_kkt⟩).2
  refine ⟨x0, hx0, fun x hx ↦ ?_⟩
  have h1 : x = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u0.ofLp) - lam) :=
    ((isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps x u0).mp ⟨hx, hu0⟩).2
  rw [h1, ← hx0_kkt]

/-- Unique existence of the dual maximizer `u⋆` when `0 ≤ λ` and `0 < ε`. -/
theorem existsUnique_isDualMaximizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    ∃! u : EuclideanSpace ℝ m, IsDualMaximizer A y lam eps u := by
  obtain ⟨x0, hx0⟩ := exists_isPrimalMinimizer A y hlam heps
  let u0 : EuclideanSpace ℝ m := y - WithLp.toLp 2 (A *ᵥ x0.ofLp)
  have hx0_kkt : x0 = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ u0.ofLp) - lam) :=
    primal_kkt_of_isPrimalMinimizer A y lam heps hx0
  have hu0 : IsDualMaximizer A y lam eps u0 :=
    ((isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps x0 u0).mpr ⟨rfl, hx0_kkt⟩).2
  refine ⟨u0, hu0, fun u hu ↦ ?_⟩
  exact ((isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps x0 u).mp ⟨hx0, hu⟩).1

/-- The unique minimizer `x⋆` of `(P)` when `0 ≤ λ` and `0 < ε` (defaulting to `0` otherwise). -/
noncomputable def primalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) : EuclideanSpace ℝ n := by
  classical
  exact if h : 0 ≤ lam ∧ 0 < eps then
    (existsUnique_isPrimalMinimizer A y h.1 h.2).choose
  else 0

/-- Definitional equation for `primalMinimizer`. -/
theorem primalMinimizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    primalMinimizer A y lam eps = by
      classical
      exact if h : 0 ≤ lam ∧ 0 < eps then
        (existsUnique_isPrimalMinimizer A y h.1 h.2).choose
      else 0 :=
  rfl

/-- `primalMinimizer A y lam eps` satisfies `IsPrimalMinimizer` when `0 ≤ λ` and `0 < ε`. -/
theorem isPrimalMinimizer_primalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    IsPrimalMinimizer A y lam eps (primalMinimizer A y lam eps) := by
  classical
  simpa [primalMinimizer, hlam, heps] using
    (existsUnique_isPrimalMinimizer A y hlam heps).choose_spec.1

/-- Nonnegativity `0 ≤ primalMinimizer A y lam eps` (unconditional since `0 ≤ 0`). -/
theorem zero_le_primalMinimizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    0 ≤ primalMinimizer A y lam eps := by
  classical
  by_cases h : 0 ≤ lam ∧ 0 < eps
  · simpa [primalMinimizer, h] using (isPrimalMinimizer_primalMinimizer A y h.1 h.2).1
  · simp [primalMinimizer, h]

/-- Coordinatewise nonnegativity `0 ≤ primalMinimizer A y lam eps i`. -/
theorem primalMinimizer_nonneg (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (i : n) :
    0 ≤ primalMinimizer A y lam eps i :=
  zero_le_primalMinimizer A y lam eps i

/-- Uniqueness helper: any primal minimizer equals `primalMinimizer A y lam eps`. -/
theorem eq_primalMinimizer_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ n} :
    IsPrimalMinimizer A y lam eps x ↔ x = primalMinimizer A y lam eps := by
  classical
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isPrimalMinimizer_primalMinimizer A y hlam heps⟩
  have hex := existsUnique_isPrimalMinimizer A y hlam heps
  simpa [primalMinimizer, hlam, heps] using hex.choose_spec.2 x hx

/-- The unique dual maximizer `u⋆ = y - A x⋆` of `(D)` when `0 ≤ λ` and `0 < ε`. -/
noncomputable def dualMaximizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) : EuclideanSpace ℝ m :=
  y - WithLp.toLp 2 (A *ᵥ (primalMinimizer A y lam eps).ofLp)

/-- Definitional equation for `dualMaximizer`. -/
theorem dualMaximizer_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    dualMaximizer A y lam eps = y - WithLp.toLp 2 (A *ᵥ (primalMinimizer A y lam eps).ofLp) :=
  rfl

/-- Primal-dual residual relation: `u⋆ = y - A x⋆`. -/
@[simp, grind =]
theorem dualMaximizer_eq_residual (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    dualMaximizer A y lam eps = y - WithLp.toLp 2 (A *ᵥ (primalMinimizer A y lam eps).ofLp) :=
  rfl

/-- Primal KKT relation: `x⋆ = ε⁻¹ [Aᵀ u⋆ - λ]_+`. -/
theorem primalMinimizer_eq_posPart (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    primalMinimizer A y lam eps =
      (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ (dualMaximizer A y lam eps).ofLp) - lam) :=
  primal_kkt_of_isPrimalMinimizer A y lam heps (isPrimalMinimizer_primalMinimizer A y hlam heps)

/-- `dualMaximizer A y lam eps` satisfies `IsDualMaximizer` when `0 ≤ λ` and `0 < ε`. -/
theorem isDualMaximizer_dualMaximizer (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    IsDualMaximizer A y lam eps (dualMaximizer A y lam eps) :=
  ((isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps
    (primalMinimizer A y lam eps) (dualMaximizer A y lam eps)).mpr
      ⟨dualMaximizer_eq_residual A y lam eps,
        primalMinimizer_eq_posPart A y hlam heps⟩).2

/-- Uniqueness helper: any dual maximizer equals `dualMaximizer A y lam eps`. -/
theorem eq_dualMaximizer_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {u : EuclideanSpace ℝ m} :
    IsDualMaximizer A y lam eps u ↔ u = dualMaximizer A y lam eps := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ isDualMaximizer_dualMaximizer A y hlam heps⟩
  have hex := existsUnique_isDualMaximizer A y hlam heps
  exact (hex.unique hu (isDualMaximizer_dualMaximizer A y hlam heps))

/-- Strong duality between `(P)` and `(D)`: `P(x⋆) = D(u⋆)`. -/
theorem strong_duality (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    primalObj A y lam eps (primalMinimizer A y lam eps) =
      dualObj A y lam eps (dualMaximizer A y lam eps) :=
  (primalObj_eq_dualObj_iff A y lam heps (zero_le_primalMinimizer A y lam eps)
    (dualMaximizer A y lam eps)).mpr
      ⟨dualMaximizer_eq_residual A y lam eps, primalMinimizer_eq_posPart A y hlam heps⟩

end Duality

/-! ### 4. Active support and closed-form solution -/

section ActiveSupport

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Active support `J⋆ = {i | x⋆(i) > 0}` of the non-negative Elastic-Net minimizer. -/
noncomputable def activeSupport (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) : Finset n :=
  Finset.univ.filter fun i ↦ 0 < primalMinimizer A y lam eps i

/-- Definitional equation for `activeSupport`. -/
theorem activeSupport_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) :
    activeSupport A y lam eps = Finset.univ.filter fun i ↦ 0 < primalMinimizer A y lam eps i :=
  rfl

@[simp, grind =]
theorem mem_activeSupport_iff (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (i : n) :
    i ∈ activeSupport A y lam eps ↔ 0 < primalMinimizer A y lam eps i := by
  simp [activeSupport]

/-- Outside `activeSupport A y lam eps`, every coordinate of `x⋆` vanishes. -/
theorem primalMinimizer_eq_zero_of_notMem_activeSupport (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n) (eps : ℝ)
    {i : n} (hi : i ∉ activeSupport A y lam eps) :
    primalMinimizer A y lam eps i = 0 := by
  have hle : primalMinimizer A y lam eps i ≤ 0 :=
    not_lt.mp (by simpa [mem_activeSupport_iff] using hi)
  exact le_antisymm hle (primalMinimizer_nonneg A y lam eps i)

/-- Normal equations satisfied by `x⋆_{J⋆}` on `J⋆ = activeSupport A y lam eps`:
`(A_{J⋆}ᵀ A_{J⋆} + ε I) x⋆_{J⋆} = A_{J⋆}ᵀ y - λ_{J⋆}`. -/
theorem activeSupport_linear_system [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps) :
    let J := activeSupport A y lam eps
    let AJ := restrictCols A J
    let xJ := restrictVec (primalMinimizer A y lam eps) J
    let lamJ := restrictVec lam J
    (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ)) *ᵥ xJ.ofLp = AJᵀ *ᵥ y.ofLp - lamJ.ofLp := by
  intro J AJ xJ lamJ
  let xOpt := primalMinimizer A y lam eps
  let uOpt := dualMaximizer A y lam eps
  have hAx : A *ᵥ xOpt.ofLp = AJ *ᵥ xJ.ofLp := by
    ext k
    simp only [mulVec, dotProduct, AJ, xJ, restrictCols_apply, restrictVec_apply]
    have hsub : ∑ i : n, A k i * xOpt i = ∑ i ∈ J, A k i * xOpt i :=
      (Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by
        rw [primalMinimizer_eq_zero_of_notMem_activeSupport A y lam eps hi, mul_zero]).symm
    rw [hsub, ← Finset.sum_attach J fun i ↦ A k i * xOpt i]
    rfl
  have hkkt := primalMinimizer_eq_posPart A y hlam heps
  ext j
  have hj_pos : 0 < xOpt j.1 := (mem_activeSupport_iff A y lam eps j.1).mp j.2
  have hkkt_j : xOpt j.1 = 1 / eps * max ((Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1) 0 := by
    simpa [xOpt, uOpt] using congr_fun (congrArg WithLp.ofLp hkkt) j.1
  have hdiff_pos : 0 < (Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1 := by
    by_contra hle
    have hle' : (Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1 ≤ 0 := not_lt.mp hle
    rw [max_eq_right hle', mul_zero] at hkkt_j
    linarith
  have heps_eq : eps * xOpt j.1 = (Aᵀ *ᵥ uOpt.ofLp) j.1 - lam j.1 := by
    rw [hkkt_j, max_eq_left hdiff_pos.le]
    field_simp [heps.ne']
  have hu_j : (Aᵀ *ᵥ uOpt.ofLp) j.1 = (AJᵀ *ᵥ y.ofLp) j - ((AJᵀ * AJ) *ᵥ xJ.ofLp) j := by
    have hu_eq : uOpt.ofLp = y.ofLp - AJ *ᵥ xJ.ofLp := by
      change (y - WithLp.toLp 2 (A *ᵥ xOpt.ofLp)).ofLp = y.ofLp - AJ *ᵥ xJ.ofLp
      rw [hAx]
      rfl
    rw [← mulVec_mulVec, hu_eq, mulVec_sub]
    rfl
  have hone : ((1 : Matrix ↥J ↥J ℝ) *ᵥ xJ.ofLp) j = xJ.ofLp j :=
    congr_fun (one_mulVec xJ.ofLp) j
  simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, hone, xJ, lamJ, restrictVec_apply]
  linarith

/-- Closed-form expression for `x⋆_{J⋆}` on the active support `J⋆ = activeSupport A y lam eps`:
`x⋆_{J⋆} = (A_{J⋆}ᵀ A_{J⋆} + ε I)⁻¹ (A_{J⋆}ᵀ y - λ_{J⋆})`. -/
theorem primalMinimizer_activeSupport_eq [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) :
    let J := activeSupport A y lam eps
    let AJ := restrictCols A J
    let xJ := restrictVec (primalMinimizer A y lam eps) J
    let lamJ := restrictVec lam J
    xJ.ofLp = (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ))⁻¹ *ᵥ (AJᵀ *ᵥ y.ofLp - lamJ.ofLp) := by
  intro J AJ xJ lamJ
  have hpos : (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ)).PosDef :=
    posDef_transpose_mul_self_add_smul_one AJ heps
  let _ := hpos.isUnit.invertible
  have hlin := activeSupport_linear_system A y hlam heps
  calc xJ.ofLp = (1 : Matrix ↥J ↥J ℝ) *ᵥ xJ.ofLp := (one_mulVec xJ.ofLp).symm
    _ = ((AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ))⁻¹ *
          (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ))) *ᵥ xJ.ofLp := by
        rw [Matrix.inv_mul_of_invertible]
    _ = (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ))⁻¹ *ᵥ
          ((AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ)) *ᵥ xJ.ofLp) := (mulVec_mulVec _ _ _).symm
    _ = (AJᵀ * AJ + eps • (1 : Matrix ↥J ↥J ℝ))⁻¹ *ᵥ (AJᵀ *ᵥ y.ofLp - lamJ.ofLp) := by
        rw [hlin]

end ActiveSupport

end Papers.arxiv_2110_07281
