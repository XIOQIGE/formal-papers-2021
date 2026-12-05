module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2109_03001.BlockSchur
public import Papers.arxiv_2109_03001.PRegularizedSubproblem
public import Papers.arxiv_2109_03001.Preliminaries

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Papers.arxiv_2109_03001.ULemma

/-!
# Hidden Convexity of the Backward Error Criterion

This module formalizes Section 4.2 (problem formulation, hidden-convexity reformulation, and
univariate convexity, Eqs. (15)–(20)) of Yang, Xia, and Wang (`arXiv:2109.03001v1`) in Lean with
standard axioms (global minimizer recovery via `(t^*, \lambda^*, z^*)` and sphere trust-region
bisection are formalized in `Papers.arxiv_2109_03001.BackwardErrorRecovery`):

1. **Problem definition and boundary regimes (`backwardErrorObj`, `backwardErrorVal`,
   `backwardError_eq_zero_of_solvable`, `backwardError_of_b_eq_zero`)**:
   for $A \in \mathbb{R}^{m \times n}$ with $\|A\| > 0$ and $b \in \mathbb{R}^m$, the backward
   error criterion (BE) (`\label{cost:1}`) minimizes
   $\|Ax - b\| / (\|A\|\|x\| + \|b\|)$. If $Ax = b$ is solvable, then any solution solves (BE)
   with $v(\mathrm{BE}) = 0$; if $b = 0$, the infimum over $x \neq 0$ equals
   $\sqrt{\lambda_{\min}(A^T A)} / \|A\|$.
2. **Epigraph lifting, U-lemma duality, and radial minimization (`backwardError_epigraph_iff`,
   `backwardError_uLemma_iff`, `backwardError_min_z_iff`)**:
   for $v(\mathrm{BE}) > 0$, $\|b\| > 0$, and $t > 0$, lifting $\|x\|^2 \ge z \ge 0$ and
   applying the U-lemma (`\label{cf:1}`) plus exact minimization over $z \ge 0$ (`\label{cf:12}`)
   yields the multiplier condition $\lambda > t \|A\|^2$.
3. **Homogenized block LMI and fractional change of variables (`backwardError_blockLMI_iff`,
   `backwardErrorW`, `backwardErrorT`, `backwardError_changeOfVars_iff`)**:
   homogenization (`\label{cf:2}`) and the bijection
   $w = \|b\|^2 - t\|b\|^2 - t^2\|A\|^2\|b\|^2 / (\lambda - t\|A\|^2)$ (`\label{cf:3}`) map
   $\lambda > t \|A\|^2$ onto $w < \|b\|^2$, $\lambda > 0$ with
   $t = 1 / (\|A\|^2/\lambda + \|b\|^2/(\|b\|^2 - w))$.
4. **Univariate reciprocal Schur-complement reformulation and convexity
   (`backwardError_schur_easy_iff`, `backwardError_schur_hard_iff`, `backwardError_schur_iff`,
   `backwardErrorDualEasy`, `backwardErrorDualHard`, `backwardErrorDomEasy`,
   `backwardErrorDomHard`, `backwardError_hidden_convexity_easy`,
   `backwardError_hidden_convexity_hard`, `backwardError_hidden_convexity`,
   `convex_backwardErrorDomEasy`, `convexOn_backwardErrorDualEasy`,
   `convex_backwardErrorDomHard`, `convexOn_backwardErrorDualHard`)**:
   applying the Schur complement (`\label{cf:4}`) reduces $v(\mathrm{BE})^2$ to the reciprocal of
   the infimum of a convex univariate function over the convex feasible domain
   $\{\lambda \in (0, \lambda_{\min}(A^T A)) : b^T A (A^T A - \lambda I)^{-1} A^T b < \|b\|^2\}$
   in the easy case $A^T b \notin \mathrm{Range}(A^T A - \lambda_{\min}(A^T A) I)$, or over
   $\{\lambda \in (0, \lambda_{\min}(A^T A)] : b^T A (A^T A - \lambda I)^+ A^T b < \|b\|^2\}$
   in the hard case $A^T b \in \mathrm{Range}(A^T A - \lambda_{\min}(A^T A) I)$.

## Main declarations

- `Papers.arxiv_2109_03001.backwardErrorObj`, `Papers.arxiv_2109_03001.backwardErrorVal`:
  objective $\|Ax - b\| / (\|A\|\|x\| + \|b\|)$ and optimal value $\inf_x$ of (BE).
- `Papers.arxiv_2109_03001.backwardError_eq_zero_of_solvable`,
  `Papers.arxiv_2109_03001.backwardError_of_b_eq_zero`: exact characterization of the
  consistent ($Ax = b$) and homogeneous ($b = 0$) boundary cases.
- `Papers.arxiv_2109_03001.backwardError_uLemma_iff`,
  `Papers.arxiv_2109_03001.backwardError_blockLMI_iff`,
  `Papers.arxiv_2109_03001.backwardError_changeOfVars_iff`: U-lemma, block LMI, and
  change-of-variables equivalences (`\label{cf:1}`, `\label{cf:2}`, `\label{cf:3}`).
- `Papers.arxiv_2109_03001.backwardErrorDualEasy`,
  `Papers.arxiv_2109_03001.backwardErrorDualHard`,
  `Papers.arxiv_2109_03001.backwardErrorDomEasy`,
  `Papers.arxiv_2109_03001.backwardErrorDomHard`: univariate dual objectives and feasible
  domains of Eq. (20) (`\label{cf:4}`).
- `Papers.arxiv_2109_03001.backwardError_hidden_convexity_easy`,
  `Papers.arxiv_2109_03001.backwardError_hidden_convexity_hard`,
  `Papers.arxiv_2109_03001.backwardError_hidden_convexity`: optimal-value hidden-convexity
  identities `backwardErrorVal A b ^ 2 = 1 / sInf (...)` (`\label{cf:4}`).
- `Papers.arxiv_2109_03001.convex_backwardErrorDomEasy`,
  `Papers.arxiv_2109_03001.convexOn_backwardErrorDualEasy`,
  `Papers.arxiv_2109_03001.convex_backwardErrorDomHard`,
  `Papers.arxiv_2109_03001.convexOn_backwardErrorDualHard`: convexity of the univariate dual
  domains and objectives (`main.tex`, line 487).
- `Papers.arxiv_2109_03001.backwardError_eq16_domain_erratum_counterexample`: counterexample
  demonstrating the omitted $b^T A (A^T A - \lambda I)^{-1/+} A^T b < \|b\|^2$ feasibility bound in
  Eq. (20) (`\label{cf:4}`).

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 4.2, Eq. (15) (`\label{cost:1}`) & boundary cases (lines 437–442):
  `backwardErrorObj`, `backwardErrorVal`, `backwardError_eq_zero_of_solvable`,
  `backwardError_of_b_eq_zero`.
- Section 4.2, Eqs. (16)–(20) (`\label{cf:1}`, `\label{cf:12}`, `\label{cf:2}`, `\label{cf:3}`,
  `\label{cf:4}`, lines 444–485):
  `backwardError_epigraph_iff`, `backwardError_uLemma_iff`, `backwardError_min_z_iff`,
  `backwardError_blockLMI_iff`, `backwardErrorW`, `backwardErrorT`,
  `backwardError_changeOfVars_iff`, `backwardError_schur_easy_iff`,
  `backwardError_schur_hard_iff`, `backwardError_schur_iff`, `backwardErrorDualEasy`,
  `backwardErrorDualHard`, `backwardErrorDomEasy`, `backwardErrorDomHard`,
  `backwardError_hidden_convexity_easy`, `backwardError_hidden_convexity_hard`,
  `backwardError_hidden_convexity`.
- Section 4.2, univariate convexity of Eq. (20) (`\label{cf:4}`, line 487):
  `convex_backwardErrorDomEasy`, `convexOn_backwardErrorDualEasy`,
  `convex_backwardErrorDomHard`, `convexOn_backwardErrorDualHard`.
-/

public section

open Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_03001

universe u

/-- Symmetry of the Gram matrix `Aᵀ * A` for a rectangular real matrix `A : Matrix m n ℝ`. -/
lemma isSymm_transpose_mul_self_rect {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) : (Aᵀ * A).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private lemma euclidNorm_eq_sqrt {k : Type*} [Fintype k] (x : k → ℝ) :
    euclidNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← Real.sqrt_sq (euclidNorm_nonneg x), euclidNorm_sq]

private lemma euclidNorm_neg {k : Type*} [Fintype k] (x : k → ℝ) :
    euclidNorm (-x) = euclidNorm x := by
  have h : -x = (-1 : ℝ) • x := by ext i; simp
  rw [h, euclidNorm_smul]
  norm_num

private lemma euclidNorm_zero_vec {k : Type*} [Fintype k] :
    euclidNorm (0 : k → ℝ) = 0 :=
  (euclidNorm_eq_zero_iff (0 : k → ℝ)).mpr rfl

/-! ### Backward Error Objective, Optimal Value, and Boundary Regimes -/

/-- Backward error objective `euclidNorm (A *ᵥ x - b) / (‖A‖ * euclidNorm x + euclidNorm b)` of
(`\label{cost:1}`), where `‖A‖` is the spectral (`L2` operator) norm of `A`. -/
noncomputable def backwardErrorObj {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  euclidNorm (A *ᵥ x - b) / (‖A‖ * euclidNorm x + euclidNorm b)

/-- Pointwise evaluation formula for `backwardErrorObj`. -/
lemma backwardErrorObj_apply {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    backwardErrorObj A b x =
      euclidNorm (A *ᵥ x - b) / (‖A‖ * euclidNorm x + euclidNorm b) := by
  rw [backwardErrorObj]

/-- Optimal value `v(BE) = sInf (Set.range (backwardErrorObj A b))` of (`\label{cost:1}`). -/
noncomputable def backwardErrorVal {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) : ℝ :=
  sInf (Set.range (backwardErrorObj A b))

/-- Definitional expansion of `backwardErrorVal`. -/
lemma backwardErrorVal_def {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    backwardErrorVal A b = sInf (Set.range (backwardErrorObj A b)) := by
  rw [backwardErrorVal]

/-- `backwardErrorObj A b x` is always nonnegative. -/
lemma backwardErrorObj_nonneg {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    0 ≤ backwardErrorObj A b x :=
  div_nonneg (euclidNorm_nonneg _)
    (add_nonneg (mul_nonneg (norm_nonneg A) (euclidNorm_nonneg x)) (euclidNorm_nonneg b))

/-- `Set.range (backwardErrorObj A b)` is bounded below by `0`. -/
lemma bddBelow_range_backwardErrorObj {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    BddBelow (Set.range (backwardErrorObj A b)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact backwardErrorObj_nonneg A b x⟩

/-- `backwardErrorVal A b` is always nonnegative. -/
lemma backwardErrorVal_nonneg {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    0 ≤ backwardErrorVal A b :=
  le_csInf ⟨backwardErrorObj A b 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ backwardErrorObj_nonneg A b x

/-- `backwardErrorVal A b` is bounded above by `backwardErrorObj A b x` for every `x`. -/
lemma backwardErrorVal_le {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    backwardErrorVal A b ≤ backwardErrorObj A b x :=
  csInf_le (bddBelow_range_backwardErrorObj A b) ⟨x, rfl⟩

/-- Any universal lower bound `c ≤ backwardErrorObj A b x` implies `c ≤ backwardErrorVal A b`. -/
lemma le_backwardErrorVal {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) {c : ℝ}
    (hc : ∀ x : n → ℝ, c ≤ backwardErrorObj A b x) :
    c ≤ backwardErrorVal A b :=
  le_csInf ⟨backwardErrorObj A b 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hc x

/-- **Consistent linear system boundary case (line 441)**: if `A *ᵥ x₀ = b`, then `x₀` globally
minimizes `backwardErrorObj A b` with objective value `0`, and `backwardErrorVal A b = 0`. -/
theorem backwardError_eq_zero_of_solvable {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    {x₀ : n → ℝ} (hx₀ : A *ᵥ x₀ = b) :
    backwardErrorObj A b x₀ = 0 ∧
      (∀ x : n → ℝ, backwardErrorObj A b x₀ ≤ backwardErrorObj A b x) ∧
      backwardErrorVal A b = 0 := by
  have h0 : backwardErrorObj A b x₀ = 0 := by
    simp [backwardErrorObj, hx₀, euclidNorm_zero_vec]
  have hmin : ∀ x : n → ℝ, backwardErrorObj A b x₀ ≤ backwardErrorObj A b x := fun x ↦ by
    rw [h0]; exact backwardErrorObj_nonneg A b x
  have hval : backwardErrorVal A b = 0 := by
    refine le_antisymm ?_ (backwardErrorVal_nonneg A b)
    rw [← h0]
    exact csInf_le (bddBelow_range_backwardErrorObj A b) ⟨x₀, rfl⟩
  exact ⟨h0, hmin, hval⟩

/-- **Homogeneous (`b = 0`) boundary case (line 441)**: when `b = 0` and `0 < ‖A‖`, the infimum of
`backwardErrorObj A 0 x` over `x ≠ 0` equals `Real.sqrt hAtA.minEigenvalue / ‖A‖`. -/
theorem backwardError_of_b_eq_zero {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    sInf (backwardErrorObj A 0 '' {x : n → ℝ | x ≠ 0}) =
      Real.sqrt hAtA.minEigenvalue / ‖A‖ := by
  intro hAtA
  have hquad_norm : ∀ x : n → ℝ, x ⬝ᵥ (Aᵀ * A) *ᵥ x = euclidNorm (A *ᵥ x) ^ 2 := fun x ↦ by
    rw [euclidNorm_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  obtain ⟨v, hv_norm, hv_eig⟩ := hAtA.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := by
    rintro rfl; simp at hv_norm
  have hlam_nn : 0 ≤ hAtA.minEigenvalue := by
    have h1 : v ⬝ᵥ (Aᵀ * A) *ᵥ v = hAtA.minEigenvalue := by
      rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have h2 : 0 ≤ v ⬝ᵥ (Aᵀ * A) *ᵥ v := by
      rw [hquad_norm]; exact sq_nonneg _
    linarith
  have hv_enorm : euclidNorm v = 1 := by
    rw [euclidNorm_eq_sqrt, hv_norm, Real.sqrt_one]
  have hv_obj : backwardErrorObj A 0 v = Real.sqrt hAtA.minEigenvalue / ‖A‖ := by
    have hAv_sq : euclidNorm (A *ᵥ v) ^ 2 = hAtA.minEigenvalue := by
      rw [← hquad_norm, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hAv : euclidNorm (A *ᵥ v) = Real.sqrt hAtA.minEigenvalue := by
      rw [← Real.sqrt_sq (euclidNorm_nonneg (A *ᵥ v)), hAv_sq]
    simp [backwardErrorObj, hAv, hv_enorm, euclidNorm_zero_vec]
  have hne : (backwardErrorObj A 0 '' {x : n → ℝ | x ≠ 0}).Nonempty :=
    ⟨backwardErrorObj A 0 v, ⟨v, hv_ne, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← hv_obj]
    refine csInf_le ⟨0, ?_⟩ ⟨v, hv_ne, rfl⟩
    rintro _ ⟨x, _, rfl⟩
    exact backwardErrorObj_nonneg A 0 x
  · refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < euclidNorm x :=
      lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm ((euclidNorm_eq_zero_iff x).not.mpr hx))
    have hray : hAtA.minEigenvalue * (x ⬝ᵥ x) ≤ euclidNorm (A *ᵥ x) ^ 2 := by
      rw [← hquad_norm]; exact hAtA.minEigenvalue_mul_dotProduct_le x
    rw [← euclidNorm_sq x] at hray
    have hsqrt_le : Real.sqrt hAtA.minEigenvalue * euclidNorm x ≤ euclidNorm (A *ᵥ x) := by
      calc Real.sqrt hAtA.minEigenvalue * euclidNorm x
          = Real.sqrt (hAtA.minEigenvalue * euclidNorm x ^ 2) := by
              rw [Real.sqrt_mul hlam_nn, Real.sqrt_sq (euclidNorm_nonneg x)]
        _ ≤ Real.sqrt (euclidNorm (A *ᵥ x) ^ 2) := Real.sqrt_le_sqrt hray
        _ = euclidNorm (A *ᵥ x) := Real.sqrt_sq (euclidNorm_nonneg _)
    simp only [backwardErrorObj, sub_zero, euclidNorm_zero_vec, add_zero]
    rw [div_le_div_iff₀ hA (mul_pos hA hx_pos)]
    have hmul : Real.sqrt hAtA.minEigenvalue * (‖A‖ * euclidNorm x) =
        ‖A‖ * (Real.sqrt hAtA.minEigenvalue * euclidNorm x) := by ring
    rw [hmul, mul_comm (euclidNorm (A *ᵥ x)) ‖A‖]
    exact mul_le_mul_of_nonneg_left hsqrt_le hA.le

/-! ### Epigraph Lifting, U-Lemma Duality, Radial Minimization, and Block LMI -/

private lemma euclidNorm_mulVec_sub_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    euclidNorm (A *ᵥ x - b) ^ 2 =
      x ⬝ᵥ (Aᵀ * A) *ᵥ x + 2 * ((-(Aᵀ *ᵥ b)) ⬝ᵥ x) + euclidNorm b ^ 2 := by
  have h1 : x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : (-(Aᵀ *ᵥ b)) ⬝ᵥ x = -(b ⬝ᵥ (A *ᵥ x)) := by
    rw [neg_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [euclidNorm_sq, euclidNorm_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    h1, h2, dotProduct_comm (A *ᵥ x) b]
  ring

/-- **Squared-objective threshold equivalence**: when `0 < euclidNorm b`, `t` is a lower bound on
`backwardErrorObj A b x ^ 2` if and only if
`0 ≤ euclidNorm (A *ᵥ x - b) ^ 2 - t * (‖A‖ * euclidNorm x + euclidNorm b) ^ 2`. -/
lemma backwardError_sq_ge_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {t : ℝ} (x : n → ℝ) :
    t ≤ backwardErrorObj A b x ^ 2 ↔
      0 ≤ euclidNorm (A *ᵥ x - b) ^ 2 - t * (‖A‖ * euclidNorm x + euclidNorm b) ^ 2 := by
  have hdenom : 0 < ‖A‖ * euclidNorm x + euclidNorm b := by
    have h1 : 0 ≤ ‖A‖ * euclidNorm x := mul_nonneg (norm_nonneg A) (euclidNorm_nonneg x)
    linarith
  dsimp [backwardErrorObj]
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hdenom)]
  constructor <;> intro h <;> linarith

/-- **Epigraph lifting (lines 448–450)**:
`euclidNorm (A *ᵥ x - b) ^ 2 - t * (‖A‖ * euclidNorm x + euclidNorm b) ^ 2 < 0`
is solvable in `x : n → ℝ` if and only if there exist `x : n → ℝ` and `z ≥ 0` with
`euclidNorm (A *ᵥ x - b) ^ 2 - t * ‖A‖ ^ 2 * z - 2 * t * ‖A‖ * euclidNorm b * Real.sqrt z -`
`t * euclidNorm b ^ 2 < 0` and `-(x ⬝ᵥ x) + z ≤ 0`. -/
theorem backwardError_epigraph_iff {m n : Type u} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {t : ℝ} (ht : 0 < t) :
    (∃ x : n → ℝ,
        euclidNorm (A *ᵥ x - b) ^ 2 - t * (‖A‖ * euclidNorm x + euclidNorm b) ^ 2 < 0) ↔
      ∃ (x : n → ℝ) (z : ℝ), 0 ≤ z ∧
        euclidNorm (A *ᵥ x - b) ^ 2 - t * ‖A‖ ^ 2 * z -
          2 * t * ‖A‖ * euclidNorm b * Real.sqrt z - t * euclidNorm b ^ 2 < 0 ∧
        -(x ⬝ᵥ x) + z ≤ 0 := by
  let sA : ℝ := ‖A‖
  let sb : ℝ := euclidNorm b
  have hsA : 0 ≤ sA := norm_nonneg A
  have hsb : 0 ≤ sb := euclidNorm_nonneg b
  constructor
  · rintro ⟨x, hx⟩
    have hx_nn : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    refine ⟨x, x ⬝ᵥ x, hx_nn, ?_, by linarith⟩
    have hsqrt : Real.sqrt (x ⬝ᵥ x) = euclidNorm x := (euclidNorm_eq_sqrt x).symm
    have hsq : euclidNorm x ^ 2 = x ⬝ᵥ x := euclidNorm_sq x
    have hid : t * (sA * euclidNorm x + sb) ^ 2 =
        t * sA ^ 2 * (x ⬝ᵥ x) + 2 * t * sA * sb * Real.sqrt (x ⬝ᵥ x) + t * sb ^ 2 := by
      rw [hsqrt]
      calc t * (sA * euclidNorm x + sb) ^ 2
          = t * sA ^ 2 * (euclidNorm x ^ 2) + 2 * t * sA * sb * euclidNorm x + t * sb ^ 2 := by
              ring
        _ = t * sA ^ 2 * (x ⬝ᵥ x) + 2 * t * sA * sb * euclidNorm x + t * sb ^ 2 := by
              rw [hsq]
    dsimp [sA, sb] at hid
    linarith
  · rintro ⟨x, z, hz, hlt, hle⟩
    refine ⟨x, ?_⟩
    have hz_le : z ≤ x ⬝ᵥ x := by linarith
    have hsqrt_le : Real.sqrt z ≤ euclidNorm x := by
      rw [euclidNorm_eq_sqrt]; exact Real.sqrt_le_sqrt hz_le
    have h1 : t * sA ^ 2 * z ≤ t * sA ^ 2 * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_left hz_le (mul_nonneg ht.le (sq_nonneg sA))
    have h2 : 2 * t * sA * sb * Real.sqrt z ≤ 2 * t * sA * sb * euclidNorm x :=
      mul_le_mul_of_nonneg_left hsqrt_le
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.le) hsA) hsb)
    have hid : t * (sA * euclidNorm x + sb) ^ 2 =
        t * sA ^ 2 * (x ⬝ᵥ x) + 2 * t * sA * sb * euclidNorm x + t * sb ^ 2 := by
      calc t * (sA * euclidNorm x + sb) ^ 2
          = t * sA ^ 2 * (euclidNorm x ^ 2) + 2 * t * sA * sb * euclidNorm x + t * sb ^ 2 := by
              ring
        _ = t * sA ^ 2 * (x ⬝ᵥ x) + 2 * t * sA * sb * euclidNorm x + t * sb ^ 2 := by
              rw [euclidNorm_sq]
    dsimp [sA, sb] at hid h1 h2
    linarith

/-- **U-lemma dual reformulation (`\label{cf:1}`)**: for `0 < t` and `[Nonempty n]`, `t` is a
lower bound on `backwardErrorObj A b x ^ 2` (when `0 < euclidNorm b`) if and only if there exists
`lam ≥ 0` such that for all `x : n → ℝ` and `z ≥ 0`,
`0 ≤ euclidNorm (A *ᵥ x - b) ^ 2 - t * ‖A‖ ^ 2 * z - 2 * t * ‖A‖ * euclidNorm b * Real.sqrt z -`
`t * euclidNorm b ^ 2 + lam * (-(x ⬝ᵥ x) + z)`. -/
theorem backwardError_uLemma_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) {b : m → ℝ} (hb : 0 < euclidNorm b) {t : ℝ} (ht : 0 < t) :
    (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        ∀ (x : n → ℝ) (z : ℝ), 0 ≤ z →
          0 ≤ euclidNorm (A *ᵥ x - b) ^ 2 - t * ‖A‖ ^ 2 * z -
            2 * t * ‖A‖ * euclidNorm b * Real.sqrt z - t * euclidNorm b ^ 2 +
            lam * (-(x ⬝ᵥ x) + z) := by
  let sA : ℝ := ‖A‖
  let sb : ℝ := euclidNorm b
  have hno_lt : (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ¬ ∃ (x : n → ℝ) (z : ℝ), z ∈ Set.Ici (0 : ℝ) ∧
        quadFun (Aᵀ * A) ((-2 : ℝ) • (Aᵀ *ᵥ b)) (sb ^ 2 - t * sb ^ 2) x +
          (-t * sA ^ 2 * z - 2 * t * sA * sb * Real.sqrt z) < 0 ∧
        quadFun (-1 : Matrix n n ℝ) 0 0 x + z ≤ 0 := by
    have h1 : (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
        ¬ ∃ x : n → ℝ,
          euclidNorm (A *ᵥ x - b) ^ 2 - t * (‖A‖ * euclidNorm x + euclidNorm b) ^ 2 < 0 := by
      simp only [backwardError_sq_ge_iff A hb, not_exists, not_lt]
    rw [h1, backwardError_epigraph_iff A b ht]
    simp only [Set.mem_Ici, quadFun_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
      dotProduct_neg, smul_dotProduct, smul_eq_mul, zero_dotProduct, add_zero,
      euclidNorm_mulVec_sub_sq]
    constructor
    · rintro h ⟨x, z, hz, hlt, hle⟩
      have hcross : (-2 : ℝ) * (Aᵀ *ᵥ b ⬝ᵥ x) = 2 * (-(Aᵀ *ᵥ b) ⬝ᵥ x) := by
        rw [neg_dotProduct]; ring
      exact h ⟨x, z, hz, by dsimp [sA, sb] at hlt; linarith, by linarith⟩
    · rintro h ⟨x, z, hz, hlt, hle⟩
      have hcross : (-2 : ℝ) * (Aᵀ *ᵥ b ⬝ᵥ x) = 2 * (-(Aᵀ *ᵥ b) ⬝ᵥ x) := by
        rw [neg_dotProduct]; ring
      exact h ⟨x, z, hz, by dsimp [sA, sb]; linarith, by linarith⟩
  rw [hno_lt]
  have hSlater : ∃ (x₀ : n → ℝ) (z₀ : ℝ),
      z₀ ∈ intrinsicInterior ℝ (Set.Ici (0 : ℝ)) ∧
      quadFun (-1 : Matrix n n ℝ) 0 0 x₀ + z₀ < 0 := by
    let i₀ : n := Classical.arbitrary n
    refine ⟨(2 : ℝ) • Pi.single i₀ 1, 1, mem_intrinsicInterior_Ici_zero zero_lt_one, ?_⟩
    simp [quadFun_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
      dotProduct, Pi.single_apply]
    norm_num
  have hq₀ : ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun z : ℝ ↦ -t * sA ^ 2 * z - 2 * t * sA * sb * Real.sqrt z) := by
    have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ (-t * sA ^ 2) * z) := by
      convert (((-t * sA ^ 2) : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0) using 1
    have hc : 0 ≤ 2 * t * sA * sb :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.le) (norm_nonneg A)) hb.le
    have hsqrt : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ -(2 * t * sA * sb * Real.sqrt z)) := by
      have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ ((1 : ℝ) / 2)) :=
        Real.concaveOn_rpow (by norm_num) (by norm_num)
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ -(z ^ ((1 : ℝ) / 2))) := hconc.neg
      convert hconv.smul hc using 1
      ext z; simp [Real.sqrt_eq_rpow, mul_assoc]
    convert hlin.add hsqrt using 1
  have hq₁ : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z) := by
    convert ((1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn (convex_Ici 0) using 1
    ext z; simp
  rw [u_lemma_one (Aᵀ * A) (-1 : Matrix n n ℝ) ((-2 : ℝ) • (Aᵀ *ᵥ b)) 0
    (sb ^ 2 - t * sb ^ 2) 0 (convex_Ici 0) hq₀ hq₁ hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.mem_Ici, quadFun_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, smul_dotProduct, smul_eq_mul, zero_dotProduct, add_zero,
    euclidNorm_mulVec_sub_sq]
  refine forall_congr' fun x ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  dsimp [sA, sb]
  have hcross : (-2 : ℝ) * (Aᵀ *ᵥ b ⬝ᵥ x) = 2 * (-(Aᵀ *ᵥ b) ⬝ᵥ x) := by
    rw [neg_dotProduct]; ring
  constructor <;> intro h <;> linarith

/-- **Radial minimization over `z ≥ 0` (`\label{cf:12}`, lines 453–457)**: for `0 < sA`, `0 < sb`,
`0 < t`, and any constant `C : ℝ`,
`(∀ z : ℝ, 0 ≤ z → 0 ≤ C + (lam - t * sA ^ 2) * z - 2 * t * sA * sb * Real.sqrt z)`
holds if and only if
`t * sA ^ 2 < lam ∧ 0 ≤ C - (t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2)`. -/
theorem backwardError_min_z_iff {sA sb t lam C : ℝ}
    (hsA : 0 < sA) (hsb : 0 < sb) (ht : 0 < t) :
    (∀ z : ℝ, 0 ≤ z →
        0 ≤ C + (lam - t * sA ^ 2) * z - 2 * t * sA * sb * Real.sqrt z) ↔
      t * sA ^ 2 < lam ∧ 0 ≤ C - (t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2) := by
  have hk_pos : 0 < 2 * t * sA * sb :=
    mul_pos (mul_pos (mul_pos zero_lt_two ht) hsA) hsb
  constructor
  · intro hall
    have hgt : t * sA ^ 2 < lam := by
      by_contra hle
      push Not at hle
      let r : ℝ := max 1 ((|C| + 1) / (2 * t * sA * sb))
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hz : 0 ≤ r ^ 2 := sq_nonneg r
      have h1 := hall (r ^ 2) hz
      rw [Real.sqrt_sq hr_pos.le] at h1
      have hneg : (lam - t * sA ^ 2) * r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hz
      have hr_ge : (|C| + 1) / (2 * t * sA * sb) ≤ r := le_max_right _ _
      have h2 : |C| + 1 ≤ 2 * t * sA * sb * r := by
        rw [div_le_iff₀ hk_pos] at hr_ge
        linarith
      have hC : C ≤ |C| := le_abs_self C
      linarith
    refine ⟨hgt, ?_⟩
    have hdiff_pos : 0 < lam - t * sA ^ 2 := sub_pos.mpr hgt
    let u : ℝ := (t * sA * sb) / (lam - t * sA ^ 2)
    have hu : 0 ≤ u := div_nonneg (mul_nonneg (mul_nonneg ht.le hsA.le) hsb.le) hdiff_pos.le
    have h1 := hall (u ^ 2) (sq_nonneg u)
    rw [Real.sqrt_sq hu] at h1
    have hid : (lam - t * sA ^ 2) * u ^ 2 - 2 * t * sA * sb * u =
        -((t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2)) := by
      dsimp [u]
      field_simp [hdiff_pos.ne']
      ring
    linarith
  · rintro ⟨hgt, hC⟩ z hz
    have hdiff_pos : 0 < lam - t * sA ^ 2 := sub_pos.mpr hgt
    let u : ℝ := (t * sA * sb) / (lam - t * sA ^ 2)
    have hsq_id : (lam - t * sA ^ 2) * z - 2 * t * sA * sb * Real.sqrt z =
        (lam - t * sA ^ 2) * (Real.sqrt z - u) ^ 2 -
          (t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2) := by
      have hz_sq : z = Real.sqrt z ^ 2 := (Real.sq_sqrt hz).symm
      nth_rw 1 [hz_sq]
      dsimp [u]
      field_simp [hdiff_pos.ne']
      ring
    have hnonneg : 0 ≤ (lam - t * sA ^ 2) * (Real.sqrt z - u) ^ 2 :=
      mul_nonneg hdiff_pos.le (sq_nonneg _)
    linarith

/-- **Homogenized block LMI reformulation (`\label{cf:2}`)**: for `0 < ‖A‖`, `0 < euclidNorm b`,
and `0 < t`, `t ≤ backwardErrorObj A b x ^ 2` for all `x` if and only if there exists
`lam > t * ‖A‖ ^ 2` such that the homogenized block matrix of `(Aᵀ * A - lam • 1, -(Aᵀ *ᵥ b))`
with scalar `euclidNorm b ^ 2 - t * euclidNorm b ^ 2 - t ^ 2 * ‖A‖ ^ 2 * euclidNorm b ^ 2 /`
`(lam - t * ‖A‖ ^ 2)` is positive semidefinite. -/
theorem backwardError_blockLMI_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {t : ℝ} (ht : 0 < t) :
    (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ∃ lam : ℝ, t * ‖A‖ ^ 2 < lam ∧
        (Matrix.homogQuadMatrix (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b))
          (euclidNorm b ^ 2 - t * euclidNorm b ^ 2 -
            (t ^ 2 * ‖A‖ ^ 2 * euclidNorm b ^ 2) / (lam - t * ‖A‖ ^ 2))).PosSemidef := by
  have hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  rw [backwardError_uLemma_iff A hb ht]
  constructor
  · rintro ⟨lam, hlam, hall⟩
    have h0 := hall 0
    simp only [Matrix.mulVec_zero, zero_sub, euclidNorm_neg, zero_dotProduct, neg_zero] at h0
    have h0' : ∀ z : ℝ, 0 ≤ z →
        0 ≤ (euclidNorm b ^ 2 - t * euclidNorm b ^ 2) +
          (lam - t * ‖A‖ ^ 2) * z - 2 * t * ‖A‖ * euclidNorm b * Real.sqrt z := fun z hz ↦ by
      have hz0 := h0 z hz
      linarith
    obtain ⟨hgt, _⟩ := (backwardError_min_z_iff hA hb ht).mp h0'
    refine ⟨lam, hgt, ?_⟩
    have hsymm : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).IsSymm :=
      hAtA.sub (Matrix.isSymm_one.smul lam)
    rw [← homogQuadMatrix_posSemidef_iff hsymm]
    intro x
    have hx : ∀ z : ℝ, 0 ≤ z →
        0 ≤ (euclidNorm (A *ᵥ x - b) ^ 2 - lam * (x ⬝ᵥ x) - t * euclidNorm b ^ 2) +
          (lam - t * ‖A‖ ^ 2) * z - 2 * t * ‖A‖ * euclidNorm b * Real.sqrt z := fun z hz ↦ by
      have hxz := hall x z hz
      linarith
    obtain ⟨_, hC⟩ := (backwardError_min_z_iff hA hb ht).mp hx
    rw [euclidNorm_mulVec_sub_sq] at hC
    have hsub_quad : x ⬝ᵥ (Aᵀ * A - lam • 1) *ᵥ x = x ⬝ᵥ (Aᵀ * A) *ᵥ x - lam * (x ⬝ᵥ x) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  · rintro ⟨lam, hgt, hpsd⟩
    have hlam : 0 ≤ lam := by
      have : 0 ≤ t * ‖A‖ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
      linarith
    have hsymm : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).IsSymm :=
      hAtA.sub (Matrix.isSymm_one.smul lam)
    rw [← homogQuadMatrix_posSemidef_iff hsymm] at hpsd
    refine ⟨lam, hlam, fun x ↦ ?_⟩
    have hCx := hpsd x
    have hsub_quad : x ⬝ᵥ (Aᵀ * A - lam • 1) *ᵥ x = x ⬝ᵥ (Aᵀ * A) *ᵥ x - lam * (x ⬝ᵥ x) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsub_quad] at hCx
    have hC' : 0 ≤ (euclidNorm (A *ᵥ x - b) ^ 2 - lam * (x ⬝ᵥ x) - t * euclidNorm b ^ 2) -
        (t ^ 2 * ‖A‖ ^ 2 * euclidNorm b ^ 2) / (lam - t * ‖A‖ ^ 2) := by
      rw [euclidNorm_mulVec_sub_sq]
      linarith
    intro z hz
    have hmin := (backwardError_min_z_iff hA hb ht).mpr ⟨hgt, hC'⟩ z hz
    linarith

/-! ### Fractional Change of Variables (`\label{cf:3}`) and Univariate Reformulation -/

/-- Auxiliary parameter `w = sb^2 - t * sb^2 - (t^2 * sA^2 * sb^2) / (lam - t * sA^2)` of
(`\label{cf:3}`). -/
noncomputable def backwardErrorW (sA sb t lam : ℝ) : ℝ :=
  sb ^ 2 - t * sb ^ 2 - (t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2)

/-- Evaluation formula for `backwardErrorW`. -/
lemma backwardErrorW_apply (sA sb t lam : ℝ) :
    backwardErrorW sA sb t lam =
      sb ^ 2 - t * sb ^ 2 - (t ^ 2 * sA ^ 2 * sb ^ 2) / (lam - t * sA ^ 2) := by
  rw [backwardErrorW]

/-- Reciprocal univariate objective
`t(w, lam) = 1 / (sA^2 / lam + sb^2 / (sb^2 - w))` of (`\label{cf:3}`)–(`\label{cf:4}`). -/
noncomputable def backwardErrorT (sA sb w lam : ℝ) : ℝ :=
  1 / (sA ^ 2 / lam + sb ^ 2 / (sb ^ 2 - w))

/-- Evaluation formula for `backwardErrorT`. -/
lemma backwardErrorT_apply (sA sb w lam : ℝ) :
    backwardErrorT sA sb w lam = 1 / (sA ^ 2 / lam + sb ^ 2 / (sb ^ 2 - w)) := by
  rw [backwardErrorT]

private lemma backwardErrorT_eq_rat {sA sb w lam : ℝ} (hsb : 0 < sb) (hw : w < sb ^ 2)
    (hlam : 0 < lam) :
    backwardErrorT sA sb w lam =
      ((w - sb ^ 2) * lam) / (w * sA ^ 2 - sA ^ 2 * sb ^ 2 - lam * sb ^ 2) := by
  have hdiff : 0 < sb ^ 2 - w := sub_pos.mpr hw
  have hden1 : sA ^ 2 / lam + sb ^ 2 / (sb ^ 2 - w) ≠ 0 := by
    have h1 : 0 ≤ sA ^ 2 / lam := div_nonneg (sq_nonneg sA) hlam.le
    have h2 : 0 < sb ^ 2 / (sb ^ 2 - w) := div_pos (sq_pos_of_pos hsb) hdiff
    linarith
  have hden2 : w * sA ^ 2 - sA ^ 2 * sb ^ 2 - lam * sb ^ 2 ≠ 0 := by
    have h1 : 0 < lam * sb ^ 2 := mul_pos hlam (sq_pos_of_pos hsb)
    have h2 : 0 ≤ (sb ^ 2 - w) * sA ^ 2 := mul_nonneg hdiff.le (sq_nonneg sA)
    linarith
  dsimp [backwardErrorT]
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hlam.ne', hdiff.ne']
  ring

private lemma backwardErrorW_lt_and_T_eq {sA sb t lam : ℝ}
    (hsA : 0 < sA) (hsb : 0 < sb) (ht : 0 < t) (hgt : t * sA ^ 2 < lam) :
    backwardErrorW sA sb t lam < sb ^ 2 ∧
      backwardErrorT sA sb (backwardErrorW sA sb t lam) lam = t := by
  have hdiff_pos : 0 < lam - t * sA ^ 2 := sub_pos.mpr hgt
  have hlam : 0 < lam := by
    have : 0 < t * sA ^ 2 := mul_pos ht (sq_pos_of_pos hsA)
    linarith
  have hsub_w : sb ^ 2 - backwardErrorW sA sb t lam =
      (t * sb ^ 2 * lam) / (lam - t * sA ^ 2) := by
    dsimp [backwardErrorW]
    field_simp [hdiff_pos.ne']
    ring
  have hsub_w_pos : 0 < sb ^ 2 - backwardErrorW sA sb t lam := by
    rw [hsub_w]
    exact div_pos (mul_pos (mul_pos ht (sq_pos_of_pos hsb)) hlam) hdiff_pos
  refine ⟨sub_pos.mp hsub_w_pos, ?_⟩
  dsimp [backwardErrorT]
  rw [hsub_w]
  field_simp [hlam.ne', ht.ne', hsb.ne', hdiff_pos.ne']
  ring

/-- Inverse identities for the change of variables `(w, lam) ↦ t = backwardErrorT sA sb w lam`
of (`\label{cf:3}`). -/
lemma backwardErrorT_gt_and_W_eq {sA sb w lam : ℝ}
    (hsA : 0 < sA) (hsb : 0 < sb) (hw : w < sb ^ 2) (hlam : 0 < lam) :
    0 < backwardErrorT sA sb w lam ∧
      backwardErrorT sA sb w lam * sA ^ 2 < lam ∧
      backwardErrorW sA sb (backwardErrorT sA sb w lam) lam = w := by
  have hdiff_pos : 0 < sb ^ 2 - w := sub_pos.mpr hw
  have ht1_pos : 0 < sA ^ 2 / lam := div_pos (sq_pos_of_pos hsA) hlam
  have ht2_pos : 0 < sb ^ 2 / (sb ^ 2 - w) := div_pos (sq_pos_of_pos hsb) hdiff_pos
  have hsum_pos : 0 < sA ^ 2 / lam + sb ^ 2 / (sb ^ 2 - w) := add_pos ht1_pos ht2_pos
  have ht_pos : 0 < backwardErrorT sA sb w lam := one_div_pos.mpr hsum_pos
  have hgt : backwardErrorT sA sb w lam * sA ^ 2 < lam := by
    dsimp [backwardErrorT]
    rw [one_div, inv_mul_lt_iff₀ hsum_pos]
    have hmul : (sA ^ 2 / lam + sb ^ 2 / (sb ^ 2 - w)) * lam =
        sA ^ 2 + lam * (sb ^ 2 / (sb ^ 2 - w)) := by
      rw [add_mul, div_mul_cancel₀ _ hlam.ne']
      ring
    rw [hmul]
    linarith [mul_pos hlam ht2_pos]
  have hdiff_t : 0 < lam - backwardErrorT sA sb w lam * sA ^ 2 := sub_pos.mpr hgt
  refine ⟨ht_pos, hgt, ?_⟩
  dsimp [backwardErrorW, backwardErrorT]
  field_simp [hlam.ne', hdiff_pos.ne', hsum_pos.ne']
  ring

/-- **Fractional change of variables (`\label{cf:3}`)**: for `0 < ‖A‖`, `0 < euclidNorm b`,
and `0 < t`, `t ≤ backwardErrorObj A b x ^ 2` for all `x` iff there exist `w < euclidNorm b ^ 2`
and `lam > 0` such that `Matrix.homogQuadMatrix (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b)) w` is positive
semidefinite and `t ≤ 1 / (‖A‖ ^ 2 / lam + euclidNorm b ^ 2 / (euclidNorm b ^ 2 - w))`. -/
theorem backwardError_changeOfVars_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {t : ℝ} (ht : 0 < t) :
    (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ∃ (w lam : ℝ), w < euclidNorm b ^ 2 ∧ 0 < lam ∧
        (Matrix.homogQuadMatrix (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b)) w).PosSemidef ∧
        t ≤ backwardErrorT ‖A‖ (euclidNorm b) w lam := by
  rw [backwardError_blockLMI_iff A hA hb ht]
  constructor
  · rintro ⟨lam, hgt, hpsd⟩
    obtain ⟨hw_lt, hT⟩ := backwardErrorW_lt_and_T_eq hA hb ht hgt
    have hlam : 0 < lam := by
      have : 0 < t * ‖A‖ ^ 2 := mul_pos ht (sq_pos_of_pos hA)
      linarith
    exact ⟨backwardErrorW ‖A‖ (euclidNorm b) t lam, lam, hw_lt, hlam, hpsd, by rw [hT]⟩
  · rintro ⟨w, lam, hw_lt, hlam, hpsd, ht_le⟩
    obtain ⟨hT_pos, hgt_T, hW_T⟩ := backwardErrorT_gt_and_W_eq hA hb hw_lt hlam
    have hgt : t * ‖A‖ ^ 2 < lam := by
      calc t * ‖A‖ ^ 2
          ≤ backwardErrorT ‖A‖ (euclidNorm b) w lam * ‖A‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
        _ < lam := hgt_T
    have hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    have hsymm : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).IsSymm :=
      hAtA.sub (Matrix.isSymm_one.smul lam)
    rw [← homogQuadMatrix_posSemidef_iff hsymm] at hpsd
    have hW_mono : backwardErrorW ‖A‖ (euclidNorm b) t lam ≥ w := by
      rw [← hW_T]
      dsimp [backwardErrorW]
      have hdiff1 : 0 < lam - t * ‖A‖ ^ 2 := sub_pos.mpr hgt
      have hdiff2 : 0 < lam - backwardErrorT ‖A‖ (euclidNorm b) w lam * ‖A‖ ^ 2 :=
        sub_pos.mpr hgt_T
      have h1 : t * euclidNorm b ^ 2 ≤ backwardErrorT ‖A‖ (euclidNorm b) w lam * euclidNorm b ^ 2 :=
        mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
      have h2 : (t ^ 2 * ‖A‖ ^ 2 * euclidNorm b ^ 2) / (lam - t * ‖A‖ ^ 2) ≤
          (backwardErrorT ‖A‖ (euclidNorm b) w lam ^ 2 * ‖A‖ ^ 2 * euclidNorm b ^ 2) /
            (lam - backwardErrorT ‖A‖ (euclidNorm b) w lam * ‖A‖ ^ 2) := by
        apply div_le_div₀
        · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
              rw [abs_of_pos ht, abs_of_pos hT_pos]; exact ht_le)) (sq_nonneg _)) (sq_nonneg _)
        · exact hdiff2
        · have : t * ‖A‖ ^ 2 ≤ backwardErrorT ‖A‖ (euclidNorm b) w lam * ‖A‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
          linarith
      linarith
    refine ⟨lam, hgt, (homogQuadMatrix_posSemidef_iff hsymm _ _).mp fun x ↦ ?_⟩
    have hx := hpsd x
    dsimp [backwardErrorW] at hW_mono
    linarith

/-- **Schur complement in the easy case (`\label{cf:4}`, branch 1)**: when `0 < ‖A‖`,
`0 < euclidNorm b`, and `Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`,
for `0 < t`, `t ≤ backwardErrorObj A b x ^ 2` for all `x` if and only if there exists
`lam ∈ (0, hAtA.minEigenvalue)` with
`(Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2` and
`t ≤ backwardErrorT ‖A‖ (euclidNorm b) ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lam`. -/
theorem backwardError_schur_easy_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hb_easy :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec)
    {t : ℝ} (ht : 0 < t) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ∃ lam : ℝ, 0 < lam ∧ lam < hAtA.minEigenvalue ∧
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 ∧
        t ≤ backwardErrorT ‖A‖ (euclidNorm b)
          ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lam := by
  intro hAtA
  dsimp only at hb_easy
  rw [backwardError_changeOfVars_iff A hA hb ht]
  constructor
  · rintro ⟨w, lam, hw_lt, hlam, hpsd, ht_le⟩
    obtain ⟨hpsd_shift, hrange, hschur⟩ :=
      (homogQuadMatrix_posSemidef_iff_schur (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b)) w).mp hpsd
    have hle_min : lam ≤ hAtA.minEigenvalue := (posSemidef_sub_smul_one_iff hAtA lam).mp hpsd_shift
    have hne_min : lam ≠ hAtA.minEigenvalue := by
      rintro rfl
      apply hb_easy
      obtain ⟨v, hv⟩ := hrange
      refine ⟨-v, ?_⟩
      rw [Matrix.mulVec_neg, hv, neg_neg]
    have hlt_min : lam < hAtA.minEigenvalue := lt_of_le_of_ne hle_min hne_min
    have hpd : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).PosDef :=
      (posDef_sub_smul_one_iff hAtA lam).mpr hlt_min
    have hschur_inv :=
      (homogQuadMatrix_posSemidef_iff_of_posDef hpd (-(Aᵀ *ᵥ b)) w).mp hpsd
    have hquad_neg : (-(Aᵀ *ᵥ b)) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (-(Aᵀ *ᵥ b)) =
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hquad_neg] at hschur_inv
    have hq_lt : (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 := by
      linarith
    have hT_mono : backwardErrorT ‖A‖ (euclidNorm b) w lam ≤
        backwardErrorT ‖A‖ (euclidNorm b)
          ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lam := by
      dsimp [backwardErrorT]
      have hden1 : 0 < ‖A‖ ^ 2 / lam + euclidNorm b ^ 2 / (euclidNorm b ^ 2 - w) :=
        add_pos (div_pos (sq_pos_of_pos hA) hlam)
          (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hw_lt))
      have hden2 : 0 < ‖A‖ ^ 2 / lam + euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) :=
        add_pos (div_pos (sq_pos_of_pos hA) hlam)
          (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hq_lt))
      apply one_div_le_one_div_of_le hden2
      have hdiv_le : euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) ≤
          euclidNorm b ^ 2 / (euclidNorm b ^ 2 - w) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hw_lt) (by linarith)
      linarith
    exact ⟨lam, hlam, hlt_min, hq_lt, ht_le.trans hT_mono⟩
  · rintro ⟨lam, hlam, hlt_min, hq_lt, ht_le⟩
    have hpd : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).PosDef :=
      (posDef_sub_smul_one_iff hAtA lam).mpr hlt_min
    have hquad_neg : (-(Aᵀ *ᵥ b)) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (-(Aᵀ *ᵥ b)) =
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hpsd_block : (Matrix.homogQuadMatrix (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b))
        ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b))).PosSemidef := by
      rw [homogQuadMatrix_posSemidef_iff_of_posDef hpd]
      exact (hquad_neg).le
    exact ⟨(Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b), lam, hq_lt, hlam, hpsd_block, ht_le⟩

/-- **Schur complement in the hard case (`\label{cf:4}`, branch 2)**: when `0 < ‖A‖`,
`0 < euclidNorm b`, and `Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`,
for `0 < t`, `t ≤ backwardErrorObj A b x ^ 2` for all `x` if and only if there exists
`lam ∈ (0, hAtA.minEigenvalue]` with
`(Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2` and
`t ≤ backwardErrorT ‖A‖ (euclidNorm b) ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) lam`. -/
theorem backwardError_schur_hard_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec)
    {t : ℝ} (ht : 0 < t) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    (∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
      ∃ lam : ℝ, 0 < lam ∧ lam ≤ hAtA.minEigenvalue ∧
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 ∧
        t ≤ backwardErrorT ‖A‖ (euclidNorm b)
          ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) lam := by
  intro hAtA
  dsimp only at hb_hard
  rw [backwardError_changeOfVars_iff A hA hb ht]
  have hquad_neg : ∀ lam : ℝ,
      (-(Aᵀ *ᵥ b)) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (-(Aᵀ *ᵥ b)) =
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) := fun lam ↦ by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  constructor
  · rintro ⟨w, lam, hw_lt, hlam, hpsd, ht_le⟩
    obtain ⟨hpsd_shift, _, hschur⟩ :=
      (homogQuadMatrix_posSemidef_iff_schur (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b)) w).mp hpsd
    rw [hquad_neg] at hschur
    have hle_min : lam ≤ hAtA.minEigenvalue := (posSemidef_sub_smul_one_iff hAtA lam).mp hpsd_shift
    have hq_lt : (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 := by
      linarith
    have hT_mono : backwardErrorT ‖A‖ (euclidNorm b) w lam ≤
        backwardErrorT ‖A‖ (euclidNorm b)
          ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) lam := by
      dsimp [backwardErrorT]
      have hden1 : 0 < ‖A‖ ^ 2 / lam + euclidNorm b ^ 2 / (euclidNorm b ^ 2 - w) :=
        add_pos (div_pos (sq_pos_of_pos hA) hlam)
          (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hw_lt))
      have hden2 : 0 < ‖A‖ ^ 2 / lam + euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) :=
        add_pos (div_pos (sq_pos_of_pos hA) hlam)
          (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hq_lt))
      apply one_div_le_one_div_of_le hden2
      have hdiv_le : euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) ≤
          euclidNorm b ^ 2 / (euclidNorm b ^ 2 - w) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hw_lt) (by linarith)
      linarith
    exact ⟨lam, hlam, hle_min, hq_lt, ht_le.trans hT_mono⟩
  · rintro ⟨lam, hlam, hle_min, hq_lt, ht_le⟩
    have hpsd_shift : (Aᵀ * A - lam • (1 : Matrix n n ℝ)).PosSemidef :=
      (posSemidef_sub_smul_one_iff hAtA lam).mpr hle_min
    have hrange : -(Aᵀ *ᵥ b) ∈ Set.range (Aᵀ * A - lam • (1 : Matrix n n ℝ)).mulVec := by
      obtain ⟨v, hv⟩ := mem_range_sub_smul_one_of_mem_range_sub_minEigenvalue hAtA hb_hard hle_min
      exact ⟨-v, by rw [Matrix.mulVec_neg, hv]⟩
    let w₀ : ℝ := (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)
    have hpsd_block : (Matrix.homogQuadMatrix (Aᵀ * A - lam • 1) (-(Aᵀ *ᵥ b)) w₀).PosSemidef := by
      dsimp [w₀]
      rw [homogQuadMatrix_posSemidef_iff_schur]
      exact ⟨hpsd_shift, hrange, (hquad_neg lam).le⟩
    change w₀ < euclidNorm b ^ 2 at hq_lt
    change t ≤ backwardErrorT ‖A‖ (euclidNorm b) w₀ lam at ht_le
    exact ⟨w₀, lam, hq_lt, hlam, hpsd_block, ht_le⟩

/-- **Combined Schur-complement threshold equivalence (`\label{cf:4}`)**: unified piecewise
characterization of `∀ x, t ≤ backwardErrorObj A b x ^ 2` for `0 < t`, `0 < ‖A‖`, and
`0 < euclidNorm b`. -/
theorem backwardError_schur_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {t : ℝ} (ht : 0 < t) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    (Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec →
      ((∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
        ∃ lam : ℝ, 0 < lam ∧ lam ≤ hAtA.minEigenvalue ∧
          (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 ∧
          t ≤ backwardErrorT ‖A‖ (euclidNorm b)
            ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) lam)) ∧
    (Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec →
      ((∀ x : n → ℝ, t ≤ backwardErrorObj A b x ^ 2) ↔
        ∃ lam : ℝ, 0 < lam ∧ lam < hAtA.minEigenvalue ∧
          (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 ∧
          t ≤ backwardErrorT ‖A‖ (euclidNorm b)
            ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lam)) :=
  ⟨fun hb_hard ↦ backwardError_schur_hard_iff A hA hb hb_hard ht,
   fun hb_easy ↦ backwardError_schur_easy_iff A hA hb hb_easy ht⟩

/-! ### Univariate Dual Objectives, Value Identity (`\label{cf:4}`), and Convexity -/

/-- Univariate dual objective
`‖A‖^2 / lam + ‖b‖^2 / (‖b‖^2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b))` in the easy case
of (`\label{cf:4}`). -/
noncomputable def backwardErrorDualEasy {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) : ℝ :=
  ‖A‖ ^ 2 / lam +
    euclidNorm b ^ 2 /
      (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b))

/-- Pointwise evaluation formula for `backwardErrorDualEasy`. -/
lemma backwardErrorDualEasy_apply {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    backwardErrorDualEasy A b lam =
      ‖A‖ ^ 2 / lam +
        euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
  rw [backwardErrorDualEasy]

/-- Univariate dual objective
`‖A‖^2 / lam + ‖b‖^2 / (‖b‖^2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b))` in the hard
case of (`\label{cf:4}`). -/
noncomputable def backwardErrorDualHard {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) : ℝ :=
  ‖A‖ ^ 2 / lam +
    euclidNorm b ^ 2 /
      (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b))

/-- Pointwise evaluation formula for `backwardErrorDualHard`. -/
lemma backwardErrorDualHard_apply {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    backwardErrorDualHard A b lam =
      ‖A‖ ^ 2 / lam +
        euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) := by
  rw [backwardErrorDualHard]

/-- Feasible domain
`{lam | 0 < lam ∧ lam < λ_{\min}(Aᵀ A) ∧ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < ‖b‖^2}`
in the easy case of (`\label{cf:4}`). -/
def backwardErrorDomEasy {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) : Set ℝ :=
  {lam : ℝ |
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    0 < lam ∧ lam < hAtA.minEigenvalue ∧
      (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2}

/-- Membership characterization for `backwardErrorDomEasy`. -/
lemma mem_backwardErrorDomEasy_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    lam ∈ backwardErrorDomEasy A b ↔
      0 < lam ∧ lam < hAtA.minEigenvalue ∧
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 :=
  Iff.rfl

/-- Feasible domain
`{lam | 0 < lam ∧ lam ≤ λ_{\min}(Aᵀ A) ∧ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < ‖b‖^2}`
in the hard case of (`\label{cf:4}`). -/
def backwardErrorDomHard {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) : Set ℝ :=
  {lam : ℝ |
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    0 < lam ∧ lam ≤ hAtA.minEigenvalue ∧
      (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2}

/-- Membership characterization for `backwardErrorDomHard`. -/
lemma mem_backwardErrorDomHard_iff {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    lam ∈ backwardErrorDomHard A b ↔
      0 < lam ∧ lam ≤ hAtA.minEigenvalue ∧
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2 :=
  Iff.rfl

private lemma backwardErrorDualEasy_pos_of_mem {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {lam : ℝ} (hlam : lam ∈ backwardErrorDomEasy A b) :
    0 < backwardErrorDualEasy A b lam := by
  rcases hlam with ⟨hlam0, _, hq_lt⟩
  dsimp [backwardErrorDualEasy]
  exact add_pos (div_pos (sq_pos_of_pos hA) hlam0)
    (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hq_lt))

private lemma backwardErrorDualHard_pos_of_mem {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    {lam : ℝ} (hlam : lam ∈ backwardErrorDomHard A b) :
    0 < backwardErrorDualHard A b lam := by
  rcases hlam with ⟨hlam0, _, hq_lt⟩
  dsimp [backwardErrorDualHard]
  exact add_pos (div_pos (sq_pos_of_pos hA) hlam0)
    (div_pos (sq_pos_of_pos hb) (sub_pos.mpr hq_lt))

/-- **Hidden-convexity optimal-value reformulation in the easy case (`\label{cf:4}`, branch 1)**:
when `0 < ‖A‖`, `0 < euclidNorm b`, `0 < backwardErrorVal A b`, and
`Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`, `backwardErrorVal A b ^ 2` equals
`1 / sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b)`. -/
theorem backwardError_hidden_convexity_easy {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b)
    (hb_easy :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec) :
    backwardErrorVal A b ^ 2 =
      1 / sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b) := by
  have htStar_pos : 0 < backwardErrorVal A b ^ 2 := sq_pos_of_pos hval_pos
  have hall_tStar : ∀ x : n → ℝ, backwardErrorVal A b ^ 2 ≤ backwardErrorObj A b x ^ 2 := by
    intro x
    exact sq_le_sq.mpr (by
      rw [abs_of_pos hval_pos, abs_of_nonneg (backwardErrorObj_nonneg A b x)]
      exact csInf_le (bddBelow_range_backwardErrorObj A b) ⟨x, rfl⟩)
  obtain ⟨lam₀, hlam₀0, hlam₀_lt, hq₀_lt, ht₀_le⟩ :=
    (backwardError_schur_easy_iff A hA hb hb_easy htStar_pos).mp hall_tStar
  have hlam₀_mem : lam₀ ∈ backwardErrorDomEasy A b := ⟨hlam₀0, hlam₀_lt, hq₀_lt⟩
  have hne : (backwardErrorDualEasy A b '' backwardErrorDomEasy A b).Nonempty :=
    ⟨backwardErrorDualEasy A b lam₀, lam₀, hlam₀_mem, rfl⟩
  have hbdd : BddBelow (backwardErrorDualEasy A b '' backwardErrorDomEasy A b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact (backwardErrorDualEasy_pos_of_mem hA hb hlam).le
  have hdual₀_pos : 0 < backwardErrorDualEasy A b lam₀ :=
    backwardErrorDualEasy_pos_of_mem hA hb hlam₀_mem
  have hsInf_le_inv :
      sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b) ≤
        1 / backwardErrorVal A b ^ 2 := by
    refine (csInf_le hbdd ⟨lam₀, hlam₀_mem, rfl⟩).trans ?_
    have hT_eq : backwardErrorT ‖A‖ (euclidNorm b)
        ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam₀ • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) lam₀ =
        1 / backwardErrorDualEasy A b lam₀ := rfl
    rw [hT_eq, le_one_div htStar_pos hdual₀_pos] at ht₀_le
    exact ht₀_le
  have hinv_le_sInf :
      1 / backwardErrorVal A b ^ 2 ≤
        sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b) := by
    refine le_csInf hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hdual_pos : 0 < backwardErrorDualEasy A b lam :=
      backwardErrorDualEasy_pos_of_mem hA hb hlam
    have ht_lam_pos : 0 < 1 / backwardErrorDualEasy A b lam := one_div_pos.mpr hdual_pos
    rcases hlam with ⟨hlam0, hlam_lt, hq_lt⟩
    have hall_lam : ∀ x : n → ℝ,
        1 / backwardErrorDualEasy A b lam ≤ backwardErrorObj A b x ^ 2 :=
      (backwardError_schur_easy_iff A hA hb hb_easy ht_lam_pos).mpr
        ⟨lam, hlam0, hlam_lt, hq_lt, le_rfl⟩
    have hle_val : 1 / backwardErrorDualEasy A b lam ≤ backwardErrorVal A b ^ 2 := by
      have hsqrt_le : ∀ x : n → ℝ,
          Real.sqrt (1 / backwardErrorDualEasy A b lam) ≤ backwardErrorObj A b x := by
        intro x
        have h1 := hall_lam x
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (backwardErrorObj_nonneg A b x)] at h2
      have h3 : Real.sqrt (1 / backwardErrorDualEasy A b lam) ≤ backwardErrorVal A b :=
        le_csInf ⟨backwardErrorObj A b 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hsqrt_le x
      have h4 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / backwardErrorDualEasy A b lam)]) h3
      rwa [Real.sq_sqrt ht_lam_pos.le] at h4
    rwa [one_div_le hdual_pos htStar_pos] at hle_val
  have hsInf_eq :
      sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b) =
        1 / backwardErrorVal A b ^ 2 :=
    le_antisymm hsInf_le_inv hinv_le_sInf
  rw [hsInf_eq, one_div_one_div]

/-- **Hidden-convexity optimal-value reformulation in the hard case (`\label{cf:4}`, branch 2)**:
when `0 < ‖A‖`, `0 < euclidNorm b`, `0 < backwardErrorVal A b`, and
`Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`, `backwardErrorVal A b ^ 2` equals
`1 / sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b)`. -/
theorem backwardError_hidden_convexity_hard {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b)
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec) :
    backwardErrorVal A b ^ 2 =
      1 / sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b) := by
  have htStar_pos : 0 < backwardErrorVal A b ^ 2 := sq_pos_of_pos hval_pos
  have hall_tStar : ∀ x : n → ℝ, backwardErrorVal A b ^ 2 ≤ backwardErrorObj A b x ^ 2 := by
    intro x
    exact sq_le_sq' (by linarith [backwardErrorVal_nonneg A b, backwardErrorObj_nonneg A b x])
      (csInf_le (bddBelow_range_backwardErrorObj A b) ⟨x, rfl⟩)
  obtain ⟨lam₀, hlam₀0, hlam₀_le, hq₀_lt, ht₀_le⟩ :=
    (backwardError_schur_hard_iff A hA hb hb_hard htStar_pos).mp hall_tStar
  have hlam₀_mem : lam₀ ∈ backwardErrorDomHard A b := ⟨hlam₀0, hlam₀_le, hq₀_lt⟩
  have hne : (backwardErrorDualHard A b '' backwardErrorDomHard A b).Nonempty :=
    ⟨backwardErrorDualHard A b lam₀, lam₀, hlam₀_mem, rfl⟩
  have hbdd : BddBelow (backwardErrorDualHard A b '' backwardErrorDomHard A b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact (backwardErrorDualHard_pos_of_mem hA hb hlam).le
  have hdual₀_pos : 0 < backwardErrorDualHard A b lam₀ :=
    backwardErrorDualHard_pos_of_mem hA hb hlam₀_mem
  have hsInf_le_inv :
      sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b) ≤
        1 / backwardErrorVal A b ^ 2 := by
    refine (csInf_le hbdd ⟨lam₀, hlam₀_mem, rfl⟩).trans ?_
    have hT_eq : backwardErrorT ‖A‖ (euclidNorm b)
        ((Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam₀ • 1).pinv *ᵥ (Aᵀ *ᵥ b)) lam₀ =
        1 / backwardErrorDualHard A b lam₀ := rfl
    rw [hT_eq, le_one_div htStar_pos hdual₀_pos] at ht₀_le
    exact ht₀_le
  have hinv_le_sInf :
      1 / backwardErrorVal A b ^ 2 ≤
        sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b) := by
    refine le_csInf hne ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hdual_pos : 0 < backwardErrorDualHard A b lam :=
      backwardErrorDualHard_pos_of_mem hA hb hlam
    have ht_lam_pos : 0 < 1 / backwardErrorDualHard A b lam := one_div_pos.mpr hdual_pos
    rcases hlam with ⟨hlam0, hlam_le, hq_lt⟩
    have hall_lam : ∀ x : n → ℝ,
        1 / backwardErrorDualHard A b lam ≤ backwardErrorObj A b x ^ 2 :=
      (backwardError_schur_hard_iff A hA hb hb_hard ht_lam_pos).mpr
        ⟨lam, hlam0, hlam_le, hq_lt, le_rfl⟩
    have hle_val : 1 / backwardErrorDualHard A b lam ≤ backwardErrorVal A b ^ 2 := by
      have hsqrt_le : ∀ x : n → ℝ,
          Real.sqrt (1 / backwardErrorDualHard A b lam) ≤ backwardErrorObj A b x := by
        intro x
        have h1 := hall_lam x
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (backwardErrorObj_nonneg A b x)] at h2
      have h3 : Real.sqrt (1 / backwardErrorDualHard A b lam) ≤ backwardErrorVal A b :=
        le_csInf ⟨backwardErrorObj A b 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hsqrt_le x
      have h4 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / backwardErrorDualHard A b lam)]) h3
      rwa [Real.sq_sqrt ht_lam_pos.le] at h4
    rwa [one_div_le hdual_pos htStar_pos] at hle_val
  have hsInf_eq :
      sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b) =
        1 / backwardErrorVal A b ^ 2 :=
    le_antisymm hsInf_le_inv hinv_le_sInf
  rw [hsInf_eq, one_div_one_div]

/-- **Combined hidden-convexity optimal-value theorem (`\label{cf:4}`)**: piecewise univariate
reciprocal reformulation of `backwardErrorVal A b ^ 2` when `0 < ‖A‖`, `0 < euclidNorm b`, and
`0 < backwardErrorVal A b`. -/
theorem backwardError_hidden_convexity {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) (hA : 0 < ‖A‖) {b : m → ℝ} (hb : 0 < euclidNorm b)
    (hval_pos : 0 < backwardErrorVal A b) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    (Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec →
      backwardErrorVal A b ^ 2 =
        1 / sInf (backwardErrorDualHard A b '' backwardErrorDomHard A b)) ∧
    (Aᵀ *ᵥ b ∉ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec →
      backwardErrorVal A b ^ 2 =
        1 / sInf (backwardErrorDualEasy A b '' backwardErrorDomEasy A b)) :=
  ⟨fun hb_hard ↦ backwardError_hidden_convexity_hard A hA hb hval_pos hb_hard,
   fun hb_easy ↦ backwardError_hidden_convexity_easy A hA hb hval_pos hb_easy⟩

/-! ### Univariate Convexity of Problem (`\label{cf:4}`) (`main.tex`, line 487) -/

private lemma convexOn_Ioi_inv_add_be (a : ℝ) :
    ConvexOn ℝ (Set.Ioi (-a)) (fun x : ℝ ↦ 1 / (a + x)) := by
  refine ⟨convex_Ioi (-a), fun x hx y hy s t hs ht hst ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  have hu : 0 < a + x := by linarith
  have hv : 0 < a + y := by linarith
  have h1 : (s + t) * a = a := by rw [hst, one_mul]
  have hxy : a + (s * x + t * y) = s * (a + x) + t * (a + y) := by linarith
  have hw : 0 < s * (a + x) + t * (a + y) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [zero_add] at hst
      rw [hst, one_mul]
      linarith
    · have h1' : 0 < s * (a + x) := mul_pos hs_pos hu
      have h2' : 0 ≤ t * (a + y) := mul_nonneg ht hv.le
      linarith
  simp only [smul_eq_mul, hxy]
  have hdiff : s * (1 / (a + x)) + t * (1 / (a + y)) - 1 / (s * (a + x) + t * (a + y)) =
      (s * t * ((a + x) - (a + y)) ^ 2) / ((a + x) * (a + y) * (s * (a + x) + t * (a + y))) := by
    have hs_eq : s = 1 - t := by linarith
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [hs_eq]
    ring
  have hnonneg : 0 ≤ (s * t * ((a + x) - (a + y)) ^ 2) /
      ((a + x) * (a + y) * (s * (a + x) + t * (a + y))) :=
    div_nonneg (mul_nonneg (mul_nonneg hs ht) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)
  linarith

private lemma convexOn_Iio_inv_sub (a : ℝ) :
    ConvexOn ℝ (Set.Iio a) (fun x : ℝ ↦ 1 / (a - x)) := by
  refine ⟨convex_Iio a, fun x hx y hy s t hs ht hst ↦ ?_⟩
  simp only [Set.mem_Iio] at hx hy
  have hu : 0 < a - x := by linarith
  have hv : 0 < a - y := by linarith
  have h1 : (s + t) * a = a := by rw [hst, one_mul]
  have hxy : a - (s * x + t * y) = s * (a - x) + t * (a - y) := by linarith
  have hw : 0 < s * (a - x) + t * (a - y) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [zero_add] at hst
      rw [hst, one_mul]
      linarith
    · have h1' : 0 < s * (a - x) := mul_pos hs_pos hu
      have h2' : 0 ≤ t * (a - y) := mul_nonneg ht hv.le
      linarith
  simp only [smul_eq_mul, hxy]
  have hdiff : s * (1 / (a - x)) + t * (1 / (a - y)) - 1 / (s * (a - x) + t * (a - y)) =
      (s * t * ((a - x) - (a - y)) ^ 2) / ((a - x) * (a - y) * (s * (a - x) + t * (a - y))) := by
    have hs_eq : s = 1 - t := by linarith
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [hs_eq]
    ring
  have hnonneg : 0 ≤ (s * t * ((a - x) - (a - y)) ^ 2) /
      ((a - x) * (a - y) * (s * (a - x) + t * (a - y))) :=
    div_nonneg (mul_nonneg (mul_nonneg hs ht) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)
  linarith

private lemma convexOn_one_div_sub_of_convexOn {D : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ D g)
    (C : ℝ) (hlt : ∀ x ∈ D, g x < C) :
    ConvexOn ℝ D (fun x : ℝ ↦ 1 / (C - g x)) := by
  refine ⟨hg.1, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hu : 0 < C - g x := sub_pos.mpr (hlt x hx)
  have hv : 0 < C - g y := sub_pos.mpr (hlt y hy)
  have hconv_g : g (s • x + t • y) ≤ s * g x + t * g y := hg.2 hx hy hs ht hst
  have h1 : (s + t) * C = C := by rw [hst, one_mul]
  have hw : 0 < s * (C - g x) + t * (C - g y) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [zero_add] at hst
      rw [hst, one_mul]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos hu) (mul_nonneg ht hv.le)
  have hden_le : s * (C - g x) + t * (C - g y) ≤ C - g (s • x + t • y) := by linarith
  have hinv_le : 1 / (C - g (s • x + t • y)) ≤ 1 / (s * (C - g x) + t * (C - g y)) :=
    one_div_le_one_div_of_le hw hden_le
  have hdiff : s * (1 / (C - g x)) + t * (1 / (C - g y)) - 1 / (s * (C - g x) + t * (C - g y)) =
      (s * t * ((C - g x) - (C - g y)) ^ 2) /
        ((C - g x) * (C - g y) * (s * (C - g x) + t * (C - g y))) := by
    have hs_eq : s = 1 - t := by linarith
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [hs_eq]
    ring
  have hnonneg : 0 ≤ (s * t * ((C - g x) - (C - g y)) ^ 2) /
      ((C - g x) * (C - g y) * (s * (C - g x) + t * (C - g y))) :=
    div_nonneg (mul_nonneg (mul_nonneg hs ht) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hu.le hv.le) hw.le)
  have hcomb_ge : 1 / (s * (C - g x) + t * (C - g y)) ≤
      s * (1 / (C - g x)) + t * (1 / (C - g y)) := by
    rw [← hdiff] at hnonneg
    exact sub_nonneg.mp hnonneg
  simp only [smul_eq_mul] at hinv_le ⊢
  exact hinv_le.trans hcomb_ge

private lemma convexOn_finset_sum_be {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hD
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext x
    simp [Finset.sum_insert ha]

private lemma convexOn_quad_sub_smul_one_inv {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    ConvexOn ℝ (Set.Ioo 0 hAtA.minEigenvalue)
      (fun lam : ℝ ↦ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
  intro hAtA
  let hH := Matrix.isHermitian_iff_isSymm.mpr hAtA
  let u : n → ℝ := Aᵀ *ᵥ b
  have hsum : ConvexOn ℝ (Set.Ioo 0 hAtA.minEigenvalue)
      (fun lam : ℝ ↦ ∑ i : n,
        (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 * (1 / (hH.eigenvalues i - lam))) := by
    refine convexOn_finset_sum_be Finset.univ (convex_Ioo 0 hAtA.minEigenvalue) fun i _ ↦ ?_
    have hsub_i : Set.Ioo 0 hAtA.minEigenvalue ⊆ Set.Iio (hH.eigenvalues i) := fun lam hlam ↦ by
      simp only [Set.mem_Ioo] at hlam
      simp only [Set.mem_Iio]
      linarith [minEigenvalue_le_eigenvalues hAtA i]
    exact ((convexOn_Iio_inv_sub (hH.eigenvalues i)).subset hsub_i
      (convex_Ioo 0 hAtA.minEigenvalue)).smul (sq_nonneg _)
  have heq : Set.EqOn
      (fun lam : ℝ ↦ u ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ u)
      (fun lam : ℝ ↦ ∑ i : n,
        (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 * (1 / (hH.eigenvalues i - lam)))
      (Set.Ioo 0 hAtA.minEigenvalue) := fun lam hlam ↦ by
    simp only [Set.mem_Ioo] at hlam
    dsimp only [u]
    rw [dotProduct_sub_smul_one_inv_mulVec hAtA hlam.2 u]
    dsimp only [u]
    simp only [div_eq_mul_inv, one_mul]
  exact hsum.congr heq.symm

private lemma convexOn_quad_sub_smul_one_pinv {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {b : m → ℝ}
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec) :
    let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
    ConvexOn ℝ (Set.Ioc 0 hAtA.minEigenvalue)
      (fun lam : ℝ ↦ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) := by
  intro hAtA
  dsimp only at hb_hard
  let hH := Matrix.isHermitian_iff_isSymm.mpr hAtA
  let u : n → ℝ := Aᵀ *ᵥ b
  have hsum : ConvexOn ℝ (Set.Ioc 0 hAtA.minEigenvalue)
      (fun lam : ℝ ↦ ∑ i : n,
        if hH.eigenvalues i = hAtA.minEigenvalue then 0
        else (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 *
          (1 / (hH.eigenvalues i - lam))) := by
    refine convexOn_finset_sum_be Finset.univ (convex_Ioc 0 hAtA.minEigenvalue) fun i _ ↦ ?_
    by_cases heig : hH.eigenvalues i = hAtA.minEigenvalue
    · simp only [heig, ↓reduceIte]
      exact convexOn_const 0 (convex_Ioc 0 hAtA.minEigenvalue)
    · simp only [heig, ↓reduceIte]
      have hlt : hAtA.minEigenvalue < hH.eigenvalues i :=
        lt_of_le_of_ne (minEigenvalue_le_eigenvalues hAtA i) (Ne.symm heig)
      have hsub_i : Set.Ioc 0 hAtA.minEigenvalue ⊆ Set.Iio (hH.eigenvalues i) := fun lam hlam ↦ by
        simp only [Set.mem_Ioc] at hlam
        simp only [Set.mem_Iio]
        linarith
      exact ((convexOn_Iio_inv_sub (hH.eigenvalues i)).subset hsub_i
        (convex_Ioc 0 hAtA.minEigenvalue)).smul (sq_nonneg _)
  have heq : Set.EqOn
      (fun lam : ℝ ↦ u ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ u)
      (fun lam : ℝ ↦ ∑ i : n,
        if hH.eigenvalues i = hAtA.minEigenvalue then 0
        else (hH.eigenvectorBasis.repr (WithLp.toLp 2 u) i) ^ 2 *
          (1 / (hH.eigenvalues i - lam)))
      (Set.Ioc 0 hAtA.minEigenvalue) := fun lam hlam ↦ by
    simp only [Set.mem_Ioc] at hlam
    dsimp only [u]
    rw [dotProduct_sub_smul_one_pinv_mulVec_of_mem_range hAtA hb_hard hlam.2]
    simp only [div_eq_mul_inv, one_mul]
  exact hsum.congr heq.symm

/-- **Convexity of the easy-case univariate feasible domain (`\label{cf:4}`, line 487)**:
`backwardErrorDomEasy A b` is a convex subset of `ℝ`. -/
theorem convex_backwardErrorDomEasy {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (backwardErrorDomEasy A b) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  have heq : backwardErrorDomEasy A b =
      {lam ∈ Set.Ioo 0 hAtA.minEigenvalue |
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2} := by
    ext lam
    simp [backwardErrorDomEasy, Set.mem_Ioo, and_assoc]
  rw [heq]
  exact (convexOn_quad_sub_smul_one_inv A b).convex_lt (euclidNorm b ^ 2)

/-- **Univariate convexity in the easy case (`\label{cf:4}`, line 487)**:
`backwardErrorDualEasy A b` is convex on `backwardErrorDomEasy A b`. -/
theorem convexOn_backwardErrorDualEasy {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    ConvexOn ℝ (backwardErrorDomEasy A b) (backwardErrorDualEasy A b) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  have hDom : Convex ℝ (backwardErrorDomEasy A b) := convex_backwardErrorDomEasy A b
  have hsub_Ioi : backwardErrorDomEasy A b ⊆ Set.Ioi (0 : ℝ) := fun _ hlam ↦ hlam.1
  have hsub_Ioo : backwardErrorDomEasy A b ⊆ Set.Ioo 0 hAtA.minEigenvalue :=
    fun _ hlam ↦ ⟨hlam.1, hlam.2.1⟩
  have hinv_lam : ConvexOn ℝ (backwardErrorDomEasy A b) (fun lam : ℝ ↦ ‖A‖ ^ 2 / lam) := by
    have h0 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun lam : ℝ ↦ 1 / (0 + lam)) := by
      simpa using convexOn_Ioi_inv_add_be 0
    have h1 : ConvexOn ℝ (backwardErrorDomEasy A b) (fun lam : ℝ ↦ 1 / lam) := by
      convert h0.subset hsub_Ioi hDom using 1
      ext lam; simp
    convert h1.smul (sq_nonneg ‖A‖) using 1
    ext lam; simp [div_eq_mul_inv]
  have hquad_sub : ConvexOn ℝ (backwardErrorDomEasy A b)
      (fun lam : ℝ ↦ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)) :=
    (convexOn_quad_sub_smul_one_inv A b).subset hsub_Ioo hDom
  have hrec : ConvexOn ℝ (backwardErrorDomEasy A b)
      (fun lam : ℝ ↦
        euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b))) := by
    have h1 := convexOn_one_div_sub_of_convexOn hquad_sub (euclidNorm b ^ 2)
      (fun _ hlam ↦ hlam.2.2)
    convert h1.smul (sq_nonneg (euclidNorm b)) using 1
    ext lam; simp [div_eq_mul_inv]
  exact hinv_lam.add hrec

/-- **Convexity of the hard-case univariate feasible domain (`\label{cf:4}`, line 487)**:
when `Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`, `backwardErrorDomHard A b`
is a convex subset of `ℝ`. -/
theorem convex_backwardErrorDomHard {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {b : m → ℝ}
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec) :
    Convex ℝ (backwardErrorDomHard A b) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  have heq : backwardErrorDomHard A b =
      {lam ∈ Set.Ioc 0 hAtA.minEigenvalue |
        (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b) < euclidNorm b ^ 2} := by
    ext lam
    simp [backwardErrorDomHard, Set.mem_Ioc, and_assoc]
  rw [heq]
  exact (convexOn_quad_sub_smul_one_pinv A hb_hard).convex_lt (euclidNorm b ^ 2)

/-- **Univariate convexity in the hard case (`\label{cf:4}`, line 487)**:
when `Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec`, `backwardErrorDualHard A b`
is convex on `backwardErrorDomHard A b`. -/
theorem convexOn_backwardErrorDualHard {m n : Type u} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {b : m → ℝ}
    (hb_hard :
      let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
      Aᵀ *ᵥ b ∈ Set.range (Aᵀ * A - hAtA.minEigenvalue • 1).mulVec) :
    ConvexOn ℝ (backwardErrorDomHard A b) (backwardErrorDualHard A b) := by
  let hAtA : (Aᵀ * A).IsSymm := isSymm_transpose_mul_self_rect A
  have hDom : Convex ℝ (backwardErrorDomHard A b) := convex_backwardErrorDomHard A hb_hard
  have hsub_Ioi : backwardErrorDomHard A b ⊆ Set.Ioi (0 : ℝ) := fun _ hlam ↦ hlam.1
  have hsub_Ioc : backwardErrorDomHard A b ⊆ Set.Ioc 0 hAtA.minEigenvalue :=
    fun _ hlam ↦ ⟨hlam.1, hlam.2.1⟩
  have hinv_lam : ConvexOn ℝ (backwardErrorDomHard A b) (fun lam : ℝ ↦ ‖A‖ ^ 2 / lam) := by
    have h0 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun lam : ℝ ↦ 1 / (0 + lam)) := by
      simpa using convexOn_Ioi_inv_add_be 0
    have h1 : ConvexOn ℝ (backwardErrorDomHard A b) (fun lam : ℝ ↦ 1 / lam) := by
      convert h0.subset hsub_Ioi hDom using 1
      ext lam; simp
    convert h1.smul (sq_nonneg ‖A‖) using 1
    ext lam; simp [div_eq_mul_inv]
  have hquad_sub : ConvexOn ℝ (backwardErrorDomHard A b)
      (fun lam : ℝ ↦ (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b)) :=
    (convexOn_quad_sub_smul_one_pinv A hb_hard).subset hsub_Ioc hDom
  have hrec : ConvexOn ℝ (backwardErrorDomHard A b)
      (fun lam : ℝ ↦
        euclidNorm b ^ 2 /
          (euclidNorm b ^ 2 - (Aᵀ *ᵥ b) ⬝ᵥ (Aᵀ * A - lam • 1).pinv *ᵥ (Aᵀ *ᵥ b))) := by
    have h1 := convexOn_one_div_sub_of_convexOn hquad_sub (euclidNorm b ^ 2)
      (fun _ hlam ↦ hlam.2.2)
    convert h1.smul (sq_nonneg (euclidNorm b)) using 1
    ext lam; simp [div_eq_mul_inv]
  exact hinv_lam.add hrec

end Papers.arxiv_2109_03001

end
