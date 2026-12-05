/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wu, Peng Chen, Omar Ghattas, "An
   efficient method for goal-oriented linear Bayesian optimal experimental design: Application
   to optimal sensor placement", arXiv:2102.06627, https://arxiv.org/abs/2102.06627. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetLoewner
public import PaperLib.Analysis.Matrix.SingularValueRearrangement
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2102_06627.LinearInverse

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Low-Rank Approximation Error Analysis for Goal-Oriented EIG

This module formalizes Section 3.3 (lines 342–504) of Wu, Chen, and Ghattas
(`arXiv:2102.06627v2`):

1. **Spectral truncation and approximate goal-oriented EIG (Equations (3.14), (3.17), (2.11))**:
   - Canonical spectral truncation `spectralTrunc hH k` ($U_k Z_k U_k^T$) and spectral tail
     `spectralTail hH k` ($U_\perp Z_\perp U_\perp^T$) of a real positive-semidefinite matrix
     $\mathbf{H} \in \mathbb{R}^{d \times d}$ in its decreasing eigenbasis `eigenvalues₀`.
   - Approximate effective noise covariance
     $\hat{\mathbf{\Gamma}}_{\eta}(W) := W(\mathbf{\Gamma}_{\mathrm{n}}^d +
     \Delta\hat{\mathbf{H}}_d)W^T$, approximate goal-oriented EIG
     $\hat{\Psi}^{\rho}(W) := \frac{1}{2}\log\det(\mathbf{I}_r +
     \hat{L}^T W \hat{\mathbf{H}}_d^{\rho} W^T \hat{L})$,
     and minimum sensor noise variance $\sigma_{\min}^2 := \min(\sigma_1^2, \dots, \sigma_d^2)$.
2. **Supporting spectral and log-determinant results (Propositions 3.5–3.7, Lemma 3.8)**:
   - `mul_charpoly_comm` and `mul_nonzero_eigenvalues_eq` (Proposition 3.5): $AB$ and $BA$
     share the same nonzero eigenvalues.
   - `posSemidef_log_det_one_add_sub_bounds` (Proposition 3.6): Alexanderian–Saibaba
     Loewner subadditivity $0 \le \log\det(I + A) - \log\det(I + B) \le \log\det(I + A - B)$ for
     Hermitian positive-semidefinite $A \ge B$.
   - `yue_singularValue_rearrangement` (Proposition 3.7) and
     `log_det_one_add_mul_transpose_rearrangement` (Lemma 3.8): Yue's
     multiplicative singular-value rearrangement inequality and its $\log\det(I + A B A^T)$
     specialization.
3. **Low-rank EIG error bound (Theorem 3.4, Equation (3.18)) and counterexample witness**:
   - `goalEIG_lowRank_error_bound`: proves
     $$|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| \le \frac{1}{2}\sum_{i=k+1}^d
       \log(1 + \zeta_i/\sigma_{\min}^2) + \frac{1}{2}\sum_{i=l+1}^{\min(d, l+k)}
       \log(1 + \lambda_i \zeta_1 / \sigma_{\min}^4)$$
     for every sensor design matrix $W \in \mathcal{W}$.
   - `thm_lowRankEIG_printed_sum_counterexample`: explicit `Fin 3` (`d = 3, r = 1, k = 1, l = 1`)
     counterexample showing that the printed upper limit $\sum_{i=l+1}^k$ in Equation (3.18)
     and Equation (3.32) vanishes when $k < l + 1$ while
     $|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| = \frac{1}{2}\log(121/21) > 0$.

## Main declarations

- `spectralTrunc`, `spectralTail`, `approxGoalNoiseCov`, `approxGoalEIG`, `minNoiseVar`,
  `spectralTrunc_add_spectralTail`, `spectralTrunc_posSemidef`, `spectralTail_posSemidef`,
  `spectralTrunc_le`, `spectralTail_le`.
- `mul_charpoly_comm`, `mul_nonzero_eigenvalues_eq`, `posSemidef_log_det_one_add_sub_bounds`,
  `yue_singularValue_rearrangement`, `log_det_one_add_mul_transpose_rearrangement`.
- `goalEIG_lowRank_error_bound`, `thm_lowRankEIG_printed_sum_counterexample`.

## Source correspondence

`paper.tex` (`arXiv:2102.06627v2`, Section 3.3, lines 342–504):
- Equations (3.14), (3.17), (2.11): `spectralTrunc`,
  `spectralTail`, `approxGoalNoiseCov`, `approxGoalEIG`, `minNoiseVar`.
- Proposition 3.5: `mul_charpoly_comm`, `mul_nonzero_eigenvalues_eq`.
- Proposition 3.6: `posSemidef_log_det_one_add_sub_bounds`.
- Proposition 3.7: `yue_singularValue_rearrangement`.
- Lemma 3.8: `log_det_one_add_mul_transpose_rearrangement`.
- Theorem 3.4, Equation (3.18): `goalEIG_lowRank_error_bound`.

## Formalization notes

- In `paper.tex`, Section 3.3, Theorem 3.4 (Equation (3.18), line 370) and Equation (3.32)
  (line 492), the second sum is printed as
  $\frac{1}{2}\sum_{i=l+1}^k \log(1 + \lambda_i \zeta_1/\sigma_{\min}^4)$. Because
  the $k$ nonzero singular values of $W V_\perp \Lambda_\perp^{1/2}(\cdots) U_k Z_k^{1/2}$ start at
  index $i = l + 1$ of the $\Delta\mathbf{H}_d$ spectrum, there are up to $\min(d - l, k)$ terms,
  corresponding to $i \in \{l + 1, \dots, \min(d, l + k)\}$. When $k < l + 1$ (e.g., scalar QoI
  with $k = 1$ and $l = 1$), the printed sum $\sum_{i=l+1}^k$ is empty ($0$), which violates the
  inequality; see `thm_lowRankEIG_printed_sum_counterexample`.
-/

public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2102_06627

section LowRankApproximation

/-! ### 1. Supporting Propositions (`\label{prop:eig}`, `\label{prop:det}`,
`\label{prop:rearrangement}`, `\label{lem:rearrangement}`) -/

/-- **Proposition 3.5, Characteristic Polynomial Identity (`\label{prop:eig}`)**: for
$A \in K^{m \times n}$ and $B \in K^{n \times m}$ with $m \le n$,
$\chi_{BA}(X) = X^{n - m} \chi_{AB}(X)$. -/
theorem mul_charpoly_comm {K m n : Type*} [CommRing K] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K) (hmn : Fintype.card m ≤ Fintype.card n) :
    (B * A).charpoly = Polynomial.X ^ (Fintype.card n - Fintype.card m) * (A * B).charpoly :=
  Matrix.charpoly_mul_comm_of_le B A hmn

/-- **Proposition 3.5 (`\label{prop:eig}`)**: for $A \in K^{m \times n}$ and
$B \in K^{n \times m}$ over an integral domain $K$, $AB$ and $BA$ have the exact same
nonzero eigenvalues (roots of their characteristic polynomials). -/
theorem mul_nonzero_eigenvalues_eq {K m n : Type*} [CommRing K] [IsDomain K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K) {μ : K} (hμ : μ ≠ 0) :
    Polynomial.IsRoot (A * B).charpoly μ ↔ Polynomial.IsRoot (B * A).charpoly μ := by
  rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
  · rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, Matrix.charpoly_mul_comm_of_le B A hmn,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff']
    simp [hμ]
  · rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, Matrix.charpoly_mul_comm_of_le A B hnm,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff']
    simp [hμ]

/-- **Proposition 3.6 (`\label{prop:det}`)**: for Hermitian positive-semidefinite matrices
$A, B \in \mathbb{C}^{n \times n}$ with $B \le A$ ($A - B$ Hermitian positive semidefinite),
$0 \le \log\det(I + A) - \log\det(I + B) \le \log\det(I + A - B)$. -/
theorem posSemidef_log_det_one_add_sub_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hB : B.PosSemidef) (hBA : B ≤ A) :
    0 ≤ Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det) ∧
      Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det) ≤
        Real.log (RCLike.re (1 + (A - B)).det) :=
  hB.log_re_det_one_add_sub_le hBA

/-- **Proposition 3.7 (`\label{prop:rearrangement}`)**: if $f : [0, \infty) \to \mathbb{R}$ is
continuous on $[0, \infty)$, differentiable on $(0, \infty)$, and $x \mapsto x f'(x)$ is monotone
increasing on $(0, \infty)$, then for any $A, B \in \mathbb{R}^{n \times m}$,
$\sum_{i=1}^n f(\upsilon_i(AB^T)) \le \sum_{i=1}^n f(\upsilon_i(A)\upsilon_i(B))$. -/
theorem yue_singularValue_rearrangement {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A B : Matrix n m ℝ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin (Fintype.card n), f ((Matrix.toEuclideanLin (A * Bᵀ)).singularValues i) ≤
      ∑ i : Fin (Fintype.card n),
        f ((Matrix.toEuclideanLin A).singularValues i *
          (Matrix.toEuclideanLin B).singularValues i) :=
  Matrix.sum_card_singularValues_mul_transpose_le A B hf_cont hf_diff hf_mono

/-- **Lemma 3.8 (`\label{lem:rearrangement}`)**: for $A \in \mathbb{R}^{n \times m}$ and
positive-semidefinite $B \in \mathbb{R}^{m \times m}$,
$\log\det(I + A B A^T) \le \sum_{i=1}^m \log(1 + \upsilon_i(A^T A)\upsilon_i(B))$. -/
theorem log_det_one_add_mul_transpose_rearrangement {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n m ℝ) {B : Matrix m m ℝ} (hB : B.PosSemidef) :
    Real.log (1 + A * B * Aᵀ).det ≤
      ∑ i : Fin (Fintype.card m),
        Real.log (1 + (Matrix.toEuclideanLin (Aᵀ * A)).singularValues i *
          (Matrix.toEuclideanLin B).singularValues i) :=
  Matrix.log_det_one_add_mul_transpose_le A hB

/-! ### 2. Spectral Truncation and Approximate Goal-Oriented EIG (`\label{eq:svd}`,
`\label{eq:Psihat}`) -/

private noncomputable def eigenBasisOfPosSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) :
    OrthonormalBasis (Fin (Fintype.card d)) ℝ (EuclideanSpace ℝ d) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian).eigenvectorBasis
    finrank_euclideanSpace

private noncomputable def diagInEigenBasis {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef)
    (w : Fin (Fintype.card d) → ℝ) : Matrix d d ℝ :=
  let e := eigenBasisOfPosSemidef hH
  let b := (EuclideanSpace.basisFun d ℝ).toBasis
  LinearMap.toMatrix b b (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w))

private lemma toLin_diagInEigenBasis {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (w : Fin (Fintype.card d) → ℝ) :
    let e := eigenBasisOfPosSemidef hH
    Matrix.toEuclideanLin (diagInEigenBasis hH w) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w) := by
  intro e
  let b := (EuclideanSpace.basisFun d ℝ).toBasis
  change Matrix.toLin b b
    (LinearMap.toMatrix b b (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w))) = _
  exact Matrix.toLin_toMatrix b b _

private lemma diagInEigenBasis_apply {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (w : Fin (Fintype.card d) → ℝ)
    (i : Fin (Fintype.card d)) :
    Matrix.toEuclideanLin (diagInEigenBasis hH w) (eigenBasisOfPosSemidef hH i) =
      w i • eigenBasisOfPosSemidef hH i := by
  rw [toLin_diagInEigenBasis]
  let e := eigenBasisOfPosSemidef hH
  change Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w) (e.toBasis i) = w i • e.toBasis i
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal_apply]

private lemma diagInEigenBasis_add {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (w₁ w₂ : Fin (Fintype.card d) → ℝ) :
    diagInEigenBasis hH w₁ + diagInEigenBasis hH w₂ = diagInEigenBasis hH (w₁ + w₂) := by
  let b := (EuclideanSpace.basisFun d ℝ).toBasis
  apply (Matrix.toLin b b).injective
  change Matrix.toEuclideanLin (diagInEigenBasis hH w₁ + diagInEigenBasis hH w₂) =
    Matrix.toEuclideanLin (diagInEigenBasis hH (w₁ + w₂))
  rw [map_add, toLin_diagInEigenBasis, toLin_diagInEigenBasis, toLin_diagInEigenBasis,
    ← map_add, Matrix.diagonal_add]
  rfl

private lemma diagInEigenBasis_eigenvalues₀ {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) :
    diagInEigenBasis hH hH.isHermitian.eigenvalues₀ = H := by
  let e := eigenBasisOfPosSemidef hH
  let b := (EuclideanSpace.basisFun d ℝ).toBasis
  apply (Matrix.toLin b b).injective
  apply e.toBasis.ext
  intro i
  change Matrix.toEuclideanLin (diagInEigenBasis hH hH.isHermitian.eigenvalues₀) (e i) =
    Matrix.toEuclideanLin H (e i)
  rw [diagInEigenBasis_apply]
  have hT : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  exact (hT.apply_eigenvectorBasis finrank_euclideanSpace i).symm

private lemma diagInEigenBasis_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) {w : Fin (Fintype.card d) → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    (diagInEigenBasis hH w).PosSemidef := by
  let e := eigenBasisOfPosSemidef hH
  let T := Matrix.toEuclideanLin (diagInEigenBasis hH w)
  have happly : ∀ i, T (e i) = w i • e i := fun i ↦ diagInEigenBasis_apply hH w i
  have hsymm : T.IsSymmetric := by
    intro x y
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, happly, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hherm : (diagInEigenBasis hH w).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ d := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ (diagInEigenBasis hH w *ᵥ x) = inner ℝ v (T v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hdot, ← e.sum_repr v]
  simp only [map_sum, map_smul, happly, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hw i) (mul_self_nonneg _)) zero_le_one
    |> fun h ↦ by simpa only [mul_one, mul_left_comm] using h

/-- Rank-$k$ spectral truncation $\hat{\mathbf{H}}_d = U_k Z_k U_k^T$ of a real
positive-semidefinite matrix $\mathbf{H} \in \mathbb{R}^{d \times d}$ (`\label{eq:svd}`),
retaining the $k$ leading eigenpairs in decreasing eigenvalue order. -/
noncomputable def spectralTrunc {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) : Matrix d d ℝ :=
  diagInEigenBasis hH (fun i : Fin (Fintype.card d) ↦
    if (i : ℕ) < k then hH.isHermitian.eigenvalues₀ i else 0)

/-- Spectral tail $U_\perp Z_\perp U_\perp^T = \mathbf{H}_d - \hat{\mathbf{H}}_d$ of a real
positive-semidefinite matrix $\mathbf{H} \in \mathbb{R}^{d \times d}$ (`\label{eq:svd}`),
retaining the remaining eigenpairs from index $k$ onward. -/
noncomputable def spectralTail {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) : Matrix d d ℝ :=
  diagInEigenBasis hH (fun i : Fin (Fintype.card d) ↦
    if k ≤ (i : ℕ) then hH.isHermitian.eigenvalues₀ i else 0)

/-- Orthogonal spectral decomposition
$\hat{\mathbf{H}}_d + U_\perp Z_\perp U_\perp^T = \mathbf{H}_d$ (line 414). -/
theorem spectralTrunc_add_spectralTail {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    spectralTrunc hH k + spectralTail hH k = H := by
  rw [spectralTrunc, spectralTail, diagInEigenBasis_add]
  have hsum :
      (fun i : Fin (Fintype.card d) ↦
        (if (i : ℕ) < k then hH.isHermitian.eigenvalues₀ i else 0) +
          (if k ≤ (i : ℕ) then hH.isHermitian.eigenvalues₀ i else 0)) =
        hH.isHermitian.eigenvalues₀ := by
    ext i
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  change diagInEigenBasis hH
    (fun i : Fin (Fintype.card d) ↦
      (if (i : ℕ) < k then hH.isHermitian.eigenvalues₀ i else 0) +
        (if k ≤ (i : ℕ) then hH.isHermitian.eigenvalues₀ i else 0)) = H
  rw [hsum, diagInEigenBasis_eigenvalues₀]

/-- The rank-$k$ spectral truncation $\hat{\mathbf{H}}_d$ is positive semidefinite. -/
theorem spectralTrunc_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    (spectralTrunc hH k).PosSemidef := by
  refine diagInEigenBasis_posSemidef hH fun i ↦ ?_
  split_ifs
  · exact hH.eigenvalues₀_nonneg i
  · exact le_rfl

/-- The spectral tail $U_\perp Z_\perp U_\perp^T$ is positive semidefinite. -/
theorem spectralTail_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    (spectralTail hH k).PosSemidef := by
  refine diagInEigenBasis_posSemidef hH fun i ↦ ?_
  split_ifs
  · exact hH.eigenvalues₀_nonneg i
  · exact le_rfl

private lemma sub_spectralTrunc {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    H - spectralTrunc hH k = spectralTail hH k :=
  (eq_sub_of_add_eq' (spectralTrunc_add_spectralTail hH k)).symm

private lemma sub_spectralTail {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    H - spectralTail hH k = spectralTrunc hH k :=
  (eq_sub_of_add_eq (spectralTrunc_add_spectralTail hH k)).symm

/-- Loewner dominance $\hat{\mathbf{H}}_d \le \mathbf{H}_d$. -/
theorem spectralTrunc_le {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    spectralTrunc hH k ≤ H := by
  rw [Matrix.le_iff, sub_spectralTrunc hH k]
  exact spectralTail_posSemidef hH k

/-- Loewner dominance $U_\perp Z_\perp U_\perp^T \le \mathbf{H}_d$. -/
theorem spectralTail_le {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) :
    spectralTail hH k ≤ H := by
  rw [Matrix.le_iff, sub_spectralTail hH k]
  exact spectralTrunc_posSemidef hH k

/-- Approximate design-dependent effective noise covariance
$\hat{\mathbf{\Gamma}}_{\eta}(W) := W(\mathbf{\Gamma}_{\mathrm{n}}^d + \Delta\hat{\mathbf{H}}_d)W^T$
(line 359). -/
@[expose] def approxGoalNoiseCov {r d : Type*} [Fintype d]
    (W : Matrix r d ℝ) (Γnd ΔHhat : Matrix d d ℝ) : Matrix r r ℝ :=
  W * (Γnd + ΔHhat) * Wᵀ

/-- Approximate goal-oriented expected information gain
$\hat{\Psi}^{\rho}(W) := \frac{1}{2}\log\det(\mathbf{I}_r +
\hat{L}^T W \hat{\mathbf{H}}_d^{\rho} W^T \hat{L})$ (`\label{eq:Psihat}`). -/
@[expose] noncomputable def approxGoalEIG {r d : Type*} [Fintype r] [DecidableEq r] [Fintype d]
    (Lhat : Matrix r r ℝ) (W : Matrix r d ℝ) (HrhoHat : Matrix d d ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det

/-- Minimum sensor noise variance $\sigma_{\min}^2 := \min(\sigma_1^2, \dots, \sigma_d^2)$
(`\label{eq:Gamma_n_d}`, line 373). -/
@[expose] def minNoiseVar {d : Type*} [Fintype d] [Nonempty d] (σSq : d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty σSq

/-- For a diagonal sensor noise covariance
$\mathbf{\Gamma}_{\mathrm{n}}^d = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2)$,
$\sigma_{\min}^2 \mathbf{I}_d \le \mathbf{\Gamma}_{\mathrm{n}}^d$. -/
theorem minNoiseVar_smul_one_le_diagonal {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (σSq : d → ℝ) :
    minNoiseVar σSq • (1 : Matrix d d ℝ) ≤ Matrix.diagonal σSq := by
  rw [Matrix.le_iff]
  have hsub : Matrix.diagonal σSq - minNoiseVar σSq • (1 : Matrix d d ℝ) =
      Matrix.diagonal (fun i ↦ σSq i - minNoiseVar σSq) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsub, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))

/-! ### 3. Singular-Value Helper Lemmas for Theorem 3.4 -/

private lemma spectralTrunc_singularValues {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (k : ℕ) (i : Fin (Fintype.card d)) :
    (Matrix.toEuclideanLin (spectralTrunc hH k)).singularValues i =
      if (i : ℕ) < k then hH.isHermitian.eigenvalues₀ i else 0 := by
  let e := eigenBasisOfPosSemidef hH
  let w : Fin (Fintype.card d) → ℝ := fun j ↦
    if (j : ℕ) < k then hH.isHermitian.eigenvalues₀ j else 0
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ by
    dsimp [w]; split_ifs
    · exact hH.eigenvalues₀_nonneg j
    · exact le_rfl
  have hw_anti : Antitone fun j ↦ ‖w j‖ := fun a b hab ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (hw_nonneg a), Real.norm_of_nonneg (hw_nonneg b)]
    dsimp [w]
    split_ifs with hb ha
    · exact hH.isHermitian.eigenvalues₀_antitone hab
    · exfalso; exact ha (lt_of_le_of_lt hab hb)
    · exact hH.eigenvalues₀_nonneg a
    · exact le_rfl
  have hlin : Matrix.toEuclideanLin (spectralTrunc hH k) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w) :=
    toLin_diagInEigenBasis hH w
  rw [hlin, Matrix.singularValues_toLin_diagonal e w (Equiv.refl _) hw_anti i,
    Equiv.refl_apply, Real.norm_of_nonneg (hw_nonneg i)]

private def tailShiftEquiv (n k : ℕ) (hk : k ≤ n) : Fin n ≃ Fin n where
  toFun m :=
    if hm : (m : ℕ) < n - k then ⟨k + m, by omega⟩ else ⟨(m : ℕ) - (n - k), by omega⟩
  invFun j :=
    if hj : k ≤ (j : ℕ) then ⟨(j : ℕ) - k, by omega⟩ else ⟨(n - k) + (j : ℕ), by omega⟩
  left_inv m := by
    ext
    dsimp only
    split_ifs with hm h1 h2
    · simp
    · simp only at h1; omega
    · simp only at h2; omega
    · simp only; omega
  right_inv j := by
    ext
    dsimp only
    split_ifs with hj h1 h2
    · simp only; omega
    · simp only at h1; omega
    · simp only at h2; omega
    · simp only; omega

private lemma spectralTail_singularValues {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) {k : ℕ} (hk : k ≤ Fintype.card d)
    (m : Fin (Fintype.card d)) :
    (Matrix.toEuclideanLin (spectralTail hH k)).singularValues m =
      if hm : (m : ℕ) < Fintype.card d - k then
        hH.isHermitian.eigenvalues₀ ⟨k + m, by omega⟩
      else 0 := by
  let n := Fintype.card d
  let e := eigenBasisOfPosSemidef hH
  let w : Fin n → ℝ := fun j ↦
    if k ≤ (j : ℕ) then hH.isHermitian.eigenvalues₀ j else 0
  let π := tailShiftEquiv n k hk
  have hw_π : ∀ x : Fin n,
      w (π x) = if hx : (x : ℕ) < n - k then
        hH.isHermitian.eigenvalues₀ ⟨k + x, by omega⟩ else 0 := by
    intro x
    dsimp [w, π, tailShiftEquiv]
    split_ifs with hx h1 h2
    · rfl
    · simp only at h1; omega
    · simp only at h2; omega
    · rfl
  have hw_nonneg : ∀ x, 0 ≤ w (π x) := fun x ↦ by
    rw [hw_π]
    split_ifs
    · exact hH.eigenvalues₀_nonneg _
    · exact le_rfl
  have hw_anti : Antitone fun x ↦ ‖w (π x)‖ := fun a b hab ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (hw_nonneg a), Real.norm_of_nonneg (hw_nonneg b), hw_π a, hw_π b]
    split_ifs with hb ha
    · exact hH.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    · exfalso; exact ha (lt_of_le_of_lt hab hb)
    · exact hH.eigenvalues₀_nonneg _
    · exact le_rfl
  have hlin : Matrix.toEuclideanLin (spectralTail hH k) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal w) :=
    toLin_diagInEigenBasis hH w
  rw [hlin, Matrix.singularValues_toLin_diagonal e w π hw_anti m,
    Real.norm_of_nonneg (hw_nonneg m), hw_π m]

private lemma singularValues_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) {c : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ β, ‖Matrix.toEuclideanLin A x‖ ≤ c * ‖x‖) (i : ℕ) :
    (Matrix.toEuclideanLin (A * B)).singularValues i ≤
      c * (Matrix.toEuclideanLin B).singularValues i := by
  change ((Matrix.toLpLin 2 2) (A * B)).singularValues i ≤
    c * ((Matrix.toLpLin 2 2) B).singularValues i
  rw [Matrix.toLpLin_mul_same 2 A B]
  exact LinearMap.singularValues_comp_le ((Matrix.toLpLin 2 2) A) ((Matrix.toLpLin 2 2) B) hA i

private lemma singularValues_mul_le_right {α β γ : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) {c : ℝ}
    (hB : ∀ y : EuclideanSpace ℝ β, ‖Matrix.toEuclideanLin Bᵀ y‖ ≤ c * ‖y‖) (i : ℕ) :
    (Matrix.toEuclideanLin (A * B)).singularValues i ≤
      c * (Matrix.toEuclideanLin A).singularValues i := by
  classical
  rw [← Matrix.singularValues_toEuclideanLin_transpose (A * B), Matrix.transpose_mul,
    ← Matrix.singularValues_toEuclideanLin_transpose A]
  exact singularValues_mul_le_left Bᵀ Aᵀ hB i

private lemma designMatrix_norm_apply_le {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin W x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hinner :
        ∑ i : Fin r, ‖(Matrix.toEuclideanLin W x).ofLp i‖ ^ 2 ≤
          ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 := by
      have hpsd : (1 - Wᵀ * W).PosSemidef := Matrix.le_iff.mp hW.transpose_mul_self_le_one
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
      have hquad := hpsd.2 x.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hquad
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hquad
      have h1 : x.ofLp ⬝ᵥ x.ofLp = ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 := by
        simp [dotProduct, Real.norm_eq_abs, sq]
      have h2 : (W *ᵥ x.ofLp) ⬝ᵥ (W *ᵥ x.ofLp) =
          ∑ i : Fin r, ‖(Matrix.toEuclideanLin W x).ofLp i‖ ^ 2 := by
        simp [dotProduct, Real.norm_eq_abs, sq, Matrix.toEuclideanLin]
      linarith
    exact hinner
  nlinarith [norm_nonneg (Matrix.toEuclideanLin W x), norm_nonneg x]

private lemma designMatrix_transpose_norm_apply_le {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    (y : EuclideanSpace ℝ (Fin r)) :
    ‖Matrix.toEuclideanLin Wᵀ y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin Wᵀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have heq :
        ∑ j : Fin d, ‖(Matrix.toEuclideanLin Wᵀ y).ofLp j‖ ^ 2 =
          ∑ i : Fin r, ‖y.ofLp i‖ ^ 2 := by
      have hww : (W * Wᵀ) *ᵥ y.ofLp = y.ofLp := by
        rw [hW.mul_transpose_self, Matrix.one_mulVec]
      have hdot : y.ofLp ⬝ᵥ ((W * Wᵀ) *ᵥ y.ofLp) = y.ofLp ⬝ᵥ y.ofLp := by rw [hww]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
      simpa [dotProduct, Real.norm_eq_abs, sq, Matrix.toEuclideanLin] using hdot
    exact heq.le
  nlinarith [norm_nonneg (Matrix.toEuclideanLin Wᵀ y), norm_nonneg y]

private lemma singularValues_design_mul_le {r d m : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    (S : Matrix (Fin d) (Fin m) ℝ) (i : ℕ) :
    (Matrix.toEuclideanLin (W * S)).singularValues i ≤
      (Matrix.toEuclideanLin S).singularValues i := by
  simpa only [one_mul] using singularValues_mul_le_left W S (designMatrix_norm_apply_le hW) i

private lemma singularValues_design_transpose_mul_le {r d m : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    (S : Matrix (Fin r) (Fin m) ℝ) (i : ℕ) :
    (Matrix.toEuclideanLin (Wᵀ * S)).singularValues i ≤
      (Matrix.toEuclideanLin S).singularValues i := by
  simpa only [one_mul] using
    singularValues_mul_le_left Wᵀ S (designMatrix_transpose_norm_apply_le hW) i

private lemma norm_apply_posSemidef_le_of_le_smul_one {r : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hB_le : B ≤ c • (1 : Matrix r r ℝ)) (x : EuclideanSpace ℝ r) :
    ‖Matrix.toEuclideanLin B x‖ ≤ c * ‖x‖ := by
  let S := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hquad : ∀ z : EuclideanSpace ℝ r,
      ‖Matrix.toEuclideanLin S z‖ ^ 2 ≤ c * ‖z‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hpsd : (c • (1 : Matrix r r ℝ) - B).PosSemidef := Matrix.le_iff.mp hB_le
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have hq := hpsd.2 z.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    have hB_eq : z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) =
        ∑ i : r, ‖(Matrix.toEuclideanLin S z).ofLp i‖ ^ 2 := by
      rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hS_symm]
      simp [dotProduct, Real.norm_eq_abs, sq, Matrix.toEuclideanLin]
    have hz_eq : z.ofLp ⬝ᵥ z.ofLp = ∑ i : r, ‖z.ofLp i‖ ^ 2 := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hB_eq, hz_eq] at hq
    linarith
  have hcomp : Matrix.toEuclideanLin B x =
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S x) := by
    change (Matrix.toLpLin 2 2) B x = (Matrix.toLpLin 2 2) S ((Matrix.toLpLin 2 2) S x)
    rw [← hSS, ← LinearMap.comp_apply, Matrix.toLpLin_mul_same 2 S S]
  have hsq_all : ‖Matrix.toEuclideanLin B x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    calc ‖Matrix.toEuclideanLin B x‖ ^ 2
        = ‖Matrix.toEuclideanLin S (Matrix.toEuclideanLin S x)‖ ^ 2 := by rw [hcomp]
      _ ≤ c * ‖Matrix.toEuclideanLin S x‖ ^ 2 := hquad _
      _ ≤ c * (c * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hquad x) hc
      _ = (c * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.toEuclideanLin B x), mul_nonneg hc (norm_nonneg x)]

private lemma singularValues_posSemidef_le_of_le_smul_one {r : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hB_le : B ≤ c • (1 : Matrix r r ℝ)) (i : ℕ) :
    (Matrix.toEuclideanLin B).singularValues i ≤ c :=
  LinearMap.singularValues_le_of_norm_apply_le hc
    (norm_apply_posSemidef_le_of_le_smul_one hB hc hB_le) i

private lemma sum_fin_le_sum_fin_of_nonneg {m₁ m₂ N : ℕ} (hm₁ : m₁ ≤ N) (hm₂ : m₂ ≤ N)
    (g₁ g₂ : ℕ → ℝ) (hg_le : ∀ i : Fin N, g₁ i ≤ g₂ i)
    (hg₁_nonneg : ∀ i, 0 ≤ g₁ i) (hg₂_zero : ∀ i, m₂ ≤ i → g₂ i = 0) :
    ∑ i : Fin m₁, g₁ i ≤ ∑ i : Fin m₂, g₂ i := by
  have h1 : ∑ i : Fin m₁, g₁ i ≤ ∑ i : Fin N, g₁ i := by
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm₁) fun i _ _ ↦ hg₁_nonneg i
  have h2 : ∑ i : Fin N, g₁ i ≤ ∑ i : Fin N, g₂ i :=
    Finset.sum_le_sum fun i _ ↦ hg_le i
  have h3 : ∑ i : Fin N, g₂ i = ∑ i : Fin m₂, g₂ i := by
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_subset (Finset.range_mono hm₂) fun i _ hni ↦
      hg₂_zero i (not_lt.mp (Finset.mem_range.not.mp hni))).symm
  linarith

private lemma log_one_add_differentiableOn :
    DifferentiableOn ℝ (fun x : ℝ ↦ Real.log (1 + x)) (Set.Ici 0) := fun x hx ↦ by
  have hpos : (1 : ℝ) + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
  exact ((Real.differentiableAt_log hpos).comp x
    ((differentiableAt_const 1).add differentiableAt_id)).differentiableWithinAt

private lemma log_one_add_monotoneOn_mul_deriv :
    MonotoneOn (fun x : ℝ ↦ x * deriv (fun t : ℝ ↦ Real.log (1 + t)) x) (Set.Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x →
      x * deriv (fun t : ℝ ↦ Real.log (1 + t)) x = x / (1 + x) := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hlog := h1.log (by linarith : (1 : ℝ) + x ≠ 0)
    rw [hlog.deriv]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [hd x hx, hd y hy]
  rw [div_le_div_iff₀ (by linarith [hx.out]) (by linarith [hy.out])]
  nlinarith

private lemma log_det_one_add_posSemidef_eq_sum_singularValues {d : Type*}
    [Fintype d] [DecidableEq d] {M : Matrix d d ℝ} (hM : M.PosSemidef) :
    Real.log (1 + M).det =
      ∑ i : Fin (Fintype.card d),
        Real.log (1 + (Matrix.toEuclideanLin M).singularValues i) := by
  let S := CFC.sqrt M
  have hSS : S * Sᵀ = M := hM.sqrt_mul_transpose_sqrt
  conv_lhs => rw [← hSS]
  rw [Matrix.log_det_one_add_mul_transpose_eq_sum_singularValues]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [S]
  rw [hM.singularValues_cfcSqrt_sq i]

private lemma matrix_le_of_sub_posSemidef {ι : Type*}
    {A B : Matrix ι ι ℝ} (h : (A - B).PosSemidef) : B ≤ A :=
  Matrix.le_iff.mpr h

private lemma posSemidef_transpose_mul_mul_same {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  let _ := Fintype.ofFinite n
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

private lemma posSemidef_mul_mul_transpose_same {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  let _ := Fintype.ofFinite m
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

private lemma design_noise_posDef_and_inv_le {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    {Γnd ΔH : Matrix (Fin d) (Fin d) ℝ} (hΔH : ΔH.PosSemidef)
    {σMinSq : ℝ} (hσ : 0 < σMinSq)
    (hΓnd : σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γnd) :
    (W * (Γnd + ΔH) * Wᵀ).PosDef ∧
      (W * (Γnd + ΔH) * Wᵀ)⁻¹ ≤ σMinSq⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hlower_d : σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γnd + ΔH :=
    hΓnd.trans (le_add_of_nonneg_right hΔH.nonneg)
  have hconj :
      W * (σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wᵀ ≤ W * (Γnd + ΔH) * Wᵀ := by
    rw [Matrix.le_iff] at hlower_d ⊢
    have hsub :
        W * (Γnd + ΔH) * Wᵀ - W * (σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wᵀ =
          W * ((Γnd + ΔH) - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hlower_d.mul_mul_conjTranspose_same W
  have hleft_eq :
      W * (σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wᵀ =
        σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW.mul_transpose_self]
  rw [hleft_eq] at hconj
  have hσ_pd : (σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hΓη_pd : (W * (Γnd + ΔH) * Wᵀ).PosDef := by
    have hdiff : (W * (Γnd + ΔH) * Wᵀ - σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef :=
      Matrix.le_iff.mp hconj
    have heq : W * (Γnd + ΔH) * Wᵀ = σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ) +
        (W * (Γnd + ΔH) * Wᵀ - σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
      abel
    rw [heq]
    exact hσ_pd.add_posSemidef hdiff
  have hinv_le : (W * (Γnd + ΔH) * Wᵀ)⁻¹ ≤ (σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ :=
    hσ_pd.inv_le_inv hconj
  have hσ_inv :
      (σMinSq • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = σMinSq⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, inv_mul_cancel₀ hσ.ne']
  rw [hσ_inv] at hinv_le
  exact ⟨hΓη_pd, hinv_le⟩

/-! ### 4. Main Low-Rank Approximation Error Theorem (`\label{thm:low-rank-EIG}`,
`\label{eq:boundPsi}`) -/

private lemma goalEIG_lowRank_term_a_le {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    {Γη : Matrix (Fin r) (Fin r) ℝ} (hΓη_pd : Γη.PosDef)
    {σMinSq : ℝ} (hσ : 0 < σMinSq)
    (hΓηInv_le_σ : Γη⁻¹ ≤ σMinSq⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))
    {Hrho : Matrix (Fin d) (Fin d) ℝ} (hHrho : Hrho.PosSemidef)
    {k : ℕ} (hk : k ≤ d)
    {L : Matrix (Fin r) (Fin r) ℝ} (hL : Γη⁻¹ = L * Lᵀ) :
    |Real.log (1 + Lᵀ * W * Hrho * Wᵀ * L).det -
      Real.log (1 + Lᵀ * W * spectralTrunc hHrho k * Wᵀ * L).det| ≤
      ∑ i : Fin (d - k),
        Real.log (1 +
          hHrho.isHermitian.eigenvalues₀ ⟨k + i, by rw [Fintype.card_fin]; omega⟩ / σMinSq) := by
  let A1 := Lᵀ * W * Hrho * Wᵀ * L
  let B1 := Lᵀ * W * spectralTrunc hHrho k * Wᵀ * L
  let Htail := spectralTail hHrho k
  have hHtail_psd : Htail.PosSemidef := spectralTail_posSemidef hHrho k
  have hB1_psd : B1.PosSemidef := by
    have heq : B1 = (Wᵀ * L)ᵀ * spectralTrunc hHrho k * (Wᵀ * L) := by
      simp only [B1, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [heq]
    exact posSemidef_transpose_mul_mul_same (spectralTrunc_posSemidef hHrho k) (Wᵀ * L)
  have hsub_eq : A1 - B1 = (Wᵀ * L)ᵀ * Htail * (Wᵀ * L) := by
    calc A1 - B1
        = Lᵀ * W * (Hrho - spectralTrunc hHrho k) * Wᵀ * L := by
            simp only [A1, B1, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Wᵀ * L)ᵀ * Htail * (Wᵀ * L) := by
            rw [sub_spectralTrunc hHrho k]
            simp only [Htail, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hB1_le_A1 : B1 ≤ A1 := by
    refine matrix_le_of_sub_posSemidef ?_
    rw [hsub_eq]
    exact posSemidef_transpose_mul_mul_same hHtail_psd (Wᵀ * L)
  have habs_le : |Real.log (1 + A1).det - Real.log (1 + B1).det| ≤
      Real.log (1 + (Wᵀ * L)ᵀ * Htail * (Wᵀ * L)).det := by
    simpa only [hsub_eq] using hB1_psd.abs_log_det_one_add_sub_le hB1_le_A1
  let Sperp := CFC.sqrt Htail
  have hSperp_sq : Sperp * Sperpᵀ = Htail := hHtail_psd.sqrt_mul_transpose_sqrt
  have hdet_wa :
      (1 + (Wᵀ * L)ᵀ * Htail * (Wᵀ * L)).det =
        (1 + (Sperpᵀ * Wᵀ) * Γη⁻¹ * (Sperpᵀ * Wᵀ)ᵀ).det := by
    have h1 : (Wᵀ * L)ᵀ * Htail * (Wᵀ * L) = (Lᵀ * W * Sperp) * (Sperpᵀ * Wᵀ * L) := by
      rw [← hSperp_sq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Sperpᵀ * Wᵀ * L) * (Lᵀ * W * Sperp) =
        (Sperpᵀ * Wᵀ) * Γη⁻¹ * (Sperpᵀ * Wᵀ)ᵀ := by
      calc (Sperpᵀ * Wᵀ * L) * (Lᵀ * W * Sperp)
          = Sperpᵀ * Wᵀ * (L * Lᵀ) * W * Sperp := by simp only [Matrix.mul_assoc]
        _ = Sperpᵀ * Wᵀ * Γη⁻¹ * W * Sperp := by rw [← hL]
        _ = (Sperpᵀ * Wᵀ) * Γη⁻¹ * (Sperpᵀ * Wᵀ)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hrearr := Matrix.log_det_one_add_mul_transpose_le_min (Sperpᵀ * Wᵀ) hΓη_pd.inv.posSemidef
  let g₁ : ℕ → ℝ := fun i ↦
    Real.log (1 + (Matrix.toEuclideanLin ((Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ))).singularValues i *
      (Matrix.toEuclideanLin Γη⁻¹).singularValues i)
  let g₂ : ℕ → ℝ := fun i ↦
    Real.log (1 + (Matrix.toEuclideanLin Htail).singularValues i * σMinSq⁻¹)
  have hg_pt : ∀ i : Fin d, g₁ i ≤ g₂ i := by
    intro i
    dsimp [g₁, g₂]
    have hgram :
        (Matrix.toEuclideanLin ((Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ))).singularValues i ≤
          (Matrix.toEuclideanLin Htail).singularValues i := by
      have ht : (Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ) = (W * Sperp)ᵀᵀ * (W * Sperp)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [ht, Matrix.singularValues_toEuclideanLin_transpose_mul_self,
        Matrix.singularValues_toEuclideanLin_transpose]
      have hws : (Matrix.toEuclideanLin (W * Sperp)).singularValues i ≤
          (Matrix.toEuclideanLin Sperp).singularValues i :=
        singularValues_design_mul_le hW Sperp i
      have hsq_le : (Matrix.toEuclideanLin (W * Sperp)).singularValues i ^ 2 ≤
          (Matrix.toEuclideanLin Sperp).singularValues i ^ 2 :=
        pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) hws 2
      dsimp [Sperp] at hsq_le
      rwa [hHtail_psd.singularValues_cfcSqrt_sq i] at hsq_le
    have hinv_sv : (Matrix.toEuclideanLin Γη⁻¹).singularValues i ≤ σMinSq⁻¹ :=
      singularValues_posSemidef_le_of_le_smul_one hΓη_pd.inv.posSemidef
        (inv_nonneg.mpr hσ.le) hΓηInv_le_σ i
    have hprod_le :
        (Matrix.toEuclideanLin ((Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ))).singularValues i *
          (Matrix.toEuclideanLin Γη⁻¹).singularValues i ≤
        (Matrix.toEuclideanLin Htail).singularValues i * σMinSq⁻¹ :=
      mul_le_mul hgram hinv_sv (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_nonneg _ _)
    refine Real.log_le_log ?_ (by linarith)
    have hnn1 := LinearMap.singularValues_nonneg
      (Matrix.toEuclideanLin ((Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ))) i
    have hnn2 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Γη⁻¹) i
    positivity
  have hg₁_nonneg : ∀ i, 0 ≤ g₁ i := fun i ↦ by
    dsimp [g₁]
    apply Real.log_nonneg
    have hnn1 := LinearMap.singularValues_nonneg
      (Matrix.toEuclideanLin ((Sperpᵀ * Wᵀ)ᵀ * (Sperpᵀ * Wᵀ))) i
    have hnn2 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Γη⁻¹) i
    linarith [mul_nonneg hnn1 hnn2]
  have hg₂_zero : ∀ i, d - k ≤ i → g₂ i = 0 := by
    intro i hi
    dsimp [g₂, Htail]
    rcases lt_or_ge i d with hid | hid
    · have hsv := spectralTail_singularValues (d := Fin d) (k := k) hHrho
        (by rw [Fintype.card_fin]; exact hk) ⟨i, by simpa using hid⟩
      rw [hsv]
      split_ifs with h
      · simp only [Fintype.card_fin] at h; omega
      · rw [zero_mul, add_zero, Real.log_one]
    · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ i := by
        simpa [finrank_euclideanSpace] using hid
      rw [LinearMap.singularValues_of_finrank_le _ hfr, zero_mul, add_zero, Real.log_one]
  have hsum_le :
      ∑ i : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin r))), g₁ i ≤
        ∑ i : Fin (d - k), g₂ i := by
    refine sum_fin_le_sum_fin_of_nonneg (N := Fintype.card (Fin d)) (min_le_left _ _)
      (by rw [Fintype.card_fin]; exact Nat.sub_le _ _) g₁ g₂ ?_ hg₁_nonneg hg₂_zero
    intro j
    exact hg_pt (Fin.cast (Fintype.card_fin d) j)
  have hsum_eq :
      ∑ i : Fin (d - k), g₂ i =
        ∑ i : Fin (d - k),
          Real.log (1 +
            hHrho.isHermitian.eigenvalues₀ ⟨k + i, by rw [Fintype.card_fin]; omega⟩ / σMinSq) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid : (i : ℕ) < d := lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hsv := spectralTail_singularValues (d := Fin d) (k := k) hHrho
      (by rw [Fintype.card_fin]; exact hk) ⟨i, by simpa using hid⟩
    dsimp [g₂, Htail]
    rw [hsv]
    split_ifs with h
    · rw [div_eq_mul_inv]
    · simp only [Fintype.card_fin] at h; omega
  calc |Real.log (1 + A1).det - Real.log (1 + B1).det|
      ≤ Real.log (1 + (Wᵀ * L)ᵀ * Htail * (Wᵀ * L)).det := habs_le
    _ = Real.log (1 + (Sperpᵀ * Wᵀ) * Γη⁻¹ * (Sperpᵀ * Wᵀ)ᵀ).det := by rw [hdet_wa]
    _ ≤ ∑ i : Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin r))), g₁ i := hrearr
    _ ≤ ∑ i : Fin (d - k), g₂ i := hsum_le
    _ = ∑ i : Fin (d - k),
          Real.log (1 +
            hHrho.isHermitian.eigenvalues₀ ⟨k + i, by rw [Fintype.card_fin]; omega⟩ / σMinSq) :=
        hsum_eq

private lemma goalEIG_lowRank_term_b_le {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    {Γη ΓηHat : Matrix (Fin r) (Fin r) ℝ}
    (hΓη_pd : Γη.PosDef) (hΓηHat_pd : ΓηHat.PosDef)
    {σMinSq : ℝ} (hσ : 0 < σMinSq)
    (hΓηInv_le_σ : Γη⁻¹ ≤ σMinSq⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hΓηHatInv_le_σ : ΓηHat⁻¹ ≤ σMinSq⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hΓηInv_le_Hat : Γη⁻¹ ≤ ΓηHat⁻¹)
    {Hrho ΔH : Matrix (Fin d) (Fin d) ℝ}
    (hHrho : Hrho.PosSemidef) (hΔH : ΔH.PosSemidef)
    {k l : ℕ} (hl : l ≤ d)
    (hdiff_Γ : Γη - ΓηHat = W * spectralTail hΔH l * Wᵀ)
    {L Lhat : Matrix (Fin r) (Fin r) ℝ}
    (hL : Γη⁻¹ = L * Lᵀ) (hLhat : ΓηHat⁻¹ = Lhat * Lhatᵀ) :
    let ζ₁ : ℝ :=
      if h0 : 0 < d then hHrho.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact h0⟩
      else 0
    |Real.log (1 + Lᵀ * W * spectralTrunc hHrho k * Wᵀ * L).det -
      Real.log (1 + Lhatᵀ * W * spectralTrunc hHrho k * Wᵀ * Lhat).det| ≤
      ∑ i : Fin (min (d - l) k),
        Real.log (1 +
          hΔH.isHermitian.eigenvalues₀ ⟨l + i, by rw [Fintype.card_fin]; omega⟩ *
            ζ₁ / σMinSq ^ 2) := by
  intro ζ₁
  let HrhoHat := spectralTrunc hHrho k
  let Sk := CFC.sqrt HrhoHat
  have hHrhoHat_psd : HrhoHat.PosSemidef := spectralTrunc_posSemidef hHrho k
  have hSk_psd : Sk.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg HrhoHat)
  have hSk_sq : Sk * Skᵀ = HrhoHat := hHrhoHat_psd.sqrt_mul_transpose_sqrt
  have hwa_exact :
      (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det =
        (1 + (Skᵀ * Wᵀ) * Γη⁻¹ * (W * Sk)).det := by
    have h1 : Lᵀ * W * HrhoHat * Wᵀ * L = (Lᵀ * W * Sk) * (Skᵀ * Wᵀ * L) := by
      rw [← hSk_sq]
      simp only [Matrix.mul_assoc]
    have h2 : (Skᵀ * Wᵀ * L) * (Lᵀ * W * Sk) = (Skᵀ * Wᵀ) * Γη⁻¹ * (W * Sk) := by
      calc (Skᵀ * Wᵀ * L) * (Lᵀ * W * Sk)
          = Skᵀ * Wᵀ * (L * Lᵀ) * W * Sk := by simp only [Matrix.mul_assoc]
        _ = (Skᵀ * Wᵀ) * Γη⁻¹ * (W * Sk) := by rw [← hL]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hwa_approx :
      (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det =
        (1 + (Skᵀ * Wᵀ) * ΓηHat⁻¹ * (W * Sk)).det := by
    have h1 : Lhatᵀ * W * HrhoHat * Wᵀ * Lhat = (Lhatᵀ * W * Sk) * (Skᵀ * Wᵀ * Lhat) := by
      rw [← hSk_sq]
      simp only [Matrix.mul_assoc]
    have h2 : (Skᵀ * Wᵀ * Lhat) * (Lhatᵀ * W * Sk) = (Skᵀ * Wᵀ) * ΓηHat⁻¹ * (W * Sk) := by
      calc (Skᵀ * Wᵀ * Lhat) * (Lhatᵀ * W * Sk)
          = Skᵀ * Wᵀ * (Lhat * Lhatᵀ) * W * Sk := by simp only [Matrix.mul_assoc]
        _ = (Skᵀ * Wᵀ) * ΓηHat⁻¹ * (W * Sk) := by rw [← hLhat]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  let B2 := (Skᵀ * Wᵀ) * Γη⁻¹ * (W * Sk)
  let A2 := (Skᵀ * Wᵀ) * ΓηHat⁻¹ * (W * Sk)
  have hB2_psd : B2.PosSemidef := by
    have heq : B2 = (W * Sk)ᵀ * Γη⁻¹ * (W * Sk) := by
      simp only [B2, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq]
    exact posSemidef_transpose_mul_mul_same hΓη_pd.inv.posSemidef (W * Sk)
  have hB2_le_A2 : B2 ≤ A2 := by
    refine matrix_le_of_sub_posSemidef ?_
    have hsub : A2 - B2 = (W * Sk)ᵀ * (ΓηHat⁻¹ - Γη⁻¹) * (W * Sk) := by
      simp only [A2, B2, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsub]
    exact posSemidef_transpose_mul_mul_same (Matrix.le_iff.mp hΓηInv_le_Hat) (W * Sk)
  have habs_b :
      |Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det -
        Real.log (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det| ≤
        Real.log (1 + (A2 - B2)).det := by
    rw [hwa_exact, hwa_approx, abs_sub_comm]
    exact hB2_psd.abs_log_det_one_add_sub_le hB2_le_A2
  let ΔHtail := spectralTail hΔH l
  have hΔHtail_psd : ΔHtail.PosSemidef := spectralTail_posSemidef hΔH l
  have hresolvent : ΓηHat⁻¹ - Γη⁻¹ = ΓηHat⁻¹ * (W * ΔHtail * Wᵀ) * Γη⁻¹ := by
    let _ : Invertible ΓηHat := hΓηHat_pd.isUnit.invertible
    let _ : Invertible Γη := hΓη_pd.isUnit.invertible
    calc ΓηHat⁻¹ - Γη⁻¹
        = ΓηHat⁻¹ * (Γη * Γη⁻¹) - (ΓηHat⁻¹ * ΓηHat) * Γη⁻¹ := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
              Matrix.mul_one, Matrix.one_mul]
      _ = ΓηHat⁻¹ * (Γη - ΓηHat) * Γη⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = ΓηHat⁻¹ * (W * ΔHtail * Wᵀ) * Γη⁻¹ := by rw [hdiff_Γ]
  let Tperp := CFC.sqrt ΔHtail
  have hTperp_psd : Tperp.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg ΔHtail)
  have hTperp_sq : Tperp * Tperpᵀ = ΔHtail := hΔHtail_psd.sqrt_mul_transpose_sqrt
  let X : Matrix (Fin d) (Fin d) ℝ := Tperpᵀ * Wᵀ * ΓηHat⁻¹ * W * Sk
  let Y : Matrix (Fin d) (Fin d) ℝ := Tperpᵀ * Wᵀ * Γη⁻¹ * W * Sk
  have hΓηHatInv_symm : (ΓηHat⁻¹)ᵀ = ΓηHat⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓηHat_pd.inv.isHermitian.eq
  have hAB_fac : A2 - B2 = Xᵀ * Y := by
    have hsub : A2 - B2 = (W * Sk)ᵀ * (ΓηHat⁻¹ - Γη⁻¹) * (W * Sk) := by
      simp only [A2, B2, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsub, hresolvent, ← hTperp_sq]
    simp only [X, Y, hΓηHatInv_symm, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hAB_psd : (A2 - B2).PosSemidef := Matrix.le_iff.mp hB2_le_A2
  have hlog_eq :
      Real.log (1 + (A2 - B2)).det =
        ∑ i : Fin d,
          Real.log (1 + (Matrix.toEuclideanLin (Yᵀ * Xᵀᵀ)).singularValues i) := by
    have h1 := log_det_one_add_posSemidef_eq_sum_singularValues hAB_psd
    rw [hAB_fac, ← Matrix.transpose_transpose Y, ← Matrix.transpose_mul,
      Matrix.singularValues_toEuclideanLin_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose] at h1
    let g₀ : ℕ → ℝ := fun i ↦ Real.log (1 + (Matrix.toEuclideanLin (Yᵀ * Xᵀᵀ)).singularValues i)
    change Real.log (1 + Xᵀ * Y).det = ∑ i : Fin (Fintype.card (Fin d)), g₀ i at h1
    change Real.log (1 + (A2 - B2)).det = ∑ i : Fin d, g₀ i
    rw [hAB_fac, h1, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, Fintype.card_fin]
  have hrearr_b := Matrix.sum_map_singularValues_mul_transpose_le Yᵀ Xᵀ d
    (f := fun x : ℝ ↦ Real.log (1 + x))
    log_one_add_differentiableOn.continuousOn
    (log_one_add_differentiableOn.mono Set.Ioi_subset_Ici_self)
    log_one_add_monotoneOn_mul_deriv
  have hζ₁_nonneg : 0 ≤ ζ₁ := by
    dsimp [ζ₁]
    split_ifs with h0
    · exact hHrho.eigenvalues₀_nonneg _
    · exact le_rfl
  have hSk_symm : Skᵀ = Sk := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSk_psd.isHermitian.eq
  have hSk_norm : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin Skᵀ y‖ ≤ Real.sqrt ζ₁ * ‖y‖ := by
    intro y
    rw [hSk_symm]
    have hsq : ‖Matrix.toEuclideanLin Sk y‖ ^ 2 ≤ (Real.sqrt ζ₁ * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot : y.ofLp ⬝ᵥ (HrhoHat *ᵥ y.ofLp) =
          ∑ i : Fin d, ‖(Matrix.toEuclideanLin Sk y).ofLp i‖ ^ 2 := by
        rw [← hSk_sq, hSk_symm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp [dotProduct, Real.norm_eq_abs, sq, Matrix.toEuclideanLin,
          ← Matrix.mulVec_transpose, hSk_symm]
      have hrayleigh : y.ofLp ⬝ᵥ (HrhoHat *ᵥ y.ofLp) ≤ ζ₁ * ‖y‖ ^ 2 := by
        let e := eigenBasisOfPosSemidef hHrho
        have happly : ∀ i : Fin (Fintype.card (Fin d)),
            Matrix.toEuclideanLin HrhoHat (e i) =
              (if (i : ℕ) < k then hHrho.isHermitian.eigenvalues₀ i else 0) • e i :=
          fun i ↦ diagInEigenBasis_apply hHrho _ i
        have hdot' : y.ofLp ⬝ᵥ (HrhoHat *ᵥ y.ofLp) =
            inner ℝ y (Matrix.toEuclideanLin HrhoHat y) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
        rw [hdot', ← e.sum_repr y]
        simp only [map_sum, map_smul, happly, sum_inner,
          inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, e.inner_eq_ite,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hterm_le : ∀ i : Fin (Fintype.card (Fin d)),
            (e.repr y).ofLp i * ((if (i : ℕ) < k then hHrho.isHermitian.eigenvalues₀ i else 0) *
              (e.repr y).ofLp i) ≤ ζ₁ * ((e.repr y).ofLp i ^ 2) := by
          intro i
          have hsq_i : (e.repr y).ofLp i * ((if (i : ℕ) < k then
                hHrho.isHermitian.eigenvalues₀ i else 0) * (e.repr y).ofLp i) =
              (if (i : ℕ) < k then hHrho.isHermitian.eigenvalues₀ i else 0) *
                ((e.repr y).ofLp i ^ 2) := by ring
          rw [hsq_i]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          split_ifs with hik
          · have h0 : 0 < d := lt_of_le_of_lt (Nat.zero_le i) (by simpa using i.isLt)
            dsimp [ζ₁]
            rw [dite_eq_left h0]
            exact hHrho.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i))
          · exact hζ₁_nonneg
        refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans ?_
        rw [← Finset.mul_sum]
        rw [e.sum_repr y, ← e.repr.norm_map y, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      rw [← hdot]
      calc y.ofLp ⬝ᵥ (HrhoHat *ᵥ y.ofLp)
          ≤ ζ₁ * ‖y‖ ^ 2 := hrayleigh
        _ = (Real.sqrt ζ₁ * ‖y‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hζ₁_nonneg]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Sk y),
      mul_nonneg (Real.sqrt_nonneg ζ₁) (norm_nonneg y)]
  have hΓηHatInv_norm : ∀ y : EuclideanSpace ℝ (Fin r),
      ‖Matrix.toEuclideanLin (ΓηHat⁻¹)ᵀ y‖ ≤ σMinSq⁻¹ * ‖y‖ := by
    intro y
    rw [hΓηHatInv_symm]
    exact norm_apply_posSemidef_le_of_le_smul_one hΓηHat_pd.inv.posSemidef
      (inv_nonneg.mpr hσ.le) hΓηHatInv_le_σ y
  have hΓηInv_symm : (Γη⁻¹)ᵀ = Γη⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓη_pd.inv.isHermitian.eq
  have hΓηInv_norm : ∀ y : EuclideanSpace ℝ (Fin r),
      ‖Matrix.toEuclideanLin (Γη⁻¹)ᵀ y‖ ≤ σMinSq⁻¹ * ‖y‖ := by
    intro y
    rw [hΓηInv_symm]
    exact norm_apply_posSemidef_le_of_le_smul_one hΓη_pd.inv.posSemidef
      (inv_nonneg.mpr hσ.le) hΓηInv_le_σ y
  have hW_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin Wᵀᵀ x‖ ≤ 1 * ‖x‖ := by
    rw [Matrix.transpose_transpose]
    exact designMatrix_norm_apply_le hW
  have hX_sv_le : ∀ i : ℕ,
      (Matrix.toEuclideanLin X).singularValues i ≤
        Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i := by
    intro i
    have h1 := singularValues_mul_le_right (Tperpᵀ * Wᵀ * ΓηHat⁻¹ * W) Sk hSk_norm i
    have h2 := singularValues_mul_le_right (Tperpᵀ * Wᵀ * ΓηHat⁻¹) W
      (designMatrix_transpose_norm_apply_le hW) i
    have h3 := singularValues_mul_le_right (Tperpᵀ * Wᵀ) ΓηHat⁻¹ hΓηHatInv_norm i
    have h4 := singularValues_mul_le_right Tperpᵀ Wᵀ hW_norm i
    rw [Matrix.singularValues_toEuclideanLin_transpose] at h4
    have hc1 : 0 ≤ Real.sqrt ζ₁ := Real.sqrt_nonneg ζ₁
    have hc2 : 0 ≤ σMinSq⁻¹ := inv_nonneg.mpr hσ.le
    calc (Matrix.toEuclideanLin X).singularValues i
        ≤ Real.sqrt ζ₁ * (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ * ΓηHat⁻¹ * W)).singularValues i := h1
      _ ≤ Real.sqrt ζ₁ * (1 * (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ * ΓηHat⁻¹)).singularValues i) :=
            mul_le_mul_of_nonneg_left h2 hc1
      _ ≤ Real.sqrt ζ₁ * (1 * (σMinSq⁻¹ *
            (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ)).singularValues i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 zero_le_one) hc1
      _ ≤ Real.sqrt ζ₁ * (1 * (σMinSq⁻¹ *
            (1 * (Matrix.toEuclideanLin Tperp).singularValues i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hc2) zero_le_one) hc1
      _ = Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i := by ring
  have hY_sv_le : ∀ i : ℕ,
      (Matrix.toEuclideanLin Y).singularValues i ≤
        Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i := by
    intro i
    have h1 := singularValues_mul_le_right (Tperpᵀ * Wᵀ * Γη⁻¹ * W) Sk hSk_norm i
    have h2 := singularValues_mul_le_right (Tperpᵀ * Wᵀ * Γη⁻¹) W
      (designMatrix_transpose_norm_apply_le hW) i
    have h3 := singularValues_mul_le_right (Tperpᵀ * Wᵀ) Γη⁻¹ hΓηInv_norm i
    have h4 := singularValues_mul_le_right Tperpᵀ Wᵀ hW_norm i
    rw [Matrix.singularValues_toEuclideanLin_transpose] at h4
    have hc1 : 0 ≤ Real.sqrt ζ₁ := Real.sqrt_nonneg ζ₁
    have hc2 : 0 ≤ σMinSq⁻¹ := inv_nonneg.mpr hσ.le
    calc (Matrix.toEuclideanLin Y).singularValues i
        ≤ Real.sqrt ζ₁ * (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ * Γη⁻¹ * W)).singularValues i := h1
      _ ≤ Real.sqrt ζ₁ * (1 * (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ * Γη⁻¹)).singularValues i) :=
            mul_le_mul_of_nonneg_left h2 hc1
      _ ≤ Real.sqrt ζ₁ * (1 * (σMinSq⁻¹ *
            (Matrix.toEuclideanLin (Tperpᵀ * Wᵀ)).singularValues i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 zero_le_one) hc1
      _ ≤ Real.sqrt ζ₁ * (1 * (σMinSq⁻¹ *
            (1 * (Matrix.toEuclideanLin Tperp).singularValues i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hc2) zero_le_one) hc1
      _ = Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i := by ring
  have hX_zero_of_k_le : ∀ i, k ≤ i → (Matrix.toEuclideanLin X).singularValues i = 0 := by
    intro i hik
    have hSk0 : (Matrix.toEuclideanLin Sk).singularValues i = 0 := by
      have hsq0 : (Matrix.toEuclideanLin Sk).singularValues i ^ 2 = 0 := by
        dsimp [Sk]
        rw [hHrhoHat_psd.singularValues_cfcSqrt_sq i]
        rcases lt_or_ge i d with hid | hid
        · have hsv := spectralTrunc_singularValues (d := Fin d) hHrho k
            ⟨i, by simpa using hid⟩
          dsimp [HrhoHat]
          rw [hsv, ite_eq_right (not_lt.mpr hik)]
        · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ i := by
            simpa [finrank_euclideanSpace] using hid
          exact LinearMap.singularValues_of_finrank_le _ hfr
      exact sq_eq_zero_iff.mp hsq0
    have hTperp_norm : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖Matrix.toEuclideanLin Tperpᵀ z‖ ≤
          (Matrix.toEuclideanLin Tperp).singularValues 0 * ‖z‖ := by
      intro z
      have hTperp_symm : Tperpᵀ = Tperp := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hTperp_psd.isHermitian.eq
      rw [hTperp_symm]
      have ht0_nonneg : 0 ≤ (Matrix.toEuclideanLin Tperp).singularValues 0 :=
        LinearMap.singularValues_nonneg _ 0
      have hsq : ‖Matrix.toEuclideanLin Tperp z‖ ^ 2 ≤
          ((Matrix.toEuclideanLin Tperp).singularValues 0 * ‖z‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : z.ofLp ⬝ᵥ (ΔHtail *ᵥ z.ofLp) =
            ∑ j : Fin d, ‖(Matrix.toEuclideanLin Tperp z).ofLp j‖ ^ 2 := by
          rw [← hTperp_sq, hTperp_symm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          simp [dotProduct, Real.norm_eq_abs, sq, Matrix.toEuclideanLin,
            ← Matrix.mulVec_transpose, hTperp_symm]
        have hrayleigh : z.ofLp ⬝ᵥ (ΔHtail *ᵥ z.ofLp) ≤
            (Matrix.toEuclideanLin Tperp).singularValues 0 ^ 2 * ‖z‖ ^ 2 := by
          dsimp [Tperp]
          rw [hΔHtail_psd.singularValues_cfcSqrt_sq 0]
          rcases Nat.eq_zero_or_pos d with hd0 | hdpos
          · subst hd0
            simp only [Matrix.mulVec_empty, Matrix.zero_empty, Matrix.dotProduct_of_isEmpty]
            exact mul_nonneg (LinearMap.singularValues_nonneg _ 0) (sq_nonneg _)
          · let e := eigenBasisOfPosSemidef hΔH
            have happly : ∀ j : Fin (Fintype.card (Fin d)),
                Matrix.toEuclideanLin ΔHtail (e j) =
                  (if l ≤ (j : ℕ) then hΔH.isHermitian.eigenvalues₀ j else 0) • e j :=
              fun j ↦ diagInEigenBasis_apply hΔH _ j
            have hdot' : z.ofLp ⬝ᵥ (ΔHtail *ᵥ z.ofLp) =
                inner ℝ z (Matrix.toEuclideanLin ΔHtail z) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
            rw [hdot', ← e.sum_repr z]
            simp only [map_sum, map_smul, happly, sum_inner,
              inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, e.inner_eq_ite,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hsv0 := spectralTail_singularValues (d := Fin d) (k := l) hΔH
              (by rw [Fintype.card_fin]; exact hl) ⟨0, by simpa using hdpos⟩
            have hterm_le : ∀ j : Fin (Fintype.card (Fin d)),
                (e.repr z).ofLp j * ((if l ≤ (j : ℕ) then hΔH.isHermitian.eigenvalues₀ j else 0) *
                  (e.repr z).ofLp j) ≤
                  (Matrix.toEuclideanLin ΔHtail).singularValues 0 * ((e.repr z).ofLp j ^ 2) := by
              intro j
              have hsq_j : (e.repr z).ofLp j * ((if l ≤ (j : ℕ) then
                    hΔH.isHermitian.eigenvalues₀ j else 0) * (e.repr z).ofLp j) =
                  (if l ≤ (j : ℕ) then hΔH.isHermitian.eigenvalues₀ j else 0) *
                    ((e.repr z).ofLp j ^ 2) := by ring
              rw [hsq_j]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              split_ifs with hlj
              · dsimp [ΔHtail]
                rw [hsv0]
                split_ifs with h0lt
                · exact hΔH.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hlj)
                · change ¬ (0 : ℕ) < Fintype.card (Fin d) - l at h0lt
                  have hcard := Fintype.card_fin d; omega
              · exact LinearMap.singularValues_nonneg _ 0
            refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
            rw [← Finset.mul_sum]
            rw [e.sum_repr z, ← e.repr.norm_map z, EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs]
        rw [← hdot]
        calc z.ofLp ⬝ᵥ (ΔHtail *ᵥ z.ofLp)
            ≤ (Matrix.toEuclideanLin Tperp).singularValues 0 ^ 2 * ‖z‖ ^ 2 := hrayleigh
          _ = ((Matrix.toEuclideanLin Tperp).singularValues 0 * ‖z‖) ^ 2 := by ring
      nlinarith [norm_nonneg (Matrix.toEuclideanLin Tperp z),
        mul_nonneg ht0_nonneg (norm_nonneg z)]
    have hassoc : X = Tperpᵀ * (Wᵀ * (ΓηHat⁻¹ * (W * Sk))) := by
      simp only [X, Matrix.mul_assoc]
    have h1 := singularValues_mul_le_left Tperpᵀ (Wᵀ * (ΓηHat⁻¹ * (W * Sk))) hTperp_norm i
    have h2 := singularValues_mul_le_left Wᵀ (ΓηHat⁻¹ * (W * Sk))
      (designMatrix_transpose_norm_apply_le hW) i
    have h3 := singularValues_mul_le_left ΓηHat⁻¹ (W * Sk)
      (norm_apply_posSemidef_le_of_le_smul_one hΓηHat_pd.inv.posSemidef
        (inv_nonneg.mpr hσ.le) hΓηHatInv_le_σ) i
    have h4 := singularValues_mul_le_left W Sk (designMatrix_norm_apply_le hW) i
    rw [hSk0, mul_zero] at h4
    have h4' : (Matrix.toEuclideanLin (W * Sk)).singularValues i = 0 :=
      le_antisymm h4 (LinearMap.singularValues_nonneg _ i)
    rw [h4', mul_zero] at h3
    have h3' : (Matrix.toEuclideanLin (ΓηHat⁻¹ * (W * Sk))).singularValues i = 0 :=
      le_antisymm h3 (LinearMap.singularValues_nonneg _ i)
    rw [h3', mul_zero] at h2
    have h2' : (Matrix.toEuclideanLin (Wᵀ * (ΓηHat⁻¹ * (W * Sk)))).singularValues i = 0 :=
      le_antisymm h2 (LinearMap.singularValues_nonneg _ i)
    rw [h2', mul_zero] at h1
    rw [hassoc]
    exact le_antisymm h1 (LinearMap.singularValues_nonneg _ i)
  let f₁ : ℕ → ℝ := fun i ↦
    Real.log (1 + (Matrix.toEuclideanLin Yᵀ).singularValues i *
      (Matrix.toEuclideanLin Xᵀ).singularValues i)
  let f₂ : ℕ → ℝ := fun i ↦
    Real.log (1 + (Matrix.toEuclideanLin ΔHtail).singularValues i * (ζ₁ / σMinSq ^ 2))
  have hf_pt : ∀ i : Fin d, f₁ i ≤ f₂ i := by
    intro i
    dsimp [f₁, f₂]
    rw [Matrix.singularValues_toEuclideanLin_transpose Y,
      Matrix.singularValues_toEuclideanLin_transpose X]
    have hprod_le :
        (Matrix.toEuclideanLin Y).singularValues i *
          (Matrix.toEuclideanLin X).singularValues i ≤
        (Matrix.toEuclideanLin ΔHtail).singularValues i * (ζ₁ / σMinSq ^ 2) := by
      have hxy_mul :
          (Matrix.toEuclideanLin Y).singularValues i *
            (Matrix.toEuclideanLin X).singularValues i ≤
          (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i) *
            (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i) :=
        mul_le_mul (hY_sv_le i) (hX_sv_le i)
          (LinearMap.singularValues_nonneg _ i)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hσ.le))
            (LinearMap.singularValues_nonneg _ i))
      have hsq_id :
          (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i) *
            (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i) =
          (Matrix.toEuclideanLin ΔHtail).singularValues i * (ζ₁ / σMinSq ^ 2) := by
        have hT2 : (Matrix.toEuclideanLin Tperp).singularValues i ^ 2 =
            (Matrix.toEuclideanLin ΔHtail).singularValues i := by
          dsimp [Tperp]
          exact hΔHtail_psd.singularValues_cfcSqrt_sq i
        calc (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i) *
              (Real.sqrt ζ₁ * σMinSq⁻¹ * (Matrix.toEuclideanLin Tperp).singularValues i)
            = ((Matrix.toEuclideanLin Tperp).singularValues i ^ 2) *
                ((Real.sqrt ζ₁) ^ 2 * (σMinSq⁻¹) ^ 2) := by ring
          _ = (Matrix.toEuclideanLin ΔHtail).singularValues i * (ζ₁ / σMinSq ^ 2) := by
                rw [hT2, Real.sq_sqrt hζ₁_nonneg, inv_pow, div_eq_mul_inv]
      exact hxy_mul.trans_eq hsq_id
    refine Real.log_le_log ?_ (by linarith)
    have hnn1 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Y) i
    have hnn2 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin X) i
    positivity
  have hf₁_nonneg : ∀ i, 0 ≤ f₁ i := fun i ↦ by
    dsimp [f₁]
    apply Real.log_nonneg
    have hnn1 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Yᵀ) i
    have hnn2 := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Xᵀ) i
    linarith [mul_nonneg hnn1 hnn2]
  let m₃ := min (d - l) k
  have hm₃_d : m₃ ≤ d := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hf₁_zero : ∀ i, m₃ ≤ i → f₁ i = 0 := by
    intro i hi
    dsimp [f₁]
    rw [Matrix.singularValues_toEuclideanLin_transpose Y,
      Matrix.singularValues_toEuclideanLin_transpose X]
    rcases le_or_gt (d - l) i with hli | hli
    · have hY0 : (Matrix.toEuclideanLin Y).singularValues i = 0 := by
        have hT0 : (Matrix.toEuclideanLin Tperp).singularValues i = 0 := by
          have hsq0 : (Matrix.toEuclideanLin Tperp).singularValues i ^ 2 = 0 := by
            dsimp [Tperp]
            rw [hΔHtail_psd.singularValues_cfcSqrt_sq i]
            rcases lt_or_ge i d with hid | hid
            · have hsv := spectralTail_singularValues (d := Fin d) (k := l) hΔH
                (by rw [Fintype.card_fin]; exact hl) ⟨i, by simpa using hid⟩
              rw [hsv]
              split_ifs with h
              · simp only [Fintype.card_fin] at h; omega
              · rfl
            · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ i := by
                simpa [finrank_euclideanSpace] using hid
              exact LinearMap.singularValues_of_finrank_le _ hfr
          exact sq_eq_zero_iff.mp hsq0
        have hy := hY_sv_le i
        rw [hT0, mul_zero] at hy
        exact le_antisymm hy (LinearMap.singularValues_nonneg _ i)
      rw [hY0, zero_mul, add_zero, Real.log_one]
    · have hki : k ≤ i := by omega
      rw [hX_zero_of_k_le i hki, mul_zero, add_zero, Real.log_one]
  have hsum_b1 :
      ∑ i : Fin d, f₁ i = ∑ i : Fin m₃, f₁ i := by
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_subset (Finset.range_mono hm₃_d) fun i _ hni ↦
      hf₁_zero i (not_lt.mp (Finset.mem_range.not.mp hni))).symm
  have hsum_b2 :
      ∑ i : Fin m₃, f₁ i ≤ ∑ i : Fin m₃, f₂ i :=
    Finset.sum_le_sum fun i _ ↦ hf_pt ⟨i, lt_of_lt_of_le i.isLt hm₃_d⟩
  have hsum_b_eq :
      ∑ i : Fin m₃, f₂ i =
        ∑ i : Fin (min (d - l) k),
          Real.log (1 +
            hΔH.isHermitian.eigenvalues₀ ⟨l + i, by rw [Fintype.card_fin]; omega⟩ *
              ζ₁ / σMinSq ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid : (i : ℕ) < d := lt_of_lt_of_le i.isLt hm₃_d
    have hli : (i : ℕ) < d - l := lt_of_lt_of_le i.isLt (min_le_left _ _)
    have hsv := spectralTail_singularValues (d := Fin d) (k := l) hΔH
      (by rw [Fintype.card_fin]; exact hl) ⟨i, by simpa using hid⟩
    dsimp [f₂, ΔHtail]
    rw [hsv]
    split_ifs with h
    · rw [mul_div_assoc]
    · simp only [Fintype.card_fin] at h; omega
  calc |Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det -
        Real.log (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det|
      ≤ Real.log (1 + (A2 - B2)).det := habs_b
    _ = ∑ i : Fin d,
          Real.log (1 + (Matrix.toEuclideanLin (Yᵀ * Xᵀᵀ)).singularValues i) := hlog_eq
    _ ≤ ∑ i : Fin d, f₁ i := hrearr_b
    _ = ∑ i : Fin m₃, f₁ i := hsum_b1
    _ ≤ ∑ i : Fin m₃, f₂ i := hsum_b2
    _ = ∑ i : Fin (min (d - l) k),
          Real.log (1 +
            hΔH.isHermitian.eigenvalues₀ ⟨l + i, by rw [Fintype.card_fin]; omega⟩ *
              ζ₁ / σMinSq ^ 2) :=
        hsum_b_eq

/-- **Theorem 3.4, Low-Rank EIG Approximation Error Bound (`\label{thm:low-rank-EIG}`,
`\label{eq:boundPsi}`)**:
Let $\mathbf{H}_d^{\rho}, \Delta\mathbf{H}_d \in \mathbb{R}^{d \times d}$ be positive
semidefinite with eigenvalues $\zeta_1 \ge \dots \ge \zeta_d \ge 0$ and
$\lambda_1 \ge \dots \ge \lambda_d \ge 0$, and let $\hat{\mathbf{H}}_d^{\rho} = U_k Z_k U_k^T$ and
$\Delta\hat{\mathbf{H}}_d = V_l \Lambda_l V_l^T$ be their rank-$k$ and rank-$l$ spectral
truncations ($k, l \le d$). For any sensor design matrix $W \in \mathcal{W}$ and noise covariance
$\mathbf{\Gamma}_{\mathrm{n}}^d \succeq \sigma_{\min}^2 \mathbf{I}_d$ ($\sigma_{\min}^2 > 0$),
with $\mathbf{\Gamma}_{\eta}(W)^{-1} = L L^T$ and
$\hat{\mathbf{\Gamma}}_{\eta}(W)^{-1} = \hat{L}\hat{L}^T$,
$$|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| \le \frac{1}{2}\sum_{i=k+1}^d
  \log(1 + \zeta_i/\sigma_{\min}^2) + \frac{1}{2}\sum_{i=l+1}^{\min(d, l+k)}
  \log(1 + \lambda_i \zeta_1 / \sigma_{\min}^4).$$ -/
theorem goalEIG_lowRank_error_bound {r d : ℕ}
    {W : Matrix (Fin r) (Fin d) ℝ} (hW : IsSensorDesignMatrix W)
    {Γnd Hrho ΔH : Matrix (Fin d) (Fin d) ℝ}
    (hHrho : Hrho.PosSemidef) (hΔH : ΔH.PosSemidef)
    {σMinSq : ℝ} (hσ : 0 < σMinSq)
    (hΓnd : σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γnd)
    {k l : ℕ} (hk : k ≤ d) (hl : l ≤ d)
    {L Lhat : Matrix (Fin r) (Fin r) ℝ}
    (hL : (W * (Γnd + ΔH) * Wᵀ)⁻¹ = L * Lᵀ)
    (hLhat : (approxGoalNoiseCov W Γnd (spectralTrunc hΔH l))⁻¹ = Lhat * Lhatᵀ) :
    let HrhoHat := spectralTrunc hHrho k
    let ζ : Fin (Fintype.card (Fin d)) → ℝ := hHrho.isHermitian.eigenvalues₀
    let lam : Fin (Fintype.card (Fin d)) → ℝ := hΔH.isHermitian.eigenvalues₀
    let ζ₁ : ℝ := if h0 : 0 < d then ζ ⟨0, by rw [Fintype.card_fin]; exact h0⟩ else 0
    |approxGoalEIG L W Hrho - approxGoalEIG Lhat W HrhoHat| ≤
      (1 / 2 : ℝ) *
        (∑ i : Fin (d - k),
          Real.log (1 + ζ ⟨k + i, by rw [Fintype.card_fin]; omega⟩ / σMinSq)) +
      (1 / 2 : ℝ) *
        (∑ i : Fin (min (d - l) k),
          Real.log (1 + lam ⟨l + i, by rw [Fintype.card_fin]; omega⟩ * ζ₁ / σMinSq ^ 2)) := by
  intro HrhoHat ζ lam ζ₁
  let Γη := W * (Γnd + ΔH) * Wᵀ
  let ΓηHat := approxGoalNoiseCov W Γnd (spectralTrunc hΔH l)
  have ⟨hΓη_pd, hΓηInv_le_σ⟩ := design_noise_posDef_and_inv_le hW hΔH hσ hΓnd
  have ⟨hΓηHat_pd, hΓηHatInv_le_σ⟩ :=
    design_noise_posDef_and_inv_le hW (spectralTrunc_posSemidef hΔH l) hσ hΓnd
  have hdiff_Γ : Γη - ΓηHat = W * spectralTail hΔH l * Wᵀ := by
    calc W * (Γnd + ΔH) * Wᵀ - W * (Γnd + spectralTrunc hΔH l) * Wᵀ
        = W * ((Γnd + ΔH) - (Γnd + spectralTrunc hΔH l)) * Wᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = W * (ΔH - spectralTrunc hΔH l) * Wᵀ := by rw [add_sub_add_left_eq_sub]
      _ = W * spectralTail hΔH l * Wᵀ := by rw [sub_spectralTrunc hΔH l]
  have hΓηHat_le_Γη : ΓηHat ≤ Γη := by
    refine matrix_le_of_sub_posSemidef ?_
    rw [hdiff_Γ]
    exact posSemidef_mul_mul_transpose_same (spectralTail_posSemidef hΔH l) W
  have hΓηInv_le_Hat : Γη⁻¹ ≤ ΓηHat⁻¹ := hΓηHat_pd.inv_le_inv hΓηHat_le_Γη
  have htri :
      |approxGoalEIG L W Hrho - approxGoalEIG Lhat W HrhoHat| ≤
        (1 / 2 : ℝ) * |Real.log (1 + Lᵀ * W * Hrho * Wᵀ * L).det -
          Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det| +
        (1 / 2 : ℝ) * |Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det -
          Real.log (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det| := by
    have hsplit :
        approxGoalEIG L W Hrho - approxGoalEIG Lhat W HrhoHat =
          (1 / 2 : ℝ) * (Real.log (1 + Lᵀ * W * Hrho * Wᵀ * L).det -
            Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det) +
          (1 / 2 : ℝ) * (Real.log (1 + Lᵀ * W * HrhoHat * Wᵀ * L).det -
            Real.log (1 + Lhatᵀ * W * HrhoHat * Wᵀ * Lhat).det) := by
      simp only [approxGoalEIG]; ring
    rw [hsplit]
    calc |(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _|
        ≤ |(1 / 2 : ℝ) * _| + |(1 / 2 : ℝ) * _| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |_| + (1 / 2 : ℝ) * |_| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hterm_a := goalEIG_lowRank_term_a_le hW hΓη_pd hσ hΓηInv_le_σ hHrho hk hL
  have hterm_b := goalEIG_lowRank_term_b_le (k := k) hW hΓη_pd hΓηHat_pd hσ hΓηInv_le_σ
    hΓηHatInv_le_σ hΓηInv_le_Hat hHrho hΔH hl hdiff_Γ hL hLhat
  calc |approxGoalEIG L W Hrho - approxGoalEIG Lhat W HrhoHat|
      ≤ (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ := htri
    _ ≤ (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ := add_le_add
          (mul_le_mul_of_nonneg_left hterm_a (by norm_num))
          (mul_le_mul_of_nonneg_left hterm_b (by norm_num))

/-! ### 5. Erratum Counterexample for Printed Upper Summation Limit (`\label{eq:boundPsi}`) -/

/-- **Erratum Counterexample (`\label{thm:low-rank-EIG}`, `\label{eq:boundPsi}`, line 370)**:
On `Fin 3` (`d = 3, r = 1, k = 1, l = 1`) with $\mathbf{\Gamma}_{\mathrm{n}}^3 = \mathbf{I}_3$,
$W = \begin{bmatrix} 0 & 1 & 0 \end{bmatrix} \in \mathcal{W}$,
$\mathbf{H}_3^{\rho} = \hat{\mathbf{H}}_3^{\rho} = \mathrm{diag}(0, 10, 0)$
($\zeta = (10, 0, 0)$), $\Delta\mathbf{H}_3 = \mathrm{diag}(10, 10, 0)$
($\lambda = (10, 10, 0)$), and rank-$1$ truncation
$\Delta\hat{\mathbf{H}}_3 = \mathrm{diag}(10, 0, 0)$:
- the true approximation error is
  $|\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)| = \frac{1}{2}\log(121/21) > 0$;
- the printed second sum $\frac{1}{2}\sum_{i=l+1}^k \log(1 + \lambda_i\zeta_1/\sigma_{\min}^4)$
  has $l + 1 = 2 > 1 = k$ and evaluates to $0 < |\Psi^{\rho}(W) - \hat{\Psi}^{\rho}(W)|$;
- the corrected bound with upper limit $\min(d, l + k) = 2$ gives
  $\frac{1}{2}\log(101) \ge \frac{1}{2}\log(121/21)$. -/
theorem thm_lowRankEIG_printed_sum_counterexample :
    let W : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 0]]
    let Γnd : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Hrho : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 10, 0]
    let ΔH : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 10, 0]
    let ΔHhat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 0, 0]
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 11]]
    let Lhat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let printedRHS : ℝ := (1 / 2 : ℝ) * (Real.log (1 + 0 / 1) + Real.log (1 + 0 / 1)) +
      (1 / 2 : ℝ) * (∑ _i ∈ Finset.Icc 2 1, Real.log (1 + 10 * 10 / 1 ^ 2))
    let correctedRHS : ℝ := (1 / 2 : ℝ) * (Real.log (1 + 0 / 1) + Real.log (1 + 0 / 1)) +
      (1 / 2 : ℝ) * Real.log (1 + 10 * 10 / 1 ^ 2)
    IsSensorDesignMatrix W ∧
      (W * (Γnd + ΔH) * Wᵀ)⁻¹ = L * Lᵀ ∧
      (approxGoalNoiseCov W Γnd ΔHhat)⁻¹ = Lhat * Lhatᵀ ∧
      printedRHS < |approxGoalEIG L W Hrho - approxGoalEIG Lhat W Hrho| ∧
      |approxGoalEIG L W Hrho - approxGoalEIG Lhat W Hrho| ≤ correctedRHS := by
  intro W Γnd Hrho ΔH ΔHhat L Lhat printedRHS correctedRHS
  have hW : IsSensorDesignMatrix W := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i; fin_cases j <;> simp [W]
    · intro i; fin_cases i; simp [W, Fin.sum_univ_three]
    · intro j; fin_cases j <;> simp [W]
  have hL : (W * (Γnd + ΔH) * Wᵀ)⁻¹ = L * Lᵀ := by
    have h1 : W * (Γnd + ΔH) * Wᵀ = Matrix.diagonal ![11] := by
      ext i j; fin_cases i; fin_cases j
      simp [W, Γnd, ΔH, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; norm_num
    have h2 : L * Lᵀ = Matrix.diagonal ![1 / 11] := by
      ext i j; fin_cases i; fin_cases j
      have hsq : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
      suffices (1 / Real.sqrt 11) * (1 / Real.sqrt 11) = 1 / 11 by simpa [L, Matrix.mul_apply]
      rw [div_mul_div_comm, one_mul, hsq]
    rw [h1, h2]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hLhat : (approxGoalNoiseCov W Γnd ΔHhat)⁻¹ = Lhat * Lhatᵀ := by
    have h1 : approxGoalNoiseCov W Γnd ΔHhat = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [approxGoalNoiseCov, W, Γnd, ΔHhat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three]
    rw [h1, inv_one, show Lhat = 1 from rfl, Matrix.transpose_one, Matrix.mul_one]
  have hPsi : approxGoalEIG L W Hrho = (1 / 2 : ℝ) * Real.log (21 / 11) := by
    have hdet : (1 + Lᵀ * W * Hrho * Wᵀ * L).det = 21 / 11 := by
      rw [Matrix.det_unique]
      have hsq : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
      simp [L, W, Hrho, Matrix.mul_apply, Fin.sum_univ_three]
      rw [← sq] at hsq; field_simp; nlinarith [hsq]
    simp only [approxGoalEIG, hdet]
  have hPsiHat : approxGoalEIG Lhat W Hrho = (1 / 2 : ℝ) * Real.log 11 := by
    have hdet : (1 + Lhatᵀ * W * Hrho * Wᵀ * Lhat).det = 11 := by
      rw [Matrix.det_unique]
      simp [Lhat, W, Hrho, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; norm_num
    simp only [approxGoalEIG, hdet]
  have herr : |approxGoalEIG L W Hrho - approxGoalEIG Lhat W Hrho| =
      (1 / 2 : ℝ) * Real.log (121 / 21) := by
    rw [hPsi, hPsiHat]
    have hlt : Real.log (21 / 11) < Real.log 11 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_neg (sub_neg.mpr hlt), neg_sub, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hprinted : printedRHS = 0 := by simp [printedRHS]
  have hcorrected : correctedRHS = (1 / 2 : ℝ) * Real.log 101 := by simp [correctedRHS]; norm_num
  refine ⟨hW, hL, hLhat, ?_, ?_⟩
  · rw [hprinted, herr]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [herr, hcorrected]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num)

end LowRankApproximation

end Papers.arxiv_2102_06627
