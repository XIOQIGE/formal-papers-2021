module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bale, Amneet Pal Singh Bhalla, Boyce
   E. Griffith, Makoto Tsubokura, "A one-sided direct forcing immersed boundary method using
   moving least squares", arXiv:2104.07738, https://arxiv.org/abs/2104.07738, DOI:
   https://doi.org/10.1016/j.jcp.2021.110359. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 3.1 Review: Backus–Gilbert and Standard Moving Least Squares Formulations

This module formalizes the review of moving least squares (MLS) quasi-interpolation in Section 3.1
(`MLSTheory.tex`, lines 1–95) of Bale, Bhalla, Griffith, and Tsubokura (`arXiv:2104.07738v1`):

1. **Quasi-interpolant, polynomial reproduction & moment system**:
   discrete quasi-interpolant $\mathcal{P} g(\mathbf{X}) = \sum_{i=1}^N g(\mathbf{x}_i)
   \psi_i(\mathbf{X})$,
   exact reproduction of polynomials in $\mathrm{span}_{\mathbb{R}}(\mathrm{range}(p))$ and
   $\Pi_{\mathrm{deg}}^d$, and the linear system $\mathcal{A}\boldsymbol{\Psi}(\mathbf{X}) =
   \mathbf{P}(\mathbf{X})$.
2. **Backus–Gilbert constrained optimization & Lagrangian**:
   `backusGilbertLagrangian`, coordinate partial derivatives with respect to $\boldsymbol{\Psi}$
   and $\boldsymbol{\lambda}$, equivalence of KKT stationarity with `multipliers` and
   `generatingVec`, closed-form expressions $\boldsymbol{\lambda} = \mathcal{G}^{-1}\mathbf{P}$ and
   $\boldsymbol{\Psi} = \mathcal{W}\mathcal{A}^\top\mathcal{G}^{-1}\mathbf{P}$, and global
   constrained quadratic optimality (`IsLeast`) of `generatingVec`.
3. **Gram matrix & component/Hadamard generating functions**:
   matrix factorization $\mathcal{G} = \mathcal{A}\mathcal{W}\mathcal{A}^\top$, entry formula
   $\mathcal{G}_{jk} = \sum_i p_j(\mathbf{x}_i) p_k(\mathbf{x}_i) W(\mathbf{x}_i, \mathbf{X})$,
   symmetry and positive definiteness, component representation
   $\psi_i(\mathbf{X}) = W(\mathbf{x}_i, \mathbf{X}) \sum_j \lambda_j(\mathbf{X})
   p_j(\mathbf{x}_i)$,
   and Hadamard factorization $\boldsymbol{\Psi}(\mathbf{X}) = \mathbf{w} \odot
   \boldsymbol{\mathcal{L}}(\mathbf{X})$.
4. **Standard weighted least-squares MLS, equivalence & data-independence**:
   weighted least-squares objective $J(\mathbf{C})$, coordinate partial derivatives
   $\partial J / \partial c_j = 0$, global minimization (`IsLeast`), exact algebraic equality
   between standard MLS and Backus–Gilbert MLS quasi-interpolants, and independence of
   $\boldsymbol{\Psi}(\mathbf{X})$ from the sampled data values $g(\mathbf{x}_i)$ versus explicit
   data-dependence of $\mathbf{C}(\mathbf{X}; \mathbf{g})$.
5. **Two-dimensional centered linear basis (`MLSTheory.tex`, lines 86–93)**:
   basis $p(\mathbf{x}) = (1, x - X, y - Y)$ for $d = 2, s = 1$ ($m = 3$) and constant target
   vector $\mathbf{P}(\mathbf{X}) = (1, 0, 0)^\top$ independent of $\mathbf{X}$.

## Main declarations

* `Papers.arxiv_2104_07738.quasiInterp_eq_sum`
* `Papers.arxiv_2104_07738.basisMatrix_mulVec_generatingVec_eq_targetVec`
* `Papers.arxiv_2104_07738.poly_reproduce_of_mem_span`
* `Papers.arxiv_2104_07738.poly_reproduce_of_mem_euclideanPolySubspace`
* `Papers.arxiv_2104_07738.isLeast_backusGilbert_constrained`
* `Papers.arxiv_2104_07738.unique_minimizer_backusGilbert_constrained`
* `Papers.arxiv_2104_07738.backusGilbertLagrangian`
* `Papers.arxiv_2104_07738.hasDerivAt_backusGilbertLagrangian_update_psi`
* `Papers.arxiv_2104_07738.deriv_backusGilbertLagrangian_psi_eq_zero_iff`
* `Papers.arxiv_2104_07738.hasDerivAt_backusGilbertLagrangian_update_lam`
* `Papers.arxiv_2104_07738.deriv_backusGilbertLagrangian_lam_eq_zero_iff`
* `Papers.arxiv_2104_07738.kkt_stationarity_backusGilbertLagrangian_iff`
* `Papers.arxiv_2104_07738.multipliers_eq_inv_gramMatrix_mulVec`
* `Papers.arxiv_2104_07738.generatingVec_eq_weightMatrix_mul_transpose_mulVec_multipliers`
* `Papers.arxiv_2104_07738.generatingVec_eq_weightMatrix_mul_transpose_mul_inv_gramMatrix`
* `Papers.arxiv_2104_07738.gramMatrix_eq_A_W_AT`
* `Papers.arxiv_2104_07738.generatingVec_apply_eq_sum`
* `Papers.arxiv_2104_07738.generatingVec_eq_hadamard_factorVec`
* `Papers.arxiv_2104_07738.deriv_stdError_eq_zero_iff_eq_stdCoeff`
* `Papers.arxiv_2104_07738.standard_mls_eq_backusGilbert_mls`
* `Papers.arxiv_2104_07738.generatingVec_data_independent`
* `Papers.arxiv_2104_07738.stdCoeff_depends_on_data_witness`
* `Papers.arxiv_2104_07738.targetVec_centeredLinearBasis2D_eq_one_zero_zero`
* `Papers.arxiv_2104_07738.targetVec_centeredLinearBasis_independent`

## Source correspondence

* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 1–25): `quasiInterp_eq_sum`,
  `basisMatrix_mulVec_generatingVec_eq_targetVec`,
  `poly_reproduce_of_mem_span`, `poly_reproduce_of_mem_euclideanPolySubspace`.
* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 28–57):
  `isLeast_backusGilbert_constrained`, `backusGilbertLagrangian`,
  coordinate derivative stationarity lemmas, `kkt_stationarity_backusGilbertLagrangian_iff`,
  `multipliers_eq_inv_gramMatrix_mulVec`, and closed-form generating-function formulas.
* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 59–71): `gramMatrix_eq_A_W_AT`,
  `generatingVec_apply_eq_sum`, `generatingVec_eq_hadamard_factorVec`.
* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 73–84):
  `deriv_stdError_eq_zero_iff_eq_stdCoeff`,
  `standard_mls_eq_backusGilbert_mls`, `generatingVec_data_independent`,
  `stdCoeff_depends_on_data_witness`.
* `arXiv:2104.07738v1`, Section 3.1 (`MLSTheory.tex`, lines 86–93):
  `centeredLinearBasis2D_components`, `targetVec_centeredLinearBasis2D_eq_one_zero_zero`,
  `targetVec_centeredLinearBasis_independent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_07738

open Matrix
open scoped BigOperators Matrix

/-! ### 1. Quasi-Interpolant, Polynomial Reproduction, and Moment Linear System -/

section QuasiInterpAndMoments

variable {α κ ι : Type*}

/-- Entry formula $\mathcal{A}_{ji} = p_j(\mathbf{x}_i)$ for the polynomial basis evaluation
matrix (`MLSTheory.tex` line 21). -/
theorem basisMatrix_entry_eq (p : κ → α → ℝ) (x : ι → α) (j : κ) (i : ι) :
    MovingLeastSquares.basisMatrix p x j i = p j (x i) :=
  MovingLeastSquares.basisMatrix_apply p x j i

/-- Entry formula $P_j(\mathbf{X}) = p_j(\mathbf{X})$ for the target evaluation vector
(`MLSTheory.tex` line 21). -/
theorem targetVec_entry_eq (p : κ → α → ℝ) (X : α) (j : κ) :
    MovingLeastSquares.targetVec p X j = p j X :=
  MovingLeastSquares.targetVec_apply p X j

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **MLS quasi-interpolant (`MLSTheory.tex` line 5)**:
$\mathcal{P} g(\mathbf{X}) = \sum_{i} g(\mathbf{x}_i) \psi_i(\mathbf{X})$. -/
theorem quasiInterp_eq_sum (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    MovingLeastSquares.quasiInterp p x w g X =
      ∑ i, g (x i) * MovingLeastSquares.generatingVec p x w X i :=
  MovingLeastSquares.quasiInterp_def p x w g X

/-- **Matrix form of the discrete moment conditions (`\label{eqn_linsys}`, line 18)**:
$\mathcal{A}\boldsymbol{\Psi}(\mathbf{X}) = \mathbf{P}(\mathbf{X})$. -/
theorem basisMatrix_mulVec_generatingVec_eq_targetVec
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    (X : α) :
    MovingLeastSquares.basisMatrix p x *ᵥ MovingLeastSquares.generatingVec p x w X =
      MovingLeastSquares.targetVec p X :=
  MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X

/-- **Componentwise basis reproduction**:
$\sum_i p_j(\mathbf{x}_i) \psi_i(\mathbf{X}) = p_j(\mathbf{X})$ for every basis index `j`. -/
theorem sum_basis_mul_generatingVec_eq
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    (X : α) (j : κ) :
    ∑ i, p j (x i) * MovingLeastSquares.generatingVec p x w X i = p j X := by
  have h := congrFun (MovingLeastSquares.basisMatrix_mulVec_generatingVec hG X) j
  simpa [Matrix.mulVec, dotProduct] using h

/-- **Polynomial reproduction (`\label{eqn_poly_reproduce}`, `MLSTheory.tex` line 12)**:
for every polynomial $q \in \mathrm{span}_{\mathbb{R}}(\mathrm{range}(p))$,
$\sum_i q(\mathbf{x}_i) \psi_i(\mathbf{X}) = q(\mathbf{X})$. -/
theorem poly_reproduce_of_mem_span
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    {q : α → ℝ} (hq : q ∈ Submodule.span ℝ (Set.range p)) (X : α) :
    ∑ i, q (x i) * MovingLeastSquares.generatingVec p x w X i = q X :=
  MovingLeastSquares.quasiInterp_eq_self_of_mem_span hG hq X

/-- **Multivariate polynomial reproduction (`\label{eqn_poly_reproduce}`, Euclidean space)**:
when $\Pi_{\mathrm{deg}}^d \le \mathrm{span}_{\mathbb{R}}(\mathrm{range}(p))$, the MLS
quasi-interpolant reproduces every polynomial $q \in \Pi_{\mathrm{deg}}^d$. -/
theorem poly_reproduce_of_mem_euclideanPolySubspace
    {d deg : ℕ} {p : κ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ}
    (hspan : RadialBasis.euclideanPolySubspace d deg ≤ Submodule.span ℝ (Set.range p))
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace d deg)
    (X : EuclideanSpace ℝ (Fin d)) :
    MovingLeastSquares.quasiInterp p x w q X = q X :=
  MovingLeastSquares.quasiInterp_eq_self_of_mem_euclideanPolySubspace hspan hG hq X

end QuasiInterpAndMoments

/-! ### 2. Backus–Gilbert Constrained Minimization, Lagrangian, and KKT System -/

section BackusGilbertFormulation

variable {α κ ι : Type*} [Fintype ι] [Fintype κ]

/-- **Quadratic form of the Backus–Gilbert objective (`\label{eqn_probBG}`, line 34)**:
for strictly positive weights $W(\mathbf{x}_i, \mathbf{X}) > 0$,
$J(\boldsymbol{\Psi}) = \frac{1}{2} \boldsymbol{\Psi}^\top \mathcal{W}^{-1} \boldsymbol{\Psi}$. -/
theorem backusGilbertEnergy_eq_half_quadForm [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (Ψ : ι → ℝ) :
    MovingLeastSquares.backusGilbertEnergy w Ψ =
      (1 / 2 : ℝ) * (Ψ ⬝ᵥ ((MovingLeastSquares.weightMatrix w)⁻¹ *ᵥ Ψ)) :=
  MovingLeastSquares.backusGilbertEnergy_eq_quadForm hw Ψ

/-- **Constrained quadratic optimality (`\label{eqn_probBG}`, `MLSTheory.tex` lines 31–37)**:
for strictly positive weights and invertible Gram matrix, `MovingLeastSquares.generatingVec p x w X`
is the global minimizer (`IsLeast`) of $J(\boldsymbol{\Psi})$ subject to
$\mathcal{A}\boldsymbol{\Psi} = \mathbf{P}(\mathbf{X})$. -/
theorem isLeast_backusGilbert_constrained [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w)) (X : α) :
    IsLeast
      ((MovingLeastSquares.backusGilbertEnergy w) ''
        {Ψ : ι → ℝ | MovingLeastSquares.basisMatrix p x *ᵥ Ψ = MovingLeastSquares.targetVec p X})
      (MovingLeastSquares.backusGilbertEnergy w (MovingLeastSquares.generatingVec p x w X)) :=
  MovingLeastSquares.isLeast_backusGilbertEnergy hw hG X

/-- **Uniqueness of the Backus–Gilbert minimizer**:
any feasible $\boldsymbol{\Psi}$ attaining the minimum Backus–Gilbert energy equals
`MovingLeastSquares.generatingVec p x w X`. -/
theorem unique_minimizer_backusGilbert_constrained [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w)) (X : α) {Ψ : ι → ℝ}
    (hΨ : MovingLeastSquares.basisMatrix p x *ᵥ Ψ = MovingLeastSquares.targetVec p X) :
    MovingLeastSquares.backusGilbertEnergy w Ψ =
        MovingLeastSquares.backusGilbertEnergy w (MovingLeastSquares.generatingVec p x w X) ↔
      Ψ = MovingLeastSquares.generatingVec p x w X :=
  MovingLeastSquares.eq_generatingVec_iff_backusGilbertEnergy_eq hw hG X hΨ

/-- **Backus–Gilbert Lagrangian (`\label{eqn_LB}`, `MLSTheory.tex` line 42)**:
$\mathfrak{L}(\boldsymbol{\Psi}, \boldsymbol{\lambda}) =
\frac{1}{2}\sum_i \Psi_i^2 / w_i - \boldsymbol{\lambda}^\top (\mathcal{A}\boldsymbol{\Psi} -
  \mathbf{P}(\mathbf{X}))$. -/
@[expose] noncomputable def backusGilbertLagrangian
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) : ℝ :=
  MovingLeastSquares.backusGilbertEnergy w Ψ -
    lam ⬝ᵥ (MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X)

/-- Definitional formula for `backusGilbertLagrangian`. -/
theorem backusGilbertLagrangian_def
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    backusGilbertLagrangian p x w X Ψ lam =
      MovingLeastSquares.backusGilbertEnergy w Ψ -
        lam ⬝ᵥ (MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X) :=
  rfl

/-- Evaluation formula for `backusGilbertLagrangian`. -/
@[simp, grind =] theorem backusGilbertLagrangian_apply
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    backusGilbertLagrangian p x w X Ψ lam =
      MovingLeastSquares.backusGilbertEnergy w Ψ -
        lam ⬝ᵥ (MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X) :=
  rfl

/-- Matrix-quadratic-form expression for `backusGilbertLagrangian` when
$w_i > 0$ for all $i$. -/
theorem backusGilbertLagrangian_eq_quadForm [DecidableEq ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    backusGilbertLagrangian p x w X Ψ lam =
      (1 / 2 : ℝ) * (Ψ ⬝ᵥ ((MovingLeastSquares.weightMatrix w)⁻¹ *ᵥ Ψ)) -
        lam ⬝ᵥ (MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X) := by
  rw [backusGilbertLagrangian_def, MovingLeastSquares.backusGilbertEnergy_eq_quadForm hw Ψ]

/-- Coordinate partial derivative $\partial \mathfrak{L} / \partial \Psi_i$ of
`backusGilbertLagrangian`. -/
theorem hasDerivAt_backusGilbertLagrangian_update_psi [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ backusGilbertLagrangian p x w X (Function.update Ψ i t) lam)
      ((w i)⁻¹ * Ψ i - ((MovingLeastSquares.basisMatrix p x)ᵀ *ᵥ lam) i) (Ψ i) := by
  have hfn : (fun t ↦ backusGilbertLagrangian p x w X (Function.update Ψ i t) lam) =
      fun t ↦ (1 / 2 : ℝ) * (t * t / w i + ∑ k ∈ Finset.univ.erase i, (Ψ k) ^ 2 / w k) -
        ∑ j : κ, lam j *
          ((p j (x i) * t + ∑ k ∈ Finset.univ.erase i, p j (x k) * Ψ k) - p j X) := by
    ext t
    simp only [backusGilbertLagrangian_apply, MovingLeastSquares.backusGilbertEnergy_def,
      dotProduct, Pi.sub_apply, Matrix.mulVec, MovingLeastSquares.basisMatrix_apply,
      MovingLeastSquares.targetVec_apply]
    congr 1
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, sq]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hd1 : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * (t * t / w i + ∑ k ∈ Finset.univ.erase i, (Ψ k) ^ 2 / w k))
      ((w i)⁻¹ * Ψ i) (Ψ i) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * Ψ i + Ψ i * 1) (Ψ i) :=
      (hasDerivAt_id (Ψ i)).mul (hasDerivAt_id (Ψ i))
    have hmul := ((hsq.div_const (w i)).add_const
      (∑ k ∈ Finset.univ.erase i, (Ψ k) ^ 2 / w k)).const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ring
  have hd2 : HasDerivAt
      (fun t ↦ ∑ j : κ, lam j *
        ((p j (x i) * t + ∑ k ∈ Finset.univ.erase i, p j (x k) * Ψ k) - p j X))
      (((MovingLeastSquares.basisMatrix p x)ᵀ *ᵥ lam) i) (Ψ i) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset κ),
        HasDerivAt
          (fun t ↦ lam j *
            ((p j (x i) * t + ∑ k ∈ Finset.univ.erase i, p j (x k) * Ψ k) - p j X))
          (lam j * p j (x i)) (Ψ i) := fun j _ ↦ by
      have hl : HasDerivAt
          (fun t ↦ (p j (x i) * t + ∑ k ∈ Finset.univ.erase i, p j (x k) * Ψ k) - p j X)
          (p j (x i) * 1) (Ψ i) :=
        (((hasDerivAt_id (Ψ i)).const_mul (p j (x i))).add_const _).sub_const _
      simpa using hl.const_mul (lam j)
    convert HasDerivAt.fun_sum hterm using 1
    simp [Matrix.mulVec, dotProduct, mul_comm]
  exact hd1.sub hd2

/-- Coordinate partial derivative $\partial \mathfrak{L} / \partial \Psi_i$ in matrix form
$(\mathcal{W}^{-1}\boldsymbol{\Psi} - \mathcal{A}^\top\boldsymbol{\lambda})_i$ when
$w_i > 0$. -/
theorem hasDerivAt_backusGilbertLagrangian_update_psi_of_pos [DecidableEq ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) (i : ι) :
    HasDerivAt (fun t ↦ backusGilbertLagrangian p x w X (Function.update Ψ i t) lam)
      (((MovingLeastSquares.weightMatrix w)⁻¹ *ᵥ Ψ -
        (MovingLeastSquares.basisMatrix p x)ᵀ *ᵥ lam) i) (Ψ i) := by
  convert hasDerivAt_backusGilbertLagrangian_update_psi p x w X Ψ lam i using 1
  rw [MovingLeastSquares.inv_weightMatrix_of_pos hw, MovingLeastSquares.weightMatrix_def,
    Pi.sub_apply, Matrix.mulVec_diagonal]

/-- **First KKT stationarity condition (`\label{eqn_dLB_1}`, `MLSTheory.tex` line 47)**:
for $w_i > 0$, $\partial \mathfrak{L} / \partial \Psi_i = 0$ for all $i$ iff
$\mathcal{W}^{-1}\boldsymbol{\Psi} - \mathcal{A}^\top\boldsymbol{\lambda} = \mathbf{0}$. -/
theorem deriv_backusGilbertLagrangian_psi_eq_zero_iff [DecidableEq ι]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    (∀ i, deriv (fun t ↦ backusGilbertLagrangian p x w X (Function.update Ψ i t) lam) (Ψ i) = 0) ↔
      (MovingLeastSquares.weightMatrix w)⁻¹ *ᵥ Ψ - (MovingLeastSquares.basisMatrix p x)ᵀ *ᵥ lam =
        0 := by
  simp_rw [(hasDerivAt_backusGilbertLagrangian_update_psi_of_pos hw X Ψ lam _).deriv]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- Coordinate partial derivative $\partial \mathfrak{L} / \partial \lambda_j =
-(\mathcal{A}\boldsymbol{\Psi} - \mathbf{P}(\mathbf{X}))_j$ of `backusGilbertLagrangian`. -/
theorem hasDerivAt_backusGilbertLagrangian_update_lam [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) (j : κ) :
    HasDerivAt (fun s ↦ backusGilbertLagrangian p x w X Ψ (Function.update lam j s))
      (-(MovingLeastSquares.basisMatrix p x *ᵥ Ψ -
        MovingLeastSquares.targetVec p X) j) (lam j) := by
  let r : κ → ℝ := MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X
  have hfn : (fun s ↦ backusGilbertLagrangian p x w X Ψ (Function.update lam j s)) =
      fun s ↦ MovingLeastSquares.backusGilbertEnergy w Ψ -
        (s * r j + ∑ k ∈ Finset.univ.erase j, lam k * r k) := by
    ext s
    simp only [backusGilbertLagrangian_apply, dotProduct, r]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ ↦ s * r j + ∑ k ∈ Finset.univ.erase j, lam k * r k)
      (1 * r j) (lam j) :=
    ((hasDerivAt_id (lam j)).mul_const (r j)).add_const _
  simpa [r] using hd.const_sub (MovingLeastSquares.backusGilbertEnergy w Ψ)

/-- **Second KKT stationarity condition (`\label{eqn_dLB_2}`, `MLSTheory.tex` line 49)**:
$\partial \mathfrak{L} / \partial \lambda_j = 0$ for all $j$ iff
$\mathcal{A}\boldsymbol{\Psi} - \mathbf{P}(\mathbf{X}) = \mathbf{0}$. -/
theorem deriv_backusGilbertLagrangian_lam_eq_zero_iff [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    (∀ j, deriv (fun s ↦ backusGilbertLagrangian p x w X Ψ (Function.update lam j s)) (lam j) = 0) ↔
      MovingLeastSquares.basisMatrix p x *ᵥ Ψ - MovingLeastSquares.targetVec p X = 0 := by
  simp_rw [(hasDerivAt_backusGilbertLagrangian_update_lam p x w X Ψ lam _).deriv, neg_eq_zero]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- **KKT stationarity equivalence (`\label{eqn_dLB_1}`–`\label{eqn_BG_psi}`)**:
when $w_i > 0$ and $\mathcal{G}(\mathbf{X})$ is invertible, simultaneous vanishing of all
coordinate partial derivatives of `backusGilbertLagrangian` is equivalent to
$\boldsymbol{\Psi} = \boldsymbol{\Psi}(\mathbf{X})$ and
$\boldsymbol{\lambda} = \boldsymbol{\lambda}(\mathbf{X})$. -/
theorem kkt_stationarity_backusGilbertLagrangian_iff [DecidableEq ι] [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w)) (X : α) (Ψ : ι → ℝ) (lam : κ → ℝ) :
    ((∀ i, deriv (fun t ↦ backusGilbertLagrangian p x w X (Function.update Ψ i t) lam) (Ψ i) = 0) ∧
        (∀ j,
          deriv (fun s ↦ backusGilbertLagrangian p x w X Ψ (Function.update lam j s)) (lam j) =
            0)) ↔
      Ψ = MovingLeastSquares.generatingVec p x w X ∧
        lam = MovingLeastSquares.multipliers p x w X := by
  rw [deriv_backusGilbertLagrangian_psi_eq_zero_iff hw X Ψ lam,
    deriv_backusGilbertLagrangian_lam_eq_zero_iff p x w X Ψ lam,
    and_congr_right fun _ ↦ sub_eq_zero]
  exact MovingLeastSquares.kkt_backusGilbert_iff hw hG X Ψ lam

/-- **Closed-form Lagrange multipliers (`\label{eqn_BG_lambda}`, `MLSTheory.tex` line 54)**:
$\boldsymbol{\lambda}(\mathbf{X}) = \mathcal{G}(\mathbf{X})^{-1}\mathbf{P}(\mathbf{X})$. -/
theorem multipliers_eq_inv_gramMatrix_mulVec [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    MovingLeastSquares.multipliers p x w X =
      (MovingLeastSquares.gramMatrix p x w)⁻¹ *ᵥ MovingLeastSquares.targetVec p X :=
  MovingLeastSquares.multipliers_def p x w X

/-- **Closed-form generating functions via multipliers (`\label{eqn_BG_psi}`, first equality)**:
$\boldsymbol{\Psi}(\mathbf{X}) = \mathcal{W}\mathcal{A}^\top \boldsymbol{\lambda}(\mathbf{X})$. -/
theorem generatingVec_eq_weightMatrix_mul_transpose_mulVec_multipliers
    [DecidableEq ι] [DecidableEq κ] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    MovingLeastSquares.generatingVec p x w X =
      (MovingLeastSquares.weightMatrix w * (MovingLeastSquares.basisMatrix p x)ᵀ) *ᵥ
        MovingLeastSquares.multipliers p x w X := by
  rw [MovingLeastSquares.generatingVec_eq_weightMatrix_mulVec, MovingLeastSquares.factorVec_def,
    Matrix.mulVec_mulVec]

/-- **Closed-form generating functions via Gram inverse (`\label{eqn_BG_psi}`, second equality)**:
$\boldsymbol{\Psi}(\mathbf{X}) =
  \mathcal{W}\mathcal{A}^\top\mathcal{G}^{-1}\mathbf{P}(\mathbf{X})$. -/
theorem generatingVec_eq_weightMatrix_mul_transpose_mul_inv_gramMatrix
    [DecidableEq ι] [DecidableEq κ] (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    MovingLeastSquares.generatingVec p x w X =
      (MovingLeastSquares.weightMatrix w * (MovingLeastSquares.basisMatrix p x)ᵀ *
        (MovingLeastSquares.gramMatrix p x w)⁻¹) *ᵥ MovingLeastSquares.targetVec p X :=
  MovingLeastSquares.generatingVec_eq_weightMatrix_mul_transpose_mul_inv_gramMatrix p x w X

end BackusGilbertFormulation

/-! ### 3. Gram Matrix and Component / Hadamard Representations of $\boldsymbol{\Psi}$ -/

section GramAndGeneratingRepresentation

variable {α κ ι : Type*} [Fintype ι]

/-- **Gram matrix factorization (`\label{eqn_gram_mat}`, `MLSTheory.tex` line 59)**:
$\mathcal{G}(\mathbf{X}) = \mathcal{A}\mathcal{W}(\mathbf{X})\mathcal{A}^\top$. -/
theorem gramMatrix_eq_A_W_AT [DecidableEq ι]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) :
    MovingLeastSquares.gramMatrix p x w =
      MovingLeastSquares.basisMatrix p x * MovingLeastSquares.weightMatrix w *
        (MovingLeastSquares.basisMatrix p x)ᵀ :=
  MovingLeastSquares.gramMatrix_eq_basisMatrix_mul_weightMatrix_mul_transpose p x w

/-- **Entry formula for the discrete weighted $L^2$ Gram matrix (`\label{eqn_gram_mat}`, line 61)**:
$\mathcal{G}_{jk}(\mathbf{X}) =
  \sum_{i} p_j(\mathbf{x}_i) p_k(\mathbf{x}_i) W(\mathbf{x}_i, \mathbf{X})$. -/
theorem gramMatrix_entry_eq (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (j k : κ) :
    MovingLeastSquares.gramMatrix p x w j k = ∑ i, p j (x i) * p k (x i) * w i :=
  MovingLeastSquares.gramMatrix_apply p x w j k

variable [Fintype κ] [DecidableEq κ]

/-- Symmetry and positive definiteness of the Gram matrix when weights are nonnegative and
$\mathcal{G}$ is invertible (`MLSTheory.tex` line 59). -/
theorem gramMatrix_isSymm_and_posDef
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w)) :
    (MovingLeastSquares.gramMatrix p x w).IsSymm ∧
      (MovingLeastSquares.gramMatrix p x w).PosDef :=
  ⟨MovingLeastSquares.isSymm_gramMatrix p x w,
    (MovingLeastSquares.posDef_gramMatrix_iff_isUnit p x hw).mpr hG⟩

/-- **Component formula for generating functions (`\label{eqn_psi}`, `MLSTheory.tex` line 65)**:
$\psi_i(\mathbf{X}) =
  W(\mathbf{x}_i, \mathbf{X}) \sum_j \lambda_j(\mathbf{X}) p_j(\mathbf{x}_i)$. -/
theorem generatingVec_apply_eq_sum
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) (i : ι) :
    MovingLeastSquares.generatingVec p x w X i =
      w i * ∑ j, MovingLeastSquares.multipliers p x w X j * p j (x i) := by
  rw [MovingLeastSquares.generatingVec_apply, MovingLeastSquares.factorVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Hadamard product representation (`\label{eqn_matrix_psi}`, `MLSTheory.tex` lines 69–71)**:
$\boldsymbol{\Psi}(\mathbf{X}) = \mathbf{w} \odot \boldsymbol{\mathcal{L}}(\mathbf{X})$ with
$\boldsymbol{\mathcal{L}}(\mathbf{X}) = \mathcal{A}^\top \boldsymbol{\lambda}(\mathbf{X})$. -/
theorem generatingVec_eq_hadamard_factorVec
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (X : α) :
    MovingLeastSquares.generatingVec p x w X = w * MovingLeastSquares.factorVec p x w X ∧
      MovingLeastSquares.factorVec p x w X =
        (MovingLeastSquares.basisMatrix p x)ᵀ *ᵥ MovingLeastSquares.multipliers p x w X :=
  ⟨MovingLeastSquares.generatingVec_eq_hadamard p x w X,
    MovingLeastSquares.factorVec_def p x w X⟩

end GramAndGeneratingRepresentation

/-! ### 4. Standard Weighted Least-Squares MLS, Equivalence, and Data-Independence -/

section StandardMLSAndDataIndependence

variable {α κ ι : Type*} [Fintype ι] [Fintype κ]

/-- **Standard MLS quasi-interpolant (`\label{eqn_stdmls}`, `MLSTheory.tex` line 76)**:
$\sum_{j} c_j(\mathbf{X}) p_j(\mathbf{X}) = \mathbf{P}^\top(\mathbf{X})\mathbf{C}(\mathbf{X})$. -/
theorem stdQuasiInterp_eq_dotProduct [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    (∑ j, MovingLeastSquares.stdCoeff p x w g j * p j X) =
      MovingLeastSquares.targetVec p X ⬝ᵥ MovingLeastSquares.stdCoeff p x w g := by
  simp [dotProduct, mul_comm]

/-- **Standard MLS weighted squared-error functional (`\label{eqn_stderror}`, line 81)**:
$J(\mathbf{C}) =
  \sum_i W(\mathbf{x}_i, \mathbf{X}) [\mathbf{P}^\top(\mathbf{x}_i)\mathbf{C} -
    g(\mathbf{x}_i)]^2$. -/
theorem stdError_apply_eq (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (c : κ → ℝ) :
    MovingLeastSquares.stdError p x w g c =
      ∑ i, w i * (∑ j, p j (x i) * c j - g (x i)) ^ 2 :=
  MovingLeastSquares.stdError_def p x w g c

/-- Coordinate partial derivative $\partial J / \partial c_j$ of the standard MLS weighted
squared-error functional (`MLSTheory.tex` line 83). -/
theorem hasDerivAt_stdError_update [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (c : κ → ℝ) (j : κ) :
    HasDerivAt (fun s ↦ MovingLeastSquares.stdError p x w g (Function.update c j s))
      (2 * ((MovingLeastSquares.gramMatrix p x w *ᵥ c -
        MovingLeastSquares.basisMatrix p x *ᵥ fun i ↦ w i * g (x i)) j)) (c j) := by
  have hfn : (fun s ↦ MovingLeastSquares.stdError p x w g (Function.update c j s)) =
      fun s ↦ ∑ i : ι,
        w i * ((p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i))) *
          (p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i)))) := by
    ext s
    simp only [MovingLeastSquares.stdError_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq]; congr 1
    have hsum : ∑ k : κ, p k (x i) * Function.update c j s k - g (x i) =
        p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have herase : ∑ k ∈ Finset.univ.erase j, p k (x i) * Function.update c j s k =
          ∑ k ∈ Finset.univ.erase j, p k (x i) * c k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase]; ring
    rw [hsum]
  rw [hfn]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt
        (fun s ↦ w i * ((p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i))) *
          (p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i)))))
        (w i * (2 * (∑ k : κ, p k (x i) * c k - g (x i)) * p j (x i))) (c j) := fun i _ ↦ by
    have hlin : HasDerivAt
        (fun s ↦ p j (x i) * s + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i)))
        (p j (x i) * 1) (c j) :=
      ((hasDerivAt_id (c j)).const_mul (p j (x i))).add_const _
    have hsq := hlin.mul hlin
    have hval : p j (x i) * c j + (∑ k ∈ Finset.univ.erase j, p k (x i) * c k - g (x i)) =
        ∑ k : κ, p k (x i) * c k - g (x i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; ring
    convert hsq.const_mul (w i) using 1
    rw [hval]; ring
  convert HasDerivAt.fun_sum hterm using 1
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, MovingLeastSquares.gramMatrix_apply,
    MovingLeastSquares.basisMatrix_apply]
  symm
  calc ∑ i : ι, w i * (2 * (∑ k : κ, p k (x i) * c k - g (x i)) * p j (x i))
      = 2 * ((∑ i : ι, ∑ k : κ, p j (x i) * p k (x i) * w i * c k) -
          ∑ i : ι, p j (x i) * (w i * g (x i))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum : (∑ k : κ, p j (x i) * p k (x i) * w i * c k) =
            p j (x i) * w i * ∑ k : κ, p k (x i) * c k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring
    _ = 2 * ((∑ k : κ, (∑ i : ι, p j (x i) * p k (x i) * w i) * c k) -
          ∑ i : ι, p j (x i) * (w i * g (x i))) := by
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]

/-- **Standard MLS normal-equation stationarity (`MLSTheory.tex` line 83)**:
when $\mathcal{G}(\mathbf{X})$ is invertible, $\partial J / \partial c_j = 0$ for all $j$ iff
$\mathbf{C} = \mathbf{C}^*(\mathbf{X}; g)$. -/
theorem deriv_stdError_eq_zero_iff_eq_stdCoeff [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hG : IsUnit (MovingLeastSquares.gramMatrix p x w))
    (g : α → ℝ) (c : κ → ℝ) :
    (∀ j, deriv (fun s ↦ MovingLeastSquares.stdError p x w g (Function.update c j s)) (c j) = 0) ↔
      c = MovingLeastSquares.stdCoeff p x w g := by
  simp only [(hasDerivAt_stdError_update p x w g c _).deriv, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or]
  rw [← MovingLeastSquares.gramMatrix_mulVec_eq_iff_eq_stdCoeff hG g c, ← sub_eq_zero]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- **Global minimization of standard MLS weighted error**:
for $w_i \ge 0$ and invertible $\mathcal{G}(\mathbf{X})$, `MovingLeastSquares.stdCoeff p x w g`
globally minimizes $J(\mathbf{C})$ over all $\mathbf{C} \in \mathbb{R}^m$. -/
theorem isLeast_stdError_global [DecidableEq κ]
    {p : κ → α → ℝ} {x : ι → α} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hG : IsUnit (MovingLeastSquares.gramMatrix p x w)) (g : α → ℝ) :
    IsLeast (Set.range (MovingLeastSquares.stdError p x w g))
      (MovingLeastSquares.stdError p x w g (MovingLeastSquares.stdCoeff p x w g)) :=
  MovingLeastSquares.isLeast_stdError hw hG g

/-- **Equivalence of standard MLS and Backus–Gilbert MLS (`MLSTheory.tex` line 83)**:
both formulations produce the exact same quasi-interpolant at every evaluation point
$\mathbf{X}$. -/
theorem standard_mls_eq_backusGilbert_mls [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g : α → ℝ) (X : α) :
    (∑ j, MovingLeastSquares.stdCoeff p x w g j * p j X) =
      MovingLeastSquares.quasiInterp p x w g X :=
  MovingLeastSquares.sum_stdCoeff_mul_eq_quasiInterp p x w g X

/-- **Data-independence of Backus–Gilbert generating functions (`MLSTheory.tex` lines 83–84)**:
`MovingLeastSquares.generatingVec p x w X` depends solely on the basis `p`, nodes `x`, weights `w`,
and evaluation point `X`, and is shared identically across all sampled data functions `g₁, g₂`. -/
theorem generatingVec_data_independent [DecidableEq κ]
    (p : κ → α → ℝ) (x : ι → α) (w : ι → ℝ) (g₁ g₂ : α → ℝ) (X : α) :
    MovingLeastSquares.quasiInterp p x w g₁ X - MovingLeastSquares.quasiInterp p x w g₂ X =
      ∑ i, (g₁ (x i) - g₂ (x i)) * MovingLeastSquares.generatingVec p x w X i := by
  rw [← MovingLeastSquares.quasiInterp_sub, MovingLeastSquares.quasiInterp_def]
  simp only [Pi.sub_apply]

/-- **Data-dependence of standard MLS coefficients (`MLSTheory.tex` line 84)**:
unlike `generatingVec`, `MovingLeastSquares.stdCoeff p x w g` depends explicitly on the sampled
data `g` (witnessed on a constant basis with a single unit-weight node). -/
theorem stdCoeff_depends_on_data_witness :
    let p : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let w : Fin 1 → ℝ := fun _ ↦ 1
    MovingLeastSquares.stdCoeff p x w (fun _ ↦ 0) ≠
      MovingLeastSquares.stdCoeff p x w (fun _ ↦ 1) := by
  intro p x w h
  have h0 := congrFun h 0
  have hG : MovingLeastSquares.gramMatrix p x w = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [MovingLeastSquares.gramMatrix_apply, p, w]
  simp [MovingLeastSquares.stdCoeff_def, hG, Matrix.mulVec, dotProduct, p, w] at h0

end StandardMLSAndDataIndependence

/-! ### 5. Two-Dimensional Centered Linear Basis and Constant Target Vector -/

section CenteredLinearBasis2D

/-- **2D centered linear basis components (`MLSTheory.tex` lines 86–89)**:
for $d = 2$ and $s = 1$ ($m = 3$), $p(\mathbf{x}) = (1, x - X, y - Y)$ relative to
$\mathbf{X} = (X, Y)$. -/
theorem centeredLinearBasis2D_components
    (X x : EuclideanSpace ℝ (Fin 2)) :
    MovingLeastSquares.centeredLinearBasis 2 X 0 x = 1 ∧
      MovingLeastSquares.centeredLinearBasis 2 X 1 x = x 0 - X 0 ∧
      MovingLeastSquares.centeredLinearBasis 2 X 2 x = x 1 - X 1 :=
  ⟨MovingLeastSquares.centeredLinearBasis_zero 2 X x,
    MovingLeastSquares.centeredLinearBasis_succ 2 X 0 x,
    MovingLeastSquares.centeredLinearBasis_succ 2 X 1 x⟩

/-- **Constant target vector in 2D (`MLSTheory.tex` line 91)**:
defining the linear basis relative to $\mathbf{X}$ makes the right-hand side of
$\mathcal{A}\boldsymbol{\Psi}(\mathbf{X}) = \mathbf{P}(\mathbf{X})$ equal to $(1, 0, 0)^\top$. -/
theorem targetVec_centeredLinearBasis2D_eq_one_zero_zero
    (X : EuclideanSpace ℝ (Fin 2)) :
    MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis 2 X) X = ![1, 0, 0] := by
  ext j
  rw [MovingLeastSquares.targetVec_centeredLinearBasis]
  fin_cases j <;> simp

/-- **Evaluation-point independence of the centered target vector (`MLSTheory.tex` line 93)**:
$\mathbf{P}(\mathbf{X})$ is independent of $\mathbf{X}$ in every dimension $d$. -/
theorem targetVec_centeredLinearBasis_independent (d : ℕ) (X Y : EuclideanSpace ℝ (Fin d)) :
    MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis d X) X =
      MovingLeastSquares.targetVec (MovingLeastSquares.centeredLinearBasis d Y) Y := by
  rw [MovingLeastSquares.targetVec_centeredLinearBasis,
    MovingLeastSquares.targetVec_centeredLinearBasis]

end CenteredLinearBasis2D

end Papers.arxiv_2104_07738
