module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Multidimensional
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Definitions for Entropy-Stable Discontinuous Galerkin Difference Methods

Foundational definitions and algebraic/analytic operators for `arXiv:2103.03826v1`:
- DGD element stencil extraction matrices, centroid Vandermonde matrices, least-squares basis
  coefficient matrices, local piecewise-polynomial basis and interpolation operators, and element
  prolongation (reconstruction) matrices (`\label{sec:basis}`, `\label{eq:localinterp}`,
  `\label{eq:basis_general}`, `\label{eq:csolution}`, `\label{eq:s22localinterp}`,
  `\label{eq:psolution}`, `\label{rmk:prolong_direct}`).
- Global DGD mass, stiffness, boundary, skew, and first-derivative matrices, horizontally stacked
  prolongation matrices, and weak/strong linear-advection discretizations
  (`\label{sec:DGD_linear_advection}`, `\label{eq:weakform}`, `\label{eq:dis_weak_GD}`,
  `\label{entries}`, `\label{eq:SBP_linear_advection_strong}`,
  `\label{eq:SBP_linear_advection_weak}`, `\label{thm:DGD_operators}`).
- Symmetrizable hyperbolic conservation laws with convex entropy, Kronecker-product system
  prolongation and diagonal-norm operators, entropy-conservative and entropy-stable SBP and DGD
  discretizations, relaxation Runge–Kutta (RRK) midpoint updates, and linearized DGD Jacobians
  (`\label{sec:entropytheory}`, `\label{eq:symmetrize}`, `\label{eq:entropy_flux}`,
  `\label{def:entropy_dis}`, `\label{eq:DGD_entstable}`, `\label{implicit_rrk}`,
  `\label{eq:DGD_midpoint}`, `\label{eq:RRK_update}`, `\label{eq:RRK_residual}`,
  `\label{remark:explicit}`, `template.tex:875-885`).
- Iterative face-adjacency graph stencil construction (`\label{sec:results}`,
  `template.tex:704-713`).

## Main declarations

- `Papers.«arxiv-2103.03826».stencilExtract`, `centroidVandermonde`, `dgdCoeffMatrix`,
  `dgdStencilBasisPoly`, `dgdLocalBasisPoly`, `dgdLocalInterpPoly`, `prolongationMatrix`,
  `frobeniusNormSq`, `stackedProlongationTranspose`.
- `Papers.«arxiv-2103.03826».dgdMassMatrix`, `dgdStiffnessMatrix`, `dgdBoundaryMatrix`,
  `dgdSkewMatrix`, `dgdDerivMatrix`, `dgdAdvectionIntegralWeakTerm2D`,
  `dgdAdvectionWeakTerm2D`, `sbpAdvectionStrongResidual2D`, `sbpAdvectionWeakTerm2D`.
- `Papers.«arxiv-2103.03826».vecJacobian`, `scalarHessian`, `scalarGrad`, `IsEntropySymmetrized`,
  `IsEntropyFlux`, `nodalSlice`, `liftNodeMap`, `seqFlatten`, `sysProlongation`, `sysNormMatrix`,
  `IsEntropyConservativeSBP`, `IsEntropyStableSBP`, `prolongedEntropyVec`, `prolongedEntropyNode`,
  `prolongedConsVec`, `dgdSemidiscreteResidual`, `IsDGDSemidiscreteSol`.
- `Papers.«arxiv-2103.03826».dgdGlobalEntropy`, `dgdSpatialEntropyRate`, `midpointState`,
  `dgdMidpointResidual`, `rrkUpdate`, `rrkResidual`, `dgdForwardEulerResidual`,
  `dgdMassJacobian`, `dgdSpatialJacobian`, `dgdLinearizedMatrix`.
- `Papers.«arxiv-2103.03826».faceNeighbors`, `stencilIter`, `graphStencilFinset`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{sec:basis}`, `\label{eq:localinterp}`, `\label{eq:basis_general}`,
  `\label{eq:csolution}`, `\label{eq:s22localinterp}`, `\label{eq:psolution}`,
  `\label{rmk:prolong_direct}`, `\label{eq:weakform}`, `\label{eq:dis_weak_GD}`,
  `\label{entries}`, `\label{eq:SBP_linear_advection_strong}`,
  `\label{eq:SBP_linear_advection_weak}`, `\label{thm:DGD_operators}`,
  `\label{eq:symmetrize}`, `\label{eq:entropy_flux}`, `\label{def:entropy_dis}`,
  `\label{eq:ent_cons_cond}`, `\label{eq:ent_stable_cond}`, `\label{eq:DGD_entstable}`,
  `\label{eq:DGD_midpoint}`, `\label{eq:RRK_update}`, `\label{eq:total_entropy}`,
  `\label{eq:RRK_residual}`, `\label{remark:explicit}`, `\label{sec:results}`.

## Formalization notes

None in this module (see `Papers/arxiv-2103.03826/README.md` under `## Formalization Notes` for
`EulerModels.lean` and `VortexAndShockTube.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_03826

open MeasureTheory NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Element Stencils, DGD Basis Polynomials, and Prolongation Matrices (§2.1–2.2) -/

/-- Global-to-local stencil extraction matrix $\mathsf{Z}_k \in \mathbb{R}^{n_k \times K}$ with
$(\mathsf{Z}_k)_{i,\mu} = 1$ when $\mu = \nu_i$ and $0$ otherwise (`template.tex:235-240`). -/
def stencilExtract {K n_k : ℕ} (ν : Fin n_k → Fin K) : Matrix (Fin n_k) (Fin K) ℝ :=
  Matrix.of fun i μ ↦ if μ = ν i then 1 else 0

theorem stencilExtract_def {K n_k : ℕ} (ν : Fin n_k → Fin K) :
    stencilExtract ν = Matrix.of fun i μ ↦ if μ = ν i then 1 else 0 := by rfl

@[simp, grind =] theorem stencilExtract_apply {K n_k : ℕ} (ν : Fin n_k → Fin K)
    (i : Fin n_k) (μ : Fin K) :
    stencilExtract ν i μ = if μ = ν i then 1 else 0 := by rfl

@[simp, grind =] theorem stencilExtract_mulVec_apply {K n_k : ℕ} (ν : Fin n_k → Fin K)
    (u : Fin K → ℝ) (i : Fin n_k) :
    (stencilExtract ν *ᵥ u) i = u (ν i) := by
  simp [Matrix.mulVec, dotProduct]

/-- Generalized centroid Vandermonde matrix $\tilde{\mathsf{V}}_k \in \mathbb{R}^{n_k \times n_p}$
with entries $[\tilde{\mathsf{V}}_k]_{i,j} = \mathcal{V}_j(\tilde{\bm{x}}_{\nu_i})$
(`template.tex:170-181`). -/
def centroidVandermonde {d K n_k p : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) :
    Matrix (Fin n_k) ι ℝ :=
  mvVandermonde b (fun i ↦ xtilde (ν i))

theorem centroidVandermonde_def {d K n_k p : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) :
    centroidVandermonde b xtilde ν = mvVandermonde b (fun i ↦ xtilde (ν i)) := by rfl

@[simp, grind =] theorem centroidVandermonde_apply {d K n_k p : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (i : Fin n_k) (j : ι) :
    centroidVandermonde b xtilde ν i j = evalMvPoly (b j).1 (xtilde (ν i)) := by rfl

/-- Least-squares DGD basis coefficient matrix
$\mathsf{C}_k = (\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k)^{-1} \tilde{\mathsf{V}}_k^\top$
(`\label{eq:csolution}`, `template.tex:186-188`). -/
def dgdCoeffMatrix {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) :
    Matrix ι (Fin n_k) ℝ :=
  ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)⁻¹ *
    (centroidVandermonde b xtilde ν)ᵀ

theorem dgdCoeffMatrix_def {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) :
    dgdCoeffMatrix b xtilde ν =
      ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)⁻¹ *
        (centroidVandermonde b xtilde ν)ᵀ := by rfl

/-- Polynomial expression $\phi_{\nu_i}|_{\Omega_k} = \sum_{j} c_{ji} \mathcal{V}_j$ of the $i$-th
stencil basis function on element $k$ (`\label{eq:basis_general}`, `template.tex:156-160`). -/
def dgdStencilBasisPoly {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (i : Fin n_k) :
    MvPolynomial (Fin d) ℝ :=
  ∑ j : ι, dgdCoeffMatrix b xtilde ν j i • (b j).1

theorem dgdStencilBasisPoly_def {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (i : Fin n_k) :
    dgdStencilBasisPoly b xtilde ν i = ∑ j : ι, dgdCoeffMatrix b xtilde ν j i • (b j).1 := by rfl

theorem dgdStencilBasisPoly_mem_restrictTotalDegree {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (i : Fin n_k) :
    dgdStencilBasisPoly b xtilde ν i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2

/-- Restriction $\phi_\mu|_{\Omega_k}$ of the global DGD basis function associated with element
$\mu \in \{1, \dots, K\}$ to element $k$, supported on the stencil $N_k$
(`\label{eq:localinterp}`, `template.tex:148-153`). -/
def dgdLocalBasisPoly {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (μ : Fin K) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n_k, if μ = ν i then dgdStencilBasisPoly b xtilde ν i else 0

theorem dgdLocalBasisPoly_def {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (μ : Fin K) :
    dgdLocalBasisPoly b xtilde ν μ =
      ∑ i : Fin n_k, if μ = ν i then dgdStencilBasisPoly b xtilde ν i else 0 := by rfl

theorem dgdLocalBasisPoly_mem_restrictTotalDegree {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (μ : Fin K) :
    dgdLocalBasisPoly b xtilde ν μ ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  split_ifs
  · exact dgdStencilBasisPoly_mem_restrictTotalDegree b xtilde ν i
  · exact Submodule.zero_mem _

/-- Local DGD polynomial interpolation $\mathcal{U}_h|_{\Omega_k} = \sum_{\mu=1}^K \tilde{u}_\mu
\phi_\mu|_{\Omega_k}$ on element $k$ (`\label{eq:localinterp}`, `template.tex:148-152`). -/
def dgdLocalInterpPoly {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (utilde : Fin K → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ μ : Fin K, utilde μ • dgdLocalBasisPoly b xtilde ν μ

theorem dgdLocalInterpPoly_def {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (utilde : Fin K → ℝ) :
    dgdLocalInterpPoly b xtilde ν utilde =
      ∑ μ : Fin K, utilde μ • dgdLocalBasisPoly b xtilde ν μ := by rfl

theorem dgdLocalInterpPoly_mem_restrictTotalDegree {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (utilde : Fin K → ℝ) :
    dgdLocalInterpPoly b xtilde ν utilde ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  Submodule.sum_mem _ fun μ _ ↦
    Submodule.smul_mem _ _ (dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde ν μ)

/-- Element prolongation (reconstruction) matrix
$\mathsf{P}_k = \mathsf{V}_k (\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k)^{-1}
\tilde{\mathsf{V}}_k^\top \mathsf{Z}_k \in \mathbb{R}^{n_q \times K}$
(`\label{eq:psolution}`, `template.tex:231-234`). -/
def prolongationMatrix {d K n_k n_q p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n_q) (Fin K) ℝ :=
  mvVandermonde b X * dgdCoeffMatrix b xtilde ν * stencilExtract ν

theorem prolongationMatrix_def {d K n_k n_q p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) :
    prolongationMatrix b xtilde ν X =
      mvVandermonde b X * dgdCoeffMatrix b xtilde ν * stencilExtract ν := by rfl

/-- Squared Frobenius norm $\|\mathsf{M}\|_F^2 = \sum_{i,j} M_{ij}^2$ of a real matrix
(`\label{rmk:prolong_direct}`, `template.tex:247`). -/
def frobeniusNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

theorem frobeniusNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by rfl

/-- Horizontally concatenated transposed prolongation matrix
$[\mathsf{P}_1^\top, \mathsf{P}_2^\top, \dots, \mathsf{P}_K^\top]$ across all $K$ elements
(`\label{thm:DGD_operators}`, `template.tex:419`). -/
def stackedProlongationTranspose {K : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) :
    Matrix (Fin K) (Σ k : Fin K, Fin (n_q k)) ℝ :=
  Matrix.of fun i kq ↦ (P kq.1)ᵀ i kq.2

theorem stackedProlongationTranspose_def {K : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ) :
    stackedProlongationTranspose P = Matrix.of fun i kq ↦ (P kq.1)ᵀ i kq.2 := by rfl

@[simp, grind =] theorem stackedProlongationTranspose_apply {K : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (i : Fin K) (kq : Σ k : Fin K, Fin (n_q k)) :
    stackedProlongationTranspose P i kq = P kq.1 kq.2 i := by rfl

/-! ### 2. Global DGD Matrices and Linear Advection Discretizations (§2.3, §3.2–3.3) -/

/-- Global DGD mass matrix $\tilde{\mathsf{H}}_{ij} = \sum_{k=1}^K \int_{\Omega_k} \phi_i \phi_j$
(`\label{entries}`, `template.tex:301`). -/
def dgdMassMatrix {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, ∫ x in Ω_elem k,
    evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
      evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x

theorem dgdMassMatrix_def {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) :
    dgdMassMatrix Ω_elem b xtilde ν = Matrix.of fun i j ↦ ∑ k : Fin K, ∫ x in Ω_elem k,
      evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
        evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x := by rfl

@[simp, grind =] theorem dgdMassMatrix_apply {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (i j : Fin K) :
    dgdMassMatrix Ω_elem b xtilde ν i j = ∑ k : Fin K, ∫ x in Ω_elem k,
      evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
        evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x := by rfl

/-- Global DGD stiffness matrix
$(\tilde{\mathsf{Q}}_\mu)_{ij} = \sum_{k=1}^K \int_{\Omega_k} \phi_i (\partial_\mu \phi_j)$
(`\label{entries}`, `template.tex:303`). -/
def dgdStiffnessMatrix {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, ∫ x in Ω_elem k,
    evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
      evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) j)) x

theorem dgdStiffnessMatrix_def {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ = Matrix.of fun i j ↦ ∑ k : Fin K, ∫ x in Ω_elem k,
      evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
        evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) j)) x := by rfl

@[simp, grind =] theorem dgdStiffnessMatrix_apply {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) (i j : Fin K) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ i j = ∑ k : Fin K, ∫ x in Ω_elem k,
      evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x *
        evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) j)) x := by rfl

/-- Global DGD boundary operator
$(\tilde{\mathsf{E}}_\mu)_{ij} = \sum_{k=1}^K \int_{\Gamma_k} \phi_i \phi_j n_\mu$
(`\label{entries}`, `template.tex:305`). -/
def dgdBoundaryMatrix {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin K, boundaryNormalIntegral (Ω_elem k) μ fun x ↦
    evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j) x

theorem dgdBoundaryMatrix_def {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdBoundaryMatrix Ω_elem b xtilde ν μ = Matrix.of fun i j ↦ ∑ k : Fin K,
      boundaryNormalIntegral (Ω_elem k) μ fun x ↦
        evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j) x :=
  by rfl

@[simp, grind =] theorem dgdBoundaryMatrix_apply {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) (i j : Fin K) :
    dgdBoundaryMatrix Ω_elem b xtilde ν μ i j = ∑ k : Fin K,
      boundaryNormalIntegral (Ω_elem k) μ fun x ↦
        evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j) x :=
  by rfl

/-- Skew-symmetric part $\tilde{\mathsf{S}}_\mu = \frac{1}{2}(\tilde{\mathsf{Q}}_\mu -
\tilde{\mathsf{Q}}_\mu^\top)$ of the global DGD stiffness matrix
(`\label{thm:DGD_operators}`, `template.tex:456-460`). -/
def dgdSkewMatrix {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) : Matrix (Fin K) (Fin K) ℝ :=
  (2⁻¹ : ℝ) • (dgdStiffnessMatrix Ω_elem b xtilde ν μ - (dgdStiffnessMatrix Ω_elem b xtilde ν μ)ᵀ)

theorem dgdSkewMatrix_def {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdSkewMatrix Ω_elem b xtilde ν μ =
      (2⁻¹ : ℝ) •
        (dgdStiffnessMatrix Ω_elem b xtilde ν μ - (dgdStiffnessMatrix Ω_elem b xtilde ν μ)ᵀ) :=
  by rfl

/-- Global DGD first-derivative operator $\tilde{\mathsf{D}}_\mu = \tilde{\mathsf{H}}^{-1}
\tilde{\mathsf{Q}}_\mu$ (`\label{thm:DGD_operators}`, `template.tex:421`). -/
def dgdDerivMatrix {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) : Matrix (Fin K) (Fin K) ℝ :=
  (dgdMassMatrix Ω_elem b xtilde ν)⁻¹ * dgdStiffnessMatrix Ω_elem b xtilde ν μ

theorem dgdDerivMatrix_def {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdDerivMatrix Ω_elem b xtilde ν μ =
      (dgdMassMatrix Ω_elem b xtilde ν)⁻¹ * dgdStiffnessMatrix Ω_elem b xtilde ν μ := by rfl

/-- Left-hand side of the element-integral DGD weak formulation of 2D linear advection
(`\label{eq:weakform}`, `template.tex:274-280`). -/
def dgdAdvectionIntegralWeakTerm2D {K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    ((∫ x in Ω_elem k, evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde) x *
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) udot) x) -
      (∫ x in Ω_elem k, lamX *
        evalMvPoly (MvPolynomial.pderiv 0 (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) -
      (∫ x in Ω_elem k, lamY *
        evalMvPoly (MvPolynomial.pderiv 1 (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) +
      lamX * boundaryNormalIntegral (Ω_elem k) 0 (fun x ↦
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
          dgdLocalInterpPoly b xtilde (ν k) utilde) x) +
      lamY * boundaryNormalIntegral (Ω_elem k) 1 (fun x ↦
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
          dgdLocalInterpPoly b xtilde (ν k) utilde) x))

theorem dgdAdvectionIntegralWeakTerm2D_def {K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) :
    dgdAdvectionIntegralWeakTerm2D Ω_elem b xtilde ν lamX lamY utilde udot vtilde =
      ∑ k : Fin K,
        ((∫ x in Ω_elem k, evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde) x *
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) udot) x) -
          (∫ x in Ω_elem k, lamX *
            evalMvPoly (MvPolynomial.pderiv 0 (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) -
          (∫ x in Ω_elem k, lamY *
            evalMvPoly (MvPolynomial.pderiv 1 (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) +
          lamX * boundaryNormalIntegral (Ω_elem k) 0 (fun x ↦
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
              dgdLocalInterpPoly b xtilde (ν k) utilde) x) +
          lamY * boundaryNormalIntegral (Ω_elem k) 1 (fun x ↦
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
              dgdLocalInterpPoly b xtilde (ν k) utilde) x)) := by rfl

/-- Left-hand side of the matrix DGD weak formulation of 2D linear advection
(`\label{eq:dis_weak_GD}`, `template.tex:292-296`). -/
def dgdAdvectionWeakTerm2D {K : ℕ} (Htilde Qx Qy Ex Ey : Matrix (Fin K) (Fin K) ℝ)
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) : ℝ :=
  vtilde ⬝ᵥ (Htilde *ᵥ udot) - lamX * (vtilde ⬝ᵥ (Qxᵀ *ᵥ utilde)) -
    lamY * (vtilde ⬝ᵥ (Qyᵀ *ᵥ utilde)) + lamX * (vtilde ⬝ᵥ (Ex *ᵥ utilde)) +
    lamY * (vtilde ⬝ᵥ (Ey *ᵥ utilde))

theorem dgdAdvectionWeakTerm2D_def {K : ℕ} (Htilde Qx Qy Ex Ey : Matrix (Fin K) (Fin K) ℝ)
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) :
    dgdAdvectionWeakTerm2D Htilde Qx Qy Ex Ey lamX lamY utilde udot vtilde =
      vtilde ⬝ᵥ (Htilde *ᵥ udot) - lamX * (vtilde ⬝ᵥ (Qxᵀ *ᵥ utilde)) -
        lamY * (vtilde ⬝ᵥ (Qyᵀ *ᵥ utilde)) + lamX * (vtilde ⬝ᵥ (Ex *ᵥ utilde)) +
        lamY * (vtilde ⬝ᵥ (Ey *ᵥ utilde)) := by rfl

/-- Element-local strong-form SBP linear-advection residual
$\frac{\mathrm{d}\bm{u}_k}{\mathrm{d}t} + \lambda_x \mathsf{D}_{x,k}\bm{u}_k +
\lambda_y \mathsf{D}_{y,k}\bm{u}_k$ (`\label{eq:SBP_linear_advection_strong}`,
`template.tex:359-361`). -/
def sbpAdvectionStrongResidual2D {n_q : ℕ} (Dx Dy : Matrix (Fin n_q) (Fin n_q) ℝ)
    (lamX lamY : ℝ) (uk udotk : Fin n_q → ℝ) : Fin n_q → ℝ :=
  udotk + lamX • (Dx *ᵥ uk) + lamY • (Dy *ᵥ uk)

theorem sbpAdvectionStrongResidual2D_def {n_q : ℕ} (Dx Dy : Matrix (Fin n_q) (Fin n_q) ℝ)
    (lamX lamY : ℝ) (uk udotk : Fin n_q → ℝ) :
    sbpAdvectionStrongResidual2D Dx Dy lamX lamY uk udotk =
      udotk + lamX • (Dx *ᵥ uk) + lamY • (Dy *ᵥ uk) := by rfl

/-- Summed weak-form SBP linear-advection bilinear expression across all $K$ elements
(`\label{eq:SBP_linear_advection_weak}`, `template.tex:365-368`). -/
def sbpAdvectionWeakTerm2D {K : ℕ} {n_q : Fin K → ℕ}
    (H Qx Qy Ex Ey : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ) (lamX lamY : ℝ)
    (u udot v : ∀ k : Fin K, Fin (n_q k) → ℝ) : ℝ :=
  ∑ k : Fin K, (v k ⬝ᵥ (H k *ᵥ udot k) - lamX * (v k ⬝ᵥ ((Qx k)ᵀ *ᵥ u k)) -
    lamY * (v k ⬝ᵥ ((Qy k)ᵀ *ᵥ u k)) + lamX * (v k ⬝ᵥ (Ex k *ᵥ u k)) +
    lamY * (v k ⬝ᵥ (Ey k *ᵥ u k)))

theorem sbpAdvectionWeakTerm2D_def {K : ℕ} {n_q : Fin K → ℕ}
    (H Qx Qy Ex Ey : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ) (lamX lamY : ℝ)
    (u udot v : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    sbpAdvectionWeakTerm2D H Qx Qy Ex Ey lamX lamY u udot v =
      ∑ k : Fin K, (v k ⬝ᵥ (H k *ᵥ udot k) - lamX * (v k ⬝ᵥ ((Qx k)ᵀ *ᵥ u k)) -
        lamY * (v k ⬝ᵥ ((Qy k)ᵀ *ᵥ u k)) + lamX * (v k ⬝ᵥ (Ex k *ᵥ u k)) +
        lamY * (v k ⬝ᵥ (Ey k *ᵥ u k))) := by rfl

/-! ### 3. Symmetrizable Conservation Laws, Entropy-Stable SBP/DGD, RRK, and Jacobians (§4, §5.5) -/

/-- Jacobian matrix $[\partial F_i / \partial u_j]_{i,j}$ of a state map $F : \mathbb{R}^s \to
\mathbb{R}^s$ (`template.tex:503`). -/
def vecJacobian {s : ℕ} (F : (Fin s → ℝ) → (Fin s → ℝ)) (u : Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ F v i) u (Pi.single j 1)

theorem vecJacobian_def {s : ℕ} (F : (Fin s → ℝ) → (Fin s → ℝ)) (u : Fin s → ℝ) :
    vecJacobian F u = Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ F v i) u (Pi.single j 1) := by rfl

@[simp, grind =] theorem vecJacobian_apply {s : ℕ} (F : (Fin s → ℝ) → (Fin s → ℝ))
    (u : Fin s → ℝ) (i j : Fin s) :
    vecJacobian F u i j = fderiv ℝ (fun v ↦ F v i) u (Pi.single j 1) := by rfl

/-- Gradient vector $\nabla \mathcal{S}(u) = [\partial \mathcal{S}/\partial u_i]_i \in \mathbb{R}^s$
of a scalar function $\mathcal{S} : \mathbb{R}^s \to \mathbb{R}$ (`template.tex:508`). -/
def scalarGrad {s : ℕ} (S : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ fderiv ℝ S u (Pi.single i 1)

theorem scalarGrad_def {s : ℕ} (S : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) :
    scalarGrad S u = fun i ↦ fderiv ℝ S u (Pi.single i 1) := by rfl

@[simp, grind =] theorem scalarGrad_apply {s : ℕ} (S : (Fin s → ℝ) → ℝ)
    (u : Fin s → ℝ) (i : Fin s) :
    scalarGrad S u i = fderiv ℝ S u (Pi.single i 1) := by rfl

/-- Hessian matrix $[\partial^2 \mathcal{S}/\partial u_i \partial u_j]_{i,j}$ of a scalar function
$\mathcal{S} : \mathbb{R}^s \to \mathbb{R}$ (`template.tex:503`). -/
def scalarHessian {s : ℕ} (S : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  vecJacobian (scalarGrad S) u

theorem scalarHessian_def {s : ℕ} (S : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) :
    scalarHessian S u = vecJacobian (scalarGrad S) u := by rfl

@[simp, grind =] theorem scalarHessian_apply {s : ℕ} (S : (Fin s → ℝ) → ℝ)
    (u : Fin s → ℝ) (i j : Fin s) :
    scalarHessian S u i j = fderiv ℝ (fun v ↦ scalarGrad S v i) u (Pi.single j 1) := by rfl

/-- Entropy-Hessian flux-Jacobian symmetrization condition
$(\nabla^2 \mathcal{S})(DF) = [(\nabla^2 \mathcal{S})(DF)]^\top$ on $\mathcal{D} \subseteq
\mathbb{R}^s$ (`\label{eq:symmetrize}`, `template.tex:498-502`). -/
def IsEntropySymmetrized {s : ℕ} (𝒟 : Set (Fin s → ℝ)) (S : (Fin s → ℝ) → ℝ)
    (F : (Fin s → ℝ) → (Fin s → ℝ)) : Prop :=
  ∀ u ∈ 𝒟, (scalarHessian S u * vecJacobian F u)ᵀ = scalarHessian S u * vecJacobian F u

theorem isEntropySymmetrized_def {s : ℕ} (𝒟 : Set (Fin s → ℝ)) (S : (Fin s → ℝ) → ℝ)
    (F : (Fin s → ℝ) → (Fin s → ℝ)) :
    IsEntropySymmetrized 𝒟 S F =
      (∀ u ∈ 𝒟, (scalarHessian S u * vecJacobian F u)ᵀ = scalarHessian S u * vecJacobian F u) :=
  by rfl

@[simp, grind =] theorem isEntropySymmetrized_iff {s : ℕ} (𝒟 : Set (Fin s → ℝ))
    (S : (Fin s → ℝ) → ℝ) (F : (Fin s → ℝ) → (Fin s → ℝ)) :
    IsEntropySymmetrized 𝒟 S F ↔
      ∀ u ∈ 𝒟, (scalarHessian S u * vecJacobian F u)ᵀ = scalarHessian S u * vecJacobian F u :=
  by rfl

/-- Entropy-flux compatibility condition $\nabla \mathcal{G}(u) = DF(u)^\top \bm{\mathcal{W}}(u)$
on $\mathcal{D} \subseteq \mathbb{R}^s$ (`\label{eq:entropy_flux}`, `template.tex:505-507`). -/
def IsEntropyFlux {s : ℕ} (𝒟 : Set (Fin s → ℝ)) (W : (Fin s → ℝ) → (Fin s → ℝ))
    (F : (Fin s → ℝ) → (Fin s → ℝ)) (G : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ u ∈ 𝒟, scalarGrad G u = (vecJacobian F u)ᵀ *ᵥ W u

theorem isEntropyFlux_def {s : ℕ} (𝒟 : Set (Fin s → ℝ)) (W : (Fin s → ℝ) → (Fin s → ℝ))
    (F : (Fin s → ℝ) → (Fin s → ℝ)) (G : (Fin s → ℝ) → ℝ) :
    IsEntropyFlux 𝒟 W F G = (∀ u ∈ 𝒟, scalarGrad G u = (vecJacobian F u)ᵀ *ᵥ W u) := by rfl

@[simp, grind =] theorem isEntropyFlux_iff {s : ℕ} (𝒟 : Set (Fin s → ℝ))
    (W : (Fin s → ℝ) → (Fin s → ℝ)) (F : (Fin s → ℝ) → (Fin s → ℝ)) (G : (Fin s → ℝ) → ℝ) :
    IsEntropyFlux 𝒟 W F G ↔ ∀ u ∈ 𝒟, scalarGrad G u = (vecJacobian F u)ᵀ *ᵥ W u := by rfl

/-- Extract the $s$-component state vector at node/element index $q$ from a compound vector
(`template.tex:533-535`, `template.tex:578-581`). -/
def nodalSlice {m s : ℕ} (v : Fin m × Fin s → ℝ) (q : Fin m) : Fin s → ℝ :=
  fun c ↦ v (q, c)

theorem nodalSlice_def {m s : ℕ} (v : Fin m × Fin s → ℝ) (q : Fin m) :
    nodalSlice v q = fun c ↦ v (q, c) := by rfl

@[simp, grind =] theorem nodalSlice_apply {m s : ℕ} (v : Fin m × Fin s → ℝ)
    (q : Fin m) (c : Fin s) :
    nodalSlice v q c = v (q, c) := by rfl

/-- Apply a pointwise state transformation $\Phi : \mathbb{R}^s \to \mathbb{R}^s$ node-by-node to a
compound vector (`template.tex:537-540`, `template.tex:595-598`). -/
def liftNodeMap {m s : ℕ} (Φ : (Fin s → ℝ) → (Fin s → ℝ)) (v : Fin m × Fin s → ℝ) :
    Fin m × Fin s → ℝ :=
  fun qc ↦ Φ (nodalSlice v qc.1) qc.2

theorem liftNodeMap_def {m s : ℕ} (Φ : (Fin s → ℝ) → (Fin s → ℝ)) (v : Fin m × Fin s → ℝ) :
    liftNodeMap Φ v = fun qc ↦ Φ (nodalSlice v qc.1) qc.2 := by rfl

@[simp, grind =] theorem liftNodeMap_apply {m s : ℕ} (Φ : (Fin s → ℝ) → (Fin s → ℝ))
    (v : Fin m × Fin s → ℝ) (q : Fin m) (c : Fin s) :
    liftNodeMap Φ v (q, c) = Φ (nodalSlice v q) c := by rfl

@[simp, grind =] theorem nodalSlice_liftNodeMap {m s : ℕ} (Φ : (Fin s → ℝ) → (Fin s → ℝ))
    (v : Fin m × Fin s → ℝ) (q : Fin m) :
    nodalSlice (liftNodeMap Φ v) q = Φ (nodalSlice v q) := by rfl

/-- Sequential flattening equivalence $(\mathrm{Fin}\, m \times \mathrm{Fin}\, s \to \mathbb{R})
\simeq_\mathbb{R} (\mathrm{Fin}(m \cdot s) \to \mathbb{R})$ placing the $s$ components at index $q$
at contiguous positions $s q + c$ (`template.tex:533-535`, `template.tex:578-581`). -/
def seqFlatten {m s : ℕ} : (Fin m × Fin s → ℝ) ≃ₗ[ℝ] (Fin (m * s) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm

theorem seqFlatten_def {m s : ℕ} :
    (seqFlatten : (Fin m × Fin s → ℝ) ≃ₗ[ℝ] (Fin (m * s) → ℝ)) =
      LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm := by rfl

@[simp, grind =] theorem seqFlatten_apply_finProdFinEquiv {m s : ℕ} (v : Fin m × Fin s → ℝ)
    (q : Fin m) (c : Fin s) :
    seqFlatten v (finProdFinEquiv (q, c)) = v (q, c) := by
  simp [seqFlatten]

/-- Kronecker-product system prolongation operator
$\overline{\mathsf{P}}_k = \mathsf{P}_k \otimes \mathsf{I}_s$ (`template.tex:585-589`). -/
def sysProlongation {n_q K : ℕ} (s : ℕ) (P_k : Matrix (Fin n_q) (Fin K) ℝ) :
    Matrix (Fin n_q × Fin s) (Fin K × Fin s) ℝ :=
  Matrix.kroneckerMap (· * ·) P_k (1 : Matrix (Fin s) (Fin s) ℝ)

theorem sysProlongation_def {n_q K : ℕ} (s : ℕ) (P_k : Matrix (Fin n_q) (Fin K) ℝ) :
    sysProlongation s P_k = Matrix.kroneckerMap (· * ·) P_k (1 : Matrix (Fin s) (Fin s) ℝ) := by rfl

@[simp, grind =] theorem sysProlongation_apply {n_q K : ℕ} (s : ℕ)
    (P_k : Matrix (Fin n_q) (Fin K) ℝ) (qc : Fin n_q × Fin s) (νd : Fin K × Fin s) :
    sysProlongation s P_k qc νd = P_k qc.1 νd.1 * (if qc.2 = νd.2 then 1 else 0) := by
  simp [sysProlongation, Matrix.kroneckerMap, Matrix.one_apply]

/-- Kronecker-product system norm matrix
$\overline{\mathsf{H}}_k = \mathsf{H}_k \otimes \mathsf{I}_s$ (`template.tex:600-603`). -/
def sysNormMatrix {n_q : ℕ} (s : ℕ) (H_k : Matrix (Fin n_q) (Fin n_q) ℝ) :
    Matrix (Fin n_q × Fin s) (Fin n_q × Fin s) ℝ :=
  Matrix.kroneckerMap (· * ·) H_k (1 : Matrix (Fin s) (Fin s) ℝ)

theorem sysNormMatrix_def {n_q : ℕ} (s : ℕ) (H_k : Matrix (Fin n_q) (Fin n_q) ℝ) :
    sysNormMatrix s H_k = Matrix.kroneckerMap (· * ·) H_k (1 : Matrix (Fin s) (Fin s) ℝ) := by rfl

@[simp, grind =] theorem sysNormMatrix_apply {n_q : ℕ} (s : ℕ)
    (H_k : Matrix (Fin n_q) (Fin n_q) ℝ) (qc rd : Fin n_q × Fin s) :
    sysNormMatrix s H_k qc rd = H_k qc.1 rd.1 * (if qc.2 = rd.2 then 1 else 0) := by
  simp [sysNormMatrix, Matrix.kroneckerMap, Matrix.one_apply]

/-- Entropy-conservative diagonal-norm SBP spatial discretization on admissible states
$\mathcal{D} \subseteq \mathbb{R}^s$ (`\label{def:entropy_dis}`, `\label{eq:ent_cons_cond}`,
`template.tex:543-547`). -/
def IsEntropyConservativeSBP {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) : Prop :=
  (∀ k q, 0 < w_quad k q) ∧
    ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
      ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k) = 0

theorem isEntropyConservativeSBP_def {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) :
    IsEntropyConservativeSBP w_quad 𝒟 W_ent r = ((∀ k q, 0 < w_quad k q) ∧
      ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
        ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k) = 0) := by rfl

@[simp, grind =] theorem isEntropyConservativeSBP_iff {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) :
    IsEntropyConservativeSBP w_quad 𝒟 W_ent r ↔ (∀ k q, 0 < w_quad k q) ∧
      ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
        ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k) = 0 := by rfl

/-- Entropy-stable diagonal-norm SBP spatial discretization on admissible states
$\mathcal{D} \subseteq \mathbb{R}^s$ (`\label{def:entropy_dis}`, `\label{eq:ent_stable_cond}`,
`template.tex:548-552`). -/
def IsEntropyStableSBP {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) : Prop :=
  (∀ k q, 0 < w_quad k q) ∧
    ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
      0 ≤ ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k)

theorem isEntropyStableSBP_def {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) :
    IsEntropyStableSBP w_quad 𝒟 W_ent r = ((∀ k q, 0 < w_quad k q) ∧
      ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
        0 ≤ ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k)) := by rfl

@[simp, grind =] theorem isEntropyStableSBP_iff {K s : ℕ} {n_q : Fin K → ℕ}
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ) (𝒟 : Set (Fin s → ℝ))
    (W_ent : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ)) :
    IsEntropyStableSBP w_quad 𝒟 W_ent r ↔ (∀ k q, 0 < w_quad k q) ∧
      ∀ u : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ, (∀ k q, nodalSlice (u k) q ∈ 𝒟) →
        0 ≤ ∑ k : Fin K, liftNodeMap W_ent (u k) ⬝ᵥ
          (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ r u k) := by rfl

/-- Prolonged compound entropy variables $\bm{w}_k(\tilde{\bm{w}}) = \overline{\mathsf{P}}_k
\tilde{\bm{w}}$ on element $k$ (`template.tex:585-588`). -/
def prolongedEntropyVec {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (wtilde : Fin K × Fin s → ℝ) (k : Fin K) : Fin (n_q k) × Fin s → ℝ :=
  sysProlongation s (P k) *ᵥ wtilde

theorem prolongedEntropyVec_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (wtilde : Fin K × Fin s → ℝ) (k : Fin K) :
    prolongedEntropyVec P wtilde k = sysProlongation s (P k) *ᵥ wtilde := by rfl

/-- Prolonged entropy vector $\bm{w}_{k,q}(\tilde{\bm{w}}) = \sum_{\nu=1}^K (\mathsf{P}_k)_{q\nu}
\tilde{\bm{w}}_\nu \in \mathbb{R}^s$ at node $q$ of element $k$ (`template.tex:590-593`). -/
def prolongedEntropyNode {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (wtilde : Fin K × Fin s → ℝ) (k : Fin K) (q : Fin (n_q k)) : Fin s → ℝ :=
  nodalSlice (prolongedEntropyVec P wtilde k) q

theorem prolongedEntropyNode_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (wtilde : Fin K × Fin s → ℝ) (k : Fin K) (q : Fin (n_q k)) :
    prolongedEntropyNode P wtilde k q = nodalSlice (prolongedEntropyVec P wtilde k) q := by rfl

/-- Compound conservative variables $\bm{u}_k(\tilde{\bm{w}})$ evaluated from the prolonged entropy
variables via $w \mapsto \bm{\mathcal{U}}(w)$ (`template.tex:595-598`). -/
def prolongedConsVec {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ)) (wtilde : Fin K × Fin s → ℝ) (k : Fin K) :
    Fin (n_q k) × Fin s → ℝ :=
  liftNodeMap U_of_W (prolongedEntropyVec P wtilde k)

theorem prolongedConsVec_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ)) (wtilde : Fin K × Fin s → ℝ) (k : Fin K) :
    prolongedConsVec P U_of_W wtilde k =
      liftNodeMap U_of_W (prolongedEntropyVec P wtilde k) := by rfl

@[simp, grind =] theorem nodalSlice_prolongedConsVec {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ)) (wtilde : Fin K × Fin s → ℝ)
    (k : Fin K) (q : Fin (n_q k)) :
    nodalSlice (prolongedConsVec P U_of_W wtilde k) q =
      U_of_W (prolongedEntropyNode P wtilde k q) := by rfl

/-- Semi-discrete nonlinear DGD residual
$\sum_{k=1}^K \overline{\mathsf{P}}_k^\top \overline{\mathsf{H}}_k
\bigl[\dot{\bm{u}}_k + \bm{r}_k(\bm{u}(\tilde{\bm{w}}))\bigr]$
(`\label{eq:DGD_entstable}`, `template.tex:601-604`). -/
def dgdSemidiscreteResidual {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) (du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) :
    Fin K × Fin s → ℝ :=
  ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
    (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
      (du_dt k + r (prolongedConsVec P U_of_W wtilde) k))

theorem dgdSemidiscreteResidual_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) (du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) :
    dgdSemidiscreteResidual P w_quad U_of_W r wtilde du_dt =
      ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (du_dt k + r (prolongedConsVec P U_of_W wtilde) k)) := by rfl

/-- Predicate that $\tilde{\bm{w}}(\tau)$ satisfies the nonlinear DGD semi-discretization at time
$t$ with nodal conservative-variable time derivatives $\dot{\bm{u}}_k$
(`\label{eq:DGD_entstable}`, `template.tex:601-604`). -/
def IsDGDSemidiscreteSol {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : ℝ → Fin K × Fin s → ℝ)
    (du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) (t : ℝ) : Prop :=
  (∀ k, HasDerivAt (fun τ ↦ prolongedConsVec P U_of_W (wtilde τ) k) (du_dt k) t) ∧
    dgdSemidiscreteResidual P w_quad U_of_W r (wtilde t) du_dt = 0

theorem isDGDSemidiscreteSol_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : ℝ → Fin K × Fin s → ℝ)
    (du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) (t : ℝ) :
    IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t =
      ((∀ k, HasDerivAt (fun τ ↦ prolongedConsVec P U_of_W (wtilde τ) k) (du_dt k) t) ∧
        dgdSemidiscreteResidual P w_quad U_of_W r (wtilde t) du_dt = 0) := by rfl

@[simp, grind =] theorem isDGDSemidiscreteSol_iff {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : ℝ → Fin K × Fin s → ℝ)
    (du_dt : ∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) (t : ℝ) :
    IsDGDSemidiscreteSol P w_quad U_of_W r wtilde du_dt t ↔
      (∀ k, HasDerivAt (fun τ ↦ prolongedConsVec P U_of_W (wtilde τ) k) (du_dt k) t) ∧
        dgdSemidiscreteResidual P w_quad U_of_W r (wtilde t) du_dt = 0 := by rfl

/-- Global integrated discrete entropy
$S(\tilde{\bm{w}}) = \sum_{k=1}^K \sum_{q=1}^{n_q} (\mathsf{H}_k)_{qq}
\mathcal{S}(\bm{\mathcal{U}}(\bm{w}_{k,q}(\tilde{\bm{w}})))$
(`\label{eq:total_entropy}`, `template.tex:669-671`). -/
def dgdGlobalEntropy {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (S_ent : (Fin s → ℝ) → ℝ) (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ q : Fin (n_q k), w_quad k q * S_ent (U_of_W (prolongedEntropyNode P wtilde k q))

theorem dgdGlobalEntropy_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (S_ent : (Fin s → ℝ) → ℝ) (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) :
    dgdGlobalEntropy P w_quad S_ent U_of_W wtilde =
      ∑ k : Fin K, ∑ q : Fin (n_q k),
        w_quad k q * S_ent (U_of_W (prolongedEntropyNode P wtilde k q)) := by rfl

/-- Spatial entropy dissipation rate
$R(\tilde{\bm{w}}) = \sum_{k=1}^K \tilde{\bm{w}}^\top \overline{\mathsf{P}}_k^\top
\overline{\mathsf{H}}_k \bm{r}_k(\tilde{\bm{w}})$ (`template.tex:673-675`). -/
def dgdSpatialEntropyRate {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) : ℝ :=
  ∑ k : Fin K, wtilde ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
    (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
      r (prolongedConsVec P U_of_W wtilde) k))

theorem dgdSpatialEntropyRate_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (wtilde : Fin K × Fin s → ℝ) :
    dgdSpatialEntropyRate P w_quad U_of_W r wtilde =
      ∑ k : Fin K, wtilde ⬝ᵥ ((sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          r (prolongedConsVec P U_of_W wtilde) k)) := by rfl

/-- Arithmetic midpoint $\tilde{\bm{w}}^{n + 1/2} = \frac{1}{2}\tilde{\bm{w}}^* +
\frac{1}{2}\tilde{\bm{w}}^n$ (`template.tex:652-654`). -/
def midpointState {α : Type*} [AddCommGroup α] [Module ℝ α] (wStar wn : α) : α :=
  (2⁻¹ : ℝ) • wStar + (2⁻¹ : ℝ) • wn

theorem midpointState_def {α : Type*} [AddCommGroup α] [Module ℝ α] (wStar wn : α) :
    midpointState wStar wn = (2⁻¹ : ℝ) • wStar + (2⁻¹ : ℝ) • wn := by rfl

/-- Implicit-midpoint DGD nonlinear residual
$\sum_{k=1}^K \overline{\mathsf{P}}_k^\top \overline{\mathsf{H}}_k
\bigl[\bm{u}_k(\tilde{\bm{w}}^*) - \bm{u}_k(\tilde{\bm{w}}^n) + \Delta t\,
\bm{r}_k(\tilde{\bm{w}}^{n+1/2})\bigr]$ (`\label{eq:DGD_midpoint}`, `template.tex:648-654`). -/
def dgdMidpointResidual {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) : Fin K × Fin s → ℝ :=
  ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
    (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
      (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k +
        dt • r (prolongedConsVec P U_of_W (midpointState wStar wn)) k))

theorem dgdMidpointResidual_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) :
    dgdMidpointResidual P w_quad U_of_W r dt wn wStar =
      ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k +
            dt • r (prolongedConsVec P U_of_W (midpointState wStar wn)) k)) := by rfl

/-- Relaxation Runge–Kutta (RRK) state update
$\tilde{\bm{w}}^{n+1}_\beta = \tilde{\bm{w}}^n + \beta(\tilde{\bm{w}}^* - \tilde{\bm{w}}^n)$
(`\label{eq:RRK_update}`, `template.tex:665-667`). -/
def rrkUpdate {α : Type*} [AddCommGroup α] [Module ℝ α] (wn wStar : α) (β : ℝ) : α :=
  wn + β • (wStar - wn)

theorem rrkUpdate_def {α : Type*} [AddCommGroup α] [Module ℝ α] (wn wStar : α) (β : ℝ) :
    rrkUpdate wn wStar β = wn + β • (wStar - wn) := by rfl

@[simp, grind =] theorem rrkUpdate_zero {α : Type*} [AddCommGroup α] [Module ℝ α] (wn wStar : α) :
    rrkUpdate wn wStar 0 = wn := by simp [rrkUpdate]

@[simp, grind =] theorem rrkUpdate_one {α : Type*} [AddCommGroup α] [Module ℝ α] (wn wStar : α) :
    rrkUpdate wn wStar 1 = wStar := by simp [rrkUpdate]

/-- Scalar relaxation residual
$S(\tilde{\bm{w}}^{n+1}_\beta) - S(\tilde{\bm{w}}^n) + \beta \Delta t\,
R(\tilde{\bm{w}}^{n+1/2})$ (`\label{eq:RRK_residual}`, `template.tex:677-679`). -/
def rrkResidual {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (S_ent : (Fin s → ℝ) → ℝ) (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) (β : ℝ) : ℝ :=
  dgdGlobalEntropy P w_quad S_ent U_of_W (rrkUpdate wn wStar β) -
    dgdGlobalEntropy P w_quad S_ent U_of_W wn +
    β * dt * dgdSpatialEntropyRate P w_quad U_of_W r (midpointState wStar wn)

theorem rrkResidual_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (S_ent : (Fin s → ℝ) → ℝ) (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) (β : ℝ) :
    rrkResidual P w_quad S_ent U_of_W r dt wn wStar β =
      dgdGlobalEntropy P w_quad S_ent U_of_W (rrkUpdate wn wStar β) -
        dgdGlobalEntropy P w_quad S_ent U_of_W wn +
        β * dt * dgdSpatialEntropyRate P w_quad U_of_W r (midpointState wStar wn) := by rfl

/-- Coupled nonlinear residual of the forward-Euler DGD step
$\sum_{k=1}^K \overline{\mathsf{P}}_k^\top \overline{\mathsf{H}}_k
\bigl[\bm{u}_k(\tilde{\bm{w}}^*) - \bm{u}_k(\tilde{\bm{w}}^n) + \Delta t\,
\bm{r}_k(\tilde{\bm{w}}^n)\bigr]$ (`\label{remark:explicit}`, `template.tex:682-688`). -/
def dgdForwardEulerResidual {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) : Fin K × Fin s → ℝ :=
  ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
    (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
      (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k +
        dt • r (prolongedConsVec P U_of_W wn) k))

theorem dgdForwardEulerResidual_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (U_of_W : (Fin s → ℝ) → (Fin s → ℝ))
    (r : (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ) → (∀ k : Fin K, Fin (n_q k) × Fin s → ℝ))
    (dt : ℝ) (wn wStar : Fin K × Fin s → ℝ) :
    dgdForwardEulerResidual P w_quad U_of_W r dt wn wStar =
      ∑ k : Fin K, (sysProlongation s (P k))ᵀ *ᵥ
        (sysNormMatrix s (Matrix.diagonal (w_quad k)) *ᵥ
          (prolongedConsVec P U_of_W wStar k - prolongedConsVec P U_of_W wn k +
            dt • r (prolongedConsVec P U_of_W wn) k)) := by rfl

/-- Global linearized temporal Jacobian
$\tilde{\mathsf{M}} = \sum_{k=1}^K \overline{\mathsf{P}}_k^\top \overline{\mathsf{H}}_k
(\partial \bm{u}_k/\partial \bm{w}_k) \overline{\mathsf{P}}_k$ (`template.tex:880-885`). -/
def dgdMassJacobian {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (du_dw : ∀ k : Fin K, Matrix (Fin (n_q k) × Fin s) (Fin (n_q k) × Fin s) ℝ) :
    Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ :=
  ∑ k : Fin K, (sysProlongation s (P k))ᵀ * sysNormMatrix s (Matrix.diagonal (w_quad k)) *
    du_dw k * sysProlongation s (P k)

theorem dgdMassJacobian_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (w_quad : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (du_dw : ∀ k : Fin K, Matrix (Fin (n_q k) × Fin s) (Fin (n_q k) × Fin s) ℝ) :
    dgdMassJacobian P w_quad du_dw =
      ∑ k : Fin K, (sysProlongation s (P k))ᵀ * sysNormMatrix s (Matrix.diagonal (w_quad k)) *
        du_dw k * sysProlongation s (P k) := by rfl

/-- Global linearized spatial Jacobian
$\tilde{\mathsf{J}} = \sum_{k=1}^K \overline{\mathsf{P}}_k^\top \overline{\mathsf{H}}_k
(\partial \bm{r}_k/\partial \bm{w}_k) \overline{\mathsf{P}}_k$ (with $\overline{\mathsf{H}}_k$
factored into or out of the element residual derivative; here parameterized by the weighted element
spatial Jacobian $\mathsf{J}_{\mathrm{elem}, k}$ matching `template.tex:602, 880-885`). -/
def dgdSpatialJacobian {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (dr_dw : ∀ k : Fin K, Matrix (Fin (n_q k) × Fin s) (Fin (n_q k) × Fin s) ℝ) :
    Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ :=
  ∑ k : Fin K, (sysProlongation s (P k))ᵀ * dr_dw k * sysProlongation s (P k)

theorem dgdSpatialJacobian_def {K s : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (dr_dw : ∀ k : Fin K, Matrix (Fin (n_q k) × Fin s) (Fin (n_q k) × Fin s) ℝ) :
    dgdSpatialJacobian P dr_dw =
      ∑ k : Fin K, (sysProlongation s (P k))ᵀ * dr_dw k * sysProlongation s (P k) := by rfl

/-- Linearized DGD state-evolution operator $\tilde{\mathsf{A}} = -\tilde{\mathsf{M}}^{-1}
\tilde{\mathsf{J}}$ (`template.tex:876-880`). -/
def dgdLinearizedMatrix {K s : ℕ}
    (Mtilde Jtilde : Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ) :
    Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ :=
  -(Mtilde⁻¹ * Jtilde)

theorem dgdLinearizedMatrix_def {K s : ℕ}
    (Mtilde Jtilde : Matrix (Fin K × Fin s) (Fin K × Fin s) ℝ) :
    dgdLinearizedMatrix Mtilde Jtilde = -(Mtilde⁻¹ * Jtilde) := by rfl

/-! ### 4. Iterative Graph-Theoretic Stencil Construction (§5.1) -/

/-- Face-adjacent elements $F(A) = \bigcup_{v \in A} N_G(v)$ of a finite element set $A$ in the
mesh dual graph $G$ (`template.tex:708-711`). -/
def faceNeighbors {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (A : Finset (Fin K)) : Finset (Fin K) :=
  A.biUnion fun v ↦ G.neighborFinset v

theorem faceNeighbors_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (A : Finset (Fin K)) :
    faceNeighbors G A = A.biUnion fun v ↦ G.neighborFinset v := by rfl

/-- Recursive element-patch sequence $N_k^0 = \{k\}$, $N_k^{j+1} = N_k^j \cup F(N_k^j)$
(`template.tex:705-710`). -/
def stencilIter {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj] (k : Fin K) :
    ℕ → Finset (Fin K)
  | 0 => {k}
  | j + 1 => stencilIter G k j ∪ faceNeighbors G (stencilIter G k j)

@[simp, grind =] theorem stencilIter_zero {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) :
    stencilIter G k 0 = {k} := by rfl

@[simp, grind =] theorem stencilIter_succ {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) (j : ℕ) :
    stencilIter G k (j + 1) = stencilIter G k j ∪ faceNeighbors G (stencilIter G k j) := by rfl

/-- Stopped iterative stencil $N_k = N_k^j$ for the smallest $j$ with $|N_k^j| \ge n_p$, or the
saturated connected component $N_k^K$ if no such $j$ exists (`template.tex:712`,
`\label{fig:patch}`). -/
def graphStencilFinset {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (n_p : ℕ) (k : Fin K) : Finset (Fin K) :=
  by
    classical
    exact if h : ∃ j, n_p ≤ (stencilIter G k j).card
      then stencilIter G k (Nat.find h)
      else stencilIter G k K

theorem graphStencilFinset_def {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (n_p : ℕ) (k : Fin K) :
    graphStencilFinset G n_p k = (by
      classical
      exact if h : ∃ j, n_p ≤ (stencilIter G k j).card
        then stencilIter G k (Nat.find h)
        else stencilIter G k K) := by rfl

end Papers.arxiv_2103_03826
