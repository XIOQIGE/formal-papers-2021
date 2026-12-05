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

public import Papers.arxiv_2103_03826.SBPRelation

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# DGD Basis Functions, Minimum-Norm Prolongation, Advection Weak Form, and Graph Stencils

Formalization of the discontinuous Galerkin difference (DGD) basis construction, constrained
minimum-Frobenius-norm prolongation characterization, linear-advection integral-to-matrix weak
formulation, global operator sparsity and off-diagonal mass coupling, and iterative face-adjacency
graph stencil generation from `arXiv:2103.03826v1`:
- Stencil support, Kronecker-delta interpolation in the square unisolvent regime ($n_k = n_p$),
  least-squares normal-equation exactness on $\mathbb{P}_p(\mathbb{R}^d)$ when $n_k \ge n_p$, and
  1D odd-degree ($p = 1$, non-interpolatory) versus even-degree ($p = 2$, interpolatory) benchmarks
  on a symmetric three-element stencil (`\label{GDmethod}`, `\label{sec:basis}`,
  `\label{eq:localinterp}`, `\label{eq:basis_general}`, `\label{eq:ploybasis}`,
  `\label{eq:basis_coeff}`, `\label{eq:csolution}`, `\label{fig:dgd_basis}`).
- Direct polynomial-exactness constraint $\mathsf{P}_k \mathsf{Z}_k^\top \tilde{\mathsf{V}}_k =
  \mathsf{V}_k$, orthogonal Frobenius-norm decomposition, and unique minimum-Frobenius-norm
  characterization of the prolongation matrix $\mathsf{P}_k$ (`\label{eq:s22localinterp}`,
  `\label{eq:psolution}`, `\label{rmk:prolong_direct}`, `\label{eq:prolong_direct}`).
- Equivalence between the element-integral DGD weak formulation and the assembled matrix weak
  formulation of 2D constant-coefficient linear advection, common-stencil sparsity of
  $\tilde{\mathsf{H}}, \tilde{\mathsf{Q}}_\mu, \tilde{\mathsf{E}}_\mu$, and non-diagonal mass
  coupling across distinct elements (`\label{sec:DGD_linear_advection}`, `\label{eq:weakform}`,
  `\label{eq:dis_weak_GD}`, `\label{entries}`).
- Monotonicity, finite-step stabilization, minimal stopping characterization, and Figure 2
  triangular-patch cardinality benchmarks ($p = 0, 1, 2$) for the recursive face-neighbor graph
  stencil construction (`\label{sec:results}`, `\label{fig:patch}`).

## Main declarations

- `Papers.«arxiv-2103.03826».dgdLocalBasisPoly_eq_zero_of_notMem_range`,
  `dgdLocalBasisPoly_apply_stencil`, `dgdLocalInterpPoly_eq_sum_stencil`,
  `centroidVandermonde_mul_dgdCoeffMatrix`, `dgdCoeffMatrix_unique_of_mul_eq_one`,
  `evalMvPoly_dgdStencilBasisPoly_centroid`, `evalMvPoly_dgdLocalInterpPoly_centroid`,
  `dgdCoeffMatrix_mul_centroidVandermonde`, `dgdLocalInterpPoly_basis`,
  `dgdLocalInterpPoly_mvNodalEval_eq`.
- `Papers.«arxiv-2103.03826».monomialBasis1D`, `symCentroids1D`,
  `isUnit_gram_symCentroids1D_deg1`, `evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center`,
  `evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center_ne_one`,
  `evalMvPoly_dgdStencilBasisPoly_sym1D_deg2`.
- `Papers.«arxiv-2103.03826».stencilExtract_mul_transpose`,
  `prolongationMatrix_mul_transpose_stencilExtract_mul_vandermonde`, `frobeniusNormSq_eq_trace`,
  `frobeniusNormSq_nonneg`, `frobeniusNormSq_eq_zero_iff`,
  `frobeniusNormSq_decomp_of_prolong_direct`, `frobeniusNormSq_prolongationMatrix_le`,
  `eq_prolongationMatrix_iff_frobeniusNormSq_le`.
- `Papers.«arxiv-2103.03826».dgdAdvectionIntegralWeakTerm2D_eq_dgdAdvectionWeakTerm2D`,
  `forall_dgdAdvectionIntegralWeakTerm2D_eq_zero_iff`,
  `dgdMassMatrix_eq_zero_of_not_common_stencil`,
  `dgdStiffnessMatrix_eq_zero_of_not_common_stencil`,
  `dgdBoundaryMatrix_eq_zero_of_not_common_stencil`, `uniformElem1D`,
  `dgdMassMatrix_uniformElem1D_deg1_offDiag`, `dgdMassMatrix_uniformElem1D_deg1_offDiag_ne_zero`.
- `Papers.«arxiv-2103.03826».mem_faceNeighbors_iff`, `mem_stencilIter_self`, `stencilIter_mono`,
  `stencilIter_eq_of_eq`, `stencilIter_stabilizes`, `graphStencilFinset_eq_first_ge`,
  `card_graphStencilFinset_ge`, `fig2PatchGraph`, `graphStencilFinset_fig2Patch_deg0`,
  `card_graphStencilFinset_fig2Patch_deg1`, `card_graphStencilFinset_fig2Patch_deg2`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{GDmethod}`, `\label{sec:basis}`, `\label{eq:localinterp}`, `\label{eq:basis_general}`,
  `\label{eq:ploybasis}`, `\label{eq:basis_coeff}`, `\label{eq:csolution}`,
  `\label{fig:dgd_basis}`, `\label{eq:s22localinterp}`, `\label{eq:psolution}`,
  `\label{rmk:prolong_direct}`, `\label{eq:prolong_direct}`, `\label{sec:DGD_linear_advection}`,
  `\label{eq:weakform}`, `\label{eq:dis_weak_GD}`, `\label{entries}`, `\label{sec:results}`,
  `\label{fig:patch}`.
-/

public section

namespace Papers.arxiv_2103_03826

/-- Dual face-adjacency graph of a 10-triangle interior patch centered at triangle `0`, with three
first-ring neighbors `1, 2, 3` and six second-ring triangles `4..9` (`\label{fig:patch}`,
`template.tex:712, 718-728`). -/
def fig2PatchGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (u = 3 ∧ (v = 8 ∨ v = 9)) ∨
    (u = 5 ∧ v = 6) ∨ (u = 7 ∧ v = 8) ∨ (u = 9 ∧ v = 4)

@[simp] theorem fig2PatchGraph_adj (u v : Fin 10) :
    fig2PatchGraph.Adj u v ↔ u ≠ v ∧ (
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
        (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (u = 3 ∧ (v = 8 ∨ v = 9)) ∨
        (u = 5 ∧ v = 6) ∨ (u = 7 ∧ v = 8) ∨ (u = 9 ∧ v = 4)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
        (v = 1 ∧ (u = 4 ∨ u = 5)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)) ∨ (v = 3 ∧ (u = 8 ∨ u = 9)) ∨
        (v = 5 ∧ u = 6) ∨ (v = 7 ∧ u = 8) ∨ (v = 9 ∧ u = 4))) := by rfl

instance instDecidableRelFig2PatchGraphAdj : DecidableRel fig2PatchGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2PatchGraph_adj u v)

noncomputable section

open MeasureTheory NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. DGD Basis Functions, Interpolation vs. Least Squares, and Exactness (§2.1) -/

/-- A global DGD basis polynomial $\phi_\mu|_{\Omega_k}$ vanishes identically on element $k$ when
$\mu$ is outside the element stencil $N_k$ (`\label{eq:localinterp}`, `template.tex:145-152`). -/
theorem dgdLocalBasisPoly_eq_zero_of_notMem_range {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    {μ : Fin K} (hμ : μ ∉ Set.range ν) :
    dgdLocalBasisPoly b xtilde ν μ = 0 := by
  rw [dgdLocalBasisPoly_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [show μ ≠ ν i from fun h ↦ hμ ⟨i, h.symm⟩]

/-- For an injective stencil map $\nu : \mathrm{Fin}\, n_k \to \mathrm{Fin}\, K$, the local DGD
basis polynomial for element $\nu_i$ equals the $i$-th stencil basis polynomial
$\phi_{\nu_i}|_{\Omega_k}$ (`\label{eq:localinterp}`, `\label{eq:basis_general}`,
`template.tex:148-159`). -/
theorem dgdLocalBasisPoly_apply_stencil {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) {ν : Fin n_k → Fin K}
    (hν : Function.Injective ν) (i : Fin n_k) :
    dgdLocalBasisPoly b xtilde ν (ν i) = dgdStencilBasisPoly b xtilde ν i := by
  rw [dgdLocalBasisPoly_def, Finset.sum_eq_single i]
  · simp
  · intro m _ hm; simp [show ν i ≠ ν m from fun h ↦ hm (hν h.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Reduction of the global DGD expansion $\sum_{\mu=1}^K \tilde{u}_\mu \phi_\mu|_{\Omega_k}$ to
the element stencil sum $\sum_{i=1}^{n_k} \tilde{u}_{\nu_i} \phi_{\nu_i}|_{\Omega_k}$
(`\label{eq:localinterp}`, `template.tex:148-152`). -/
theorem dgdLocalInterpPoly_eq_sum_stencil {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (utilde : Fin K → ℝ) :
    dgdLocalInterpPoly b xtilde ν utilde =
      ∑ i : Fin n_k, utilde (ν i) • dgdStencilBasisPoly b xtilde ν i := by
  rw [dgdLocalInterpPoly_def]
  simp_rw [dgdLocalBasisPoly_def, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Evaluating $\phi_{\nu_i}|_{\Omega_k}$ at stencil centroid $\tilde{\bm{x}}_{\nu_m}$ yields entry
$(m, i)$ of $\tilde{\mathsf{V}}_k \mathsf{C}_k$ (`\label{eq:ploybasis}`, `\label{eq:basis_coeff}`,
`template.tex:163-169`). -/
theorem evalMvPoly_dgdStencilBasisPoly_centroid_eq_mul_apply {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K) (i m : Fin n_k) :
    evalMvPoly (dgdStencilBasisPoly b xtilde ν i) (xtilde (ν m)) =
      (centroidVandermonde b xtilde ν * dgdCoeffMatrix b xtilde ν) m i := by
  rw [dgdStencilBasisPoly_def, evalMvPoly_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [evalMvPoly_smul, centroidVandermonde_apply, mul_comm]

/-- Left-inverse property $\mathsf{C}_k \tilde{\mathsf{V}}_k = \mathsf{I}_{n_p}$ of the
least-squares DGD coefficient matrix when $\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k$ is
invertible (`\label{eq:csolution}`, `template.tex:186-195`). -/
theorem dgdCoeffMatrix_mul_centroidVandermonde {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)) :
    dgdCoeffMatrix b xtilde ν * centroidVandermonde b xtilde ν = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunisolv
  rw [dgdCoeffMatrix_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Normal-equation identity $(\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k) \mathsf{C}_k =
\tilde{\mathsf{V}}_k^\top$ (`\label{eq:csolution}`, `template.tex:186-188`). -/
theorem gram_mul_dgdCoeffMatrix {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)) :
    ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν) *
      dgdCoeffMatrix b xtilde ν = (centroidVandermonde b xtilde ν)ᵀ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunisolv
  rw [dgdCoeffMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- In the square unisolvent regime ($n_k = n_p$, witnessed by $e : \mathrm{Fin}\, n_k \simeq \iota$
with invertible square Vandermonde matrix), $\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k$ is
invertible and $\tilde{\mathsf{V}}_k \mathsf{C}_k = \mathsf{I}_{n_k}$ (`\label{eq:basis_coeff}`,
`template.tex:167-183`). -/
theorem centroidVandermonde_mul_dgdCoeffMatrix {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (e : Fin n_k ≃ ι) (hV : IsUnit ((centroidVandermonde b xtilde ν).submatrix id e)) :
    IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν) ∧
      centroidVandermonde b xtilde ν * dgdCoeffMatrix b xtilde ν = 1 := by
  let V := centroidVandermonde b xtilde ν
  let Vs : Matrix (Fin n_k) (Fin n_k) ℝ := V.submatrix id e
  let E : Matrix (Fin n_k) ι ℝ := Matrix.of fun r j ↦ if e r = j then 1 else 0
  have hEEt : E * Eᵀ = 1 := by
    ext r s; simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e r)]
    · simp [e.injective.eq_iff, eq_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hm; exact absurd (Finset.mem_univ (e r)) hm
  have hEtE : Eᵀ * E = 1 := by
    ext i j; simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro r _ hr; simp [show e r ≠ i from fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])]
    · intro hm; exact absurd (Finset.mem_univ (e.symm i)) hm
  have hVsE : Vs * E = V := by
    ext r j; simp only [Vs, E, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp [V]
    · intro s _ hs; simp [show e s ≠ j from fun h ↦ hs (by rw [← h, Equiv.symm_apply_apply])]
    · intro hm; exact absurd (Finset.mem_univ (e.symm j)) hm
  have hVs_det : IsUnit Vs.det := (Matrix.isUnit_iff_isUnit_det Vs).1 hV
  have hVst_det : IsUnit Vsᵀ.det := by rwa [Matrix.det_transpose]
  have hVt : Vᵀ = Eᵀ * Vsᵀ := by rw [← hVsE, Matrix.transpose_mul]
  let Ginv : Matrix ι ι ℝ := Eᵀ * Vs⁻¹ * (Vsᵀ)⁻¹ * E
  have hG_left : Ginv * (Vᵀ * V) = 1 := by
    calc Ginv * (Vᵀ * V) = Eᵀ * Vs⁻¹ * (Vsᵀ)⁻¹ * (E * Eᵀ) * Vsᵀ * Vs * E := by
            rw [hVt, ← hVsE]; simp only [Ginv, Matrix.mul_assoc]
      _ = Eᵀ * Vs⁻¹ * ((Vsᵀ)⁻¹ * Vsᵀ) * Vs * E := by
            rw [hEEt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Eᵀ * (Vs⁻¹ * Vs) * E := by
            rw [Matrix.nonsing_inv_mul _ hVst_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hVs_det, Matrix.mul_one, hEtE]
  have hG_det : IsUnit (Vᵀ * V).det := by
    have hd := congrArg Matrix.det hG_left
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_of_dvd_one ⟨Ginv.det, hd.symm.trans (mul_comm _ _)⟩
  have hG_inv : (Vᵀ * V)⁻¹ = Ginv := by
    rw [← Matrix.one_mul (Vᵀ * V)⁻¹, ← hG_left, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hG_det, Matrix.mul_one]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 hG_det, ?_⟩
  rw [dgdCoeffMatrix_def]
  change V * ((Vᵀ * V)⁻¹ * Vᵀ) = 1
  rw [hG_inv, ← hVsE, Matrix.transpose_mul]
  calc (Vs * E) * ((Eᵀ * Vs⁻¹ * (Vsᵀ)⁻¹ * E) * (Eᵀ * Vsᵀ))
      = Vs * (E * Eᵀ) * Vs⁻¹ * (Vsᵀ)⁻¹ * (E * Eᵀ) * Vsᵀ := by simp only [Matrix.mul_assoc]
    _ = (Vs * Vs⁻¹) * ((Vsᵀ)⁻¹ * Vsᵀ) := by
          rw [hEEt, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hVs_det, Matrix.nonsing_inv_mul _ hVst_det, Matrix.one_mul]

/-- Uniqueness of the coefficient matrix solving
$\tilde{\mathsf{V}}_k \mathsf{C} = \mathsf{I}_{n_k}$ in the square unisolvent regime
(`\label{eq:basis_coeff}`, `template.tex:183`). -/
theorem dgdCoeffMatrix_unique_of_mul_eq_one {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (e : Fin n_k ≃ ι) (hV : IsUnit ((centroidVandermonde b xtilde ν).submatrix id e))
    (C : Matrix ι (Fin n_k) ℝ) :
    centroidVandermonde b xtilde ν * C = 1 ↔ C = dgdCoeffMatrix b xtilde ν := by
  obtain ⟨hunisolv, hVC⟩ := centroidVandermonde_mul_dgdCoeffMatrix e hV
  refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ hVC⟩
  rw [← Matrix.one_mul C, ← dgdCoeffMatrix_mul_centroidVandermonde hunisolv, Matrix.mul_assoc,
    hC, Matrix.mul_one]

/-- Kronecker-delta centroid interpolation $\phi_{\nu_i}(\tilde{\bm{x}}_{\nu_m}) = \delta_{im}$ in
the square unisolvent regime $n_k = n_p$ (`\label{eq:ploybasis}`, `template.tex:162-169`). -/
theorem evalMvPoly_dgdStencilBasisPoly_centroid {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (e : Fin n_k ≃ ι) (hV : IsUnit ((centroidVandermonde b xtilde ν).submatrix id e))
    (i m : Fin n_k) :
    evalMvPoly (dgdStencilBasisPoly b xtilde ν i) (xtilde (ν m)) = if i = m then 1 else 0 := by
  rw [evalMvPoly_dgdStencilBasisPoly_centroid_eq_mul_apply,
    (centroidVandermonde_mul_dgdCoeffMatrix e hV).2, Matrix.one_apply]
  by_cases h : i = m <;> simp [h, eq_comm]

/-- Exact centroid interpolation $\mathcal{U}_h|_{\Omega_k}(\tilde{\bm{x}}_{\nu_m}) =
\tilde{u}_{\nu_m}$ in the square unisolvent regime (`\label{eq:localinterp}`,
`\label{eq:ploybasis}`, `template.tex:148-169`). -/
theorem evalMvPoly_dgdLocalInterpPoly_centroid {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (e : Fin n_k ≃ ι) (hV : IsUnit ((centroidVandermonde b xtilde ν).submatrix id e))
    (utilde : Fin K → ℝ) (m : Fin n_k) :
    evalMvPoly (dgdLocalInterpPoly b xtilde ν utilde) (xtilde (ν m)) = utilde (ν m) := by
  rw [dgdLocalInterpPoly_eq_sum_stencil, evalMvPoly_sum]
  simp_rw [evalMvPoly_smul, evalMvPoly_dgdStencilBasisPoly_centroid e hV]
  simp

/-- Basis-element polynomial exactness: sampling any basis polynomial $\mathcal{V}_m$ at element
centroids reconstructs $\mathcal{V}_m$ identically under least-squares DGD interpolation
(`template.tex:189-196`). -/
theorem dgdLocalInterpPoly_basis {d K n_k p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    (m : ι) :
    dgdLocalInterpPoly b xtilde ν (fun μ ↦ evalMvPoly (b m).1 (xtilde μ)) = (b m).1 := by
  rw [dgdLocalInterpPoly_eq_sum_stencil]
  simp_rw [dgdStencilBasisPoly_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoeff : ∀ j : ι,
      (∑ i : Fin n_k, evalMvPoly (b m).1 (xtilde (ν i)) * dgdCoeffMatrix b xtilde ν j i) =
        if j = m then 1 else 0 := fun j ↦ by
    have hmul := congr_fun (congr_fun (dgdCoeffMatrix_mul_centroidVandermonde hunisolv) j) m
    simpa only [Matrix.mul_apply, centroidVandermonde_apply, Matrix.one_apply, mul_comm] using hmul
  simp [← Finset.sum_smul, hcoeff]

/-- Degree-$p$ polynomial exactness of least-squares DGD interpolation: for any
$P \in \mathbb{P}_p(\mathbb{R}^d)$, interpolating its centroid values recovers $P$ identically
(`\label{eq:csolution}`, `template.tex:189-197`). -/
theorem dgdLocalInterpPoly_mvNodalEval_eq {d K n_k p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    dgdLocalInterpPoly b xtilde ν (mvNodalEval xtilde P) = P := by
  let Psub : MvPolynomial.restrictTotalDegree (Fin d) ℝ p := ⟨P, hP⟩
  let c : ι → ℝ := b.repr Psub
  have hP_eq : P = ∑ m : ι, c m • (b m).1 := by
    have hval := congrArg Subtype.val (b.sum_repr Psub)
    rw [Submodule.coe_sum] at hval
    simpa only [Psub, c, SetLike.val_smul] using hval.symm
  have hlin : dgdLocalInterpPoly b xtilde ν (mvNodalEval xtilde P) =
      ∑ m : ι, c m • dgdLocalInterpPoly b xtilde ν (fun μ ↦ evalMvPoly (b m).1 (xtilde μ)) := by
    rw [dgdLocalInterpPoly_def]
    have hexp : ∀ μ : Fin K, mvNodalEval xtilde P μ • dgdLocalBasisPoly b xtilde ν μ =
        ∑ m : ι, (c m * evalMvPoly (b m).1 (xtilde μ)) • dgdLocalBasisPoly b xtilde ν μ :=
      fun μ ↦ by rw [mvNodalEval_apply, hP_eq, evalMvPoly_sum, Finset.sum_smul]; simp
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dgdLocalInterpPoly_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (smul_smul _ _ _).symm
  rw [hlin]
  simp_rw [dgdLocalInterpPoly_basis hunisolv]
  exact hP_eq.symm

/-! ### 1D Even- vs. Odd-Degree Benchmarks (`\label{fig:dgd_basis}`, `template.tex:200-213`) -/

private def fin1DegreeEquiv (p : ℕ) : Fin (p + 1) ≃ {s : Fin 1 →₀ ℕ // s.degree ≤ p} where
  toFun i := ⟨Finsupp.single 0 i.1, by rw [Finsupp.degree_single]; omega⟩
  invFun s := ⟨s.1 0, by
    have hs : s.1 = Finsupp.single 0 (s.1 0) :=
      Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
    have hd := congrArg Finsupp.degree hs
    rw [Finsupp.degree_single] at hd
    omega⟩
  left_inv i := by ext; simp
  right_inv s := Subtype.ext (Finsupp.ext fun j ↦ by
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same])

/-- Canonical 1D monomial basis $\{1, x, \dots, x^p\}$ of
`MvPolynomial.restrictTotalDegree (Fin 1) ℝ p` indexed by `Fin (p + 1)`
(`\label{fig:dgd_basis}`, `template.tex:200-213`). -/
def monomialBasis1D (p : ℕ) :
    Module.Basis (Fin (p + 1)) ℝ (MvPolynomial.restrictTotalDegree (Fin 1) ℝ p) :=
  (MvPolynomial.basisRestrictTotalDegree (Fin 1) ℝ p).reindex (fin1DegreeEquiv p).symm

@[simp, grind =] theorem coe_monomialBasis1D (p : ℕ) (i : Fin (p + 1)) :
    (monomialBasis1D p i : MvPolynomial (Fin 1) ℝ) = (MvPolynomial.X 0) ^ i.1 := by
  simp only [monomialBasis1D, Module.Basis.reindex_apply, Equiv.symm_symm, fin1DegreeEquiv,
    Equiv.coe_fn_mk, MvPolynomial.coe_basisRestrictTotalDegree, MvPolynomial.X_pow_eq_monomial]

theorem evalMvPoly_monomialBasis1D (p : ℕ) (i : Fin (p + 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    evalMvPoly (monomialBasis1D p i).1 x = (x 0) ^ i.1 := by
  rw [coe_monomialBasis1D, evalMvPoly_pow, evalMvPoly_X]

/-- Symmetric three-element 1D centroid coordinates $\{-1, 0, 1\}$ (`\label{fig:dgd_basis}`,
`template.tex:200-213`). -/
def symCentroids1D : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun k ↦ EuclideanSpace.single 0 ((k : ℝ) - 1)

@[simp, grind =] theorem symCentroids1D_apply_zero (k : Fin 3) :
    symCentroids1D k 0 = (k : ℝ) - 1 := by simp [symCentroids1D]

private lemma gram_symCentroids1D_deg1_mul_inv :
    (!![(1 / 3 : ℝ), 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      ((centroidVandermonde (monomialBasis1D 1) symCentroids1D id)ᵀ *
        centroidVandermonde (monomialBasis1D 1) symCentroids1D id) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

/-- For odd degree $p = 1$ ($n_p = 2$) on the symmetric 3-element stencil $\{-1, 0, 1\}$
($n_k = 3 > n_p$), the centroid Vandermonde Gram matrix $\tilde{\mathsf{V}}^\top \tilde{\mathsf{V}}$
is invertible (`\label{fig:dgd_basis}`, `template.tex:185-204`). -/
theorem isUnit_gram_symCentroids1D_deg1 :
    IsUnit ((centroidVandermonde (monomialBasis1D 1) symCentroids1D id)ᵀ *
      centroidVandermonde (monomialBasis1D 1) symCentroids1D id) := by
  have hd := congrArg Matrix.det gram_symCentroids1D_deg1_mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_dvd_one ⟨_, hd.symm.trans (mul_comm _ _)⟩)

private lemma gram_symCentroids1D_deg1_inv :
    ((centroidVandermonde (monomialBasis1D 1) symCentroids1D id)ᵀ *
      centroidVandermonde (monomialBasis1D 1) symCentroids1D id)⁻¹ =
      !![(1 / 3 : ℝ), 0; 0, 1 / 2] := by
  let G := (centroidVandermonde (monomialBasis1D 1) symCentroids1D id)ᵀ *
    centroidVandermonde (monomialBasis1D 1) symCentroids1D id
  have hdet := (Matrix.isUnit_iff_isUnit_det G).1 isUnit_gram_symCentroids1D_deg1
  rw [← Matrix.one_mul G⁻¹, ← gram_symCentroids1D_deg1_mul_inv, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv G hdet, Matrix.mul_one]

/-- Explicit evaluation $\phi_1(\tilde{x}_1) = 1/3$ for odd degree $p = 1$ on the symmetric
3-element 1D stencil $\{-1, 0, 1\}$ (`\label{fig:dgd_basis}`, `template.tex:200-204`). -/
theorem evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center :
    evalMvPoly (dgdStencilBasisPoly (monomialBasis1D 1) symCentroids1D id 1)
      (symCentroids1D 1) = 1 / 3 := by
  rw [dgdStencilBasisPoly_def, dgdCoeffMatrix_def, gram_symCentroids1D_deg1_inv, evalMvPoly_sum,
    Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-interpolation witness for odd degree $p = 1$ with a symmetric stencil ($n_k = 3 > n_p = 2$):
the central DGD basis function does not equal $1$ at its own centroid (`\label{fig:dgd_basis}`,
`template.tex:200`). -/
theorem evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center_ne_one :
    evalMvPoly (dgdStencilBasisPoly (monomialBasis1D 1) symCentroids1D id 1)
      (symCentroids1D 1) ≠ 1 := by
  rw [evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center]; norm_num

/-- Kronecker-delta interpolation $\phi_i(\tilde{x}_m) = \delta_{im}$ for even degree $p = 2$
($n_k = n_p = 3$) on the symmetric 3-element 1D stencil $\{-1, 0, 1\}$ (`\label{fig:dgd_basis}`,
`template.tex:200-206`). -/
theorem evalMvPoly_dgdStencilBasisPoly_sym1D_deg2 (i m : Fin 3) :
    evalMvPoly (dgdStencilBasisPoly (monomialBasis1D 2) symCentroids1D id i)
      (symCentroids1D m) = if i = m then 1 else 0 := by
  let V := centroidVandermonde (monomialBasis1D 2) symCentroids1D id
  let Vinv : Matrix (Fin 3) (Fin 3) ℝ := !![(0 : ℝ), 1, 0; -1 / 2, 0, 1 / 2; 1 / 2, -1, 1 / 2]
  have hmul : Vinv * V.submatrix id (Equiv.refl (Fin 3)) = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [V, Vinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hV : IsUnit (V.submatrix id (Equiv.refl (Fin 3))) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_dvd_one ⟨_, hd.symm.trans (mul_comm _ _)⟩)
  exact evalMvPoly_dgdStencilBasisPoly_centroid (Equiv.refl (Fin 3)) hV i m

/-! ### 2. Prolongation Operator and Minimum-Frobenius-Norm Characterization (§2.2, Remark 1) -/

/-- Right-inverse property $\mathsf{Z}_k \mathsf{Z}_k^\top = \mathsf{I}_{n_k}$ of the
global-to-local stencil extraction matrix for an injective stencil map $\nu$
(`template.tex:235-245`). -/
theorem stencilExtract_mul_transpose {K n_k : ℕ} {ν : Fin n_k → Fin K}
    (hν : Function.Injective ν) :
    stencilExtract ν * (stencilExtract ν)ᵀ = 1 := by
  ext i m
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stencilExtract_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ν i)]
  · simp [hν.eq_iff]
  · intro μ _ hμ; simp [hμ]
  · intro hm; exact absurd (Finset.mem_univ (ν i)) hm

/-- Direct polynomial-exactness equation $\mathsf{P}_k \mathsf{Z}_k^\top \tilde{\mathsf{V}}_k =
\mathsf{V}_k$ satisfied by the DGD prolongation matrix (`\label{rmk:prolong_direct}`,
`\label{eq:prolong_direct}`, `template.tex:242-246`). -/
theorem prolongationMatrix_mul_transpose_stencilExtract_mul_vandermonde {d K n_k n_q p : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (hν : Function.Injective ν)
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)) :
    prolongationMatrix b xtilde ν X * (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν =
      mvVandermonde b X := by
  rw [prolongationMatrix_def,
    Matrix.mul_assoc (mvVandermonde b X * dgdCoeffMatrix b xtilde ν),
    stencilExtract_mul_transpose hν, Matrix.mul_one, Matrix.mul_assoc,
    dgdCoeffMatrix_mul_centroidVandermonde hunisolv, Matrix.mul_one]

/-- Trace representation $\|\mathsf{M}\|_F^2 = \mathrm{tr}(\mathsf{M} \mathsf{M}^\top)$ of the
squared Frobenius norm (`\label{rmk:prolong_direct}`, `template.tex:247`). -/
theorem frobeniusNormSq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = Matrix.trace (M * Mᵀ) := by
  rw [frobeniusNormSq_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Nonnegativity of the squared Frobenius norm. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)

/-- Definiteness of the squared Frobenius norm: $\|\mathsf{M}\|_F^2 = 0 \iff \mathsf{M} = 0$. -/
theorem frobeniusNormSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_def]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).1 h0
  ext i j
  exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg (M i j')).1
    (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- Orthogonal Frobenius-norm decomposition $\|\mathsf{P}\|_F^2 = \|\mathsf{P}_k\|_F^2 +
\|\mathsf{P} - \mathsf{P}_k\|_F^2$ for every matrix $\mathsf{P}$ satisfying
$\mathsf{P} \mathsf{Z}_k^\top \tilde{\mathsf{V}}_k = \mathsf{V}_k$ (`\label{rmk:prolong_direct}`,
`\label{eq:prolong_direct}`, `template.tex:242-248`). -/
theorem frobeniusNormSq_decomp_of_prolong_direct {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} (hν : Function.Injective ν)
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    {P : Matrix (Fin n_q) (Fin K) ℝ}
    (hP : P * (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν = mvVandermonde b X) :
    frobeniusNormSq P =
      frobeniusNormSq (prolongationMatrix b xtilde ν X) +
        frobeniusNormSq (P - prolongationMatrix b xtilde ν X) := by
  let P₀ := prolongationMatrix b xtilde ν X
  let Δ := P - P₀
  have hΔ_c : Δ * (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν = 0 := by
    dsimp [Δ]
    rw [Matrix.sub_mul, Matrix.sub_mul, hP,
      prolongationMatrix_mul_transpose_stencilExtract_mul_vandermonde X hν hunisolv, sub_self]
  have hΔ_orth : Δ * P₀ᵀ = 0 := by
    have hP₀t : P₀ᵀ = (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν *
        ((((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν)⁻¹)ᵀ *
          (mvVandermonde b X)ᵀ) := by
      dsimp [P₀]; rw [prolongationMatrix_def, dgdCoeffMatrix_def]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hP₀t, ← Matrix.mul_assoc Δ, ← Matrix.mul_assoc Δ, hΔ_c, Matrix.zero_mul]
  have hP₀_orth : P₀ * Δᵀ = 0 := by
    rw [← Matrix.transpose_transpose (P₀ * Δᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      hΔ_orth, Matrix.transpose_zero]
  have hsplit : P * Pᵀ = P₀ * P₀ᵀ + Δ * Δᵀ := by
    have hP_eq : P = P₀ + Δ := by simp [Δ]
    calc P * Pᵀ = (P₀ + Δ) * (P₀ + Δ)ᵀ := by rw [← hP_eq]
      _ = (P₀ + Δ) * (P₀ᵀ + Δᵀ) := by rw [Matrix.transpose_add]
      _ = P₀ * P₀ᵀ + P₀ * Δᵀ + Δ * P₀ᵀ + Δ * Δᵀ := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← add_assoc]
      _ = P₀ * P₀ᵀ + Δ * Δᵀ := by rw [hP₀_orth, hΔ_orth, add_zero, add_zero]
  rw [frobeniusNormSq_eq_trace P, frobeniusNormSq_eq_trace P₀, frobeniusNormSq_eq_trace Δ,
    hsplit, Matrix.trace_add]

/-- The DGD prolongation matrix $\mathsf{P}_k$ minimizes the Frobenius norm over all matrices
$\mathsf{P}$ satisfying $\mathsf{P} \mathsf{Z}_k^\top \tilde{\mathsf{V}}_k = \mathsf{V}_k$
(`\label{rmk:prolong_direct}`, `\label{eq:prolong_direct}`, `template.tex:246-248`). -/
theorem frobeniusNormSq_prolongationMatrix_le {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} (hν : Function.Injective ν)
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    {P : Matrix (Fin n_q) (Fin K) ℝ}
    (hP : P * (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν = mvVandermonde b X) :
    frobeniusNormSq (prolongationMatrix b xtilde ν X) ≤ frobeniusNormSq P := by
  rw [frobeniusNormSq_decomp_of_prolong_direct hν hunisolv hP]
  linarith [frobeniusNormSq_nonneg (P - prolongationMatrix b xtilde ν X)]

/-- Uniqueness of the minimum-Frobenius-norm prolongation matrix: among all matrices $\mathsf{P}$
satisfying $\mathsf{P} \mathsf{Z}_k^\top \tilde{\mathsf{V}}_k = \mathsf{V}_k$, equality
$\|\mathsf{P}\|_F^2 \le \|\mathsf{P}_k\|_F^2$ holds if and only if $\mathsf{P} = \mathsf{P}_k$
(`\label{rmk:prolong_direct}`, `\label{eq:prolong_direct}`, `template.tex:246-248`). -/
theorem eq_prolongationMatrix_iff_frobeniusNormSq_le {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} (hν : Function.Injective ν)
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    {P : Matrix (Fin n_q) (Fin K) ℝ}
    (hP : P * (stencilExtract ν)ᵀ * centroidVandermonde b xtilde ν = mvVandermonde b X) :
    frobeniusNormSq P ≤ frobeniusNormSq (prolongationMatrix b xtilde ν X) ↔
      P = prolongationMatrix b xtilde ν X := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hdecomp := frobeniusNormSq_decomp_of_prolong_direct hν hunisolv hP
  have hnonneg := frobeniusNormSq_nonneg (P - prolongationMatrix b xtilde ν X)
  exact sub_eq_zero.1 ((frobeniusNormSq_eq_zero_iff _).1 (by linarith))

/-! ### 3. Linear Advection Integral-to-Matrix Weak Form, Sparsity, and Coupling (§2.3) -/

private lemma integrableOn_of_cont_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f Ω volume :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private lemma pderiv_smul_real {d : ℕ} (μ : Fin d) (r : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv μ (r • P) = r • MvPolynomial.pderiv μ P := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul]

private lemma sum_elem_bilinear_integral_eq {d K : ℕ}
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : ∀ k : Fin K, Bornology.IsBounded (Ω_elem k))
    (f g : Fin K → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ k i, Continuous (f k i)) (hg : ∀ k j, Continuous (g k j))
    (a c : Fin K → ℝ) :
    (∑ k : Fin K, ∫ x in Ω_elem k, (∑ i : Fin K, a i * f k i x) * (∑ j : Fin K, c j * g k j x)) =
      ∑ i : Fin K, a i * ∑ j : Fin K, (∑ k : Fin K, ∫ x in Ω_elem k, f k i x * g k j x) * c j := by
  have helem : ∀ k : Fin K,
      (∫ x in Ω_elem k, (∑ i : Fin K, a i * f k i x) * (∑ j : Fin K, c j * g k j x)) =
        ∑ i : Fin K, ∑ j : Fin K, (a i * c j) * ∫ x in Ω_elem k, f k i x * g k j x := fun k ↦ by
    have hfun : (fun x ↦ (∑ i : Fin K, a i * f k i x) * (∑ j : Fin K, c j * g k j x)) =
        fun x ↦ ∑ i : Fin K, ∑ j : Fin K, (a i * c j) * (f k i x * g k j x) := by
      ext x; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
      · intro j _
        exact integrableOn_of_cont_isBounded (hbdd k) (continuous_const.mul ((hf k i).mul (hg k j)))
    · intro i _
      exact integrableOn_of_cont_isBounded (hbdd k) (by fun_prop)
  simp_rw [helem]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_elem_boundary_eq_dotProduct {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (μ : Fin d) (vtilde utilde : Fin K → ℝ) :
    (∑ k : Fin K, boundaryNormalIntegral (Ω_elem k) μ (fun x ↦
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
          dgdLocalInterpPoly b xtilde (ν k) utilde) x)) =
      vtilde ⬝ᵥ (dgdBoundaryMatrix Ω_elem b xtilde ν μ *ᵥ utilde) := by
  have helem : ∀ k : Fin K,
      boundaryNormalIntegral (Ω_elem k) μ (fun x ↦
          evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde *
            dgdLocalInterpPoly b xtilde (ν k) utilde) x) =
        ∑ i : Fin K, ∑ j : Fin K, (vtilde i * utilde j) *
          boundaryNormalIntegral (Ω_elem k) μ (fun x ↦
            evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i *
              dgdLocalBasisPoly b xtilde (ν k) j) x) := fun k ↦ by
    let P := dgdLocalInterpPoly b xtilde (ν k) vtilde * dgdLocalInterpPoly b xtilde (ν k) utilde
    have hP_sum : P = ∑ i : Fin K, ∑ j : Fin K, (vtilde i * utilde j) •
        (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j) := by
      dsimp [P]; rw [dgdLocalInterpPoly_def, dgdLocalInterpPoly_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    change boundaryNormalIntegral (Ω_elem k) μ (evalMvPoly P) = _
    rw [← integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral (h_elem k) μ P, hP_sum]
    have hpt : ∀ x, evalMvPoly (MvPolynomial.pderiv μ
          (∑ i : Fin K, ∑ j : Fin K, (vtilde i * utilde j) •
            (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j))) x =
        ∑ i : Fin K, ∑ j : Fin K, (vtilde i * utilde j) *
          evalMvPoly (MvPolynomial.pderiv μ
            (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j)) x := by
      intro x; rw [map_sum, evalMvPoly_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, evalMvPoly_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_smul_real, evalMvPoly_smul]
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MeasureTheory.integral_const_mul,
          integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral (h_elem k) μ]
      · intro j _
        exact integrableOn_of_cont_isBounded (h_elem k).isBounded
          (continuous_const.mul (contDiff_evalMvPoly _).continuous)
    · intro i _
      have hcont : ∀ j : Fin K, Continuous fun x ↦ (vtilde i * utilde j) *
          evalMvPoly (MvPolynomial.pderiv μ
            (dgdLocalBasisPoly b xtilde (ν k) i * dgdLocalBasisPoly b xtilde (ν k) j)) x :=
        fun _ ↦ continuous_const.mul (contDiff_evalMvPoly _).continuous
      exact integrableOn_of_cont_isBounded (h_elem k).isBounded (by fun_prop)
  simp_rw [helem]; rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, dgdBoundaryMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalence between the element-integral DGD weak term `\eqref{eq:weakform}` and the assembled
matrix DGD weak term `\eqref{eq:dis_weak_GD}` for 2D constant-coefficient linear advection on
finite-perimeter elements (`\label{sec:DGD_linear_advection}`, `\label{eq:weakform}`,
`\label{eq:dis_weak_GD}`, `\label{entries}`, `template.tex:274-308`). -/
theorem dgdAdvectionIntegralWeakTerm2D_eq_dgdAdvectionWeakTerm2D {K p : ℕ} {n_k : Fin K → ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) :
    dgdAdvectionIntegralWeakTerm2D Ω_elem b xtilde ν lamX lamY utilde udot vtilde =
      dgdAdvectionWeakTerm2D (dgdMassMatrix Ω_elem b xtilde ν)
        (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdStiffnessMatrix Ω_elem b xtilde ν 1)
        (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdBoundaryMatrix Ω_elem b xtilde ν 1)
        lamX lamY utilde udot vtilde := by
  have hbdd : ∀ k : Fin K, Bornology.IsBounded (Ω_elem k) := fun k ↦ (h_elem k).isBounded
  have hmass : (∑ k : Fin K, ∫ x in Ω_elem k,
        evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) vtilde) x *
          evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) udot) x) =
      vtilde ⬝ᵥ (dgdMassMatrix Ω_elem b xtilde ν *ᵥ udot) := by
    simpa only [dgdLocalInterpPoly_def, evalMvPoly_sum, evalMvPoly_smul, dotProduct, Matrix.mulVec,
      dgdMassMatrix_apply] using sum_elem_bilinear_integral_eq hbdd
        (fun k i x ↦ evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) i) x)
        (fun k j x ↦ evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x)
        (fun _ _ ↦ (contDiff_evalMvPoly _).continuous)
        (fun _ _ ↦ (contDiff_evalMvPoly _).continuous) vtilde udot
  have hstiff : ∀ (μ : Fin 2) (lam : ℝ),
      (∑ k : Fin K, ∫ x in Ω_elem k, lam *
          evalMvPoly (MvPolynomial.pderiv μ (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
            evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) =
        lam * (vtilde ⬝ᵥ ((dgdStiffnessMatrix Ω_elem b xtilde ν μ)ᵀ *ᵥ utilde)) := fun μ lam ↦ by
    have hp : ∀ k x,
        evalMvPoly (MvPolynomial.pderiv μ (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x =
          ∑ i : Fin K, vtilde i *
            evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) i)) x :=
      fun k x ↦ by
        rw [dgdLocalInterpPoly_def, map_sum, evalMvPoly_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [pderiv_smul_real, evalMvPoly_smul]
    have hpull : ∀ k : Fin K,
        (∫ x in Ω_elem k, lam *
            evalMvPoly (MvPolynomial.pderiv μ (dgdLocalInterpPoly b xtilde (ν k) vtilde)) x *
              evalMvPoly (dgdLocalInterpPoly b xtilde (ν k) utilde) x) =
          lam * ∫ x in Ω_elem k,
            (∑ i : Fin K, vtilde i *
              evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) i)) x) *
            (∑ j : Fin K, utilde j * evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x) :=
      fun k ↦ by
      rw [← MeasureTheory.integral_const_mul lam]
      refine MeasureTheory.setIntegral_congr_fun (h_elem k).measurableSet fun x _ ↦ ?_
      rw [hp k x, dgdLocalInterpPoly_def, evalMvPoly_sum]
      simp_rw [evalMvPoly_smul, mul_assoc]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    simpa only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, dgdStiffnessMatrix_apply,
      mul_comm (evalMvPoly (MvPolynomial.pderiv μ _) _)] using sum_elem_bilinear_integral_eq hbdd
        (fun k i x ↦ evalMvPoly (MvPolynomial.pderiv μ (dgdLocalBasisPoly b xtilde (ν k) i)) x)
        (fun k j x ↦ evalMvPoly (dgdLocalBasisPoly b xtilde (ν k) j) x)
        (fun _ _ ↦ (contDiff_evalMvPoly _).continuous)
        (fun _ _ ↦ (contDiff_evalMvPoly _).continuous) vtilde utilde
  rw [dgdAdvectionIntegralWeakTerm2D_def, dgdAdvectionWeakTerm2D_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hmass, hstiff 0 lamX, hstiff 1 lamY,
    sum_elem_boundary_eq_dotProduct h_elem b xtilde ν 0 vtilde utilde,
    sum_elem_boundary_eq_dotProduct h_elem b xtilde ν 1 vtilde utilde]

/-- Variational equivalence between the element-integral DGD weak formulation and the matrix DGD
weak formulation of 2D linear advection (`\label{eq:weakform}`, `\label{eq:dis_weak_GD}`,
`template.tex:274-298`). -/
theorem forall_dgdAdvectionIntegralWeakTerm2D_eq_zero_iff {K p : ℕ} {n_k : Fin K → ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (lamX lamY : ℝ) (utilde udot : Fin K → ℝ) :
    (∀ vtilde : Fin K → ℝ,
        dgdAdvectionIntegralWeakTerm2D Ω_elem b xtilde ν lamX lamY utilde udot vtilde = 0) ↔
      (∀ vtilde : Fin K → ℝ,
        dgdAdvectionWeakTerm2D (dgdMassMatrix Ω_elem b xtilde ν)
          (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdStiffnessMatrix Ω_elem b xtilde ν 1)
          (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdBoundaryMatrix Ω_elem b xtilde ν 1)
          lamX lamY utilde udot vtilde = 0) :=
  forall_congr' fun vtilde ↦ by
    rw [dgdAdvectionIntegralWeakTerm2D_eq_dgdAdvectionWeakTerm2D h_elem b xtilde ν]

/-- Common-stencil sparsity of the global DGD mass matrix $\tilde{\mathsf{H}}$ (Remark 2,
`template.tex:310-312`): $\tilde{\mathsf{H}}_{ij} = 0$ unless $i$ and $j$ belong to a common
element stencil $N_k$. -/
theorem dgdMassMatrix_eq_zero_of_not_common_stencil {d K p : ℕ} {n_k : Fin K → ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {i j : Fin K} (h : ¬ ∃ k : Fin K, i ∈ Set.range (ν k) ∧ j ∈ Set.range (ν k)) :
    dgdMassMatrix Ω_elem b xtilde ν i j = 0 := by
  rw [dgdMassMatrix_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : i ∈ Set.range (ν k)
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) (fun hj ↦ h ⟨k, hi, hj⟩)]
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) hi]

/-- Common-stencil sparsity of the global DGD stiffness matrices $\tilde{\mathsf{Q}}_\mu$
(Remark 2, `template.tex:310-312`). -/
theorem dgdStiffnessMatrix_eq_zero_of_not_common_stencil {d K p : ℕ} {n_k : Fin K → ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d)
    {i j : Fin K} (h : ¬ ∃ k : Fin K, i ∈ Set.range (ν k) ∧ j ∈ Set.range (ν k)) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ i j = 0 := by
  rw [dgdStiffnessMatrix_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : i ∈ Set.range (ν k)
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) (fun hj ↦ h ⟨k, hi, hj⟩)]
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) hi]

/-- Common-stencil sparsity of the global DGD boundary operators $\tilde{\mathsf{E}}_\mu$
(Remark 2, `template.tex:310-312`). -/
theorem dgdBoundaryMatrix_eq_zero_of_not_common_stencil {d K p : ℕ} {n_k : Fin K → ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d)
    {i j : Fin K} (h : ¬ ∃ k : Fin K, i ∈ Set.range (ν k) ∧ j ∈ Set.range (ν k)) :
    dgdBoundaryMatrix Ω_elem b xtilde ν μ i j = 0 := by
  rw [dgdBoundaryMatrix_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hi : i ∈ Set.range (ν k)
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) (fun hj ↦ h ⟨k, hi, hj⟩),
      boundaryNormalIntegral_def]
  · simp [dgdLocalBasisPoly_eq_zero_of_notMem_range b xtilde (ν k) hi, boundaryNormalIntegral_def]

/-- Uniform 3-element 1D partition $\Omega_k = (k - \tfrac{3}{2}, k - \tfrac{1}{2})$ of
$(-\tfrac{3}{2}, \tfrac{3}{2})$ with centroids $\{-1, 0, 1\}$ (`template.tex:314-316`). -/
def uniformElem1D (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | (k : ℝ) - 3 / 2 < x 0 ∧ x 0 < (k : ℝ) - 1 / 2}

private lemma setIntegral_fin1_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}, f (x 0) = ∫ t in a..b, f t := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  change ∫ x in e ⁻¹' Set.Ioo a b, f (e x) = ∫ t in a..b, f t
  rw [he_mp.setIntegral_preimage_emb e.measurableEmbedding,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-- Exact off-diagonal entry $\tilde{\mathsf{H}}_{0,1} = 1/3$ of the 1D degree-1 DGD mass matrix on
three uniform elements sharing the stencil $\{0, 1, 2\}$ (Remark 3, `template.tex:314-316`). -/
theorem dgdMassMatrix_uniformElem1D_deg1_offDiag :
    dgdMassMatrix uniformElem1D (monomialBasis1D 1) symCentroids1D (fun _ ↦ id) 0 1 = 1 / 3 := by
  have hφ0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      evalMvPoly (dgdLocalBasisPoly (monomialBasis1D 1) symCentroids1D id 0) x =
        1 / 3 - (1 / 2) * x 0 := fun x ↦ by
    rw [show (0 : Fin 3) = id 0 from rfl,
      dgdLocalBasisPoly_apply_stencil (monomialBasis1D 1) symCentroids1D Function.injective_id 0,
      dgdStencilBasisPoly_def, dgdCoeffMatrix_def, gram_symCentroids1D_deg1_inv, evalMvPoly_sum,
      Fin.sum_univ_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hφ1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      evalMvPoly (dgdLocalBasisPoly (monomialBasis1D 1) symCentroids1D id 1) x = 1 / 3 := fun x ↦ by
    rw [show (1 : Fin 3) = id 1 from rfl,
      dgdLocalBasisPoly_apply_stencil (monomialBasis1D 1) symCentroids1D Function.injective_id 1,
      dgdStencilBasisPoly_def, dgdCoeffMatrix_def, gram_symCentroids1D_deg1_inv, evalMvPoly_sum,
      Fin.sum_univ_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hint : ∀ (a b : ℝ), a ≤ b →
      ∫ t in a..b, ((1 / 3 - (1 / 2) * t) * (1 / 3)) =
        (b / 9 - b ^ 2 / 12) - (a / 9 - a ^ 2 / 12) := fun a b _ ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t / 9 - t ^ 2 / 12)
      (fun t _ ↦ ?_)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 / 3 - (1 / 2) * t) * (1 / 3)).intervalIntegrable
        a b)
    exact (((hasDerivAt_id t).div_const (9 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const (12 : ℝ))).congr_deriv (by ring)
  rw [dgdMassMatrix_apply]
  have hterm : ∀ k : Fin 3,
      (∫ x in uniformElem1D k,
          evalMvPoly (dgdLocalBasisPoly (monomialBasis1D 1) symCentroids1D id 0) x *
            evalMvPoly (dgdLocalBasisPoly (monomialBasis1D 1) symCentroids1D id 1) x) =
        (((k : ℝ) - 1 / 2) / 9 - ((k : ℝ) - 1 / 2) ^ 2 / 12) -
          (((k : ℝ) - 3 / 2) / 9 - ((k : ℝ) - 3 / 2) ^ 2 / 12) := fun k ↦ by
    simp_rw [hφ0, hφ1, uniformElem1D]
    rw [setIntegral_fin1_Ioo (by linarith) (fun t ↦ (1 / 3 - (1 / 2) * t) * (1 / 3)),
      hint _ _ (by linarith)]
  simp_rw [hterm]; rw [Fin.sum_univ_three]; norm_num

/-- Non-diagonal coupling witness for the DGD mass matrix: $\tilde{\mathsf{H}}_{0,1} \ne 0$ between
distinct elements $0 \ne 1$ (Remark 3, `template.tex:314-316`). -/
theorem dgdMassMatrix_uniformElem1D_deg1_offDiag_ne_zero :
    dgdMassMatrix uniformElem1D (monomialBasis1D 1) symCentroids1D (fun _ ↦ id) 0 1 ≠ 0 := by
  rw [dgdMassMatrix_uniformElem1D_deg1_offDiag]; norm_num

/-! ### 4. Iterative Face-Adjacency Graph Stencil Construction (§5.1, Figure 2) -/

/-- Membership in the face-neighbor set $F(A)$ holds iff an element is adjacent in the dual graph
$G$ to some element of $A$ (`\label{sec:results}`, `template.tex:708-711`). -/
@[simp, grind =] theorem mem_faceNeighbors_iff {K : ℕ} (G : SimpleGraph (Fin K))
    [DecidableRel G.Adj] {A : Finset (Fin K)} {u : Fin K} :
    u ∈ faceNeighbors G A ↔ ∃ v ∈ A, G.Adj v u := by
  rw [faceNeighbors_def, Finset.mem_biUnion]; simp [SimpleGraph.mem_neighborFinset]

/-- Element $k$ belongs to every iterate $N_k^j$ of its recursive stencil
(`template.tex:705-710`). -/
theorem mem_stencilIter_self {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) (j : ℕ) :
    k ∈ stencilIter G k j := by
  induction j with
  | zero => simp
  | succ j ih => rw [stencilIter_succ]; exact Finset.mem_union_left _ ih

/-- Monotonicity $N_k^{j_1} \subseteq N_k^{j_2}$ for $j_1 \le j_2$ of the recursive patch sequence
(`template.tex:705-710`). -/
theorem stencilIter_mono {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    stencilIter G k j₁ ⊆ stencilIter G k j₂ :=
  monotone_nat_of_le_succ (fun j ↦ by rw [stencilIter_succ]; exact Finset.subset_union_left) hle

/-- Once a recursive patch step stabilizes ($N_k^{j+1} = N_k^j$), all subsequent iterates remain
equal to $N_k^j$ (`template.tex:705-712`). -/
theorem stencilIter_eq_of_eq {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {k : Fin K} {j : ℕ} (h : stencilIter G k (j + 1) = stencilIter G k j) (m : ℕ) :
    stencilIter G k (j + m) = stencilIter G k j := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, stencilIter_succ, ih, ← stencilIter_succ, h]

/-- Finite-mesh stabilization: on a mesh of $K$ elements, the recursive patch sequence stabilizes by
step $K$, so $N_k^{K + m} = N_k^K$ for all $m \in \mathbb{N}$ (`template.tex:705-712`). -/
theorem stencilIter_stabilizes {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    (k : Fin K) (m : ℕ) :
    stencilIter G k (K + m) = stencilIter G k K := by
  have hex : ∃ j < K, stencilIter G k (j + 1) = stencilIter G k j := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ n ≤ K, n + 1 ≤ (stencilIter G k n).card := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hnK
        have hssub : stencilIter G k n ⊂ stencilIter G k (n + 1) :=
          Finset.ssubset_iff_subset_ne.2
            ⟨stencilIter_mono G k (Nat.le_succ n), (hno n (Nat.lt_of_succ_le hnK)).symm⟩
        have hlt := Finset.card_lt_card hssub
        have hprev := ih (Nat.le_of_succ_le hnK)
        omega
    have hcard_le : (stencilIter G k K).card ≤ K := by
      simpa using Finset.card_le_univ (stencilIter G k K)
    have hcard_ge := hgrow K le_rfl
    omega
  obtain ⟨j, hjK, hj_eq⟩ := hex
  have hK1 : j + (K - j + m) = K + m := by omega
  have hK2 : j + (K - j) = K := by omega
  have h1 := stencilIter_eq_of_eq G hj_eq (K - j + m)
  have h2 := stencilIter_eq_of_eq G hj_eq (K - j)
  rw [hK1] at h1
  rw [hK2] at h2
  rw [h1, h2]

/-- Minimal stopping characterization: if $N_k^j$ is the first iterate with $|N_k^j| \ge n_p$, then
`graphStencilFinset G n_p k = stencilIter G k j` (`\label{sec:results}`, `template.tex:712`). -/
theorem graphStencilFinset_eq_first_ge {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {n_p : ℕ} {k : Fin K} {j : ℕ} (hj : n_p ≤ (stencilIter G k j).card)
    (hmin : ∀ i < j, (stencilIter G k i).card < n_p) :
    graphStencilFinset G n_p k = stencilIter G k j := by
  classical
  have hex : ∃ m, n_p ≤ (stencilIter G k m).card := ⟨j, hj⟩
  rw [graphStencilFinset_def]
  simp only [hex, ↓reduceDIte]
  have hle : Nat.find hex ≤ j := Nat.find_min' hex hj
  have hge : j ≤ Nat.find hex := by
    by_contra hlt
    exact absurd (Nat.find_spec hex) (not_le_of_gt (hmin (Nat.find hex) (Nat.lt_of_not_ge hlt)))
  rw [le_antisymm hle hge]

/-- Cardinality lower bound $|N_k| \ge n_p$ whenever the connected component $N_k^K$ of element $k$
has at least $n_p$ elements (`\label{sec:results}`, `template.tex:704-712`). -/
theorem card_graphStencilFinset_ge {K : ℕ} (G : SimpleGraph (Fin K)) [DecidableRel G.Adj]
    {n_p : ℕ} {k : Fin K} (hK : n_p ≤ (stencilIter G k K).card) :
    n_p ≤ (graphStencilFinset G n_p k).card := by
  classical
  have hex : ∃ m, n_p ≤ (stencilIter G k m).card := ⟨K, hK⟩
  rw [graphStencilFinset_def]
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

private lemma stencilIter_fig2Patch_one :
    stencilIter fig2PatchGraph 0 1 = {0, 1, 2, 3} := by
  rw [stencilIter_succ, stencilIter_zero]
  ext u
  fin_cases u <;> simp

private lemma stencilIter_fig2Patch_two :
    stencilIter fig2PatchGraph 0 2 = Finset.univ := by
  rw [stencilIter_succ, stencilIter_fig2Patch_one]
  ext u
  fin_cases u <;> simp

/-- Figure 2(a) benchmark ($p = 0$, $n_p = 1$): the iterative stencil stops at $j = 0$ with
$N_0 = \{0\}$ (`\label{fig:patch}`, `template.tex:712, 720-721`). -/
theorem graphStencilFinset_fig2Patch_deg0 :
    graphStencilFinset fig2PatchGraph 1 0 = {0} := by
  rw [graphStencilFinset_eq_first_ge fig2PatchGraph (j := 0) (by simp) (fun _ hi ↦ by omega),
    stencilIter_zero]

/-- Figure 2(b) benchmark ($p = 1$, $n_p = 3$ in 2D): the iterative stencil stops at $j = 1$ with
$N_0 = \{0, 1, 2, 3\}$ of size $4 \ge 3$ (`\label{fig:patch}`, `template.tex:183-185, 712,
722-723`). -/
theorem card_graphStencilFinset_fig2Patch_deg1 :
    graphStencilFinset fig2PatchGraph 3 0 = {0, 1, 2, 3} ∧
      (graphStencilFinset fig2PatchGraph 3 0).card = 4 := by
  have h1 : graphStencilFinset fig2PatchGraph 3 0 = {0, 1, 2, 3} := by
    rw [graphStencilFinset_eq_first_ge fig2PatchGraph (j := 1), stencilIter_fig2Patch_one]
    · rw [stencilIter_fig2Patch_one]; decide
    · intro i hi; interval_cases i; simp
  exact ⟨h1, by rw [h1]; decide⟩

/-- Figure 2(c) benchmark ($p = 2$, $n_p = 6$ in 2D): the iterative stencil stops at $j = 2$ with
all $10 \ge 6$ patch elements (`\label{fig:patch}`, `template.tex:712, 724-725`). -/
theorem card_graphStencilFinset_fig2Patch_deg2 :
    graphStencilFinset fig2PatchGraph 6 0 = Finset.univ ∧
      (graphStencilFinset fig2PatchGraph 6 0).card = 10 := by
  have h2 : graphStencilFinset fig2PatchGraph 6 0 = Finset.univ := by
    rw [graphStencilFinset_eq_first_ge fig2PatchGraph (j := 2), stencilIter_fig2Patch_two]
    · rw [stencilIter_fig2Patch_two]; decide
    · intro i hi
      interval_cases i
      · simp
      · rw [stencilIter_fig2Patch_one]; decide
  exact ⟨h2, by rw [h2]; decide⟩

end

end Papers.arxiv_2103_03826
