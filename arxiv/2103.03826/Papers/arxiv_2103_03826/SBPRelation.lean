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

public import Papers.arxiv_2103_03826.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# DGD and Summation-by-Parts Operators

Implementation of discontinuous Galerkin difference (DGD) discretizations via diagonal-norm
summation-by-parts (SBP) operators and element prolongation matrices, together with the proof that
global DGD first-derivative operators are multidimensional dense-norm SBP operators under standard
Lean axioms (`arXiv:2103.03826v1`):
- Element prolongation nodal evaluation and exactness on total-degree $p$ multivariate polynomials.
- Element multidimensional SBP basis nodal-sum characterizations, diagonal-norm degree $2p - 1$
  quadrature exactness, and strong-to-weak equivalence for 2D SBP linear advection.
- Assembly identities expressing global DGD mass, stiffness, and boundary matrices as sums of
  prolonged element diagonal-norm SBP matrices.
- Term-by-term and variational equivalence between prolonged SBP and DGD weak discretizations of
  2D constant-coefficient linear advection.
- Symmetry, positive-definiteness, skew/boundary decomposition, polynomial derivative exactness,
  interior-face cancellation, and dense-norm multidimensional SBP structure of global DGD
  first-derivative operators $\tilde{\mathsf{D}}_\mu = \tilde{\mathsf{H}}^{-1}
  \tilde{\mathsf{Q}}_\mu$.

## Main declarations

- `Papers.«arxiv-2103.03826».prolongationMatrix_apply_eq_eval`, `mvNodalEval_dgdLocalBasisPoly`,
  `prolongationMatrix_mulVec_apply_eq_eval`, `mvNodalEval_dgdLocalInterpPoly`,
  `prolongationMatrix_mulVec_mvNodalEval`, `hasDerivAt_prolongationMatrix_mulVec`.
- `Papers.«arxiv-2103.03826».sbp_deriv_basis_sum_eq`, `sbp_boundary_basis_sum_eq`,
  `isMultidimSBPOperator_elem_iff_basis_sums`, `diag_sbp_elem_quadrature_basis_sum_eq`,
  `sbpAdvectionWeakTerm2D_eq_sum_strong`, `forall_sbpAdvectionStrongResidual2D_eq_zero_iff`.
- `Papers.«arxiv-2103.03826».dgdMassMatrix_eq_sum_prolongation`,
  `dgdStiffnessMatrix_eq_sum_prolongation`, `dgdBoundaryMatrix_eq_sum_prolongation`,
  `dgd_sbp_matrices`.
- `Papers.«arxiv-2103.03826».sbpAdvectionWeakTerm2D_prolonged_eq_dgdAdvectionWeakTerm2D`,
  `forall_sbpAdvectionWeakTerm2D_prolonged_eq_zero_iff`,
  `forall_sbpAdvectionWeakTerm2D_prolonged_hasDerivAt_iff`.
- `Papers.«arxiv-2103.03826».dgdMassMatrix_transpose`, `dotProduct_dgdMassMatrix_mulVec`,
  `eq_zero_of_forall_prolongation_mulVec_eq_zero`, `posDef_sum_prolongation_diagonal`,
  `posDef_dgdMassMatrix`, `dgdStiffnessMatrix_add_transpose_of_sbp`,
  `dgdStiffnessMatrix_add_transpose`, `dgdSkewMatrix_transpose`, `dgdBoundaryMatrix_transpose`,
  `dgdStiffnessMatrix_eq_skew_add_half_boundary`, `dgdStiffnessMatrix_mulVec_mvNodalEval`,
  `dgdBoundaryMatrix_bilinear_mvNodalEval`, `isMultidimSBPOperator_dgdDerivMatrix`,
  `isMultidimSBPOperator_dgdDerivMatrix_x`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{GDSBP-relation}`, `\label{eq:SBP_accuracy}`, `\label{eq:SBP_Ex_accuracy}`,
  `\label{eq:SBP_linear_advection_strong}`, `\label{eq:SBP_linear_advection_weak}`,
  `\label{lem:DGD_SBP_matrices}`, `\label{eq:DGD_SBP_identities}`, `\label{thm:DGD_SBP_equiv}`,
  `\label{thm:DGD_operators}`, `\label{app:DGD_SBP_proof}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_03826

open MeasureTheory NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Prolongation Nodal Evaluation and Polynomial Exactness (`template.tex:220-233, 442`) -/

private lemma mul_mem_restrictTotalDegree_two_mul {d p : ℕ} {P R : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    P * R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP hR ⊢
  exact (MvPolynomial.totalDegree_mul P R).trans (by omega)

private lemma pderiv_mem_restrictTotalDegree {d p : ℕ} (μ : Fin d)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    MvPolynomial.pderiv μ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP ⊢
  refine (Finset.sup_le fun m hm ↦ ?_).trans hP
  have hnz : P.coeff (m + Finsupp.single μ 1) ≠ 0 := by
    intro hz
    have hm' := MvPolynomial.coeff_pderiv (i := μ) P m
    rw [hz, zero_mul] at hm'
    exact MvPolynomial.mem_support_iff.1 hm hm'
  have hsup := Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.2 hnz)
  have hle : m.degree ≤ (m + Finsupp.single μ 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  exact hle.trans hsup

private lemma mul_pderiv_mem_restrictTotalDegree_sub_one {d p : ℕ} (μ : Fin d)
    {P R : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    P * MvPolynomial.pderiv μ R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP hR ⊢
  have hpderiv : (MvPolynomial.pderiv μ R).totalDegree ≤ p - 1 := by
    refine Finset.sup_le fun m hm ↦ ?_
    have hnz : R.coeff (m + Finsupp.single μ 1) ≠ 0 := by
      intro hz
      have hm' := MvPolynomial.coeff_pderiv (i := μ) R m
      rw [hz, zero_mul] at hm'
      exact MvPolynomial.mem_support_iff.1 hm hm'
    have hle := (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (MvPolynomial.mem_support_iff.2 hnz)).trans hR
    have hdeg : (m + Finsupp.single μ 1).degree = m.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    change m.degree ≤ p - 1
    change (m + Finsupp.single μ 1).degree ≤ p at hle
    omega
  exact (MvPolynomial.totalDegree_mul P (MvPolynomial.pderiv μ R)).trans (by omega)

/-- Entry $(q, i)$ of the element prolongation matrix $\mathsf{P}_k$ equals the local DGD basis
polynomial $\phi_i|_{\Omega_k}$ evaluated at node $\bm{x}_q$ (`\label{eq:s22localinterp}`,
`\label{eq:psolution}`, `template.tex:220-234`, `template.tex:1127`). -/
theorem prolongationMatrix_apply_eq_eval {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (q : Fin n_q) (i : Fin K) :
    prolongationMatrix b xtilde ν X q i =
      evalMvPoly (dgdLocalBasisPoly b xtilde ν i) (X q) := by
  rw [prolongationMatrix_def, dgdLocalBasisPoly_def, evalMvPoly_sum]
  simp only [Matrix.mul_apply, stencilExtract_apply, mvVandermonde_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases him : i = ν m
  · simp only [him, ↓reduceIte, mul_one, dgdStencilBasisPoly_def, evalMvPoly_sum, evalMvPoly_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · simp [him]

/-- Nodal evaluation of the local DGD basis polynomial $\phi_i|_{\Omega_k}$ at $X$ equals the
$i$-th column of the prolongation matrix $\mathsf{P}_k$ (`\label{eq:s22localinterp}`,
`template.tex:220-224`). -/
theorem mvNodalEval_dgdLocalBasisPoly {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (i : Fin K) :
    mvNodalEval X (dgdLocalBasisPoly b xtilde ν i) =
      fun q ↦ prolongationMatrix b xtilde ν X q i := by
  ext q
  exact (prolongationMatrix_apply_eq_eval b xtilde ν X q i).symm

/-- Action of the element prolongation matrix $\mathsf{P}_k \tilde{\bm{u}}$ at node $q$ evaluates
the local DGD interpolation polynomial $\mathcal{U}_h|_{\Omega_k}$ at $\bm{x}_q$
(`\label{eq:s22localinterp}`, `template.tex:220-228`). -/
theorem prolongationMatrix_mulVec_apply_eq_eval {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (utilde : Fin K → ℝ) (q : Fin n_q) :
    (prolongationMatrix b xtilde ν X *ᵥ utilde) q =
      evalMvPoly (dgdLocalInterpPoly b xtilde ν utilde) (X q) := by
  rw [dgdLocalInterpPoly_def, evalMvPoly_sum]
  simp only [Matrix.mulVec, dotProduct, prolongationMatrix_apply_eq_eval, evalMvPoly_smul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nodal evaluation vector of $\mathcal{U}_h|_{\Omega_k}$ at $X$ equals $\mathsf{P}_k
\tilde{\bm{u}}$ (`\label{eq:s22localinterp}`, `template.tex:224-228`). -/
theorem mvNodalEval_dgdLocalInterpPoly {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (utilde : Fin K → ℝ) :
    mvNodalEval X (dgdLocalInterpPoly b xtilde ν utilde) =
      prolongationMatrix b xtilde ν X *ᵥ utilde := by
  ext q
  exact (prolongationMatrix_mulVec_apply_eq_eval b xtilde ν X utilde q).symm

/-- Exactness of the prolongation matrix $\mathsf{P}_k$ on polynomials of total degree at most $p$
when the stencil centroid Vandermonde Gram matrix $\tilde{\mathsf{V}}_k^\top
\tilde{\mathsf{V}}_k$ is invertible (`\label{rmk:prolong_direct}`, `template.tex:189-197`,
`template.tex:242-246`, `template.tex:442`). -/
theorem prolongationMatrix_mulVec_mvNodalEval {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)} {ν : Fin n_k → Fin K}
    (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (hunisolv : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν))
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    prolongationMatrix b xtilde ν X *ᵥ mvNodalEval xtilde P = mvNodalEval X P := by
  let Psub : MvPolynomial.restrictTotalDegree (Fin d) ℝ p := ⟨P, hP⟩
  let c : ι → ℝ := b.repr Psub
  have hP_eq : P = ∑ j : ι, c j • (b j).1 := by
    have hval := congrArg Subtype.val (b.sum_repr Psub)
    rw [Submodule.coe_sum] at hval
    simpa only [Psub, c, SetLike.val_smul] using hval.symm
  have hZ : stencilExtract ν *ᵥ mvNodalEval xtilde P = centroidVandermonde b xtilde ν *ᵥ c := by
    ext m
    rw [stencilExtract_mulVec_apply, mvNodalEval_apply, hP_eq, evalMvPoly_sum]
    simp only [Matrix.mulVec, dotProduct, centroidVandermonde_apply, evalMvPoly_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdet : IsUnit ((centroidVandermonde b xtilde ν)ᵀ * centroidVandermonde b xtilde ν).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunisolv
  have hC : dgdCoeffMatrix b xtilde ν *ᵥ (centroidVandermonde b xtilde ν *ᵥ c) = c := by
    rw [dgdCoeffMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [prolongationMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZ, hC]
  ext q
  rw [mvNodalEval_apply, hP_eq, evalMvPoly_sum]
  simp only [Matrix.mulVec, dotProduct, mvVandermonde_apply, evalMvPoly_smul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Time differentiation commutes with prolongation $\frac{\mathrm{d}}{\mathrm{d}t}
(\mathsf{P}_k \tilde{\bm{u}}) = \mathsf{P}_k \frac{\mathrm{d}\tilde{\bm{u}}}{\mathrm{d}t}$
(`template.tex:403-404`). -/
theorem hasDerivAt_prolongationMatrix_mulVec {d K n_k n_q p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : Fin n_k → Fin K)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    {utilde : ℝ → Fin K → ℝ} {udot : Fin K → ℝ} {t : ℝ}
    (hderiv : HasDerivAt utilde udot t) :
    HasDerivAt (fun τ ↦ prolongationMatrix b xtilde ν X *ᵥ utilde τ)
      (prolongationMatrix b xtilde ν X *ᵥ udot) t := by
  rw [hasDerivAt_pi] at hderiv ⊢
  intro q
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun i _ ↦ (hderiv i).const_mul (prolongationMatrix b xtilde ν X q i)

/-! ### 2. Element Multidimensional SBP Properties and Linear Advection (§3.1–3.2) -/

/-- Entrywise nodal sum form of polynomial derivative accuracy for a multidimensional SBP operator
on a polynomial basis (`\label{eq:SBP_accuracy}`, `template.tex:332-337`). -/
theorem sbp_deriv_basis_sum_eq {d n_q p : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Fin d}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ}
    (hsbp : IsMultidimSBPOperator Ω p μ X H Q S E D)
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (i : ι) (r : Fin n_q) :
    ∑ q : Fin n_q, D r q * evalMvPoly (b i).1 (X q) =
      evalMvPoly (MvPolynomial.pderiv μ (b i).1) (X r) := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (hsbp.exact (b i).2) r

/-- Entrywise double nodal sum form of boundary bilinear accuracy for a multidimensional SBP
operator on a polynomial basis (`\label{eq:SBP_Ex_accuracy}`, `template.tex:339-344`). -/
theorem sbp_boundary_basis_sum_eq {d n_q p : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Fin d}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ}
    (hsbp : IsMultidimSBPOperator Ω p μ X H Q S E D)
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) (i j : ι) :
    ∑ r : Fin n_q, ∑ q : Fin n_q,
        evalMvPoly (b i).1 (X r) * E r q * evalMvPoly (b j).1 (X q) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly ((b i).1 * (b j).1) x) := by
  have hb := hsbp.boundary_exact (b i).2 (b j).2
  rw [← hb]
  simp only [dotProduct, Matrix.mulVec, mvNodalEval_apply, Finset.mul_sum, mul_assoc]

/-- Equivalence between `IsMultidimSBPOperator` on a bounded element $\Omega_k$ and the three-part
basis nodal-sum characterization (`\label{eq:SBP_accuracy}`, `\label{eq:SBP_Ex_accuracy}`,
`template.tex:329-346`). -/
theorem isMultidimSBPOperator_elem_iff_basis_sums {d n_q p : ℕ} {ι : Type*}
    {Ω_k : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω_k) (μ : Fin d)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ)
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) :
    IsMultidimSBPOperator Ω_k p μ X H Q S E D ↔
      (∀ q, X q ∈ closure Ω_k) ∧
      (∀ i : ι, ∀ r : Fin n_q,
        ∑ q : Fin n_q, D r q * evalMvPoly (b i).1 (X q) =
          evalMvPoly (MvPolynomial.pderiv μ (b i).1) (X r)) ∧
      H.PosDef ∧ D = H⁻¹ * Q ∧ Q = S + (2⁻¹ : ℝ) • E ∧ Sᵀ = -S ∧ Eᵀ = E ∧
      (∀ i j : ι,
        ∑ r : Fin n_q, ∑ q : Fin n_q,
            evalMvPoly (b i).1 (X r) * E r q * evalMvPoly (b j).1 (X q) =
          boundaryNormalIntegral Ω_k μ (fun x ↦ evalMvPoly ((b i).1 * (b j).1) x)) := by
  rw [isMultidimSBPOperator_iff_basis hbdd p μ X H Q S E D b]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_)
  · refine forall_congr' fun i ↦ ?_
    simp [funext_iff, Matrix.mulVec, dotProduct]
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Diagonal entries of a degree-$p$ ($1 \le p$) diagonal-norm SBP operator on a bounded
finite-perimeter element $\Omega_k$ form a positive-weight quadrature rule exact on every basis
polynomial of total degree at most $2p - 1$ (`template.tex:348-352`). -/
theorem diag_sbp_elem_quadrature_basis_sum_eq {d n_q p : ℕ} {ι' : Type*}
    {Ω_k : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFinitePerimeterDomain Ω_k)
    (hp : 1 ≤ p) {μ : Fin d} {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ}
    {Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ}
    (hsbp : IsMultidimSBPOperator Ω_k p μ X (Matrix.diagonal w) Q S E D)
    (b' : Module.Basis ι' ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p - 1))) :
    IsExactMvQuadrature Ω_k X w (2 * p - 1) ∧
      ∀ i : ι', ∑ q : Fin n_q, Matrix.diagonal w q q * evalMvPoly (b' i).1 (X q) =
        ∫ x in Ω_k, evalMvPoly (b' i).1 x := by
  have hq := isExactMvQuadrature_of_diag_isMultidimSBPOperator hΩ hp hsbp
  refine ⟨hq, fun i ↦ ?_⟩
  simpa [Matrix.diagonal_apply_eq] using hq.exact (b' i).2

/-- Left-multiplying the strong-form 2D SBP linear-advection residual by $\bm{v}_k^\top
\mathsf{H}_k$ and summing over elements yields the weak-form SBP bilinear expression via
$\mathsf{H}_k \mathsf{D}_k = \mathsf{Q}_k$ and $\mathsf{Q}_k + \mathsf{Q}_k^\top = \mathsf{E}_k$
(`\label{eq:SBP_linear_advection_strong}`, `\label{eq:SBP_linear_advection_weak}`,
`template.tex:358-370`). -/
theorem sbpAdvectionWeakTerm2D_eq_sum_strong {K p : ℕ} {n_q : Fin K → ℕ}
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)}
    {H Qx Sx Ex Dx Qy Sy Ey Dy : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hx : ∀ k : Fin K, IsMultidimSBPOperator (Ω_elem k) p 0 (X k) (H k) (Qx k) (Sx k) (Ex k) (Dx k))
    (hy : ∀ k : Fin K, IsMultidimSBPOperator (Ω_elem k) p 1 (X k) (H k) (Qy k) (Sy k) (Ey k) (Dy k))
    (lamX lamY : ℝ) (u udot v : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    (∑ k : Fin K,
        v k ⬝ᵥ (H k *ᵥ sbpAdvectionStrongResidual2D (Dx k) (Dy k) lamX lamY (u k) (udot k))) =
      sbpAdvectionWeakTerm2D H Qx Qy Ex Ey lamX lamY u udot v := by
  rw [sbpAdvectionWeakTerm2D_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hQxu : Qx k *ᵥ u k = Ex k *ᵥ u k - (Qx k)ᵀ *ᵥ u k := by
    conv_lhs => rw [eq_sub_of_add_eq (hx k).stiffness_add_transpose, Matrix.sub_mulVec]
  have hQyu : Qy k *ᵥ u k = Ey k *ᵥ u k - (Qy k)ᵀ *ᵥ u k := by
    conv_lhs => rw [eq_sub_of_add_eq (hy k).stiffness_add_transpose, Matrix.sub_mulVec]
  rw [sbpAdvectionStrongResidual2D_def, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (hx k).norm_mul_deriv, (hy k).norm_mul_deriv, hQxu, hQyu,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_sub, dotProduct_sub, smul_eq_mul, smul_eq_mul]
  ring

/-- Equivalence between the elementwise strong-form 2D SBP linear-advection equations and the
summed variational weak form (`\label{eq:SBP_linear_advection_strong}`,
`\label{eq:SBP_linear_advection_weak}`, `template.tex:359-370`). -/
theorem forall_sbpAdvectionStrongResidual2D_eq_zero_iff {K p : ℕ} {n_q : Fin K → ℕ}
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)}
    {H Qx Sx Ex Dx Qy Sy Ey Dy : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hx : ∀ k : Fin K, IsMultidimSBPOperator (Ω_elem k) p 0 (X k) (H k) (Qx k) (Sx k) (Ex k) (Dx k))
    (hy : ∀ k : Fin K, IsMultidimSBPOperator (Ω_elem k) p 1 (X k) (H k) (Qy k) (Sy k) (Ey k) (Dy k))
    (lamX lamY : ℝ) (u udot : ∀ k : Fin K, Fin (n_q k) → ℝ) :
    (∀ k : Fin K, sbpAdvectionStrongResidual2D (Dx k) (Dy k) lamX lamY (u k) (udot k) = 0) ↔
      (∀ v : ∀ k : Fin K, Fin (n_q k) → ℝ,
        sbpAdvectionWeakTerm2D H Qx Qy Ex Ey lamX lamY u udot v = 0) := by
  constructor
  · intro hstrong v
    rw [← sbpAdvectionWeakTerm2D_eq_sum_strong hx hy]
    simp [hstrong]
  · intro hweak k₀
    let rk := sbpAdvectionStrongResidual2D (Dx k₀) (Dy k₀) lamX lamY (u k₀) (udot k₀)
    have htest := hweak (Pi.single k₀ rk)
    rw [← sbpAdvectionWeakTerm2D_eq_sum_strong hx hy] at htest
    have hsingle : (∑ k : Fin K, (Pi.single k₀ rk : ∀ k : Fin K, Fin (n_q k) → ℝ) k ⬝ᵥ
          (H k *ᵥ sbpAdvectionStrongResidual2D (Dx k) (Dy k) lamX lamY (u k) (udot k))) =
        rk ⬝ᵥ (H k₀ *ᵥ rk) := by
      rw [Finset.sum_eq_single k₀]
      · simp [rk]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro hm
        exact absurd (Finset.mem_univ k₀) hm
    rw [hsingle] at htest
    by_contra hrk
    have hpos := (hx k₀).posDef_norm.dotProduct_mulVec_pos hrk
    rw [star_trivial, htest] at hpos
    exact lt_irrefl 0 hpos

/-! ### 3. DGD–SBP Matrix Identities (`\label{lem:DGD_SBP_matrices}`) -/

/-- Global DGD mass matrix identity $\tilde{\mathsf{H}} = \sum_{k=1}^K \mathsf{P}_k^\top
\mathsf{H}_k \mathsf{P}_k$ under degree-$2p$ exact element quadratures
(`\label{lem:DGD_SBP_matrices}`, `\label{eq:DGD_SBP_identities}`, `\label{app:DGD_SBP_proof}`,
`template.tex:374-380`, `template.tex:1127-1132`). -/
theorem dgdMassMatrix_eq_sum_prolongation {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p)) :
    dgdMassMatrix Ω_elem b xtilde ν =
      ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * Matrix.diagonal (w k) *
        prolongationMatrix b xtilde (ν k) (X k) := by
  ext i j
  rw [dgdMassMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let φi := dgdLocalBasisPoly b xtilde (ν k) i
  let φj := dgdLocalBasisPoly b xtilde (ν k) j
  have hdeg : φi * φj ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p) :=
    mul_mem_restrictTotalDegree_two_mul
      (dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) i)
      (dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) j)
  have hrhs : ((prolongationMatrix b xtilde (ν k) (X k))ᵀ * Matrix.diagonal (w k) *
        prolongationMatrix b xtilde (ν k) (X k)) i j =
      ∑ q : Fin (n_q k), w k q * evalMvPoly (φi * φj) (X k q) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
      prolongationMatrix_apply_eq_eval, evalMvPoly_mul, φi, φj]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrhs, (hq k).exact hdeg]
  simp_rw [evalMvPoly_mul]
  rfl

/-- Global DGD stiffness matrix identity $\tilde{\mathsf{Q}}_\mu = \sum_{k=1}^K \mathsf{P}_k^\top
\mathsf{Q}_{\mu,k} \mathsf{P}_k$ for element diagonal-norm SBP operators with degree-$2p$ exact
quadrature (`\label{lem:DGD_SBP_matrices}`, `\label{eq:DGD_SBP_identities}`,
`\label{app:DGD_SBP_proof}`, `template.tex:374-381`, `template.tex:1134-1149`). -/
theorem dgdStiffnessMatrix_eq_sum_prolongation {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p)) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ =
      ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * Q k *
        prolongationMatrix b xtilde (ν k) (X k) := by
  ext i j
  rw [dgdStiffnessMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let φi := dgdLocalBasisPoly b xtilde (ν k) i
  let φj := dgdLocalBasisPoly b xtilde (ν k) j
  have hφi := dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) i
  have hφj := dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) j
  have hQcol : Q k *ᵥ mvNodalEval (X k) φj =
      Matrix.diagonal (w k) *ᵥ mvNodalEval (X k) (MvPolynomial.pderiv μ φj) :=
    (hsbp k).stiffness_mvNodalEval hφj
  have hentry : ((prolongationMatrix b xtilde (ν k) (X k))ᵀ * Q k *
        prolongationMatrix b xtilde (ν k) (X k)) i j =
      ∑ r : Fin (n_q k), w k r * evalMvPoly (φi * MvPolynomial.pderiv μ φj) (X k r) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hinner : ∀ r : Fin (n_q k),
        (Q k * prolongationMatrix b xtilde (ν k) (X k)) r j =
          w k r * evalMvPoly (MvPolynomial.pderiv μ φj) (X k r) := fun r ↦ by
      have h1 : (Q k * prolongationMatrix b xtilde (ν k) (X k)) r j =
          (Q k *ᵥ mvNodalEval (X k) φj) r := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, prolongationMatrix_apply_eq_eval, φj]
      rw [h1, hQcol, Matrix.mulVec_diagonal, mvNodalEval_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, prolongationMatrix_apply_eq_eval, hinner r, evalMvPoly_mul]
    ring
  have hdeg := mul_pderiv_mem_restrictTotalDegree_sub_one μ hφi hφj
  have hq_sub := (hq k).mono (Nat.sub_le (2 * p) 1)
  rw [hentry, hq_sub.exact hdeg]
  simp_rw [evalMvPoly_mul]

/-- Global DGD boundary matrix identity $\tilde{\mathsf{E}}_\mu = \sum_{k=1}^K \mathsf{P}_k^\top
\mathsf{E}_{\mu,k} \mathsf{P}_k$ for element diagonal-norm SBP operators
(`\label{lem:DGD_SBP_matrices}`, `\label{eq:DGD_SBP_identities}`, `\label{app:DGD_SBP_proof}`,
`template.tex:374-385`, `template.tex:1151-1157`). -/
theorem dgdBoundaryMatrix_eq_sum_prolongation {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k)) :
    dgdBoundaryMatrix Ω_elem b xtilde ν μ =
      ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * E k *
        prolongationMatrix b xtilde (ν k) (X k) := by
  ext i j
  rw [dgdBoundaryMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let φi := dgdLocalBasisPoly b xtilde (ν k) i
  let φj := dgdLocalBasisPoly b xtilde (ν k) j
  have hquad : ((prolongationMatrix b xtilde (ν k) (X k))ᵀ * E k *
        prolongationMatrix b xtilde (ν k) (X k)) i j =
      mvNodalEval (X k) φi ⬝ᵥ (E k *ᵥ mvNodalEval (X k) φj) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prolongationMatrix_apply_eq_eval,
      dotProduct, Matrix.mulVec, mvNodalEval_apply, φi, φj]
  rw [hquad, (hsbp k).boundary_exact
    (dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) i)
    (dgdLocalBasisPoly_mem_restrictTotalDegree b xtilde (ν k) j)]

/-- Combined assembly identities expressing global DGD mass, stiffness, and boundary operators in
terms of element diagonal-norm SBP matrices and prolongation operators
(`\label{lem:DGD_SBP_matrices}`, `\label{eq:DGD_SBP_identities}`, `template.tex:374-386`). -/
theorem dgd_sbp_matrices {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p)) :
    dgdMassMatrix Ω_elem b xtilde ν =
        ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * Matrix.diagonal (w k) *
          prolongationMatrix b xtilde (ν k) (X k) ∧
      dgdStiffnessMatrix Ω_elem b xtilde ν μ =
        ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * Q k *
          prolongationMatrix b xtilde (ν k) (X k) ∧
      dgdBoundaryMatrix Ω_elem b xtilde ν μ =
        ∑ k : Fin K, (prolongationMatrix b xtilde (ν k) (X k))ᵀ * E k *
          prolongationMatrix b xtilde (ν k) (X k) :=
  ⟨dgdMassMatrix_eq_sum_prolongation b xtilde ν hq,
    dgdStiffnessMatrix_eq_sum_prolongation b xtilde ν hsbp hq,
    dgdBoundaryMatrix_eq_sum_prolongation b xtilde ν hsbp⟩

/-! ### 4. Prolonged SBP and DGD Weak Linear Advection (`\label{thm:DGD_SBP_equiv}`) -/

private lemma sum_prolonged_bilinear_eq {K : ℕ} {n_q : Fin K → ℕ}
    (P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ)
    (M : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ) (vtilde wtilde : Fin K → ℝ) :
    (∑ k : Fin K, (P k *ᵥ vtilde) ⬝ᵥ (M k *ᵥ (P k *ᵥ wtilde))) =
      vtilde ⬝ᵥ ((∑ k : Fin K, (P k)ᵀ * M k * P k) *ᵥ wtilde) := by
  have hterm : ∀ k : Fin K, (P k *ᵥ vtilde) ⬝ᵥ (M k *ᵥ (P k *ᵥ wtilde)) =
      vtilde ⬝ᵥ (((P k)ᵀ * M k * P k) *ᵥ wtilde) := fun k ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp_rw [hterm, ← dotProduct_sum]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm.symm

/-- Substituting $\bm{u}_k = \mathsf{P}_k \tilde{\bm{u}}$, $\dot{\bm{u}}_k = \mathsf{P}_k
\dot{\tilde{\bm{u}}}$, and $\bm{v}_k = \mathsf{P}_k \tilde{\bm{v}}$ into the summed weak 2D SBP
linear-advection form yields the matrix DGD weak form (`\label{thm:DGD_SBP_equiv}`,
`template.tex:392-408`). -/
theorem sbpAdvectionWeakTerm2D_prolonged_eq_dgdAdvectionWeakTerm2D {K p : ℕ}
    {n_k n_q : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Qx Sx Ex Dx Qy Sy Ey Dy : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hx : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 0 (X k) (Matrix.diagonal (w k)) (Qx k) (Sx k) (Ex k)
        (Dx k))
    (hy : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 1 (X k) (Matrix.diagonal (w k)) (Qy k) (Sy k) (Ey k)
        (Dy k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (lamX lamY : ℝ) (utilde udot vtilde : Fin K → ℝ) :
    sbpAdvectionWeakTerm2D (fun k ↦ Matrix.diagonal (w k)) Qx Qy Ex Ey lamX lamY
        (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde)
        (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ udot)
        (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ vtilde) =
      dgdAdvectionWeakTerm2D (dgdMassMatrix Ω_elem b xtilde ν)
        (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdStiffnessMatrix Ω_elem b xtilde ν 1)
        (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdBoundaryMatrix Ω_elem b xtilde ν 1)
        lamX lamY utilde udot vtilde := by
  let P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ :=
    fun k ↦ prolongationMatrix b xtilde (ν k) (X k)
  have hQxt : (dgdStiffnessMatrix Ω_elem b xtilde ν 0)ᵀ =
      ∑ k : Fin K, (P k)ᵀ * (Qx k)ᵀ * P k := by
    rw [dgdStiffnessMatrix_eq_sum_prolongation b xtilde ν hx hq, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hQyt : (dgdStiffnessMatrix Ω_elem b xtilde ν 1)ᵀ =
      ∑ k : Fin K, (P k)ᵀ * (Qy k)ᵀ * P k := by
    rw [dgdStiffnessMatrix_eq_sum_prolongation b xtilde ν hy hq, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [sbpAdvectionWeakTerm2D_def, dgdAdvectionWeakTerm2D_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_prolonged_bilinear_eq P (fun k ↦ Matrix.diagonal (w k)) vtilde udot,
    sum_prolonged_bilinear_eq P (fun k ↦ (Qx k)ᵀ) vtilde utilde,
    sum_prolonged_bilinear_eq P (fun k ↦ (Qy k)ᵀ) vtilde utilde,
    sum_prolonged_bilinear_eq P Ex vtilde utilde,
    sum_prolonged_bilinear_eq P Ey vtilde utilde,
    ← dgdMassMatrix_eq_sum_prolongation b xtilde ν hq, ← hQxt, ← hQyt,
    ← dgdBoundaryMatrix_eq_sum_prolongation b xtilde ν hx,
    ← dgdBoundaryMatrix_eq_sum_prolongation b xtilde ν hy]

/-- Variational equivalence between the prolonged 2D SBP linear-advection weak formulation and the
global DGD weak formulation (`\label{thm:DGD_SBP_equiv}`, `template.tex:392-395`). -/
theorem forall_sbpAdvectionWeakTerm2D_prolonged_eq_zero_iff {K p : ℕ}
    {n_k n_q : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Qx Sx Ex Dx Qy Sy Ey Dy : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hx : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 0 (X k) (Matrix.diagonal (w k)) (Qx k) (Sx k) (Ex k)
        (Dx k))
    (hy : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 1 (X k) (Matrix.diagonal (w k)) (Qy k) (Sy k) (Ey k)
        (Dy k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (lamX lamY : ℝ) (utilde udot : Fin K → ℝ) :
    (∀ vtilde : Fin K → ℝ,
        sbpAdvectionWeakTerm2D (fun k ↦ Matrix.diagonal (w k)) Qx Qy Ex Ey lamX lamY
          (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde)
          (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ udot)
          (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ vtilde) = 0) ↔
      (∀ vtilde : Fin K → ℝ,
        dgdAdvectionWeakTerm2D (dgdMassMatrix Ω_elem b xtilde ν)
          (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdStiffnessMatrix Ω_elem b xtilde ν 1)
          (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdBoundaryMatrix Ω_elem b xtilde ν 1)
          lamX lamY utilde udot vtilde = 0) :=
  forall_congr' fun vtilde ↦ by
    rw [sbpAdvectionWeakTerm2D_prolonged_eq_dgdAdvectionWeakTerm2D b xtilde ν hx hy hq]

/-- Time-dependent form of **Theorem 1** (`\label{thm:DGD_SBP_equiv}`, `template.tex:392-408`):
if $\tilde{\bm{u}} : \mathbb{R} \to \mathbb{R}^K$ is differentiable at $t$ with derivative
$\dot{\tilde{\bm{u}}}$, then $\bm{u}_k(\tau) = \mathsf{P}_k \tilde{\bm{u}}(\tau)$ satisfies
$\frac{\mathrm{d}\bm{u}_k}{\mathrm{d}t} = \mathsf{P}_k \dot{\tilde{\bm{u}}}$, and the weak SBP
advection formulation matches the matrix DGD weak formulation. -/
theorem forall_sbpAdvectionWeakTerm2D_prolonged_hasDerivAt_iff {K p : ℕ}
    {n_k n_q : Fin K → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)} {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Qx Sx Ex Dx Qy Sy Ey Dy : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hx : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 0 (X k) (Matrix.diagonal (w k)) (Qx k) (Sx k) (Ex k)
        (Dx k))
    (hy : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p 1 (X k) (Matrix.diagonal (w k)) (Qy k) (Sy k) (Ey k)
        (Dy k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (lamX lamY : ℝ) {utilde : ℝ → Fin K → ℝ} {udot : Fin K → ℝ} {t : ℝ}
    (hderiv : HasDerivAt utilde udot t) :
    (∀ k : Fin K,
        HasDerivAt (fun τ ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde τ)
          (prolongationMatrix b xtilde (ν k) (X k) *ᵥ udot) t) ∧
      ((∀ vtilde : Fin K → ℝ,
          sbpAdvectionWeakTerm2D (fun k ↦ Matrix.diagonal (w k)) Qx Qy Ex Ey lamX lamY
            (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde t)
            (fun k ↦ deriv (fun τ ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde τ) t)
            (fun k ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ vtilde) = 0) ↔
        (∀ vtilde : Fin K → ℝ,
          dgdAdvectionWeakTerm2D (dgdMassMatrix Ω_elem b xtilde ν)
            (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdStiffnessMatrix Ω_elem b xtilde ν 1)
            (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdBoundaryMatrix Ω_elem b xtilde ν 1)
            lamX lamY (utilde t) udot vtilde = 0)) := by
  have hk : ∀ k : Fin K, HasDerivAt (fun τ ↦ prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde τ)
      (prolongationMatrix b xtilde (ν k) (X k) *ᵥ udot) t :=
    fun k ↦ hasDerivAt_prolongationMatrix_mulVec b xtilde (ν k) (X k) hderiv
  refine ⟨hk, ?_⟩
  simp_rw [fun k ↦ (hk k).deriv]
  exact forall_sbpAdvectionWeakTerm2D_prolonged_eq_zero_iff b xtilde ν hx hy hq lamX lamY
    (utilde t) udot

/-! ### 5. Global DGD Operators Are Dense-Norm SBP Operators (`\label{thm:DGD_operators}`) -/

/-- Symmetry of the global DGD mass matrix $\tilde{\mathsf{H}}^\top = \tilde{\mathsf{H}}$
(`template.tex:444`). -/
theorem dgdMassMatrix_transpose {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) :
    (dgdMassMatrix Ω_elem b xtilde ν)ᵀ = dgdMassMatrix Ω_elem b xtilde ν := by
  ext i j
  simp only [Matrix.transpose_apply, dgdMassMatrix_apply, mul_comm]

/-- Quadratic form identity $\tilde{\bm{u}}^\top \tilde{\mathsf{H}} \tilde{\bm{u}} = \sum_{k=1}^K
\sum_{q=1}^{n_q} (\mathsf{H}_k)_{qq} (\mathsf{P}_k \tilde{\bm{u}})_q^2$ under degree-$2p$ exact
quadrature (`template.tex:445-449`). -/
theorem dotProduct_dgdMassMatrix_mulVec {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (utilde : Fin K → ℝ) :
    utilde ⬝ᵥ (dgdMassMatrix Ω_elem b xtilde ν *ᵥ utilde) =
      ∑ k : Fin K, ∑ q : Fin (n_q k),
        w k q * ((prolongationMatrix b xtilde (ν k) (X k) *ᵥ utilde) q) ^ 2 := by
  rw [dgdMassMatrix_eq_sum_prolongation b xtilde ν hq,
    ← sum_prolonged_bilinear_eq (fun k ↦ prolongationMatrix b xtilde (ν k) (X k))
      (fun k ↦ Matrix.diagonal (w k)) utilde utilde]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- If $\mathrm{rank}([\mathsf{P}_1^\top, \dots, \mathsf{P}_K^\top]) = K$ and $\mathsf{P}_k
\tilde{\bm{u}} = \bm{0}$ for every element $k$, then $\tilde{\bm{u}} = \bm{0}$
(`template.tex:450-454`). -/
theorem eq_zero_of_forall_prolongation_mulVec_eq_zero {K : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ}
    (hrank : Matrix.rank (stackedProlongationTranspose P) = K)
    {utilde : Fin K → ℝ} (hzero : ∀ k : Fin K, P k *ᵥ utilde = 0) :
    utilde = 0 := by
  let M : Matrix (Σ k : Fin K, Fin (n_q k)) (Fin K) ℝ := (stackedProlongationTranspose P)ᵀ
  have hMrank : M.rank = K := by
    rw [Matrix.rank_transpose, hrank]
  have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = K := by
    rwa [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin] at hMrank
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hrange, Module.finrank_fin_fun] at hrn
  have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hker0
  have hMzero : M.mulVecLin utilde = 0 := by
    ext kq
    change (M *ᵥ utilde) kq = 0
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      stackedProlongationTranspose_apply, Pi.zero_apply] using congr_fun (hzero kq.1) kq.2
  exact (Submodule.mem_bot ℝ).1 (hker_bot ▸ LinearMap.mem_ker.2 hMzero)

/-- Any assembled matrix $\sum_{k=1}^K \mathsf{P}_k^\top \mathrm{diag}(\bm{w}_k) \mathsf{P}_k$
with strictly positive weights and $\mathrm{rank}([\mathsf{P}_1^\top, \dots, \mathsf{P}_K^\top])
= K$ is symmetric positive-definite (`template.tex:444-455`). -/
theorem posDef_sum_prolongation_diagonal {K : ℕ} {n_q : Fin K → ℕ}
    {P : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin K) ℝ}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    (hw : ∀ k q, 0 < w k q)
    (hrank : Matrix.rank (stackedProlongationTranspose P) = K) :
    (∑ k : Fin K, (P k)ᵀ * Matrix.diagonal (w k) * P k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · change (∑ k : Fin K, (P k)ᵀ * Matrix.diagonal (w k) * P k)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [← sum_prolonged_bilinear_eq P (fun k ↦ Matrix.diagonal (w k)) u u]
    have hquad : ∀ k : Fin K, (P k *ᵥ u) ⬝ᵥ (Matrix.diagonal (w k) *ᵥ (P k *ᵥ u)) =
        ∑ q : Fin (n_q k), w k q * ((P k *ᵥ u) q) ^ 2 := fun k ↦ by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hquad]
    have hexists : ∃ k : Fin K, P k *ᵥ u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (eq_zero_of_forall_prolongation_mulVec_eq_zero hrank hall)
    obtain ⟨k₀, hk₀⟩ := hexists
    have hexists_q : ∃ q : Fin (n_q k₀), (P k₀ *ᵥ u) q ≠ 0 := by
      by_contra hq0
      push Not at hq0
      exact hk₀ (funext hq0)
    obtain ⟨q₀, hq₀⟩ := hexists_q
    have hterm_pos : 0 < w k₀ q₀ * ((P k₀ *ᵥ u) q₀) ^ 2 :=
      mul_pos (hw k₀ q₀) (sq_pos_of_ne_zero hq₀)
    have hk₀_pos : 0 < ∑ q : Fin (n_q k₀), w k₀ q * ((P k₀ *ᵥ u) q) ^ 2 :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (f := fun q : Fin (n_q k₀) ↦ w k₀ q * ((P k₀ *ᵥ u) q) ^ 2)
        (fun q _ ↦ mul_nonneg (hw k₀ q).le (sq_nonneg _)) (Finset.mem_univ q₀))
    exact lt_of_lt_of_le hk₀_pos (Finset.single_le_sum
      (f := fun k : Fin K ↦ ∑ q : Fin (n_q k), w k q * ((P k *ᵥ u) q) ^ 2)
      (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw k q).le (sq_nonneg _))
      (Finset.mem_univ k₀))

/-- Positive-definiteness of the global DGD mass matrix $\tilde{\mathsf{H}}$ under degree-$2p$
exact element quadratures and full rank of $[\mathsf{P}_1^\top, \dots, \mathsf{P}_K^\top]$
(`\label{thm:DGD_operators}`, `template.tex:444-455`). -/
theorem posDef_dgdMassMatrix {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)}
    {ν : ∀ k : Fin K, Fin (n_k k) → Fin K}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (hrank : Matrix.rank (stackedProlongationTranspose
      (fun k ↦ prolongationMatrix b xtilde (ν k) (X k))) = K) :
    (dgdMassMatrix Ω_elem b xtilde ν).PosDef := by
  rw [dgdMassMatrix_eq_sum_prolongation b xtilde ν hq]
  exact posDef_sum_prolongation_diagonal (fun k q ↦ (hq k).weight_pos q) hrank

/-- Global DGD generalized SBP identity $\tilde{\mathsf{Q}}_\mu + \tilde{\mathsf{Q}}_\mu^\top =
\tilde{\mathsf{E}}_\mu$ derived from element diagonal-norm SBP operators via
$\mathsf{Q}_{\mu,k} + \mathsf{Q}_{\mu,k}^\top = \mathsf{E}_{\mu,k}$ (`\label{thm:DGD_operators}`,
`template.tex:456-460`). -/
theorem dgdStiffnessMatrix_add_transpose_of_sbp {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p)) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ + (dgdStiffnessMatrix Ω_elem b xtilde ν μ)ᵀ =
      dgdBoundaryMatrix Ω_elem b xtilde ν μ := by
  rw [dgdStiffnessMatrix_eq_sum_prolongation b xtilde ν hsbp hq,
    dgdBoundaryMatrix_eq_sum_prolongation b xtilde ν hsbp,
    Matrix.transpose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let Pk := prolongationMatrix b xtilde (ν k) (X k)
  calc Pkᵀ * Q k * Pk + (Pkᵀ * Q k * Pk)ᵀ
      = Pkᵀ * Q k * Pk + Pkᵀ * (Q k)ᵀ * Pk := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Pkᵀ * (Q k + (Q k)ᵀ) * Pk := by
          rw [Matrix.mul_add, Matrix.add_mul]
    _ = Pkᵀ * E k * Pk := by
          rw [(hsbp k).stiffness_add_transpose]

/-- Global DGD generalized SBP identity $\tilde{\mathsf{Q}}_\mu + \tilde{\mathsf{Q}}_\mu^\top =
\tilde{\mathsf{E}}_\mu$ on bounded finite-perimeter elements (`\label{entries}`,
`\label{thm:DGD_operators}`, `template.tex:301-306`, `template.tex:456-460`). -/
theorem dgdStiffnessMatrix_add_transpose {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ + (dgdStiffnessMatrix Ω_elem b xtilde ν μ)ᵀ =
      dgdBoundaryMatrix Ω_elem b xtilde ν μ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, dgdStiffnessMatrix_apply,
    dgdBoundaryMatrix_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let φi := dgdLocalBasisPoly b xtilde (ν k) i
  let φj := dgdLocalBasisPoly b xtilde (ν k) j
  have hint_i : IntegrableOn
      (fun x ↦ evalMvPoly φi x * evalMvPoly (MvPolynomial.pderiv μ φj) x) (Ω_elem k) volume :=
    (((contDiff_evalMvPoly φi).continuous.mul
      (contDiff_evalMvPoly _).continuous).continuousOn.integrableOn_compact
      (h_elem k).isBounded.isCompact_closure).mono_set subset_closure
  have hint_j : IntegrableOn
      (fun x ↦ evalMvPoly φj x * evalMvPoly (MvPolynomial.pderiv μ φi) x) (Ω_elem k) volume :=
    (((contDiff_evalMvPoly φj).continuous.mul
      (contDiff_evalMvPoly _).continuous).continuousOn.integrableOn_compact
      (h_elem k).isBounded.isCompact_closure).mono_set subset_closure
  rw [← integral_add hint_i hint_j,
    ← integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral (h_elem k) μ (φi * φj)]
  refine setIntegral_congr_fun (h_elem k).measurableSet fun x _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, evalMvPoly_add, evalMvPoly_mul, evalMvPoly_mul]
  ring

/-- Skew-symmetry $\tilde{\mathsf{S}}_\mu^\top = -\tilde{\mathsf{S}}_\mu$ of the global DGD skew
matrix (`\label{thm:DGD_operators}`, `template.tex:339`, `template.tex:456-460`). -/
theorem dgdSkewMatrix_transpose {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    (dgdSkewMatrix Ω_elem b xtilde ν μ)ᵀ = -dgdSkewMatrix Ω_elem b xtilde ν μ := by
  rw [dgdSkewMatrix_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← smul_neg, neg_sub]

/-- Symmetry $\tilde{\mathsf{E}}_\mu^\top = \tilde{\mathsf{E}}_\mu$ of the global DGD boundary
matrix (`\label{entries}`, `\label{thm:DGD_operators}`, `template.tex:305`, `template.tex:339`). -/
theorem dgdBoundaryMatrix_transpose {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    (dgdBoundaryMatrix Ω_elem b xtilde ν μ)ᵀ = dgdBoundaryMatrix Ω_elem b xtilde ν μ := by
  ext i j
  simp only [Matrix.transpose_apply, dgdBoundaryMatrix_apply,
    mul_comm (dgdLocalBasisPoly b xtilde _ j) (dgdLocalBasisPoly b xtilde _ i)]

/-- Decomposition $\tilde{\mathsf{Q}}_\mu = \tilde{\mathsf{S}}_\mu + \frac{1}{2}
\tilde{\mathsf{E}}_\mu$ of the global DGD stiffness matrix into skew-symmetric and symmetric
boundary parts (`\label{thm:DGD_operators}`, `template.tex:339`, `template.tex:456-460`). -/
theorem dgdStiffnessMatrix_eq_skew_add_half_boundary {d K p : ℕ} {n_k : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d))
    (ν : ∀ k : Fin K, Fin (n_k k) → Fin K) (μ : Fin d) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ =
      dgdSkewMatrix Ω_elem b xtilde ν μ + (2⁻¹ : ℝ) • dgdBoundaryMatrix Ω_elem b xtilde ν μ := by
  rw [dgdSkewMatrix_def, ← dgdStiffnessMatrix_add_transpose h_elem b xtilde ν μ, ← smul_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-- Polynomial derivative identity $\tilde{\mathsf{Q}}_\mu \tilde{\bm{v}} = \tilde{\mathsf{H}}
\tilde{\bm{v}}'$ on element centroids for any polynomial $V \in \mathbb{P}_p(\mathbb{R}^d)$
(`\label{thm:DGD_operators}`, `template.tex:429-442`). -/
theorem dgdStiffnessMatrix_mulVec_mvNodalEval {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)}
    {ν : ∀ k : Fin K, Fin (n_k k) → Fin K} {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (hunisolv : ∀ k : Fin K,
      IsUnit ((centroidVandermonde b xtilde (ν k))ᵀ * centroidVandermonde b xtilde (ν k)))
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    {V : MvPolynomial (Fin d) ℝ} (hV : V ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    dgdStiffnessMatrix Ω_elem b xtilde ν μ *ᵥ mvNodalEval xtilde V =
      dgdMassMatrix Ω_elem b xtilde ν *ᵥ mvNodalEval xtilde (MvPolynomial.pderiv μ V) := by
  have hsum_mulVec : ∀ (A : Fin K → Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ),
      (∑ k : Fin K, A k) *ᵥ v = ∑ k : Fin K, A k *ᵥ v := fun A v ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [dgdStiffnessMatrix_eq_sum_prolongation b xtilde ν hsbp hq,
    dgdMassMatrix_eq_sum_prolongation b xtilde ν hq, hsum_mulVec, hsum_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, prolongationMatrix_mulVec_mvNodalEval (X k) (hunisolv k) hV,
    ← Matrix.mulVec_mulVec, (hsbp k).stiffness_mvNodalEval hV,
    ← prolongationMatrix_mulVec_mvNodalEval (X k) (hunisolv k)
      (pderiv_mem_restrictTotalDegree μ hV),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Boundary bilinear accuracy $\tilde{\bm{v}}_1^\top \tilde{\mathsf{E}}_\mu \tilde{\bm{v}}_2 =
\int_{\partial^* \Omega} V_1 V_2 n_\mu$ via interior-face cancellation across a finite-perimeter
tessellation of $\Omega$ (`\label{thm:DGD_operators}`, `template.tex:462-470`). -/
theorem dgdBoundaryMatrix_bilinear_mvNodalEval {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)}
    {xtilde : Fin K → EuclideanSpace ℝ (Fin d)}
    {ν : ∀ k : Fin K, Fin (n_k k) → Fin K} {μ : Fin d}
    {X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)}
    {w : ∀ k : Fin K, Fin (n_q k) → ℝ}
    {Q S E D : ∀ k : Fin K, Matrix (Fin (n_q k)) (Fin (n_q k)) ℝ}
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (hΩ : IsFinitePerimeterDomain Ω)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) Ω_elem))
    (hcov : (⋃ k : Fin K, Ω_elem k) =ᵐ[volume] Ω)
    (hunisolv : ∀ k : Fin K,
      IsUnit ((centroidVandermonde b xtilde (ν k))ᵀ * centroidVandermonde b xtilde (ν k)))
    (hsbp : ∀ k : Fin K,
      IsMultidimSBPOperator (Ω_elem k) p μ (X k) (Matrix.diagonal (w k)) (Q k) (S k) (E k) (D k))
    {V W : MvPolynomial (Fin d) ℝ} (hV : V ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hW : W ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    mvNodalEval xtilde V ⬝ᵥ (dgdBoundaryMatrix Ω_elem b xtilde ν μ *ᵥ mvNodalEval xtilde W) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (V * W) x) := by
  rw [dgdBoundaryMatrix_eq_sum_prolongation b xtilde ν hsbp,
    ← sum_prolonged_bilinear_eq (fun k ↦ prolongationMatrix b xtilde (ν k) (X k)) E
      (mvNodalEval xtilde V) (mvNodalEval xtilde W)]
  have hterms : ∀ k : Fin K,
      (prolongationMatrix b xtilde (ν k) (X k) *ᵥ mvNodalEval xtilde V) ⬝ᵥ
          (E k *ᵥ (prolongationMatrix b xtilde (ν k) (X k) *ᵥ mvNodalEval xtilde W)) =
        boundaryNormalIntegral (Ω_elem k) μ (fun x ↦ evalMvPoly (V * W) x) := fun k ↦ by
    rw [prolongationMatrix_mulVec_mvNodalEval (X k) (hunisolv k) hV,
      prolongationMatrix_mulVec_mvNodalEval (X k) (hunisolv k) hW,
      (hsbp k).boundary_exact hV hW]
  simp_rw [hterms]
  exact sum_boundaryNormalIntegral_tessellation Ω_elem Ω h_elem hΩ hdisj hcov
    ((contDiff_evalMvPoly (V * W)).of_le le_top) μ

/-- Global degree-$p$ DGD first-derivative operators $\tilde{\mathsf{D}}_\mu =
\tilde{\mathsf{H}}^{-1} \tilde{\mathsf{Q}}_\mu$ on a non-overlapping finite-perimeter tessellation
of $\Omega$ with degree-$2p$ exact positive-weight element quadratures and full-rank stacked
prolongation matrices are dense-norm multidimensional SBP operators over $\Omega$
(`\label{thm:DGD_operators}`, `template.tex:416-472`). -/
theorem isMultidimSBPOperator_dgdDerivMatrix {d K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin d)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin d)) (w : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (h_int : ∀ k : Fin K, (interior (Ω_elem k)).Nonempty) (hΩ : IsFinitePerimeterDomain Ω)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) Ω_elem))
    (hcov : (⋃ k : Fin K, Ω_elem k) =ᵐ[volume] Ω) (hxtilde : ∀ k : Fin K, xtilde k ∈ closure Ω)
    (hunisolv : ∀ k : Fin K,
      IsUnit ((centroidVandermonde b xtilde (ν k))ᵀ * centroidVandermonde b xtilde (ν k)))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (hrank : Matrix.rank (stackedProlongationTranspose
      (fun k ↦ prolongationMatrix b xtilde (ν k) (X k))) = K) (μ : Fin d) :
    IsMultidimSBPOperator Ω p μ xtilde (dgdMassMatrix Ω_elem b xtilde ν)
      (dgdStiffnessMatrix Ω_elem b xtilde ν μ) (dgdSkewMatrix Ω_elem b xtilde ν μ)
      (dgdBoundaryMatrix Ω_elem b xtilde ν μ) (dgdDerivMatrix Ω_elem b xtilde ν μ) := by
  classical
  choose Q S E D hsbp using fun k ↦
    exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature (h_elem k) (h_int k) (hq k) μ
  have hH_pos : (dgdMassMatrix Ω_elem b xtilde ν).PosDef := posDef_dgdMassMatrix hq hrank
  have hH_det : IsUnit (dgdMassMatrix Ω_elem b xtilde ν).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hH_pos.isUnit
  have hQ_sum := dgdStiffnessMatrix_add_transpose_of_sbp b xtilde ν hsbp hq
  have hQ_decomp : dgdStiffnessMatrix Ω_elem b xtilde ν μ =
      dgdSkewMatrix Ω_elem b xtilde ν μ + (2⁻¹ : ℝ) • dgdBoundaryMatrix Ω_elem b xtilde ν μ := by
    rw [dgdSkewMatrix_def, ← hQ_sum, ← smul_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  refine ⟨hxtilde, ?_, hH_pos, dgdDerivMatrix_def Ω_elem b xtilde ν μ, hQ_decomp,
    dgdSkewMatrix_transpose Ω_elem b xtilde ν μ,
    dgdBoundaryMatrix_transpose Ω_elem b xtilde ν μ, ?_⟩
  · intro V hV
    rw [dgdDerivMatrix_def, ← Matrix.mulVec_mulVec,
      dgdStiffnessMatrix_mulVec_mvNodalEval hunisolv hsbp hq hV,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH_det, Matrix.one_mulVec]
  · intro V hV W hW
    exact dgdBoundaryMatrix_bilinear_mvNodalEval h_elem hΩ hdisj hcov hunisolv hsbp hV hW

/-- Two-dimensional $x$-coordinate specialization $\tilde{\mathsf{D}}_x =
\tilde{\mathsf{H}}^{-1} \tilde{\mathsf{Q}}_x$ showing the global DGD $x$-derivative operator is a
degree-$p$ dense-norm multidimensional SBP operator over $\Omega \subseteq \mathbb{R}^2$
(`\label{thm:DGD_operators}`, `template.tex:416-422`). -/
theorem isMultidimSBPOperator_dgdDerivMatrix_x {K p : ℕ} {n_k n_q : Fin K → ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p))
    (xtilde : Fin K → EuclideanSpace ℝ (Fin 2)) (ν : ∀ k : Fin K, Fin (n_k k) → Fin K)
    (X : ∀ k : Fin K, Fin (n_q k) → EuclideanSpace ℝ (Fin 2)) (w : ∀ k : Fin K, Fin (n_q k) → ℝ)
    (h_elem : ∀ k : Fin K, IsFinitePerimeterDomain (Ω_elem k))
    (h_int : ∀ k : Fin K, (interior (Ω_elem k)).Nonempty) (hΩ : IsFinitePerimeterDomain Ω)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) Ω_elem))
    (hcov : (⋃ k : Fin K, Ω_elem k) =ᵐ[volume] Ω) (hxtilde : ∀ k : Fin K, xtilde k ∈ closure Ω)
    (hunisolv : ∀ k : Fin K,
      IsUnit ((centroidVandermonde b xtilde (ν k))ᵀ * centroidVandermonde b xtilde (ν k)))
    (hq : ∀ k : Fin K, IsExactMvQuadrature (Ω_elem k) (X k) (w k) (2 * p))
    (hrank : Matrix.rank (stackedProlongationTranspose
      (fun k ↦ prolongationMatrix b xtilde (ν k) (X k))) = K) :
    IsMultidimSBPOperator Ω p 0 xtilde (dgdMassMatrix Ω_elem b xtilde ν)
      (dgdStiffnessMatrix Ω_elem b xtilde ν 0) (dgdSkewMatrix Ω_elem b xtilde ν 0)
      (dgdBoundaryMatrix Ω_elem b xtilde ν 0) (dgdDerivMatrix Ω_elem b xtilde ν 0) :=
  isMultidimSBPOperator_dgdDerivMatrix Ω_elem Ω b xtilde ν X w h_elem h_int hΩ hdisj hcov
    hxtilde hunisolv hq hrank 0

end Papers.arxiv_2103_03826
