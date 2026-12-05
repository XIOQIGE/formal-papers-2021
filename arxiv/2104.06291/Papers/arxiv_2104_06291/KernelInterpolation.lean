module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291, https://arxiv.org/abs/2104.06291. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.KernelLOOCV
public import Papers.arxiv_2104_06291.KernelsAndBenchmarks

/-!
# RBF Trial Space, Rippa LOOCV, and Fekete Lebesgue Bounds

This module formalizes the radial basis function (RBF) kernel interpolation setup, leave-one-out
cross-validation (LOOCV) shape-parameter optimization criterion, and Fekete-type cardinal Lagrange
and Lebesgue constant bounds from Sections 2.1, 2.2, and 3.1 (lines 111–150 and 227–249) of Akil
Narayan, Liang Yan, and Tao Zhou, *Optimal design for kernel interpolation: applications to
uncertainty quantification* (`arXiv:2104.06291`).

## Main declarations

* **Section 2.1 (`\eqref{trspace}`, `\eqref{interplant}`, `\eqref{mateq}`, Remark 2)**:
  `rbfKernel`, `rbfKernel_def`, `rbfKernel_symm`, `rbfKernel_self`, `rbfTrialSpace`,
  `rbfTrialSpace_def`, `rbfBasisFun_mem_rbfTrialSpace`, `rbfInterpolant`, `rbfInterpolant_def`,
  `rbfInterpolant_mem_rbfTrialSpace`, `mem_rbfTrialSpace_iff_exists_coeffs`, `rbfMatrix`,
  `rbfMatrix_def`, `rbfMatrix_apply`, `rbfMatrix_isSymm`,
  `rbfInterpolant_apply_node_eq_mulVec`, `rbfInterpolant_eq_on_nodes_iff_mulVec_eq`,
  `rbfInterpCoeffs`, `rbfInterpCoeffs_def`, `rbfMatrix_mulVec_rbfInterpCoeffs`,
  `rbfInterpolant_interpCoeffs_apply_node`, `rbfInterpolant_eq_of_eq_on_nodes`,
  `rbfMatrix_col_eq_of_node_eq`, `rbfMatrix_det_eq_zero_of_node_eq`,
  `rbfMatrix_not_posDef_of_node_eq`, `rbfMatrix_eq_rkhs_collocationMatrix`,
  `rbfInterpCoeffs_eq_rkhs_interpCoeffs`,
  `rbfInterpolant_rkhs_interpCoeffs_eq_kernelInterpolant`,
  `rbfInterpolant_rbfInterpCoeffs_eq_rkhs_kernelInterpolant`.
* **Section 2.2 (`\eqref{errorvector}`, Rippa's LOOCV and optimal shape parameter)**:
  `rbfLoocvError`, `rbfLoocvError_def`, `rbfLoocvError_apply`, `rbfMatrix_inv_diag_pos`,
  `rbfLoocvError_eq_rkhs_loocvResidual`, `norm_toLp_rbfLoocvError_eq_rkhs`,
  `IsOptimalShapeParam`, `isOptimalShapeParam_def`, `isOptimalShapeParam_iff_rkhs`,
  `exists_isOptimalShapeParam_finset`.
* **Section 3.1 (`\eqref{eq:lagrange}`, `\eqref{eq:fekete}`, Fekete cardinal & Lebesgue bounds)**:
  `rbfCardinalLagrange`, `rbfCardinalLagrange_def`, `rbfCardinalLagrange_apply_node`,
  `rbfInterpolant_apply_node_eq_sum_cardinalLagrange`, `rbfCramerLagrange`,
  `rbfCramerLagrange_def`, `rbfCramerLagrange_apply_eq`,
  `rbfCramerLagrange_eq_rkhs_cardinalLagrange`, `rbfCramerLagrange_apply_node`,
  `rbfInterpolant_eq_sum_cramerLagrange`, `sq_rbfCramerLagrange_le_rbfCardinalLagrange`,
  `rbfLebesgueFunction`, `rbfLebesgueFunction_def`, `rbfLebesgueFunction_apply_node`,
  `rbfLebesgueConstant`, `rbfLebesgueConstant_def`, `one_le_rbfLebesgueConstant`,
  `rbfCramerLebesgueFunction`, `rbfCramerLebesgueFunction_apply_node`,
  `rbfCramerLebesgueConstant`, `one_le_rbfCramerLebesgueConstant`, `IsFeketeNodes`,
  `isFeketeNodes_def`, `isFeketeNodes_abs_det_update_le`,
  `abs_rbfCardinalLagrange_le_one_of_isFeketeNodes`,
  `rbfLebesgueFunction_le_card_of_isFeketeNodes`,
  `rbfLebesgueConstant_le_card_of_isFeketeNodes`,
  `abs_rbfCramerLagrange_le_one_of_isFeketeNodes`,
  `rbfCramerLebesgueConstant_le_card_of_isFeketeNodes`.
* **Non-vacuity and separation witnesses on $\mathbb{R}^2$**:
  `rbf_gaussian_finTwo_witness`, `rbf_gaussian_finTwo_coincident_witness`,
  `rbfCardinalLagrange_ne_cramerLagrange_witness`, `isFeketeNodes_gaussian_closedBall_witness`,
  `isOptimalShapeParam_gaussian_finTwo_witness`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`):
* Lines 112–115 (`\eqref{trspace}`): `rbfKernel`, `rbfTrialSpace`.
* Lines 120–135 (`\eqref{interplant}`, `\eqref{mateq}`): `rbfInterpolant`, `rbfMatrix`,
  `rbfMatrix_isSymm`, `rbfInterpolant_apply_node_eq_mulVec`, `rbfInterpCoeffs`,
  `rbfInterpolant_interpCoeffs_apply_node`, `rbfInterpolant_eq_of_eq_on_nodes`.
* Line 139 (Remark 2): `rbfMatrix_col_eq_of_node_eq`, `rbfMatrix_det_eq_zero_of_node_eq`,
  `rbfMatrix_not_posDef_of_node_eq`.
* Lines 143–150 (`\eqref{errorvector}`): `rbfLoocvError`, `rbfMatrix_inv_diag_pos`,
  `rbfLoocvError_eq_rkhs_loocvResidual`, `norm_toLp_rbfLoocvError_eq_rkhs`,
  `IsOptimalShapeParam`, `isOptimalShapeParam_iff_rkhs`, `exists_isOptimalShapeParam_finset`.
* Lines 230–245 (`\eqref{eq:lagrange}`, `\eqref{eq:fekete}`, Lebesgue constant $\Lambda_N \le N$):
  `rbfCardinalLagrange`, `rbfCardinalLagrange_apply_node`, `rbfCramerLagrange`,
  `rbfCramerLagrange_eq_rkhs_cardinalLagrange`, `rbfInterpolant_eq_sum_cramerLagrange`,
  `sq_rbfCramerLagrange_le_rbfCardinalLagrange`, `rbfLebesgueFunction`,
  `rbfLebesgueFunction_apply_node`, `rbfLebesgueConstant`, `one_le_rbfLebesgueConstant`,
  `rbfCramerLebesgueFunction_apply_node`, `one_le_rbfCramerLebesgueConstant`,
  `IsFeketeNodes`, `abs_rbfCardinalLagrange_le_one_of_isFeketeNodes`,
  `rbfLebesgueConstant_le_card_of_isFeketeNodes`,
  `abs_rbfCramerLagrange_le_one_of_isFeketeNodes`,
  `rbfCramerLebesgueConstant_le_card_of_isFeketeNodes`.

## Formalization Notes

In Section 3.1 (`\eqref{eq:lagrange}`, lines 233–236 of `arXiv:2104.06291`), the cardinal Lagrange
functions are written as the symmetric node-substitution determinant ratio
$\tilde{\ell}_j(Z) = \det \mathbf{A}(z_1,\ldots,z_{j-1},Z,z_{j+1},\ldots,z_N) /
\det \mathbf{A}(z_1,\ldots,z_N)$ (`rbfCardinalLagrange`). For symmetric RBF matrices, replacing
node $z_j$ by $Z$ updates both row $j$ and column $j$ (so $\tilde{\ell}_j(Z) =
P_{X_{-j}}(Z)^2 / P_{X_{-j}}(z_j)^2 \ge 0$), whereas Cramer's rule for the true cardinal Lagrange
interpolant $\ell_j(Z) = (\mathbf{A}^{-1} k_\Xi(Z))_j$ (`rbfCramerLagrange`) replaces only column
$j$ by $k_\Xi(Z)$. Both satisfy $\delta_{i, j}$ at the nodes and $|\cdot| \le 1$ at Fekete
configurations (since $|\ell_j(Z)|^2 \le \tilde{\ell}_j(Z)$), while the cardinal expansion
$u_N(Z) = \sum_{j=1}^N u_j \ell_j(Z)$ holds for `rbfCramerLagrange` and fails for
`rbfCardinalLagrange` (`rbfCardinalLagrange_ne_cramerLagrange_witness`).
-/

@[expose] public section

open Filter Function Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2104_06291

/-! ### 1. Kernel Interpolation in Parameter Space (Section 2.1) -/

section KernelInterpolationSetup

/-- Translation-invariant radial basis function (RBF) kernel
$K(x, y) = \Phi(\varepsilon \|x - y\|)$ on $\mathbb{R}^d$ (Section 2.1, line 112 of
`arXiv:2104.06291`). -/
noncomputable def rbfKernel {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ (ε * ‖x - y‖)

/-- Definitional unfolding of `rbfKernel`. -/
theorem rbfKernel_def {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel Φ ε x y = Φ (ε * ‖x - y‖) := rfl

/-- Symmetry of `rbfKernel`: $K(x, y) = K(y, x)$. -/
theorem rbfKernel_symm {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel Φ ε x y = rbfKernel Φ ε y x := by
  rw [rbfKernel_def, rbfKernel_def, norm_sub_rev]

/-- Diagonal value of `rbfKernel`: $K(x, x) = \Phi(0)$. -/
@[simp]
theorem rbfKernel_self {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rbfKernel Φ ε x x = Φ 0 := by
  simp [rbfKernel_def]

/-- Finite-dimensional RBF trial space
$\mathcal{U}_\Xi = \mathrm{span}\{\Phi(\varepsilon \|\cdot - z_j\|) : z_j \in \Xi\}$
generated by trial centers $z_1, \ldots, z_N \in \mathbb{R}^d$ (`\eqref{trspace}`, line 114 of
`arXiv:2104.06291`). -/
noncomputable def rbfTrialSpace {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin N ↦ fun Z ↦ Φ (ε * ‖Z - z j‖))

/-- Definitional unfolding of `rbfTrialSpace`. -/
theorem rbfTrialSpace_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    rbfTrialSpace Φ ε z =
      Submodule.span ℝ (Set.range fun j : Fin N ↦ fun Z ↦ Φ (ε * ‖Z - z j‖)) := rfl

/-- Each shifted radial basis function $Z \mapsto \Phi(\varepsilon \|Z - z_j\|)$ belongs to
`rbfTrialSpace Φ ε z`. -/
theorem rbfBasisFun_mem_rbfTrialSpace {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    (fun Z ↦ Φ (ε * ‖Z - z j‖)) ∈ rbfTrialSpace Φ ε z :=
  Submodule.subset_span ⟨j, rfl⟩

/-- RBF trial function $u_N(Z) = \sum_{j=1}^N c_j \Phi(\varepsilon \|Z - z_j\|)$
(`\eqref{interplant}`, line 121 of `arXiv:2104.06291`). -/
noncomputable def rbfInterpolant {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, c j * Φ (ε * ‖Z - z j‖)

/-- Definitional unfolding of `rbfInterpolant`. -/
theorem rbfInterpolant_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant Φ ε z c Z = ∑ j : Fin N, c j * Φ (ε * ‖Z - z j‖) := rfl

/-- Every `rbfInterpolant` belongs to `rbfTrialSpace Φ ε z`. -/
theorem rbfInterpolant_mem_rbfTrialSpace {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) :
    rbfInterpolant Φ ε z c ∈ rbfTrialSpace Φ ε z := by
  rw [rbfTrialSpace_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, funext fun Z ↦ ?_⟩
  simp [rbfInterpolant_def, smul_eq_mul]

/-- Characterization of membership in `rbfTrialSpace Φ ε z` as existence of an expansion
`rbfInterpolant Φ ε z c`. -/
theorem mem_rbfTrialSpace_iff_exists_coeffs {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    f ∈ rbfTrialSpace Φ ε z ↔ ∃ c : Fin N → ℝ, f = rbfInterpolant Φ ε z c := by
  rw [rbfTrialSpace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, funext fun Z ↦ ?_⟩
    simp [rbfInterpolant_def, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c, funext fun Z ↦ ?_⟩
    simp [rbfInterpolant_def, smul_eq_mul]

/-- Symmetric $N \times N$ RBF interpolation matrix
$\mathbf{A}_{ij} = \Phi(\varepsilon \|z_i - z_j\|)$ (`\eqref{mateq}`, lines 126–135 of
`arXiv:2104.06291`). -/
noncomputable def rbfMatrix {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Φ (ε * ‖z i - z j‖)

/-- Definitional unfolding of `rbfMatrix`. -/
theorem rbfMatrix_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    rbfMatrix Φ ε z = Matrix.of fun i j ↦ Φ (ε * ‖z i - z j‖) := rfl

/-- Entrywise evaluation of `rbfMatrix`. -/
@[simp]
theorem rbfMatrix_apply {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    rbfMatrix Φ ε z i j = Φ (ε * ‖z i - z j‖) := rfl

/-- Symmetry of the RBF interpolation matrix: $\mathbf{A}^T = \mathbf{A}$ (line 135 of
`arXiv:2104.06291`). -/
theorem rbfMatrix_isSymm {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (rbfMatrix Φ ε z).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [norm_sub_rev]

/-- Nodal evaluation of an RBF trial function equals the matrix-vector product
$\mathbf{A} \mathbf{c}$: $u_N(z_i) = (\mathbf{A} \mathbf{c})_i$ (`\eqref{mateq}`, line 133 of
`arXiv:2104.06291`). -/
theorem rbfInterpolant_apply_node_eq_mulVec {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (i : Fin N) :
    rbfInterpolant Φ ε z c (z i) = (rbfMatrix Φ ε z *ᵥ c) i := by
  simp only [rbfInterpolant_def, Matrix.mulVec, dotProduct, rbfMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Equivalence between the nodal interpolation conditions $u_N(z_i) = u_i$ for all $i$ and
the linear system $\mathbf{A} \mathbf{c} = \mathbf{u}$ (`\eqref{mateq}`). -/
theorem rbfInterpolant_eq_on_nodes_iff_mulVec_eq {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c u : Fin N → ℝ) :
    (∀ i : Fin N, rbfInterpolant Φ ε z c (z i) = u i) ↔
      rbfMatrix Φ ε z *ᵥ c = u := by
  simp_rw [rbfInterpolant_apply_node_eq_mulVec, funext_iff]

/-- Unique interpolation coefficient vector $\mathbf{c} = \mathbf{A}^{-1} \mathbf{u}$ for
RBF kernel interpolation (line 135 of `arXiv:2104.06291`). -/
noncomputable def rbfInterpCoeffs {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : Fin N → ℝ :=
  (rbfMatrix Φ ε z)⁻¹ *ᵥ u

/-- Definitional unfolding of `rbfInterpCoeffs`. -/
theorem rbfInterpCoeffs_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    rbfInterpCoeffs Φ ε z u = (rbfMatrix Φ ε z)⁻¹ *ᵥ u := rfl

/-- When `rbfMatrix Φ ε z` is invertible, $\mathbf{A} \mathbf{c} = \mathbf{u}$ for
$\mathbf{c} = \mathrm{rbfInterpCoeffs}\;\Phi\;\varepsilon\;z\;u$. -/
theorem rbfMatrix_mulVec_rbfInterpCoeffs {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (u : Fin N → ℝ) :
    rbfMatrix Φ ε z *ᵥ rbfInterpCoeffs Φ ε z u = u := by
  rw [rbfInterpCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mulVec]

/-- Nodal exactness $u_N(z_i) = u_i$ of the RBF interpolant built from `rbfInterpCoeffs` when
`rbfMatrix Φ ε z` is invertible. -/
theorem rbfInterpolant_interpCoeffs_apply_node {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (u : Fin N → ℝ) (i : Fin N) :
    rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) (z i) = u i := by
  rw [rbfInterpolant_apply_node_eq_mulVec]
  exact congrFun (rbfMatrix_mulVec_rbfInterpCoeffs hA u) i

/-- **Uniqueness of RBF kernel interpolants** (line 135 of `arXiv:2104.06291`): when
`rbfMatrix Φ ε z` is invertible, any trial function $f \in \mathcal{U}_\Xi$ matching $u$
on all nodes $z_i$ equals `rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u)`. -/
theorem rbfInterpolant_eq_of_eq_on_nodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_mem : f ∈ rbfTrialSpace Φ ε z)
    {u : Fin N → ℝ} (hf_node : ∀ i : Fin N, f (z i) = u i) :
    f = rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) := by
  obtain ⟨c, rfl⟩ := (mem_rbfTrialSpace_iff_exists_coeffs Φ ε z f).mp hf_mem
  have hmul : rbfMatrix Φ ε z *ᵥ c = u :=
    (rbfInterpolant_eq_on_nodes_iff_mulVec_eq Φ ε z c u).mp hf_node
  have hc : c = rbfInterpCoeffs Φ ε z u := by
    rw [rbfInterpCoeffs_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      Matrix.one_mulVec]
  rw [hc]

/-- **Remark 2 (duplicate trial centers, column equality)** (line 139 of `arXiv:2104.06291`):
if $z_i = z_j$, then columns $i$ and $j$ of `rbfMatrix Φ ε z` are identical. -/
theorem rbfMatrix_col_eq_of_node_eq {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hz : z i = z j) :
    (rbfMatrix Φ ε z).col i = (rbfMatrix Φ ε z).col j := by
  ext k
  simp [rbfMatrix_apply, hz]

/-- **Remark 2 (duplicate trial centers, singular determinant)** (line 139 of
`arXiv:2104.06291`): if $i \ne j$ and $z_i = z_j$, then $\det \mathbf{A} = 0$. -/
theorem rbfMatrix_det_eq_zero_of_node_eq {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hij : i ≠ j)
    (hz : z i = z j) :
    (rbfMatrix Φ ε z).det = 0 :=
  Matrix.det_zero_of_column_eq hij fun k ↦ congrFun (rbfMatrix_col_eq_of_node_eq hz) k

/-- **Remark 2 (duplicate trial centers, loss of positive definiteness)** (line 139 of
`arXiv:2104.06291`): if $i \ne j$ and $z_i = z_j$, then `rbfMatrix Φ ε z` is not positive
definite. -/
theorem rbfMatrix_not_posDef_of_node_eq {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hij : i ≠ j)
    (hz : z i = z j) :
    ¬ (rbfMatrix Φ ε z).PosDef := fun hpd ↦
  hpd.det_pos.ne' (rbfMatrix_det_eq_zero_of_node_eq hij hz)

/-- **RKHS collocation matrix bridge**: for any positive-semidefinite radial kernel
`hk : Matrix.PosSemidef (rbfKernel Φ ε)`, `rbfMatrix Φ ε z` coincides with
`RKHS.collocationMatrix hk.KolmogorovSpace z`. -/
theorem rbfMatrix_eq_rkhs_collocationMatrix {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfMatrix Φ ε z = RKHS.collocationMatrix hk.KolmogorovSpace z := by
  intro _
  ext i j
  simp [rbfMatrix_apply, RKHS.collocationMatrix_apply, hk.rkhs_kernel_one, rbfKernel_def]

/-- **RKHS coefficient vector bridge**: `rbfInterpCoeffs Φ ε z u` coincides with
`RKHS.interpCoeffs hk.KolmogorovSpace z u`. -/
theorem rbfInterpCoeffs_eq_rkhs_interpCoeffs {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfInterpCoeffs Φ ε z u = RKHS.interpCoeffs hk.KolmogorovSpace z u := by
  intro _
  rw [rbfInterpCoeffs_def, RKHS.interpCoeffs_def, rbfMatrix_eq_rkhs_collocationMatrix hk z]

/-- **RKHS interpolant bridge (given RKHS coefficients)**: pointwise evaluation of
`rbfInterpolant Φ ε z (RKHS.interpCoeffs hk.KolmogorovSpace z u)` agrees with
`RKHS.kernelInterpolant hk.KolmogorovSpace z u`. -/
theorem rbfInterpolant_rkhs_interpCoeffs_eq_kernelInterpolant {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfInterpolant Φ ε z (RKHS.interpCoeffs hk.KolmogorovSpace z u) Z =
      RKHS.kernelInterpolant hk.KolmogorovSpace z u Z := by
  intro _
  rw [rbfInterpolant_def, RKHS.kernelInterpolant_def, ← RKHS.eval_apply Z, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RKHS.eval_apply, hk.rkhs_kerFun_one, rbfKernel_def, mul_comm]

/-- **RKHS interpolant bridge**: pointwise evaluation of
`rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u)` agrees with
`RKHS.kernelInterpolant hk.KolmogorovSpace z u`. -/
theorem rbfInterpolant_rbfInterpCoeffs_eq_rkhs_kernelInterpolant {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z =
      RKHS.kernelInterpolant hk.KolmogorovSpace z u Z := by
  intro _
  rw [rbfInterpCoeffs_eq_rkhs_interpCoeffs hk z u,
    rbfInterpolant_rkhs_interpCoeffs_eq_kernelInterpolant hk z u Z]

end KernelInterpolationSetup

/-! ### 2. Leave-One-Out Cross Validation (Section 2.2) -/

section LeaveOneOutCrossValidation

/-- Rippa's leave-one-out cross-validation (LOOCV) error vector
$e_i(\varepsilon) = c_i / (\mathbf{A}^{-1})_{ii}$ for RBF kernel interpolation (Section 2.2,
line 145 of `arXiv:2104.06291`). -/
noncomputable def rbfLoocvError {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ rbfInterpCoeffs Φ ε z u i / (rbfMatrix Φ ε z)⁻¹ i i

/-- Definitional unfolding of `rbfLoocvError`. -/
theorem rbfLoocvError_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    rbfLoocvError Φ ε z u =
      fun i ↦ rbfInterpCoeffs Φ ε z u i / (rbfMatrix Φ ε z)⁻¹ i i := rfl

/-- Componentwise evaluation of `rbfLoocvError`. -/
@[simp]
theorem rbfLoocvError_apply {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (i : Fin N) :
    rbfLoocvError Φ ε z u i =
      rbfInterpCoeffs Φ ε z u i / (rbfMatrix Φ ε z)⁻¹ i i := rfl

/-- **LOOCV denominator positivity guard**: when `rbfMatrix Φ ε z` is positive definite, every
diagonal entry $(\mathbf{A}^{-1})_{ii}$ is strictly positive, guaranteeing Rippa's LOOCV ratio
$e_i = c_i / (\mathbf{A}^{-1})_{ii}$ has a nonzero denominator. -/
theorem rbfMatrix_inv_diag_pos {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : (rbfMatrix Φ ε z).PosDef) (i : Fin N) :
    0 < (rbfMatrix Φ ε z)⁻¹ i i :=
  hA.inv.diag_pos

/-- **Rippa's LOOCV bridge (componentwise)**: when `hk : Matrix.PosSemidef (rbfKernel Φ ε)` and
`(rbfMatrix Φ ε z).PosDef`, `rbfLoocvError Φ ε z u i` equals the exact leave-one-out
interpolation residual `RKHS.loocvResidual hk.KolmogorovSpace z u i`. -/
theorem rbfLoocvError_eq_rkhs_loocvResidual {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : (rbfMatrix Φ ε z).PosDef)
    (u : Fin N → ℝ) (i : Fin N) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfLoocvError Φ ε z u i = RKHS.loocvResidual hk.KolmogorovSpace z u i := by
  intro _
  have hK : (RKHS.collocationMatrix hk.KolmogorovSpace z).PosDef := by
    rwa [← rbfMatrix_eq_rkhs_collocationMatrix hk z]
  rw [RKHS.loocvResidual_eq_interpCoeffs_div_inv_diag hK u i, rbfLoocvError_apply,
    rbfInterpCoeffs_eq_rkhs_interpCoeffs hk z u, rbfMatrix_eq_rkhs_collocationMatrix hk z]

/-- **Rippa's LOOCV bridge ($\ell^2$ norm)**: when `hk : Matrix.PosSemidef (rbfKernel Φ ε)` and
`(rbfMatrix Φ ε z).PosDef`, the $\ell^2$ norm of `rbfLoocvError Φ ε z u` equals that of
`RKHS.loocvErrorVec hk.KolmogorovSpace z u`. -/
theorem norm_toLp_rbfLoocvError_eq_rkhs {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : (rbfMatrix Φ ε z).PosDef)
    (u : Fin N → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    ‖WithLp.toLp 2 (rbfLoocvError Φ ε z u)‖ =
      ‖WithLp.toLp 2 (RKHS.loocvErrorVec hk.KolmogorovSpace z u)‖ := by
  intro _
  congr 1
  ext i
  simp only [RKHS.loocvErrorVec_apply]
  exact rbfLoocvError_eq_rkhs_loocvResidual hk hA u i

/-- Optimality predicate for a shape parameter $\varepsilon^* \in S$ minimizing the $\ell_2$
norm of the LOOCV error vector over a candidate set $S \subseteq \mathbb{R}$
(`\eqref{errorvector}`, lines 148–150 of `arXiv:2104.06291`). -/
def IsOptimalShapeParam {d N : ℕ} (Φ : ℝ → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    (S : Set ℝ) (εStar : ℝ) : Prop :=
  εStar ∈ S ∧ ∀ ε ∈ S,
    ‖WithLp.toLp 2 (rbfLoocvError Φ εStar z u)‖ ≤
      ‖WithLp.toLp 2 (rbfLoocvError Φ ε z u)‖

/-- Definitional unfolding of `IsOptimalShapeParam`. -/
theorem isOptimalShapeParam_def {d N : ℕ} (Φ : ℝ → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    (S : Set ℝ) (εStar : ℝ) :
    IsOptimalShapeParam Φ z u S εStar =
      (εStar ∈ S ∧ ∀ ε ∈ S,
        ‖WithLp.toLp 2 (rbfLoocvError Φ εStar z u)‖ ≤
          ‖WithLp.toLp 2 (rbfLoocvError Φ ε z u)‖) := rfl

/-- **RKHS characterization of optimal LOOCV shape parameters**: on any candidate set $S$ where
the radial kernel is positive semidefinite and the collocation matrix is positive definite,
`IsOptimalShapeParam Φ z u S εStar` is equivalent to minimizing the exact RKHS leave-one-out
interpolation residual $\ell_2$ norm `‖WithLp.toLp 2 (RKHS.loocvErrorVec _ z u)‖`. -/
theorem isOptimalShapeParam_iff_rkhs {d N : ℕ} {Φ : ℝ → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ} {S : Set ℝ} {εStar : ℝ}
    (hpos : ∀ ε ∈ S,
      Matrix.PosSemidef (rbfKernel (d := d) Φ ε) ∧ (rbfMatrix Φ ε z).PosDef) :
    IsOptimalShapeParam Φ z u S εStar ↔
      ∃ hεStar : εStar ∈ S, ∀ ε (hε : ε ∈ S),
        let : RKHS ℝ (hpos εStar hεStar).1.KolmogorovSpace
          (EuclideanSpace ℝ (Fin d)) ℝ := (hpos εStar hεStar).1.rkhs
        let : RKHS ℝ (hpos ε hε).1.KolmogorovSpace
          (EuclideanSpace ℝ (Fin d)) ℝ := (hpos ε hε).1.rkhs
        ‖WithLp.toLp 2 (RKHS.loocvErrorVec (hpos εStar hεStar).1.KolmogorovSpace z u)‖ ≤
          ‖WithLp.toLp 2 (RKHS.loocvErrorVec (hpos ε hε).1.KolmogorovSpace z u)‖ := by
  constructor
  · rintro ⟨hεStar, hmin⟩
    refine ⟨hεStar, fun ε hε ↦ ?_⟩
    dsimp only
    rw [← norm_toLp_rbfLoocvError_eq_rkhs (hpos εStar hεStar).1 (hpos εStar hεStar).2 u,
      ← norm_toLp_rbfLoocvError_eq_rkhs (hpos ε hε).1 (hpos ε hε).2 u]
    exact hmin ε hε
  · rintro ⟨hεStar, hmin⟩
    refine ⟨hεStar, fun ε hε ↦ ?_⟩
    rw [norm_toLp_rbfLoocvError_eq_rkhs (hpos εStar hεStar).1 (hpos εStar hεStar).2 u,
      norm_toLp_rbfLoocvError_eq_rkhs (hpos ε hε).1 (hpos ε hε).2 u]
    exact hmin ε hε

/-- Existence of an optimal LOOCV shape parameter on any nonempty finite candidate set
$S \subset \mathbb{R}$. -/
theorem exists_isOptimalShapeParam_finset {d N : ℕ} (Φ : ℝ → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ)
    {S : Finset ℝ} (hS : S.Nonempty) :
    ∃ εStar : ℝ, IsOptimalShapeParam Φ z u (S : Set ℝ) εStar := by
  obtain ⟨εStar, hmem, hmin⟩ :=
    Finset.exists_min_image S (fun ε ↦ ‖WithLp.toLp 2 (rbfLoocvError Φ ε z u)‖) hS
  exact ⟨εStar, Finset.mem_coe.mpr hmem, fun ε hε ↦ hmin ε (Finset.mem_coe.mp hε)⟩

end LeaveOneOutCrossValidation

/-! ### 3. Fekete-Type Interpolation Points and Lebesgue Bounds (Section 3.1) -/

section FeketePoints

/-- Cardinal Lagrange determinant ratio
$\tilde{\ell}_j(Z) = \det \mathbf{A}(z_1, \ldots, z_{j-1}, Z, z_{j+1}, \ldots, z_N) /
\det \mathbf{A}(z_1, \ldots, z_N)$ from `\eqref{eq:lagrange}` (lines 233–236 of
`arXiv:2104.06291`). -/
noncomputable def rbfCardinalLagrange {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (rbfMatrix Φ ε (Function.update z j Z)).det / (rbfMatrix Φ ε z).det

/-- Definitional unfolding of `rbfCardinalLagrange`. -/
theorem rbfCardinalLagrange_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    (Z : EuclideanSpace ℝ (Fin d)) :
    rbfCardinalLagrange Φ ε z j Z =
      (rbfMatrix Φ ε (Function.update z j Z)).det / (rbfMatrix Φ ε z).det := rfl

/-- Nodal Kronecker delta property $\tilde{\ell}_j(z_i) = \delta_{i, j}$ for
`rbfCardinalLagrange` when `rbfMatrix Φ ε z` is invertible. -/
theorem rbfCardinalLagrange_apply_node {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (j i : Fin N) :
    rbfCardinalLagrange Φ ε z j (z i) = if i = j then 1 else 0 := by
  rw [rbfCardinalLagrange_def]
  by_cases hij : i = j
  · subst hij
    rw [Function.update_eq_self, div_self ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero]
    simp
  · have hdet0 : (rbfMatrix Φ ε (Function.update z j (z i))).det = 0 :=
      rbfMatrix_det_eq_zero_of_node_eq hij (by simp [hij])
    rw [hdet0, zero_div]
    simp [hij]

/-- At the interpolation nodes $Z = z_i$, the RBF interpolant agrees with the cardinal sum
$\sum_{j=1}^N u_j \tilde{\ell}_j(z_i)$. -/
theorem rbfInterpolant_apply_node_eq_sum_cardinalLagrange {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (u : Fin N → ℝ) (i : Fin N) :
    rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) (z i) =
      ∑ j : Fin N, u j * rbfCardinalLagrange Φ ε z j (z i) := by
  rw [rbfInterpolant_interpCoeffs_apply_node hA u i]
  simp_rw [rbfCardinalLagrange_apply_node hA _ i, mul_ite, mul_one, mul_zero]
  simp

/-- True Cramer-rule cardinal Lagrange interpolant
$\ell_j(Z) = \det(\mathbf{A}[j \leftarrow k_\Xi(Z)]) / \det(\mathbf{A})$, formed by replacing
column $j$ of $\mathbf{A}$ with the kernel evaluation vector
$k_\Xi(Z)_i = \Phi(\varepsilon \|z_i - Z\|)$. -/
noncomputable def rbfCramerLagrange {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((rbfMatrix Φ ε z).updateCol j (fun i ↦ rbfKernel Φ ε (z i) Z)).det /
    (rbfMatrix Φ ε z).det

/-- Definitional unfolding of `rbfCramerLagrange`. -/
theorem rbfCramerLagrange_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    (Z : EuclideanSpace ℝ (Fin d)) :
    rbfCramerLagrange Φ ε z j Z =
      ((rbfMatrix Φ ε z).updateCol j (fun i ↦ rbfKernel Φ ε (z i) Z)).det /
        (rbfMatrix Φ ε z).det := rfl

/-- Explicit inverse-matrix evaluation formula
$\ell_j(Z) = (\mathbf{A}^{-1} k_\Xi(Z))_j$ for `rbfCramerLagrange` when
`rbfMatrix Φ ε z` is invertible. -/
theorem rbfCramerLagrange_apply_eq {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (j : Fin N) (Z : EuclideanSpace ℝ (Fin d)) :
    rbfCramerLagrange Φ ε z j Z =
      ((rbfMatrix Φ ε z)⁻¹ *ᵥ fun i ↦ rbfKernel Φ ε (z i) Z) j := by
  have hdet_unit : IsUnit (rbfMatrix Φ ε z).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hcramer := congrFun
    ((rbfMatrix Φ ε z).det_smul_inv_mulVec_eq_cramer
      (fun i ↦ rbfKernel Φ ε (z i) Z) hdet_unit) j
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcramer
  rw [rbfCramerLagrange_def, div_eq_iff hdet_unit.ne_zero, mul_comm, hcramer]

/-- **RKHS cardinal Lagrange bridge**: via Cramer's rule
(`RKHS.cardinalLagrange_apply_eq_det_updateCol_div`), `rbfCramerLagrange Φ ε z j Z` coincides
with `RKHS.cardinalLagrange hk.KolmogorovSpace z j Z`. -/
theorem rbfCramerLagrange_eq_rkhs_cardinalLagrange {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : (rbfMatrix Φ ε z).PosDef)
    (j : Fin N) (Z : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    rbfCramerLagrange Φ ε z j Z = RKHS.cardinalLagrange hk.KolmogorovSpace z j Z := by
  intro _
  have hK : (RKHS.collocationMatrix hk.KolmogorovSpace z).PosDef := by
    rwa [← rbfMatrix_eq_rkhs_collocationMatrix hk z]
  rw [RKHS.cardinalLagrange_apply_eq_det_updateCol_div hK j Z, rbfCramerLagrange_def,
    rbfMatrix_eq_rkhs_collocationMatrix hk z]
  congr 2
  ext i
  simp [hk.rkhs_kernel_one]

/-- Nodal Kronecker delta property $\ell_j(z_i) = \delta_{i, j}$ for `rbfCramerLagrange`. -/
theorem rbfCramerLagrange_apply_node {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (j i : Fin N) :
    rbfCramerLagrange Φ ε z j (z i) = if i = j then 1 else 0 := by
  rw [rbfCramerLagrange_apply_eq hA j (z i)]
  have hcol : (fun k : Fin N ↦ rbfKernel Φ ε (z k) (z i)) =
      (rbfMatrix Φ ε z) *ᵥ Pi.single i 1 := by
    ext k
    rw [Matrix.mulVec_single_one, Matrix.col_apply, rbfMatrix_apply, rbfKernel_def]
  rw [hcol, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mulVec]
  simp [Pi.single_apply, eq_comm]

/-- **Cardinal Lagrange expansion of the RBF interpolant** (line 230 of `arXiv:2104.06291`):
$u_N(Z) = \sum_{j=1}^N u_j \ell_j(Z)$ for all $Z \in \mathbb{R}^d$. -/
theorem rbfInterpolant_eq_sum_cramerLagrange {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    (u : Fin N → ℝ) (Z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z =
      ∑ j : Fin N, u j * rbfCramerLagrange Φ ε z j Z := by
  simp_rw [rbfCramerLagrange_apply_eq hA _ Z]
  change rbfInterpolant Φ ε z (rbfInterpCoeffs Φ ε z u) Z =
    dotProduct u ((rbfMatrix Φ ε z)⁻¹ *ᵥ fun i ↦ rbfKernel Φ ε (z i) Z)
  have hsymm : (rbfMatrix Φ ε z)⁻¹ᵀ = (rbfMatrix Φ ε z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (rbfMatrix_isSymm Φ ε z).eq]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm,
    ← rbfInterpCoeffs_def, dotProduct, rbfInterpolant_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rbfKernel_def, norm_sub_rev, mul_comm]

/-- **Quadratic comparison between Cramer and node-substitution Lagrange ratios**: when
`hk : Matrix.PosSemidef (rbfKernel Φ ε)` and `(rbfMatrix Φ ε z).PosDef`,
$|\ell_j(Z)|^2 \le \tilde{\ell}_j(Z)$. -/
theorem sq_rbfCramerLagrange_le_rbfCardinalLagrange {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : (rbfMatrix Φ ε z).PosDef)
    (j : Fin N) (Z : EuclideanSpace ℝ (Fin d)) :
    |rbfCramerLagrange Φ ε z j Z| ^ 2 ≤ rbfCardinalLagrange Φ ε z j Z := by
  let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
  have hK : (RKHS.collocationMatrix hk.KolmogorovSpace z).PosDef := by
    rwa [← rbfMatrix_eq_rkhs_collocationMatrix hk z]
  rw [rbfCramerLagrange_eq_rkhs_cardinalLagrange hk hA j Z, rbfCardinalLagrange_def,
    rbfMatrix_eq_rkhs_collocationMatrix hk (Function.update z j Z),
    rbfMatrix_eq_rkhs_collocationMatrix hk z]
  exact RKHS.sq_cardinalLagrange_le_det_update_div hK j Z

/-- Lebesgue function $\Lambda_N(Z) = \sum_{j=1}^N |\tilde{\ell}_j(Z)|$ associated with the
cardinal Lagrange determinant ratios `\eqref{eq:lagrange}` (line 239 of `arXiv:2104.06291`). -/
noncomputable def rbfLebesgueFunction {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, |rbfCardinalLagrange Φ ε z j Z|

/-- Definitional unfolding of `rbfLebesgueFunction`. -/
theorem rbfLebesgueFunction_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (Z : EuclideanSpace ℝ (Fin d)) :
    rbfLebesgueFunction Φ ε z Z = ∑ j : Fin N, |rbfCardinalLagrange Φ ε z j Z| := rfl

/-- Nodal evaluation of `rbfLebesgueFunction`: when `rbfMatrix Φ ε z` is invertible,
$\Lambda_N(z_i) = 1$ at every interpolation node $z_i$. -/
theorem rbfLebesgueFunction_apply_node {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z)) (i : Fin N) :
    rbfLebesgueFunction Φ ε z (z i) = 1 := by
  rw [rbfLebesgueFunction_def]
  simp_rw [rbfCardinalLagrange_apply_node hA _ i, apply_ite abs, abs_one, abs_zero]
  simp

/-- Lebesgue constant $\Lambda_N = \sup_{Z \in I_Z} \sum_{j=1}^N |\tilde{\ell}_j(Z)|$ over a
parameter domain $I_Z \subseteq \mathbb{R}^d$ (line 239 of `arXiv:2104.06291`). -/
noncomputable def rbfLebesgueConstant {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (I_Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (rbfLebesgueFunction Φ ε z '' I_Z)

/-- Definitional unfolding of `rbfLebesgueConstant`. -/
theorem rbfLebesgueConstant_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (I_Z : Set (EuclideanSpace ℝ (Fin d))) :
    rbfLebesgueConstant Φ ε z I_Z = sSup (rbfLebesgueFunction Φ ε z '' I_Z) := rfl

/-- **Lebesgue constant lower bound**: when `rbfMatrix Φ ε z` is invertible, some node $z_i$ lies
in $I_Z$, and `rbfLebesgueFunction Φ ε z '' I_Z` is bounded above, $1 \le \Lambda_N$. -/
theorem one_le_rbfLebesgueConstant {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    {I_Z : Set (EuclideanSpace ℝ (Fin d))} {i : Fin N} (hi : z i ∈ I_Z)
    (hbdd : BddAbove (rbfLebesgueFunction Φ ε z '' I_Z)) :
    1 ≤ rbfLebesgueConstant Φ ε z I_Z := by
  rw [rbfLebesgueConstant_def, ← rbfLebesgueFunction_apply_node hA i]
  exact le_csSup hbdd ⟨z i, hi, rfl⟩

/-- Lebesgue function $\sum_{j=1}^N |\ell_j(Z)|$ of the Cramer-rule cardinal Lagrange
interpolants `rbfCramerLagrange`. -/
noncomputable def rbfCramerLebesgueFunction {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, |rbfCramerLagrange Φ ε z j Z|

/-- Nodal evaluation of `rbfCramerLebesgueFunction`: when `rbfMatrix Φ ε z` is invertible,
$\sum_{j=1}^N |\ell_j(z_i)| = 1$ at every interpolation node $z_i$. -/
theorem rbfCramerLebesgueFunction_apply_node {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z)) (i : Fin N) :
    rbfCramerLebesgueFunction Φ ε z (z i) = 1 := by
  rw [rbfCramerLebesgueFunction]
  simp_rw [rbfCramerLagrange_apply_node hA _ i, apply_ite abs, abs_one, abs_zero]
  simp

/-- Lebesgue constant $\sup_{Z \in I_Z} \sum_{j=1}^N |\ell_j(Z)|$ of the Cramer-rule cardinal
Lagrange interpolants `rbfCramerLagrange`. -/
noncomputable def rbfCramerLebesgueConstant {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (I_Z : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (rbfCramerLebesgueFunction Φ ε z '' I_Z)

/-- **Cramer Lebesgue constant lower bound**: when `rbfMatrix Φ ε z` is invertible, some node $z_i$
lies in $I_Z$, and `rbfCramerLebesgueFunction Φ ε z '' I_Z` is bounded above,
$1 \le \sup_{Z \in I_Z} \sum_{j=1}^N |\ell_j(Z)|$. -/
theorem one_le_rbfCramerLebesgueConstant {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hA : IsUnit (rbfMatrix Φ ε z))
    {I_Z : Set (EuclideanSpace ℝ (Fin d))} {i : Fin N} (hi : z i ∈ I_Z)
    (hbdd : BddAbove (rbfCramerLebesgueFunction Φ ε z '' I_Z)) :
    1 ≤ rbfCramerLebesgueConstant Φ ε z I_Z := by
  rw [rbfCramerLebesgueConstant, ← rbfCramerLebesgueFunction_apply_node hA i]
  exact le_csSup hbdd ⟨z i, hi, rfl⟩

/-- Fekete node configuration predicate (`\eqref{eq:fekete}`, lines 242–244 of
`arXiv:2104.06291`): $z = (z_1, \ldots, z_N) \in I_Z^N$ globally maximizes
$|\det \mathbf{A}(w_1, \ldots, w_N)|$ over all $N$-tuples $w \in I_Z^N$. -/
def IsFeketeNodes {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (I_Z : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j : Fin N, z j ∈ I_Z) ∧
    ∀ w : Fin N → EuclideanSpace ℝ (Fin d), (∀ j : Fin N, w j ∈ I_Z) →
      |(rbfMatrix Φ ε w).det| ≤ |(rbfMatrix Φ ε z).det|

/-- Definitional unfolding of `IsFeketeNodes`. -/
theorem isFeketeNodes_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (I_Z : Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeketeNodes Φ ε I_Z z =
      ((∀ j : Fin N, z j ∈ I_Z) ∧
        ∀ w : Fin N → EuclideanSpace ℝ (Fin d), (∀ j : Fin N, w j ∈ I_Z) →
          |(rbfMatrix Φ ε w).det| ≤ |(rbfMatrix Φ ε z).det|) := rfl

/-- Single-node substitution maximality implied by `IsFeketeNodes`: replacing any single node
$z_j$ by $Z \in I_Z$ does not increase $|\det \mathbf{A}|$. -/
theorem isFeketeNodes_abs_det_update_le {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {I_Z : Set (EuclideanSpace ℝ (Fin d))}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (j : Fin N) {Z : EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ I_Z) :
    |(rbfMatrix Φ ε (Function.update z j Z)).det| ≤ |(rbfMatrix Φ ε z).det| := by
  refine hfek.2 (Function.update z j Z) fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj
    simpa using hZ
  · simpa [hkj] using hfek.1 k

/-- **Fekete cardinal Lagrange bound** (line 245 of `arXiv:2104.06291`): at a Fekete
configuration $z \in I_Z^N$ with invertible interpolation matrix, $|\tilde{\ell}_j(Z)| \le 1$
for all $j \in \{1, \ldots, N\}$ and all $Z \in I_Z$. -/
theorem abs_rbfCardinalLagrange_le_one_of_isFeketeNodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {I_Z : Set (EuclideanSpace ℝ (Fin d))}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (hA : IsUnit (rbfMatrix Φ ε z)) (j : Fin N)
    {Z : EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ I_Z) :
    |rbfCardinalLagrange Φ ε z j Z| ≤ 1 := by
  have hdet_pos : 0 < |(rbfMatrix Φ ε z).det| :=
    abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero
  rw [rbfCardinalLagrange_def, abs_div]
  exact (div_le_one hdet_pos).mpr (isFeketeNodes_abs_det_update_le hfek j hZ)

/-- Pointwise Lebesgue function bound $\Lambda_N(Z) \le N$ for all $Z \in I_Z$ at a Fekete
configuration. -/
theorem rbfLebesgueFunction_le_card_of_isFeketeNodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {I_Z : Set (EuclideanSpace ℝ (Fin d))}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (hA : IsUnit (rbfMatrix Φ ε z))
    {Z : EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ I_Z) :
    rbfLebesgueFunction Φ ε z Z ≤ (N : ℝ) := by
  calc rbfLebesgueFunction Φ ε z Z
      = ∑ j : Fin N, |rbfCardinalLagrange Φ ε z j Z| := rfl
    _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
        abs_rbfCardinalLagrange_le_one_of_isFeketeNodes hfek hA j hZ
    _ = (N : ℝ) := by simp

/-- **Fekete Lebesgue constant bound** (line 245 of `arXiv:2104.06291`): for any nonempty domain
$I_Z \subseteq \mathbb{R}^d$, a Fekete configuration $z \in I_Z^N$ satisfies
$\Lambda_N \le N$. -/
theorem rbfLebesgueConstant_le_card_of_isFeketeNodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {I_Z : Set (EuclideanSpace ℝ (Fin d))} (hIZ : I_Z.Nonempty)
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (hA : IsUnit (rbfMatrix Φ ε z)) :
    rbfLebesgueConstant Φ ε z I_Z ≤ (N : ℝ) := by
  rw [rbfLebesgueConstant_def]
  refine csSup_le (hIZ.image _) ?_
  rintro _ ⟨Z, hZ, rfl⟩
  exact rbfLebesgueFunction_le_card_of_isFeketeNodes hfek hA hZ

/-- **Fekete bound for true Cramer cardinal Lagrange interpolants**: at a Fekete configuration,
$|\ell_j(Z)| \le 1$ for all $j$ and all $Z \in I_Z$. -/
theorem abs_rbfCramerLagrange_le_one_of_isFeketeNodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {I_Z : Set (EuclideanSpace ℝ (Fin d))}
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (hA : (rbfMatrix Φ ε z).PosDef) (j : Fin N)
    {Z : EuclideanSpace ℝ (Fin d)} (hZ : Z ∈ I_Z) :
    |rbfCramerLagrange Φ ε z j Z| ≤ 1 := by
  have hsq : |rbfCramerLagrange Φ ε z j Z| ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    exact (sq_rbfCramerLagrange_le_rbfCardinalLagrange hk hA j Z).trans
      ((le_abs_self _).trans
        (abs_rbfCardinalLagrange_le_one_of_isFeketeNodes hfek hA.isUnit j hZ))
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- **Fekete Lebesgue constant bound for true Cramer cardinal Lagrange interpolants**: for
nonempty $I_Z$, $\sup_{Z \in I_Z} \sum_{j=1}^N |\ell_j(Z)| \le N$. -/
theorem rbfCramerLebesgueConstant_le_card_of_isFeketeNodes {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hk : Matrix.PosSemidef (rbfKernel (d := d) Φ ε))
    {I_Z : Set (EuclideanSpace ℝ (Fin d))} (hIZ : I_Z.Nonempty)
    {z : Fin N → EuclideanSpace ℝ (Fin d)} (hfek : IsFeketeNodes Φ ε I_Z z)
    (hA : (rbfMatrix Φ ε z).PosDef) :
    rbfCramerLebesgueConstant Φ ε z I_Z ≤ (N : ℝ) := by
  rw [rbfCramerLebesgueConstant]
  refine csSup_le (hIZ.image _) ?_
  rintro _ ⟨Z, hZ, rfl⟩
  calc rbfCramerLebesgueFunction Φ ε z Z
      = ∑ j : Fin N, |rbfCramerLagrange Φ ε z j Z| := rfl
    _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
        abs_rbfCramerLagrange_le_one_of_isFeketeNodes hk hfek hA j hZ
    _ = (N : ℝ) := by simp

end FeketePoints

/-! ### 4. Non-Vacuity and Separation Witnesses on $\mathbb{R}^2$ -/

section Witnesses

private noncomputable def witnessNodesFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1]

private lemma witnessNodesFinTwo_injective : Function.Injective witnessNodesFinTwo := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    simp [witnessNodesFinTwo] at h0
  · have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    simp [witnessNodesFinTwo] at h0
  · rfl

private lemma witnessNodesFinTwo_matrix_entries :
    ∀ i j : Fin 2, rbfMatrix gaussianRBF 1 witnessNodesFinTwo i j =
      if i = j then 1 else Real.exp (-1) := fun i j ↦ by
  fin_cases i <;> fin_cases j
  · simp [rbfMatrix_apply, witnessNodesFinTwo]
  · simp [rbfMatrix_apply, witnessNodesFinTwo, gaussianRBF_def]
  · simp [rbfMatrix_apply, witnessNodesFinTwo, gaussianRBF_def]
  · simp [rbfMatrix_apply, witnessNodesFinTwo]

private lemma witnessNodesFinTwo_det_and_inv :
    (rbfMatrix gaussianRBF 1 witnessNodesFinTwo).PosDef ∧
      (rbfMatrix gaussianRBF 1 witnessNodesFinTwo).det = 1 - Real.exp (-2) ∧
      (rbfMatrix gaussianRBF 1 witnessNodesFinTwo)⁻¹ 0 0 = (1 - Real.exp (-2))⁻¹ ∧
      (rbfMatrix gaussianRBF 1 witnessNodesFinTwo)⁻¹ 1 1 = (1 - Real.exp (-2))⁻¹ ∧
      (rbfMatrix gaussianRBF 1 witnessNodesFinTwo)⁻¹ 0 1 =
        -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ ∧
      (rbfMatrix gaussianRBF 1 witnessNodesFinTwo)⁻¹ 1 0 =
        -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ := by
  have hA_pd : (rbfMatrix gaussianRBF 1 witnessNodesFinTwo).PosDef :=
    (isStrictlyPosDefKernel_gaussianRBF (V := EuclideanSpace ℝ (Fin 2))
      one_ne_zero).posDef_of_injective witnessNodesFinTwo_injective
  have hA := witnessNodesFinTwo_matrix_entries
  have hdet : (rbfMatrix gaussianRBF 1 witnessNodesFinTwo).det = 1 - Real.exp (-2) := by
    rw [Matrix.det_fin_two, hA 0 0, hA 1 1, hA 0 1, hA 1 0]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, ← Real.exp_add]
    norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 - Real.exp (-2))⁻¹, -Real.exp (-1) * (1 - Real.exp (-2))⁻¹],
      ![-Real.exp (-1) * (1 - Real.exp (-2))⁻¹, (1 - Real.exp (-2))⁻¹]]
  have hdenom_ne : 1 - Real.exp (-2) ≠ 0 := hdet ▸ hA_pd.det_pos.ne'
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have hmul : rbfMatrix gaussianRBF 1 witnessNodesFinTwo * B = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hA, B, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · calc 1 * (1 - Real.exp (-2))⁻¹ +
            Real.exp (-1) * (-Real.exp (-1) * (1 - Real.exp (-2))⁻¹)
          = (1 - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
        _ = (1 - Real.exp (-2)) * (1 - Real.exp (-2))⁻¹ := by rw [hexp2]
        _ = 1 := mul_inv_cancel₀ hdenom_ne
    · ring
    · ring
    · calc Real.exp (-1) * (-Real.exp (-1) * (1 - Real.exp (-2))⁻¹) +
            1 * (1 - Real.exp (-2))⁻¹
          = (1 - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
        _ = (1 - Real.exp (-2)) * (1 - Real.exp (-2))⁻¹ := by rw [hexp2]
        _ = 1 := mul_inv_cancel₀ hdenom_ne
  have hinv_eq : (rbfMatrix gaussianRBF 1 witnessNodesFinTwo)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  refine ⟨hA_pd, hdet, ?_, ?_, ?_, ?_⟩ <;> simp [hinv_eq, B]

/-- **Concrete 2-node non-vacuity witness on $\mathbb{R}^2$**: for the Gaussian RBF
$\Phi(r) = \exp(-r^2)$ with shape parameter $\varepsilon = 1$ at distinct nodes
$z_0 = (0, 0), z_1 = (1, 0) \in \mathbb{R}^2$ and nodal values $u = (1, 2)$, verifies strict
positive definiteness of $\mathbf{A}$, exact nodal interpolation, Rippa's closed-form LOOCV
errors, and Kronecker-delta cardinal Lagrange evaluation. -/
theorem rbf_gaussian_finTwo_witness :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let u : Fin 2 → ℝ := ![1, 2]
    (rbfMatrix gaussianRBF 1 z).PosDef ∧
      rbfInterpolant gaussianRBF 1 z (rbfInterpCoeffs gaussianRBF 1 z u) (z 0) = 1 ∧
      rbfInterpolant gaussianRBF 1 z (rbfInterpCoeffs gaussianRBF 1 z u) (z 1) = 2 ∧
      rbfLoocvError gaussianRBF 1 z u 0 = 1 - 2 * Real.exp (-1) ∧
      rbfLoocvError gaussianRBF 1 z u 1 = 2 - Real.exp (-1) ∧
      rbfCardinalLagrange gaussianRBF 1 z 0 (z 0) = 1 ∧
      rbfCardinalLagrange gaussianRBF 1 z 0 (z 1) = 0 := by
  intro z u
  change (rbfMatrix gaussianRBF 1 witnessNodesFinTwo).PosDef ∧
    rbfInterpolant gaussianRBF 1 witnessNodesFinTwo
      (rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u) (witnessNodesFinTwo 0) = 1 ∧
    rbfInterpolant gaussianRBF 1 witnessNodesFinTwo
      (rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u) (witnessNodesFinTwo 1) = 2 ∧
    rbfLoocvError gaussianRBF 1 witnessNodesFinTwo u 0 = 1 - 2 * Real.exp (-1) ∧
    rbfLoocvError gaussianRBF 1 witnessNodesFinTwo u 1 = 2 - Real.exp (-1) ∧
    rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 (witnessNodesFinTwo 0) = 1 ∧
    rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 (witnessNodesFinTwo 1) = 0
  obtain ⟨hA_pd, -, hinv00, hinv11, hinv01, hinv10⟩ := witnessNodesFinTwo_det_and_inv
  have hdenom_ne : 1 - Real.exp (-2) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hc0 : rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u 0 =
      (1 - 2 * Real.exp (-1)) / (1 - Real.exp (-2)) := by
    rw [rbfInterpCoeffs_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv00, hinv01]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hc1 : rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u 1 =
      (2 - Real.exp (-1)) / (1 - Real.exp (-2)) := by
    rw [rbfInterpCoeffs_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv10, hinv11]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he0 : rbfLoocvError gaussianRBF 1 witnessNodesFinTwo u 0 = 1 - 2 * Real.exp (-1) := by
    rw [rbfLoocvError_apply, hc0, hinv00, div_inv_eq_mul, div_mul_cancel₀ _ hdenom_ne]
  have he1 : rbfLoocvError gaussianRBF 1 witnessNodesFinTwo u 1 = 2 - Real.exp (-1) := by
    rw [rbfLoocvError_apply, hc1, hinv11, div_inv_eq_mul, div_mul_cancel₀ _ hdenom_ne]
  refine ⟨hA_pd, ?_, ?_, he0, he1, ?_, ?_⟩
  · simpa [u] using rbfInterpolant_interpCoeffs_apply_node hA_pd.isUnit u 0
  · simpa [u] using rbfInterpolant_interpCoeffs_apply_node hA_pd.isUnit u 1
  · simpa using rbfCardinalLagrange_apply_node hA_pd.isUnit 0 0
  · simpa using rbfCardinalLagrange_apply_node hA_pd.isUnit 0 1

/-- **Remark 2 coincident-node singularity witness on $\mathbb{R}^2$**: when two centers coincide
($z_0 = z_1 = 0$), $\det \mathbf{A} = 0$ and $\mathbf{A}$ is not positive definite. -/
theorem rbf_gaussian_finTwo_coincident_witness :
    let zDup : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    (rbfMatrix gaussianRBF 1 zDup).det = 0 ∧ ¬ (rbfMatrix gaussianRBF 1 zDup).PosDef := by
  intro zDup
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have heq : zDup 0 = zDup 1 := rfl
  exact ⟨rbfMatrix_det_eq_zero_of_node_eq hne heq,
    rbfMatrix_not_posDef_of_node_eq hne heq⟩

/-- **Separation witness between `\eqref{eq:lagrange}` and Cramer cardinal Lagrange
interpolants**: on $\mathbb{R}^2$ with Gaussian RBF ($\varepsilon = 1$) at $z_0 = (0, 0),
z_1 = (1, 0)$ and evaluation point $Z = (2, 0)$, the symmetric node-substitution ratio gives
$\tilde{\ell}_0(Z) = 1$, whereas the true Cramer cardinal Lagrange interpolant gives
$\ell_0(Z) = -e^{-2}$ and $\sum_{j=0}^1 u_j \tilde{\ell}_j(Z) \ne u_N(Z)$ for $u = (1, 0)$. -/
theorem rbfCardinalLagrange_ne_cramerLagrange_witness :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let Z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let u : Fin 2 → ℝ := ![1, 0]
    rbfCardinalLagrange gaussianRBF 1 z 0 Z = 1 ∧
      rbfCramerLagrange gaussianRBF 1 z 0 Z = -Real.exp (-2) ∧
      rbfCardinalLagrange gaussianRBF 1 z 0 Z ≠ rbfCramerLagrange gaussianRBF 1 z 0 Z ∧
      ∑ j : Fin 2, u j * rbfCardinalLagrange gaussianRBF 1 z j Z ≠
        rbfInterpolant gaussianRBF 1 z (rbfInterpCoeffs gaussianRBF 1 z u) Z := by
  intro z Z u
  change rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z = 1 ∧
    rbfCramerLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z = -Real.exp (-2) ∧
    rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z ≠
      rbfCramerLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z ∧
    ∑ j : Fin 2, u j * rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo j Z ≠
      rbfInterpolant gaussianRBF 1 witnessNodesFinTwo
        (rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u) Z
  obtain ⟨hA_pd, hdet_z, hinv00, -, hinv01, -⟩ := witnessNodesFinTwo_det_and_inv
  have hdenom_pos : 0 < 1 - Real.exp (-2) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hupd0 : ∀ i j : Fin 2,
      rbfMatrix gaussianRBF 1 (Function.update witnessNodesFinTwo 0 Z) i j =
        if i = j then 1 else Real.exp (-1) := fun i j ↦ by
    have hdiff : Z - witnessNodesFinTwo 1 = EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp [Z, witnessNodesFinTwo]; norm_num
    fin_cases i <;> fin_cases j
    · simp [rbfMatrix_apply]
    · simp [rbfMatrix_apply, hdiff, gaussianRBF_def]
    · have hdiff' : witnessNodesFinTwo 1 - Z = -(EuclideanSpace.single 0 1) := by
        rw [← neg_sub, hdiff]
      simp [rbfMatrix_apply, hdiff', gaussianRBF_def]
    · simp [rbfMatrix_apply]
  have hcard0 : rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z = 1 := by
    rw [rbfCardinalLagrange_def, Matrix.det_fin_two, hupd0 0 0, hupd0 1 1, hupd0 0 1, hupd0 1 0,
      hdet_z]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, ← Real.exp_add]
    norm_num [div_self hdenom_pos.ne']
  have hcram0 : rbfCramerLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z = -Real.exp (-2) := by
    rw [rbfCramerLagrange_apply_eq hA_pd.isUnit 0 Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hinv00, hinv01]
    have hk0 : rbfKernel gaussianRBF 1 (witnessNodesFinTwo 0) Z = Real.exp (-4) := by
      simp [rbfKernel_def, witnessNodesFinTwo, Z, gaussianRBF_def]
      norm_num
    have hk1 : rbfKernel gaussianRBF 1 (witnessNodesFinTwo 1) Z = Real.exp (-1) := by
      have hdiff : witnessNodesFinTwo 1 - Z = -(EuclideanSpace.single 0 1) := by
        ext k
        fin_cases k <;> simp [Z, witnessNodesFinTwo]; norm_num
      simp [rbfKernel_def, hdiff, gaussianRBF_def]
    rw [hk0, hk1]
    have hexp4 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    calc (1 - Real.exp (-2))⁻¹ * Real.exp (-4) +
          -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ * Real.exp (-1)
        = (Real.exp (-4) - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
      _ = (-Real.exp (-2) * (1 - Real.exp (-2))) * (1 - Real.exp (-2))⁻¹ := by
          rw [hexp4, hexp2]
          ring
      _ = -Real.exp (-2) := by field_simp [hdenom_pos.ne']
  have hne_lag : rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z ≠
      rbfCramerLagrange gaussianRBF 1 witnessNodesFinTwo 0 Z := by
    rw [hcard0, hcram0]
    linarith [Real.exp_pos (-2)]
  have hsum_card :
      ∑ j : Fin 2, u j * rbfCardinalLagrange gaussianRBF 1 witnessNodesFinTwo j Z = 1 := by
    rw [Fin.sum_univ_two]
    simp [u, hcard0]
  have hinterp_val :
      rbfInterpolant gaussianRBF 1 witnessNodesFinTwo
        (rbfInterpCoeffs gaussianRBF 1 witnessNodesFinTwo u) Z = -Real.exp (-2) := by
    rw [rbfInterpolant_eq_sum_cramerLagrange hA_pd.isUnit u Z, Fin.sum_univ_two]
    simp [u, hcram0]
  refine ⟨hcard0, hcram0, hne_lag, ?_⟩
  rw [hsum_card, hinterp_val]
  linarith [Real.exp_pos (-2)]

/-- **Unconditional non-degenerate Fekete witness on the unit disk in $\mathbb{R}^2$**: antipodal
points $z_0 = (-1, 0), z_1 = (1, 0)$ form a 2-point Gaussian RBF ($\varepsilon = 1$) Fekete
configuration on $\overline{B}(0, 1) \subset \mathbb{R}^2$ with positive-definite collocation
matrix and both cardinal and Cramer Lebesgue constants trapped in $[1, 2]$. -/
theorem isFeketeNodes_gaussian_closedBall_witness :
    let I_Z : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![-(EuclideanSpace.single 0 1), EuclideanSpace.single 0 1]
    IsFeketeNodes gaussianRBF 1 I_Z z ∧
      (rbfMatrix gaussianRBF 1 z).PosDef ∧
      1 ≤ rbfLebesgueConstant gaussianRBF 1 z I_Z ∧
      rbfLebesgueConstant gaussianRBF 1 z I_Z ≤ 2 ∧
      1 ≤ rbfCramerLebesgueConstant gaussianRBF 1 z I_Z ∧
      rbfCramerLebesgueConstant gaussianRBF 1 z I_Z ≤ 2 := by
  intro I_Z z
  have hdet_eq : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (rbfMatrix gaussianRBF 1 w).det = 1 - Real.exp (-2 * ‖w 0 - w 1‖ ^ 2) := fun w ↦ by
    rw [Matrix.det_fin_two]
    simp only [rbfMatrix_apply, sub_self, norm_zero, mul_zero, gaussianRBF_def, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, neg_zero, Real.exp_zero, one_mul,
      norm_sub_rev (w 1) (w 0), ← Real.exp_add]
    congr 2
    ring
  have hdet_nonneg : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
      0 ≤ (rbfMatrix gaussianRBF 1 w).det := fun w ↦ by
    rw [hdet_eq w]
    have hle : Real.exp (-2 * ‖w 0 - w 1‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w 0 - w 1‖])
    linarith
  have hz_mem : ∀ j : Fin 2, z j ∈ I_Z := fun j ↦ by
    fin_cases j <;> simp [I_Z, z, Metric.mem_closedBall]
  have hz_diff : z 0 - z 1 = (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [z]
    norm_num
  have hz_norm : ‖z 0 - z 1‖ = 2 := by
    rw [hz_diff, norm_smul]
    norm_num
  have hfek : IsFeketeNodes gaussianRBF 1 I_Z z := by
    refine ⟨hz_mem, fun w hw ↦ ?_⟩
    rw [abs_of_nonneg (hdet_nonneg w), abs_of_nonneg (hdet_nonneg z), hdet_eq w, hdet_eq z,
      hz_norm]
    have hw0 : ‖w 0‖ ≤ 1 := by simpa [I_Z, Metric.mem_closedBall] using hw 0
    have hw1 : ‖w 1‖ ≤ 1 := by simpa [I_Z, Metric.mem_closedBall] using hw 1
    have hdist : ‖w 0 - w 1‖ ≤ 2 := (norm_sub_le (w 0) (w 1)).trans (by linarith)
    have hsq : ‖w 0 - w 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (w 0 - w 1)]
    have hexp : Real.exp (-2 * (2 : ℝ) ^ 2) ≤ Real.exp (-2 * ‖w 0 - w 1‖ ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hz_inj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun (congrArg WithLp.ofLp hij) 0
      simp [z] at h0
      linarith
    · have h0 := congrFun (congrArg WithLp.ofLp hij) 0
      simp [z] at h0
      linarith
    · rfl
  have hk_strict := isStrictlyPosDefKernel_gaussianRBF (V := EuclideanSpace ℝ (Fin 2)) one_ne_zero
  have hA_pd : (rbfMatrix gaussianRBF 1 z).PosDef := hk_strict.posDef_of_injective hz_inj
  have hk : Matrix.PosSemidef (rbfKernel (d := 2) gaussianRBF 1) := hk_strict.posSemidef
  have hIZ : I_Z.Nonempty := ⟨z 0, hz_mem 0⟩
  have hbdd_card : BddAbove (rbfLebesgueFunction gaussianRBF 1 z '' I_Z) := by
    refine ⟨(2 : ℝ), ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    simpa using rbfLebesgueFunction_le_card_of_isFeketeNodes hfek hA_pd.isUnit hZ
  have hbdd_cram : BddAbove (rbfCramerLebesgueFunction gaussianRBF 1 z '' I_Z) := by
    refine ⟨(2 : ℝ), ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    calc rbfCramerLebesgueFunction gaussianRBF 1 z Z
        = ∑ j : Fin 2, |rbfCramerLagrange gaussianRBF 1 z j Z| := rfl
      _ ≤ ∑ _j : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
          abs_rbfCramerLagrange_le_one_of_isFeketeNodes hk hfek hA_pd j hZ
      _ = 2 := by norm_num
  refine ⟨hfek, hA_pd,
    one_le_rbfLebesgueConstant hA_pd.isUnit (hz_mem 0) hbdd_card, ?_,
    one_le_rbfCramerLebesgueConstant hA_pd.isUnit (hz_mem 0) hbdd_cram, ?_⟩
  · simpa using rbfLebesgueConstant_le_card_of_isFeketeNodes hIZ hfek hA_pd.isUnit
  · simpa using rbfCramerLebesgueConstant_le_card_of_isFeketeNodes hk hIZ hfek hA_pd

/-- **Unconditional non-degenerate LOOCV shape-parameter witness on $\mathbb{R}^2$**: on the
candidate set $S = \{1, 2\}$ with distinct nodes $z_0 = (0, 0), z_1 = (1, 0)$ and data
$u = (1, 2)$, every Gaussian collocation matrix is positive definite, every inverse diagonal
denominator $(\mathbf{A}^{-1})_{ii}$ is strictly positive, and an optimal LOOCV shape parameter
$\varepsilon^* \in S$ exists. -/
theorem isOptimalShapeParam_gaussian_finTwo_witness :
    let S : Finset ℝ := {1, 2}
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let u : Fin 2 → ℝ := ![1, 2]
    (∀ ε ∈ S, (rbfMatrix gaussianRBF ε z).PosDef) ∧
      (∀ ε ∈ S, ∀ i : Fin 2, 0 < (rbfMatrix gaussianRBF ε z)⁻¹ i i) ∧
      ∃ εStar, IsOptimalShapeParam gaussianRBF z u (S : Set ℝ) εStar := by
  intro S z u
  have hpd : ∀ ε ∈ S, (rbfMatrix gaussianRBF ε z).PosDef := by
    intro ε hε
    have hε_ne : ε ≠ 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hε
      rcases hε with rfl | rfl <;> norm_num
    exact (isStrictlyPosDefKernel_gaussianRBF
      (V := EuclideanSpace ℝ (Fin 2)) hε_ne).posDef_of_injective witnessNodesFinTwo_injective
  have hdiag : ∀ ε ∈ S, ∀ i : Fin 2, 0 < (rbfMatrix gaussianRBF ε z)⁻¹ i i :=
    fun ε hε i ↦ rbfMatrix_inv_diag_pos (hpd ε hε) i
  have hex : ∃ εStar, IsOptimalShapeParam gaussianRBF z u (S : Set ℝ) εStar :=
    exists_isOptimalShapeParam_finset gaussianRBF z u (by simp [S])
  exact ⟨hpd, hdiag, hex⟩

end Witnesses

end Papers.arxiv_2104_06291
