module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Benfenati, Giuseppe Bisazza, Paola Causin, "A Learned-SVD approach for Regularization
in Diffuse Optical Tomography", arXiv:2111.13401 (v2), https://arxiv.org/abs/2111.13401. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.Sparse.TikhonovLasso

/-!
# Rytov Sensitivity Discretization and Elastic-Net Variational Reconstruction in DOT

This module formalizes the discrete Rytov forward operator and the regularized variational inverse
problem for continuous-wave Diffuse Optical Tomography (DOT) from Section 3.3 and Section 5.3 of
Alessandro Benfenati, Giuseppe Bisazza, and Paola Causin,
*A Learned-SVD approach for Regularization in Diffuse Optical Tomography* (`arXiv:2111.13401v2`):

1. **Rytov sensitivity matrix and Green's-function reciprocity**: voxelized sensitivity matrix
   `DiffuseOpticalTomography.rytovSensitivityMatrix` mapping absorption perturbations
   $\delta\mu_a \in \mathbb{R}^{\iota_v}$ to logarithmic boundary fluence fluctuations across
   detector-source pairs in $\iota_d \times \iota_s$, linearity in voxel volumes, inverse scaling in
   the diffusion coefficient $D$, discrete forward evaluation, source-amplitude cancellation, and
   source-detector reciprocity symmetry when the Green's kernel is even.
2. **Discrete regularized variational problem and Elastic-Net optimization**: general
   nonlinear/linear regularized least-squares functional
   `DiffuseOpticalTomography.discreteRegularizedObj`, Elastic-Net penalty
   `DiffuseOpticalTomography.elasticNetPenalty` (built on `Matrix.vecL1Norm` and
   `Matrix.vecL2NormSq`), Rytov Elastic-Net objective
   `DiffuseOpticalTomography.elasticNetObj`, global optimality predicate
   `DiffuseOpticalTomography.IsElasticNetMin`, and exact reduction to
   `Optimization.tikhonovWeightedLassoObj`.
3. **Existence, uniqueness, Tikhonov normal equations, Lasso non-uniqueness, and ISTA**:
   global minimizer existence for all $\alpha > 0$ and $\vartheta \in [0, 1]$, midpoint strong
   convexity and unique global minimizer for $\alpha > 0$ and $\vartheta \in [0, 1)$, pure Tikhonov
   ($\vartheta = 0$) normal-equation equivalence and unique solvability, an explicit collinear pure
   Lasso ($\vartheta = 1$) non-uniqueness witness showing sharpness of $\vartheta < 1$, and
   fixed-point optimality and unconditional convergence of the Elastic-Net ISTA iteration
   `DiffuseOpticalTomography.elasticNetIstaStep` under the sharp smoothness bound
   `DiffuseOpticalTomography.elasticNetSmoothLipBound`.
4. **Concrete two-dimensional DOT witness**: instantiation of `rytovSensitivityMatrix` in
   `EuclideanSpace ℝ (Fin 2)` with diffusion coefficient $D = 10/3$, exponential Green's kernel
   $G(z) = \exp(-\|z\|)$, two boundary detectors, two near-boundary sources, and two interior
   voxels, establishing strict positivity, voxel distinguishability, unique $\vartheta = 1/2$
   Elastic-Net solvability, and unconditional ISTA convergence.

## Main declarations

* `DiffuseOpticalTomography.rytovSensitivityMatrix`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_apply`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_mulVec_apply`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_apply_of_eq_mul_green`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_swap_apply`.
* `DiffuseOpticalTomography.discreteRegularizedObj`,
  `DiffuseOpticalTomography.elasticNetPenalty`, `DiffuseOpticalTomography.elasticNetObj`,
  `DiffuseOpticalTomography.IsElasticNetMin`,
  `DiffuseOpticalTomography.elasticNetObj_eq_tikhonovWeightedLassoObj`,
  `DiffuseOpticalTomography.isElasticNetMin_iff_isTikhonovWeightedLassoMin`.
* `DiffuseOpticalTomography.exists_isElasticNetMin`,
  `DiffuseOpticalTomography.elasticNetObj_midpoint_le`,
  `DiffuseOpticalTomography.isElasticNetMin_unique`,
  `DiffuseOpticalTomography.existsUnique_isElasticNetMin`,
  `DiffuseOpticalTomography.isElasticNetMin_zero_iff_normal_eq`,
  `DiffuseOpticalTomography.existsUnique_tikhonov_normal_eq`,
  `DiffuseOpticalTomography.collinearLassoDesign`,
  `DiffuseOpticalTomography.isElasticNetMin_collinearLassoDesign_nonunique`.
* `DiffuseOpticalTomography.elasticNetIstaStep`,
  `DiffuseOpticalTomography.isElasticNetMin_iff_elasticNetIstaStep_eq`,
  `DiffuseOpticalTomography.elasticNetSmoothLipBound`,
  `DiffuseOpticalTomography.vecL2NormSq_mulVec_add_le_elasticNetSmoothLipBound`,
  `DiffuseOpticalTomography.exists_isElasticNetMin_and_tendsto_elasticNetIstaStep`,
  `DiffuseOpticalTomography.existsUnique_isElasticNetMin_and_tendsto_elasticNetIstaStep`,
  `DiffuseOpticalTomography.tendsto_elasticNetIstaStep_of_smoothLipBound`.
* `DiffuseOpticalTomography.exampleSensitivityMatrix`,
  `DiffuseOpticalTomography.exampleSensitivityMatrix_entry_pos`,
  `DiffuseOpticalTomography.exampleSensitivityMatrix_ne_zero`,
  `DiffuseOpticalTomography.existsUnique_isElasticNetMin_exampleSensitivityMatrix`.

## Source correspondence

* `variational.tex`, `` and Green's-function reciprocity discussion:
  `DiffuseOpticalTomography.rytovSensitivityMatrix`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_apply`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_smul_voxVol`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_mul_D`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_apply_of_eq_mul_green`,
  `DiffuseOpticalTomography.rytovSensitivityMatrix_swap_apply`.
* `variational.tex`, ``:
  `DiffuseOpticalTomography.rytovSensitivityMatrix_mulVec_apply`.
* `variational.tex`, ``, ``, ``:
  `DiffuseOpticalTomography.discreteRegularizedObj`,
  `DiffuseOpticalTomography.discreteRegularizedObj_zero_reg`.
* `variational.tex`, `` and `numexp.tex`, `` (Elastic-Net
  paragraph): `Matrix.vecL1Norm`, `DiffuseOpticalTomography.elasticNetPenalty`,
  `DiffuseOpticalTomography.elasticNetObj`, `DiffuseOpticalTomography.IsElasticNetMin`,
  `DiffuseOpticalTomography.exists_isElasticNetMin`,
  `DiffuseOpticalTomography.existsUnique_isElasticNetMin`,
  `DiffuseOpticalTomography.isElasticNetMin_zero_iff_normal_eq`,
  `DiffuseOpticalTomography.isElasticNetMin_collinearLassoDesign_nonunique`,
  `DiffuseOpticalTomography.elasticNetIstaStep`,
  `DiffuseOpticalTomography.exists_isElasticNetMin_and_tendsto_elasticNetIstaStep`,
  `DiffuseOpticalTomography.existsUnique_isElasticNetMin_exampleSensitivityMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Matrix
export PaperLib.Matrix (vecL1Norm vecL1Norm_def vecL1Norm_nonneg vecL2NormSq vecL2NormSq_def
  vecL2NormSq_eq_zero_iff vecL2NormSq_neg vecL2NormSq_nonneg)
end Matrix

open Filter Matrix Topology

namespace DiffuseOpticalTomography

/-! ### 1. Rytov sensitivity matrix and Green's-function reciprocity -/

section RytovSensitivity

/-- Discrete Rytov sensitivity matrix $J \in \mathbb{R}^{(\iota_d \times \iota_s) \times \iota_v}$
with entry
$J_{(l, k), j} = \frac{\Delta V_j}{U_0(s_k, d_l)} G(d_l - r_j) \frac{1}{D} U_0(s_k, r_j)$
for diffusion coefficient $D$, Green's kernel $G$, background fluence kernel $U_0$, detector
positions `detPos`, source positions `srcPos`, voxel centroids `voxCenter`, and voxel volumes
`voxVol`. -/
def rytovSensitivityMatrix {d : ℕ} {ιd ιs ιv : Type*}
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) : Matrix (ιd × ιs) ιv ℝ :=
  Matrix.of fun p j ↦
    (voxVol j / U₀ (srcPos p.2) (detPos p.1)) *
      G (detPos p.1 - voxCenter j) * (1 / D) * U₀ (srcPos p.2) (voxCenter j)

/-- Definitional expansion of `DiffuseOpticalTomography.rytovSensitivityMatrix`. -/
theorem rytovSensitivityMatrix_def {d : ℕ} {ιd ιs ιv : Type*}
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol =
      Matrix.of fun p j ↦
        (voxVol j / U₀ (srcPos p.2) (detPos p.1)) *
          G (detPos p.1 - voxCenter j) * (1 / D) * U₀ (srcPos p.2) (voxCenter j) := rfl

/-- Entrywise evaluation of `rytovSensitivityMatrix` at detector `l`, source `k`, and voxel `j`. -/
@[simp, grind =]
theorem rytovSensitivityMatrix_apply {d : ℕ} {ιd ιs ιv : Type*}
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) (l : ιd) (k : ιs) (j : ιv) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol (l, k) j =
      (voxVol j / U₀ (srcPos k) (detPos l)) *
        G (detPos l - voxCenter j) * (1 / D) * U₀ (srcPos k) (voxCenter j) := rfl

/-- Vanishing voxel volumes produce the zero Rytov sensitivity matrix. -/
@[simp, grind =]
theorem rytovSensitivityMatrix_zero_voxVol {d : ℕ} {ιd ιs ιv : Type*}
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d)) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter 0 = 0 := by
  ext ⟨l, k⟩ j
  simp

/-- Homogeneity of `rytovSensitivityMatrix` with respect to uniform rescaling of voxel volumes. -/
@[simp, grind =]
theorem rytovSensitivityMatrix_smul_voxVol {d : ℕ} {ιd ιs ιv : Type*}
    (c D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter (c • voxVol) =
      c • rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol := by
  ext ⟨l, k⟩ j
  simp only [rytovSensitivityMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `rytovSensitivityMatrix` in the voxel volume vector. -/
theorem rytovSensitivityMatrix_add_voxVol {d : ℕ} {ιd ιs ιv : Type*}
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol₁ voxVol₂ : ιv → ℝ) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter (voxVol₁ + voxVol₂) =
      rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol₁ +
        rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol₂ := by
  ext ⟨l, k⟩ j
  simp only [rytovSensitivityMatrix_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Inverse-proportionality of `rytovSensitivityMatrix` under scaling the diffusion coefficient `D`
by `c`. -/
theorem rytovSensitivityMatrix_mul_D {d : ℕ} {ιd ιs ιv : Type*}
    (c D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) :
    rytovSensitivityMatrix (c * D) G U₀ detPos srcPos voxCenter voxVol =
      c⁻¹ • rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol := by
  ext ⟨l, k⟩ j
  simp only [rytovSensitivityMatrix_apply, Matrix.smul_apply, smul_eq_mul, one_div, mul_inv]
  ring

/-- Rescaling the diffusion coefficient by `c ≠ 0` and multiplying the matrix by `c` recovers the
original Rytov sensitivity matrix. -/
theorem smul_rytovSensitivityMatrix_mul_D {d : ℕ} {ιd ιs ιv : Type*}
    {c : ℝ} (hc : c ≠ 0) (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) :
    c • rytovSensitivityMatrix (c * D) G U₀ detPos srcPos voxCenter voxVol =
      rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol := by
  rw [rytovSensitivityMatrix_mul_D, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Discrete forward Rytov evaluation at detector-source pair `(l, k)`: applying
`rytovSensitivityMatrix` to an absorption perturbation `δμ` computes the background-normalized
voxel quadrature of the modified Helmholtz Green's-function convolution. -/
theorem rytovSensitivityMatrix_mulVec_apply {d : ℕ} {ιd ιs ιv : Type*} [Fintype ιv]
    (D : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol δμ : ιv → ℝ) (l : ιd) (k : ιs) :
    (rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol *ᵥ δμ) (l, k) =
      (U₀ (srcPos k) (detPos l))⁻¹ *
        ∑ j, voxVol j * G (detPos l - voxCenter j) * (δμ j / D) * U₀ (srcPos k) (voxCenter j) := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rytovSensitivityMatrix_apply]
  simp only [div_eq_mul_inv]
  ring

/-- Source-intensity cancellation in Rytov normalization: when the background fluence has the
Green's-function form $U_0(x, y) = c \, G(x - y)$ with nonzero source amplitude $c \ne 0$, the
sensitivity entry depends solely on $G$ and is independent of $c$. -/
theorem rytovSensitivityMatrix_apply_of_eq_mul_green {d : ℕ} {ιd ιs ιv : Type*}
    {D c : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : c ≠ 0) (hU₀ : ∀ x y, U₀ x y = c * G (x - y))
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) (l : ιd) (k : ιs) (j : ιv) :
    rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol (l, k) j =
      (voxVol j / G (srcPos k - detPos l)) *
        G (detPos l - voxCenter j) * (1 / D) * G (srcPos k - voxCenter j) := by
  rw [rytovSensitivityMatrix_apply, hU₀ (srcPos k) (detPos l), hU₀ (srcPos k) (voxCenter j)]
  simp only [div_eq_mul_inv, mul_inv]
  calc voxVol j * (c⁻¹ * (G (srcPos k - detPos l))⁻¹) *
        G (detPos l - voxCenter j) * (1 * D⁻¹) * (c * G (srcPos k - voxCenter j))
      = (c * c⁻¹) * (voxVol j * (G (srcPos k - detPos l))⁻¹ *
          G (detPos l - voxCenter j) * (1 * D⁻¹) * G (srcPos k - voxCenter j)) := by ring
    _ = voxVol j * (G (srcPos k - detPos l))⁻¹ *
          G (detPos l - voxCenter j) * (1 * D⁻¹) * G (srcPos k - voxCenter j) := by
        rw [mul_inv_cancel₀ hc, one_mul]

/-- Reciprocity symmetry of the Rytov sensitivity matrix: when the Green's kernel $G$ is even
($G(-z) = G(z)$) and $U_0(x, y) = c \, G(x - y)$, interchanging the roles of detector `detPos l`
and source `srcPos k` yields the identical voxel sensitivity entry, with source-independent Green's
formula when $c \ne 0$. -/
theorem rytovSensitivityMatrix_swap_apply {d : ℕ} {ιd ιs ιv : Type*}
    {D c : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ z, G (-z) = G z) (hU₀ : ∀ x y, U₀ x y = c * G (x - y))
    (detPos : ιd → EuclideanSpace ℝ (Fin d))
    (srcPos : ιs → EuclideanSpace ℝ (Fin d))
    (voxCenter : ιv → EuclideanSpace ℝ (Fin d))
    (voxVol : ιv → ℝ) (l : ιd) (k : ιs) (j : ιv) :
    rytovSensitivityMatrix D G U₀ srcPos detPos voxCenter voxVol (k, l) j =
      rytovSensitivityMatrix D G U₀ detPos srcPos voxCenter voxVol (l, k) j := by
  rw [rytovSensitivityMatrix_apply, rytovSensitivityMatrix_apply,
    hU₀ (detPos l) (srcPos k), hU₀ (detPos l) (voxCenter j),
    hU₀ (srcPos k) (detPos l), hU₀ (srcPos k) (voxCenter j),
    show detPos l - srcPos k = -(srcPos k - detPos l) by abel, hG]
  ring

end RytovSensitivity

/-! ### 2. Regularized variational objective and Elastic-Net bridge -/

section ElasticNetObjective

/-- General discrete regularized least-squares objective
$\frac{1}{2}\|F(x) - y\|_2^2 + \alpha R(x)$ for a forward parameter-to-measurement operator
$F : \mathbb{R}^n \to \mathbb{R}^m$, regularization functional $R : \mathbb{R}^n \to \mathbb{R}$,
regularization parameter $\alpha \in \mathbb{R}$, and measurement vector $y \in \mathbb{R}^m$. -/
def discreteRegularizedObj {m n : Type*} [Fintype m]
    (F : (n → ℝ) → (m → ℝ)) (R : (n → ℝ) → ℝ) (α : ℝ) (y : m → ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (F x - y) + α * R x

/-- Definitional expansion of `DiffuseOpticalTomography.discreteRegularizedObj`. -/
theorem discreteRegularizedObj_def {m n : Type*} [Fintype m]
    (F : (n → ℝ) → (m → ℝ)) (R : (n → ℝ) → ℝ) (α : ℝ) (y : m → ℝ) (x : n → ℝ) :
    discreteRegularizedObj F R α y x =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (F x - y) + α * R x := rfl

/-- At $\alpha = 0$, `discreteRegularizedObj` reduces to the unregularized least-squares
discrepancy $\frac{1}{2}\|F(x) - y\|_2^2$. -/
@[simp, grind =]
theorem discreteRegularizedObj_zero_reg {m n : Type*} [Fintype m]
    (F : (n → ℝ) → (m → ℝ)) (R : (n → ℝ) → ℝ) (y : m → ℝ) (x : n → ℝ) :
    discreteRegularizedObj F R 0 y x = (1 / 2 : ℝ) * Matrix.vecL2NormSq (F x - y) := by
  simp [discreteRegularizedObj_def]

/-- Nonnegativity of `discreteRegularizedObj` when $\alpha \ge 0$ and $R(x) \ge 0$. -/
theorem discreteRegularizedObj_nonneg {m n : Type*} [Fintype m]
    {F : (n → ℝ) → (m → ℝ)} {R : (n → ℝ) → ℝ} {α : ℝ} {y : m → ℝ} {x : n → ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R x) :
    0 ≤ discreteRegularizedObj F R α y x := by
  rw [discreteRegularizedObj_def]
  exact add_nonneg (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)) (mul_nonneg hα hR)

/-- Elastic-Net regularization functional $\vartheta \|x\|_1 + (1 - \vartheta)\|x\|_2^2$ combining
$\ell_1$ sparsity and squared $\ell_2$ Tikhonov penalization with mixing parameter $\vartheta$. -/
def elasticNetPenalty {n : Type*} [Fintype n] (ϑ : ℝ) (x : n → ℝ) : ℝ :=
  ϑ * Matrix.vecL1Norm x + (1 - ϑ) * Matrix.vecL2NormSq x

/-- Definitional expansion of `DiffuseOpticalTomography.elasticNetPenalty`. -/
theorem elasticNetPenalty_def {n : Type*} [Fintype n] (ϑ : ℝ) (x : n → ℝ) :
    elasticNetPenalty ϑ x = ϑ * Matrix.vecL1Norm x + (1 - ϑ) * Matrix.vecL2NormSq x := rfl

/-- `elasticNetPenalty` vanishes at the origin. -/
@[simp, grind =]
theorem elasticNetPenalty_zero_right {n : Type*} [Fintype n] (ϑ : ℝ) :
    elasticNetPenalty ϑ (0 : n → ℝ) = 0 := by
  simp [elasticNetPenalty_def]

/-- Negation invariance of `elasticNetPenalty`. -/
@[simp, grind =]
theorem elasticNetPenalty_neg {n : Type*} [Fintype n] (ϑ : ℝ) (x : n → ℝ) :
    elasticNetPenalty ϑ (-x) = elasticNetPenalty ϑ x := by
  simp [elasticNetPenalty_def]

/-- At $\vartheta = 0$, `elasticNetPenalty` reduces to the pure squared $\ell_2$ Tikhonov
penalty. -/
@[simp, grind =]
theorem elasticNetPenalty_zero_left {n : Type*} [Fintype n] (x : n → ℝ) :
    elasticNetPenalty 0 x = Matrix.vecL2NormSq x := by
  simp [elasticNetPenalty_def]

/-- At $\vartheta = 1$, `elasticNetPenalty` reduces to the pure $\ell_1$ penalty
`Matrix.vecL1Norm`. -/
@[simp, grind =]
theorem elasticNetPenalty_one_left {n : Type*} [Fintype n] (x : n → ℝ) :
    elasticNetPenalty 1 x = Matrix.vecL1Norm x := by
  simp [elasticNetPenalty_def]

/-- Nonnegativity of `elasticNetPenalty` for mixing weights $\vartheta \in [0, 1]$. -/
theorem elasticNetPenalty_nonneg {n : Type*} [Fintype n] {ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (x : n → ℝ) :
    0 ≤ elasticNetPenalty ϑ x := by
  rw [elasticNetPenalty_def]
  exact add_nonneg (mul_nonneg hϑ0 (Matrix.vecL1Norm_nonneg x))
    (mul_nonneg (sub_nonneg.mpr hϑ1) (Matrix.vecL2NormSq_nonneg x))

/-- Linearized Rytov Elastic-Net objective
$\frac{1}{2}\|J x - y\|_2^2 + \alpha (\vartheta \|x\|_1 + (1 - \vartheta)\|x\|_2^2)$. -/
def elasticNetObj {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (x : n → ℝ) : ℝ :=
  discreteRegularizedObj J.mulVec (elasticNetPenalty ϑ) α y x

/-- Definitional expansion of `DiffuseOpticalTomography.elasticNetObj`. -/
theorem elasticNetObj_def {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (x : n → ℝ) :
    elasticNetObj J y α ϑ x = discreteRegularizedObj J.mulVec (elasticNetPenalty ϑ) α y x := rfl

/-- Expanded form of `elasticNetObj` in terms of `Matrix.vecL2NormSq` and `Matrix.vecL1Norm`. -/
theorem elasticNetObj_eq {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (x : n → ℝ) :
    elasticNetObj J y α ϑ x =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) +
        α * (ϑ * Matrix.vecL1Norm x + (1 - ϑ) * Matrix.vecL2NormSq x) := rfl

/-- At $\alpha = 0$, `elasticNetObj` reduces to the unregularized Rytov least-squares objective. -/
@[simp, grind =]
theorem elasticNetObj_zero_alpha {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (ϑ : ℝ) (x : n → ℝ) :
    elasticNetObj J y 0 ϑ x = (1 / 2 : ℝ) * Matrix.vecL2NormSq (J *ᵥ x - y) := by
  simp [elasticNetObj_def]

/-- Nonnegativity of `elasticNetObj` for $\alpha \ge 0$ and $\vartheta \in [0, 1]$. -/
theorem elasticNetObj_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ : ℝ}
    (hα : 0 ≤ α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (x : n → ℝ) :
    0 ≤ elasticNetObj J y α ϑ x :=
  discreteRegularizedObj_nonneg hα (elasticNetPenalty_nonneg hϑ0 hϑ1 x)

/-- Global optimality predicate asserting that `xStar` minimizes `elasticNetObj J y α ϑ` over
$\mathbb{R}^n$. -/
def IsElasticNetMin {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (xStar : n → ℝ) : Prop :=
  ∀ x : n → ℝ, elasticNetObj J y α ϑ xStar ≤ elasticNetObj J y α ϑ x

/-- Definitional expansion of `DiffuseOpticalTomography.IsElasticNetMin`. -/
theorem isElasticNetMin_def {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (xStar : n → ℝ) :
    IsElasticNetMin J y α ϑ xStar =
      (∀ x : n → ℝ, elasticNetObj J y α ϑ xStar ≤ elasticNetObj J y α ϑ x) := rfl

/-- Unfolding equivalence for `DiffuseOpticalTomography.IsElasticNetMin`. -/
@[simp, grind =]
theorem isElasticNetMin_iff {m n : Type*} [Fintype m] [Fintype n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ : ℝ} {xStar : n → ℝ} :
    IsElasticNetMin J y α ϑ xStar ↔
      ∀ x : n → ℝ, elasticNetObj J y α ϑ xStar ≤ elasticNetObj J y α ϑ x := Iff.rfl

/-- Exact algebraic bridge identifying `elasticNetObj` with
`Optimization.tikhonovWeightedLassoObj` with identity Tikhonov operator $W = I_n$, zero target
$d = 0$, quadratic weight $\kappa = 2\alpha(1 - \vartheta)$, and uniform $\ell_1$ weight
$w_i = \alpha \vartheta$. -/
theorem elasticNetObj_eq_tikhonovWeightedLassoObj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (x : n → ℝ) :
    elasticNetObj J y α ϑ x =
      Optimization.tikhonovWeightedLassoObj J y (1 : Matrix n n ℝ) 0
        (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) x := by
  rw [elasticNetObj_eq, Matrix.vecL1Norm_def, Optimization.tikhonovWeightedLassoObj_def,
    show y - J *ᵥ x = -(J *ᵥ x - y) by abel, Matrix.vecL2NormSq_neg, Matrix.one_mulVec, sub_zero,
    ← Finset.mul_sum]
  ring

/-- Exact equivalence between `IsElasticNetMin` and `Optimization.IsTikhonovWeightedLassoMin`. -/
theorem isElasticNetMin_iff_isTikhonovWeightedLassoMin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ : ℝ) (xStar : n → ℝ) :
    IsElasticNetMin J y α ϑ xStar ↔
      Optimization.IsTikhonovWeightedLassoMin J y (1 : Matrix n n ℝ) 0
        (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) xStar := by
  rw [isElasticNetMin_iff, Optimization.isTikhonovWeightedLassoMin_iff]
  exact forall_congr' fun x ↦ by
    rw [elasticNetObj_eq_tikhonovWeightedLassoObj, elasticNetObj_eq_tikhonovWeightedLassoObj]

end ElasticNetObjective

/-! ### 3. Existence, uniqueness, Tikhonov normal equations, and Lasso non-uniqueness -/

section MinimizerTheory

section GeneralIndex

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Global minimizer existence for the DOT Elastic-Net problem across the entire parameter range
$\alpha > 0$ and $\vartheta \in [0, 1]$ (including both pure Tikhonov $\vartheta = 0$ and pure
Lasso $\vartheta = 1$). -/
theorem exists_isElasticNetMin (J : Matrix m n ℝ) (y : m → ℝ) {α ϑ : ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) :
    ∃ xStar : n → ℝ, IsElasticNetMin J y α ϑ xStar := by
  classical
  simp_rw [isElasticNetMin_iff_isTikhonovWeightedLassoMin]
  rcases eq_or_lt_of_le hϑ1 with rfl | hlt
  · exact Optimization.exists_isTikhonovWeightedLassoMin
      (by norm_num) (fun _ ↦ by linarith)
  · have hκ : 0 < 2 * α * (1 - ϑ) := mul_pos (mul_pos two_pos hα) (sub_pos.mpr hlt)
    have hw : ∀ _ : n, 0 ≤ α * ϑ := fun _ ↦ mul_nonneg hα.le hϑ0
    have hinj : Function.Injective (1 : Matrix n n ℝ).mulVec := fun u v huv ↦ by
      simpa only [Matrix.one_mulVec] using huv
    exact Optimization.exists_isTikhonovWeightedLassoMin_of_injective hκ hw hinj

/-- Midpoint strong-convexity defect lower bound for `elasticNetObj` when $\alpha \vartheta \ge 0$:
$\frac{1}{8}\|J(u - v)\|_2^2 + \frac{\alpha(1 - \vartheta)}{4}\|u - v\|_2^2 \le
\frac{1}{2}(E(u) + E(v)) - E(\frac{1}{2}(u + v))$. -/
theorem elasticNetObj_midpoint_le (J : Matrix m n ℝ) (y : m → ℝ) {α ϑ : ℝ}
    (hαϑ : 0 ≤ α * ϑ) (u v : n → ℝ) :
    (1 / 8 : ℝ) * Matrix.vecL2NormSq (J *ᵥ (u - v)) +
        (α * (1 - ϑ) / 4) * Matrix.vecL2NormSq (u - v) ≤
      (1 / 2 : ℝ) * (elasticNetObj J y α ϑ u + elasticNetObj J y α ϑ v) -
        elasticNetObj J y α ϑ ((1 / 2 : ℝ) • (u + v)) := by
  classical
  have hmid := Optimization.tikhonovWeightedLassoObj_midpoint_le
    (A := J) (y := y) (W := (1 : Matrix n n ℝ)) (d := 0) (κ := 2 * α * (1 - ϑ))
    (w := fun _ ↦ α * ϑ) (fun _ ↦ hαϑ) u v
  rw [Matrix.one_mulVec, ← elasticNetObj_eq_tikhonovWeightedLassoObj,
    ← elasticNetObj_eq_tikhonovWeightedLassoObj,
    ← elasticNetObj_eq_tikhonovWeightedLassoObj] at hmid
  linarith

/-- Strict midpoint convexity of `elasticNetObj` whenever $\alpha > 0$, $0 \le \vartheta < 1$, and
$u \ne v$. -/
theorem elasticNetObj_midpoint_lt (J : Matrix m n ℝ) (y : m → ℝ) {α ϑ : ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) {u v : n → ℝ} (huv : u ≠ v) :
    elasticNetObj J y α ϑ ((1 / 2 : ℝ) • (u + v)) <
      (1 / 2 : ℝ) * (elasticNetObj J y α ϑ u + elasticNetObj J y α ϑ v) := by
  have hmid := elasticNetObj_midpoint_le J y (mul_nonneg hα.le hϑ0) u v
  have hJ_nn : 0 ≤ (1 / 8 : ℝ) * Matrix.vecL2NormSq (J *ᵥ (u - v)) :=
    mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)
  have hdiff_pos : 0 < Matrix.vecL2NormSq (u - v) :=
    lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg _) fun h0 ↦
      huv (sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp h0.symm))
  have hpos : 0 < (α * (1 - ϑ) / 4) * Matrix.vecL2NormSq (u - v) :=
    mul_pos (div_pos (mul_pos hα (sub_pos.mpr hϑ1)) (by positivity)) hdiff_pos
  linarith

/-- Uniqueness of the global minimizer of `elasticNetObj` whenever $\alpha > 0$ and
$0 \le \vartheta < 1$. -/
theorem isElasticNetMin_unique {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ : ℝ} {x₁ x₂ : n → ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hx₁ : IsElasticNetMin J y α ϑ x₁) (hx₂ : IsElasticNetMin J y α ϑ x₂) :
    x₁ = x₂ := by
  classical
  rw [isElasticNetMin_iff_isTikhonovWeightedLassoMin] at hx₁ hx₂
  exact Optimization.isTikhonovWeightedLassoMin_unique_of_injective
    (mul_pos (mul_pos two_pos hα) (sub_pos.mpr hϑ1))
    (fun _ ↦ mul_nonneg hα.le hϑ0)
    (fun u v huv ↦ by simpa only [Matrix.one_mulVec] using huv) hx₁ hx₂

/-- Existence and uniqueness of the global Elastic-Net minimizer for all $\alpha > 0$ and
$0 \le \vartheta < 1$ (covering pure Tikhonov $\vartheta = 0$ and balanced Elastic-Net
$\vartheta = 1/2$). -/
theorem existsUnique_isElasticNetMin (J : Matrix m n ℝ) (y : m → ℝ) {α ϑ : ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) :
    ∃! xStar : n → ℝ, IsElasticNetMin J y α ϑ xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isElasticNetMin J y hα hϑ0 hϑ1.le
  exact ⟨xStar, hxStar, fun x hx ↦ isElasticNetMin_unique hα hϑ0 hϑ1 hx hxStar⟩

/-- Normal-equation characterization of pure Tikhonov regularization ($\vartheta = 0$): for any
$\alpha \ge 0$, `xStar` globally minimizes `elasticNetObj J y α 0` if and only if it solves the
linear normal system $(J^\top J + 2\alpha I_n) x^* = J^\top y$. -/
theorem isElasticNetMin_zero_iff_normal_eq [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) {α : ℝ} (hα : 0 ≤ α) (xStar : n → ℝ) :
    IsElasticNetMin J y α 0 xStar ↔
      (Jᵀ * J + (2 * α) • (1 : Matrix n n ℝ)) *ᵥ xStar = Jᵀ *ᵥ y := by
  rw [isElasticNetMin_iff_isTikhonovWeightedLassoMin,
    Optimization.isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq (t := 1)
      (by linarith) (fun _ ↦ by simp) one_pos,
    Optimization.tikhonovIstaStep_def,
    show (1 : ℝ) • (fun _ : n ↦ α * 0) = 0 by ext; simp,
    Optimization.vecSoftThreshold_zero_left, one_smul, sub_eq_self,
    Optimization.tikhonovSmoothGrad_def]
  have hgrad :
      Jᵀ *ᵥ (J *ᵥ xStar - y) +
          (2 * α * (1 - 0)) • ((1 : Matrix n n ℝ)ᵀ *ᵥ ((1 : Matrix n n ℝ) *ᵥ xStar - 0)) =
        (Jᵀ * J + (2 * α) • (1 : Matrix n n ℝ)) *ᵥ xStar - Jᵀ *ᵥ y := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.transpose_one, Matrix.one_mulVec,
      sub_zero, sub_zero, mul_one, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  rw [hgrad, sub_eq_zero]

/-- Unique solvability of the Tikhonov normal system $(J^\top J + 2\alpha I_n) x^* = J^\top y$ for
every $\alpha > 0$. -/
theorem existsUnique_tikhonov_normal_eq [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) {α : ℝ} (hα : 0 < α) :
    ∃! xStar : n → ℝ, (Jᵀ * J + (2 * α) • (1 : Matrix n n ℝ)) *ᵥ xStar = Jᵀ *ᵥ y := by
  simp_rw [← isElasticNetMin_zero_iff_normal_eq J y hα.le]
  exact existsUnique_isElasticNetMin J y hα le_rfl zero_lt_one

end GeneralIndex

/-- Explicit $1 \times 2$ collinear design matrix $J = \begin{bmatrix} 1 & 1 \end{bmatrix}$ used
to witness non-uniqueness at the pure Lasso endpoint $\vartheta = 1$. -/
def collinearLassoDesign : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `DiffuseOpticalTomography.collinearLassoDesign`. -/
theorem collinearLassoDesign_def :
    collinearLassoDesign = Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ) := rfl

/-- Every entry of `collinearLassoDesign` equals `1`. -/
@[simp, grind =]
theorem collinearLassoDesign_apply (i : Fin 1) (j : Fin 2) :
    collinearLassoDesign i j = 1 := rfl

/-- Sharpness of $\vartheta < 1$ for Elastic-Net uniqueness: at the pure Lasso endpoint
$\vartheta = 1$ with $\alpha = 1$, $J = \begin{bmatrix} 1 & 1 \end{bmatrix}$, and $y = [2]$, both
$x^{(1)} = [1, 0]^\top$ and $x^{(2)} = [0, 1]^\top$ are distinct global minimizers of
`elasticNetObj J y 1 1`. -/
theorem isElasticNetMin_collinearLassoDesign_nonunique :
    IsElasticNetMin collinearLassoDesign ![2] 1 1 ![1, 0] ∧
      IsElasticNetMin collinearLassoDesign ![2] 1 1 ![0, 1] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] ∧
      ¬ ∃! xStar : Fin 2 → ℝ, IsElasticNetMin collinearLassoDesign ![2] 1 1 xStar := by
  have heval : ∀ x : Fin 2 → ℝ,
      elasticNetObj collinearLassoDesign ![2] 1 1 x =
        (1 / 2 : ℝ) * (x 0 + x 1 - 2) ^ 2 + (|x 0| + |x 1|) := fun x ↦ by
    rw [elasticNetObj_eq, Matrix.vecL1Norm_def, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, dotProduct,
      collinearLassoDesign_apply, Matrix.cons_val_zero]
    ring
  have hlow : ∀ x : Fin 2 → ℝ, (3 / 2 : ℝ) ≤ elasticNetObj collinearLassoDesign ![2] 1 1 x :=
    fun x ↦ by
      rw [heval x]
      nlinarith [sq_nonneg (x 0 + x 1 - 1), le_abs_self (x 0), le_abs_self (x 1)]
  have hmin₁ : IsElasticNetMin collinearLassoDesign ![2] 1 1 ![1, 0] := fun x ↦ by
    have hx := hlow x
    rw [heval ![1, 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith
  have hmin₂ : IsElasticNetMin collinearLassoDesign ![2] 1 1 ![0, 1] := fun x ↦ by
    have hx := hlow x
    rw [heval ![0, 1]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    linarith
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  exact ⟨hmin₁, hmin₂, hne, fun ⟨_, _, huniq⟩ ↦ hne ((huniq _ hmin₁).trans (huniq _ hmin₂).symm)⟩

end MinimizerTheory

/-! ### 4. Elastic-Net ISTA iteration, fixed-point optimality, and unconditional convergence -/

section ElasticNetIsta

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Forward-backward ISTA iteration step for the Rytov Elastic-Net objective:
$T_t(x) = S_{t\alpha\vartheta}\bigl(x - t(J^\top(J x - y) + 2\alpha(1 - \vartheta)x)\bigr)$. -/
def elasticNetIstaStep [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ t : ℝ) (x : n → ℝ) : n → ℝ :=
  Optimization.tikhonovIstaStep J y (1 : Matrix n n ℝ) 0
    (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) t x

/-- Definitional expansion of `DiffuseOpticalTomography.elasticNetIstaStep`. -/
theorem elasticNetIstaStep_def [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ t : ℝ) (x : n → ℝ) :
    elasticNetIstaStep J y α ϑ t x =
      Optimization.tikhonovIstaStep J y (1 : Matrix n n ℝ) 0
        (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) t x := rfl

/-- Explicit soft-thresholding formula for `elasticNetIstaStep`. -/
theorem elasticNetIstaStep_eq_vecSoftThreshold [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ t : ℝ) (x : n → ℝ) :
    elasticNetIstaStep J y α ϑ t x =
      Optimization.vecSoftThreshold (fun _ ↦ t * α * ϑ)
        (x - t • (Jᵀ *ᵥ (J *ᵥ x - y) + (2 * α * (1 - ϑ)) • x)) := by
  rw [elasticNetIstaStep_def, Optimization.tikhonovIstaStep_def,
    Optimization.tikhonovSmoothGrad_def, Matrix.transpose_one, Matrix.one_mulVec, sub_zero,
    Matrix.one_mulVec]
  congr 1
  ext
  simp [mul_assoc]

/-- Coordinatewise evaluation of `elasticNetIstaStep` via `Real.softThreshold`. -/
@[simp, grind =]
theorem elasticNetIstaStep_apply [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ t : ℝ) (x : n → ℝ) (i : n) :
    elasticNetIstaStep J y α ϑ t x i =
      Real.softThreshold (t * α * ϑ)
        (x i - t * ((Jᵀ *ᵥ (J *ᵥ x - y)) i + 2 * α * (1 - ϑ) * x i)) := by
  rw [elasticNetIstaStep_eq_vecSoftThreshold, Optimization.vecSoftThreshold_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- Continuity of the Elastic-Net ISTA map `elasticNetIstaStep J y α ϑ t`. -/
@[continuity, fun_prop]
theorem continuous_elasticNetIstaStep [DecidableEq n]
    (J : Matrix m n ℝ) (y : m → ℝ) (α ϑ t : ℝ) :
    Continuous (elasticNetIstaStep J y α ϑ t) := by
  rw [show elasticNetIstaStep J y α ϑ t =
      Optimization.tikhonovIstaStep J y (1 : Matrix n n ℝ) 0
        (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) t from
    funext (elasticNetIstaStep_def J y α ϑ t)]
  exact Optimization.continuous_tikhonovIstaStep J y (1 : Matrix n n ℝ) 0
    (2 * α * (1 - ϑ)) (fun _ ↦ α * ϑ) t

/-- Fixed-point optimality characterization: for $\alpha \ge 0$, $\vartheta \in [0, 1]$, and step
size $t > 0$, `xStar` globally minimizes `elasticNetObj J y α ϑ` if and only if it is a fixed point
of `elasticNetIstaStep J y α ϑ t`. -/
theorem isElasticNetMin_iff_elasticNetIstaStep_eq [DecidableEq n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ t : ℝ} {xStar : n → ℝ}
    (hα : 0 ≤ α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (ht : 0 < t) :
    IsElasticNetMin J y α ϑ xStar ↔ elasticNetIstaStep J y α ϑ t xStar = xStar := by
  rw [isElasticNetMin_iff_isTikhonovWeightedLassoMin, elasticNetIstaStep_def]
  exact Optimization.isTikhonovWeightedLassoMin_iff_tikhonovIstaStep_eq
    (mul_nonneg (mul_nonneg two_pos.le hα) (sub_nonneg.mpr hϑ1))
    (fun _ ↦ mul_nonneg hα hϑ0) ht

/-- Sharp Frobenius smoothness constant $\|J\|_F^2 + 2\alpha(1 - \vartheta)$ for the smooth
quadratic part $\frac{1}{2}\|J x - y\|_2^2 + \alpha(1 - \vartheta)\|x\|_2^2$ of the Elastic-Net
objective. -/
def elasticNetSmoothLipBound (J : Matrix m n ℝ) (α ϑ : ℝ) : ℝ :=
  (∑ i, ∑ j, (J i j) ^ 2) + 2 * α * (1 - ϑ)

/-- Definitional expansion of `DiffuseOpticalTomography.elasticNetSmoothLipBound`. -/
theorem elasticNetSmoothLipBound_def (J : Matrix m n ℝ) (α ϑ : ℝ) :
    elasticNetSmoothLipBound J α ϑ = (∑ i, ∑ j, (J i j) ^ 2) + 2 * α * (1 - ϑ) := rfl

/-- Nonnegativity of `elasticNetSmoothLipBound` for $\alpha \ge 0$ and $\vartheta \le 1$. -/
theorem elasticNetSmoothLipBound_nonneg {J : Matrix m n ℝ} {α ϑ : ℝ}
    (hα : 0 ≤ α) (hϑ1 : ϑ ≤ 1) :
    0 ≤ elasticNetSmoothLipBound J α ϑ := by
  rw [elasticNetSmoothLipBound_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (mul_nonneg two_pos.le hα) (sub_nonneg.mpr hϑ1))

/-- Strict positivity of `elasticNetSmoothLipBound` whenever $\alpha > 0$ and $\vartheta < 1$. -/
theorem elasticNetSmoothLipBound_pos_of_lt_one (J : Matrix m n ℝ) {α ϑ : ℝ}
    (hα : 0 < α) (hϑ1 : ϑ < 1) :
    0 < elasticNetSmoothLipBound J α ϑ := by
  rw [elasticNetSmoothLipBound_def]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_pos (mul_pos two_pos hα) (sub_pos.mpr hϑ1))

/-- Quadratic smoothness upper bound
$\|J u\|_2^2 + 2\alpha(1 - \vartheta)\|u\|_2^2 \le
(\|J\|_F^2 + 2\alpha(1 - \vartheta))\|u\|_2^2$. -/
theorem vecL2NormSq_mulVec_add_le_elasticNetSmoothLipBound
    (J : Matrix m n ℝ) (α ϑ : ℝ) (u : n → ℝ) :
    Matrix.vecL2NormSq (J *ᵥ u) + (2 * α * (1 - ϑ)) * Matrix.vecL2NormSq u ≤
      elasticNetSmoothLipBound J α ϑ * Matrix.vecL2NormSq u := by
  have hJ := Optimization.vecL2NormSq_add_mul_le_tikhonovSmoothLipBound
    (A := J) (W := (0 : Matrix (Fin 0) n ℝ)) (κ := 0) le_rfl u
  rw [zero_mul, add_zero, Optimization.tikhonovSmoothLipBound_zero_kappa] at hJ
  rw [elasticNetSmoothLipBound_def, add_mul]
  linarith

/-- Unconditional convergence of Elastic-Net ISTA iterates for $\alpha > 0$ and
$\vartheta \in [0, 1]$: whenever $0 < t$, $0 < L$, $t L < 2$, and `L` bounds the smooth quadratic
form, the iterates `(elasticNetIstaStep J y α ϑ t)^[l] x₀` from any initial guess `x₀` converge to
a global minimizer of `elasticNetObj J y α ϑ`. -/
theorem exists_isElasticNetMin_and_tendsto_elasticNetIstaStep [DecidableEq n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ t L : ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      Matrix.vecL2NormSq (J *ᵥ u) + (2 * α * (1 - ϑ)) * Matrix.vecL2NormSq u ≤
        L * Matrix.vecL2NormSq u)
    (x₀ : n → ℝ) :
    ∃ xStar : n → ℝ, IsElasticNetMin J y α ϑ xStar ∧
      Tendsto (fun l ↦ (elasticNetIstaStep J y α ϑ t)^[l] x₀) atTop (nhds xStar) := by
  obtain ⟨xMin, hxMin⟩ := exists_isElasticNetMin J y hα hϑ0 hϑ1
  rw [isElasticNetMin_iff_isTikhonovWeightedLassoMin] at hxMin
  have hLip' : ∀ u : n → ℝ,
      Matrix.vecL2NormSq (J *ᵥ u) +
        (2 * α * (1 - ϑ)) * Matrix.vecL2NormSq ((1 : Matrix n n ℝ) *ᵥ u) ≤
      L * Matrix.vecL2NormSq u := fun u ↦ by
    simpa only [Matrix.one_mulVec] using hLip u
  obtain ⟨xStar, hxStar, htend⟩ :=
    Optimization.exists_isTikhonovWeightedLassoMin_and_tendsto_tikhonovIstaStep
      (mul_nonneg (mul_nonneg two_pos.le hα.le) (sub_nonneg.mpr hϑ1))
      (fun _ ↦ mul_nonneg hα.le hϑ0) ht hL htL hLip' ⟨xMin, hxMin⟩ x₀
  exact ⟨xStar, (isElasticNetMin_iff_isTikhonovWeightedLassoMin J y α ϑ xStar).mpr hxStar,
    by simpa only [← funext (elasticNetIstaStep_def J y α ϑ t)] using htend⟩

/-- When $\alpha > 0$ and $0 \le \vartheta < 1$, there exists a unique global minimizer `xStar` of
`elasticNetObj J y α ϑ`, and from every initial point `x₀` the Elastic-Net ISTA iterates converge
to `xStar`. -/
theorem existsUnique_isElasticNetMin_and_tendsto_elasticNetIstaStep [DecidableEq n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ t L : ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (ht : 0 < t) (hL : 0 < L) (htL : t * L < 2)
    (hLip : ∀ u : n → ℝ,
      Matrix.vecL2NormSq (J *ᵥ u) + (2 * α * (1 - ϑ)) * Matrix.vecL2NormSq u ≤
        L * Matrix.vecL2NormSq u) :
    ∃! xStar : n → ℝ, IsElasticNetMin J y α ϑ xStar ∧
      ∀ x₀ : n → ℝ, Tendsto (fun l ↦ (elasticNetIstaStep J y α ϑ t)^[l] x₀) atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isElasticNetMin J y hα hϑ0 hϑ1
  refine ⟨xStar, ⟨hxStar, fun x₀ ↦ ?_⟩, fun x' ⟨hx', _⟩ ↦
    isElasticNetMin_unique hα hϑ0 hϑ1 hx' hxStar⟩
  obtain ⟨xLim, hxLim, htend⟩ :=
    exists_isElasticNetMin_and_tendsto_elasticNetIstaStep hα hϑ0 hϑ1.le ht hL htL hLip x₀
  rwa [isElasticNetMin_unique hα hϑ0 hϑ1 hxLim hxStar] at htend

/-- Concrete Frobenius-bound ISTA convergence theorem: for $\alpha > 0$, $0 \le \vartheta < 1$, and
any step size $0 < t < 2 / (\|J\|_F^2 + 2\alpha(1 - \vartheta))$, the Elastic-Net ISTA iterates
from any `x₀` converge to the unique global minimizer `xStar`. -/
theorem tendsto_elasticNetIstaStep_of_smoothLipBound [DecidableEq n]
    {J : Matrix m n ℝ} {y : m → ℝ} {α ϑ t : ℝ} {xStar : n → ℝ}
    (hα : 0 < α) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (ht : 0 < t) (htL : t * elasticNetSmoothLipBound J α ϑ < 2)
    (hxStar : IsElasticNetMin J y α ϑ xStar) (x₀ : n → ℝ) :
    Tendsto (fun l ↦ (elasticNetIstaStep J y α ϑ t)^[l] x₀) atTop (nhds xStar) := by
  obtain ⟨xUnique, ⟨hxUnique, htend⟩, _⟩ :=
    existsUnique_isElasticNetMin_and_tendsto_elasticNetIstaStep (J := J) (y := y)
      hα hϑ0 hϑ1 ht (elasticNetSmoothLipBound_pos_of_lt_one J hα hϑ1) htL
      (vecL2NormSq_mulVec_add_le_elasticNetSmoothLipBound J α ϑ)
  rw [isElasticNetMin_unique hα hϑ0 hϑ1 hxStar hxUnique]
  exact htend x₀

end ElasticNetIsta

/-! ### 5. Concrete 2D DOT sensitivity matrix and $\vartheta = 1/2$ Elastic-Net witness -/

section Concrete2DWitness

/-- Radially symmetric positive exponential Green's kernel $G(z) = \exp(-\|z\|)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def exampleGreenKernel (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖z‖)

/-- Definitional expansion of `DiffuseOpticalTomography.exampleGreenKernel`. -/
theorem exampleGreenKernel_def (z : EuclideanSpace ℝ (Fin 2)) :
    exampleGreenKernel z = Real.exp (-‖z‖) := rfl

/-- `exampleGreenKernel` is strictly positive everywhere. -/
theorem exampleGreenKernel_pos (z : EuclideanSpace ℝ (Fin 2)) :
    0 < exampleGreenKernel z :=
  Real.exp_pos _

/-- `exampleGreenKernel` is even (`G (-z) = G z`). -/
@[simp, grind =]
theorem exampleGreenKernel_neg (z : EuclideanSpace ℝ (Fin 2)) :
    exampleGreenKernel (-z) = exampleGreenKernel z := by
  simp [exampleGreenKernel_def]

/-- Reciprocal Green's-function background fluence $U_0(x, y) = \exp(-\|x - y\|)$ in 2D. -/
def exampleBackgroundFluence (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  exampleGreenKernel (x - y)

/-- Definitional expansion of `DiffuseOpticalTomography.exampleBackgroundFluence`. -/
theorem exampleBackgroundFluence_def (x y : EuclideanSpace ℝ (Fin 2)) :
    exampleBackgroundFluence x y = exampleGreenKernel (x - y) := rfl

/-- Boundary detector positions `(0, 5)` and `(5, 0)` on the radius-$5$ semicircle in
`EuclideanSpace ℝ (Fin 2)`. -/
def exampleDetPos : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 5], WithLp.toLp 2 ![5, 0]]

/-- Definitional expansion of `DiffuseOpticalTomography.exampleDetPos`. -/
theorem exampleDetPos_def :
    exampleDetPos = ![WithLp.toLp 2 ![0, 5], WithLp.toLp 2 ![5, 0]] := rfl

/-- Near-boundary source positions `(0, 1/10)` and `(1, 1/10)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exampleSrcPos : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1 / 10], WithLp.toLp 2 ![1, 1 / 10]]

/-- Definitional expansion of `DiffuseOpticalTomography.exampleSrcPos`. -/
theorem exampleSrcPos_def :
    exampleSrcPos = ![WithLp.toLp 2 ![0, 1 / 10], WithLp.toLp 2 ![1, 1 / 10]] := rfl

/-- Interior voxel centroids `(0, 2)` and `(3, 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exampleVoxCenter : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![3, 2]]

/-- Definitional expansion of `DiffuseOpticalTomography.exampleVoxCenter`. -/
theorem exampleVoxCenter_def :
    exampleVoxCenter = ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![3, 2]] := rfl

/-- Uniform voxel areas $\Delta V_j = 1/16$ corresponding to $0.25\text{ cm} \times 0.25\text{ cm}$
square pixels. -/
def exampleVoxVol : Fin 2 → ℝ :=
  fun _ ↦ 1 / 16

/-- Definitional expansion of `DiffuseOpticalTomography.exampleVoxVol`. -/
theorem exampleVoxVol_def :
    exampleVoxVol = fun _ ↦ 1 / 16 := rfl

/-- Evaluation of `exampleVoxVol` on any voxel index. -/
@[simp, grind =]
theorem exampleVoxVol_apply (j : Fin 2) : exampleVoxVol j = 1 / 16 := rfl

/-- Concrete $4 \times 2$ Rytov sensitivity matrix in `EuclideanSpace ℝ (Fin 2)` with diffusion
coefficient $D = 10/3$ (corresponding to $(1 - g)\mu_s = 0.1\text{ cm}^{-1}$). -/
def exampleSensitivityMatrix : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
  rytovSensitivityMatrix (10 / 3) exampleGreenKernel exampleBackgroundFluence
    exampleDetPos exampleSrcPos exampleVoxCenter exampleVoxVol

/-- Definitional expansion of `DiffuseOpticalTomography.exampleSensitivityMatrix`. -/
theorem exampleSensitivityMatrix_def :
    exampleSensitivityMatrix =
      rytovSensitivityMatrix (10 / 3) exampleGreenKernel exampleBackgroundFluence
        exampleDetPos exampleSrcPos exampleVoxCenter exampleVoxVol := rfl

/-- Every entry of `exampleSensitivityMatrix` is strictly positive. -/
theorem exampleSensitivityMatrix_entry_pos (l k j : Fin 2) :
    0 < exampleSensitivityMatrix (l, k) j := by
  rw [exampleSensitivityMatrix_def, rytovSensitivityMatrix_apply, exampleVoxVol_apply]
  have hU₁ : 0 < exampleBackgroundFluence (exampleSrcPos k) (exampleDetPos l) :=
    exampleGreenKernel_pos _
  have hG : 0 < exampleGreenKernel (exampleDetPos l - exampleVoxCenter j) :=
    exampleGreenKernel_pos _
  have hU₂ : 0 < exampleBackgroundFluence (exampleSrcPos k) (exampleVoxCenter j) :=
    exampleGreenKernel_pos _
  positivity

/-- The concrete 2D DOT Rytov sensitivity matrix is nonzero and distinguishes the two interior
voxels along detector-source channel `(0, 0)`. -/
theorem exampleSensitivityMatrix_ne_zero :
    exampleSensitivityMatrix ≠ 0 ∧
      exampleSensitivityMatrix (0, 0) 1 < exampleSensitivityMatrix (0, 0) 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hpos := exampleSensitivityMatrix_entry_pos 0 0 0
    simp [h0] at hpos
  · have hd0 : ‖exampleDetPos 0 - exampleVoxCenter 0‖ < ‖exampleDetPos 0 - exampleVoxCenter 1‖ := by
      have hsq : ‖exampleDetPos 0 - exampleVoxCenter 0‖ ^ 2 <
          ‖exampleDetPos 0 - exampleVoxCenter 1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [exampleDetPos, exampleVoxCenter]
      nlinarith [norm_nonneg (exampleDetPos 0 - exampleVoxCenter 0),
        norm_nonneg (exampleDetPos 0 - exampleVoxCenter 1)]
    have hs0 : ‖exampleSrcPos 0 - exampleVoxCenter 0‖ < ‖exampleSrcPos 0 - exampleVoxCenter 1‖ := by
      have hsq : ‖exampleSrcPos 0 - exampleVoxCenter 0‖ ^ 2 <
          ‖exampleSrcPos 0 - exampleVoxCenter 1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [exampleSrcPos, exampleVoxCenter]
      nlinarith [norm_nonneg (exampleSrcPos 0 - exampleVoxCenter 0),
        norm_nonneg (exampleSrcPos 0 - exampleVoxCenter 1)]
    have hGd : exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 1) <
        exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 0) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hd0)
    have hGs : exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 1) <
        exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 0) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hs0)
    have hprod :
        exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 1) *
            exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 1) <
          exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 0) *
            exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 0) :=
      mul_lt_mul'' hGd hGs (exampleGreenKernel_pos _).le (exampleGreenKernel_pos _).le
    have hc_pos :
        0 < ((1 / 16 : ℝ) / exampleBackgroundFluence (exampleSrcPos 0) (exampleDetPos 0)) *
          (1 / (10 / 3 : ℝ)) :=
      mul_pos (div_pos (by norm_num) (exampleGreenKernel_pos _)) (by norm_num)
    calc exampleSensitivityMatrix (0, 0) 1
        = (((1 / 16 : ℝ) / exampleBackgroundFluence (exampleSrcPos 0) (exampleDetPos 0)) *
            (1 / (10 / 3 : ℝ))) *
          (exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 1) *
            exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 1)) := by
          rw [exampleSensitivityMatrix_def, rytovSensitivityMatrix_apply, exampleVoxVol_apply]
          ring
      _ < (((1 / 16 : ℝ) / exampleBackgroundFluence (exampleSrcPos 0) (exampleDetPos 0)) *
            (1 / (10 / 3 : ℝ))) *
          (exampleGreenKernel (exampleDetPos 0 - exampleVoxCenter 0) *
            exampleBackgroundFluence (exampleSrcPos 0) (exampleVoxCenter 0)) :=
          mul_lt_mul_of_pos_left hprod hc_pos
      _ = exampleSensitivityMatrix (0, 0) 0 := by
          rw [exampleSensitivityMatrix_def, rytovSensitivityMatrix_apply, exampleVoxVol_apply]
          ring

/-- For the concrete 2D DOT sensitivity matrix `exampleSensitivityMatrix`, every measurement vector
`y`, and every regularization parameter $\alpha > 0$, the balanced $\vartheta = 1/2$ Elastic-Net
problem admits a unique global minimizer `xStar`, and ISTA with reciprocal Frobenius step size
$t = 1 / (\|J\|_F^2 + \alpha)$ converges unconditionally from every initial `x₀` to `xStar`. -/
theorem existsUnique_isElasticNetMin_exampleSensitivityMatrix
    (y : Fin 2 × Fin 2 → ℝ) {α : ℝ} (hα : 0 < α) :
    let t := (elasticNetSmoothLipBound exampleSensitivityMatrix α (1 / 2))⁻¹
    ∃! xStar : Fin 2 → ℝ, IsElasticNetMin exampleSensitivityMatrix y α (1 / 2) xStar ∧
      ∀ x₀ : Fin 2 → ℝ,
        Tendsto (fun l ↦ (elasticNetIstaStep exampleSensitivityMatrix y α (1 / 2) t)^[l] x₀)
          atTop (nhds xStar) := by
  intro t
  have hL : 0 < elasticNetSmoothLipBound exampleSensitivityMatrix α (1 / 2) :=
    elasticNetSmoothLipBound_pos_of_lt_one exampleSensitivityMatrix hα (by norm_num)
  have ht : 0 < t := inv_pos.mpr hL
  have htL : t * elasticNetSmoothLipBound exampleSensitivityMatrix α (1 / 2) < 2 := by
    rw [inv_mul_cancel₀ hL.ne']
    norm_num
  exact existsUnique_isElasticNetMin_and_tendsto_elasticNetIstaStep
    hα (by norm_num) (by norm_num) ht hL htL
    (vecL2NormSq_mulVec_add_le_elasticNetSmoothLipBound exampleSensitivityMatrix α (1 / 2))

end Concrete2DWitness

end DiffuseOpticalTomography

end
