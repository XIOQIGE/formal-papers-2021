module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.OstrowskiLinearRate
public import Papers.arxiv_2111_06880.TensorPowerMethod

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Jacobian Formula and Asymptotic Robustness of Symmetric Decomposition Eigenvectors

This module formalizes Section 3 (*Main Theorem*) of Tommi Muller, Elina Robeva, and Konstantin
Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3`, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2111.06880».attractingFixedPt_and_linear_rate_of_realSpectralRadius_lt_one`,
  `Papers.«arxiv-2111.06880».isRobustEigenvector_of_realSpectralRadius_lt_one`,
  `Papers.«arxiv-2111.06880».ostrowski_rate_of_pos_realSpectralRadius_lt_one`: fixed-point
  attraction and exact Ostrowski R-linear convergence rate criteria (Lemma 3.2).
* `Papers.«arxiv-2111.06880».jacobianMatrix_tensorPowerMap_of_isSymmetric`,
  `Papers.«arxiv-2111.06880».jacobianMatrix_tensorPowerMap_of_pos_of_isSymmetric`,
  `Papers.«arxiv-2111.06880».isSymm_jacobianMatrix_tensorPowerMap_of_isSymmetric`,
  `Papers.«arxiv-2111.06880».realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric`,
  `Papers.«arxiv-2111.06880».isRobustEigenvector_of_opNorm_lt_one`,
  `Papers.«arxiv-2111.06880».ostrowski_rate_of_pos_opNorm_lt_one`: exact Jacobian formula,
  symmetry, spectral-radius identity, and operator-norm criteria (Lemma 3.3).
* `Papers.«arxiv-2111.06880».projector_sub_vecMulVec_opNorm_le_one`,
  `Papers.«arxiv-2111.06880».vecMulVec_opNorm_eq_one`,
  `Papers.«arxiv-2111.06880».matContract_symmDecompTensor_sub_eigenvalue_vecMulVec`,
  `Papers.«arxiv-2111.06880».realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm`,
  `Papers.«arxiv-2111.06880».realSpectralRadius_jacobianMatrix_symmDecompTensor_le_sum`,
  `Papers.«arxiv-2111.06880».abs_eigenvalue_sub_coeff_le`: projector factorization, spectral norm
  bounds, and eigenvalue proximity for symmetric decompositions.
* `Papers.«arxiv-2111.06880».exists_order_isRobustEigenvector_of_pos_of_not_collinear`,
  `Papers.«arxiv-2111.06880».exists_order_isRobustEigenvectorUpToSign_of_ne_zero_of_not_collinear`:
  asymptotic robustness for $d \ge D$ (Theorem 3.1).
* `Papers.«arxiv-2111.06880».errata_lemma3_3_neg_eigenvalue`,
  `Papers.«arxiv-2111.06880».errata_thm3_1_neg_coeff_not_robust`,
  `Papers.«arxiv-2111.06880».errata_thm3_1_collinear_cancellation_not_robust`: concrete
  counterexamples on $\mathbb{R}^2$ illustrating the statement refinements below.

## Source correspondence

* `main_revision1.tex`, Section 3:
  - Lemma 3.2 (`main_revision1.tex:261–263`) ->
    `attractingFixedPt_and_linear_rate_of_realSpectralRadius_lt_one`,
    `isRobustEigenvector_of_realSpectralRadius_lt_one`,
    `ostrowski_rate_of_pos_realSpectralRadius_lt_one`
  - Lemma 3.3 and Eq. (3.2) (`main_revision1.tex:265–292`) ->
    `jacobianMatrix_tensorPowerMap_of_isSymmetric`,
    `jacobianMatrix_tensorPowerMap_of_pos_of_isSymmetric`,
    `isSymm_jacobianMatrix_tensorPowerMap_of_isSymmetric`,
    `realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric`,
    `isRobustEigenvector_of_opNorm_lt_one`, `ostrowski_rate_of_pos_opNorm_lt_one`
  - Eqs. (3.3)–(3.6) and eigenvalue proximity (`main_revision1.tex:299–338`) ->
    `projector_sub_vecMulVec_opNorm_le_one`, `vecMulVec_opNorm_eq_one`,
    `matContract_symmDecompTensor_sub_eigenvalue_vecMulVec`,
    `realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm`,
    `realSpectralRadius_jacobianMatrix_symmDecompTensor_le_sum`, `abs_eigenvalue_sub_coeff_le`
  - Theorem 3.1 and Eq. (3.1) (`main_revision1.tex:243–249, 295–340`) ->
    `exists_order_isRobustEigenvector_of_pos_of_not_collinear`,
    `exists_order_isRobustEigenvectorUpToSign_of_ne_zero_of_not_collinear`

## Formalization notes

* `main_revision1.tex:271, 289–290` (Lemma 3.3, `arXiv:2111.06880v3`): writes
  $\mathbf{J}(\mathbf{v}) = \frac{d - 1}{\mu}(\mathcal{T} \cdot \mathbf{v}^{d - 2} - \mu
  \mathbf{v}\mathbf{v}^\top)$ for any nonzero eigenvalue $\mu \in \mathbb{R}$, simplifying
  $(\|\mu \mathbf{v}\|)^3 = |\mu|^3$ as $\mu^3$. For $\mu < 0$ the denominator is $|\mu| = -\mu$
  (`jacobianMatrix_tensorPowerMap_of_isSymmetric`), while $|\frac{d - 1}{\mu}|\|\cdots\|_2$ in
  Eq. (3.6) (`main_revision1.tex:330`) is unaffected (`errata_lemma3_3_neg_eigenvalue`).
* `main_revision1.tex:243–249, 296` (Theorem 3.1, `arXiv:2111.06880v3`): omits $\lambda_j > 0$ and
  non-collinearity of $\mathbf{v}_i$ ($i \ne j$) with $\mathbf{v}_j$ in the statement (noting at
  `main_revision1.tex:296` a reduction to nonzero weights and pairwise non-collinear generators).
  For $\lambda_j < 0$, $\mathbf{v}_j$ is robust up to sign (`errata_thm3_1_neg_coeff_not_robust`);
  and unmerged collinear terms cancelling $\mathbf{v}_j^{\otimes d}$ can leave $\mathbf{v}_j$
  non-robust with positive eigenvalue for all $d \ge 3$
  (`errata_thm3_1_collinear_cancellation_not_robust`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2111_06880

open CubicTensor Matrix EuclideanSpace Filter

/-! ### Section 1: Fixed-point attraction (Lemma 3.2) and Jacobian formula (Lemma 3.3) -/

section FixedPointAndJacobian
variable {d n : ℕ}

/-- Lemma 3.2 (Rheinboldt 1998 Theorem 3.5 / Ostrowski's theorem):
if `xStar ∈ U` is a fixed point of a `C¹` map `φ` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)`
with `(jacobianMatrix φ xStar).realSpectralRadius < 1`, then `xStar` is an attracting fixed point
of `x_{k+1} = φ(x_k)`, with exact R-linear rate `(jacobianMatrix φ xStar).realSpectralRadius`
whenever `0 < (jacobianMatrix φ xStar).realSpectralRadius`. -/
theorem attractingFixedPt_and_linear_rate_of_realSpectralRadius_lt_one
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxU : xStar ∈ U) (hφ : ContDiffOn ℝ 1 φ U) (hfix : φ xStar = xStar)
    (hρ : (jacobianMatrix φ xStar).realSpectralRadius < 1) :
    IsAttractingFixedPt φ U xStar ∧
      (0 < (jacobianMatrix φ xStar).realSpectralRadius →
        ∃ ε > 0, Metric.ball xStar ε ⊆ U ∧
          (∀ x₀ ∈ Metric.ball xStar ε, (∀ k : ℕ, φ^[k] x₀ ∈ U) ∧
            Tendsto (fun k : ℕ ↦ φ^[k] x₀) atTop (𝓝 xStar) ∧
            rootConvFactor φ xStar x₀ ≤ (jacobianMatrix φ xStar).realSpectralRadius) ∧
          (∀ r : ℝ, 0 < r → r ≤ ε → ∃ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar ∧
            Tendsto (fun k : ℕ ↦ ‖φ^[k] x₀ - xStar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop
              (𝓝 (jacobianMatrix φ xStar).realSpectralRadius)) ∧
          sSup (rootConvFactor φ xStar '' Metric.ball xStar ε) =
            (jacobianMatrix φ xStar).realSpectralRadius) :=
  ⟨isAttractingFixedPt_of_realSpectralRadius_lt_one hU hxU hφ hfix hρ,
    fun hρ_pos ↦ ostrowski_linear_convergence hU hxU hφ hfix hρ_pos hρ⟩
/-- Single-tensor spectral robustness criterion: if `(mu, v)` is a Euclidean eigenpair of `T` with
`‖v‖ = 1`, `0 < mu`, and `(jacobianMatrix (tensorPowerMap T) v).realSpectralRadius < 1`, then `v`
is a robust eigenvector of `T`. -/
theorem isRobustEigenvector_of_realSpectralRadius_lt_one {T : CubicTensor d n ℝ}
    {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu_pos : 0 < mu)
    (hρ : (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius < 1) :
    IsRobustEigenvector T v := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | euclidVecContract T x ≠ 0}
  have hattr := isAttractingFixedPt_of_realSpectralRadius_lt_one
    (isOpen_euclidVecContract_ne_zero T) (heig.euclidVecContract_ne_zero hmu_pos.ne')
    ((contDiffOn_tensorPowerMap T).of_le (by simp))
    (heig.tensorPowerMap_eq_self_of_pos hv hmu_pos) hρ
  obtain ⟨ε, hε, _, horbit⟩ := hattr.exists_ball
  exact (isRobustEigenvector_iff T v).mpr
    ⟨⟨mu, hmu_pos.ne', heig⟩, ε, hε, fun x₀ hx₀ ↦ (horbit x₀ hx₀).2⟩
/-- Exact Ostrowski R-linear convergence rate of `tensorPowerMap T` at a unit eigenvector `v` with
`0 < mu` when `0 < (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius < 1`. -/
theorem ostrowski_rate_of_pos_realSpectralRadius_lt_one {T : CubicTensor d n ℝ}
    {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu_pos : 0 < mu)
    (hρ_pos : 0 < (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius)
    (hρ_lt : (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius < 1) :
    ∃ ε > 0, Metric.ball v ε ⊆ {x | euclidVecContract T x ≠ 0} ∧
      sSup (rootConvFactor (tensorPowerMap T) v '' Metric.ball v ε) =
        (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius :=
  exists_ball_sSup_rootConvFactor_eq_realSpectralRadius (isOpen_euclidVecContract_ne_zero T)
    (heig.euclidVecContract_ne_zero hmu_pos.ne') ((contDiffOn_tensorPowerMap T).of_le (by simp))
    (heig.tensorPowerMap_eq_self_of_pos hv hmu_pos) hρ_pos hρ_lt

private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma hasFDerivAt_inv_norm {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      ((-(‖u‖ ^ 3)⁻¹) • innerSL ℝ u) u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = fun y ↦ √(‖y‖ ^ 2) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
    rw [hnorm_eq]
    refine (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).sqrt
      (pow_ne_zero 2 hu_pos.ne')).congr_fderiv ?_
    ext h; rw [Real.sqrt_sq hu_pos.le]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hu_pos.ne']
  refine ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnorm).congr_fderiv ?_
  ext h; simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hu_pos.ne']
private lemma vecContract_const_of_one (T : CubicTensor 1 n ℝ) (x : Fin n → ℝ) :
    T.vecContract x = fun i ↦ T (fun _ ↦ i) := by
  funext i; rw [vecContract_apply_of_pos Nat.one_pos]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
  · rw [show (Finset.univ.erase (⟨0, Nat.one_pos⟩ : Fin 1)) = ∅ by decide]; simp
  · intro idx _ hne
    simp [show idx 0 ≠ i from fun hi ↦ hne (funext fun k ↦ Subsingleton.elim k 0 ▸ hi)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Lemma 3.3: for any symmetric tensor `T : CubicTensor d n ℝ` and
unit-norm eigenvector `v` (`‖v‖ = 1`) with nonzero eigenvalue `mu ≠ 0`, the Jacobian matrix of
`tensorPowerMap T` at `v` equals
`(((d : ℝ) - 1) / |mu|) • (T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp)`. -/
theorem jacobianMatrix_tensorPowerMap_of_isSymmetric {T : CubicTensor d n ℝ} (hT : T.IsSymmetric)
    {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu : mu ≠ 0) :
    jacobianMatrix (tensorPowerMap T) v =
      (((d : ℝ) - 1) / |mu|) • (T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact False.elim (heig.euclidVecContract_ne_zero hmu
      (by ext i; rw [euclidVecContract_apply, vecContract_apply]; simp))
  rcases eq_or_ne d 1 with rfl | hd1
  · have hconst_ec (x : EuclideanSpace ℝ (Fin n)) : euclidVecContract T x = euclidVecContract T v :=
      WithLp.ofLp_injective 2 (by rw [ofLp_euclidVecContract, ofLp_euclidVecContract,
        vecContract_const_of_one, vecContract_const_of_one])
    have hconst_tp : tensorPowerMap T = fun _ ↦ tensorPowerMap T v :=
      funext fun x ↦ by rw [tensorPowerMap_def, tensorPowerMap_def, hconst_ec x]
    have hjac0 : jacobianMatrix (tensorPowerMap T) v = 0 := by
      rw [hconst_tp]
      exact (hasFDerivAt_const (tensorPowerMap T v) v).jacobianMatrix_eq fun w ↦ by ext i; simp
    rw [hjac0, Nat.cast_one, sub_self, zero_div, zero_smul]
  have hd : 2 ≤ d := by omega
  have hy_eq : euclidVecContract T v = mu • v := heig.euclidVecContract_eq
  have hy_ne : euclidVecContract T v ≠ 0 := heig.euclidVecContract_ne_zero hmu
  have hy_norm : ‖euclidVecContract T v‖ = |mu| := by
    rw [hy_eq, norm_smul, Real.norm_eq_abs, hv, mul_one]
  have habs_pos : 0 < |mu| := abs_pos.mpr hmu
  have hfy := hasFDerivAt_euclidVecContract_of_isSymmetric hd hT v
  have hfinv := HasFDerivAt.comp v (hasFDerivAt_inv_norm hy_ne) hfy
  have hftp : HasFDerivAt (tensorPowerMap T)
      (‖euclidVecContract T v‖⁻¹ • euclidVecContractFDeriv T v +
        (((-(‖euclidVecContract T v‖ ^ 3)⁻¹) • innerSL ℝ (euclidVecContract T v)).comp
          (euclidVecContractFDeriv T v)).smulRight (euclidVecContract T v)) v := by
    rw [show tensorPowerMap T = fun x ↦ ‖euclidVecContract T x‖⁻¹ • euclidVecContract T x from rfl]
    exact hfinv.smul hfy
  refine hftp.jacobianMatrix_eq fun h ↦ ?_
  have hinner : ⟪euclidVecContract T v, WithLp.toLp 2 (T.matContract v.ofLp *ᵥ h.ofLp)⟫_ℝ =
      mu ^ 2 * (v.ofLp ⬝ᵥ h.ofLp) := by
    rw [hy_eq, inner_smul_left, RCLike.conj_to_real, ← dotProduct_ofLp_eq_inner,
      WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (hT.isSymm_matContract v.ofLp).eq, mulVec_matContract hd,
      ((isEuclidEigenpair_iff_isEigenpair T mu v).mp heig).vecContract_eq,
      smul_dotProduct, smul_eq_mul]; ring
  have hlhs : (‖euclidVecContract T v‖⁻¹ • euclidVecContractFDeriv T v +
      (((-(‖euclidVecContract T v‖ ^ 3)⁻¹) • innerSL ℝ (euclidVecContract T v)).comp
        (euclidVecContractFDeriv T v)).smulRight (euclidVecContract T v)) h =
      (|mu|⁻¹ * ((d : ℝ) - 1)) • WithLp.toLp 2 (T.matContract v.ofLp *ᵥ h.ofLp) +
        (-(|mu| ^ 3)⁻¹ * (((d : ℝ) - 1) * (mu ^ 2 * (v.ofLp ⬝ᵥ h.ofLp))) * mu) • v := by
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, euclidVecContractFDeriv_apply,
      inner_smul_right, hinner, hy_norm, smul_eq_mul]
    nth_rw 1 [hy_eq]; rw [smul_smul, smul_smul]
  rw [hlhs]; apply WithLp.ofLp_injective 2; ext i
  have hrhs : (((((d : ℝ) - 1) / |mu|) •
      (T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp)) *ᵥ h.ofLp) i =
      (((d : ℝ) - 1) / |mu|) *
        ((T.matContract v.ofLp *ᵥ h.ofLp) i - mu * (v.ofLp ⬝ᵥ h.ofLp) * v.ofLp i) := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]; ring
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrhs]
  rw [(sq_abs mu).symm]; field_simp [habs_pos.ne']; ring
/-- Positive-eigenvalue specialization of Lemma 3.3: when `0 < mu`, the
Jacobian matrix of `tensorPowerMap T` at `v` equals
`(((d : ℝ) - 1) / mu) • (T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp)`. -/
theorem jacobianMatrix_tensorPowerMap_of_pos_of_isSymmetric {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu : 0 < mu) :
    jacobianMatrix (tensorPowerMap T) v =
      (((d : ℝ) - 1) / mu) • (T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp) := by
  rw [jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig hmu.ne', abs_of_pos hmu]
/-- Symmetry part of Lemma 3.3: for symmetric `T`, `‖v‖ = 1`, and `mu ≠ 0`,
`jacobianMatrix (tensorPowerMap T) v` is symmetric. -/
theorem isSymm_jacobianMatrix_tensorPowerMap_of_isSymmetric {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu : mu ≠ 0) :
    (jacobianMatrix (tensorPowerMap T) v).IsSymm := by
  rw [jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig hmu]
  have hvv : (vecMulVec v.ofLp v.ofLp).IsSymm := Matrix.transpose_vecMulVec v.ofLp v.ofLp
  exact ((hT.isSymm_matContract v.ofLp).sub (hvv.smul mu)).smul _

section JacobianOpNorm
open scoped Matrix.Norms.L2Operator

/-- Under the Euclidean (`ℓ²`) operator norm, for symmetric `T`, `‖v‖ = 1`, and `mu ≠ 0`,
`(jacobianMatrix (tensorPowerMap T) v).realSpectralRadius =
  |((d : ℝ) - 1) / mu| * ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖`. -/
theorem realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu : mu ≠ 0) :
    (jacobianMatrix (tensorPowerMap T) v).realSpectralRadius =
      |((d : ℝ) - 1) / mu| * ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖ := by
  rw [(isSymm_jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig
    hmu).realSpectralRadius_eq_l2_opNorm,
    jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig hmu, norm_smul, Real.norm_eq_abs,
    abs_div, abs_abs, ← abs_div]
/-- Operator-norm robustness criterion for symmetric `T` at a unit eigenvector `v` (`0 < mu`). -/
theorem isRobustEigenvector_of_opNorm_lt_one {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu_pos : 0 < mu)
    (hnorm : |((d : ℝ) - 1) / mu| *
      ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖ < 1) :
    IsRobustEigenvector T v :=
  isRobustEigenvector_of_realSpectralRadius_lt_one hv heig hmu_pos
    ((realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig
      hmu_pos.ne').trans_lt hnorm)
/-- Exact Ostrowski R-linear convergence rate in `ℓ²` operator-norm form for symmetric `T`. -/
theorem ostrowski_rate_of_pos_opNorm_lt_one {T : CubicTensor d n ℝ}
    (hT : T.IsSymmetric) {mu : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : IsEuclidEigenpair T mu v) (hmu_pos : 0 < mu)
    (hnorm_pos : 0 < |((d : ℝ) - 1) / mu| *
      ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖)
    (hnorm_lt : |((d : ℝ) - 1) / mu| *
      ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖ < 1) :
    ∃ ε > 0, Metric.ball v ε ⊆ {x | euclidVecContract T x ≠ 0} ∧
      sSup (rootConvFactor (tensorPowerMap T) v '' Metric.ball v ε) =
        |((d : ℝ) - 1) / mu| * ‖T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp‖ := by
  have hρ_eq :=
    realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig hmu_pos.ne'
  obtain ⟨ε, hε, hsub, hsSup⟩ := ostrowski_rate_of_pos_realSpectralRadius_lt_one hv heig hmu_pos
    (hρ_eq.symm ▸ hnorm_pos) (hρ_eq.symm ▸ hnorm_lt)
  exact ⟨ε, hε, hsub, hsSup.trans hρ_eq⟩

end JacobianOpNorm

/-- Self-contained counterexample on `ℝ^2` to the un-absoluted denominator in Lemma 3.3 for
`mu < 0`: for `T = -(identity 4 2 : CubicTensor 4 2 ℝ)` and `v = (1 / √2, 1 / √2)`, `(mu, v) =
(-1 / 2, v)` is a Euclidean eigenpair with `T.matContract v.ofLp - mu • vecMulVec v.ofLp v.ofLp ≠ 0`
and `jacobianMatrix (tensorPowerMap T) v ≠ ((4 - 1) / mu) • (...)`. -/
theorem errata_lemma3_3_neg_eigenvalue :
    let T : CubicTensor 4 2 ℝ := -(identity 4 2 : CubicTensor 4 2 ℝ)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √(2 : ℝ), 1 / √(2 : ℝ)]
    T.IsSymmetric ∧ ‖v‖ = 1 ∧ IsEuclidEigenpair T (-1 / 2 : ℝ) v ∧ (-1 / 2 : ℝ) ≠ 0 ∧
      T.matContract v.ofLp - (-1 / 2 : ℝ) • vecMulVec v.ofLp v.ofLp ≠ 0 ∧
      jacobianMatrix (tensorPowerMap T) v ≠
        (((4 : ℝ) - 1) / (-1 / 2 : ℝ)) •
          (T.matContract v.ofLp - (-1 / 2 : ℝ) • vecMulVec v.ofLp v.ofLp) := by
  intro T v
  have hsq2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hT_pos : (identity 4 2 : CubicTensor 4 2 ℝ).IsSymmetric :=
    (isOdecoTensor_identity (by decide) 2).isSymmetric
  have hT : T.IsSymmetric := fun π idx ↦ congrArg Neg.neg (hT_pos π idx)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, hsq2]; norm_num
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hv_apply (i : Fin 2) : v.ofLp i = 1 / √2 := by fin_cases i <;> rfl
  have heig : IsEuclidEigenpair T (-1 / 2 : ℝ) v := by
    refine ⟨norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero), ?_⟩
    ext i; rw [euclidVecContract_apply, show T = -(identity 4 2 : CubicTensor 4 2 ℝ) from rfl,
      vecContract_neg, Pi.neg_apply, identity_def, vecContract_diagonal (by decide : 0 < 4),
      PiLp.smul_apply, hv_apply i, one_mul, smul_eq_mul]
    have hpow : (1 / √2) ^ 3 = (1 / 2) * (1 / √2) := by
      rw [pow_succ, div_pow, one_pow, hsq2]
    rw [hpow]; ring
  have hmu : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have hmat01 : (T.matContract v.ofLp - (-1 / 2 : ℝ) • vecMulVec v.ofLp v.ofLp) 0 1 = 1 / 4 := by
    rw [Matrix.sub_apply, Matrix.smul_apply,
      show T = -(identity 4 2 : CubicTensor 4 2 ℝ) from rfl, matContract_neg, Matrix.neg_apply,
      identity_def, matContract_diagonal (by decide : 2 ≤ 4),
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), Matrix.vecMulVec_apply]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_sub, smul_eq_mul]
    field_simp [hsq2_pos.ne']; rw [hsq2]; norm_num
  have hmat_ne : T.matContract v.ofLp - (-1 / 2 : ℝ) • vecMulVec v.ofLp v.ofLp ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
    rw [hmat01, Matrix.zero_apply] at h; norm_num at h
  refine ⟨hT, hv, heig, hmu, hmat_ne, fun heq ↦ ?_⟩
  have hjac := jacobianMatrix_tensorPowerMap_of_isSymmetric hT hv heig hmu
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hjac.symm.trans heq)
  simp only [Matrix.smul_apply, hmat01, smul_eq_mul] at h1; norm_num at h1

end FixedPointAndJacobian

/-! ### Section 2: Spectral norm bounds and eigenvalue proximity for symmetric decompositions -/

section SpectralNormBounds
variable {d n r : ℕ}
open scoped Matrix.Norms.L2Operator

/-- For any unit vector `v` (`‖v‖ = 1`), the orthogonal projector `1 - vecMulVec v.ofLp v.ofLp` has
Euclidean (`ℓ²`) operator norm bounded above by `1`. -/
theorem projector_sub_vecMulVec_opNorm_le_one {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - vecMulVec v.ofLp v.ofLp‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have himg : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      ((1 : Matrix (Fin n) (Fin n) ℝ) - vecMulVec v.ofLp v.ofLp)) x = x - ⟪v, x⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2
    change (((1 : Matrix (Fin n) (Fin n) ℝ) - vecMulVec v.ofLp v.ofLp) *ᵥ x.ofLp) =
      (x - ⟪v, x⟫_ℝ • v).ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dotProduct_ofLp_eq_inner]
    ext i; simp [mul_comm]
  rw [himg]
  have hsq : ‖x - ⟪v, x⟫_ℝ • v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm v x, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hv, one_pow, mul_one]; nlinarith [sq_nonneg ⟪x, v⟫_ℝ]
  nlinarith [norm_nonneg (x - ⟪v, x⟫_ℝ • v), norm_nonneg x]
/-- For any unit vector `v` (`‖v‖ = 1`), `‖vecMulVec v.ofLp v.ofLp‖ = 1`. -/
theorem vecMulVec_opNorm_eq_one {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖vecMulVec v.ofLp v.ofLp‖ = 1 := by
  rw [Matrix.l2_opNorm_def]
  let L := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (vecMulVec v.ofLp v.ofLp)
  have hL (x : EuclideanSpace ℝ (Fin n)) : L x = ⟪v, x⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2
    change vecMulVec v.ofLp v.ofLp *ᵥ x.ofLp = (⟪v, x⟫_ℝ • v).ofLp
    rw [Matrix.vecMulVec_mulVec, dotProduct_ofLp_eq_inner]; ext i; simp [mul_comm]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_) ?_
  · rw [hL x, norm_smul, Real.norm_eq_abs, hv, mul_one, one_mul]
    simpa [hv] using abs_real_inner_le_norm v x
  · have hLv := L.le_opNorm v
    rwa [hL v, real_inner_self_eq_norm_sq, hv, one_pow, one_smul, hv, mul_one] at hLv
/-- Matrix factorization (Eq. (3.5)) for the `j`-th unit generator of
`symmDecompTensor d lam v` (`2 ≤ d`) when `(mu, v j)` is a Euclidean eigenpair. -/
theorem matContract_symmDecompTensor_sub_eigenvalue_vecMulVec (hd : 2 ≤ d)
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    {mu : ℝ} (heig : IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) :
    (symmDecompTensor d lam v).matContract (v j).ofLp -
        mu • vecMulVec (v j).ofLp (v j).ofLp =
      (∑ i ∈ Finset.univ.erase j,
        (lam i * ⟪v i, v j⟫_ℝ ^ (d - 2)) • vecMulVec (v i).ofLp (v i).ofLp) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) - vecMulVec (v j).ofLp (v j).ofLp) := by
  have hec := heig.euclidVecContract_eq
  rw [euclidVecContract_symmDecompTensor (by omega : 1 ≤ d),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    real_inner_self_eq_norm_sq, hv j, one_pow, one_pow, mul_one] at hec
  have hsub_vec : (lam j - mu) • (v j).ofLp =
      -(∑ i ∈ Finset.univ.erase j, (lam i * ⟪v i, v j⟫_ℝ ^ (d - 1)) • (v i).ofLp) := by
    have hof := congrArg WithLp.ofLp hec
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum] at hof
    ext k; have hk := congrFun hof k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul] at hk ⊢
    linarith
  have houter :
      lam j • vecMulVec (v j).ofLp (v j).ofLp - mu • vecMulVec (v j).ofLp (v j).ofLp =
      -(∑ i ∈ Finset.univ.erase j,
        (lam i * ⟪v i, v j⟫_ℝ ^ (d - 1)) • vecMulVec (v i).ofLp (v j).ofLp) := by
    have h1 := congrArg (fun w : Fin n → ℝ ↦ vecMulVec w (v j).ofLp) hsub_vec
    rw [Matrix.smul_vecMulVec, sub_smul, Matrix.neg_vecMulVec] at h1
    rw [h1]; congr 1; ext a b
    simp only [Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [matContract_symmDecompTensor hd,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    real_inner_self_eq_norm_sq, hv j, one_pow, one_pow, mul_one]
  have hlhs_rearr : lam j • vecMulVec (v j).ofLp (v j).ofLp +
      (∑ i ∈ Finset.univ.erase j,
        (lam i * ⟪v i, v j⟫_ℝ ^ (d - 2)) • vecMulVec (v i).ofLp (v i).ofLp) -
      mu • vecMulVec (v j).ofLp (v j).ofLp =
      (∑ i ∈ Finset.univ.erase j,
        (lam i * ⟪v i, v j⟫_ℝ ^ (d - 2)) • vecMulVec (v i).ofLp (v i).ofLp) +
      (lam j • vecMulVec (v j).ofLp (v j).ofLp - mu • vecMulVec (v j).ofLp (v j).ofLp) := by abel
  rw [hlhs_rearr, houter, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.mul_one, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec, dotProduct_ofLp_eq_inner,
    Matrix.vecMulVec_smul, smul_smul]; congr 1
  rw [mul_assoc, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
/-- `ℓ²` operator-norm bound (Eq. (3.6)) on the spectral radius of the tensor
power method Jacobian at a unit generator `v j` of `symmDecompTensor d lam v` (`2 ≤ d`). -/
theorem realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm (hd : 2 ≤ d)
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    {mu : ℝ} (heig : IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) (hmu : mu ≠ 0) :
    (jacobianMatrix (tensorPowerMap (symmDecompTensor d lam v)) (v j)).realSpectralRadius ≤
      (((d : ℝ) - 1) / |mu|) *
        ‖∑ i ∈ Finset.univ.erase j,
          (lam i * ⟪v i, v j⟫_ℝ ^ (d - 2)) • vecMulVec (v i).ofLp (v i).ofLp‖ := by
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / |mu| :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))) (abs_nonneg mu)
  rw [realSpectralRadius_jacobianMatrix_tensorPowerMap_of_isSymmetric
    (isSymmetric_symmDecompTensor d lam v) (hv j) heig hmu, abs_div,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))),
    matContract_symmDecompTensor_sub_eigenvalue_vecMulVec hd lam hv j heig]
  exact mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (projector_sub_vecMulVec_opNorm_le_one (hv j)))) hd_nn
/-- Scalar sum upper bound on the spectral radius of the tensor power method Jacobian at `v j`. -/
theorem realSpectralRadius_jacobianMatrix_symmDecompTensor_le_sum (hd : 2 ≤ d)
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    {mu : ℝ} (heig : IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) (hmu : mu ≠ 0) :
    (jacobianMatrix (tensorPowerMap (symmDecompTensor d lam v)) (v j)).realSpectralRadius ≤
      (((d : ℝ) - 1) / |mu|) *
        ∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ (d - 2) := by
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / |mu| :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))) (abs_nonneg mu)
  refine (realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm hd lam hv j heig hmu).trans
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) hd_nn)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, vecMulVec_opNorm_eq_one (hv i), mul_one]
/-- Eigenvalue proximity bound `|mu - lam j| ≤ ∑_{i ≠ j} |lam i| * |⟪v i, v j⟫_ℝ| ^ (d - 1)`. -/
theorem abs_eigenvalue_sub_coeff_le (hd : 1 ≤ d)
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    {mu : ℝ} (heig : IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) :
    |mu - lam j| ≤ ∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ (d - 1) := by
  have hinner := congrArg (fun w ↦ ⟪w, v j⟫_ℝ) heig.euclidVecContract_eq
  rw [euclidVecContract_symmDecompTensor hd, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hv j, one_pow, mul_one,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hv j, one_pow, one_pow, mul_one, mul_one, sum_inner] at hinner
  have hdiff : mu - lam j =
      ∑ i ∈ Finset.univ.erase j, (lam i * ⟪v i, v j⟫_ℝ ^ (d - 1)) * ⟪v i, v j⟫_ℝ := by
    have hsum_eq : (∑ i ∈ Finset.univ.erase j,
        ⟪(lam i * ⟪v i, v j⟫_ℝ ^ (d - 1)) • v i, v j⟫_ℝ) =
        ∑ i ∈ Finset.univ.erase j, (lam i * ⟪v i, v j⟫_ℝ ^ (d - 1)) * ⟪v i, v j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
    linarith
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by simpa [hv i, hv j] using abs_real_inner_le_norm (v i) (v j))

end SpectralNormBounds

/-! ### Section 3: Asymptotic robustness of symmetric decomposition eigenvectors (Theorem 3.1) -/

section MainTheorem
variable {n r : ℕ}

private lemma abs_inner_lt_one_of_norm_eq_one_of_ne_pm {u w : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hne1 : u ≠ w) (hne2 : u ≠ -w) : |⟪u, w⟫_ℝ| < 1 := by
  have hsub_pos : 0 < ‖u - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1))
  have hadd_pos : 0 < ‖u + w‖ ^ 2 := sq_pos_of_pos
    (norm_pos_iff.mpr fun h0 ↦ hne2 (eq_neg_of_add_eq_zero_left h0))
  rw [norm_sub_sq_real, hu, hw, one_pow] at hsub_pos
  rw [norm_add_sq_real, hu, hw, one_pow] at hadd_pos
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
private lemma symmDecompTensor_neg_lam_neg_vec_of_odd {d : ℕ} (hodd : Odd d)
    (lam : Fin r → ℝ) (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    symmDecompTensor d (-lam) (-v) = symmDecompTensor d lam v := by
  rw [symmDecompTensor_def, symmDecompTensor_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : ((-v) i).ofLp = (-1 : ℝ) • (v i).ofLp := by ext k; simp
  rw [Pi.neg_apply, hneg, symmRankOne_smul, hodd.neg_one_pow, smul_smul, mul_neg_one, neg_neg]
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Theorem 3.1 for positive weight: if `‖v i‖ = 1` for all `i`,
`0 < lam j`, and no `v i` (`i ≠ j`) is collinear with `v j`, then there exists `D : ℕ` such that
for all `d ≥ D`, if `v j` is an eigenvector of `symmDecompTensor d lam v` with nonzero eigenvalue,
then `v j` is a robust eigenvector of `symmDecompTensor d lam v`. -/
theorem exists_order_isRobustEigenvector_of_pos_of_not_collinear
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    (hlam_pos : 0 < lam j) (hncol : ∀ i : Fin r, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) :
    ∃ D : ℕ, ∀ d ≥ D,
      (∃ mu ≠ 0, IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) →
        IsRobustEigenvector (symmDecompTensor d lam v) (v j) := by
  have hα_lt (i : Fin r) (hi : i ∈ Finset.univ.erase j) : |⟪v i, v j⟫_ℝ| < 1 :=
    abs_inner_lt_one_of_norm_eq_one_of_ne_pm (hv i) (hv j)
      (hncol i (Finset.ne_of_mem_erase hi)).1 (hncol i (Finset.ne_of_mem_erase hi)).2
  have htend_eig : Tendsto
      (fun m : ℕ ↦ ∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ (m + 1)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero _ fun i hi ↦ by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (hα_lt i hi)).comp
        (tendsto_add_atTop_nat 1)).const_mul |lam i|
  have htend_jac : Tendsto
      (fun m : ℕ ↦ ((m : ℝ) + 1) * ∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ m)
      atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ ((m : ℝ) + 1) *
        ∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ m) =
        fun m : ℕ ↦ ∑ i ∈ Finset.univ.erase j,
          |lam i| * ((m : ℝ) * |⟪v i, v j⟫_ℝ| ^ m + |⟪v i, v j⟫_ℝ| ^ m) from
      funext fun m ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine tendsto_finset_sum_zero _ fun i hi ↦ ?_
    simpa using ((tendsto_self_mul_const_pow_of_lt_one (abs_nonneg _) (hα_lt i hi)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (hα_lt i hi))).const_mul |lam i|
  have hhalf : 0 < lam j / 2 := half_pos hlam_pos
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend_eig).2 (lam j / 2) hhalf)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp htend_jac).2 (lam j / 2) hhalf)
  refine ⟨max M₁ M₂ + 2, fun d hd ⟨mu, _, heig⟩ ↦ ?_⟩
  let m : ℕ := d - 2
  have hprox_lt : |mu - lam j| < lam j / 2 :=
    (abs_eigenvalue_sub_coeff_le (by omega : 1 ≤ d) lam hv j heig).trans_lt
      (by simpa [show d - 1 = m + 1 by omega] using hM₁ m (by omega))
  have hmu_gt : lam j / 2 < mu := by linarith [(abs_lt.mp hprox_lt).1]
  have hmu_pos : 0 < mu := hhalf.trans hmu_gt
  have hjac_sum :=
    realSpectralRadius_jacobianMatrix_symmDecompTensor_le_sum (by omega : 2 ≤ d)
      lam hv j heig hmu_pos.ne'
  have hnum_lt : ((d : ℝ) - 1) *
      (∑ i ∈ Finset.univ.erase j, |lam i| * |⟪v i, v j⟫_ℝ| ^ (d - 2)) < lam j / 2 := by
    rw [show (d : ℝ) - 1 = (m : ℝ) + 1 by rw [show d = m + 2 by omega]; push_cast; ring,
      show d - 2 = m from rfl]
    exact hM₂ m (by omega)
  refine isRobustEigenvector_of_realSpectralRadius_lt_one (hv j) heig hmu_pos (hjac_sum.trans_lt ?_)
  rw [abs_of_pos hmu_pos, div_mul_eq_mul_div, div_lt_one hmu_pos]; exact hnum_lt.trans hmu_gt
/-- Theorem 3.1 up to sign for arbitrary nonzero weight `lam j ≠ 0`. -/
theorem exists_order_isRobustEigenvectorUpToSign_of_ne_zero_of_not_collinear
    (lam : Fin r → ℝ) {v : Fin r → EuclideanSpace ℝ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) (j : Fin r)
    (hlam_ne : lam j ≠ 0) (hncol : ∀ i : Fin r, i ≠ j → v i ≠ v j ∧ v i ≠ -v j) :
    ∃ D : ℕ, ∀ d ≥ D,
      (∃ mu ≠ 0, IsEuclidEigenpair (symmDecompTensor d lam v) mu (v j)) →
        IsRobustEigenvectorUpToSign (symmDecompTensor d lam v) (v j) := by
  rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
  · have hnlam_pos : 0 < (-lam) j := neg_pos.mpr hlam_neg
    have hnv (i : Fin r) : ‖(-v) i‖ = 1 := by simp [hv i]
    have hnncol (i : Fin r) (hij : i ≠ j) : (-v) i ≠ (-v) j ∧ (-v) i ≠ -((-v) j) :=
      ⟨fun heq ↦ (hncol i hij).1 (neg_inj.mp heq), fun heq ↦ (hncol i hij).2 (neg_inj.mp heq)⟩
    obtain ⟨D₁, hD₁⟩ :=
      exists_order_isRobustEigenvector_of_pos_of_not_collinear (-lam) hv j hnlam_pos hncol
    obtain ⟨D₂, hD₂⟩ :=
      exists_order_isRobustEigenvector_of_pos_of_not_collinear (-lam) hnv j hnlam_pos hnncol
    refine ⟨max D₁ D₂, fun d hd ⟨mu, hmu_ne, heig⟩ ↦ ?_⟩
    rcases Nat.even_or_odd d with heven | hodd
    · refine IsRobustEigenvectorUpToSign.of_neg_tensor_even heven ?_
      rw [← symmDecompTensor_neg_lam]
      exact hD₁ d ((le_max_left D₁ D₂).trans hd)
        ⟨-mu, neg_ne_zero.mpr hmu_ne, by rw [symmDecompTensor_neg_lam]; exact heig.neg_tensor⟩
    · refine IsRobustEigenvectorUpToSign.of_neg_vec_odd hodd ?_
      have heig' : IsEuclidEigenpair (symmDecompTensor d (-lam) (-v)) (-mu) ((-v) j) := by
        rw [symmDecompTensor_neg_lam_neg_vec_of_odd hodd]; exact heig.neg_vec_of_odd hodd
      have hrob' := hD₂ d ((le_max_right D₁ D₂).trans hd) ⟨-mu, neg_ne_zero.mpr hmu_ne, heig'⟩
      rwa [symmDecompTensor_neg_lam_neg_vec_of_odd hodd] at hrob'
  · obtain ⟨D, hD⟩ :=
      exists_order_isRobustEigenvector_of_pos_of_not_collinear lam hv j hlam_pos hncol
    exact ⟨D, fun d hd heig ↦ (hD d hd heig).isRobustEigenvectorUpToSign⟩

end MainTheorem

/-! ### Section 4: Counterexamples to omitted positivity and non-collinearity hypotheses -/

section ErrataMainTheorem

/-- Counterexample on `ℝ^2` (`r = 2`) showing `0 < lam j` is needed for strict `IsRobustEigenvector`
in Theorem 3.1: for `v = ![e₀, e₁]` and `lam = ![-1, 1]`, `v 0` has nonzero eigenvalue `-1` for all
`d ≥ 3` yet `¬ IsRobustEigenvector (symmDecompTensor d lam v) (v 0)`. -/
theorem errata_thm3_1_neg_coeff_not_robust :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let lam : Fin 2 → ℝ := ![-1, 1]
    (∀ i, ‖v i‖ = 1) ∧ (∀ i, lam i ≠ 0) ∧
      (∀ i k, i ≠ k → v i ≠ v k ∧ v i ≠ -v k) ∧
      ∀ d ≥ 3, IsEuclidEigenpair (symmDecompTensor d lam v) (-1 : ℝ) (v 0) ∧
        (-1 : ℝ) ≠ 0 ∧ ¬ IsRobustEigenvector (symmDecompTensor d lam v) (v 0) := by
  intro v lam
  have hon : Orthonormal ℝ v := by
    rw [show v = fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ) by funext i; fin_cases i <;> rfl]
    exact EuclideanSpace.orthonormal_single
  have hv : ∀ i, ‖v i‖ = 1 := hon.norm_eq_one
  have hlam : ∀ i, lam i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hncol (i k : Fin 2) (hik : i ≠ k) : v i ≠ v k ∧ v i ≠ -v k := by
    have horth := hon.inner_eq_zero hik
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [heq, real_inner_self_eq_norm_sq, hv k, one_pow] at horth; norm_num at horth
    · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hv k, one_pow] at horth
      norm_num at horth
  refine ⟨hv, hlam, hncol, fun d hd ↦ ?_⟩
  have hdec : IsOdecoDecomp (symmDecompTensor d lam v) lam v := ⟨hon, rfl⟩
  have heig : IsEuclidEigenpair (symmDecompTensor d lam v) (-1 : ℝ) (v 0) := by
    simpa [lam] using hdec.isEuclidEigenpair (by omega : 2 ≤ d) 0
  exact ⟨heig, by norm_num, fun hrob ↦ by linarith [hrob.eigenvalue_pos heig]⟩
/-- Counterexample on `ℝ^2` (`r = 4`) showing non-collinearity cannot be omitted without merging
collinear terms: for `v 0 = v 3 = e₀`, `v 1, v 2 = (1/√2, ±1/√2)`, and `lam = ![1, 1, 1, -1]`,
`0 < lam 0` and `v 0` has positive eigenvalue `(1 / √2) ^ (d - 2)` for all `d ≥ 3`, yet `v 0` is
not robust for any `d ≥ 3`. -/
theorem errata_thm3_1_collinear_cancellation_not_robust :
    let v : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1,
        WithLp.toLp 2 ![1 / √(2 : ℝ), 1 / √(2 : ℝ)],
        WithLp.toLp 2 ![1 / √(2 : ℝ), -(1 / √(2 : ℝ))],
        EuclideanSpace.single 0 1]
    let lam : Fin 4 → ℝ := ![1, 1, 1, -1]
    (∀ i, ‖v i‖ = 1) ∧ (∀ i, lam i ≠ 0) ∧ 0 < lam 0 ∧
      ∀ d ≥ 3,
        IsEuclidEigenpair (symmDecompTensor d lam v) ((1 / √(2 : ℝ)) ^ (d - 2)) (v 0) ∧
        0 < ((1 / √(2 : ℝ)) ^ (d - 2) : ℝ) ∧
        ¬ IsRobustEigenvector (symmDecompTensor d lam v) (v 0) := by
  intro v lam
  have hsq2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hinv_pos : (0 : ℝ) < 1 / √2 := div_pos one_pos hsq2_pos
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
  have he₁_norm : ‖e₁‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 1
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 :=
    EuclideanSpace.orthonormal_single.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have he₁₀_orth : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁_orth]
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have hv1_eq : v 1 = (1 / √2) • e₀ + (1 / √2) • e₁ := by
    apply WithLp.ofLp_injective 2; ext k; fin_cases k <;> simp [v, e₀, e₁, EuclideanSpace.single]
  have hv2_eq : v 2 = (1 / √2) • e₀ - (1 / √2) • e₁ := by
    apply WithLp.ofLp_injective 2; ext k; fin_cases k <;>
      simp [v, e₀, e₁, EuclideanSpace.single, sub_eq_add_neg]
  have hv1_norm : ‖v 1‖ = 1 := by
    have hsq : ‖v 1‖ ^ 2 = 1 := by
      rw [hv1_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos,
        he₀_norm, he₁_norm, mul_one, inner_smul_left, inner_smul_right, he₀₁_orth]
      field_simp [hsq2_pos.ne']; linarith [hsq2]
    nlinarith [norm_nonneg (v 1)]
  have hv2_norm : ‖v 2‖ = 1 := by
    have hsq : ‖v 2‖ ^ 2 = 1 := by
      rw [hv2_eq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos,
        he₀_norm, he₁_norm, mul_one, inner_smul_left, inner_smul_right, he₀₁_orth]
      field_simp [hsq2_pos.ne']; linarith [hsq2]
    nlinarith [norm_nonneg (v 2)]
  have hv : ∀ i, ‖v i‖ = 1 := fun i ↦ by fin_cases i <;> assumption
  have hlam : ∀ i, lam i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hv12_orth : ⟪v 1, v 2⟫_ℝ = 0 := by
    rw [hv1_eq, hv2_eq, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      he₀₀, he₁₁, he₀₁_orth, he₁₀_orth]; ring
  have hv10 : ⟪v 1, v 0⟫_ℝ = 1 / √2 := by
    rw [hv1_eq, show v 0 = e₀ from rfl, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, he₀₀, he₁₀_orth]; ring
  have hv20 : ⟪v 2, v 0⟫_ℝ = 1 / √2 := by
    rw [hv2_eq, show v 0 = e₀ from rfl, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, he₀₀, he₁₀_orth]; ring
  refine ⟨hv, hlam, by norm_num [lam], fun d hd ↦ ?_⟩
  let T := symmDecompTensor d lam v
  have hTeval (x : EuclideanSpace ℝ (Fin 2)) :
      euclidVecContract T x = ⟪v 1, x⟫_ℝ ^ (d - 1) • v 1 + ⟪v 2, x⟫_ℝ ^ (d - 1) • v 2 := by
    rw [show T = symmDecompTensor d lam v from rfl,
      euclidVecContract_symmDecompTensor (by omega : 1 ≤ d), Fin.sum_univ_four]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show v 3 = v 0 from rfl, one_mul, neg_one_mul, neg_smul]; abel
  have hv1_plus_v2 : v 1 + v 2 = √2 • v 0 := by
    rw [hv1_eq, hv2_eq, show v 0 = e₀ from rfl, add_add_sub_cancel, ← add_smul]
    congr 1; field_simp [hsq2_pos.ne']; linarith [hsq2]
  have heig : IsEuclidEigenpair T ((1 / √2) ^ (d - 2)) (v 0) := by
    refine ⟨norm_ne_zero_iff.mp (by rw [hv 0]; exact one_ne_zero), ?_⟩
    rw [hTeval (v 0), hv10, hv20, ← smul_add, hv1_plus_v2, smul_smul,
      show d - 1 = (d - 2) + 1 by omega, pow_succ]
    congr 1; field_simp [hsq2_pos.ne']
  refine ⟨heig, pow_pos hinv_pos (d - 2), fun hrob ↦ ?_⟩
  obtain ⟨_, ε, hε_pos, hconv⟩ := (isRobustEigenvector_iff T (v 0)).mp hrob
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let x₀ : EuclideanSpace ℝ (Fin 2) := v 0 + t • e₁
  have hx₀_mem : x₀ ∈ Metric.ball (v 0) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, he₁_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have ha₀ : ⟪v 1, x₀⟫_ℝ = (1 + t) / √2 := by
    rw [show x₀ = e₀ + t • e₁ from rfl, hv1_eq, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      he₀₀, he₁₁, he₀₁_orth, he₁₀_orth]; ring
  have hb₀ : ⟪v 2, x₀⟫_ℝ = (1 - t) / √2 := by
    rw [show x₀ = e₀ + t • e₁ from rfl, hv2_eq, inner_sub_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      he₀₀, he₁₁, he₀₁_orth, he₁₀_orth]; ring
  let r : ℝ := (1 + t) / (1 - t)
  have h1mt_pos : 0 < 1 - t := by linarith
  have hr_gt_one : 1 < r := (one_lt_div h1mt_pos).mpr (by linarith)
  have hstep_inv (y : EuclideanSpace ℝ (Fin 2)) (hy2 : 0 < ⟪v 2, y⟫_ℝ)
      (hyr : r * ⟪v 2, y⟫_ℝ ≤ ⟪v 1, y⟫_ℝ) :
      0 < ⟪v 2, tensorPowerMap T y⟫_ℝ ∧
        r * ⟪v 2, tensorPowerMap T y⟫_ℝ ≤ ⟪v 1, tensorPowerMap T y⟫_ℝ := by
    have hcy2 : ⟪v 2, euclidVecContract T y⟫_ℝ = ⟪v 2, y⟫_ℝ ^ (d - 1) := by
      rw [hTeval y, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (v 1) (v 2), hv12_orth, real_inner_self_eq_norm_sq, hv 2, one_pow]; ring
    have hcy1 : ⟪v 1, euclidVecContract T y⟫_ℝ = ⟪v 1, y⟫_ℝ ^ (d - 1) := by
      rw [hTeval y, inner_add_right, inner_smul_right, inner_smul_right,
        hv12_orth, real_inner_self_eq_norm_sq, hv 1, one_pow]; ring
    have hcy_pos2 : 0 < ⟪v 2, euclidVecContract T y⟫_ℝ := hcy2 ▸ pow_pos hy2 (d - 1)
    have hcy_ne : euclidVecContract T y ≠ 0 := fun h0 ↦
      lt_irrefl (0 : ℝ) (by rwa [h0, inner_zero_right] at hcy_pos2)
    have hinv_pos : 0 < ‖euclidVecContract T y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hcy_ne)
    rw [tensorPowerMap_def, inner_smul_right, inner_smul_right, hcy2, hcy1]
    refine ⟨by positivity, ?_⟩
    rw [← mul_assoc, mul_comm r, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hr_gt_one.le (by omega : d - 1 ≠ 0))
      (pow_nonneg hy2.le _)).trans ((mul_pow r _ _).symm.trans_le
        (pow_le_pow_left₀ (by positivity) hyr (d - 1)))
  have horbit (k : ℕ) : 0 < ⟪v 2, (tensorPowerMap T)^[k] x₀⟫_ℝ ∧
      r * ⟪v 2, (tensorPowerMap T)^[k] x₀⟫_ℝ ≤ ⟪v 1, (tensorPowerMap T)^[k] x₀⟫_ℝ := by
    induction k with
    | zero => exact ⟨by simpa [ha₀, hb₀] using div_pos h1mt_pos hsq2_pos,
        le_of_eq (by simp only [Function.iterate_zero, id_eq, ha₀, hb₀, r]
                     field_simp [h1mt_pos.ne', hsq2_pos.ne'])⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_inv _ ih.1 ih.2
  have htend := hconv x₀ hx₀_mem
  have ht1 : Tendsto (fun k : ℕ ↦ ⟪v 1, (tensorPowerMap T)^[k] x₀⟫_ℝ) atTop (𝓝 (1 / √2)) :=
    hv10 ▸ ((continuous_const.inner continuous_id).tendsto (v 0)).comp htend
  have ht2 : Tendsto (fun k : ℕ ↦ r * ⟪v 2, (tensorPowerMap T)^[k] x₀⟫_ℝ)
      atTop (𝓝 (r * (1 / √2))) :=
    (hv20 ▸ ((continuous_const.inner continuous_id).tendsto (v 0)).comp htend).const_mul r
  have hlim_le := le_of_tendsto_of_tendsto ht2 ht1 (Eventually.of_forall fun k ↦ (horbit k).2)
  nlinarith [mul_lt_mul_of_pos_right hr_gt_one hinv_pos]
end ErrataMainTheorem
end Papers.arxiv_2111_06880
