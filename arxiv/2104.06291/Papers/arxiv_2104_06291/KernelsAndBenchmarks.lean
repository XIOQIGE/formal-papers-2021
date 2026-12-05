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
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Radial Basis Kernels, Condition Numbers, and UQ Benchmarks

This module formalizes the radial basis function (RBF) kernels, spectral condition number,
empirical $\ell_2$ root-mean-square error (RMSE), multivariate test functions, and
one-dimensional stochastic elliptic boundary value problem (BVP) from Section 4
(`sec:tests`, lines 312–578; together with the radial profile definitions on line 116) of
Akil Narayan, Liang Yan, and Tao Zhou, *Optimal design for kernel interpolation: applications to
uncertainty quantification* (`arXiv:2104.06291`).

## Main declarations

* **Radial basis function kernels**:
  `gaussianRBF`, `gaussianRBF_scaled_eq_gaussianKernel`, `isStrictlyPosDefKernel_gaussianRBF`,
  `imqRBF`, `imqRBF_eq_inverseMultiquadric`, `imqRBF_scaled_eq_inverseMultiquadricKernel`,
  `isStrictlyPosDefKernel_imqRBF`, `wendlandOrder`, `wendlandCSRBF`, `wendlandCSRBF_zero`,
  `wendlandCSRBF_eq_zero_of_one_le`, `wendlandCSRBF_nonneg`,
  `wendlandCSRBF_pos_of_nonneg_of_lt_one`.
* **SPD condition number and empirical RMSE**:
  `spdMaxEig`, `spdMinEig`, `spdConditionNumber`, `spdMinEig_pos`, `spdMinEig_le_spdMaxEig`,
  `one_le_spdConditionNumber`, `spdConditionNumber_one`,
  `empiricalRMSE`, `empiricalRMSE_nonneg`, `empiricalRMSE_eq_zero_iff`.
* **Benchmark UQ test functions**:
  `frankeFunction`, `cornerPeakWeight`, `cornerPeakFunction`, `cornerPeakFunction_zero`,
  `cornerPeakFunction_pos`, `rastrigin2DFunction`, `rastrigin2DFunction_zero`,
  `rastrigin2DFunction_nonneg`, `friedman5DFunction`.
* **1D stochastic elliptic BVP**:
  `stochasticDiffusivity`, `stochasticDiffusivity_lower_bound`, `stochasticDiffusivity_pos`,
  `stochasticEllipticConst`, `stochasticEllipticSolution`, `stochasticEllipticSolution_zero`,
  `stochasticEllipticSolution_one`, `stochasticEllipticSolution_deriv`,
  `stochasticEllipticSolution_pde`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`):
* Line 116 (Gaussian and IMQ profiles): `gaussianRBF`, `isStrictlyPosDefKernel_gaussianRBF`,
  `imqRBF`, `isStrictlyPosDefKernel_imqRBF`.
* Lines 324–327 (`E_{l_2}` RMSE): `empiricalRMSE`, `empiricalRMSE_nonneg`,
  `empiricalRMSE_eq_zero_iff`.
* Lines 330–334 (Wendland compactly supported RBF $\Phi_d(r)$): `wendlandOrder`,
  `wendlandCSRBF`, `wendlandCSRBF_zero`, `wendlandCSRBF_eq_zero_of_one_le`,
  `wendlandCSRBF_nonneg`, `wendlandCSRBF_pos_of_nonneg_of_lt_one`.
* Line 339 (`\mathrm{Cond}(\mathbf{A}) = \sigma_{\max}(\mathbf{A}) / \sigma_{\min}(\mathbf{A})`):
  `spdMaxEig`, `spdMinEig`, `spdConditionNumber`, `spdMinEig_pos`, `one_le_spdConditionNumber`,
  `spdConditionNumber_one`.
* Lines 390–396 (`\eqref{frankefun}`, 2D Franke function): `frankeFunction`.
* Lines 453–470 (`\eqref{spde}`–`\eqref{randdiff}`, 1D stochastic elliptic PDE):
  `stochasticDiffusivity`, `stochasticDiffusivity_lower_bound`, `stochasticDiffusivity_pos`,
  `stochasticEllipticConst`, `stochasticEllipticSolution`, `stochasticEllipticSolution_zero`,
  `stochasticEllipticSolution_one`, `stochasticEllipticSolution_deriv`,
  `stochasticEllipticSolution_pde`.
* Lines 502–520 (Examples 1–3: corner peak, 2D Rastrigin, 5D Friedman):
  `cornerPeakWeight`, `cornerPeakFunction`, `rastrigin2DFunction`, `rastrigin2DFunction_zero`,
  `rastrigin2DFunction_nonneg`, `friedman5DFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Function Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2104_06291

/-! ### 1. Radial Basis Function Kernels -/

section RadialBasisKernels

/-- The Gaussian radial basis profile $\Phi(r) = \exp(-r^2)$ (line 116 of
`arXiv:2104.06291`). -/
noncomputable def gaussianRBF (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

/-- Definitional unfolding of `gaussianRBF`. -/
theorem gaussianRBF_def (r : ℝ) : gaussianRBF r = Real.exp (-r ^ 2) := rfl

/-- Value of `gaussianRBF` at the origin: $\Phi(0) = 1$. -/
@[simp]
theorem gaussianRBF_zero : gaussianRBF 0 = 1 := by
  simp [gaussianRBF]

/-- Strict positivity of `gaussianRBF` everywhere on $\mathbb{R}$. -/
theorem gaussianRBF_pos (r : ℝ) : 0 < gaussianRBF r :=
  Real.exp_pos _

/-- Bridge relating the scaled Gaussian radial kernel $(x, y) \mapsto \Phi(\varepsilon \|x - y\|)$
to `RadialBasis.gaussianKernel (ε ^ 2)` on any seminormed space. -/
theorem gaussianRBF_scaled_eq_gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x y : E) :
    gaussianRBF (ε * ‖x - y‖) = RadialBasis.gaussianKernel (ε ^ 2) x y := by
  simp only [gaussianRBF, RadialBasis.gaussianKernel_def]
  congr 1
  ring

/-- **Strict positive definiteness of the scaled Gaussian RBF kernel**: for every nonzero shape
parameter $\varepsilon \ne 0$, $(x, y) \mapsto \Phi(\varepsilon \|x - y\|)$ is strictly positive
definite on any real inner-product space $V$. -/
theorem isStrictlyPosDefKernel_gaussianRBF {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ gaussianRBF (ε * ‖x - y‖)) := by
  have heq : (fun x y : V ↦ gaussianRBF (ε * ‖x - y‖)) =
      RadialBasis.gaussianKernel (ε ^ 2) :=
    funext fun x ↦ funext fun y ↦ gaussianRBF_scaled_eq_gaussianKernel ε x y
  rw [heq]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (sq_pos_of_ne_zero hε)

/-- The inverse multiquadric (IMQ) radial basis profile $\Phi(r) = (1 + r^2)^{-1/2}$ (line 116 of
`arXiv:2104.06291`). -/
noncomputable def imqRBF (r : ℝ) : ℝ :=
  (Real.sqrt (1 + r ^ 2))⁻¹

/-- Definitional unfolding of `imqRBF`. -/
theorem imqRBF_def (r : ℝ) : imqRBF r = (Real.sqrt (1 + r ^ 2))⁻¹ := rfl

/-- Value of `imqRBF` at the origin: $\Phi(0) = 1$. -/
@[simp]
theorem imqRBF_zero : imqRBF 0 = 1 := by
  simp [imqRBF]

/-- Strict positivity of `imqRBF` everywhere on $\mathbb{R}$. -/
theorem imqRBF_pos (r : ℝ) : 0 < imqRBF r := by
  rw [imqRBF]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Bridge relating `imqRBF` to `RadialBasis.inverseMultiquadric 1`. -/
theorem imqRBF_eq_inverseMultiquadric (r : ℝ) :
    imqRBF r = RadialBasis.inverseMultiquadric 1 r := by
  rw [imqRBF, RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow]

/-- Bridge relating the scaled IMQ radial kernel $(x, y) \mapsto \Phi(\varepsilon \|x - y\|)$ to
`RadialBasis.inverseMultiquadricKernel |ε|⁻¹` for $\varepsilon \ne 0$. -/
theorem imqRBF_scaled_eq_inverseMultiquadricKernel {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : ε ≠ 0) (x y : E) :
    imqRBF (ε * ‖x - y‖) = |ε|⁻¹ * RadialBasis.inverseMultiquadricKernel |ε|⁻¹ x y := by
  rw [imqRBF_eq_inverseMultiquadric, RadialBasis.inverseMultiquadric_one_mul hε,
    RadialBasis.inverseMultiquadricKernel_def]

/-- **Strict positive definiteness of the scaled IMQ RBF kernel**: for every nonzero shape
parameter $\varepsilon \ne 0$, $(x, y) \mapsto \Phi(\varepsilon \|x - y\|)$ is strictly positive
definite on any real inner-product space $V$. -/
theorem isStrictlyPosDefKernel_imqRBF {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ imqRBF (ε * ‖x - y‖)) := by
  have heq : (fun x y : V ↦ imqRBF (ε * ‖x - y‖)) =
      fun x y : V ↦ RadialBasis.inverseMultiquadric 1 (ε * ‖x - y‖) :=
    funext fun x ↦ funext fun y ↦ imqRBF_eq_inverseMultiquadric (ε * ‖x - y‖)
  rw [heq]
  exact RadialBasis.isStrictlyPosDefKernel_inverseMultiquadric_scaled hε

/-- The smoothness index $l = \lfloor d / 2 \rfloor + 4$ used in Wendland's compactly supported
radial basis function (line 334 of `arXiv:2104.06291`). -/
def wendlandOrder (d : ℕ) : ℕ :=
  d / 2 + 4

/-- Definitional unfolding of `wendlandOrder`. -/
theorem wendlandOrder_def (d : ℕ) : wendlandOrder d = d / 2 + 4 := rfl

/-- Wendland's compactly supported radial basis function $\Phi_d(r)$ of smoothness $C^6$ for
dimension $d$, defined with $l = \lfloor d / 2 \rfloor + 4$ by
$\Phi_d(r) = (1 - r)_+^{l + 3} ((l^3 + 9l^2 + 23l + 15) r^3 + (6l^2 + 36l + 45) r^2 +
(15l + 45) r + 15) / 15$ (lines 331–334 of `arXiv:2104.06291`). -/
noncomputable def wendlandCSRBF (d : ℕ) (r : ℝ) : ℝ :=
  let l : ℝ := (wendlandOrder d : ℝ)
  (max (1 - r) 0) ^ (wendlandOrder d + 3) *
    (((l ^ 3 + 9 * l ^ 2 + 23 * l + 15) * r ^ 3 +
      (6 * l ^ 2 + 36 * l + 45) * r ^ 2 +
      (15 * l + 45) * r + 15) / 15)

/-- Definitional unfolding of `wendlandCSRBF`. -/
theorem wendlandCSRBF_def (d : ℕ) (r : ℝ) :
    wendlandCSRBF d r =
      let l : ℝ := (wendlandOrder d : ℝ)
      (max (1 - r) 0) ^ (wendlandOrder d + 3) *
        (((l ^ 3 + 9 * l ^ 2 + 23 * l + 15) * r ^ 3 +
          (6 * l ^ 2 + 36 * l + 45) * r ^ 2 +
          (15 * l + 45) * r + 15) / 15) := rfl

/-- Normalization at the origin: $\Phi_d(0) = 1$ for every dimension $d \in \mathbb{N}$. -/
@[simp]
theorem wendlandCSRBF_zero (d : ℕ) : wendlandCSRBF d 0 = 1 := by
  simp [wendlandCSRBF]

/-- Compact support of Wendland's radial basis function: $\Phi_d(r) = 0$ for all $r \ge 1$. -/
theorem wendlandCSRBF_eq_zero_of_one_le (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    wendlandCSRBF d r = 0 := by
  have hmax : max (1 - r) 0 = 0 := max_eq_right (sub_nonpos.mpr hr)
  simp [wendlandCSRBF, hmax]

/-- Nonnegativity of Wendland's radial basis function: $\Phi_d(r) \ge 0$ for all $r \ge 0$. -/
theorem wendlandCSRBF_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ wendlandCSRBF d r := by
  dsimp only [wendlandCSRBF]
  have hl : (0 : ℝ) ≤ (wendlandOrder d : ℝ) := Nat.cast_nonneg _
  positivity

/-- Strict positivity of Wendland's radial basis function on $[0, 1)$: $\Phi_d(r) > 0$ whenever
$0 \le r < 1$. -/
theorem wendlandCSRBF_pos_of_nonneg_of_lt_one (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < wendlandCSRBF d r := by
  dsimp only [wendlandCSRBF]
  have hl : (0 : ℝ) ≤ (wendlandOrder d : ℝ) := Nat.cast_nonneg _
  have hmax : 0 < max (1 - r) 0 := lt_max_of_lt_left (sub_pos.mpr hr1)
  positivity

end RadialBasisKernels

/-! ### 2. Spectral Condition Number and Empirical $\ell_2$ RMSE -/

section ConditioningAndRMSE

/-- Largest eigenvalue $\lambda_{\max}(\mathbf{A})$ of a real symmetric positive-definite
matrix $\mathbf{A} \in \mathbb{R}^{(n+1)\times(n+1)}$. -/
noncomputable def spdMaxEig {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues

/-- Smallest eigenvalue $\lambda_{\min}(\mathbf{A})$ of a real symmetric positive-definite
matrix $\mathbf{A} \in \mathbb{R}^{(n+1)\times(n+1)}$. -/
noncomputable def spdMinEig {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty hA.isHermitian.eigenvalues

/-- The $\ell_2$ spectral condition number
$\mathrm{Cond}(\mathbf{A}) = \lambda_{\max}(\mathbf{A}) / \lambda_{\min}(\mathbf{A})$ of a
real symmetric positive-definite matrix $\mathbf{A}$ (line 339 of `arXiv:2104.06291`). -/
noncomputable def spdConditionNumber {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) : ℝ :=
  spdMaxEig hA / spdMinEig hA

/-- Strict positivity of the smallest eigenvalue $\lambda_{\min}(\mathbf{A}) > 0$ of a real
symmetric positive-definite matrix. -/
theorem spdMinEig_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef) :
    0 < spdMinEig hA :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i

/-- Ordering between extreme eigenvalues:
$\lambda_{\min}(\mathbf{A}) \le \lambda_{\max}(\mathbf{A})$. -/
theorem spdMinEig_le_spdMaxEig {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) :
    spdMinEig hA ≤ spdMaxEig hA :=
  (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))).trans
    (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (n + 1))))

/-- Lower bound $\mathrm{Cond}(\mathbf{A}) \ge 1$ for every real symmetric positive-definite
matrix $\mathbf{A}$. -/
theorem one_le_spdConditionNumber {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosDef) :
    1 ≤ spdConditionNumber hA :=
  (one_le_div (spdMinEig_pos hA)).mpr (spdMinEig_le_spdMaxEig hA)

/-- Exact conditioning of the identity matrix: $\mathrm{Cond}(I_{n+1}) = 1$. -/
theorem spdConditionNumber_one (n : ℕ) :
    spdConditionNumber (Matrix.PosDef.one (n := Fin (n + 1)) (R := ℝ)) = 1 := by
  let h1 := Matrix.PosDef.one (n := Fin (n + 1)) (R := ℝ)
  have heig : ∀ i : Fin (n + 1), h1.isHermitian.eigenvalues i = 1 := fun i ↦ by
    rw [h1.isHermitian.eigenvalues_eq i, Matrix.one_mulVec, RCLike.re_to_real]
    have horth : ‖h1.isHermitian.eigenvectorBasis i‖ = 1 :=
      h1.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hsq : ⟪h1.isHermitian.eigenvectorBasis i, h1.isHermitian.eigenvectorBasis i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, horth, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hsq
    simpa [h1] using hsq
  have hmax : spdMaxEig h1 = 1 := by
    simp only [spdMaxEig]
    rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ heig i, Finset.sup'_const]
  have hmin : spdMinEig h1 = 1 := by
    simp only [spdMinEig]
    rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ heig i, Finset.inf'_const]
  change spdMaxEig h1 / spdMinEig h1 = 1
  rw [hmax, hmin, div_one]

/-- The empirical $\ell_2$ root-mean-square error (RMSE)
$E_{\ell_2} = \bigl(\frac{1}{Q} \sum_{i=1}^Q |s(z_i) - u(z_i)|^2\bigr)^{1/2}$ on a test sample
of size $Q$ (line 326 of `arXiv:2104.06291`). -/
noncomputable def empiricalRMSE {Q : ℕ} (u s : Fin Q → ℝ) : ℝ :=
  Real.sqrt ((1 / (Q : ℝ)) * ∑ i : Fin Q, (s i - u i) ^ 2)

/-- Definitional unfolding of `empiricalRMSE`. -/
theorem empiricalRMSE_def {Q : ℕ} (u s : Fin Q → ℝ) :
    empiricalRMSE u s = Real.sqrt ((1 / (Q : ℝ)) * ∑ i : Fin Q, (s i - u i) ^ 2) := rfl

/-- Nonnegativity of `empiricalRMSE`. -/
theorem empiricalRMSE_nonneg {Q : ℕ} (u s : Fin Q → ℝ) : 0 ≤ empiricalRMSE u s :=
  Real.sqrt_nonneg _

/-- For a nonempty test sample ($Q > 0$), `empiricalRMSE u s = 0` if and only if $s = u$ on all
test points. -/
theorem empiricalRMSE_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (u s : Fin Q → ℝ) :
    empiricalRMSE u s = 0 ↔ s = u := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hnn : 0 ≤ (1 / (Q : ℝ)) * ∑ i : Fin Q, (s i - u i) ^ 2 := by positivity
  rw [empiricalRMSE_def, Real.sqrt_eq_zero hnn, mul_eq_zero,
    or_iff_right (one_div_ne_zero hQ_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [funext_iff, sub_eq_zero]

end ConditioningAndRMSE

/-! ### 3. Multivariate Benchmark Test Functions -/

section BenchmarkFunctions

/-- Franke's 2-dimensional benchmark test function on $[0, 1]^2$ (`\eqref{frankefun}`, lines
393–395 of `arXiv:2104.06291`). -/
noncomputable def frankeFunction (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2) / 4)) +
    (3 / 4 : ℝ) * Real.exp (-((9 * z 0 + 1) ^ 2 / 49) - (9 * z 1 + 1) ^ 2 / 10) +
    (1 / 2 : ℝ) * Real.exp (-(((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2) / 4)) -
    (1 / 5 : ℝ) * Real.exp (-((9 * z 0 - 4) ^ 2) - (9 * z 1 - 7) ^ 2)

/-- Standard corner-peak weights $\omega_i = 1 / (i + 1)^2$ (0-indexed) from Example 1 (line 503
of `arXiv:2104.06291`). -/
noncomputable def cornerPeakWeight {d : ℕ} (i : Fin d) : ℝ :=
  1 / ((i.1 + 1 : ℝ)) ^ 2

/-- The $d$-dimensional corner-peak test function
$u(z) = (1 + \sum_{i=1}^d \omega_i z^{(i)})^{-(d + 1)}$ from Example 1 (line 503 of
`arXiv:2104.06291`). -/
noncomputable def cornerPeakFunction {d : ℕ} (ω : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((1 + ∑ i : Fin d, ω i * z i) ^ (d + 1))⁻¹

/-- Normalization of `cornerPeakFunction` at the origin: $u(0) = 1$. -/
@[simp]
theorem cornerPeakFunction_zero {d : ℕ} (ω : Fin d → ℝ) :
    cornerPeakFunction ω 0 = 1 := by
  simp [cornerPeakFunction]

/-- Strict positivity of `cornerPeakFunction` on the nonnegative orthant $[0, \infty)^d$ for
nonnegative weights $\omega_i \ge 0$. -/
theorem cornerPeakFunction_pos {d : ℕ} {ω : Fin d → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ i, 0 ≤ z i) :
    0 < cornerPeakFunction ω z := by
  rw [cornerPeakFunction]
  have hsum : 0 ≤ ∑ i : Fin d, ω i * z i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (hz i)
  positivity

/-- The 2-dimensional Rastrigin test function
$u(z) = 20 + \sum_{i=1}^2 ((z^{(i)})^2 - 10 \cos(2 \pi z^{(i)}))$ from Example 2 (line 506 of
`arXiv:2104.06291`). -/
noncomputable def rastrigin2DFunction (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  20 + ∑ i : Fin 2, (z i ^ 2 - 10 * Real.cos (2 * Real.pi * z i))

/-- Global minimum value of `rastrigin2DFunction` at the origin: $u(0) = 0$. -/
@[simp]
theorem rastrigin2DFunction_zero : rastrigin2DFunction 0 = 0 := by
  simp [rastrigin2DFunction]
  norm_num

/-- Global nonnegativity of `rastrigin2DFunction` on $\mathbb{R}^2$: $u(z) \ge 0$. -/
theorem rastrigin2DFunction_nonneg (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ rastrigin2DFunction z := by
  rw [rastrigin2DFunction, Fin.sum_univ_two]
  have h0 : Real.cos (2 * Real.pi * z 0) ≤ 1 := Real.cos_le_one _
  have h1 : Real.cos (2 * Real.pi * z 1) ≤ 1 := Real.cos_le_one _
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- The 5-dimensional Friedman test function
$u(z) = 10 \sin(\pi z^{(1)} z^{(2)}) + 20 (z^{(3)} - 0.5)^2 + 10 z^{(4)} + 5 z^{(5)}$ from
Example 3 (line 519 of `arXiv:2104.06291`). -/
noncomputable def friedman5DFunction (z : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  10 * Real.sin (Real.pi * z 0 * z 1) +
    20 * (z 2 - 1 / 2) ^ 2 + 10 * z 3 + 5 * z 4

end BenchmarkFunctions

/-! ### 4. One-Dimensional Stochastic Elliptic BVP -/

section StochasticEllipticPDE

private lemma sum_inv_succ_sq_le_pi_sq_div_six (d : ℕ) :
    ∑ k : Fin d, (1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  let s : Finset ℕ := (Finset.range d).image (· + 1)
  have hle : ∑ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    (hasSum_zeta_two.summable.sum_le_tsum s (fun _ _ ↦ by positivity)).trans_eq
      hasSum_zeta_two.tsum_eq
  have hsum_eq : ∑ n ∈ s, (1 : ℝ) / (n : ℝ) ^ 2 =
      ∑ k : Fin d, (1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rfl
  rwa [hsum_eq] at hle

/-- Random diffusivity field
$\kappa(x, z) = 1 + \sigma \sum_{k=1}^d \frac{1}{k^2 \pi^2} \cos(2\pi k x)\, z^{(k)}$ for the
1D stochastic elliptic BVP (`\eqref{randdiff}`, line 465 of `arXiv:2104.06291`). -/
noncomputable def stochasticDiffusivity {d : ℕ} (σ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (x : ℝ) : ℝ :=
  1 + σ * ∑ k : Fin d,
    (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) * Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k

/-- **Uniform ellipticity lower bound**: for any parameter vector $z \in [-1, 1]^d$ and any
spatial point $x \in \mathbb{R}$, $\kappa(x, z) \ge 1 - |\sigma| / 6$. -/
theorem stochasticDiffusivity_lower_bound {d : ℕ} (σ : ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ k : Fin d, z k ∈ Set.Icc (-1) 1) (x : ℝ) :
    1 - |σ| / 6 ≤ stochasticDiffusivity σ z x := by
  have hterm : ∀ k : Fin d,
      |(1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
        Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k| ≤
      (1 / Real.pi ^ 2) * ((1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2) := fun k ↦ by
    have hcoeff_nn : 0 ≤ 1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2) := by positivity
    have hcos : |Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
    have hzk : |z k| ≤ 1 := abs_le.mpr (hz k)
    rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nn]
    calc (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
            |Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x)| * |z k|
        ≤ (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) * 1 * 1 := by gcongr
      _ = (1 / Real.pi ^ 2) * ((1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2) := by
          rw [mul_one, mul_one, mul_pow, one_div_mul_one_div, mul_comm (Real.pi ^ 2)]
  have hsum_abs :
      |∑ k : Fin d, (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
        Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k| ≤ 1 / 6 := by
    calc |∑ k : Fin d, (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
            Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k|
        ≤ ∑ k : Fin d, |(1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
            Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, (1 / Real.pi ^ 2) * ((1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 / Real.pi ^ 2) * ∑ k : Fin d, (1 : ℝ) / ((k.1 + 1 : ℝ)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_pi_sq_div_six d) (by positivity)
      _ = 1 / 6 := by field_simp [Real.pi_ne_zero]
  have hprod_abs :
      |σ * ∑ k : Fin d, (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
        Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k| ≤ |σ| / 6 := by
    rw [abs_mul]
    calc |σ| * |∑ k : Fin d, (1 / (((k.1 + 1 : ℝ) * Real.pi) ^ 2)) *
            Real.cos (2 * Real.pi * (k.1 + 1 : ℝ) * x) * z k|
        ≤ |σ| * (1 / 6) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg σ)
      _ = |σ| / 6 := by ring
  have hneg := neg_le_of_abs_le hprod_abs
  dsimp only [stochasticDiffusivity]
  linarith

/-- **Strict uniform ellipticity**: whenever $|\sigma| < 6$ and $z \in [-1, 1]^d$, the random
diffusivity satisfies $\kappa(x, z) > 0$ for all $x \in \mathbb{R}$. -/
theorem stochasticDiffusivity_pos {d : ℕ} {σ : ℝ} (hσ : |σ| < 6)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ k : Fin d, z k ∈ Set.Icc (-1) 1) (x : ℝ) :
    0 < stochasticDiffusivity σ z x := by
  have hlb := stochasticDiffusivity_lower_bound σ hz x
  linarith

private lemma continuous_stochasticDiffusivity {d : ℕ} (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (stochasticDiffusivity σ z) := by
  unfold stochasticDiffusivity
  fun_prop

/-- Integration constant
$C(z) = \bigl(\int_0^1 \frac{2t}{\kappa(t, z)}\,\mathrm{d}t\bigr) /
\bigl(\int_0^1 \frac{1}{\kappa(t, z)}\,\mathrm{d}t\bigr)$ enforcing the homogeneous Dirichlet
boundary condition $u(1, z) = 0$ for the 1D stochastic elliptic BVP (`\eqref{spde}`). -/
noncomputable def stochasticEllipticConst {d : ℕ} (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ t in (0 : ℝ)..1, (2 * t) / stochasticDiffusivity σ z t) /
    (∫ t in (0 : ℝ)..1, 1 / stochasticDiffusivity σ z t)

/-- Exact integral solution
$u(x, z) = \int_0^x \frac{C(z) - 2t}{\kappa(t, z)}\,\mathrm{d}t$ of the 1D stochastic elliptic
BVP $-\frac{\mathrm{d}}{\mathrm{d}x}[\kappa(x, z)\frac{\mathrm{d}u}{\mathrm{d}x}(x, z)] = 2$
with $u(0, z) = u(1, z) = 0$ (`\eqref{spde}`, lines 456–462 of `arXiv:2104.06291`). -/
noncomputable def stochasticEllipticSolution {d : ℕ} (σ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (stochasticEllipticConst σ z - 2 * t) / stochasticDiffusivity σ z t

/-- Left Dirichlet boundary condition: $u(0, z) = 0$. -/
@[simp]
theorem stochasticEllipticSolution_zero {d : ℕ} (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    stochasticEllipticSolution σ z 0 = 0 := by
  simp [stochasticEllipticSolution]

/-- Right Dirichlet boundary condition: $u(1, z) = 0$ under $|\sigma| < 6$ and
$z \in [-1, 1]^d$. -/
theorem stochasticEllipticSolution_one {d : ℕ} {σ : ℝ} (hσ : |σ| < 6)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ k : Fin d, z k ∈ Set.Icc (-1) 1) :
    stochasticEllipticSolution σ z 1 = 0 := by
  have hκ_cont : Continuous (stochasticDiffusivity σ z) := continuous_stochasticDiffusivity σ z
  have hκ_ne : ∀ t : ℝ, stochasticDiffusivity σ z t ≠ 0 :=
    fun t ↦ (stochasticDiffusivity_pos hσ hz t).ne'
  have hinv_cont : Continuous (fun t : ℝ ↦ 1 / stochasticDiffusivity σ z t) :=
    continuous_const.div hκ_cont hκ_ne
  have hlin_cont : Continuous (fun t : ℝ ↦ (2 * t) / stochasticDiffusivity σ z t) :=
    (continuous_const.mul continuous_id).div hκ_cont hκ_ne
  have hI1_pos : 0 < ∫ t in (0 : ℝ)..1, 1 / stochasticDiffusivity σ z t :=
    intervalIntegral.integral_pos zero_lt_one hinv_cont.continuousOn
      (fun t _ ↦ (one_div_pos.mpr (stochasticDiffusivity_pos hσ hz t)).le)
      ⟨1 / 2, by norm_num, one_div_pos.mpr (stochasticDiffusivity_pos hσ hz (1 / 2))⟩
  have hsplit :
      (fun t : ℝ ↦ (stochasticEllipticConst σ z - 2 * t) / stochasticDiffusivity σ z t) =
        fun t : ℝ ↦ stochasticEllipticConst σ z * (1 / stochasticDiffusivity σ z t) -
          (2 * t) / stochasticDiffusivity σ z t := by
    ext t
    rw [sub_div, mul_one_div]
  rw [stochasticEllipticSolution, hsplit,
    intervalIntegral.integral_sub
      ((hinv_cont.const_mul (stochasticEllipticConst σ z)).intervalIntegrable 0 1)
      (hlin_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, stochasticEllipticConst,
    div_mul_cancel₀ _ hI1_pos.ne', sub_self]

/-- Spatial derivative of the exact BVP solution:
$\frac{\mathrm{d}u}{\mathrm{d}x}(x, z) = \frac{C(z) - 2x}{\kappa(x, z)}$ for all
$x \in \mathbb{R}$. -/
theorem stochasticEllipticSolution_deriv {d : ℕ} {σ : ℝ} (hσ : |σ| < 6)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ k : Fin d, z k ∈ Set.Icc (-1) 1) (x : ℝ) :
    HasDerivAt (stochasticEllipticSolution σ z)
      ((stochasticEllipticConst σ z - 2 * x) / stochasticDiffusivity σ z x) x := by
  have hκ_cont : Continuous (stochasticDiffusivity σ z) := continuous_stochasticDiffusivity σ z
  have hκ_ne : ∀ t : ℝ, stochasticDiffusivity σ z t ≠ 0 :=
    fun t ↦ (stochasticDiffusivity_pos hσ hz t).ne'
  have hg_cont : Continuous
      (fun t : ℝ ↦ (stochasticEllipticConst σ z - 2 * t) / stochasticDiffusivity σ z t) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).div hκ_cont hκ_ne
  exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt

/-- Verification of the 1D stochastic elliptic differential equation
$-\frac{\mathrm{d}}{\mathrm{d}x}[\kappa(x, z) \frac{\mathrm{d}u}{\mathrm{d}x}(x, z)] = 2$
for $u = \mathrm{stochasticEllipticSolution}\;\sigma\;z$ and all $x \in \mathbb{R}$. -/
theorem stochasticEllipticSolution_pde {d : ℕ} {σ : ℝ} (hσ : |σ| < 6)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ k : Fin d, z k ∈ Set.Icc (-1) 1) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(stochasticDiffusivity σ z t *
        deriv (stochasticEllipticSolution σ z) t))
      2 x := by
  have heq : (fun t : ℝ ↦ -(stochasticDiffusivity σ z t *
        deriv (stochasticEllipticSolution σ z) t)) =
      fun t : ℝ ↦ 2 * t - stochasticEllipticConst σ z := by
    ext t
    rw [(stochasticEllipticSolution_deriv hσ hz t).deriv,
      mul_div_cancel₀ _ (stochasticDiffusivity_pos hσ hz t).ne', neg_sub]
  rw [heq]
  have hd := ((hasDerivAt_id x).const_mul (2 : ℝ)).sub
    (hasDerivAt_const x (stochasticEllipticConst σ z))
  exact hd.congr_deriv (by ring)

end StochasticEllipticPDE

end Papers.arxiv_2104_06291
