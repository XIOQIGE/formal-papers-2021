module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Om Aggrawal, Jan Modersitzki, "Hessian
   Initialization Strategies for L-BFGS Solving Non-linear Inverse Problems", arXiv:2103.10010,
   https://arxiv.org/abs/2103.10010. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Rayleigh

/-!
# Ordinary Least Squares, Total Least Squares, and Geometric Mean Scaling Factors

This module formalizes under standard Lean axioms the four safeguarded secant scaling factors
$\tau^{\mathrm{Dp}}$, $\tau^{\mathrm{Dz}}$, $\tau^{\mathrm{Du}}$, and $\tau^{\mathrm{GM}}$ for
structured $\ell$-BFGS Hessian initialization $B_0^k = \tau_k I + A_k$ on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`), together with their variational optimality characterizations,
$2 \times 2$ total least squares spectral analysis, magnitude orderings, and sharp discrepancy
analyses.

## Main declarations

* `Papers.arxiv_2103_10010.tauDpUnconstrained`, `Papers.arxiv_2103_10010.tauDp`,
  `Papers.arxiv_2103_10010.tauDzUnconstrained`, `Papers.arxiv_2103_10010.tauDz`:
  ordinary least squares scaling factors bridged to `InnerProductSpace.bb2Stepsize` and
  `InnerProductSpace.bb1Stepsize`.
* `Papers.arxiv_2103_10010.tlsLambda`, `Papers.arxiv_2103_10010.tauDuUnconstrained`,
  `Papers.arxiv_2103_10010.tauDu`, `Papers.arxiv_2103_10010.tlsGramMatrix`,
  `Papers.arxiv_2103_10010.tlsEigenvector`, `Papers.arxiv_2103_10010.tlsUnitMinimizer`:
  total least squares minimum eigenvalue, $2 \times 2$ Gram matrix, eigenvector, unit-sphere
  minimizer, and safeguarded scaling factor bridged to `InnerProductSpace.tlsMinVal`,
  `InnerProductSpace.tlsStep`, and `Matrix.IsSymm.minEigenvalue`.
* `Papers.arxiv_2103_10010.tauGM`, `Papers.arxiv_2103_10010.tauGMFromClamped`:
  geometric mean regression scaling factor $\max\{\|z\|/\|p\|, \tau_{\min}\}$ and clamped-product
  variant $\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\}$.
* `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_tauDp`,
  `Papers.arxiv_2103_10010.norm_smul_sub_le_tauDp_iff`,
  `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_inv_tauDzUnconstrained`,
  `Papers.arxiv_2103_10010.isLeast_norm_inv_smul_sub_tauDz_of_pos`,
  `Papers.arxiv_2103_10010.abs_tauDp_le_abs_tauDz`:
  constrained ordinary least squares optimality, inverse-rescaled data least squares optimality,
  and unconditional magnitude bound $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Dz}}|$.
* `Papers.arxiv_2103_10010.isLeast_tls_unitSphere`,
  `Papers.arxiv_2103_10010.tls_unitSphere_minimizer_ratio_eq`,
  `Papers.arxiv_2103_10010.abs_tauDp_le_abs_tauDu`,
  `Papers.arxiv_2103_10010.abs_tauDu_le_abs_tauDz`,
  `Papers.arxiv_2103_10010.lemma_tls_bounds`:
  unit-sphere total least squares optimality, minimizer coordinate-ratio identity, and exact
  unconditional chain $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Du}}| \le |\tau^{\mathrm{Dz}}|$.
* `Papers.arxiv_2103_10010.tauGMFromClamped_eq_tauGM_iff`,
  `Papers.arxiv_2103_10010.abs_tauDp_le_tauGM`,
  `Papers.arxiv_2103_10010.tauGM_le_abs_tauDz_of_inner_pos`,
  `Papers.arxiv_2103_10010.tauGM_le_abs_tauDz_iff`,
  `Papers.arxiv_2103_10010.tauDu_eq_tauGM_of_norm_eq`:
  geometric mean regression identities, sharp necessary and sufficient conditions, and `Fin 2`
  counterexamples (`exists_not_argmin_literal_smul_tauDz`, `exists_no_min_inv_smul_of_inner_neg`,
  `tauGMFromClamped_ne_tauGM_finTwo`, `tauGM_gt_abs_tauDz_finTwo`).

## Source correspondence

* `02-initmethods.tex`, `` (lines 34–86):
  * `` (lines 34–58): `tauDp`, `tauDz`, `isLeast_norm_smul_sub_tauDp`,
    `norm_smul_sub_le_tauDp_iff`, `isLeast_norm_smul_sub_inv_tauDzUnconstrained`,
    `isLeast_norm_inv_smul_sub_tauDz_of_pos`, `norm_inv_smul_sub_le_tauDz_iff`,
    `abs_tauDp_le_abs_tauDz`.
  * `` (lines 65–79): `tlsLambda`, `tauDu`, `tlsGramMatrix`, `tlsEigenvector`,
    `tlsUnitMinimizer`, `tlsLambda_eq_minEigenvalue_tlsGramMatrix`,
    `tauDuUnconstrained_eq_div_norm_sq_sub`, `isLeast_tls_unitSphere`,
    `tls_unitSphere_minimizer_ratio_eq`, `abs_tauDp_le_abs_tauDu`, `abs_tauDu_le_abs_tauDz`,
    `lemma_tls_bounds`.
  * `` (lines 81–85): `tauGM`, `tauGMFromClamped`, `tauDp_mul_tauDz_nonneg`,
    `max_sqrt_tauUnconstrained_mul_eq_tauGM`, `tauGM_le_tauGMFromClamped`,
    `tauGMFromClamped_eq_tauGM_iff`, `abs_tauDp_le_tauGM`, `tauGM_le_abs_tauDz_of_inner_pos`,
    `tauGM_le_abs_tauDz_iff`, `tauDu_eq_tauGM_of_norm_eq`.

## Formalization Notes

* `` (`02-initmethods.tex:45-48`): The literal constrained problem
  $\min_{\xi \ge \tau_{\min}} \|\xi z - p\|$ has unique minimizer
  $\max\{(p^\top z)/(z^\top z), \tau_{\min}\}$ rather than $\tau^{\mathrm{Dz}}$
  (`exists_not_argmin_literal_smul_tauDz`). Under the inverse parameterization $\xi = \tau^{-1}$
  indicated in the proof (`"the result follows from rescaling"`), $\tau^{\mathrm{Dz}}$ uniquely
  minimizes $\tau \mapsto \|\tau^{-1} z - p\|$ over $\tau \ge \tau_{\min}$ when $p^\top z > 0$ and
  $\tau_{\min} > 0$ (`isLeast_norm_inv_smul_sub_tauDz_of_pos`), whereas for $p^\top z < 0$ and
  $\tau_{\min} > 0$ no minimizer exists on $[\tau_{\min}, \infty)$
  (`exists_no_min_inv_smul_of_inner_neg`).
* `` (`02-initmethods.tex:83`): The middle expression
  $\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\}$ and right-hand expression
  $\max\{(\|z\|^2/\|p\|^2)^{1/2}, \tau_{\min}\}$ coincide when $p^\top z > 0$ if and only if
  $\tau_{\min} \le (p^\top z)/\|p\|^2$ or $\|z\|^2/(p^\top z) \le \tau_{\min}$
  (`tauGMFromClamped_eq_tauGM_iff`), and differ strictly when $\tau_{\min}$ lies strictly between
  the two unconstrained ratios (`tauGMFromClamped_ne_tauGM_finTwo`).
* `` (`02-initmethods.tex:85`): While $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}}$
  holds for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$ (`abs_tauDp_le_tauGM`), the upper
  bound $\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ holds if and only if $p^\top z > 0$ or
  $\|z\|/\|p\| \le |\tau_{\min}|$ (`tauGM_le_abs_tauDz_iff`), failing on genuine examples with
  $p^\top z < 0$ (`tauGM_gt_abs_tauDz_finTwo`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2103_10010

/-! ### 1. Definitions and Basic APIs for the Four Proposed Scaling Factors -/

section Definitions

variable {n : ℕ}

/-- Unconstrained primal ordinary least squares scaling ratio
$(p^\top z) / (p^\top p)$ on $\mathbb{R}^n$. -/
noncomputable def tauDpUnconstrained (p z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪p, z⟫_ℝ / ⟪p, p⟫_ℝ

/-- Definitional expansion of `tauDpUnconstrained`. -/
theorem tauDpUnconstrained_def (p z : EuclideanSpace ℝ (Fin n)) :
    tauDpUnconstrained p z = ⟪p, z⟫_ℝ / ⟪p, p⟫_ℝ := rfl

@[simp, grind =]
theorem tauDpUnconstrained_zero_left (z : EuclideanSpace ℝ (Fin n)) :
    tauDpUnconstrained 0 z = 0 := by simp [tauDpUnconstrained_def]

@[simp, grind =]
theorem tauDpUnconstrained_zero_right (p : EuclideanSpace ℝ (Fin n)) :
    tauDpUnconstrained p 0 = 0 := by simp [tauDpUnconstrained_def]

/-- Bridge identifying `tauDpUnconstrained p z` with `InnerProductSpace.bb2Stepsize z p`. -/
theorem tauDpUnconstrained_eq_bb2Stepsize (p z : EuclideanSpace ℝ (Fin n)) :
    tauDpUnconstrained p z = InnerProductSpace.bb2Stepsize z p := by
  rw [tauDpUnconstrained_def, InnerProductSpace.bb2Stepsize_def, real_inner_comm p z]

/-- Safeguarded primal ordinary least squares scaling factor
$\tau^{\mathrm{Dp}} = \max\{(p^\top z)/(p^\top p), \tau_{\min}\}$. -/
noncomputable def tauDp (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) : ℝ :=
  max (⟪p, z⟫_ℝ / ⟪p, p⟫_ℝ) τ_min

/-- Definitional expansion of `tauDp`. -/
theorem tauDp_def (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDp p z τ_min = max (⟪p, z⟫_ℝ / ⟪p, p⟫_ℝ) τ_min := rfl

/-- Representation of `tauDp` as `max (tauDpUnconstrained p z) τ_min`. -/
theorem tauDp_eq_max_unconstrained (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDp p z τ_min = max (tauDpUnconstrained p z) τ_min := rfl

@[simp, grind =]
theorem tauDp_zero_left (z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDp 0 z τ_min = max 0 τ_min := by simp [tauDp_def]

@[simp, grind =]
theorem tauDp_zero_right (p : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDp p 0 τ_min = max 0 τ_min := by simp [tauDp_def]

/-- Safeguard lower bound $\tau_{\min} \le \tau^{\mathrm{Dp}}$. -/
@[simp, grind <=]
theorem le_tauDp (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ tauDp p z τ_min := le_max_right _ _

/-- Lower bound `tauDpUnconstrained p z ≤ tauDp p z τ_min`. -/
theorem tauDpUnconstrained_le_tauDp (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDpUnconstrained p z ≤ tauDp p z τ_min := le_max_left _ _

/-- Unconstrained dual/residual ordinary least squares scaling ratio
$(z^\top z) / (p^\top z)$ on $\mathbb{R}^n$. -/
noncomputable def tauDzUnconstrained (p z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪z, z⟫_ℝ / ⟪p, z⟫_ℝ

/-- Definitional expansion of `tauDzUnconstrained`. -/
theorem tauDzUnconstrained_def (p z : EuclideanSpace ℝ (Fin n)) :
    tauDzUnconstrained p z = ⟪z, z⟫_ℝ / ⟪p, z⟫_ℝ := rfl

@[simp, grind =]
theorem tauDzUnconstrained_zero_left (z : EuclideanSpace ℝ (Fin n)) :
    tauDzUnconstrained 0 z = 0 := by simp [tauDzUnconstrained_def]

@[simp, grind =]
theorem tauDzUnconstrained_zero_right (p : EuclideanSpace ℝ (Fin n)) :
    tauDzUnconstrained p 0 = 0 := by simp [tauDzUnconstrained_def]

/-- Bridge identifying `tauDzUnconstrained p z` with `InnerProductSpace.bb1Stepsize z p`. -/
theorem tauDzUnconstrained_eq_bb1Stepsize (p z : EuclideanSpace ℝ (Fin n)) :
    tauDzUnconstrained p z = InnerProductSpace.bb1Stepsize z p := by
  rw [tauDzUnconstrained_def, InnerProductSpace.bb1Stepsize_def, real_inner_comm p z]

/-- Safeguarded dual/residual ordinary least squares scaling factor
$\tau^{\mathrm{Dz}} = \max\{(z^\top z)/(p^\top z), \tau_{\min}\}$. -/
noncomputable def tauDz (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) : ℝ :=
  max (⟪z, z⟫_ℝ / ⟪p, z⟫_ℝ) τ_min

/-- Definitional expansion of `tauDz`. -/
theorem tauDz_def (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDz p z τ_min = max (⟪z, z⟫_ℝ / ⟪p, z⟫_ℝ) τ_min := rfl

/-- Representation of `tauDz` as `max (tauDzUnconstrained p z) τ_min`. -/
theorem tauDz_eq_max_unconstrained (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDz p z τ_min = max (tauDzUnconstrained p z) τ_min := rfl

@[simp, grind =]
theorem tauDz_zero_left (z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDz 0 z τ_min = max 0 τ_min := by simp [tauDz_def]

@[simp, grind =]
theorem tauDz_zero_right (p : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDz p 0 τ_min = max 0 τ_min := by simp [tauDz_def]

/-- Safeguard lower bound $\tau_{\min} \le \tau^{\mathrm{Dz}}$. -/
@[simp, grind <=]
theorem le_tauDz (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ tauDz p z τ_min := le_max_right _ _

/-- Lower bound `tauDzUnconstrained p z ≤ tauDz p z τ_min`. -/
theorem tauDzUnconstrained_le_tauDz (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDzUnconstrained p z ≤ tauDz p z τ_min := le_max_left _ _

/-- Closed-form smaller eigenvalue
$\lambda = (\|p\|^2 + \|z\|^2 - \sqrt{(\|p\|^2 - \|z\|^2)^2 + 4 (p^\top z)^2}) / 2$
of the $2 \times 2$ total least squares Gram matrix for $U = [p, -z]$. -/
noncomputable def tlsLambda (p z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖p‖ ^ 2 + ‖z‖ ^ 2 - Real.sqrt ((‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2)) / 2

/-- Definitional expansion of `tlsLambda`. -/
theorem tlsLambda_def (p z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p z =
      (‖p‖ ^ 2 + ‖z‖ ^ 2 - Real.sqrt ((‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2)) / 2 := rfl

section
open PaperLib

/-- Bridge identifying `tlsLambda p z` with `InnerProductSpace.tlsMinVal z p`. -/
theorem tlsLambda_eq_tlsMinVal (p z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p z = InnerProductSpace.tlsMinVal z p := by
  rw [tlsLambda_def, InnerProductSpace.tlsMinVal_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm p z]

@[simp, grind =]
theorem tlsLambda_zero_left (z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda 0 z = 0 := by rw [tlsLambda_eq_tlsMinVal, InnerProductSpace.tlsMinVal_zero_right]

@[simp, grind =]
theorem tlsLambda_zero_right (p : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p 0 = 0 := by rw [tlsLambda_eq_tlsMinVal, InnerProductSpace.tlsMinVal_zero_left]

end

/-- Symmetry of `tlsLambda` in $(p, z)$. -/
theorem tlsLambda_comm (p z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p z = tlsLambda z p := by
  rw [tlsLambda_def, tlsLambda_def, real_inner_comm p z]
  have hsq : (‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 = (‖z‖ ^ 2 - ‖p‖ ^ 2) ^ 2 := by ring
  rw [hsq, add_comm (‖p‖ ^ 2) (‖z‖ ^ 2)]

/-- Unconstrained total least squares scaling ratio
$(\|z\|^2 - \lambda) / (p^\top z)$ on $\mathbb{R}^n$. -/
noncomputable def tauDuUnconstrained (p z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖z‖ ^ 2 - tlsLambda p z) / ⟪p, z⟫_ℝ

/-- Definitional expansion of `tauDuUnconstrained`. -/
theorem tauDuUnconstrained_def (p z : EuclideanSpace ℝ (Fin n)) :
    tauDuUnconstrained p z = (‖z‖ ^ 2 - tlsLambda p z) / ⟪p, z⟫_ℝ := rfl

section
open PaperLib

/-- Bridge identifying `tauDuUnconstrained p z` with `InnerProductSpace.tlsStep z p`
unconditionally for all $p, z \in \mathbb{R}^n$. -/
theorem tauDuUnconstrained_eq_tlsStep (p z : EuclideanSpace ℝ (Fin n)) :
    tauDuUnconstrained p z = InnerProductSpace.tlsStep z p := by
  rw [tauDuUnconstrained_def, tlsLambda_def, InnerProductSpace.tlsStep_def,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p z]
  have hnum :
      ‖z‖ ^ 2 - (‖p‖ ^ 2 + ‖z‖ ^ 2 - Real.sqrt ((‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2)) /
          2 =
        (‖z‖ ^ 2 - ‖p‖ ^ 2 + Real.sqrt ((‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2)) / 2 := by
    ring
  rw [hnum, div_div]

@[simp, grind =]
theorem tauDuUnconstrained_zero_left (z : EuclideanSpace ℝ (Fin n)) :
    tauDuUnconstrained 0 z = 0 := by
  rw [tauDuUnconstrained_eq_tlsStep, InnerProductSpace.tlsStep_zero_right]

@[simp, grind =]
theorem tauDuUnconstrained_zero_right (p : EuclideanSpace ℝ (Fin n)) :
    tauDuUnconstrained p 0 = 0 := by
  rw [tauDuUnconstrained_eq_tlsStep, InnerProductSpace.tlsStep_zero_left]

end

/-- Safeguarded total least squares scaling factor
$\tau^{\mathrm{Du}} = \max\{(\|z\|^2 - \lambda)/(p^\top z), \tau_{\min}\}$. -/
noncomputable def tauDu (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) : ℝ :=
  max ((‖z‖ ^ 2 - tlsLambda p z) / ⟪p, z⟫_ℝ) τ_min

/-- Definitional expansion of `tauDu`. -/
theorem tauDu_def (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDu p z τ_min = max ((‖z‖ ^ 2 - tlsLambda p z) / ⟪p, z⟫_ℝ) τ_min := rfl

/-- Representation of `tauDu` as `max (tauDuUnconstrained p z) τ_min`. -/
theorem tauDu_eq_max_unconstrained (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDu p z τ_min = max (tauDuUnconstrained p z) τ_min := rfl

@[simp, grind =]
theorem tauDu_zero_left (z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDu 0 z τ_min = max 0 τ_min := by
  rw [tauDu_eq_max_unconstrained, tauDuUnconstrained_zero_left]

@[simp, grind =]
theorem tauDu_zero_right (p : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDu p 0 τ_min = max 0 τ_min := by
  rw [tauDu_eq_max_unconstrained, tauDuUnconstrained_zero_right]

/-- Safeguard lower bound $\tau_{\min} \le \tau^{\mathrm{Du}}$. -/
@[simp, grind <=]
theorem le_tauDu (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ tauDu p z τ_min := le_max_right _ _

/-- Lower bound `tauDuUnconstrained p z ≤ tauDu p z τ_min`. -/
theorem tauDuUnconstrained_le_tauDu (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauDuUnconstrained p z ≤ tauDu p z τ_min := le_max_left _ _

/-- Safeguarded geometric mean regression scaling factor
$\tau^{\mathrm{GM}} = \max\{(\|z\|^2 / \|p\|^2)^{1/2}, \tau_{\min}\}$. -/
noncomputable def tauGM (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) : ℝ :=
  max (Real.sqrt (‖z‖ ^ 2 / ‖p‖ ^ 2)) τ_min

/-- Definitional expansion of `tauGM`. -/
theorem tauGM_def (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauGM p z τ_min = max (Real.sqrt (‖z‖ ^ 2 / ‖p‖ ^ 2)) τ_min := rfl

/-- Simplification of `tauGM` to $\max\{\|z\| / \|p\|, \tau_{\min}\}$. -/
@[simp, grind =]
theorem tauGM_eq_max_norm_div (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauGM p z τ_min = max (‖z‖ / ‖p‖) τ_min := by
  rw [tauGM_def, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg z) (norm_nonneg p))]

/-- Safeguard lower bound $\tau_{\min} \le \tau^{\mathrm{GM}}$. -/
theorem le_tauGM (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ tauGM p z τ_min := le_max_right _ _

/-- Clamped-product geometric mean variant
$\max\{(\tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}})^{1/2}, \tau_{\min}\}$. -/
noncomputable def tauGMFromClamped (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) : ℝ :=
  max (Real.sqrt (tauDp p z τ_min * tauDz p z τ_min)) τ_min

/-- Definitional expansion of `tauGMFromClamped`. -/
theorem tauGMFromClamped_def (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    tauGMFromClamped p z τ_min = max (Real.sqrt (tauDp p z τ_min * tauDz p z τ_min)) τ_min := rfl

/-- Safeguard lower bound $\tau_{\min} \le \mathrm{tauGMFromClamped}$. -/
@[simp, grind <=]
theorem le_tauGMFromClamped (p z : EuclideanSpace ℝ (Fin n)) (τ_min : ℝ) :
    τ_min ≤ tauGMFromClamped p z τ_min := le_max_right _ _

end Definitions

/-! ### 2. Ordinary Least Squares Optimality, Inverse Rescaling, and Magnitude Bound -/

section OrdinaryLeastSquares

variable {n : ℕ}

private lemma left_ne_zero_of_inner_ne_zero {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    p ≠ 0 := fun hp0 ↦ hpz (by rw [hp0, inner_zero_left])

private lemma right_ne_zero_of_inner_ne_zero {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    z ≠ 0 := fun hz0 ↦ hpz (by rw [hz0, inner_zero_right])

private lemma norm_sq_left_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (left_ne_zero_of_inner_ne_zero hpz))

private lemma norm_sq_right_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_inner_ne_zero hpz))

private lemma inner_sq_le_norm_sq_mul_norm_sq (p z : EuclideanSpace ℝ (Fin n)) :
    ⟪p, z⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖z‖ ^ 2 := by
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p z) 2

/-- Exact completion of the square for $\xi \mapsto \|\xi p - z\|^2$ around `tauDpUnconstrained`. -/
theorem norm_smul_sub_sq_eq_tauDpUnconstrained {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    (z : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    ‖ξ • p - z‖ ^ 2 =
      ‖p‖ ^ 2 * (ξ - tauDpUnconstrained p z) ^ 2 +
        (‖z‖ ^ 2 - ‖p‖ ^ 2 * tauDpUnconstrained p z ^ 2) := by
  have hp2 : ‖p‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    tauDpUnconstrained_def, real_inner_self_eq_norm_sq]
  field_simp [hp2]
  ring

private lemma sq_sub_max_le_sq_sub (a τ_min : ℝ) {ξ : ℝ} (hξ : τ_min ≤ ξ) :
    (max a τ_min - a) ^ 2 ≤ (ξ - a) ^ 2 ∧
      ((ξ - a) ^ 2 ≤ (max a τ_min - a) ^ 2 ↔ ξ = max a τ_min) := by
  by_cases ha : a ≤ τ_min
  · rw [max_eq_right ha]
    have h1 : 0 ≤ τ_min - a := sub_nonneg.mpr ha
    have h2 : τ_min - a ≤ ξ - a := sub_le_sub_right hξ a
    refine ⟨pow_le_pow_left₀ h1 h2 2, ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
    have h3 : ξ - a ≤ τ_min - a := (sq_le_sq₀ (h1.trans h2) h1).mp hle
    linarith
  · push Not at ha
    rw [max_eq_left ha.le, sub_self, zero_pow two_ne_zero]
    refine ⟨sq_nonneg _, ⟨fun hle ↦ ?_, fun h ↦ by simp [h]⟩⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Unconstrained primal ordinary least squares optimality: whenever $p \ne 0$,
`tauDpUnconstrained p z` attains the global minimum of $\xi \mapsto \|\xi p - z\|$ on
$\mathbb{R}$. -/
theorem isLeast_norm_smul_sub_tauDpUnconstrained {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range fun ξ : ℝ ↦ ‖ξ • p - z‖) ‖tauDpUnconstrained p z • p - z‖ := by
  refine ⟨⟨tauDpUnconstrained p z, rfl⟩, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  dsimp only
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_smul_sub_sq_eq_tauDpUnconstrained hp z (tauDpUnconstrained p z),
    norm_smul_sub_sq_eq_tauDpUnconstrained hp z ξ, sub_self, zero_pow two_ne_zero, mul_zero,
    zero_add]
  exact le_add_of_nonneg_left (by positivity)

/-- Constrained primal ordinary least squares optimality: for all $p, z \in \mathbb{R}^n$ with
$p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$, $\tau^{\mathrm{Dp}}$ attains the minimum of
$\xi \mapsto \|\xi p - z\|$ over $[\tau_{\min}, \infty)$. -/
theorem isLeast_norm_smul_sub_tauDp {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    IsLeast ((fun ξ : ℝ ↦ ‖ξ • p - z‖) '' Set.Ici τ_min) ‖tauDp p z τ_min • p - z‖ := by
  have hp : p ≠ 0 := left_ne_zero_of_inner_ne_zero hpz
  have hp2 : 0 < ‖p‖ ^ 2 := norm_sq_left_pos hpz
  refine ⟨⟨tauDp p z τ_min, le_tauDp p z τ_min, rfl⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_smul_sub_sq_eq_tauDpUnconstrained hp z (tauDp p z τ_min),
    norm_smul_sub_sq_eq_tauDpUnconstrained hp z ξ, tauDp_eq_max_unconstrained]
  have hsq := (sq_sub_max_le_sq_sub (tauDpUnconstrained p z) τ_min hξ).1
  nlinarith

/-- Strict uniqueness of the constrained primal ordinary least squares minimizer
$\tau^{\mathrm{Dp}}$ on $[\tau_{\min}, \infty)$ whenever $p^\top z \ne 0$. -/
theorem norm_smul_sub_le_tauDp_iff {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    {τ_min ξ : ℝ} (hξ : τ_min ≤ ξ) :
    ‖ξ • p - z‖ ≤ ‖tauDp p z τ_min • p - z‖ ↔ ξ = tauDp p z τ_min := by
  have hp : p ≠ 0 := left_ne_zero_of_inner_ne_zero hpz
  have hp2 : 0 < ‖p‖ ^ 2 := norm_sq_left_pos hpz
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_smul_sub_sq_eq_tauDpUnconstrained hp z ξ,
    norm_smul_sub_sq_eq_tauDpUnconstrained hp z (tauDp p z τ_min), tauDp_eq_max_unconstrained]
  have hiff := (sq_sub_max_le_sq_sub (tauDpUnconstrained p z) τ_min hξ).2
  exact ⟨fun hle ↦ hiff.mp (by nlinarith), fun heq ↦ by rw [heq]⟩

/-- Reciprocal identity `(tauDzUnconstrained p z)⁻¹ = ⟪p, z⟫_ℝ / ⟪z, z⟫_ℝ`. -/
theorem inv_tauDzUnconstrained_eq (p z : EuclideanSpace ℝ (Fin n)) :
    (tauDzUnconstrained p z)⁻¹ = ⟪p, z⟫_ℝ / ⟪z, z⟫_ℝ := by
  rw [tauDzUnconstrained_def, inv_div]

/-- Unconstrained inverse-scaling characterization for $(D_z)$: whenever $p^\top z \ne 0$,
$\xi^* = (\mathrm{tauDzUnconstrained}(p, z))^{-1} = (p^\top z)/(z^\top z)$ is the unique global
minimizer of $\xi \mapsto \|\xi z - p\|$ on $\mathbb{R}$, and safeguarding $(\xi^*)^{-1}$ at
$\tau_{\min}$ recovers $\tau^{\mathrm{Dz}}$. -/
theorem isLeast_norm_smul_sub_inv_tauDzUnconstrained {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) (τ_min : ℝ) :
    IsLeast (Set.range fun ξ : ℝ ↦ ‖ξ • z - p‖) ‖(tauDzUnconstrained p z)⁻¹ • z - p‖ ∧
      (∀ ξ : ℝ, ‖ξ • z - p‖ ≤ ‖(tauDzUnconstrained p z)⁻¹ • z - p‖ ↔
        ξ = (tauDzUnconstrained p z)⁻¹) ∧
      tauDz p z τ_min = max (((tauDzUnconstrained p z)⁻¹)⁻¹) τ_min := by
  have hz : z ≠ 0 := right_ne_zero_of_inner_ne_zero hpz
  have hz2 : 0 < ‖z‖ ^ 2 := norm_sq_right_pos hpz
  have hinv_eq : (tauDzUnconstrained p z)⁻¹ = tauDpUnconstrained z p := by
    rw [inv_tauDzUnconstrained_eq, tauDpUnconstrained_def, real_inner_comm p z]
  refine ⟨hinv_eq ▸ isLeast_norm_smul_sub_tauDpUnconstrained hz p, fun ξ ↦ ?_,
    by rw [inv_inv, tauDz_eq_max_unconstrained]⟩
  rw [hinv_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_smul_sub_sq_eq_tauDpUnconstrained hz p ξ,
    norm_smul_sub_sq_eq_tauDpUnconstrained hz p (tauDpUnconstrained z p),
    sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
  refine ⟨fun hle ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : (ξ - tauDpUnconstrained z p) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma sq_inv_sub_le_of_pos {a τ_min τ : ℝ} (ha : 0 < a) (hτ_min : 0 < τ_min)
    (hτ : τ_min ≤ τ) :
    ((max a⁻¹ τ_min)⁻¹ - a) ^ 2 ≤ (τ⁻¹ - a) ^ 2 ∧
      ((τ⁻¹ - a) ^ 2 ≤ ((max a⁻¹ τ_min)⁻¹ - a) ^ 2 ↔ τ = max a⁻¹ τ_min) := by
  by_cases hcmp : τ_min ≤ a⁻¹
  · rw [max_eq_left hcmp, inv_inv, sub_self, zero_pow two_ne_zero]
    refine ⟨sq_nonneg _, ⟨fun hle ↦ ?_, fun h ↦ by rw [h, inv_inv, sub_self, zero_pow two_ne_zero]⟩⟩
    have hinv : τ⁻¹ = a := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    exact inv_injective (by rwa [inv_inv])
  · push Not at hcmp
    rw [max_eq_right hcmp.le]
    have h_inv_le : τ⁻¹ ≤ τ_min⁻¹ := inv_anti₀ hτ_min hτ
    have h_inv_lt_a : τ_min⁻¹ < a := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ha) hcmp
    have hpos1 : 0 < a - τ_min⁻¹ := sub_pos.mpr h_inv_lt_a
    have hle_diff : a - τ_min⁻¹ ≤ a - τ⁻¹ := sub_le_sub_left h_inv_le a
    rw [show (τ_min⁻¹ - a) ^ 2 = (a - τ_min⁻¹) ^ 2 by ring,
      show (τ⁻¹ - a) ^ 2 = (a - τ⁻¹) ^ 2 by ring]
    refine ⟨pow_le_pow_left₀ hpos1.le hle_diff 2, ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
    have h3 : a - τ⁻¹ ≤ a - τ_min⁻¹ := (sq_le_sq₀ (hpos1.le.trans hle_diff) hpos1.le).mp hle
    exact inv_injective (le_antisymm h_inv_le (by linarith))

/-- Direct constrained rescaled optimality for $(D_z)$: whenever $p^\top z > 0$ and
$\tau_{\min} > 0$, $\tau^{\mathrm{Dz}}$ attains the global minimum of
$\tau \mapsto \|\tau^{-1} z - p\|$ over $[\tau_{\min}, \infty)$. -/
theorem isLeast_norm_inv_smul_sub_tauDz_of_pos {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : 0 < ⟪p, z⟫_ℝ) {τ_min : ℝ} (hτ_min : 0 < τ_min) :
    IsLeast ((fun τ : ℝ ↦ ‖τ⁻¹ • z - p‖) '' Set.Ici τ_min) ‖(tauDz p z τ_min)⁻¹ • z - p‖ := by
  have hz : z ≠ 0 := right_ne_zero_of_inner_ne_zero hpz.ne'
  have hz2 : 0 < ‖z‖ ^ 2 := norm_sq_right_pos hpz.ne'
  have ha_pos : 0 < tauDpUnconstrained z p := by
    rw [tauDpUnconstrained_def, real_inner_comm p z, real_inner_self_eq_norm_sq]
    exact div_pos hpz hz2
  have htauDz : tauDz p z τ_min = max (tauDpUnconstrained z p)⁻¹ τ_min := by
    rw [tauDz_def, tauDpUnconstrained_def, real_inner_comm z p, inv_div]
  refine ⟨⟨tauDz p z τ_min, le_tauDz p z τ_min, rfl⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_smul_sub_sq_eq_tauDpUnconstrained hz p (tauDz p z τ_min)⁻¹,
    norm_smul_sub_sq_eq_tauDpUnconstrained hz p τ⁻¹, htauDz]
  have hsq := (sq_inv_sub_le_of_pos ha_pos hτ_min hτ).1
  nlinarith

/-- Strict uniqueness of the constrained rescaled minimizer $\tau^{\mathrm{Dz}}$ of
$\tau \mapsto \|\tau^{-1} z - p\|$ on $[\tau_{\min}, \infty)$ when $p^\top z > 0$ and
$\tau_{\min} > 0$. -/
theorem norm_inv_smul_sub_le_tauDz_iff {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    {τ_min τ : ℝ} (hτ_min : 0 < τ_min) (hτ : τ_min ≤ τ) :
    ‖τ⁻¹ • z - p‖ ≤ ‖(tauDz p z τ_min)⁻¹ • z - p‖ ↔ τ = tauDz p z τ_min := by
  have hz : z ≠ 0 := right_ne_zero_of_inner_ne_zero hpz.ne'
  have hz2 : 0 < ‖z‖ ^ 2 := norm_sq_right_pos hpz.ne'
  have ha_pos : 0 < tauDpUnconstrained z p := by
    rw [tauDpUnconstrained_def, real_inner_comm p z, real_inner_self_eq_norm_sq]
    exact div_pos hpz hz2
  have htauDz : tauDz p z τ_min = max (tauDpUnconstrained z p)⁻¹ τ_min := by
    rw [tauDz_def, tauDpUnconstrained_def, real_inner_comm z p, inv_div]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_smul_sub_sq_eq_tauDpUnconstrained hz p τ⁻¹,
    norm_smul_sub_sq_eq_tauDpUnconstrained hz p (tauDz p z τ_min)⁻¹, htauDz]
  have hiff := (sq_inv_sub_le_of_pos ha_pos hτ_min hτ).2
  exact ⟨fun hle ↦ hiff.mp (by nlinarith), fun heq ↦ by rw [heq]⟩

/-- Concrete witness on $\mathbb{R}^2$ showing that under the literal unrescaled objective
$\min_{\xi \ge \tau_{\min}} \|\xi z - p\|$, the unique minimizer for $p = (1, 0)$, $z = (2, 0)$,
and $\tau_{\min} = 1/4$ is $\xi = 1/2$, whereas $\tau^{\mathrm{Dz}} = 2$. -/
theorem exists_not_argmin_literal_smul_tauDz :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let τ_min : ℝ := 1 / 4
    0 < ⟪p, z⟫_ℝ ∧
      IsLeast ((fun ξ : ℝ ↦ ‖ξ • z - p‖) '' Set.Ici τ_min) ‖(1 / 2 : ℝ) • z - p‖ ∧
      (∀ ξ ≥ τ_min, ‖ξ • z - p‖ ≤ ‖(1 / 2 : ℝ) • z - p‖ ↔ ξ = 1 / 2) ∧
      tauDz p z τ_min = 2 ∧
      ‖(1 / 2 : ℝ) • z - p‖ < ‖tauDz p z τ_min • z - p‖ := by
  intro p z τ_min
  have hpz : ⟪p, z⟫_ℝ = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, z]
  have hzp_ne : ⟪z, p⟫_ℝ ≠ 0 := by rw [real_inner_comm, hpz]; norm_num
  have hzz : ⟪z, z⟫_ℝ = 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [z, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have htauDp_zp : tauDp z p τ_min = 1 / 2 := by
    rw [tauDp_def, real_inner_comm p z, hpz, hzz]; norm_num [τ_min]
  have htauDz : tauDz p z τ_min = 2 := by rw [tauDz_def, hzz, hpz]; norm_num [τ_min]
  have hleast := isLeast_norm_smul_sub_tauDp hzp_ne τ_min
  rw [htauDp_zp] at hleast
  have huniq : ∀ ξ ≥ τ_min, ‖ξ • z - p‖ ≤ ‖(1 / 2 : ℝ) • z - p‖ ↔ ξ = 1 / 2 := fun ξ hξ ↦ by
    simpa only [htauDp_zp] using norm_smul_sub_le_tauDp_iff hzp_ne hξ
  have hstrict : ‖(1 / 2 : ℝ) • z - p‖ < ‖tauDz p z τ_min • z - p‖ := by
    refine lt_of_not_ge fun hge ↦ ?_
    have heq := (huniq (tauDz p z τ_min) (le_tauDz p z τ_min)).mp hge
    linarith [htauDz]
  exact ⟨by linarith [hpz], hleast, huniq, htauDz, hstrict⟩

/-- Concrete witness on $\mathbb{R}^2$ with $p = (1, 0)$, $z = (-3, 4)$, and
$\tau_{\min} = 10^{-6}$ ($p^\top z = -3 < 0$) showing that $\tau^{\mathrm{Dz}} = 10^{-6}$ fails to
minimize $\tau \mapsto \|\tau^{-1} z - p\|$ on $[\tau_{\min}, \infty)$ and that no minimum is
attained on $[\tau_{\min}, \infty)$. -/
theorem exists_no_min_inv_smul_of_inner_neg :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 4]
    let τ_min : ℝ := (10 : ℝ)⁻¹ ^ 6
    ⟪p, z⟫_ℝ = -3 ∧
      tauDz p z τ_min = τ_min ∧
      ‖(1 : ℝ)⁻¹ • z - p‖ < ‖(tauDz p z τ_min)⁻¹ • z - p‖ ∧
      ¬ ∃ τ₀ ∈ Set.Ici τ_min,
          IsLeast ((fun τ : ℝ ↦ ‖τ⁻¹ • z - p‖) '' Set.Ici τ_min) ‖τ₀⁻¹ • z - p‖ := by
  intro p z τ_min
  have hpz : ⟪p, z⟫_ℝ = -3 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, z]
  have hzz : ⟪z, z⟫_ℝ = 25 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [z, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have htauDz : tauDz p z τ_min = τ_min := by
    rw [tauDz_def, hzz, hpz]; exact max_eq_right (by norm_num [τ_min])
  have hformula : ∀ τ : ℝ, ‖τ⁻¹ • z - p‖ ^ 2 = 25 * (τ⁻¹) ^ 2 + 6 * τ⁻¹ + 1 := fun τ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, p, z, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hlt1 : ‖(1 : ℝ)⁻¹ • z - p‖ < ‖(tauDz p z τ_min)⁻¹ • z - p‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [htauDz, hformula 1, hformula τ_min]; norm_num [τ_min]
  refine ⟨hpz, htauDz, hlt1, ?_⟩
  rintro ⟨τ₀, hτ₀, hleast⟩
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le (by norm_num [τ_min]) hτ₀
  let τ₁ : ℝ := τ₀ + 1
  have hle := hleast.2 ⟨τ₁, le_trans hτ₀ (by linarith [τ₁]), rfl⟩
  have hsq_le : ‖τ₀⁻¹ • z - p‖ ^ 2 ≤ ‖τ₁⁻¹ • z - p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hinv_lt : τ₁⁻¹ < τ₀⁻¹ := inv_strictAnti₀ hτ₀_pos (by linarith [τ₁])
  have hinv_pos : 0 < τ₁⁻¹ := inv_pos.mpr (by linarith [τ₁])
  rw [hformula τ₀, hformula τ₁] at hsq_le
  nlinarith

private lemma abs_max_le_abs_max_of_same_sign {a b : ℝ}
    (hab : (0 < a ∧ a ≤ b) ∨ (b ≤ a ∧ a < 0)) (t : ℝ) :
    |max a t| ≤ |max b t| := by
  rcases hab with ⟨ha_pos, hab_le⟩ | ⟨hab_le, ha_neg⟩
  · by_cases hta : t ≤ a
    · rw [max_eq_left hta, max_eq_left (hta.trans hab_le), abs_of_pos ha_pos,
        abs_of_pos (ha_pos.trans_le hab_le)]
      exact hab_le
    · push Not at hta
      by_cases htb : t ≤ b
      · rw [max_eq_right hta.le, max_eq_left htb, abs_of_pos (ha_pos.trans hta),
          abs_of_pos (ha_pos.trans_le hab_le)]
        exact htb
      · push Not at htb
        rw [max_eq_right hta.le, max_eq_right htb.le]
  · by_cases htb : t ≤ b
    · rw [max_eq_left (htb.trans hab_le), max_eq_left htb, abs_of_neg ha_neg,
        abs_of_neg (hab_le.trans_lt ha_neg)]
      linarith
    · push Not at htb
      by_cases hta : t ≤ a
      · rw [max_eq_left hta, max_eq_right htb.le, abs_of_neg ha_neg,
          abs_of_neg (hta.trans_lt ha_neg)]
        linarith
      · push Not at hta
        rw [max_eq_right hta.le, max_eq_right htb.le]

private lemma tauDpUnconstrained_tauDzUnconstrained_same_sign {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    (0 < tauDpUnconstrained p z ∧ tauDpUnconstrained p z ≤ tauDzUnconstrained p z) ∨
      (tauDzUnconstrained p z ≤ tauDpUnconstrained p z ∧ tauDpUnconstrained p z < 0) := by
  have hp2 : 0 < ‖p‖ ^ 2 := norm_sq_left_pos hpz
  have hcs := inner_sq_le_norm_sq_mul_norm_sq p z
  rw [tauDpUnconstrained_def, tauDzUnconstrained_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  rcases lt_or_gt_of_ne hpz with hneg | hpos
  · right
    refine ⟨?_, div_neg_of_neg_of_pos hneg hp2⟩
    have hle0 : ‖z‖ ^ 2 / ⟪p, z⟫_ℝ - ⟪p, z⟫_ℝ / ‖p‖ ^ 2 ≤ 0 := by
      rw [div_sub_div _ _ hpz hp2.ne']
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (mul_neg_of_neg_of_pos hneg hp2).le
    linarith
  · left
    exact ⟨div_pos hpos hp2, (div_le_div_iff₀ hp2 hpos).mpr (by nlinarith)⟩

/-- Unconditional magnitude inequality $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Dz}}|$ for all
$p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$. -/
theorem abs_tauDp_le_abs_tauDz {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    |tauDp p z τ_min| ≤ |tauDz p z τ_min| := by
  rw [tauDp_eq_max_unconstrained, tauDz_eq_max_unconstrained]
  exact abs_max_le_abs_max_of_same_sign (tauDpUnconstrained_tauDzUnconstrained_same_sign hpz) τ_min

end OrdinaryLeastSquares

/-! ### 3. Total Least Squares Spectral Analysis, Unit-Sphere Optimality, and Bounds -/

section TotalLeastSquares

variable {n : ℕ}

/-- The $2 \times 2$ total least squares Gram matrix
$U^\top U = \begin{pmatrix} \|p\|^2 & -p^\top z \\ -p^\top z & \|z\|^2 \end{pmatrix}$
associated with $U = [p, -z]$. -/
noncomputable def tlsGramMatrix (p z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![‖p‖ ^ 2, -⟪p, z⟫_ℝ], ![-⟪p, z⟫_ℝ, ‖z‖ ^ 2]]

/-- Definitional expansion of `tlsGramMatrix`. -/
theorem tlsGramMatrix_def (p z : EuclideanSpace ℝ (Fin n)) :
    tlsGramMatrix p z = Matrix.of ![![‖p‖ ^ 2, -⟪p, z⟫_ℝ], ![-⟪p, z⟫_ℝ, ‖z‖ ^ 2]] := rfl

@[simp, grind =]
theorem tlsGramMatrix_zero_zero (p z : EuclideanSpace ℝ (Fin n)) :
    tlsGramMatrix p z 0 0 = ‖p‖ ^ 2 := rfl

@[simp, grind =]
theorem tlsGramMatrix_zero_one (p z : EuclideanSpace ℝ (Fin n)) :
    tlsGramMatrix p z 0 1 = -⟪p, z⟫_ℝ := rfl

@[simp, grind =]
theorem tlsGramMatrix_one_zero (p z : EuclideanSpace ℝ (Fin n)) :
    tlsGramMatrix p z 1 0 = -⟪p, z⟫_ℝ := rfl

@[simp, grind =]
theorem tlsGramMatrix_one_one (p z : EuclideanSpace ℝ (Fin n)) :
    tlsGramMatrix p z 1 1 = ‖z‖ ^ 2 := rfl

/-- Unnormalized eigenvector $v = (p^\top z, \|p\|^2 - \lambda) \in \mathbb{R}^2$ associated with
the minimum eigenvalue $\lambda$ of `tlsGramMatrix`. -/
noncomputable def tlsEigenvector (p z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪p, z⟫_ℝ, ‖p‖ ^ 2 - tlsLambda p z]

/-- Definitional expansion of `tlsEigenvector`. -/
theorem tlsEigenvector_def (p z : EuclideanSpace ℝ (Fin n)) :
    tlsEigenvector p z = WithLp.toLp 2 ![⟪p, z⟫_ℝ, ‖p‖ ^ 2 - tlsLambda p z] := rfl

@[simp, grind =]
theorem tlsEigenvector_ofLp_zero (p z : EuclideanSpace ℝ (Fin n)) :
    (tlsEigenvector p z).ofLp 0 = ⟪p, z⟫_ℝ := rfl

@[simp, grind =]
theorem tlsEigenvector_ofLp_one (p z : EuclideanSpace ℝ (Fin n)) :
    (tlsEigenvector p z).ofLp 1 = ‖p‖ ^ 2 - tlsLambda p z := rfl

/-- Normalized unit eigenvector $\eta = v / \|v\| \in \mathbb{R}^2$ attaining the unit-sphere total
least squares minimum. -/
noncomputable def tlsUnitMinimizer (p z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  ‖tlsEigenvector p z‖⁻¹ • tlsEigenvector p z

/-- Definitional expansion of `tlsUnitMinimizer`. -/
theorem tlsUnitMinimizer_def (p z : EuclideanSpace ℝ (Fin n)) :
    tlsUnitMinimizer p z = ‖tlsEigenvector p z‖⁻¹ • tlsEigenvector p z := rfl

/-- Quadratic form identity $\eta^\top (U^\top U) \eta = \|\eta_0 p - \eta_1 z\|^2$ for
`tlsGramMatrix`. -/
theorem dotProduct_mulVec_tlsGramMatrix (p z : EuclideanSpace ℝ (Fin n)) (η : Fin 2 → ℝ) :
    dotProduct η (tlsGramMatrix p z *ᵥ η) = ‖η 0 • p - η 1 • z‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, tlsGramMatrix_zero_zero,
    tlsGramMatrix_zero_one, tlsGramMatrix_one_zero, tlsGramMatrix_one_one]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Symmetry of the $2 \times 2$ total least squares Gram matrix `tlsGramMatrix`. -/
theorem isSymm_tlsGramMatrix (p z : EuclideanSpace ℝ (Fin n)) :
    (tlsGramMatrix p z).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- Positive semidefiniteness of the $2 \times 2$ total least squares Gram matrix
`tlsGramMatrix`. -/
theorem posSemidef_tlsGramMatrix (p z : EuclideanSpace ℝ (Fin n)) :
    (tlsGramMatrix p z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_tlsGramMatrix p z)) fun η ↦ ?_
  rw [star_trivial, dotProduct_mulVec_tlsGramMatrix]
  exact sq_nonneg _

/-- Nonnegativity $0 \le \lambda$ of `tlsLambda`. -/
theorem tlsLambda_nonneg (p z : EuclideanSpace ℝ (Fin n)) : 0 ≤ tlsLambda p z := by
  rw [tlsLambda_eq_tlsMinVal]
  exact PaperLib.InnerProductSpace.tlsMinVal_nonneg z p

/-- Upper bound $\lambda \le \min(\|p\|^2, \|z\|^2)$ on `tlsLambda`. -/
theorem tlsLambda_le_min_norm_sq (p z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p z ≤ min (‖p‖ ^ 2) (‖z‖ ^ 2) := by
  rw [tlsLambda_eq_tlsMinVal]
  exact PaperLib.InnerProductSpace.tlsMinVal_le_min_norm_sq z p

/-- Strict positivity $0 < \|p\|^2 - \lambda$ whenever $p^\top z \ne 0$. -/
theorem norm_sq_left_sub_tlsLambda_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    0 < ‖p‖ ^ 2 - tlsLambda p z := by
  rw [tlsLambda_eq_tlsMinVal, sub_pos]
  exact PaperLib.InnerProductSpace.tlsMinVal_lt_norm_sq_of_inner_ne_zero
    (by rwa [real_inner_comm])

/-- Strict positivity $0 < \|z\|^2 - \lambda$ whenever $p^\top z \ne 0$. -/
theorem norm_sq_right_sub_tlsLambda_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    0 < ‖z‖ ^ 2 - tlsLambda p z := by
  rw [tlsLambda_comm]; exact norm_sq_left_sub_tlsLambda_pos (by rwa [real_inner_comm])

/-- Characteristic secular product identity
$(\|p\|^2 - \lambda)(\|z\|^2 - \lambda) = (p^\top z)^2$. -/
theorem sub_tlsLambda_mul_sub_tlsLambda (p z : EuclideanSpace ℝ (Fin n)) :
    (‖p‖ ^ 2 - tlsLambda p z) * (‖z‖ ^ 2 - tlsLambda p z) = ⟪p, z⟫_ℝ ^ 2 := by
  rw [tlsLambda_def]
  have hsq : Real.sqrt ((‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2) ^ 2 =
      (‖p‖ ^ 2 - ‖z‖ ^ 2) ^ 2 + 4 * ⟪p, z⟫_ℝ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Characteristic equation $\det(U^\top U - \lambda I) = 0$ for `tlsGramMatrix` and `tlsLambda`. -/
theorem det_tlsGramMatrix_sub_tlsLambda (p z : EuclideanSpace ℝ (Fin n)) :
    Matrix.det (tlsGramMatrix p z - tlsLambda p z • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Fin.isValue,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero, one_ne_zero,
    mul_one, tlsGramMatrix_zero_zero, tlsGramMatrix_zero_one, tlsGramMatrix_one_zero,
    tlsGramMatrix_one_one]
  linarith [sub_tlsLambda_mul_sub_tlsLambda p z]

/-- Homogeneous eigensystem equation $(U^\top U - \lambda I) v = 0$ for `tlsEigenvector`. -/
theorem mulVec_tlsGramMatrix_sub_tlsEigenvector (p z : EuclideanSpace ℝ (Fin n)) :
    (tlsGramMatrix p z - tlsLambda p z • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        (tlsEigenvector p z).ofLp = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, ne_eq,
      zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero,
      tlsGramMatrix_zero_zero, tlsGramMatrix_zero_one, tlsEigenvector_ofLp_zero,
      tlsEigenvector_ofLp_one, Pi.zero_apply]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, mul_zero, sub_zero, Matrix.one_apply_eq, mul_one,
      tlsGramMatrix_one_zero, tlsGramMatrix_one_one, tlsEigenvector_ofLp_zero,
      tlsEigenvector_ofLp_one, Pi.zero_apply]
    linarith [sub_tlsLambda_mul_sub_tlsLambda p z]

/-- Nonvanishing of `tlsEigenvector` whenever $p^\top z \ne 0$. -/
theorem tlsEigenvector_ne_zero {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    tlsEigenvector p z ≠ 0 := fun h0 ↦
  hpz (by simpa only [tlsEigenvector_ofLp_zero, WithLp.ofLp_zero, Pi.zero_apply] using
    congrFun (congrArg WithLp.ofLp h0) 0)

/-- Exact sum-of-squares excess identity for the 2D total least squares form:
whenever $p^\top z \ne 0$, for every $\eta \in \mathbb{R}^2$,
$\|\eta_0 p - \eta_1 z\|^2 - \lambda \|\eta\|^2 =
  ((\|p\|^2 - \lambda)\eta_0 - (p^\top z)\eta_1)^2 / (\|p\|^2 - \lambda)$. -/
theorem norm_smul_sub_sq_sub_tlsLambda_mul_eq {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) (η : EuclideanSpace ℝ (Fin 2)) :
    ‖η.ofLp 0 • p - η.ofLp 1 • z‖ ^ 2 - tlsLambda p z * ‖η‖ ^ 2 =
      ((‖p‖ ^ 2 - tlsLambda p z) * η.ofLp 0 - ⟪p, z⟫_ℝ * η.ofLp 1) ^ 2 /
        (‖p‖ ^ 2 - tlsLambda p z) := by
  have hden : (‖p‖ ^ 2 - tlsLambda p z) ≠ 0 := (norm_sq_left_sub_tlsLambda_pos hpz).ne'
  rw [eq_div_iff hden, ← dotProduct_mulVec_tlsGramMatrix p z η.ofLp,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, tlsGramMatrix_zero_zero,
    tlsGramMatrix_zero_one, tlsGramMatrix_one_zero, tlsGramMatrix_one_one]
  nlinarith [sub_tlsLambda_mul_sub_tlsLambda p z]

/-- Identification of `tlsLambda p z` with the spectral minimum eigenvalue
`(isSymm_tlsGramMatrix p z).minEigenvalue` of `tlsGramMatrix p z`. -/
theorem tlsLambda_eq_minEigenvalue_tlsGramMatrix (p z : EuclideanSpace ℝ (Fin n)) :
    tlsLambda p z = (isSymm_tlsGramMatrix p z).minEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_tlsGramMatrix p z).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    by_cases hpz : ⟪p, z⟫_ℝ = 0
    · rw [dotProduct_mulVec_tlsGramMatrix, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hpz]
      simp only [dotProduct, Fin.sum_univ_two]
      have hmin := tlsLambda_le_min_norm_sq p z
      nlinarith [hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _),
        sq_nonneg (c 0), sq_nonneg (c 1)]
    · have hsos := norm_smul_sub_sq_sub_tlsLambda_mul_eq hpz (WithLp.toLp 2 c)
      have hpos := norm_sq_left_sub_tlsLambda_pos hpz
      have hnn : 0 ≤ (((‖p‖ ^ 2 - tlsLambda p z) * c 0 - ⟪p, z⟫_ℝ * c 1) ^ 2) /
          (‖p‖ ^ 2 - tlsLambda p z) := by positivity
      rw [dotProduct_mulVec_tlsGramMatrix]
      have hnorm : ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = dotProduct c c := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      dsimp only at hsos
      rw [hnorm] at hsos
      linarith
  · by_cases hpz : ⟪p, z⟫_ℝ = 0
    · have hmin_eq : tlsLambda p z = min (‖p‖ ^ 2) (‖z‖ ^ 2) := by
        rw [tlsLambda_def, hpz, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
        rcases le_total (‖p‖ ^ 2) (‖z‖ ^ 2) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hge), min_eq_right hge]; ring
      rw [hmin_eq]
      rcases le_total (‖p‖ ^ 2) (‖z‖ ^ 2) with hle | hge
      · rw [min_eq_left hle]
        have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
        have heig : tlsGramMatrix p z *ᵥ ![1, 0] = (‖p‖ ^ 2) • ![1, 0] := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpz]
        exact ((isSymm_tlsGramMatrix p z).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
      · rw [min_eq_right hge]
        have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num at this
        have heig : tlsGramMatrix p z *ᵥ ![0, 1] = (‖z‖ ^ 2) • ![0, 1] := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpz]
        exact ((isSymm_tlsGramMatrix p z).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
    · have hv : (tlsEigenvector p z).ofLp ≠ 0 := fun h0 ↦
        tlsEigenvector_ne_zero hpz ((WithLp.ofLp_injective 2) h0)
      have hsub := mulVec_tlsGramMatrix_sub_tlsEigenvector p z
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
      exact ((isSymm_tlsGramMatrix p z).eigenvalue_mem_Icc_of_mulVec_eq_smul hv hsub).1

/-- Equivalent secular ratio expression
`tauDuUnconstrained p z = ⟪p, z⟫_ℝ / (‖p‖ ^ 2 - tlsLambda p z)` whenever $p^\top z \ne 0$. -/
theorem tauDuUnconstrained_eq_div_norm_sq_sub {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    tauDuUnconstrained p z = ⟪p, z⟫_ℝ / (‖p‖ ^ 2 - tlsLambda p z) := by
  have hpos := norm_sq_left_sub_tlsLambda_pos hpz
  rw [tauDuUnconstrained_def, div_eq_div_iff hpz hpos.ne']
  linarith [sub_tlsLambda_mul_sub_tlsLambda p z]

/-- Membership of `tlsUnitMinimizer p z` in the Euclidean unit sphere $S^1 \subset \mathbb{R}^2$
whenever $p^\top z \ne 0$. -/
theorem tlsUnitMinimizer_mem_sphere {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    tlsUnitMinimizer p z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnorm_pos : 0 < ‖tlsEigenvector p z‖ := norm_pos_iff.mpr (tlsEigenvector_ne_zero hpz)
  rw [Metric.mem_sphere, dist_zero_right, tlsUnitMinimizer_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']

/-- Value of the total least squares residual norm at `tlsUnitMinimizer`:
whenever $p^\top z \ne 0$, $\|\eta_0^* p - \eta_1^* z\| = \sqrt{\lambda}$. -/
theorem norm_tlsUnitMinimizer_eq_sqrt_tlsLambda {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    ‖(tlsUnitMinimizer p z).ofLp 0 • p - (tlsUnitMinimizer p z).ofLp 1 • z‖ =
      Real.sqrt (tlsLambda p z) := by
  have hmem := tlsUnitMinimizer_mem_sphere hpz
  rw [Metric.mem_sphere, dist_zero_right] at hmem
  have hsos := norm_smul_sub_sq_sub_tlsLambda_mul_eq hpz (tlsUnitMinimizer p z)
  have hnum : (‖p‖ ^ 2 - tlsLambda p z) * (tlsUnitMinimizer p z).ofLp 0 -
      ⟪p, z⟫_ℝ * (tlsUnitMinimizer p z).ofLp 1 = 0 := by
    simp only [tlsUnitMinimizer_def, PiLp.smul_apply, smul_eq_mul, tlsEigenvector_ofLp_zero,
      tlsEigenvector_ofLp_one]; ring
  rw [hmem, one_pow, mul_one, hnum, zero_pow two_ne_zero, zero_div, sub_eq_zero] at hsos
  rw [← hsos, Real.sqrt_sq (norm_nonneg _)]

/-- Unit-sphere total least squares optimality: whenever $p^\top z \ne 0$, $\sqrt{\lambda}$ is the
global minimum of $\eta \mapsto \|\eta_0 p - \eta_1 z\|$ over the unit sphere $|\eta| = 1$ in
$\mathbb{R}^2$, attained at `tlsUnitMinimizer p z`. -/
theorem isLeast_tls_unitSphere {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    IsLeast ((fun η : EuclideanSpace ℝ (Fin 2) ↦ ‖η.ofLp 0 • p - η.ofLp 1 • z‖) ''
      Metric.sphere 0 1) (Real.sqrt (tlsLambda p z)) := by
  refine ⟨⟨tlsUnitMinimizer p z, tlsUnitMinimizer_mem_sphere hpz,
    norm_tlsUnitMinimizer_eq_sqrt_tlsLambda hpz⟩, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hη
  have hsos := norm_smul_sub_sq_sub_tlsLambda_mul_eq hpz η
  have hpos := norm_sq_left_sub_tlsLambda_pos hpz
  have hnn : 0 ≤ (((‖p‖ ^ 2 - tlsLambda p z) * η.ofLp 0 - ⟪p, z⟫_ℝ * η.ofLp 1) ^ 2) /
      (‖p‖ ^ 2 - tlsLambda p z) := by positivity
  rw [hη, one_pow, mul_one] at hsos
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩

/-- Complete characterization of unit-sphere total least squares minimizers and rescaling to
$\tau^{\mathrm{Du}}$: for any $\eta \in S^1 \subset \mathbb{R}^2$ with
$\|\eta_0 p - \eta_1 z\| \le \sqrt{\lambda}$, $\eta = \pm \mathrm{tlsUnitMinimizer}(p, z)$,
$\eta_1 \ne 0$, $\eta_0 / \eta_1 = \mathrm{tauDuUnconstrained}(p, z)$, and safeguarding at
$\tau_{\min}$ yields $\tau^{\mathrm{Du}}$. -/
theorem tls_unitSphere_minimizer_ratio_eq {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) {η : EuclideanSpace ℝ (Fin 2)}
    (hη_sphere : η ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hη_min : ‖η.ofLp 0 • p - η.ofLp 1 • z‖ ≤ Real.sqrt (tlsLambda p z)) :
    (η = tlsUnitMinimizer p z ∨ η = -tlsUnitMinimizer p z) ∧
      η.ofLp 1 ≠ 0 ∧
      η.ofLp 0 / η.ofLp 1 = tauDuUnconstrained p z ∧
      max (η.ofLp 0 / η.ofLp 1) τ_min = tauDu p z τ_min := by
  have hnorm_η : ‖η‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη_sphere
  have hpos_p : 0 < ‖p‖ ^ 2 - tlsLambda p z := norm_sq_left_sub_tlsLambda_pos hpz
  have hsq_le : ‖η.ofLp 0 • p - η.ofLp 1 • z‖ ^ 2 ≤ tlsLambda p z :=
    (pow_le_pow_left₀ (norm_nonneg _) hη_min 2).trans_eq (Real.sq_sqrt (tlsLambda_nonneg p z))
  have hsos := norm_smul_sub_sq_sub_tlsLambda_mul_eq hpz η
  rw [hnorm_η, one_pow, mul_one] at hsos
  have hdiv_le : (((‖p‖ ^ 2 - tlsLambda p z) * η.ofLp 0 - ⟪p, z⟫_ℝ * η.ofLp 1) ^ 2) /
      (‖p‖ ^ 2 - tlsLambda p z) ≤ 0 := by linarith
  have hnum_sq_le : ((‖p‖ ^ 2 - tlsLambda p z) * η.ofLp 0 - ⟪p, z⟫_ℝ * η.ofLp 1) ^ 2 ≤ 0 := by
    simpa only [div_mul_cancel₀ _ hpos_p.ne', zero_mul] using
      mul_le_mul_of_nonneg_right hdiv_le hpos_p.le
  have hrel : (‖p‖ ^ 2 - tlsLambda p z) * η.ofLp 0 = ⟪p, z⟫_ℝ * η.ofLp 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnum_sq_le (sq_nonneg _)))
  have hη1_ne : η.ofLp 1 ≠ 0 := fun hη1 ↦ by
    rw [hη1, mul_zero] at hrel
    have hη0 : η.ofLp 0 = 0 := (mul_eq_zero.mp hrel).resolve_left hpos_p.ne'
    have hnorm_sq : ‖η‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hη0, hη1]; norm_num
    rw [hnorm_η] at hnorm_sq; norm_num at hnorm_sq
  have hratio : η.ofLp 0 / η.ofLp 1 = tauDuUnconstrained p z := by
    rw [tauDuUnconstrained_eq_div_norm_sq_sub hpz, div_eq_div_iff hη1_ne hpos_p.ne']
    linarith [hrel]
  have hpm : η = tlsUnitMinimizer p z ∨ η = -tlsUnitMinimizer p z := by
    let t : ℝ := η.ofLp 1 / (‖p‖ ^ 2 - tlsLambda p z)
    have hη_smul : η = t • tlsEigenvector p z := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, tlsEigenvector_ofLp_zero, t]
        rw [div_mul_eq_mul_div, ← mul_comm ⟪p, z⟫_ℝ, ← hrel, mul_div_cancel_left₀ _ hpos_p.ne']
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, tlsEigenvector_ofLp_one, t]
        exact (div_mul_cancel₀ _ hpos_p.ne').symm
    have hv_pos : 0 < ‖tlsEigenvector p z‖ := norm_pos_iff.mpr (tlsEigenvector_ne_zero hpz)
    have habs_t : |t| = ‖tlsEigenvector p z‖⁻¹ := by
      have hn := congrArg norm hη_smul
      rw [hnorm_η, norm_smul, Real.norm_eq_abs] at hn
      exact eq_inv_of_mul_eq_one_left hn.symm
    rcases abs_eq (inv_nonneg.mpr hv_pos.le) |>.mp habs_t with ht_pos | ht_neg
    · exact Or.inl (by rw [hη_smul, ht_pos, tlsUnitMinimizer_def])
    · exact Or.inr (by rw [hη_smul, ht_neg, neg_smul, tlsUnitMinimizer_def])
  exact ⟨hpm, hη1_ne, hratio, by rw [hratio, tauDu_eq_max_unconstrained]⟩

private lemma tauDpUnconstrained_tauDuUnconstrained_same_sign {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    (0 < tauDpUnconstrained p z ∧ tauDpUnconstrained p z ≤ tauDuUnconstrained p z) ∨
      (tauDuUnconstrained p z ≤ tauDpUnconstrained p z ∧ tauDpUnconstrained p z < 0) := by
  have hp2 : 0 < ‖p‖ ^ 2 := norm_sq_left_pos hpz
  have hp_sub : 0 < ‖p‖ ^ 2 - tlsLambda p z := norm_sq_left_sub_tlsLambda_pos hpz
  have hlam_nn : 0 ≤ tlsLambda p z := tlsLambda_nonneg p z
  rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq, tauDuUnconstrained_eq_div_norm_sq_sub hpz]
  rcases lt_or_gt_of_ne hpz with hneg | hpos
  · exact Or.inr ⟨(div_le_div_iff₀ hp_sub hp2).mpr (by nlinarith), div_neg_of_neg_of_pos hneg hp2⟩
  · exact Or.inl ⟨div_pos hpos hp2, (div_le_div_iff₀ hp2 hp_sub).mpr (by nlinarith)⟩

private lemma tauDuUnconstrained_tauDzUnconstrained_same_sign {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    (0 < tauDuUnconstrained p z ∧ tauDuUnconstrained p z ≤ tauDzUnconstrained p z) ∨
      (tauDzUnconstrained p z ≤ tauDuUnconstrained p z ∧ tauDuUnconstrained p z < 0) := by
  have hz_sub : 0 < ‖z‖ ^ 2 - tlsLambda p z := norm_sq_right_sub_tlsLambda_pos hpz
  have hlam_nn : 0 ≤ tlsLambda p z := tlsLambda_nonneg p z
  rw [tauDuUnconstrained_def, tauDzUnconstrained_def, real_inner_self_eq_norm_sq]
  rcases lt_or_gt_of_ne hpz with hneg | hpos
  · right
    refine ⟨?_, div_neg_of_pos_of_neg hz_sub hneg⟩
    have hle0 : ‖z‖ ^ 2 / ⟪p, z⟫_ℝ - (‖z‖ ^ 2 - tlsLambda p z) / ⟪p, z⟫_ℝ ≤ 0 := by
      rw [← sub_div, sub_sub_cancel]
      exact div_nonpos_of_nonneg_of_nonpos hlam_nn hneg.le
    linarith
  · exact Or.inl ⟨div_pos hz_sub hpos, div_le_div_of_nonneg_right (by linarith) hpos.le⟩

/-- Unconditional lower magnitude bound $|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Du}}|$ for all
$p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$. -/
theorem abs_tauDp_le_abs_tauDu {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    |tauDp p z τ_min| ≤ |tauDu p z τ_min| := by
  rw [tauDp_eq_max_unconstrained, tauDu_eq_max_unconstrained]
  exact abs_max_le_abs_max_of_same_sign (tauDpUnconstrained_tauDuUnconstrained_same_sign hpz) τ_min

/-- Unconditional upper magnitude bound $|\tau^{\mathrm{Du}}| \le |\tau^{\mathrm{Dz}}|$ for all
$p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$. -/
theorem abs_tauDu_le_abs_tauDz {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    |tauDu p z τ_min| ≤ |tauDz p z τ_min| := by
  rw [tauDu_eq_max_unconstrained, tauDz_eq_max_unconstrained]
  exact abs_max_le_abs_max_of_same_sign (tauDuUnconstrained_tauDzUnconstrained_same_sign hpz) τ_min

/-- Complete total least squares magnitude ordering
$|\tau^{\mathrm{Dp}}| \le |\tau^{\mathrm{Du}}| \le |\tau^{\mathrm{Dz}}|$ for all
$p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$. -/
theorem lemma_tls_bounds {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) (τ_min : ℝ) :
    |tauDp p z τ_min| ≤ |tauDu p z τ_min| ∧ |tauDu p z τ_min| ≤ |tauDz p z τ_min| :=
  ⟨abs_tauDp_le_abs_tauDu hpz τ_min, abs_tauDu_le_abs_tauDz hpz τ_min⟩

end TotalLeastSquares

/-! ### 4. Geometric Mean Regression: Sharp Identities, Bounds, and Counterexamples -/

section GeometricMean

variable {n : ℕ}

/-- Well-definedness of the geometric mean radicand: for all $p, z \in \mathbb{R}^n$ with
$p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$,
$0 \le \tau^{\mathrm{Dp}} \tau^{\mathrm{Dz}}$ (even when $p^\top z < 0$ and $\tau_{\min} < 0$). -/
theorem tauDp_mul_tauDz_nonneg {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    0 ≤ tauDp p z τ_min * tauDz p z τ_min := by
  rw [tauDp_eq_max_unconstrained, tauDz_eq_max_unconstrained]
  rcases tauDpUnconstrained_tauDzUnconstrained_same_sign hpz with ⟨ha_pos, hab⟩ | ⟨hab, ha_neg⟩
  · exact mul_nonneg (ha_pos.le.trans (le_max_left _ _))
      ((ha_pos.trans_le hab).le.trans (le_max_left _ _))
  · by_cases ht : 0 ≤ τ_min
    · exact mul_nonneg (ht.trans (le_max_right _ _)) (ht.trans (le_max_right _ _))
    · push Not at ht
      exact (mul_pos_of_neg_of_neg (max_lt ha_neg ht) (max_lt (hab.trans_lt ha_neg) ht)).le

/-- Exact product of the unconstrained ordinary least squares ratios: whenever $p^\top z \ne 0$,
`tauDpUnconstrained p z * tauDzUnconstrained p z = ‖z‖ ^ 2 / ‖p‖ ^ 2`. -/
theorem tauDpUnconstrained_mul_tauDzUnconstrained {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) :
    tauDpUnconstrained p z * tauDzUnconstrained p z = ‖z‖ ^ 2 / ‖p‖ ^ 2 := by
  have hp2 : ‖p‖ ^ 2 ≠ 0 := (norm_sq_left_pos hpz).ne'
  rw [tauDpUnconstrained_def, tauDzUnconstrained_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  field_simp [hpz, hp2]

/-- Safeguarding the geometric mean of the unconstrained ordinary least squares ratios recovers
`tauGM` identically for all $p^\top z \ne 0$ and $\tau_{\min} \in \mathbb{R}$. -/
theorem max_sqrt_tauUnconstrained_mul_eq_tauGM {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : ⟪p, z⟫_ℝ ≠ 0) (τ_min : ℝ) :
    max (Real.sqrt (tauDpUnconstrained p z * tauDzUnconstrained p z)) τ_min =
      tauGM p z τ_min := by
  rw [tauDpUnconstrained_mul_tauDzUnconstrained hpz, ← tauGM_def]

/-- Whenever $p^\top z > 0$, `tauGM p z τ_min ≤ tauGMFromClamped p z τ_min`. -/
theorem tauGM_le_tauGMFromClamped {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    (τ_min : ℝ) :
    tauGM p z τ_min ≤ tauGMFromClamped p z τ_min := by
  have hpos_a : 0 < tauDpUnconstrained p z := by
    rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq]
    exact div_pos hpz (norm_sq_left_pos hpz.ne')
  have hsign := (tauDpUnconstrained_tauDzUnconstrained_same_sign hpz.ne').resolve_right
    fun h ↦ by linarith [h.2]
  rw [← max_sqrt_tauUnconstrained_mul_eq_tauGM hpz.ne', tauGMFromClamped_def]
  refine max_le_max_right τ_min (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul (tauDpUnconstrained_le_tauDp p z τ_min) (tauDzUnconstrained_le_tauDz p z τ_min)
    (hpos_a.trans_le hsign.2).le (hpos_a.le.trans (tauDpUnconstrained_le_tauDp p z τ_min))

/-- Sharp characterization of when `tauGMFromClamped` and `tauGM` coincide under $p^\top z > 0$:
equality holds if and only if $\tau_{\min} \le (p^\top z)/\|p\|^2$ or
$\|z\|^2/(p^\top z) \le \tau_{\min}$. -/
theorem tauGMFromClamped_eq_tauGM_iff {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    (τ_min : ℝ) :
    tauGMFromClamped p z τ_min = tauGM p z τ_min ↔
      τ_min ≤ tauDpUnconstrained p z ∨ tauDzUnconstrained p z ≤ τ_min := by
  have ha_pos_raw : 0 < tauDpUnconstrained p z := by
    rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq]
    exact div_pos hpz (norm_sq_left_pos hpz.ne')
  have hab_raw : tauDpUnconstrained p z ≤ tauDzUnconstrained p z :=
    ((tauDpUnconstrained_tauDzUnconstrained_same_sign hpz.ne').resolve_right
      fun h ↦ by linarith [h.2]).2
  rw [← max_sqrt_tauUnconstrained_mul_eq_tauGM hpz.ne', tauGMFromClamped_def,
    tauDp_eq_max_unconstrained, tauDz_eq_max_unconstrained]
  set a := tauDpUnconstrained p z
  set b := tauDzUnconstrained p z
  have hb_pos : 0 < b := ha_pos_raw.trans_le hab_raw
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    obtain ⟨ha_lt, hb_gt⟩ := hnot
    have hτ_pos : 0 < τ_min := ha_pos_raw.trans ha_lt
    rw [max_eq_right ha_lt.le, max_eq_left hb_gt.le] at heq
    have hsqrt_gt_τ : τ_min < Real.sqrt (τ_min * b) :=
      calc τ_min = Real.sqrt (τ_min ^ 2) := (Real.sqrt_sq hτ_pos.le).symm
        _ < Real.sqrt (τ_min * b) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hsqrt_gt_ab : Real.sqrt (a * b) < Real.sqrt (τ_min * b) :=
      Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right ha_lt hb_pos)
    have hclamped : max (Real.sqrt (τ_min * b)) τ_min = Real.sqrt (τ_min * b) :=
      max_eq_left hsqrt_gt_τ.le
    have hgm_lt : max (Real.sqrt (a * b)) τ_min < Real.sqrt (τ_min * b) :=
      max_lt hsqrt_gt_ab hsqrt_gt_τ
    linarith
  · rintro (h_lo | h_hi)
    · rw [max_eq_left h_lo, max_eq_left (h_lo.trans hab_raw)]
    · have hτ_pos : 0 < τ_min := hb_pos.trans_le h_hi
      rw [max_eq_right (hab_raw.trans h_hi), max_eq_right h_hi, ← sq, Real.sqrt_sq hτ_pos.le,
        max_self]
      have hsqrt_le : Real.sqrt (a * b) ≤ τ_min :=
        Real.sqrt_le_iff.mpr ⟨hτ_pos.le, by nlinarith [hab_raw.trans h_hi]⟩
      exact (max_eq_right hsqrt_le).symm

/-- Concrete witness on $\mathbb{R}^2$ with $p = (49 \cdot 10^6, 0)$, $z = (36, 48)$, and
$\tau_{\min} = 10^{-6}$ ($p^\top z > 0$) where `tauGMFromClamped` equals $(10/7) \cdot 10^{-6}$
while `tauGM` equals $(60/49) \cdot 10^{-6}$. -/
theorem tauGMFromClamped_ne_tauGM_finTwo :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 * 10 ^ 6, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![36, 48]
    let τ_min : ℝ := (10 : ℝ)⁻¹ ^ 6
    0 < ⟪p, z⟫_ℝ ∧
      tauGMFromClamped p z τ_min = (10 / 7) * (10 : ℝ)⁻¹ ^ 6 ∧
      tauGM p z τ_min = (60 / 49) * (10 : ℝ)⁻¹ ^ 6 ∧
      tauGMFromClamped p z τ_min ≠ tauGM p z τ_min := by
  intro p z τ_min
  have hpz : ⟪p, z⟫_ℝ = 1764 * 10 ^ 6 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p, z, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpp : ⟪p, p⟫_ℝ = (49 * 10 ^ 6 : ℝ) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hzz : ⟪z, z⟫_ℝ = 3600 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [z, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hp_norm : ‖p‖ = 49 * 10 ^ 6 := by
    have hsq : ‖p‖ ^ 2 = (49 * 10 ^ 6 : ℝ) ^ 2 := by rwa [← real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg p) (by norm_num)).mp hsq
  have hz_norm : ‖z‖ = 60 := by
    have hsq : ‖z‖ ^ 2 = (60 : ℝ) ^ 2 := by rw [← real_inner_self_eq_norm_sq, hzz]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg z) (by norm_num)).mp hsq
  have htauDp : tauDp p z τ_min = (10 : ℝ)⁻¹ ^ 6 := by
    rw [tauDp_def, hpz, hpp]; norm_num [τ_min]
  have htauDz : tauDz p z τ_min = (100 / 49) * (10 : ℝ)⁻¹ ^ 6 := by
    rw [tauDz_def, hzz, hpz]; norm_num [τ_min]
  have hclamped : tauGMFromClamped p z τ_min = (10 / 7) * (10 : ℝ)⁻¹ ^ 6 := by
    rw [tauGMFromClamped_def, htauDp, htauDz,
      show (10 : ℝ)⁻¹ ^ 6 * ((100 / 49) * (10 : ℝ)⁻¹ ^ 6) =
        ((10 / 7) * (10 : ℝ)⁻¹ ^ 6) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
    norm_num [τ_min]
  have hgm : tauGM p z τ_min = (60 / 49) * (10 : ℝ)⁻¹ ^ 6 := by
    rw [tauGM_eq_max_norm_div, hz_norm, hp_norm]; norm_num [τ_min]
  exact ⟨by linarith [hpz], hclamped, hgm, by rw [hclamped, hgm]; norm_num⟩

private lemma abs_max_le_max_of_abs_le {a c : ℝ} (hac : |a| ≤ c) (t : ℝ) :
    |max a t| ≤ max c t := by
  refine abs_le.mpr ⟨?_, max_le_max_right t ((le_abs_self a).trans hac)⟩
  linarith [neg_le_of_abs_le hac, le_max_left c t, le_max_left a t]

/-- Unconditional lower bound $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}}$ for all
$p, z \in \mathbb{R}^n$ with $p^\top z \ne 0$ and all $\tau_{\min} \in \mathbb{R}$. -/
theorem abs_tauDp_le_tauGM {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0) (τ_min : ℝ) :
    |tauDp p z τ_min| ≤ tauGM p z τ_min := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (left_ne_zero_of_inner_ne_zero hpz)
  rw [tauDp_def, real_inner_self_eq_norm_sq, tauGM_eq_max_norm_div]
  refine abs_max_le_max_of_abs_le ?_ τ_min
  rw [abs_div, abs_of_pos (sq_pos_of_pos hp_pos), div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
  calc |⟪p, z⟫_ℝ| * ‖p‖ ≤ (‖p‖ * ‖z‖) * ‖p‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm p z) hp_pos.le
    _ = ‖z‖ * ‖p‖ ^ 2 := by ring

/-- Complete positive-curvature ordering for geometric mean regression: whenever $p^\top z > 0$,
$0 < \tau^{\mathrm{Dp}} \le \tau^{\mathrm{GM}} \le \tau^{\mathrm{GM}}_{\mathrm{clamped}} \le
\tau^{\mathrm{Dz}}$ (and hence $|\tau^{\mathrm{Dp}}| \le \tau^{\mathrm{GM}} \le
|\tau^{\mathrm{Dz}}|$) for all $\tau_{\min} \in \mathbb{R}$. -/
theorem tauGM_le_abs_tauDz_of_inner_pos {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    (τ_min : ℝ) :
    0 < tauDp p z τ_min ∧
      tauDp p z τ_min ≤ tauGM p z τ_min ∧
      tauGM p z τ_min ≤ tauGMFromClamped p z τ_min ∧
      tauGMFromClamped p z τ_min ≤ tauDz p z τ_min ∧
      tauGM p z τ_min ≤ |tauDz p z τ_min| := by
  have ha_pos : 0 < tauDpUnconstrained p z := by
    rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq]
    exact div_pos hpz (norm_sq_left_pos hpz.ne')
  have hdp_pos : 0 < tauDp p z τ_min := ha_pos.trans_le (tauDpUnconstrained_le_tauDp p z τ_min)
  have hdp_le_gm : tauDp p z τ_min ≤ tauGM p z τ_min :=
    (le_abs_self _).trans (abs_tauDp_le_tauGM hpz.ne' τ_min)
  have hgm_le_clamped : tauGM p z τ_min ≤ tauGMFromClamped p z τ_min :=
    tauGM_le_tauGMFromClamped hpz τ_min
  have hdp_le_dz : tauDp p z τ_min ≤ tauDz p z τ_min := by
    have hab := ((tauDpUnconstrained_tauDzUnconstrained_same_sign hpz.ne').resolve_right
      fun h ↦ by linarith [h.2]).2
    rw [tauDp_eq_max_unconstrained, tauDz_eq_max_unconstrained]
    exact max_le_max_right τ_min hab
  have hdz_pos : 0 < tauDz p z τ_min := hdp_pos.trans_le hdp_le_dz
  have hclamped_le_dz : tauGMFromClamped p z τ_min ≤ tauDz p z τ_min := by
    rw [tauGMFromClamped_def]
    exact max_le (Real.sqrt_le_iff.mpr ⟨hdz_pos.le, by nlinarith⟩) (le_tauDz p z τ_min)
  exact ⟨hdp_pos, hdp_le_gm, hgm_le_clamped, hclamped_le_dz,
    (hgm_le_clamped.trans hclamped_le_dz).trans (le_abs_self _)⟩

/-- Sharp necessary and sufficient condition for the upper bound
$\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}|$ when $p^\top z \ne 0$:
$\tau^{\mathrm{GM}} \le |\tau^{\mathrm{Dz}}| \iff
  p^\top z > 0 \lor \|z\|/\|p\| \le |\tau_{\min}|$. -/
theorem tauGM_le_abs_tauDz_iff {p z : EuclideanSpace ℝ (Fin n)} (hpz : ⟪p, z⟫_ℝ ≠ 0)
    (τ_min : ℝ) :
    tauGM p z τ_min ≤ |tauDz p z τ_min| ↔ 0 < ⟪p, z⟫_ℝ ∨ ‖z‖ / ‖p‖ ≤ |τ_min| := by
  rcases lt_or_gt_of_ne hpz with hneg | hpos
  · have hnot_pos : ¬ 0 < ⟪p, z⟫_ℝ := not_lt.mpr hneg.le
    simp only [hnot_pos, false_or]
    set c := ‖z‖ / ‖p‖
    set b := tauDzUnconstrained p z
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (left_ne_zero_of_inner_ne_zero hpz)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (right_ne_zero_of_inner_ne_zero hpz)
    have hc_pos : 0 < c := div_pos hz_pos hp_pos
    have hb_le_neg_c : b ≤ -c := by
      have hneg_pos : 0 < -⟪p, z⟫_ℝ := neg_pos.mpr hneg
      have hcs : -⟪p, z⟫_ℝ ≤ ‖p‖ * ‖z‖ := by
        simpa only [abs_of_neg hneg] using abs_real_inner_le_norm p z
      have hc_le_neg_b : c ≤ -b := by
        dsimp [c, b]
        rw [tauDzUnconstrained_def, real_inner_self_eq_norm_sq, ← div_neg,
          div_le_div_iff₀ hp_pos hneg_pos]
        nlinarith
      linarith
    have hb_neg : b < 0 := by linarith
    rw [tauGM_eq_max_norm_div, tauDz_eq_max_unconstrained]
    by_cases ht_b : τ_min ≤ b
    · rw [max_eq_left (ht_b.trans (hb_neg.le.trans hc_pos.le)), max_eq_left ht_b,
        abs_of_neg hb_neg, abs_of_neg (ht_b.trans_lt hb_neg)]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · push Not at ht_b
      by_cases ht0 : τ_min < 0
      · rw [max_eq_left (ht0.le.trans hc_pos.le), max_eq_right ht_b.le]
      · push Not at ht0
        rw [max_eq_right (hb_neg.le.trans ht0), abs_of_nonneg ht0, max_le_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩
  · exact ⟨fun _ ↦ Or.inl hpos, fun _ ↦ (tauGM_le_abs_tauDz_of_inner_pos hpos τ_min).2.2.2.2⟩

/-- Concrete witness on $\mathbb{R}^2$ with $p = (1, 0)$ and $z = (-3, 4)$ ($p^\top z = -3 < 0$)
showing that $|\tau^{\mathrm{Dz}}| < \tau^{\mathrm{GM}}$ both at the positive safeguard
$\tau_{\min} = 10^{-6}$ and at the negative safeguard $\tau_{\min} = -4$. -/
theorem tauGM_gt_abs_tauDz_finTwo :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 4]
    ⟪p, z⟫_ℝ = -3 ∧
      |tauDz p z ((10 : ℝ)⁻¹ ^ 6)| < tauGM p z ((10 : ℝ)⁻¹ ^ 6) ∧
      |tauDz p z (-4)| < tauGM p z (-4) := by
  intro p z
  have hpz : ⟪p, z⟫_ℝ = -3 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p, z]
  have hzz : ⟪z, z⟫_ℝ = 25 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [z, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hp_norm : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]
    exact (sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp hsq
  have hz_norm : ‖z‖ = 5 := by
    have hsq : ‖z‖ ^ 2 = (5 : ℝ) ^ 2 := by rw [← real_inner_self_eq_norm_sq, hzz]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg z) (by norm_num)).mp hsq
  have h1 : |tauDz p z ((10 : ℝ)⁻¹ ^ 6)| < tauGM p z ((10 : ℝ)⁻¹ ^ 6) := by
    rw [tauDz_def, hzz, hpz, tauGM_eq_max_norm_div, hz_norm, hp_norm]; norm_num
  have h2 : |tauDz p z (-4)| < tauGM p z (-4) := by
    rw [tauDz_def, hzz, hpz, tauGM_eq_max_norm_div, hz_norm, hp_norm]; norm_num
  exact ⟨hpz, h1, h2⟩

/-- Equinorm coincidence of total least squares and geometric mean scaling: whenever
$p^\top z > 0$ and $\|p\| = \|z\|$, $\tau^{\mathrm{Du}} = \tau^{\mathrm{GM}}$ for every
$\tau_{\min} \in \mathbb{R}$. -/
theorem tauDu_eq_tauGM_of_norm_eq {p z : EuclideanSpace ℝ (Fin n)} (hpz : 0 < ⟪p, z⟫_ℝ)
    (hnorm : ‖p‖ = ‖z‖) (τ_min : ℝ) :
    tauDu p z τ_min = tauGM p z τ_min := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (left_ne_zero_of_inner_ne_zero hpz.ne')
  have hlam : tlsLambda p z = ‖z‖ ^ 2 - ⟪p, z⟫_ℝ := by
    rw [tlsLambda_def, hnorm, sub_self, zero_pow two_ne_zero, zero_add,
      show 4 * ⟪p, z⟫_ℝ ^ 2 = (2 * ⟪p, z⟫_ℝ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  have hdu_unc : tauDuUnconstrained p z = 1 := by
    rw [tauDuUnconstrained_def, hlam, sub_sub_cancel, div_self hpz.ne']
  rw [tauDu_eq_max_unconstrained, hdu_unc, tauGM_eq_max_norm_div, hnorm,
    div_self (hnorm ▸ hp_pos.ne')]

end GeometricMean

end Papers.arxiv_2103_10010
