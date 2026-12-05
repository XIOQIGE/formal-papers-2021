module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "Novel mass-based multigrid
   relaxation schemes for the Stokes equations", arXiv:2111.04922 (arXiv:2111.04922v1),
   https://arxiv.org/abs/2111.04922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04922.Symbols

/-!
# Mass-Based $\sigma$-Uzawa Relaxation Smoothing Analysis

This module formalizes under standard Lean axioms the local Fourier analysis (LFA) smoothing
theory of the mass-based $\sigma$-Uzawa ($Q$-$\sigma$-Uzawa) multigrid relaxation scheme for the
two-dimensional staggered Marker-and-Cell (MAC) Stokes discretization:
* the $3 \times 3$ preconditioner and error-propagation Fourier symbols $\widetilde{M}_U$ and
  $\widetilde{\mathcal{S}}_U = I - \omega_U \widetilde{M}_U^{-1} \widetilde{\mathcal{L}}$,
* the exact generalized matrix-pencil determinant factorization and spectral decomposition into one
  real mass-Laplacian mode $\lambda_* = m_r / \alpha_U$ and two roots $\lambda_{1,2}$ of the
  quadratic $d(\lambda)$,
* the complex-mode modulus $\Upsilon$, unconditional lower bound $\sqrt{1 - 8 / (9\gamma)}$, sharp
  endpoint formula under the negative-slope condition $\omega_U(\omega_U \sigma - \sigma - 1) /
  \alpha_U \le 0$, and explicit positive-parameter counterexample when that condition is omitted,
* the purely complex regime $m_2 > 16/9$ ($\mu_{\mathrm{opt}} > \sqrt{2}/2$) and purely real
  regime $m_2 \le 8/9$ ($\mu_{\mathrm{opt}} \ge \sqrt{2}/2$),
* the global optimal smoothing factor $\mu_{\mathrm{opt},U} = \sqrt{1/3}$ over all allowable
  parameters $\alpha_U, \omega_U, \sigma > 0$, the exact parameter characterization with
  $m_{\mathrm{opt}} = 32/27$, the canonical witness $(\alpha_U, \omega_U, \sigma) = (4/3, 1, 1/2)$,
  and the two-sweep squared smoothing identity $\mu_{\mathrm{opt},U}^2 = 1/3$ comparing
  $Q$-$\sigma$-Uzawa against weighted-Jacobi MAC smoothers.

## Main declarations

* `Papers.arxiv_2111_04922.quzawaPrecondSymbol`,
  `Papers.arxiv_2111_04922.quzawaErrorSymbol`,
  `Papers.arxiv_2111_04922.det_stokesSymbol_sub_smul_quzawaPrecondSymbol`,
  `Papers.arxiv_2111_04922.mem_spectrum_quzawaErrorSymbol_iff`:
  $Q$-$\sigma$-Uzawa preconditioner and error-propagation symbols, pencil determinant factorization,
  and exact spectral characterization.
* `Papers.arxiv_2111_04922.uzawaQuadratic`, `Papers.arxiv_2111_04922.uzawaDiscriminant`,
  `Papers.arxiv_2111_04922.uzawaCritRatio`, `Papers.arxiv_2111_04922.uzawaRootPlus`,
  `Papers.arxiv_2111_04922.uzawaRootMinus`, `Papers.arxiv_2111_04922.uzawaUpsilon`:
  quadratic polynomial $d(\lambda)$, discriminant $\Delta$, critical ratio $m_2$, closed-form roots
  $\lambda_{1,2}$, and complex-mode modulus $\Upsilon$.
* `Papers.arxiv_2111_04922.uzawaComplexModeSmoothingFactor`,
  `Papers.arxiv_2111_04922.sqrt_le_uzawaComplexModeSmoothingFactor`,
  `Papers.arxiv_2111_04922.uzawaComplexModeSmoothingFactor_eq_of_nonpos`,
  `Papers.arxiv_2111_04922.uzawaComplexModeSmoothingFactor_counterexample`:
  complex-mode smoothing factor $\mu^C$, unconditional lower bound, sharp formula under
  nonpositive slope, and positive-parameter counterexample when the slope is positive.
* `Papers.arxiv_2111_04922.sqrt_two_div_two_lt_locSmoothingFactor_quzawa_of_gt`,
  `Papers.arxiv_2111_04922.sqrt_two_div_two_lt_optSmoothingFactor_quzawa_of_gt`:
  strict lower bound $\mu_{\mathrm{opt}} > \sqrt{2}/2$ in the purely complex regime $m_2 > 16/9$.
* `Papers.arxiv_2111_04922.uzawaChiPlus`, `Papers.arxiv_2111_04922.uzawaChiMinus`,
  `Papers.arxiv_2111_04922.uzawaChi1`, `Papers.arxiv_2111_04922.uzawaChi2`,
  `Papers.arxiv_2111_04922.sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le`,
  `Papers.arxiv_2111_04922.optSmoothingFactor_quzawa_le_eight_ninths`:
  real-branch extremal functions $\chi_\pm$, endpoints $\chi_{1,2}$, and optimal bound
  $\sqrt{2}/2$ in the purely real regime $m_2 \le 8/9$.
* `Papers.arxiv_2111_04922.uzawaAllowableParams`,
  `Papers.arxiv_2111_04922.uzawaOptCritRatio`,
  `Papers.arxiv_2111_04922.IsOptimalQUzawaParams`,
  `Papers.arxiv_2111_04922.sqrt_one_third_le_locSmoothingFactor_quzawa`,
  `Papers.arxiv_2111_04922.locSmoothingFactor_quzawaErrorSymbol_eq_sqrt_one_third_iff`,
  `Papers.arxiv_2111_04922.optSmoothingFactor_quzawa_allowable`,
  `Papers.arxiv_2111_04922.isOptimalQUzawaParams_four_thirds_one_half`:
  global optimal smoothing factor $\sqrt{1/3}$, necessary and sufficient optimal-parameter
  conditions, and concrete witness $(\alpha_U, \omega_U, \sigma) = (4/3, 1, 1/2)$.

## Source correspondence

* `MAC_mass.tex`, Subsection 3.3 (`\label{Uzawa-type}`):
  * Preconditioner and error symbols $\widetilde{M}_U$, $\widetilde{\mathcal{S}}_U$, and pencil
    determinant (`\label{eq:sigma-Uzawa-roots}`) -> `quzawaPrecondSymbol`, `quzawaErrorSymbol`,
    `det_stokesSymbol_sub_smul_quzawaPrecondSymbol`, `mem_spectrum_quzawaErrorSymbol_iff`.
  * Quadratic $d(\lambda)$, discriminant $\Delta$, critical ratio $m_2$, Vieta identities, and
    root formulas (`\label{quadratic-function-root-U}`, `\label{U-roots-sum}`,
    `\label{U-roots-times}`, `\label{roots-formulation}`) -> `uzawaQuadratic`,
    `uzawaDiscriminant`, `uzawaCritRatio`, `uzawaRootPlus`, `uzawaRootMinus`,
    `uzawaRootPlus_add_uzawaRootMinus`, `uzawaRootPlus_mul_uzawaRootMinus`,
    `uzawaQuadratic_eq_zero_iff`.
  * Theorem 3.3 (`\label{thm:complex-max-value}`) -> `uzawaUpsilon`,
    `uzawaComplexModeSmoothingFactor`, `sqrt_le_uzawaComplexModeSmoothingFactor`,
    `uzawaComplexModeSmoothingFactor_eq_of_nonpos`,
    `uzawaComplexModeSmoothingFactor_counterexample`.
  * Theorem 3.4 (`\label{m2>2}`) -> `sqrt_two_div_two_lt_locSmoothingFactor_quzawa_of_gt`,
    `sqrt_two_div_two_lt_optSmoothingFactor_quzawa_of_gt`.
  * Real-branch analysis (`\label{compare-R1-R2}`) and Theorem 3.5 (`\label{U-all-complex}`) ->
    `uzawaChiPlus`, `uzawaChiMinus`, `uzawaChi1`, `uzawaChi2`, `max_abs_real_mode_quzawa`,
    `sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le`,
    `optSmoothingFactor_quzawa_le_eight_ninths`.
  * Theorem 3.6 (`\label{inside-optimal}`, `\label{optimal-condion-1}`,
    `\label{optimal-condion-2}`, `\label{parameter-condition-1}`,
    `\label{parameter-condition-2}`, `\label{parameter-condition-3}`) ->
    `uzawaAllowableParams`, `uzawaOptCritRatio`, `IsOptimalQUzawaParams`,
    `sqrt_one_third_le_locSmoothingFactor_quzawa`,
    `isGreatest_highFreqEigModuli_quzawa_of_isOptimal`,
    `locSmoothingFactor_quzawaErrorSymbol_eq_sqrt_one_third_iff`,
    `isLeast_locSmoothingFactor_quzawa_allowable`, `optSmoothingFactor_quzawa_allowable`,
    `isOptimalQUzawaParams_four_thirds_one_half`.
* `MAC_mass.tex`, Subsection 4.2, Table 4
  (`\label{parameters-choosing}`):
  * Two-sweep identity $\mu_{\mathrm{opt}, Q\text{-}\sigma\text{-Uzawa}}^2 = 1/3$ and strict
    improvement over $\sqrt{3/5}$ -> `optSmoothingFactor_quzawa_sq_eq_one_third`,
    `optSmoothingFactor_quzawa_lt_sqrt_three_fifths`.

## Formalization notes

* In `arXiv:2111.04922v1`, Theorem 3.3 (`\label{thm:complex-max-value}`, line 579) writes the
  middle equality $\mu^C = \max_{m_r \in [8/9, \gamma]} \Upsilon(m_r) =
  \sqrt{1 + 8\omega_U(\omega_U\sigma - \sigma - 1)/(9\alpha_U)}$ without repeating in the theorem
  statement the convergence sign condition $\omega_U(\omega_U\sigma - \sigma - 1)/\alpha_U \le 0$
  introduced on proof line 588; when $\omega_U(\omega_U\sigma - \sigma - 1)/\alpha_U > 0$ (for
  example $(\alpha_U, \omega_U, \sigma) = (1, 3, 1)$, formalized in
  `uzawaComplexModeSmoothingFactor_counterexample`), $\Upsilon$ is strictly increasing and attains
  its maximum at $r = \gamma$ rather than $r = 8/9$, while the unconditional inequality
  $\mu^C \ge \sqrt{1 - 8/(9\gamma)}$ (`sqrt_le_uzawaComplexModeSmoothingFactor`) and all downstream
  theorems remain valid.
* In lines 509 and 515 (`\label{eq:sigma-Uzawa-roots}`), the displayed determinant omits the
  mesh-scaling prefactor $1/h^4$ (`det_stokesSymbol_sub_smul_quzawaPrecondSymbol`), which is
  nonzero for every $h \ne 0$ and does not affect the generalized eigenvalues.
-/

public section

namespace Papers.arxiv_2111_04922

/-! ### $Q$-$\sigma$-Uzawa preconditioner and error-propagation symbols -/

/-- $3 \times 3$ Fourier symbol $\widetilde{M}_U(\boldsymbol{\theta})$ of the mass-based
$\sigma$-Uzawa preconditioner on a staggered MAC grid of mesh size $h$. -/
noncomputable def quzawaPrecondSymbol (h αU σ : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨1, _⟩ =>
        ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
    | ⟨2, _⟩, ⟨2, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * (-(σ⁻¹ * h ^ 2 : ℝ) : ℂ)

/-- Unfolding identity for `quzawaPrecondSymbol`. -/
theorem quzawaPrecondSymbol_def (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨1, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ => 0
        | ⟨2, _⟩, ⟨0, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨1, _⟩ =>
            ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ))
        | ⟨2, _⟩, ⟨2, _⟩ => ((1 / h ^ 2 : ℝ) : ℂ) * (-(σ⁻¹ * h ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_zero_zero (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 0 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_zero_one (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 0 1 = 0 := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_zero_two (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 0 2 = 0 := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_one_zero (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 1 0 = 0 := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_one_one (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 1 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * ((αU * scaledInvMassSymbol θ : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_one_two (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 1 2 = 0 := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_two_zero (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 2 0 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.1 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_two_one (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 2 1 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-Complex.I * ((2 * h * Real.sin (θ.2 / 2) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem quzawaPrecondSymbol_two_two (h αU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaPrecondSymbol h αU σ θ 2 2 =
      ((1 / h ^ 2 : ℝ) : ℂ) * (-(σ⁻¹ * h ^ 2 : ℝ) : ℂ) := by rfl

/-- Determinant of the lower-triangular $Q$-$\sigma$-Uzawa preconditioner symbol
$\widetilde{M}_U(\boldsymbol{\theta})$. -/
theorem det_quzawaPrecondSymbol (h αU σ : ℝ) (θ : ℝ × ℝ) :
    (quzawaPrecondSymbol h αU σ θ).det =
      ((1 / h ^ 2 : ℝ) : ℂ) ^ 3 *
        (((αU * scaledInvMassSymbol θ) ^ 2 * (-(σ⁻¹ * h ^ 2)) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]; simp; ring

/-- For $h \ne 0$, $\alpha_U \ne 0$, and $\sigma \ne 0$, the preconditioner symbol
$\widetilde{M}_U(\boldsymbol{\theta})$ is invertible at every frequency $\boldsymbol{\theta}$. -/
theorem isUnit_quzawaPrecondSymbol {h αU σ : ℝ} (hh : h ≠ 0) (hα : αU ≠ 0) (hσ : σ ≠ 0)
    (θ : ℝ × ℝ) : IsUnit (quzawaPrecondSymbol h αU σ θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_quzawaPrecondSymbol, isUnit_iff_ne_zero]
  have hh2 : (1 / h ^ 2 : ℝ) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 hh)
  have hprod : (αU * scaledInvMassSymbol θ) ^ 2 * (-(σ⁻¹ * h ^ 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hα (scaledInvMassSymbol_ne_zero θ)))
      (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hσ) (pow_ne_zero 2 hh)))
  exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hh2))
    (Complex.ofReal_ne_zero.mpr hprod)

/-- Error-propagation matrix symbol $\widetilde{\mathcal{S}}_U(\boldsymbol{\theta}) =
I - \omega_U \widetilde{M}_U(\boldsymbol{\theta})^{-1} \widetilde{\mathcal{L}}(\boldsymbol{\theta})$
of $Q$-$\sigma$-Uzawa relaxation. -/
noncomputable def quzawaErrorSymbol (h αU ωU σ : ℝ) (θ : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - ωU • ((quzawaPrecondSymbol h αU σ θ)⁻¹ * stokesSymbol h θ)

/-- Unfolding identity for `quzawaErrorSymbol`. -/
theorem quzawaErrorSymbol_def (h αU ωU σ : ℝ) (θ : ℝ × ℝ) :
    quzawaErrorSymbol h αU ωU σ θ =
      1 - ωU • ((quzawaPrecondSymbol h αU σ θ)⁻¹ * stokesSymbol h θ) := by rfl

/-- Characteristic quadratic factor $d(\lambda) = \lambda^2 - \frac{(1+\sigma) r}{\alpha_U}\lambda
+ \frac{r \sigma}{\alpha_U}$ governing the two coupled velocity-pressure eigenvalues of
$\widetilde{M}_U^{-1} \widetilde{\mathcal{L}}$. -/
noncomputable def uzawaQuadratic (αU σ r : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 - (((1 + σ) * r / αU : ℝ) : ℂ) * lam + ((r * σ / αU : ℝ) : ℂ)

/-- Unfolding identity for `uzawaQuadratic`. -/
theorem uzawaQuadratic_def (αU σ r : ℝ) (lam : ℂ) :
    uzawaQuadratic αU σ r lam =
      lam ^ 2 - (((1 + σ) * r / αU : ℝ) : ℂ) * lam + ((r * σ / αU : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem uzawaQuadratic_apply (αU σ r : ℝ) (lam : ℂ) :
    uzawaQuadratic αU σ r lam =
      lam ^ 2 - (((1 + σ) * r / αU : ℝ) : ℂ) * lam + ((r * σ / αU : ℝ) : ℂ) := by rfl

/-- Exact generalized matrix-pencil determinant factorization for
$\widetilde{\mathcal{L}}(\boldsymbol{\theta}) - \lambda \widetilde{M}_U(\boldsymbol{\theta})$. -/
theorem det_stokesSymbol_sub_smul_quzawaPrecondSymbol {h αU σ : ℝ} (hh : h ≠ 0) (hα : αU ≠ 0)
    (hσ : σ ≠ 0) (θ : ℝ × ℝ) (lam : ℂ) :
    (stokesSymbol h θ - lam • quzawaPrecondSymbol h αU σ θ).det =
      ((1 / h ^ 4 : ℝ) : ℂ) * (((αU * scaledInvMassSymbol θ) ^ 2 / σ : ℝ) : ℂ) *
        (lam - ((massLaplacianRatio θ / αU : ℝ) : ℂ)) *
        (lam ^ 2 - (((1 + σ) * massLaplacianRatio θ / αU : ℝ) : ℂ) * lam +
          ((massLaplacianRatio θ * σ / αU : ℝ) : ℂ)) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hαC : (αU : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hmsC : (scaledInvMassSymbol θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scaledInvMassSymbol_ne_zero θ)
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    stokesSymbol_zero_zero, stokesSymbol_zero_one, stokesSymbol_zero_two,
    stokesSymbol_one_zero, stokesSymbol_one_one, stokesSymbol_one_two,
    stokesSymbol_two_zero, stokesSymbol_two_one, stokesSymbol_two_two,
    quzawaPrecondSymbol_zero_zero, quzawaPrecondSymbol_zero_one, quzawaPrecondSymbol_zero_two,
    quzawaPrecondSymbol_one_zero, quzawaPrecondSymbol_one_one, quzawaPrecondSymbol_one_two,
    quzawaPrecondSymbol_two_zero, quzawaPrecondSymbol_two_one, quzawaPrecondSymbol_two_two,
    massLaplacianRatio_def, scaledLaplacianSymbol_def]
  set s₁ : ℝ := Real.sin (θ.1 / 2); set s₂ : ℝ := Real.sin (θ.2 / 2)
  set ms : ℝ := scaledInvMassSymbol θ
  push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring

/-- Exact spectral characterization of $\widetilde{\mathcal{S}}_U(\boldsymbol{\theta})$ for
$h \ne 0$, $\alpha_U \ne 0$, and $\sigma \ne 0$: its eigenvalues are
$1 - \omega_U (m_r(\boldsymbol{\theta}) / \alpha_U)$ together with $1 - \omega_U \lambda$ as
$\lambda$ ranges over the complex roots of `uzawaQuadratic αU σ (massLaplacianRatio θ)`. -/
theorem mem_spectrum_quzawaErrorSymbol_iff {h αU ωU σ : ℝ} (hh : h ≠ 0) (hα : αU ≠ 0)
    (hσ : σ ≠ 0) (θ : ℝ × ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ (quzawaErrorSymbol h αU ωU σ θ) ↔
      μ = ((1 - ωU * (massLaplacianRatio θ / αU) : ℝ) : ℂ) ∨
        ∃ lam : ℂ, uzawaQuadratic αU σ (massLaplacianRatio θ) lam = 0 ∧
          μ = 1 - (ωU : ℂ) * lam := by
  have hM := isUnit_quzawaPrecondSymbol hh hα hσ θ
  have hc1 : ((1 / h ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 4 hh))
  have hc2 : (((αU * scaledInvMassSymbol θ) ^ 2 / σ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (div_ne_zero (pow_ne_zero 2 (mul_ne_zero hα (scaledInvMassSymbol_ne_zero θ))) hσ)
  rw [quzawaErrorSymbol_def, mem_spectrum_one_sub_real_smul_iff]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    rw [mem_spectrum_inv_mul_iff_det_eq_zero hM,
      det_stokesSymbol_sub_smul_quzawaPrecondSymbol hh hα hσ θ lam,
      mul_eq_zero, mul_eq_zero, mul_eq_zero] at hlam
    rcases hlam with ((h1 | h2) | hlin) | hquad
    · exact absurd h1 hc1
    · exact absurd h2 hc2
    · left; rw [sub_eq_zero.mp hlin]; push_cast; ring
    · exact Or.inr ⟨lam, hquad, rfl⟩
  · rintro (rfl | ⟨lam, hquad, rfl⟩)
    · refine ⟨((massLaplacianRatio θ / αU : ℝ) : ℂ), ?_, by push_cast; ring⟩
      rw [mem_spectrum_inv_mul_iff_det_eq_zero hM,
        det_stokesSymbol_sub_smul_quzawaPrecondSymbol hh hα hσ θ]; simp
    · refine ⟨lam, ?_, rfl⟩
      rw [mem_spectrum_inv_mul_iff_det_eq_zero hM,
        det_stokesSymbol_sub_smul_quzawaPrecondSymbol hh hα hσ θ, ← uzawaQuadratic_def, hquad,
        mul_zero]

private lemma norm_le_of_monic_quad_eq_zero {b c lam : ℂ}
    (h : lam ^ 2 - b * lam + c = 0) : ‖lam‖ ≤ ‖b‖ + ‖c‖ + 1 := by
  by_cases h1 : ‖lam‖ ≤ 1
  · linarith [norm_nonneg b, norm_nonneg c]
  · push Not at h1
    have hsq : lam ^ 2 = b * lam - c := by linear_combination h
    have hnorm_sq : ‖lam‖ ^ 2 ≤ ‖b‖ * ‖lam‖ + ‖c‖ := by
      calc ‖lam‖ ^ 2 = ‖b * lam - c‖ := by rw [← norm_pow, hsq]
        _ ≤ ‖b‖ * ‖lam‖ + ‖c‖ := by grw [norm_sub_le, norm_mul]
    nlinarith [le_mul_of_one_le_right (norm_nonneg c) h1.le]

/-- For $h \ne 0$, $\alpha_U \ne 0$, and $\sigma \ne 0$, the set of high-frequency eigenvalue
moduli of `quzawaErrorSymbol h αU ωU σ` is bounded above. -/
theorem bddAbove_highFreqEigModuli_quzawaErrorSymbol {h αU σ : ℝ} (hh : h ≠ 0) (hα : αU ≠ 0)
    (hσ : σ ≠ 0) (ωU : ℝ) :
    BddAbove (highFreqEigModuli (quzawaErrorSymbol h αU ωU σ)) := by
  let B : ℝ := 1 + |ωU| *
    ((16 / 9) / |αU| + |1 + σ| * (16 / 9) / |αU| + (16 / 9) * |σ| / |αU| + 1)
  refine ⟨B, fun r hr ↦ ?_⟩
  obtain ⟨θ, hθ, μ, hμ, rfl⟩ := mem_highFreqEigModuli_iff.mp hr
  obtain ⟨hr_lo, hr_hi⟩ := massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ
  have hr_abs : |massLaplacianRatio θ| ≤ 16 / 9 := abs_le.mpr ⟨by linarith, hr_hi⟩
  rw [mem_spectrum_quzawaErrorSymbol_iff hh hα hσ] at hμ
  rcases hμ with rfl | ⟨lam, hquad, rfl⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - ωU * (massLaplacianRatio θ / αU)| ≤ 1 + |ωU| * ((16 / 9) / |αU|) := by
      calc |1 - ωU * (massLaplacianRatio θ / αU)|
          ≤ 1 + |ωU| * (|massLaplacianRatio θ| / |αU|) := by
            simpa [abs_mul, abs_div] using abs_sub (1 : ℝ) (ωU * (massLaplacianRatio θ / αU))
        _ ≤ 1 + |ωU| * ((16 / 9) / |αU|) := by gcongr
    have hp1 : 0 ≤ |1 + σ| * (16 / 9) / |αU| := by positivity
    have hp2 : 0 ≤ (16 / 9) * |σ| / |αU| := by positivity
    dsimp [B]; nlinarith [abs_nonneg ωU]
  · rw [uzawaQuadratic_def] at hquad
    have hlam := norm_le_of_monic_quad_eq_zero hquad
    have hb_le : ‖(((1 + σ) * massLaplacianRatio θ / αU : ℝ) : ℂ)‖ ≤
        |1 + σ| * (16 / 9) / |αU| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_abs (abs_nonneg (1 + σ))) (abs_nonneg αU)
    have hc_le : ‖((massLaplacianRatio θ * σ / αU : ℝ) : ℂ)‖ ≤ (16 / 9) * |σ| / |αU| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr_abs (abs_nonneg σ)) (abs_nonneg αU)
    have hp0 : 0 ≤ (16 / 9 : ℝ) / |αU| := by positivity
    calc ‖1 - (ωU : ℂ) * lam‖ ≤ ‖(1 : ℂ)‖ + ‖(ωU : ℂ) * lam‖ := norm_sub_le _ _
      _ = 1 + |ωU| * ‖lam‖ := by simp [Complex.norm_real]
      _ ≤ B := by dsimp [B]; nlinarith [abs_nonneg ωU]

/-! ### Quadratic roots, critical ratio $m_2$, complex modulus $\Upsilon$, and $\mu^C$ -/

/-- Discriminant $\Delta(\alpha_U, \sigma, r) = \frac{r (1 + \sigma)^2}{\alpha_U^2}
\left(r - \frac{4 \alpha_U \sigma}{(1 + \sigma)^2}\right)$ of `uzawaQuadratic αU σ r`. -/
noncomputable def uzawaDiscriminant (αU σ r : ℝ) : ℝ :=
  r * (1 + σ) ^ 2 / αU ^ 2 * (r - 4 * αU * σ / (1 + σ) ^ 2)

/-- Unfolding identity for `uzawaDiscriminant`. -/
theorem uzawaDiscriminant_def (αU σ r : ℝ) :
    uzawaDiscriminant αU σ r = r * (1 + σ) ^ 2 / αU ^ 2 * (r - 4 * αU * σ / (1 + σ) ^ 2) := by rfl

@[simp, grind =]
theorem uzawaDiscriminant_apply (αU σ r : ℝ) :
    uzawaDiscriminant αU σ r = r * (1 + σ) ^ 2 / αU ^ 2 * (r - 4 * αU * σ / (1 + σ) ^ 2) := by rfl

/-- Critical mass-Laplacian ratio $m_2 = \frac{4 \alpha_U \sigma}{(1 + \sigma)^2}$ separating the
complex-root and real-root regimes of `uzawaQuadratic`. -/
noncomputable def uzawaCritRatio (αU σ : ℝ) : ℝ :=
  4 * αU * σ / (1 + σ) ^ 2

/-- Unfolding identity for `uzawaCritRatio`. -/
theorem uzawaCritRatio_def (αU σ : ℝ) : uzawaCritRatio αU σ = 4 * αU * σ / (1 + σ) ^ 2 := by rfl

@[simp, grind =]
theorem uzawaCritRatio_apply (αU σ : ℝ) : uzawaCritRatio αU σ = 4 * αU * σ / (1 + σ) ^ 2 := by rfl

/-- Relation $\Delta(\alpha_U, \sigma, r) = \frac{r (1 + \sigma)^2}{\alpha_U^2} (r - m_2)$. -/
theorem uzawaDiscriminant_eq_sub_critRatio (αU σ r : ℝ) :
    uzawaDiscriminant αU σ r = r * (1 + σ) ^ 2 / αU ^ 2 * (r - uzawaCritRatio αU σ) := by rfl

/-- Closed-form plus-branch root $\lambda_1$ of `uzawaQuadratic αU σ r`, unifying the real radical
$\sqrt{1 - m_2 / r}$ (for $r \ge m_2$) and pure-imaginary radical $i \sqrt{m_2 / r - 1}$
(for $r \le m_2$). -/
noncomputable def uzawaRootPlus (αU σ r : ℝ) : ℂ :=
  (((1 + σ) * r / (2 * αU) : ℝ) : ℂ) *
    (1 + ((Real.sqrt (1 - uzawaCritRatio αU σ / r) : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (uzawaCritRatio αU σ / r - 1) : ℝ) : ℂ))

/-- Unfolding identity for `uzawaRootPlus`. -/
theorem uzawaRootPlus_def (αU σ r : ℝ) :
    uzawaRootPlus αU σ r =
      (((1 + σ) * r / (2 * αU) : ℝ) : ℂ) *
        (1 + ((Real.sqrt (1 - uzawaCritRatio αU σ / r) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (uzawaCritRatio αU σ / r - 1) : ℝ) : ℂ)) := by rfl

/-- Closed-form minus-branch root $\lambda_2$ of `uzawaQuadratic αU σ r`, unifying the real radical
$-\sqrt{1 - m_2 / r}$ (for $r \ge m_2$) and pure-imaginary radical $-i \sqrt{m_2 / r - 1}$
(for $r \le m_2$). -/
noncomputable def uzawaRootMinus (αU σ r : ℝ) : ℂ :=
  (((1 + σ) * r / (2 * αU) : ℝ) : ℂ) *
    (1 - ((Real.sqrt (1 - uzawaCritRatio αU σ / r) : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt (uzawaCritRatio αU σ / r - 1) : ℝ) : ℂ))

/-- Unfolding identity for `uzawaRootMinus`. -/
theorem uzawaRootMinus_def (αU σ r : ℝ) :
    uzawaRootMinus αU σ r =
      (((1 + σ) * r / (2 * αU) : ℝ) : ℂ) *
        (1 - ((Real.sqrt (1 - uzawaCritRatio αU σ / r) : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (uzawaCritRatio αU σ / r - 1) : ℝ) : ℂ)) := by rfl

private lemma sq_sqrt_add_I_mul_sqrt_neg (x : ℝ) :
    (((Real.sqrt x : ℝ) : ℂ) + Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ)) ^ 2 = (x : ℂ) := by
  rcases le_total 0 x with hx | hx
  · have hneg : -x ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hneg, Complex.ofReal_zero, mul_zero, add_zero,
      ← Complex.ofReal_pow, Real.sq_sqrt hx]
  · have hpos : 0 ≤ -x := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hx, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hpos]; push_cast; ring

/-- Vieta root-sum identity $\lambda_1 + \lambda_2 = \frac{(1 + \sigma) r}{\alpha_U}$. -/
theorem uzawaRootPlus_add_uzawaRootMinus (αU σ r : ℝ) :
    uzawaRootPlus αU σ r + uzawaRootMinus αU σ r = (((1 + σ) * r / αU : ℝ) : ℂ) := by
  rw [uzawaRootPlus_def, uzawaRootMinus_def]; push_cast; ring

/-- Vieta root-product identity $\lambda_1 \lambda_2 = \frac{r \sigma}{\alpha_U}$ for
$\alpha_U \ne 0$, $1 + \sigma \ne 0$, and $r > 0$. -/
theorem uzawaRootPlus_mul_uzawaRootMinus {αU σ r : ℝ} (hα : αU ≠ 0) (h1σ : 1 + σ ≠ 0)
    (hr : 0 < r) :
    uzawaRootPlus αU σ r * uzawaRootMinus αU σ r = ((r * σ / αU : ℝ) : ℂ) := by
  set x : ℝ := 1 - uzawaCritRatio αU σ / r
  have hneg : uzawaCritRatio αU σ / r - 1 = -x := by dsimp [x]; ring
  have hmul : uzawaRootPlus αU σ r * uzawaRootMinus αU σ r =
      (((1 + σ) * r / (2 * αU) : ℝ) : ℂ) ^ 2 *
        (1 - (((Real.sqrt x : ℝ) : ℂ) + Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ)) ^ 2) := by
    rw [uzawaRootPlus_def, uzawaRootMinus_def, hneg]; ring
  rw [hmul, sq_sqrt_add_I_mul_sqrt_neg]; dsimp [x]; rw [uzawaCritRatio_def]
  have hαC : (αU : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have h1σC : (1 + (σ : ℂ)) ≠ 0 := by exact_mod_cast h1σ
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast; field_simp; ring

/-- Exact linear factorization of `uzawaQuadratic αU σ r` into `(lam - λ₁)(lam - λ₂)` for
$\alpha_U \ne 0$, $1 + \sigma \ne 0$, and $r > 0$. -/
theorem uzawaQuadratic_eq_mul_roots {αU σ r : ℝ} (hα : αU ≠ 0) (h1σ : 1 + σ ≠ 0) (hr : 0 < r)
    (lam : ℂ) :
    uzawaQuadratic αU σ r lam =
      (lam - uzawaRootPlus αU σ r) * (lam - uzawaRootMinus αU σ r) := by
  rw [uzawaQuadratic_def, ← uzawaRootPlus_add_uzawaRootMinus αU σ r,
    ← uzawaRootPlus_mul_uzawaRootMinus hα h1σ hr]; ring

/-- Root characterization for `uzawaQuadratic αU σ r` when $\alpha_U \ne 0$, $1 + \sigma \ne 0$,
and $r > 0$. -/
theorem uzawaQuadratic_eq_zero_iff {αU σ r : ℝ} (hα : αU ≠ 0) (h1σ : 1 + σ ≠ 0) (hr : 0 < r)
    {lam : ℂ} :
    uzawaQuadratic αU σ r lam = 0 ↔
      lam = uzawaRootPlus αU σ r ∨ lam = uzawaRootMinus αU σ r := by
  rw [uzawaQuadratic_eq_mul_roots hα h1σ hr lam, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Real-branch formula for `uzawaRootPlus` when $m_2 \le r$ and $r > 0$. -/
theorem uzawaRootPlus_of_critRatio_le {αU σ r : ℝ} (hr : 0 < r)
    (hm2 : uzawaCritRatio αU σ ≤ r) :
    uzawaRootPlus αU σ r =
      (((1 + σ) * r / (2 * αU) * (1 + Real.sqrt (1 - uzawaCritRatio αU σ / r)) : ℝ) : ℂ) := by
  have hnonpos : uzawaCritRatio αU σ / r - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hr).mpr hm2)
  rw [uzawaRootPlus_def, Real.sqrt_eq_zero_of_nonpos hnonpos]
  push_cast; ring

/-- Real-branch formula for `uzawaRootMinus` when $m_2 \le r$ and $r > 0$. -/
theorem uzawaRootMinus_of_critRatio_le {αU σ r : ℝ} (hr : 0 < r)
    (hm2 : uzawaCritRatio αU σ ≤ r) :
    uzawaRootMinus αU σ r =
      (((1 + σ) * r / (2 * αU) * (1 - Real.sqrt (1 - uzawaCritRatio αU σ / r)) : ℝ) : ℂ) := by
  have hnonpos : uzawaCritRatio αU σ / r - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hr).mpr hm2)
  rw [uzawaRootMinus_def, Real.sqrt_eq_zero_of_nonpos hnonpos]
  push_cast; ring

/-- Complex-conjugate symmetry $\overline{\lambda_1} = \lambda_2$ in the complex-root regime
$0 < r \le m_2$. -/
theorem star_uzawaRootPlus_of_le_critRatio {αU σ r : ℝ} (hr : 0 < r)
    (hm2 : r ≤ uzawaCritRatio αU σ) :
    star (uzawaRootPlus αU σ r) = uzawaRootMinus αU σ r := by
  have hnonpos : 1 - uzawaCritRatio αU σ / r ≤ 0 := sub_nonpos.mpr ((one_le_div hr).mpr hm2)
  rw [uzawaRootPlus_def, uzawaRootMinus_def, Real.sqrt_eq_zero_of_nonpos hnonpos]
  simp only [star_mul', star_add, star_one, star_zero, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_zero]; ring

/-- Complex-mode modulus function
$\Upsilon(\alpha_U, \omega_U, \sigma, r) = \sqrt{1 + \frac{\omega_U}{\alpha_U}
(\omega_U \sigma - \sigma - 1) r}$. -/
noncomputable def uzawaUpsilon (αU ωU σ r : ℝ) : ℝ :=
  Real.sqrt (1 + ωU / αU * (ωU * σ - σ - 1) * r)

/-- Unfolding identity for `uzawaUpsilon`. -/
theorem uzawaUpsilon_def (αU ωU σ r : ℝ) :
    uzawaUpsilon αU ωU σ r = Real.sqrt (1 + ωU / αU * (ωU * σ - σ - 1) * r) := by rfl

@[simp, grind =]
theorem uzawaUpsilon_apply (αU ωU σ r : ℝ) :
    uzawaUpsilon αU ωU σ r = Real.sqrt (1 + ωU / αU * (ωU * σ - σ - 1) * r) := by rfl

/-- Nonnegativity of the radicand $1 + \frac{\omega_U}{\alpha_U}(\omega_U \sigma - \sigma - 1) r$
throughout the complex-root regime $0 < r \le m_2$ when $\alpha_U \ne 0$ and $1 + \sigma \ne 0$. -/
theorem uzawaUpsilon_radicand_nonneg {αU ωU σ r : ℝ} (hα : αU ≠ 0) (h1σ : 1 + σ ≠ 0)
    (hr : 0 < r) (hm2 : r ≤ uzawaCritRatio αU σ) :
    0 ≤ 1 + ωU / αU * (ωU * σ - σ - 1) * r := by
  set s : ℝ := ωU / αU * (ωU * σ - σ - 1)
  rcases le_total 0 s with hs | hs
  · linarith [mul_nonneg hs hr.le]
  · have hsr : s * uzawaCritRatio αU σ ≤ s * r := mul_le_mul_of_nonpos_left hm2 hs
    have hsq : 1 + s * uzawaCritRatio αU σ = (1 - 2 * ωU * σ / (1 + σ)) ^ 2 := by
      dsimp [s]; rw [uzawaCritRatio_def]; field_simp; ring
    linarith [hsq ▸ sq_nonneg (1 - 2 * ωU * σ / (1 + σ))]

/-- In the complex-root regime $0 < r \le m_2$ (with $\alpha_U \ne 0$ and $1 + \sigma \ne 0$),
the error-propagation eigenvalue $1 - \omega_U \lambda_1$ has modulus $\Upsilon$. -/
theorem norm_one_sub_mul_uzawaRootPlus_of_le_critRatio {αU ωU σ r : ℝ} (hα : αU ≠ 0)
    (h1σ : 1 + σ ≠ 0) (hr : 0 < r) (hm2 : r ≤ uzawaCritRatio αU σ) :
    ‖1 - (ωU : ℂ) * uzawaRootPlus αU σ r‖ = uzawaUpsilon αU ωU σ r := by
  have hconj : star (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) =
      1 - (ωU : ℂ) * uzawaRootMinus αU σ r := by
    rw [← star_uzawaRootPlus_of_le_critRatio hr hm2]; simp
  have hprod :
      (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) * (1 - (ωU : ℂ) * uzawaRootMinus αU σ r) =
        ((1 + ωU / αU * (ωU * σ - σ - 1) * r : ℝ) : ℂ) := by
    calc (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) * (1 - (ωU : ℂ) * uzawaRootMinus αU σ r)
        = 1 - (ωU : ℂ) * (uzawaRootPlus αU σ r + uzawaRootMinus αU σ r) +
            (ωU : ℂ) ^ 2 * (uzawaRootPlus αU σ r * uzawaRootMinus αU σ r) := by ring
      _ = 1 - (ωU : ℂ) * (((1 + σ) * r / αU : ℝ) : ℂ) +
            (ωU : ℂ) ^ 2 * ((r * σ / αU : ℝ) : ℂ) := by
          rw [uzawaRootPlus_add_uzawaRootMinus, uzawaRootPlus_mul_uzawaRootMinus hα h1σ hr]
      _ = ((1 + ωU / αU * (ωU * σ - σ - 1) * r : ℝ) : ℂ) := by
          have hαC : (αU : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
          push_cast; field_simp; ring
  have hmul_conj : ((‖1 - (ωU : ℂ) * uzawaRootPlus αU σ r‖ ^ 2 : ℝ) : ℂ) =
      (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) * star (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.mul_conj]
  rw [hconj, hprod] at hmul_conj
  rw [uzawaUpsilon_def, ← Complex.ofReal_injective hmul_conj, Real.sqrt_sq (norm_nonneg _)]

/-- In the complex-root regime $0 < r \le m_2$ (with $\alpha_U \ne 0$ and $1 + \sigma \ne 0$),
the error-propagation eigenvalue $1 - \omega_U \lambda_2$ also has modulus $\Upsilon$. -/
theorem norm_one_sub_mul_uzawaRootMinus_of_le_critRatio {αU ωU σ r : ℝ} (hα : αU ≠ 0)
    (h1σ : 1 + σ ≠ 0) (hr : 0 < r) (hm2 : r ≤ uzawaCritRatio αU σ) :
    ‖1 - (ωU : ℂ) * uzawaRootMinus αU σ r‖ = uzawaUpsilon αU ωU σ r := by
  have hconj : 1 - (ωU : ℂ) * uzawaRootMinus αU σ r =
      star (1 - (ωU : ℂ) * uzawaRootPlus αU σ r) := by
    rw [← star_uzawaRootPlus_of_le_critRatio hr hm2]; simp
  rw [hconj, norm_star, norm_one_sub_mul_uzawaRootPlus_of_le_critRatio hα h1σ hr hm2]

/-- Complex-mode smoothing factor
$\mu^C(\alpha_U, \omega_U, \sigma) = \sup \{\Upsilon(r) : \boldsymbol{\theta} \in T^{\mathrm{high}},
\, m_r(\boldsymbol{\theta}) = r \le \min(m_2, 16/9)\}$. -/
noncomputable def uzawaComplexModeSmoothingFactor (αU ωU σ : ℝ) : ℝ :=
  sSup ((uzawaUpsilon αU ωU σ) ''
    {r | ∃ θ ∈ highFreqSet, massLaplacianRatio θ = r ∧
      r ≤ min (uzawaCritRatio αU σ) (16 / 9)})

/-- Unfolding identity for `uzawaComplexModeSmoothingFactor`. -/
theorem uzawaComplexModeSmoothingFactor_def (αU ωU σ : ℝ) :
    uzawaComplexModeSmoothingFactor αU ωU σ =
      sSup ((uzawaUpsilon αU ωU σ) ''
        {r | ∃ θ ∈ highFreqSet, massLaplacianRatio θ = r ∧
          r ≤ min (uzawaCritRatio αU σ) (16 / 9)}) := by rfl

/-- The high-frequency complex-mode ratio set equals the closed interval
$[8/9, \min(m_2, 16/9)]$. -/
theorem uzawaComplexRatioSet_eq_Icc (αU σ : ℝ) :
    {r | ∃ θ ∈ highFreqSet, massLaplacianRatio θ = r ∧
      r ≤ min (uzawaCritRatio αU σ) (16 / 9)} =
      Set.Icc (8 / 9) (min (uzawaCritRatio αU σ) (16 / 9)) := by
  ext r
  have hmem : (∃ θ ∈ highFreqSet, massLaplacianRatio θ = r) ↔ r ∈ Set.Icc (8 / 9) (16 / 9) := by
    rw [← image_massLaplacianRatio_highFreqSet]; rfl
  refine ⟨fun ⟨θ, hθ, hmr, hle⟩ ↦ ⟨hmr ▸ (massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ).1, hle⟩,
    fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨θ, hθ, rfl⟩ := hmem.mpr ⟨hlo, hhi.trans (min_le_right _ _)⟩
  exact ⟨θ, hθ, rfl, hhi⟩

private lemma isGreatest_image_uzawaUpsilon_Icc {a b : ℝ} (hab : a ≤ b) (αU ωU σ : ℝ) :
    IsGreatest ((uzawaUpsilon αU ωU σ) '' Set.Icc a b)
      (max (uzawaUpsilon αU ωU σ a) (uzawaUpsilon αU ωU σ b)) := by
  set s : ℝ := ωU / αU * (ωU * σ - σ - 1)
  constructor
  · rcases le_total (uzawaUpsilon αU ωU σ a) (uzawaUpsilon αU ωU σ b) with hle | hle
    · rw [max_eq_right hle]; exact ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    · rw [max_eq_left hle]; exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  · rintro _ ⟨r, ⟨hra, hrb⟩, rfl⟩
    rcases le_total 0 s with hs | hs
    · exact (Real.sqrt_le_sqrt (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.sqrt_le_sqrt (by nlinarith)).trans (le_max_left _ _)

/-- Closed-form endpoint formula for `uzawaComplexModeSmoothingFactor` whenever $8/9 \le m_2$. -/
theorem uzawaComplexModeSmoothingFactor_eq_max {αU ωU σ : ℝ}
    (hm2 : 8 / 9 ≤ uzawaCritRatio αU σ) :
    uzawaComplexModeSmoothingFactor αU ωU σ =
      max (uzawaUpsilon αU ωU σ (8 / 9))
        (uzawaUpsilon αU ωU σ (min (uzawaCritRatio αU σ) (16 / 9))) := by
  rw [uzawaComplexModeSmoothingFactor_def, uzawaComplexRatioSet_eq_Icc αU σ]
  exact (isGreatest_image_uzawaUpsilon_Icc (le_min hm2 (by norm_num)) αU ωU σ).csSup_eq

/-- Unconditional lower bound $\mu^C \ge \sqrt{1 - \frac{8}{9\gamma}}$ with
$\gamma = \min(m_2, 16/9)$ for all $\alpha_U \ne 0$, $1 + \sigma \ne 0$, and $\omega_U \in
\mathbb{R}$ satisfying $8/9 \le m_2$. -/
theorem sqrt_le_uzawaComplexModeSmoothingFactor {αU ωU σ : ℝ} (hα : αU ≠ 0) (h1σ : 1 + σ ≠ 0)
    (hm2 : 8 / 9 ≤ uzawaCritRatio αU σ) :
    Real.sqrt (1 - 8 / (9 * min (uzawaCritRatio αU σ) (16 / 9))) ≤
      uzawaComplexModeSmoothingFactor αU ωU σ := by
  set γ : ℝ := min (uzawaCritRatio αU σ) (16 / 9)
  have hγ_lo : 8 / 9 ≤ γ := le_min hm2 (by norm_num)
  have hγ_pos : 0 < γ := by linarith
  have hrad_γ := uzawaUpsilon_radicand_nonneg (ωU := ωU) hα h1σ hγ_pos (min_le_left _ _)
  have hs_ge : -(1 / γ) ≤ ωU / αU * (ωU * σ - σ - 1) := by
    rw [neg_le_iff_add_nonneg]
    have hmul : (1 / γ + ωU / αU * (ωU * σ - σ - 1)) * γ =
        1 + ωU / αU * (ωU * σ - σ - 1) * γ := by field_simp
    nlinarith
  have hle_ups : Real.sqrt (1 - 8 / (9 * γ)) ≤ uzawaUpsilon αU ωU σ (8 / 9) := by
    rw [uzawaUpsilon_def]
    refine Real.sqrt_le_sqrt ?_
    have hrew : 1 - 8 / (9 * γ) = 1 + -(1 / γ) * (8 / 9) := by ring
    rw [hrew]; nlinarith
  rw [uzawaComplexModeSmoothingFactor_eq_max hm2]
  exact hle_ups.trans (le_max_left _ _)

/-- Under the nonpositive-slope condition $\omega_U (\omega_U \sigma - \sigma - 1) / \alpha_U \le 0$
and $8/9 \le m_2$ (with $\alpha_U \ne 0$, $1 + \sigma \ne 0$), the complex-mode smoothing factor
equals $\sqrt{1 + \frac{8 \omega_U (\omega_U \sigma - \sigma - 1)}{9 \alpha_U}}$, and attains the
lower bound $\sqrt{1 - \frac{8}{9\gamma}}$ if and only if
$\frac{\omega_U}{\alpha_U} (\omega_U \sigma - \sigma - 1) = -\frac{1}{\gamma}$. -/
theorem uzawaComplexModeSmoothingFactor_eq_of_nonpos {αU ωU σ : ℝ} (hα : αU ≠ 0)
    (h1σ : 1 + σ ≠ 0) (hm2 : 8 / 9 ≤ uzawaCritRatio αU σ)
    (hConv : ωU * (ωU * σ - σ - 1) / αU ≤ 0) :
    uzawaComplexModeSmoothingFactor αU ωU σ =
        Real.sqrt (1 + 8 * ωU * (ωU * σ - σ - 1) / (9 * αU)) ∧
      (uzawaComplexModeSmoothingFactor αU ωU σ =
          Real.sqrt (1 - 8 / (9 * min (uzawaCritRatio αU σ) (16 / 9))) ↔
        ωU / αU * (ωU * σ - σ - 1) = -(1 / min (uzawaCritRatio αU σ) (16 / 9))) := by
  set γ : ℝ := min (uzawaCritRatio αU σ) (16 / 9)
  have hγ_lo : 8 / 9 ≤ γ := le_min hm2 (by norm_num)
  have hγ_pos : 0 < γ := by linarith
  have hs_nonpos : ωU / αU * (ωU * σ - σ - 1) ≤ 0 := by
    convert hConv using 1; ring
  have hmax_left : uzawaUpsilon αU ωU σ γ ≤ uzawaUpsilon αU ωU σ (8 / 9) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have heq : uzawaComplexModeSmoothingFactor αU ωU σ =
      Real.sqrt (1 + 8 * ωU * (ωU * σ - σ - 1) / (9 * αU)) := by
    rw [uzawaComplexModeSmoothingFactor_eq_max hm2, max_eq_left hmax_left, uzawaUpsilon_def]
    congr 1; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hrad_rhs : 0 ≤ 1 - 8 / (9 * γ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hrad_lhs : 0 ≤ 1 + 8 * ωU * (ωU * σ - σ - 1) / (9 * αU) := by
    convert uzawaUpsilon_radicand_nonneg (ωU := ωU) hα h1σ (by norm_num : (0 : ℝ) < 8 / 9) hm2
      using 1
    ring
  rw [Real.sqrt_inj hrad_lhs hrad_rhs]
  refine ⟨fun hlin ↦ ?_, fun hs_val ↦ ?_⟩
  · have hrel : 8 / 9 * (ωU / αU * (ωU * σ - σ - 1) + 1 / γ) = 0 := by
      convert sub_eq_zero.mpr hlin using 1; ring
    nlinarith
  · have h1 : 8 * ωU * (ωU * σ - σ - 1) / (9 * αU) = 8 / 9 * (ωU / αU * (ωU * σ - σ - 1)) := by
      ring
    rw [h1, hs_val]; ring

/-- Positive-parameter counterexample $(\alpha_U, \omega_U, \sigma) = (1, 3, 1)$ showing that when
$\omega_U (\omega_U \sigma - \sigma - 1) / \alpha_U > 0$, `uzawaComplexModeSmoothingFactor` equals
$2$ (attained at $r = \gamma = 1$) rather than $\sqrt{1 + 8 \omega_U (\omega_U \sigma - \sigma - 1)
/ (9 \alpha_U)} = \sqrt{11/3}$. -/
theorem uzawaComplexModeSmoothingFactor_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 1 ∧
      8 / 9 ≤ uzawaCritRatio 1 1 ∧
      uzawaComplexModeSmoothingFactor 1 3 1 = 2 ∧
      uzawaComplexModeSmoothingFactor 1 3 1 ≠
        Real.sqrt (1 + 8 * 3 * (3 * 1 - 1 - 1) / (9 * 1)) := by
  have hm2_eq : uzawaCritRatio 1 1 = 1 := by rw [uzawaCritRatio_def]; norm_num
  have hm2 : 8 / 9 ≤ uzawaCritRatio 1 1 := by linarith
  have hval : uzawaComplexModeSmoothingFactor 1 3 1 = 2 := by
    rw [uzawaComplexModeSmoothingFactor_eq_max hm2, hm2_eq,
      min_eq_left (by norm_num : (1 : ℝ) ≤ 16 / 9), uzawaUpsilon_def, uzawaUpsilon_def,
      max_eq_right (Real.sqrt_le_sqrt (by norm_num))]
    have h4 : (1 + (3 : ℝ) / 1 * (3 * 1 - 1 - 1) * 1) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, hm2, hval, ?_⟩
  rw [hval]
  intro hcontra
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hcontra
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Purely complex regime $m_2 > 16/9$ and real-branch regime $m_2 \le 8/9$ -/

private lemma abs_one_sub_mass_le_locSmoothingFactor {h αU ωU σ : ℝ} (hh : h ≠ 0) (hα : αU ≠ 0)
    (hσ : σ ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    |1 - ωU * (massLaplacianRatio θ / αU)| ≤
      locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hle := le_locSmoothingFactor_of_mem_spectrum
    (bddAbove_highFreqEigModuli_quzawaErrorSymbol hh hα hσ ωU) hθ
    ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ θ).mpr (Or.inl rfl))
  rwa [Complex.norm_real, Real.norm_eq_abs] at hle

private lemma norm_one_sub_uzawaRootPlus_le_locSmoothingFactor {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    ‖1 - (ωU : ℂ) * uzawaRootPlus αU σ (massLaplacianRatio θ)‖ ≤
      locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hr_pos : 0 < massLaplacianRatio θ := by
    linarith [(massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ).1]
  exact le_locSmoothingFactor_of_mem_spectrum
    (bddAbove_highFreqEigModuli_quzawaErrorSymbol hh hα hσ ωU) hθ
    ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ θ).mpr
      (Or.inr ⟨_, (uzawaQuadratic_eq_zero_iff hα h1σ hr_pos).mpr (Or.inl rfl), rfl⟩))

private lemma norm_one_sub_uzawaRootMinus_le_locSmoothingFactor {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) {θ : ℝ × ℝ} (hθ : θ ∈ highFreqSet) :
    ‖1 - (ωU : ℂ) * uzawaRootMinus αU σ (massLaplacianRatio θ)‖ ≤
      locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hr_pos : 0 < massLaplacianRatio θ := by
    linarith [(massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ).1]
  exact le_locSmoothingFactor_of_mem_spectrum
    (bddAbove_highFreqEigModuli_quzawaErrorSymbol hh hα hσ ωU) hθ
    ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ θ).mpr
      (Or.inr ⟨_, (uzawaQuadratic_eq_zero_iff hα h1σ hr_pos).mpr (Or.inr rfl), rfl⟩))

private lemma uzawaUpsilon_eight_ninths_le_locSmoothingFactor {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : 8 / 9 ≤ uzawaCritRatio αU σ) :
    uzawaUpsilon αU ωU σ (8 / 9) ≤ locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hle := norm_one_sub_uzawaRootPlus_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ
    pi_pi_mem_highFreqSet
  rwa [massLaplacianRatio_pi_pi,
    norm_one_sub_mul_uzawaRootPlus_of_le_critRatio hα h1σ (by norm_num) hm2] at hle

private lemma sqrt_two_div_two_eq : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

private lemma sqrt_one_third_pos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_one_third_lt_one : Real.sqrt (1 / 3) < 1 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
  rw [h1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_one_sub_le_locSmoothingFactor_of_gt {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : 16 / 9 < uzawaCritRatio αU σ) :
    Real.sqrt (1 - 8 / (9 * uzawaCritRatio αU σ)) ≤
      locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  set m₂ : ℝ := uzawaCritRatio αU σ
  have hm2_pos : 0 < m₂ := by linarith
  have hrad_m2 := uzawaUpsilon_radicand_nonneg (ωU := ωU) hα h1σ hm2_pos le_rfl
  have hs_ge : -(1 / m₂) ≤ ωU / αU * (ωU * σ - σ - 1) := by
    rw [neg_le_iff_add_nonneg]
    have hmul : (1 / m₂ + ωU / αU * (ωU * σ - σ - 1)) * m₂ =
        1 + ωU / αU * (ωU * σ - σ - 1) * m₂ := by field_simp
    nlinarith
  have hle_ups : Real.sqrt (1 - 8 / (9 * m₂)) ≤ uzawaUpsilon αU ωU σ (8 / 9) := by
    rw [uzawaUpsilon_def]; refine Real.sqrt_le_sqrt ?_
    have hrew : 1 - 8 / (9 * m₂) = 1 + -(1 / m₂) * (8 / 9) := by ring
    rw [hrew]; nlinarith
  exact hle_ups.trans (uzawaUpsilon_eight_ninths_le_locSmoothingFactor hh hα hσ h1σ (by linarith))

private lemma sqrt_two_div_two_lt_sqrt_one_sub {m₂ : ℝ} (hm2 : 16 / 9 < m₂) :
    Real.sqrt 2 / 2 < Real.sqrt (1 - 8 / (9 * m₂)) := by
  have hm2_pos : 0 < m₂ := by linarith
  have hdiv : 8 / (9 * m₂) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [sqrt_two_div_two_eq]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- In the purely complex regime $m_2 > 16/9$ (with $h \ne 0$, $\alpha_U \ne 0$, $\sigma \ne 0$,
$1 + \sigma \ne 0$), every damping parameter $\omega_U \in \mathbb{R}$ yields local smoothing
factor strictly larger than $\sqrt{2}/2$. -/
theorem sqrt_two_div_two_lt_locSmoothingFactor_quzawa_of_gt {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : 16 / 9 < uzawaCritRatio αU σ) :
    Real.sqrt 2 / 2 < locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) :=
  (sqrt_two_div_two_lt_sqrt_one_sub hm2).trans_le
    (sqrt_one_sub_le_locSmoothingFactor_of_gt hh hα hσ h1σ hm2)

/-- In the purely complex regime $m_2 > 16/9$ (with $h \ne 0$, $\alpha_U \ne 0$, $\sigma \ne 0$,
$1 + \sigma \ne 0$), the optimal smoothing factor over all $\omega_U \in \mathbb{R}$ is strictly
larger than $\sqrt{2}/2$. -/
theorem sqrt_two_div_two_lt_optSmoothingFactor_quzawa_of_gt {h αU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : 16 / 9 < uzawaCritRatio αU σ) :
    Real.sqrt 2 / 2 < optSmoothingFactor (fun ωU ↦ quzawaErrorSymbol h αU ωU σ) Set.univ := by
  refine (sqrt_two_div_two_lt_sqrt_one_sub hm2).trans_le ?_
  rw [le_optSmoothingFactor_iff Set.univ_nonempty (bddBelow_image_locSmoothingFactor _ _)]
  exact fun ωU _ ↦ sqrt_one_sub_le_locSmoothingFactor_of_gt hh hα hσ h1σ hm2

/-- Upper real-root auxiliary function $\chi_+(m_2, r) = \frac{r}{2}\left(1 + \sqrt{1 - m_2 / r}
\right)$. -/
noncomputable def uzawaChiPlus (m₂ r : ℝ) : ℝ := r / 2 * (1 + Real.sqrt (1 - m₂ / r))

/-- Unfolding identity for `uzawaChiPlus`. -/
theorem uzawaChiPlus_def (m₂ r : ℝ) :
    uzawaChiPlus m₂ r = r / 2 * (1 + Real.sqrt (1 - m₂ / r)) := by rfl

@[simp, grind =]
theorem uzawaChiPlus_apply (m₂ r : ℝ) :
    uzawaChiPlus m₂ r = r / 2 * (1 + Real.sqrt (1 - m₂ / r)) := by rfl

/-- Lower real-root auxiliary function $\chi_-(m_2, r) = \frac{r}{2}\left(1 - \sqrt{1 - m_2 / r}
\right)$. -/
noncomputable def uzawaChiMinus (m₂ r : ℝ) : ℝ := r / 2 * (1 - Real.sqrt (1 - m₂ / r))

/-- Unfolding identity for `uzawaChiMinus`. -/
theorem uzawaChiMinus_def (m₂ r : ℝ) :
    uzawaChiMinus m₂ r = r / 2 * (1 - Real.sqrt (1 - m₂ / r)) := by rfl

@[simp, grind =]
theorem uzawaChiMinus_apply (m₂ r : ℝ) :
    uzawaChiMinus m₂ r = r / 2 * (1 - Real.sqrt (1 - m₂ / r)) := by rfl

/-- Upper real-root endpoint $\chi_1(m_2) = \frac{8}{9}\left(1 + \sqrt{1 - \frac{9 m_2}{16}}
\right) = \chi_+(m_2, 16/9)$. -/
noncomputable def uzawaChi1 (m₂ : ℝ) : ℝ := 8 / 9 * (1 + Real.sqrt (1 - 9 * m₂ / 16))

/-- Unfolding identity for `uzawaChi1`. -/
theorem uzawaChi1_def (m₂ : ℝ) :
    uzawaChi1 m₂ = 8 / 9 * (1 + Real.sqrt (1 - 9 * m₂ / 16)) := by rfl

@[simp, grind =]
theorem uzawaChi1_apply (m₂ : ℝ) :
    uzawaChi1 m₂ = 8 / 9 * (1 + Real.sqrt (1 - 9 * m₂ / 16)) := by rfl

/-- Lower real-root endpoint $\chi_2(m_2) = \frac{8}{9}\left(1 - \sqrt{1 - \frac{9 m_2}{16}}
\right) = \chi_-(m_2, 16/9)$. -/
noncomputable def uzawaChi2 (m₂ : ℝ) : ℝ := 8 / 9 * (1 - Real.sqrt (1 - 9 * m₂ / 16))

/-- Unfolding identity for `uzawaChi2`. -/
theorem uzawaChi2_def (m₂ : ℝ) :
    uzawaChi2 m₂ = 8 / 9 * (1 - Real.sqrt (1 - 9 * m₂ / 16)) := by rfl

@[simp, grind =]
theorem uzawaChi2_apply (m₂ : ℝ) :
    uzawaChi2 m₂ = 8 / 9 * (1 - Real.sqrt (1 - 9 * m₂ / 16)) := by rfl

/-- Endpoint evaluation $\chi_+(m_2, 16/9) = \chi_1(m_2)$. -/
theorem uzawaChiPlus_sixteen_ninths (m₂ : ℝ) : uzawaChiPlus m₂ (16 / 9) = uzawaChi1 m₂ := by
  rw [uzawaChiPlus_def, uzawaChi1_def]
  have h1 : 1 - m₂ / (16 / 9) = 1 - 9 * m₂ / 16 := by ring
  rw [h1]; ring

/-- Endpoint evaluation $\chi_-(m_2, 16/9) = \chi_2(m_2)$. -/
theorem uzawaChiMinus_sixteen_ninths (m₂ : ℝ) : uzawaChiMinus m₂ (16 / 9) = uzawaChi2 m₂ := by
  rw [uzawaChiMinus_def, uzawaChi2_def]
  have h1 : 1 - m₂ / (16 / 9) = 1 - 9 * m₂ / 16 := by ring
  rw [h1]; ring

/-- Monotonicity of $\chi_+(m_2, \cdot)$ on $(0, \infty)$ when $m_2 \ge 0$. -/
theorem uzawaChiPlus_mono {m₂ r₁ r₂ : ℝ} (hm2 : 0 ≤ m₂) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    uzawaChiPlus m₂ r₁ ≤ uzawaChiPlus m₂ r₂ := by
  rw [uzawaChiPlus_def, uzawaChiPlus_def]
  have hsqrt : Real.sqrt (1 - m₂ / r₁) ≤ Real.sqrt (1 - m₂ / r₂) :=
    Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_left hm2 hr₁ hle])
  exact mul_le_mul (by linarith) (by linarith)
    (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (div_nonneg (hr₁.le.trans hle) zero_le_two)

/-- Antitonicity of $\chi_-(m_2, \cdot)$ on $[m_2, \infty) \cap (0, \infty)$ when $m_2 \ge 0$. -/
theorem uzawaChiMinus_anti {m₂ r₁ r₂ : ℝ} (hm2 : 0 ≤ m₂) (hr₁ : 0 < r₁) (hm2r₁ : m₂ ≤ r₁)
    (hle : r₁ ≤ r₂) :
    uzawaChiMinus m₂ r₂ ≤ uzawaChiMinus m₂ r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  have hm2r₂ : m₂ ≤ r₂ := hm2r₁.trans hle
  have hrat : ∀ r : ℝ, 0 < r → m₂ ≤ r →
      uzawaChiMinus m₂ r * (1 + Real.sqrt (1 - m₂ / r)) = m₂ / 2 := by
    intro r hr hmr
    rw [uzawaChiMinus_def]
    calc r / 2 * (1 - Real.sqrt (1 - m₂ / r)) * (1 + Real.sqrt (1 - m₂ / r))
        = r / 2 * (1 - Real.sqrt (1 - m₂ / r) ^ 2) := by ring
      _ = r / 2 * (1 - (1 - m₂ / r)) := by rw [Real.sq_sqrt (by linarith [(div_le_one hr).mpr hmr])]
      _ = m₂ / 2 := by field_simp; ring
  have hsqrt : Real.sqrt (1 - m₂ / r₁) ≤ Real.sqrt (1 - m₂ / r₂) :=
    Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_left hm2 hr₁ hle])
  have hchi2_nn : 0 ≤ uzawaChiMinus m₂ r₂ := by
    have hd₂ : 0 < 1 + Real.sqrt (1 - m₂ / r₂) := by positivity
    nlinarith [hrat r₂ hr₂ hm2r₂]
  have hprod_le : uzawaChiMinus m₂ r₂ * (1 + Real.sqrt (1 - m₂ / r₁)) ≤
      uzawaChiMinus m₂ r₁ * (1 + Real.sqrt (1 - m₂ / r₁)) := by
    calc uzawaChiMinus m₂ r₂ * (1 + Real.sqrt (1 - m₂ / r₁))
        ≤ uzawaChiMinus m₂ r₂ * (1 + Real.sqrt (1 - m₂ / r₂)) :=
          mul_le_mul_of_nonneg_left (by linarith) hchi2_nn
      _ = uzawaChiMinus m₂ r₁ * (1 + Real.sqrt (1 - m₂ / r₁)) := by
          rw [hrat r₂ hr₂ hm2r₂, hrat r₁ hr₁ hm2r₁]
  exact le_of_mul_le_mul_right hprod_le (by positivity)

private lemma uzawaChi_mem_Icc {m₂ r : ℝ} (hm2 : 0 ≤ m₂) (hr_pos : 0 < r) (hr_lo : m₂ ≤ r)
    (hr_hi : r ≤ 16 / 9) :
    (uzawaChi2 m₂ ≤ uzawaChiPlus m₂ r ∧ uzawaChiPlus m₂ r ≤ uzawaChi1 m₂) ∧
      (uzawaChi2 m₂ ≤ uzawaChiMinus m₂ r ∧ uzawaChiMinus m₂ r ≤ uzawaChi1 m₂) := by
  have hmid : uzawaChiMinus m₂ r ≤ uzawaChiPlus m₂ r := by
    rw [uzawaChiMinus_def, uzawaChiPlus_def]; nlinarith [Real.sqrt_nonneg (1 - m₂ / r)]
  have hp_hi : uzawaChiPlus m₂ r ≤ uzawaChi1 m₂ :=
    uzawaChiPlus_sixteen_ninths m₂ ▸ uzawaChiPlus_mono hm2 hr_pos hr_hi
  have hm_lo : uzawaChi2 m₂ ≤ uzawaChiMinus m₂ r :=
    uzawaChiMinus_sixteen_ninths m₂ ▸ uzawaChiMinus_anti hm2 hr_pos hr_lo hr_hi
  exact ⟨⟨hm_lo.trans hmid, hp_hi⟩, ⟨hm_lo, hmid.trans hp_hi⟩⟩

/-- Exact piecewise simplification of the real-mode extremal modulus
$\max(|1 - x \chi_1(m_2)|, |1 - x \chi_2(m_2)|)$ for $x = \frac{(1+\sigma)\omega_U}{\alpha_U}
\ge 0$. -/
theorem max_abs_real_mode_quzawa {αU ωU σ : ℝ} (hx : 0 ≤ (1 + σ) * ωU / αU) :
    max |(1 : ℝ) - (1 + σ) * ωU / αU * uzawaChi1 (uzawaCritRatio αU σ)|
        |(1 : ℝ) - (1 + σ) * ωU / αU * uzawaChi2 (uzawaCritRatio αU σ)| =
      if 9 / 8 ≤ (1 + σ) * ωU / αU then
        (1 + σ) * ωU / αU * uzawaChi1 (uzawaCritRatio αU σ) - 1
      else
        1 - (1 + σ) * ωU / αU * uzawaChi2 (uzawaCritRatio αU σ) := by
  set x : ℝ := (1 + σ) * ωU / αU
  set m₂ : ℝ := uzawaCritRatio αU σ
  set A : ℝ := x * uzawaChi1 m₂ - 1
  set B : ℝ := 1 - x * uzawaChi2 m₂
  have hsum : 0 ≤ A + B := by
    have hdiff : A + B = x * (16 / 9 * Real.sqrt (1 - 9 * m₂ / 16)) := by
      dsimp [A, B]; rw [uzawaChi1_def, uzawaChi2_def]; ring
    rw [hdiff]; positivity
  have hdiff : A - B = 16 / 9 * x - 2 := by
    dsimp [A, B]; rw [uzawaChi1_def, uzawaChi2_def]; ring
  have hA : |(1 : ℝ) - x * uzawaChi1 m₂| = |A| := by dsimp [A]; rw [abs_sub_comm]
  have hB : |(1 : ℝ) - x * uzawaChi2 m₂| = |B| := rfl
  rw [hA, hB]
  split_ifs with hx98
  · have hBA : B ≤ A := by linarith
    have hA_nn : 0 ≤ A := by linarith
    rw [max_eq_left (by rw [abs_of_nonneg hA_nn]; exact abs_le.mpr ⟨by linarith, hBA⟩),
      abs_of_nonneg hA_nn]
  · push Not at hx98
    have hAB : A ≤ B := by linarith
    have hB_nn : 0 ≤ B := by linarith
    rw [max_eq_right (by rw [abs_of_nonneg hB_nn]; exact abs_le.mpr ⟨by linarith, hAB⟩),
      abs_of_nonneg hB_nn]

private lemma real_endpoint_moduli_le_locSmoothingFactor {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : uzawaCritRatio αU σ ≤ 16 / 9) :
    |(1 : ℝ) - (1 + σ) * ωU / αU * uzawaChi1 (uzawaCritRatio αU σ)| ≤
        locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) ∧
      |(1 : ℝ) - (1 + σ) * ωU / αU * uzawaChi2 (uzawaCritRatio αU σ)| ≤
        locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hplus := norm_one_sub_uzawaRootPlus_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ
    half_pi_half_pi_mem_highFreqSet
  have hminus := norm_one_sub_uzawaRootMinus_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ
    half_pi_half_pi_mem_highFreqSet
  rw [massLaplacianRatio_half_pi_half_pi,
    uzawaRootPlus_of_critRatio_le (by norm_num) hm2] at hplus
  rw [massLaplacianRatio_half_pi_half_pi,
    uzawaRootMinus_of_critRatio_le (by norm_num) hm2] at hminus
  have hrew1 : 1 - (ωU : ℂ) * (((1 + σ) * (16 / 9) / (2 * αU) *
      (1 + Real.sqrt (1 - uzawaCritRatio αU σ / (16 / 9))) : ℝ) : ℂ) =
      ((1 - (1 + σ) * ωU / αU * uzawaChi1 (uzawaCritRatio αU σ) : ℝ) : ℂ) := by
    rw [← uzawaChiPlus_sixteen_ninths, uzawaChiPlus_def]; push_cast; ring
  have hrew2 : 1 - (ωU : ℂ) * (((1 + σ) * (16 / 9) / (2 * αU) *
      (1 - Real.sqrt (1 - uzawaCritRatio αU σ / (16 / 9))) : ℝ) : ℂ) =
      ((1 - (1 + σ) * ωU / αU * uzawaChi2 (uzawaCritRatio αU σ) : ℝ) : ℂ) := by
    rw [← uzawaChiMinus_sixteen_ninths, uzawaChiMinus_def]; push_cast; ring
  rw [hrew1, Complex.norm_real, Real.norm_eq_abs] at hplus
  rw [hrew2, Complex.norm_real, Real.norm_eq_abs] at hminus
  exact ⟨hplus, hminus⟩

/-- In the purely real regime $m_2 \le 8/9$ (with $h \ne 0$, $\alpha_U \ne 0$, $\sigma \ne 0$,
$1 + \sigma \ne 0$), the local smoothing factor of $Q$-$\sigma$-Uzawa relaxation is at least
$\sqrt{2}/2$ for every $\omega_U \in \mathbb{R}$. -/
theorem sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ ≠ 0) (hm2 : uzawaCritRatio αU σ ≤ 8 / 9) :
    Real.sqrt 2 / 2 ≤ locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  obtain ⟨hb1, hb2⟩ := real_endpoint_moduli_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ
    (hm2.trans (by norm_num))
  set x : ℝ := (1 + σ) * ωU / αU
  set m₂ : ℝ := uzawaCritRatio αU σ
  set d : ℝ := Real.sqrt (1 - 9 * m₂ / 16)
  have hd_ge : Real.sqrt 2 / 2 ≤ d := by
    dsimp [d]; rw [sqrt_two_div_two_eq]; exact Real.sqrt_le_sqrt (by linarith)
  have hrt2_le_one : Real.sqrt 2 / 2 ≤ 1 := by
    rw [sqrt_two_div_two_eq]; exact Real.sqrt_le_one.mpr (by norm_num)
  rcases lt_or_ge x 0 with hx0 | hx0
  · refine le_trans ?_ hb1
    have hpos : 0 < uzawaChi1 m₂ := by
      rw [uzawaChi1_def]; linarith [Real.sqrt_nonneg (1 - 9 * m₂ / 16)]
    exact (hrt2_le_one.trans (by nlinarith : 1 ≤ 1 - x * uzawaChi1 m₂)).trans (le_abs_self _)
  · rcases le_or_gt (9 / 8) x with hx98 | hx98
    · refine le_trans ?_ hb1
      have hge : Real.sqrt 2 / 2 ≤ x * uzawaChi1 m₂ - 1 := by
        rw [uzawaChi1_def]; change Real.sqrt 2 / 2 ≤ x * (8 / 9 * (1 + d)) - 1
        nlinarith [Real.sqrt_nonneg 2]
      exact hge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    · refine le_trans ?_ hb2
      have hge : Real.sqrt 2 / 2 ≤ 1 - x * uzawaChi2 m₂ := by
        rw [uzawaChi2_def]; change Real.sqrt 2 / 2 ≤ 1 - x * (8 / 9 * (1 - d))
        have hconv : 1 - x * (8 / 9 * (1 - d)) = (1 - 8 / 9 * x) * 1 + (8 / 9 * x) * d := by ring
        rw [hconv]; nlinarith
      exact hge.trans (le_abs_self _)

/-- At $(\alpha_U, \omega_U, \sigma) = (1, 3/4, 1/2)$, where $m_2 = 8/9$, the local smoothing
factor of $Q$-$\sigma$-Uzawa relaxation equals $\sqrt{2}/2$. -/
theorem locSmoothingFactor_quzawa_real_witness {h : ℝ} (hh : h ≠ 0) :
    locSmoothingFactor (quzawaErrorSymbol h 1 (3 / 4) (1 / 2)) = Real.sqrt 2 / 2 := by
  have hm2_eq : uzawaCritRatio 1 (1 / 2) = 8 / 9 := by rw [uzawaCritRatio_def]; norm_num
  refine le_antisymm ?_
    (sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le hh one_ne_zero (by norm_num)
      (by norm_num) hm2_eq.le)
  refine locSmoothingFactor_le_of_forall fun θ hθ μ hμ ↦ ?_
  obtain ⟨hr_lo, hr_hi⟩ := massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ
  set r : ℝ := massLaplacianRatio θ
  have hr_pos : 0 < r := by linarith
  have hm2_le_r : uzawaCritRatio 1 (1 / 2) ≤ r := hm2_eq.trans_le hr_lo
  have hrt2_ge_third : (1 / 3 : ℝ) ≤ Real.sqrt 2 / 2 := by
    rw [sqrt_two_div_two_eq,
      show (1 / 3 : ℝ) = Real.sqrt ((1 / 3 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhalf_sq : Real.sqrt (1 - 9 * (8 / 9 : ℝ) / 16) = Real.sqrt 2 / 2 := by
    rw [sqrt_two_div_two_eq]; congr 1; norm_num
  obtain ⟨⟨hp_lo, hp_hi⟩, ⟨hm_lo, hm_hi⟩⟩ :=
    uzawaChi_mem_Icc (m₂ := 8 / 9) (by norm_num) hr_pos hr_lo hr_hi
  rw [uzawaChi1_def, hhalf_sq] at hp_hi hm_hi
  rw [uzawaChi2_def, hhalf_sq] at hp_lo hm_lo
  rw [mem_spectrum_quzawaErrorSymbol_iff hh one_ne_zero (by norm_num) θ] at hμ
  rcases hμ with rfl | ⟨lam, hquad, rfl⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hrt2_ge_third
  · rw [uzawaQuadratic_eq_zero_iff one_ne_zero (by norm_num) hr_pos] at hquad
    rcases hquad with rfl | rfl
    · rw [uzawaRootPlus_of_critRatio_le hr_pos hm2_le_r, hm2_eq]
      have hrew : 1 - ((3 / 4 : ℝ) : ℂ) * (((1 + (1 / 2 : ℝ)) * r / (2 * 1) *
          (1 + Real.sqrt (1 - (8 / 9 : ℝ) / r)) : ℝ) : ℂ) =
          ((1 - 9 / 8 * uzawaChiPlus (8 / 9) r : ℝ) : ℂ) := by
        rw [uzawaChiPlus_def]; push_cast; ring
      rw [hrew, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [uzawaRootMinus_of_critRatio_le hr_pos hm2_le_r, hm2_eq]
      have hrew : 1 - ((3 / 4 : ℝ) : ℂ) * (((1 + (1 / 2 : ℝ)) * r / (2 * 1) *
          (1 - Real.sqrt (1 - (8 / 9 : ℝ) / r)) : ℝ) : ℂ) =
          ((1 - 9 / 8 * uzawaChiMinus (8 / 9) r : ℝ) : ℂ) := by
        rw [uzawaChiMinus_def]; push_cast; ring
      rw [hrew, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Over positive parameters $(\alpha_U, \omega_U, \sigma)$ constrained by $m_2 \le 8/9$, the
optimal smoothing factor of $Q$-$\sigma$-Uzawa relaxation equals $\sqrt{2}/2$ (and in particular is
at least $\sqrt{2}/2$). -/
theorem optSmoothingFactor_quzawa_le_eight_ninths {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (fun p : ℝ × ℝ × ℝ ↦ quzawaErrorSymbol h p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ uzawaCritRatio p.1 p.2.2 ≤ 8 / 9} =
      Real.sqrt 2 / 2 := by
  refine IsLeast.optSmoothingFactor_eq ⟨⟨(1, 3 / 4, 1 / 2), ⟨by norm_num, by norm_num,
    by norm_num, by rw [uzawaCritRatio_def]; norm_num⟩, locSmoothingFactor_quzawa_real_witness hh⟩,
    ?_⟩
  rintro _ ⟨⟨αU, ωU, σ⟩, ⟨hα, _, hσ, hm2⟩, rfl⟩
  exact sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le hh hα.ne' hσ.ne' (by linarith) hm2

/-! ### Global optimal smoothing factor $\sqrt{1/3}$ and comparison bounds -/

/-- Allowable parameter domain $\{(\alpha_U, \omega_U, \sigma) : \alpha_U > 0,\, \omega_U > 0,\,
\sigma > 0\}$ for $Q$-$\sigma$-Uzawa relaxation. -/
def uzawaAllowableParams : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

/-- Unfolding identity for `uzawaAllowableParams`. -/
theorem uzawaAllowableParams_def :
    uzawaAllowableParams = {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} := by rfl

@[simp, grind =]
theorem mem_uzawaAllowableParams {p : ℝ × ℝ × ℝ} :
    p ∈ uzawaAllowableParams ↔ 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by rfl

/-- Globally optimal critical mass-Laplacian ratio $m_{\mathrm{opt}} = 32/27$. -/
noncomputable def uzawaOptCritRatio : ℝ := 32 / 27

/-- Unfolding identity for `uzawaOptCritRatio`. -/
theorem uzawaOptCritRatio_def : uzawaOptCritRatio = 32 / 27 := by rfl

@[simp, grind =]
theorem uzawaOptCritRatio_val : uzawaOptCritRatio = 32 / 27 := by rfl

/-- Evaluation $\sqrt{1 - \frac{9 m_{\mathrm{opt}}}{16}} = \sqrt{1/3}$. -/
theorem sqrt_one_sub_nine_sixteenths_uzawaOptCritRatio :
    Real.sqrt (1 - 9 * uzawaOptCritRatio / 16) = Real.sqrt (1 / 3) := by
  rw [uzawaOptCritRatio_def]; congr 1; norm_num

/-- Exact parameter-optimality predicate characterizing all triples $(\alpha_U, \omega_U, \sigma)$
attaining the global optimal smoothing factor $\sqrt{1/3}$ of $Q$-$\sigma$-Uzawa relaxation. -/
def IsOptimalQUzawaParams (αU ωU σ : ℝ) : Prop :=
  1 / (3 * Real.sqrt (1 / 3)) ≤ ωU ∧
    ωU ≤ 2 / (3 * (1 - Real.sqrt (1 / 3))) ∧
    αU = 8 * ωU ^ 2 / (3 * (3 * ωU - 1)) ∧
    σ = 1 / (3 * ωU - 1)

/-- Unfolding identity for `IsOptimalQUzawaParams`. -/
theorem isOptimalQUzawaParams_def (αU ωU σ : ℝ) :
    IsOptimalQUzawaParams αU ωU σ =
      (1 / (3 * Real.sqrt (1 / 3)) ≤ ωU ∧
        ωU ≤ 2 / (3 * (1 - Real.sqrt (1 / 3))) ∧
        αU = 8 * ωU ^ 2 / (3 * (3 * ωU - 1)) ∧
        σ = 1 / (3 * ωU - 1)) := by rfl

private lemma one_le_locSmoothingFactor_of_one_add_eq_zero {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) (h1σ : 1 + σ = 0) :
    1 ≤ locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  have hσ_eq : σ = -1 := by linarith
  set r : ℝ := massLaplacianRatio (Real.pi, Real.pi)
  have hr_pos : 0 < r := by linarith [massLaplacianRatio_pi_pi]
  have hbdd := bddAbove_highFreqEigModuli_quzawaErrorSymbol hh hα hσ ωU
  rcases lt_or_ge 0 αU with hα_pos | hα_neg
  · set c : ℝ := Real.sqrt (r / αU)
    have hc_sq : c ^ 2 = r / αU := Real.sq_sqrt (div_nonneg hr_pos.le hα_pos.le)
    have hq_pos : uzawaQuadratic αU σ r (c : ℂ) = 0 := by
      rw [uzawaQuadratic_def, h1σ, hσ_eq, ← Complex.ofReal_pow, hc_sq]; push_cast; ring
    have hq_neg : uzawaQuadratic αU σ r (-(c : ℂ)) = 0 := by
      rw [uzawaQuadratic_def, h1σ, hσ_eq, neg_sq, ← Complex.ofReal_pow, hc_sq]; push_cast; ring
    have hm1 := le_locSmoothingFactor_of_mem_spectrum hbdd pi_pi_mem_highFreqSet
      ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ _).mpr (Or.inr ⟨(c : ℂ), hq_pos, rfl⟩))
    have hm2 := le_locSmoothingFactor_of_mem_spectrum hbdd pi_pi_mem_highFreqSet
      ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ _).mpr (Or.inr ⟨-(c : ℂ), hq_neg, rfl⟩))
    have hr1 : 1 - (ωU : ℂ) * (c : ℂ) = ((1 - ωU * c : ℝ) : ℂ) := by push_cast; ring
    have hr2 : 1 - (ωU : ℂ) * -(c : ℂ) = ((1 + ωU * c : ℝ) : ℂ) := by push_cast; ring
    rw [hr1, Complex.norm_real, Real.norm_eq_abs] at hm1
    rw [hr2, Complex.norm_real, Real.norm_eq_abs] at hm2
    rcases le_total 0 (ωU * c) with hωc | hωc
    · exact ((by linarith : 1 ≤ 1 + ωU * c).trans (le_abs_self _)).trans hm2
    · exact ((by linarith : 1 ≤ 1 - ωU * c).trans (le_abs_self _)).trans hm1
  · set c : ℝ := Real.sqrt (-(r / αU))
    have hc_sq : c ^ 2 = -(r / αU) :=
      Real.sq_sqrt (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hr_pos.le hα_neg))
    have hq_im : uzawaQuadratic αU σ r (Complex.I * (c : ℂ)) = 0 := by
      rw [uzawaQuadratic_def, h1σ, hσ_eq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hc_sq]
      push_cast; ring
    have hm := le_locSmoothingFactor_of_mem_spectrum hbdd pi_pi_mem_highFreqSet
      ((mem_spectrum_quzawaErrorSymbol_iff hh hα hσ _).mpr
        (Or.inr ⟨Complex.I * (c : ℂ), hq_im, rfl⟩))
    have hre : (1 - (ωU : ℂ) * (Complex.I * (c : ℂ))).re = 1 := by simp
    have habs : (1 : ℝ) ≤ ‖1 - (ωU : ℂ) * (Complex.I * (c : ℂ))‖ := by
      simpa [hre] using Complex.abs_re_le_norm (1 - (ωU : ℂ) * (Complex.I * (c : ℂ)))
    exact habs.trans hm

private lemma quzawa_opt_xy_of_loc_le_sqrt_one_third {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0)
    (hloc : locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) ≤ Real.sqrt (1 / 3)) :
    1 + σ ≠ 0 ∧ (1 + σ) * ωU / αU = 9 / 8 ∧ ωU ^ 2 * σ / αU = 3 / 8 := by
  have hrt3_lt_one := sqrt_one_third_lt_one
  have hrt3_lt_rt2 : Real.sqrt (1 / 3) < Real.sqrt 2 / 2 := by
    rw [sqrt_two_div_two_eq]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1σ : 1 + σ ≠ 0 := fun hzero ↦ by
    linarith [one_le_locSmoothingFactor_of_one_add_eq_zero (ωU := ωU) hh hα hσ hzero]
  set m₂ : ℝ := uzawaCritRatio αU σ
  have hm2_hi : m₂ ≤ 16 / 9 := by
    by_contra! hgt
    linarith [sqrt_two_div_two_lt_locSmoothingFactor_quzawa_of_gt (ωU := ωU) hh hα hσ h1σ hgt]
  have hm2_lo : 8 / 9 ≤ m₂ := by
    by_contra! hlt
    linarith [sqrt_two_div_two_le_locSmoothingFactor_quzawa_of_le (ωU := ωU) hh hα hσ h1σ hlt.le]
  set x : ℝ := (1 + σ) * ωU / αU
  set y : ℝ := ωU ^ 2 * σ / αU
  have hups_le : uzawaUpsilon αU ωU σ (8 / 9) ≤ Real.sqrt (1 / 3) :=
    (uzawaUpsilon_eight_ninths_le_locSmoothingFactor hh hα hσ h1σ hm2_lo).trans hloc
  have hy_le : y ≤ x - 3 / 4 := by
    have hrad_nn := uzawaUpsilon_radicand_nonneg (ωU := ωU) hα h1σ (by norm_num) hm2_lo
    have hsq : 1 + ωU / αU * (ωU * σ - σ - 1) * (8 / 9) ≤ 1 / 3 := by
      rw [uzawaUpsilon_def] at hups_le
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hups_le
      rwa [Real.mul_self_sqrt hrad_nn, Real.mul_self_sqrt (by norm_num)] at h1
    have hrew : ωU / αU * (ωU * σ - σ - 1) = y - x := by dsimp [x, y]; field_simp; ring
    linarith
  obtain ⟨hb1, hb2⟩ := real_endpoint_moduli_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ hm2_hi
  have hx_pos : 0 < x := by
    by_contra! hx_nonpos
    have hchi1_pos : 0 < uzawaChi1 m₂ := by
      rw [uzawaChi1_def]; linarith [Real.sqrt_nonneg (1 - 9 * m₂ / 16)]
    linarith [(by nlinarith : 1 ≤ 1 - x * uzawaChi1 m₂).trans (le_abs_self _)]
  have hmax_le : max |(1 : ℝ) - x * uzawaChi1 m₂| |(1 : ℝ) - x * uzawaChi2 m₂| ≤
      Real.sqrt (1 / 3) := max_le (hb1.trans hloc) (hb2.trans hloc)
  rw [max_abs_real_mode_quzawa hx_pos.le] at hmax_le
  set D : ℝ := Real.sqrt (x ^ 2 - 9 / 4 * y)
  have hD_rel : x * Real.sqrt (1 - 9 * m₂ / 16) = D := by
    have hsq_eq : x ^ 2 * (1 - 9 * m₂ / 16) = x ^ 2 - 9 / 4 * y := by
      dsimp [x, y, m₂]; rw [uzawaCritRatio_def]; field_simp; ring
    dsimp [D]; rw [← hsq_eq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le]
  have hmuR_eq : (if 9 / 8 ≤ x then x * uzawaChi1 m₂ - 1 else 1 - x * uzawaChi2 m₂) =
      |8 / 9 * x - 1| + 8 / 9 * D := by
    split_ifs with hx98
    · rw [abs_of_nonneg (by linarith), uzawaChi1_def, ← hD_rel]; ring
    · push Not at hx98
      rw [abs_of_neg (by linarith), uzawaChi2_def, ← hD_rel]; ring
  rw [hmuR_eq] at hmax_le
  have hD_rad_ge : 27 / 64 ≤ x ^ 2 - 9 / 4 * y := by
    have hid : x ^ 2 - 9 / 4 * y = (x - 9 / 8) ^ 2 + 27 / 64 + 9 / 4 * (x - 3 / 4 - y) := by ring
    nlinarith [sq_nonneg (x - 9 / 8)]
  have h89D_ge : Real.sqrt (1 / 3) ≤ 8 / 9 * D := by
    have h89_rt : Real.sqrt (1 / 3) = 8 / 9 * Real.sqrt (27 / 64) := by
      have hsq : (8 / 9 * Real.sqrt (27 / 64)) ^ 2 = 1 / 3 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [h89_rt]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD_rad_ge) (by norm_num)
  have habs_zero : |8 / 9 * x - 1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  have hx_eq : x = 9 / 8 := by linarith [abs_eq_zero.mp habs_zero]
  have hD_le : 8 / 9 * D ≤ Real.sqrt (1 / 3) := by linarith [abs_nonneg (8 / 9 * x - 1)]
  have hD_sq_le : x ^ 2 - 9 / 4 * y ≤ 27 / 64 := by
    have hsq := mul_self_le_mul_self (by positivity) hD_le
    have h1 : 8 / 9 * D * (8 / 9 * D) = 64 / 81 * D ^ 2 := by ring
    rw [h1, Real.mul_self_sqrt (by norm_num),
      Real.sq_sqrt (by linarith : 0 ≤ x ^ 2 - 9 / 4 * y)] at hsq
    linarith
  exact ⟨h1σ, hx_eq, by rw [hx_eq] at hD_sq_le hy_le; linarith⟩

/-- Global lower bound $\sqrt{1/3} \le \mu_{\mathrm{loc}}(\widetilde{\mathcal{S}}_U)$ for all
nonsingular $Q$-$\sigma$-Uzawa parameters ($h \ne 0$, $\alpha_U \ne 0$, $\sigma \ne 0$, and
arbitrary $\omega_U \in \mathbb{R}$). -/
theorem sqrt_one_third_le_locSmoothingFactor_quzawa {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) :
    Real.sqrt (1 / 3) ≤ locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) := by
  by_contra! hlt
  obtain ⟨h1σ, hx_eq, hy_eq⟩ := quzawa_opt_xy_of_loc_le_sqrt_one_third hh hα hσ hlt.le
  have hω_ne : ωU ≠ 0 := fun h0 ↦ by rw [h0] at hx_eq; norm_num at hx_eq
  have hm2_eq : uzawaCritRatio αU σ = 32 / 27 := by
    have hrel : ((1 + σ) * ωU / αU) ^ 2 * uzawaCritRatio αU σ = 4 * (ωU ^ 2 * σ / αU) := by
      rw [uzawaCritRatio_def]; field_simp
    rw [hx_eq, hy_eq] at hrel; linarith
  have hups_eq : uzawaUpsilon αU ωU σ (8 / 9) = Real.sqrt (1 / 3) := by
    rw [uzawaUpsilon_def]; congr 1
    have hrew : ωU / αU * (ωU * σ - σ - 1) = ωU ^ 2 * σ / αU - (1 + σ) * ωU / αU := by
      field_simp; ring
    rw [hrew, hx_eq, hy_eq]; norm_num
  linarith [uzawaUpsilon_eight_ninths_le_locSmoothingFactor (ωU := ωU) hh hα hσ h1σ (by linarith)]

/-- Every parameter triple satisfying `IsOptimalQUzawaParams αU ωU σ` has strictly positive
components $(\alpha_U, \omega_U, \sigma) \in \text{uzawaAllowableParams}$ and critical ratio
$m_2 = m_{\mathrm{opt}} = 32/27$. -/
theorem mem_uzawaAllowableParams_and_critRatio_of_isOptimal {αU ωU σ : ℝ}
    (hopt : IsOptimalQUzawaParams αU ωU σ) :
    (αU, ωU, σ) ∈ uzawaAllowableParams ∧ uzawaCritRatio αU σ = uzawaOptCritRatio := by
  rcases hopt with ⟨hω_lo, _, hα_eq, hσ_eq⟩
  have hrt3_pos := sqrt_one_third_pos
  have hrt3_lt_one := sqrt_one_third_lt_one
  have hω_pos : 0 < ωU := lt_of_lt_of_le (by positivity) hω_lo
  have h3ω_gt_one : 1 < 3 * ωU := by
    have h1 := mul_le_mul_of_nonneg_left hω_lo (by positivity : 0 ≤ 3 * Real.sqrt (1 / 3))
    field_simp at h1; nlinarith
  have hdenom_pos : 0 < 3 * ωU - 1 := by linarith
  have hα_pos : 0 < αU := by rw [hα_eq]; positivity
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  have h1σ_eq : 1 + σ = 3 * ωU / (3 * ωU - 1) := by
    rw [hσ_eq, one_add_div hdenom_pos.ne']; ring
  have h1σ_sq : (1 + σ) ^ 2 = 9 * ωU ^ 2 / (3 * ωU - 1) ^ 2 := by
    rw [h1σ_eq, div_pow]; ring
  refine ⟨⟨hα_pos, hω_pos, hσ_pos⟩, ?_⟩
  rw [uzawaCritRatio_def, uzawaOptCritRatio_def, h1σ_sq, hα_eq, hσ_eq]
  have hnum : 4 * (8 * ωU ^ 2 / (3 * (3 * ωU - 1))) * (1 / (3 * ωU - 1)) =
      32 * ωU ^ 2 / (3 * (3 * ωU - 1) ^ 2) := by
    calc 4 * (8 * ωU ^ 2 / (3 * (3 * ωU - 1))) * (1 / (3 * ωU - 1))
        = (32 * ωU ^ 2 / (3 * (3 * ωU - 1))) * (1 / (3 * ωU - 1)) := by ring
      _ = (32 * ωU ^ 2 * 1) / (3 * (3 * ωU - 1) * (3 * ωU - 1)) := div_mul_div_comm _ _ _ _
      _ = 32 * ωU ^ 2 / (3 * (3 * ωU - 1) ^ 2) := by ring
  rw [hnum, div_div_div_eq, mul_comm (3 * (3 * ωU - 1) ^ 2), mul_div_mul_comm]
  have hc : (32 * ωU ^ 2) / (9 * ωU ^ 2) = 32 / 9 :=
    mul_div_mul_right (32 : ℝ) 9 (pow_ne_zero 2 hω_pos.ne')
  have hd : (3 * ωU - 1) ^ 2 / (3 * (3 * ωU - 1) ^ 2) = 1 / 3 := by
    rw [div_mul_eq_div_div, div_right_comm, div_self (pow_ne_zero 2 hdenom_pos.ne')]
  rw [hc, hd]; norm_num

/-- When `IsOptimalQUzawaParams αU ωU σ` holds and $h \ne 0$, the high-frequency eigenvalue moduli
of `quzawaErrorSymbol h αU ωU σ` attain the greatest element $\sqrt{1/3}$. -/
theorem isGreatest_highFreqEigModuli_quzawa_of_isOptimal {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hopt : IsOptimalQUzawaParams αU ωU σ) :
    IsGreatest (highFreqEigModuli (quzawaErrorSymbol h αU ωU σ)) (Real.sqrt (1 / 3)) := by
  obtain ⟨⟨hα_pos, hω_pos, hσ_pos⟩, hm2_opt⟩ :=
    mem_uzawaAllowableParams_and_critRatio_of_isOptimal hopt
  have hα : αU ≠ 0 := hα_pos.ne'; have hσ : σ ≠ 0 := hσ_pos.ne'
  have h1σ : 1 + σ ≠ 0 := by linarith
  rcases hopt with ⟨hω_lo, hω_hi, hα_eq, hσ_eq⟩
  have hdenom_ne : 3 * ωU - 1 ≠ 0 := fun hz ↦ by
    rw [hσ_eq, hz, div_zero] at hσ_pos; exact lt_irrefl 0 hσ_pos
  have hm2_eq : uzawaCritRatio αU σ = 32 / 27 := hm2_opt.trans uzawaOptCritRatio_def
  have hrt3_pos := sqrt_one_third_pos
  have hrt3_lt_one := sqrt_one_third_lt_one
  have h1σ_eq : 1 + σ = 3 * ωU / (3 * ωU - 1) := by rw [hσ_eq, one_add_div hdenom_ne]; ring
  have hx_eq : (1 + σ) * ωU / αU = 9 / 8 := by rw [h1σ_eq, hα_eq]; field_simp [hdenom_ne]; ring
  have hsub_eq : ωU * σ - σ - 1 = -(2 * ωU) / (3 * ωU - 1) := by
    calc ωU * σ - σ - 1 = (ωU - 1) * (1 / (3 * ωU - 1)) - 1 := by rw [hσ_eq]; ring
      _ = ((ωU - 1) - (3 * ωU - 1)) / (3 * ωU - 1) := by
          rw [mul_one_div, div_sub_one hdenom_ne]
      _ = -(2 * ωU) / (3 * ωU - 1) := by ring
  have hslope_eq : ωU / αU * (ωU * σ - σ - 1) = -3 / 4 := by
    rw [hsub_eq, hα_eq, div_div_eq_mul_div, div_mul_div_comm]
    have hc : (ωU * (3 * (3 * ωU - 1)) * -(2 * ωU)) / (8 * ωU ^ 2 * (3 * ωU - 1)) =
        ((-3 / 4 : ℝ) * (8 * ωU ^ 2 * (3 * ωU - 1))) / (8 * ωU ^ 2 * (3 * ωU - 1)) := by
      congr 1; ring
    rw [hc, mul_div_cancel_right₀]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hω_pos.ne')) hdenom_ne
  have hratio_eq : ωU / αU = 3 * (3 * ωU - 1) / (8 * ωU) := by rw [hα_eq]; field_simp
  refine ⟨?_, fun val hval ↦ ?_⟩
  · rw [mem_highFreqEigModuli_iff]
    refine ⟨(Real.pi, Real.pi), pi_pi_mem_highFreqSet,
      1 - (ωU : ℂ) * uzawaRootPlus αU σ (8 / 9), ?_, ?_⟩
    · rw [mem_spectrum_quzawaErrorSymbol_iff hh hα hσ, massLaplacianRatio_pi_pi]
      exact Or.inr ⟨_, (uzawaQuadratic_eq_zero_iff hα h1σ (by norm_num)).mpr (Or.inl rfl), rfl⟩
    · rw [norm_one_sub_mul_uzawaRootPlus_of_le_critRatio hα h1σ (by norm_num) (by linarith),
        uzawaUpsilon_def, hslope_eq]; congr 1; norm_num
  · obtain ⟨θ, hθ, μ, hμ, rfl⟩ := mem_highFreqEigModuli_iff.mp hval
    obtain ⟨hr_lo, hr_hi⟩ := massLaplacianRatio_mem_Icc_of_mem_highFreqSet hθ
    set r : ℝ := massLaplacianRatio θ
    have hr_pos : 0 < r := by linarith
    rw [mem_spectrum_quzawaErrorSymbol_iff hh hα hσ θ] at hμ
    rcases hμ with rfl | ⟨lam, hquad, rfl⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hωα_pos : 0 < ωU / αU := div_pos hω_pos hα_pos
      have h_at_89 : 1 - (8 / 9) * (ωU / αU) ≤ Real.sqrt (1 / 3) := by
        have h1 : 1 - (8 / 9) * (ωU / αU) = 1 / (3 * ωU) := by rw [hratio_eq]; field_simp; ring
        rw [h1, div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hω_lo (by positivity : 0 ≤ 3 * Real.sqrt (1 / 3))
        field_simp at h2; linarith
      have h_at_169 : -Real.sqrt (1 / 3) ≤ 1 - (16 / 9) * (ωU / αU) := by
        have h1 : 1 - (16 / 9) * (ωU / αU) = 2 / (3 * ωU) - 1 := by rw [hratio_eq]; field_simp; ring
        have h2 : ωU * (3 * (1 - Real.sqrt (1 / 3))) ≤ 2 := (le_div_iff₀ (by linarith)).mp hω_hi
        have h3 : 1 - Real.sqrt (1 / 3) ≤ 2 / (3 * ωU) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hrew : ωU * (r / αU) = r * (ωU / αU) := by ring
      rw [hrew]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [uzawaQuadratic_eq_zero_iff hα h1σ hr_pos] at hquad
      rcases le_total r (uzawaCritRatio αU σ) with hrc | hrc
      · rcases hquad with rfl | rfl
        · rw [norm_one_sub_mul_uzawaRootPlus_of_le_critRatio hα h1σ hr_pos hrc, uzawaUpsilon_def,
            hslope_eq]; exact Real.sqrt_le_sqrt (by linarith)
        · rw [norm_one_sub_mul_uzawaRootMinus_of_le_critRatio hα h1σ hr_pos hrc, uzawaUpsilon_def,
            hslope_eq]; exact Real.sqrt_le_sqrt (by linarith)
      · obtain ⟨⟨hp_lo, hp_hi⟩, ⟨hm_lo, hm_hi⟩⟩ :=
          uzawaChi_mem_Icc (m₂ := 32 / 27) (by norm_num) hr_pos (hm2_eq ▸ hrc) hr_hi
        rw [uzawaChi1_def, ← uzawaOptCritRatio_def,
          sqrt_one_sub_nine_sixteenths_uzawaOptCritRatio] at hp_hi hm_hi
        rw [uzawaChi2_def, ← uzawaOptCritRatio_def,
          sqrt_one_sub_nine_sixteenths_uzawaOptCritRatio] at hp_lo hm_lo
        rw [uzawaOptCritRatio_def] at hp_lo hp_hi hm_lo hm_hi
        rcases hquad with rfl | rfl
        · rw [uzawaRootPlus_of_critRatio_le hr_pos hrc, hm2_eq]
          have hrew : 1 - (ωU : ℂ) * (((1 + σ) * r / (2 * αU) *
              (1 + Real.sqrt (1 - (32 / 27 : ℝ) / r)) : ℝ) : ℂ) =
              ((1 - ((1 + σ) * ωU / αU) * uzawaChiPlus (32 / 27) r : ℝ) : ℂ) := by
            rw [uzawaChiPlus_def]; push_cast; ring
          rw [hrew, hx_eq, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [uzawaRootMinus_of_critRatio_le hr_pos hrc, hm2_eq]
          have hrew : 1 - (ωU : ℂ) * (((1 + σ) * r / (2 * αU) *
              (1 - Real.sqrt (1 - (32 / 27 : ℝ) / r)) : ℝ) : ℂ) =
              ((1 - ((1 + σ) * ωU / αU) * uzawaChiMinus (32 / 27) r : ℝ) : ℂ) := by
            rw [uzawaChiMinus_def]; push_cast; ring
          rw [hrew, hx_eq, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Necessary and sufficient optimality theorem: for $h \ne 0$, $\alpha_U \ne 0$, and
$\sigma \ne 0$, `locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) = Real.sqrt (1 / 3)` holds if and
only if `IsOptimalQUzawaParams αU ωU σ` holds. -/
theorem locSmoothingFactor_quzawaErrorSymbol_eq_sqrt_one_third_iff {h αU ωU σ : ℝ} (hh : h ≠ 0)
    (hα : αU ≠ 0) (hσ : σ ≠ 0) :
    locSmoothingFactor (quzawaErrorSymbol h αU ωU σ) = Real.sqrt (1 / 3) ↔
      IsOptimalQUzawaParams αU ωU σ := by
  refine ⟨fun heq ↦ ?_, fun hopt ↦
    IsGreatest.locSmoothingFactor_eq (isGreatest_highFreqEigModuli_quzawa_of_isOptimal hh hopt)⟩
  obtain ⟨_, hx_eq, hy_eq⟩ := quzawa_opt_xy_of_loc_le_sqrt_one_third hh hα hσ heq.le
  have hω_ne : ωU ≠ 0 := fun hz ↦ by rw [hz] at hx_eq; norm_num at hx_eq
  have hωα : ωU / αU = 3 * (3 * ωU - 1) / (8 * ωU) := by
    have hsub : ωU / αU = (1 + σ) * ωU / αU - (ωU ^ 2 * σ / αU) / ωU := by field_simp; ring
    rw [hsub, hx_eq, hy_eq]; field_simp; ring
  have h3ω1_ne : 3 * ωU - 1 ≠ 0 := fun hz ↦ by
    have hωα_ne : ωU / αU ≠ 0 := div_ne_zero hω_ne hα
    rw [hωα, hz] at hωα_ne; norm_num at hωα_ne
  have hα_val : αU = 8 * ωU ^ 2 / (3 * (3 * ωU - 1)) := by
    have h1 := (div_eq_div_iff hα (mul_ne_zero (by norm_num) hω_ne)).mp hωα
    rw [eq_div_iff (mul_ne_zero (by norm_num) h3ω1_ne)]; linarith
  have hσ_val : σ = 1 / (3 * ωU - 1) := by
    have hy' := hy_eq; rw [hα_val] at hy'
    have h1 : σ * (3 * ωU - 1) = 1 := by field_simp at hy'; nlinarith [pow_ne_zero 2 hω_ne]
    rw [eq_div_iff h3ω1_ne]; linarith
  have hm_89 := (abs_one_sub_mass_le_locSmoothingFactor (ωU := ωU) hh hα hσ
    pi_pi_mem_highFreqSet).trans_eq heq
  have hm_169 := (abs_one_sub_mass_le_locSmoothingFactor (ωU := ωU) hh hα hσ
    half_pi_half_pi_mem_highFreqSet).trans_eq heq
  rw [massLaplacianRatio_pi_pi] at hm_89; rw [massLaplacianRatio_half_pi_half_pi] at hm_169
  have hev89 : 1 - ωU * ((8 / 9 : ℝ) / αU) = 1 / (3 * ωU) := by
    rw [show ωU * ((8 / 9 : ℝ) / αU) = (8 / 9) * (ωU / αU) by ring, hωα]; field_simp; ring
  have hev169 : 1 - ωU * ((16 / 9 : ℝ) / αU) = 2 / (3 * ωU) - 1 := by
    rw [show ωU * ((16 / 9 : ℝ) / αU) = (16 / 9) * (ωU / αU) by ring, hωα]; field_simp; ring
  rw [hev89] at hm_89; rw [hev169] at hm_169
  have hrt3_pos := sqrt_one_third_pos
  have hrt3_lt_one := sqrt_one_third_lt_one
  have h169_lo : 1 - Real.sqrt (1 / 3) ≤ 2 / (3 * ωU) := by linarith [(abs_le.mp hm_169).1]
  have hω_pos : 0 < ωU := by
    by_contra! hω_nonpos
    have hω_neg : ωU < 0 := lt_of_le_of_ne hω_nonpos hω_ne
    linarith [div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2)
      (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) hω_neg)]
  refine ⟨?_, ?_, hα_val, hσ_val⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity)).mp ((le_abs_self _).trans hm_89)]
  · rw [le_div_iff₀ (by linarith)]
    linarith [(le_div_iff₀ (by positivity)).mp h169_lo]

/-- Concrete canonical optimal-parameter witness $(\alpha_U, \omega_U, \sigma) = (4/3, 1, 1/2)$. -/
theorem isOptimalQUzawaParams_four_thirds_one_half :
    IsOptimalQUzawaParams (4 / 3) 1 (1 / 2) := by
  rw [isOptimalQUzawaParams_def]
  have hrt3_pos := sqrt_one_third_pos
  have hrt3_lt_one := sqrt_one_third_lt_one
  have hrt3_gt_third : 1 / 3 ≤ Real.sqrt (1 / 3) := by
    have hsq : ((1 / 3 : ℝ)) ^ 2 ≤ 1 / 3 := by norm_num
    simpa using Real.sqrt_le_sqrt hsq
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
    (le_div_iff₀ (by linarith)).mpr (by linarith), by norm_num, by norm_num⟩

/-- At the canonical parameters $(\alpha_U, \omega_U, \sigma) = (4/3, 1, 1/2)$, the local smoothing
factor of $Q$-$\sigma$-Uzawa relaxation equals $\sqrt{1/3}$ for every $h \ne 0$. -/
theorem locSmoothingFactor_quzawa_witness {h : ℝ} (hh : h ≠ 0) :
    locSmoothingFactor (quzawaErrorSymbol h (4 / 3) 1 (1 / 2)) = Real.sqrt (1 / 3) :=
  IsGreatest.locSmoothingFactor_eq
    (isGreatest_highFreqEigModuli_quzawa_of_isOptimal hh isOptimalQUzawaParams_four_thirds_one_half)

/-- Over all allowable parameters `uzawaAllowableParams`, the least local smoothing factor of
$Q$-$\sigma$-Uzawa relaxation is $\sqrt{1/3}$ whenever $h \ne 0$. -/
theorem isLeast_locSmoothingFactor_quzawa_allowable {h : ℝ} (hh : h ≠ 0) :
    IsLeast
      ((fun p : ℝ × ℝ × ℝ ↦ locSmoothingFactor (quzawaErrorSymbol h p.1 p.2.1 p.2.2)) ''
        uzawaAllowableParams)
      (Real.sqrt (1 / 3)) := by
  refine ⟨⟨(4 / 3, 1, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩,
      locSmoothingFactor_quzawa_witness hh⟩, ?_⟩
  rintro _ ⟨⟨αU, ωU, σ⟩, ⟨hα, _, hσ⟩, rfl⟩
  exact sqrt_one_third_le_locSmoothingFactor_quzawa hh hα.ne' hσ.ne'

/-- Global optimal LFA smoothing factor $\mu_{\mathrm{opt},U} = \sqrt{1/3}$ of $Q$-$\sigma$-Uzawa
relaxation over all positive parameters $(\alpha_U, \omega_U, \sigma) \in
\text{uzawaAllowableParams}$ for $h \ne 0$. -/
theorem optSmoothingFactor_quzawa_allowable {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (fun p : ℝ × ℝ × ℝ ↦ quzawaErrorSymbol h p.1 p.2.1 p.2.2)
        uzawaAllowableParams =
      Real.sqrt (1 / 3) :=
  IsLeast.optSmoothingFactor_eq (isLeast_locSmoothingFactor_quzawa_allowable hh)

/-- Two-sweep error-reduction identity $\mu_{\mathrm{opt},U}^2 = 1/3$, matching one sweep of
mass-based distributive or Braess-Sarazin relaxation. -/
theorem optSmoothingFactor_quzawa_sq_eq_one_third {h : ℝ} (hh : h ≠ 0) :
    optSmoothingFactor (fun p : ℝ × ℝ × ℝ ↦ quzawaErrorSymbol h p.1 p.2.1 p.2.2)
        uzawaAllowableParams ^ 2 =
      1 / 3 := by
  rw [optSmoothingFactor_quzawa_allowable hh, Real.sq_sqrt (by norm_num)]

/-- Strict smoothing improvement of mass-based $Q$-$\sigma$-Uzawa ($\sqrt{1/3}$) over classical
weighted-Jacobi $\sigma$-Uzawa ($\sqrt{3/5}$) and squared-factor comparison $1/3 < 3/5$. -/
theorem optSmoothingFactor_quzawa_lt_sqrt_three_fifths {h : ℝ} (hh : h ≠ 0) :
    (1 / 3 : ℝ) < 3 / 5 ∧
      Real.sqrt (1 / 3) < Real.sqrt (3 / 5) ∧
      optSmoothingFactor (fun p : ℝ × ℝ × ℝ ↦ quzawaErrorSymbol h p.1 p.2.1 p.2.2)
          uzawaAllowableParams <
        Real.sqrt (3 / 5) := by
  rw [optSmoothingFactor_quzawa_allowable hh]
  have hlt : Real.sqrt (1 / 3) < Real.sqrt (3 / 5) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by norm_num, hlt, hlt⟩

end Papers.arxiv_2111_04922
