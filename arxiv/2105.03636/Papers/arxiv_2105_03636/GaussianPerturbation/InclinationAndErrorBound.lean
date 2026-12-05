module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03636.GaussianPerturbation.Correlation
public import Papers.arxiv_2105_03636.GaussianPerturbation.SmallAngle

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Deterministic UAV Inclination and Small-Angle Error Bound

This module formalizes under standard Lean axioms the deterministic UAV inclination phase
expansion, shifted-Gaussian expectation bridge, third absolute moment of zero-mean real Gaussians,
and expectation-level $O(\sigma^3)$ small-angle correlation error bound for `arXiv:2105.03636v1`.

## Main declarations

* `Papers.arxiv_2105_03636.eta1Inclined`, `eta2Inclined`, `tildePhi_add_inclination_eq`,
  `inclinedPhaseDiffPaper`, `exists_inclinedPhaseDiffPaper_ne_exact`,
  `exists_inclinedPhaseDiffPaper_ne_exact_nondegenerate`: azimuth-shifted direction-cosine
  differences, exact differential phase formula under deterministic UAV inclination plus random
  orientation perturbation, and non-degenerate physical counterexamples to the printed sign.
* `Papers.arxiv_2105_03636.integral_perturbationMeasure_shift`: shifted-Gaussian expectation
  bridge under deterministic UAV inclination $\hat{\boldsymbol{\psi}}$.
* `Papers.arxiv_2105_03636.integral_abs_pow_three_gaussianReal`,
  `integrable_sum_abs_pow_three_perturbationMeasure`,
  `norm_tildeAMatrix_sub_smallAngleExact_le`: third absolute Gaussian moment and expectation-level
  $O(\sigma^3)$ error bound between `tildeAMatrix` and `tildeAMatrixSmallAngleExact`.

## Source correspondence

* Section V.A, lines 527–547: deterministic UAV inclination $\hat{\boldsymbol{\psi}}$, shifted
  direction-cosine coefficients, shifted-Gaussian expectation law, and inclined phase expansion
  (`eta1Inclined`, `eta2Inclined`, `tildePhi_add_inclination_eq`,
  `integral_perturbationMeasure_shift`).
* Appendix A.1, lines 874–890 and 1009–1054: expectation-level $O(\sigma^3)$ justification of the
  small-angle correlation matrix (`integral_abs_pow_three_gaussianReal`,
  `norm_tildeAMatrix_sub_smallAngleExact_le`).

## Formalization Notes

* **Section V.A, lines 540–545 (`arXiv:2105.03636v1`)**:
  Under deterministic inclination $\hat{\boldsymbol{\psi}}$ plus random fluctuation $\mathbf{r}$,
  the displayed formula for $\tilde{\phi}_i - \tilde{\phi}_\ell$ writes a minus sign before
  $\frac{2\pi}{\lambda}[\cdots](x_i - x_\ell)$ instead of a plus sign (`tildePhi_add_inclination_eq`
  vs `inclinedPhaseDiffPaper`, witnessed by `exists_inclinedPhaseDiffPaper_ne_exact` and
  `exists_inclinedPhaseDiffPaper_ne_exact_nondegenerate`).
-/

public section

namespace Papers.arxiv_2105_03636

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexOrder

/-! ### Deterministic UAV Inclination and Differential Phase Expansion -/

/-- Azimuth-shifted first direction-cosine difference
$\eta_1(\hat{\psi}_z) = \cos\theta_T \cos(\phi_T - \hat{\psi}_z)
- \cos\theta_R \cos(\phi_R - \hat{\psi}_z)$ under deterministic yaw inclination $\hat{\psi}_z$. -/
noncomputable def eta1Inclined (θR φR θT φT ψHatZ : ℝ) : ℝ :=
  Real.cos θT * Real.cos (φT - ψHatZ) - Real.cos θR * Real.cos (φR - ψHatZ)

/-- Azimuth-shifted second direction-cosine difference
$\eta_2(\hat{\psi}_z) = \cos\theta_T \sin(\phi_T - \hat{\psi}_z)
- \cos\theta_R \sin(\phi_R - \hat{\psi}_z)$ under deterministic yaw inclination $\hat{\psi}_z$. -/
noncomputable def eta2Inclined (θR φR θT φT ψHatZ : ℝ) : ℝ :=
  Real.cos θT * Real.sin (φT - ψHatZ) - Real.cos θR * Real.sin (φR - ψHatZ)

/-- At zero yaw inclination $\hat{\psi}_z = 0$, `eta1Inclined` reduces to `eta1`. -/
@[simp]
theorem eta1Inclined_zero (θR φR θT φT : ℝ) :
    eta1Inclined θR φR θT φT 0 = eta1 θR φR θT φT := by
  simp [eta1Inclined, eta1_def]

/-- At zero yaw inclination $\hat{\psi}_z = 0$, `eta2Inclined` reduces to `eta2`. -/
@[simp]
theorem eta2Inclined_zero (θR φR θT φT : ℝ) :
    eta2Inclined θR φR θT φT 0 = eta2 θR φR θT φT := by
  simp [eta2Inclined, eta2_def]

/-- Exact differential phase difference $\tilde{\phi}_i(\hat{\boldsymbol{\psi}} + \mathbf{r})
- \tilde{\phi}_\ell(\hat{\boldsymbol{\psi}} + \mathbf{r})$ when the RIS exhibits deterministic
inclination $\hat{\boldsymbol{\psi}} = [\hat{\psi}_x, \hat{\psi}_y, \hat{\psi}_z]^{\mathrm{T}}$
superimposed with random fluctuation $\mathbf{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$. -/
theorem tildePhi_add_inclination_eq {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildePhi lam θR φR θT φT (ψHat + r) (cBar i) -
        tildePhi lam θR φR θT φT (ψHat + r) (cBar ℓ) =
      (2 * Real.pi / lam) *
        (((eta2Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 0) * Real.cos (r 2) -
            eta1Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 0) * Real.sin (r 2) +
            eta3 θR θT * Real.sin (ψHat 0)) * Real.cos (r 0) -
          (eta2Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 0) * Real.cos (r 2) -
            eta1Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 0) * Real.sin (r 2) -
            eta3 θR θT * Real.cos (ψHat 0)) * Real.sin (r 0)) *
          (cBar i 1 - cBar ℓ 1) +
         ((eta1Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 1) * Real.cos (r 2) +
            eta2Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 1) * Real.sin (r 2) +
            eta3 θR θT * Real.sin (ψHat 1)) * Real.cos (r 1) -
          (eta1Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 1) * Real.cos (r 2) +
            eta2Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 1) * Real.sin (r 2) -
            eta3 θR θT * Real.cos (ψHat 1)) * Real.sin (r 1)) *
          (cBar i 0 - cBar ℓ 0)) := by
  rw [tildePhi_sub_eq]
  simp only [Pi.add_apply, eta1_def, eta2_def, eta1Inclined, eta2Inclined,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  ring

/-- Displayed formula for the inclined differential phase difference as printed in the paper,
which places a minus sign instead of a plus sign before the $(x_i - x_\ell)$ contribution. -/
noncomputable def inclinedPhaseDiffPaper {N : ℕ} (lam θR φR θT φT : ℝ) (ψHat r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) : ℝ :=
  (2 * Real.pi / lam) *
    (((eta2Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 0) * Real.cos (r 2) -
        eta1Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 0) * Real.sin (r 2) +
        eta3 θR θT * Real.sin (ψHat 0)) * Real.cos (r 0) -
      (eta2Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 0) * Real.cos (r 2) -
        eta1Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 0) * Real.sin (r 2) -
        eta3 θR θT * Real.cos (ψHat 0)) * Real.sin (r 0)) *
      (cBar i 1 - cBar ℓ 1)) -
  (2 * Real.pi / lam) *
    (((eta1Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 1) * Real.cos (r 2) +
        eta2Inclined θR φR θT φT (ψHat 2) * Real.cos (ψHat 1) * Real.sin (r 2) +
        eta3 θR θT * Real.sin (ψHat 1)) * Real.cos (r 1) -
      (eta1Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 1) * Real.cos (r 2) +
        eta2Inclined θR φR θT φT (ψHat 2) * Real.sin (ψHat 1) * Real.sin (r 2) -
        eta3 θR θT * Real.cos (ψHat 1)) * Real.sin (r 1)) *
      (cBar i 0 - cBar ℓ 0))

/-- At zero inclination $\hat{\boldsymbol{\psi}} = \mathbf{0}$, `inclinedPhaseDiffPaper` negates
the $(x_i - x_\ell)$ term relative to the uninclined phase difference `tildePhi_sub_eq`. -/
theorem inclinedPhaseDiffPaper_zero_inclination {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    inclinedPhaseDiffPaper lam θR φR θT φT 0 r cBar i ℓ =
      (2 * Real.pi / lam) *
        ((eta2 θR φR θT φT * Real.cos (r 2) - eta1 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 0) + eta3 θR θT * Real.sin (r 0)) *
        (cBar i 1 - cBar ℓ 1) -
      (2 * Real.pi / lam) *
        ((eta1 θR φR θT φT * Real.cos (r 2) + eta2 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 1) + eta3 θR θT * Real.sin (r 1)) *
        (cBar i 0 - cBar ℓ 0) := by
  unfold inclinedPhaseDiffPaper
  simp only [Pi.zero_apply, eta1Inclined_zero, eta2Inclined_zero, Real.cos_zero, Real.sin_zero]
  ring

/-- Concrete non-degenerate physical counterexample (`0 < lam`, `ψHat = 0`, `r = 0`, `eta1 ≠ 0`,
`cBar 0 0 ≠ cBar 1 0`) showing that `inclinedPhaseDiffPaper` differs from the exact inclined
differential phase difference. -/
theorem exists_inclinedPhaseDiffPaper_ne_exact :
    ∃ (lam θR φR θT φT : ℝ) (ψHat r : Fin 3 → ℝ) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ ψHat = 0 ∧ r = 0 ∧
      eta1 θR φR θT φT ≠ 0 ∧ cBar 0 0 ≠ cBar 1 0 ∧
      inclinedPhaseDiffPaper lam θR φR θT φT ψHat r cBar 0 1 ≠
        tildePhi lam θR φR θT φT (ψHat + r) (cBar 0) -
          tildePhi lam θR φR θT φT (ψHat + r) (cBar 1) := by
  refine ⟨2 * Real.pi, 0, Real.pi, 0, 0, 0, 0, ![![1, 0], ![0, 0]],
    by positivity, rfl, rfl, ?_, by simp, ?_⟩
  · simp [eta1_def, Real.cos_zero, Real.cos_pi]
  · rw [inclinedPhaseDiffPaper_zero_inclination, zero_add, tildePhi_sub_eq,
      div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simp [eta1_def, eta2_def, Real.cos_zero, Real.cos_pi, Real.sin_zero]
    norm_num

/-- Non-degenerate physical counterexample with strictly nonzero inclination
$\hat{\boldsymbol{\psi}} \neq \mathbf{0}$, strictly nonzero orientation perturbation
$\mathbf{r} \neq \mathbf{0}$, strictly positive wavelength $\lambda > 0$, strictly physical
elevation angles $0 < \theta_R < \pi/2$ and $-\pi/2 < \theta_T < 0$, and distinct RIS elements
$x_0 \neq x_1$ showing that `inclinedPhaseDiffPaper` differs from the exact inclined differential
phase difference. -/
theorem exists_inclinedPhaseDiffPaper_ne_exact_nondegenerate :
    ∃ (lam θR φR θT φT : ℝ) (ψHat r : Fin 3 → ℝ) (cBar : Fin 2 → Fin 2 → ℝ),
      0 < lam ∧ 0 < θR ∧ θR < Real.pi / 2 ∧ -(Real.pi / 2) < θT ∧ θT < 0 ∧
      ψHat ≠ 0 ∧ r ≠ 0 ∧ cBar 0 0 ≠ cBar 1 0 ∧
      inclinedPhaseDiffPaper lam θR φR θT φT ψHat r cBar 0 1 ≠
        tildePhi lam θR φR θT φT (ψHat + r) (cBar 0) -
          tildePhi lam θR φR θT φT (ψHat + r) (cBar 1) := by
  let ψHat : Fin 3 → ℝ := ![Real.pi / 6, 0, 0]
  let r : Fin 3 → ℝ := ![Real.pi / 6, 0, 0]
  let cBar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
  refine ⟨2 * Real.pi, Real.pi / 4, Real.pi, -(Real.pi / 4), 0, ψHat, r, cBar,
    by positivity, by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_, ?_, by simp [cBar], ?_⟩
  · intro h; have h0 := congrFun h 0
    simp only [ψHat, Matrix.cons_val_zero, Pi.zero_apply] at h0; linarith [Real.pi_pos]
  · intro h; have h0 := congrFun h 0
    simp only [r, Matrix.cons_val_zero, Pi.zero_apply] at h0; linarith [Real.pi_pos]
  · have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have heta1 : eta1Inclined (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 (ψHat 2) = √2 := by
      rw [show ψHat 2 = 0 by simp [ψHat], eta1Inclined_zero, eta1_def]
      simp only [Real.cos_neg, Real.cos_pi_div_four, Real.cos_zero, Real.cos_pi, mul_one,
        mul_neg_one, sub_neg_eq_add]; ring
    have hexact :
        tildePhi (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 (ψHat + r) (cBar 0) -
          tildePhi (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0 (ψHat + r) (cBar 1) =
        √2 := by
      rw [tildePhi_add_inclination_eq, div_self hpi, heta1]; simp [ψHat, r, cBar]
    have hpaper :
        inclinedPhaseDiffPaper (2 * Real.pi) (Real.pi / 4) Real.pi (-(Real.pi / 4)) 0
          ψHat r cBar 0 1 = -√2 := by
      unfold inclinedPhaseDiffPaper; rw [div_self hpi, heta1]; simp [ψHat, r, cBar]
    rw [hpaper, hexact]; intro h; have hpos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two; linarith

/-- Shifted-Gaussian expectation bridge for deterministic UAV inclination $\hat{\boldsymbol{\psi}}$:
integrating `f (ψHat + r)` against `perturbationMeasure σSq` equals integrating `f` against the
shifted independent product Gaussian law `Measure.pi fun k ↦ gaussianReal (ψHat k) (σSq k)`. -/
theorem integral_perturbationMeasure_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψHat : Fin 3 → ℝ) (σSq : Fin 3 → ℝ≥0) {f : (Fin 3 → ℝ) → E}
    (hf : Continuous f) (hbound : ∃ C, ∀ r, ‖f r‖ ≤ C) :
    ∫ r, f (ψHat + r) ∂(perturbationMeasure σSq) =
      ∫ r, f r ∂(Measure.pi fun k ↦ gaussianReal (ψHat k) (σSq k)) := by
  rcases hbound with ⟨C, hC⟩
  have hmap :
      Measure.map (fun r : Fin 3 → ℝ ↦ ψHat + r) (perturbationMeasure σSq) =
        Measure.pi fun k ↦ gaussianReal (ψHat k) (σSq k) := by
    rw [perturbationMeasure_def]
    have hfun : (fun r : Fin 3 → ℝ ↦ ψHat + r) = (fun r k ↦ r k + ψHat k) := by
      ext r k
      exact add_comm (ψHat k) (r k)
    rw [hfun, Measure.pi_map_pi
      (f := fun k (x : ℝ) ↦ x + ψHat k)
      (fun k ↦ (measurable_id.add_const (ψHat k)).aemeasurable)]
    congr 1
    funext k
    rw [gaussianReal_map_add_const, zero_add]
  have hint : Integrable f (Measure.pi fun k ↦ gaussianReal (ψHat k) (σSq k)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [← hmap]
  exact (MeasureTheory.integral_map
    ((continuous_const.add continuous_id).measurable.aemeasurable :
      AEMeasurable (fun r : Fin 3 → ℝ ↦ ψHat + r) (perturbationMeasure σSq))
    (hmap ▸ hint).aestronglyMeasurable).symm

/-! ### Expectation-Level $O(\sigma^3)$ Small-Angle Error Bound -/

/-- Integrability of $|\psi|^3$ under any zero-mean real Gaussian measure `gaussianReal 0 v`. -/
theorem integrable_abs_pow_three_gaussianReal (v : ℝ≥0) :
    Integrable (fun ψ : ℝ ↦ |ψ| ^ 3) (gaussianReal 0 v) := by
  have h3 : Integrable (fun ψ : ℝ ↦ ‖(id : ℝ → ℝ) ψ‖ ^ 3) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_pow (by norm_num)
  simpa [Real.norm_eq_abs] using h3

private lemma integral_Ioi_cube_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ ψ in Set.Ioi 0, ψ ^ 3 * gaussianPDFReal 0 v ψ =
      Real.sqrt (2 / Real.pi) * Real.sqrt (v : ℝ) ^ 3 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  let g : ℝ → ℝ := fun ψ ↦
    -c * ((v : ℝ) * ψ ^ 2 + 2 * (v : ℝ) ^ 2) * Real.exp (-ψ ^ 2 / (2 * (v : ℝ)))
  have hderiv : ∀ ψ ∈ Set.Ici (0 : ℝ), HasDerivAt g (ψ ^ 3 * gaussianPDFReal 0 v ψ) ψ :=
    fun ψ _ ↦ by
      have hpoly := (((hasDerivAt_pow 2 ψ).const_mul (v : ℝ)).add_const
        (2 * (v : ℝ) ^ 2)).const_mul (-c)
      convert hpoly.mul ((hasDerivAt_pow 2 ψ).neg.div_const (2 * (v : ℝ))).exp using 1
      rw [gaussianPDFReal, sub_zero]; dsimp [c]; field_simp [hv_pos.ne']; ring
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun ψ : ℝ ↦ ψ ^ 2) Filter.atTop Filter.atTop := by
      simp only [sq]; exact Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
    have hdiv := hsq.atTop_div_const (by positivity : 0 < 2 * (v : ℝ))
    have hcomb := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv).const_mul
      (-2 * c * (v : ℝ) ^ 2) |>.add ((Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp hdiv)).const_mul (-2 * c * (v : ℝ) ^ 2))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' (Filter.Eventually.of_forall fun ψ ↦ ?_)
    dsimp [g]; rw [show -(ψ ^ 2 / (2 * (v : ℝ))) = -ψ ^ 2 / (2 * (v : ℝ)) by ring]
    field_simp [hv_pos.ne']; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun ψ hψ ↦ mul_nonneg (pow_nonneg hψ.out.le 3) (gaussianPDFReal_nonneg 0 v ψ)) htend,
    show (0 : ℝ) - g 0 = 2 * c * (v : ℝ) ^ 2 by dsimp [g]; simp [Real.exp_zero]; ring]
  dsimp [c]
  have hv_sq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  have hnum : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  have hden : √(2 * Real.pi * (v : ℝ)) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (v : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_div (by positivity), hden]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hvne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  calc
    2 * (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (v : ℝ))⁻¹ * (v : ℝ) ^ 2
      = (Real.sqrt 2 ^ 2 * (Real.sqrt (v : ℝ) ^ 2) ^ 2) /
          (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (v : ℝ)) := by rw [← hnum, hv_sq]; ring
    _ = (Real.sqrt 2 / Real.sqrt Real.pi) * Real.sqrt (v : ℝ) ^ 3 := by
        field_simp [h2ne, hpine, hvne]

/-- Exact closed-form third absolute moment of a zero-mean real Gaussian distribution:
$\mathbb{E}_{\psi \sim \mathcal{N}(0, v)}[|\psi|^3] = 2 \sqrt{2 / \pi} \, v^{3/2}$. -/
theorem integral_abs_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ ψ : ℝ, |ψ| ^ 3 ∂(gaussianReal 0 v) =
      2 * Real.sqrt (2 / Real.pi) * Real.sqrt (v : ℝ) ^ 3 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [integral_gaussianReal_eq_integral_smul hv]; simp_rw [smul_eq_mul]
    have hint : Integrable (fun ψ : ℝ ↦ gaussianPDFReal 0 v ψ * |ψ| ^ 3) := by
      have h := integrable_abs_pow_three_gaussianReal v
      rw [gaussianReal_of_var_ne_zero 0 hv,
        integrable_withDensity_iff (measurable_gaussianPDF 0 v)
          (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h
      simpa [mul_comm] using h
    have hpos :
        ∫ ψ in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v ψ * |ψ| ^ 3 =
          Real.sqrt (2 / Real.pi) * Real.sqrt (v : ℝ) ^ 3 := by
      rw [← integral_Ioi_cube_mul_gaussianPDFReal hv]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ψ hψ ↦ by
        rw [abs_of_pos hψ, mul_comm]
    have hneg :
        ∫ ψ in (Set.Ioi (0 : ℝ))ᶜ, gaussianPDFReal 0 v ψ * |ψ| ^ 3 =
          Real.sqrt (2 / Real.pi) * Real.sqrt (v : ℝ) ^ 3 := by
      have hsub := integral_comp_neg_Ioi (0 : ℝ) (fun ψ : ℝ ↦ gaussianPDFReal 0 v ψ * |ψ| ^ 3)
      rw [neg_zero] at hsub
      rw [Set.compl_Ioi, ← hsub, ← integral_Ioi_cube_mul_gaussianPDFReal hv]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ψ hψ ↦ by
        have hpdf : gaussianPDFReal 0 v (-ψ) = gaussianPDFReal 0 v ψ := by simp [gaussianPDFReal]
        rw [hpdf, abs_neg, abs_of_pos hψ, mul_comm]
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint, hpos, hneg]; ring

private lemma sum_three_abs_cube_le (a b c : ℝ) :
    (|a| + |b| + |c|) ^ 3 ≤ 9 * (|a| ^ 3 + |b| ^ 3 + |c| ^ 3) := by
  have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|c| - |a|)]

private lemma integrable_coord_abs_cube (σSq : Fin 3 → ℝ≥0) (k : Fin 3) :
    Integrable (fun r : Fin 3 → ℝ ↦ |r k| ^ 3) (perturbationMeasure σSq) := by
  rw [perturbationMeasure_def]
  exact MeasureTheory.integrable_comp_eval
    (μ := fun j : Fin 3 ↦ gaussianReal 0 (σSq j)) (integrable_abs_pow_three_gaussianReal (σSq k))

/-- Integrability of $(|\psi_x| + |\psi_y| + |\psi_z|)^3$ under the three-axis Gaussian
perturbation distribution `perturbationMeasure σSq`. -/
theorem integrable_sum_abs_pow_three_perturbationMeasure (σSq : Fin 3 → ℝ≥0) :
    Integrable (fun r : Fin 3 → ℝ ↦ (|r 0| + |r 1| + |r 2|) ^ 3) (perturbationMeasure σSq) := by
  have hmeas : AEStronglyMeasurable (fun r : Fin 3 → ℝ ↦ (|r 0| + |r 1| + |r 2|) ^ 3)
      (perturbationMeasure σSq) := by
    have hcont : Continuous (fun r : Fin 3 → ℝ ↦ (|r 0| + |r 1| + |r 2|) ^ 3) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hsum := (((integrable_coord_abs_cube σSq 0).add (integrable_coord_abs_cube σSq 1)).add
    (integrable_coord_abs_cube σSq 2)).const_mul 9
  refine Integrable.mono' hsum hmeas (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact sum_three_abs_cube_le (r 0) (r 1) (r 2)

private lemma integrable_cexp_of_continuous {φ : (Fin 3 → ℝ) → ℝ} (hφ : Continuous φ)
    (σSq : Fin 3 → ℝ≥0) :
    Integrable (fun r ↦ Complex.exp (Complex.I * (φ r : ℂ))) (perturbationMeasure σSq) := by
  have hcont : Continuous (fun r ↦ Complex.exp (Complex.I * (φ r : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

/-- Expectation-level $O(\sigma^3)$ small-angle correlation error bound: for all wavelengths
$\lambda \neq 0$, propagation angles, variance vectors $\boldsymbol{\sigma}^2$, RIS element
coordinates $\overline{\mathbf{c}}$, and matrix indices $(i, \ell)$,
$\big|[\widetilde{\mathbf{A}}]_{i\ell} - [\widetilde{\mathbf{A}}_{\mathrm{small}}]_{i\ell}\big|
\le 18 \sqrt{2/\pi}\, C_{i\ell} (\sigma_x^3 + \sigma_y^3 + \sigma_z^3)$. -/
theorem norm_tildeAMatrix_sub_smallAngleExact_le {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    ‖tildeAMatrix lam θR φR θT φT σSq cBar i ℓ -
        tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ‖ ≤
      smallAngleRemainderConst lam θR φR θT φT cBar i ℓ *
        (9 * (2 * Real.sqrt (2 / Real.pi)) *
          (Real.sqrt (σSq 0 : ℝ) ^ 3 + Real.sqrt (σSq 1 : ℝ) ^ 3 +
            Real.sqrt (σSq 2 : ℝ) ^ 3)) := by
  have hg_cont :
      Continuous (fun r : Fin 3 → ℝ ↦ tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ) := by
    simp_rw [tildePhiSubSmallAngle_eq_sum_axes]; fun_prop
  have hf_int := integrable_cexp_of_continuous ((continuous_tildePhi lam θR φR θT φT (cBar i)).sub
    (continuous_tildePhi lam θR φR θT φT (cBar ℓ))) σSq
  have hg_int := integrable_cexp_of_continuous hg_cont σSq
  have hdiff :
      tildeAMatrix lam θR φR θT φT σSq cBar i ℓ -
          tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ =
        ∫ r, (Complex.exp (Complex.I * ((tildePhi lam θR φR θT φT r (cBar i) -
              tildePhi lam θR φR θT φT r (cBar ℓ) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (tildePhiSubSmallAngle lam θR φR θT φT r cBar i ℓ : ℂ)))
          ∂(perturbationMeasure σSq) := by
    rw [tildeAMatrix_apply, ← integral_cexp_tildePhiSubSmallAngle]
    simpa [Complex.ofReal_sub] using (MeasureTheory.integral_sub hf_int hg_int).symm
  have hc0 := integrable_coord_abs_cube σSq 0
  have hc1 := integrable_coord_abs_cube σSq 1
  have hc2 := integrable_coord_abs_cube σSq 2
  have heval_k : ∀ k : Fin 3,
      ∫ r : Fin 3 → ℝ, |r k| ^ 3 ∂(perturbationMeasure σSq) =
        2 * Real.sqrt (2 / Real.pi) * Real.sqrt (σSq k : ℝ) ^ 3 := fun k ↦ by
    rw [perturbationMeasure_def, MeasureTheory.integral_comp_eval
      (μ := fun j : Fin 3 ↦ gaussianReal 0 (σSq j))
      (by fun_prop : AEStronglyMeasurable (fun ψ : ℝ ↦ |ψ| ^ 3) (gaussianReal 0 (σSq k))),
      integral_abs_pow_three_gaussianReal]
  have hpoly_val :
      ∫ r, 9 * (|r 0| ^ 3 + |r 1| ^ 3 + |r 2| ^ 3) ∂(perturbationMeasure σSq) =
        9 * (2 * Real.sqrt (2 / Real.pi)) *
          (Real.sqrt (σSq 0 : ℝ) ^ 3 + Real.sqrt (σSq 1 : ℝ) ^ 3 +
            Real.sqrt (σSq 2 : ℝ) ^ 3) := by
    have hc01 :
        Integrable (fun r : Fin 3 → ℝ ↦ |r 0| ^ 3 + |r 1| ^ 3) (perturbationMeasure σSq) :=
      hc0.add hc1
    rw [integral_const_mul 9 (fun r : Fin 3 → ℝ ↦ |r 0| ^ 3 + |r 1| ^ 3 + |r 2| ^ 3),
      MeasureTheory.integral_add hc01 hc2, MeasureTheory.integral_add hc0 hc1,
      heval_k 0, heval_k 1, heval_k 2]
    ring
  have hnorm_le :
      ‖tildeAMatrix lam θR φR θT φT σSq cBar i ℓ -
          tildeAMatrixSmallAngleExact lam θR φR θT φT σSq cBar i ℓ‖ ≤
        smallAngleRemainderConst lam θR φR θT φT cBar i ℓ *
          ∫ r, (|r 0| + |r 1| + |r 2|) ^ 3 ∂(perturbationMeasure σSq) := by
    rw [hdiff, ← integral_const_mul]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_sum_abs_pow_three_perturbationMeasure σSq).const_mul _)
        (Filter.Eventually.of_forall fun r ↦
          norm_cexp_tildePhi_sub_cexp_smallAngle_le lam θR φR θT φT r cBar i ℓ))
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left
    ((MeasureTheory.integral_mono (integrable_sum_abs_pow_three_perturbationMeasure σSq)
      (((hc0.add hc1).add hc2).const_mul 9) fun r ↦ sum_three_abs_cube_le (r 0) (r 1) (r 2)
      ).trans_eq hpoly_val)
    (smallAngleRemainderConst_nonneg lam θR φR θT φT cBar i ℓ))

end Papers.arxiv_2105_03636
