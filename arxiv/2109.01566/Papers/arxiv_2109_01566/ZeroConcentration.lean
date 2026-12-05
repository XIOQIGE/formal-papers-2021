module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01566.KKTConditions
public import Papers.arxiv_2109_01566.OscillationAndTijdeman

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zero-Concentration Region and Average-Power Secrecy-Capacity Upper Bound

This module formalizes the average-power secrecy-capacity upper bound $\bar{C}_s$, the quadratic
lower bound on the auxiliary KKT log-ratio function $g(y)$, and the zero-concentration radius $R$ on
which all real zeros of $g(\cdot) + \kappa_1$ concentrate from Section II and Section III-A
(Lemma 2) of
Barletta and Dytso, *Scalar Gaussian Wiretap Channel: Properties of the Support Size of the
Secrecy-Capacity-Achieving Distribution* (`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.avgPowerSecrecyCapacityBound`,
  `Papers.arxiv_2109_01566.kktThresholdKappa1`,
  `Papers.arxiv_2109_01566.radiusCoeffD1`,
  `Papers.arxiv_2109_01566.radiusConstD2`,
  `Papers.arxiv_2109_01566.radiusConstD2Bar`,
  `Papers.arxiv_2109_01566.zeroConcentrationRadius`: average-power secrecy-capacity bound
  $\bar{C}_s$, KKT constant $\kappa_1$, and zero-concentration radius parameters $d_1, d_2,
  \bar{d}_2, R$.
- `Papers.arxiv_2109_01566.inv_integral_sq_add_le_gaussianSmoothedFisherInfo`,
  `Papers.arxiv_2109_01566.secrecyRate_le_avgPowerSecrecyCapacityBound_of_integral_sq_le`,
  `Papers.arxiv_2109_01566.secrecyRate_le_avgPowerSecrecyCapacityBound`,
  `Papers.arxiv_2109_01566.secrecyCapacity_le_avgPowerSecrecyCapacityBound`,
  `Papers.arxiv_2109_01566.secrecyCapacity_nonneg`,
  `Papers.arxiv_2109_01566.radiusConstD2_le_radiusConstD2Bar`: Fisher-information Cramér–Rao
  lower bound, de Bruijn monotonicity proof of $C_s \le \bar{C}_s$, and $d_2 \le \bar{d}_2$.
- `Papers.arxiv_2109_01566.wiretapOutputPDF_le_gaussianPDF_abs_sub`,
  `Papers.arxiv_2109_01566.auxFunctionG_ge_quadratic`,
  `Papers.arxiv_2109_01566.auxFunctionG_add_kktThresholdKappa1_ge_quadratic`,
  `Papers.arxiv_2109_01566.auxFunctionG_add_kktThresholdKappa1_ge_global`,
  `Papers.arxiv_2109_01566.auxFunctionG_add_kktThresholdKappa1_pos_of_le_abs`,
  `Papers.arxiv_2109_01566.zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc`:
  quadratic lower bound on $g(y) + \kappa_1$ and zero concentration on $[-R, R]$.

## Source correspondence

- `arxiv.tex`, Section II, Theorem 1 (`\label{thm:Main_Results}`,
  lines 306–320) and Section III-A, Lemma 2 (`\label{Lem:boundedsupport}`, lines 332–391):
  `avgPowerSecrecyCapacityBound` (eq. `\label{eq:Expression_Cs_power_G_Wire}`),
  `kktThresholdKappa1` (line 312), `radiusCoeffD1` (line 351), `radiusConstD2`, `radiusConstD2Bar`
  (line 352), `zeroConcentrationRadius` (line 313, eq. `\label{eq:Bound_on_R}`),
  `secrecyCapacity_le_avgPowerSecrecyCapacityBound` (line 338),
  `wiretapOutputPDF_le_gaussianPDF_abs_sub` (eq. (35), line 375),
  `auxFunctionG_ge_quadratic` (eq. `\label{eq:maxdistance}`),
  `auxFunctionG_add_kktThresholdKappa1_ge_quadratic` (eq. (36), line 380),
  `zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc` (eq. (22), lines 342–344).

## Formalization Notes

None in the scope of this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology BigOperators

namespace Papers.arxiv_2109_01566

/-! ### 1. Constants and Average-Power Secrecy-Capacity Upper Bound -/

section AveragePowerBound

/-- Secrecy capacity $\bar{C}_s = \frac{1}{2}\log\left(\frac{1 + A^2 / \sigma_1^2}{1 + A^2 /
\sigma_2^2}\right)$ of the scalar Gaussian wiretap channel under an average power constraint
$\mathbb{E}[X^2] \le A^2$. -/
@[expose] noncomputable def avgPowerSecrecyCapacityBound (σ₁ σ₂ A : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2))

/-- Definitional unfolding of `avgPowerSecrecyCapacityBound`. -/
lemma avgPowerSecrecyCapacityBound_def (σ₁ σ₂ A : ℝ) :
    avgPowerSecrecyCapacityBound σ₁ σ₂ A =
      (1 / 2) * Real.log ((1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2)) := rfl

/-- Threshold constant $\kappa_1 = \log(\sigma_2 / \sigma_1) - C_s(\sigma_1, \sigma_2, A)$ shifting
the auxiliary log-ratio expectation $g(y)$ in the KKT integral transform. -/
@[expose] noncomputable def kktThresholdKappa1 (σ₁ σ₂ A : ℝ) : ℝ :=
  Real.log (σ₂ / σ₁) - secrecyCapacity σ₁ σ₂ A

/-- Definitional unfolding of `kktThresholdKappa1`. -/
lemma kktThresholdKappa1_def (σ₁ σ₂ A : ℝ) :
    kktThresholdKappa1 σ₁ σ₂ A = Real.log (σ₂ / σ₁) - secrecyCapacity σ₁ σ₂ A := rfl

/-- Linear amplitude coefficient $d_1 = \frac{\sigma_2 + \sigma_1}{\sigma_2 - \sigma_1}$ in the
zero-concentration radius $R = A d_1 + d_2$. -/
@[expose] noncomputable def radiusCoeffD1 (σ₁ σ₂ : ℝ) : ℝ :=
  (σ₂ + σ₁) / (σ₂ - σ₁)

/-- Definitional unfolding of `radiusCoeffD1`. -/
lemma radiusCoeffD1_def (σ₁ σ₂ : ℝ) :
    radiusCoeffD1 σ₁ σ₂ = (σ₂ + σ₁) / (σ₂ - σ₁) := rfl

/-- Constant term $d_2 = \sqrt{\frac{(\sigma_2^2 - \sigma_1^2) / \sigma_2^2 + 2 C_s}{1 / \sigma_1^2
- 1 / \sigma_2^2}}$ in the zero-concentration radius $R = A d_1 + d_2$. -/
@[expose] noncomputable def radiusConstD2 (σ₁ σ₂ A : ℝ) : ℝ :=
  Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * secrecyCapacity σ₁ σ₂ A) /
    (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2))

/-- Definitional unfolding of `radiusConstD2`. -/
lemma radiusConstD2_def (σ₁ σ₂ A : ℝ) :
    radiusConstD2 σ₁ σ₂ A =
      Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * secrecyCapacity σ₁ σ₂ A) /
        (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2)) := rfl

/-- Explicit upper bound $\bar{d}_2 = \sqrt{\frac{(\sigma_2^2 - \sigma_1^2) / \sigma_2^2 + 2
\bar{C}_s}{1 / \sigma_1^2 - 1 / \sigma_2^2}}$ on `radiusConstD2` obtained by replacing $C_s$ with
$\bar{C}_s$. -/
@[expose] noncomputable def radiusConstD2Bar (σ₁ σ₂ A : ℝ) : ℝ :=
  Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * avgPowerSecrecyCapacityBound σ₁ σ₂ A) /
    (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2))

/-- Definitional unfolding of `radiusConstD2Bar`. -/
lemma radiusConstD2Bar_def (σ₁ σ₂ A : ℝ) :
    radiusConstD2Bar σ₁ σ₂ A =
      Real.sqrt (((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * avgPowerSecrecyCapacityBound σ₁ σ₂ A) /
        (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2)) := rfl

/-- Zero-concentration radius $R(\sigma_1, \sigma_2, A) = A d_1 + d_2$ bounding the region
$[-R, R]$ on which all real zeros of $g(\cdot) + \kappa_1$ lie. -/
@[expose] noncomputable def zeroConcentrationRadius (σ₁ σ₂ A : ℝ) : ℝ :=
  A * radiusCoeffD1 σ₁ σ₂ + radiusConstD2 σ₁ σ₂ A

/-- Definitional unfolding of `zeroConcentrationRadius`. -/
lemma zeroConcentrationRadius_def (σ₁ σ₂ A : ℝ) :
    zeroConcentrationRadius σ₁ σ₂ A = A * radiusCoeffD1 σ₁ σ₂ + radiusConstD2 σ₁ σ₂ A := rfl

/-- For $0 < \sigma_1 < \sigma_2$, the coefficient $d_1 = (\sigma_2 + \sigma_1) / (\sigma_2 -
\sigma_1)$ satisfies $1 < d_1$. -/
lemma one_lt_radiusCoeffD1 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    1 < radiusCoeffD1 σ₁ σ₂ := by
  rw [radiusCoeffD1_def, one_lt_div (sub_pos.mpr hσ₁₂)]; linarith

/-- Nonnegativity of `radiusConstD2`. -/
lemma radiusConstD2_nonneg (σ₁ σ₂ A : ℝ) : 0 ≤ radiusConstD2 σ₁ σ₂ A :=
  Real.sqrt_nonneg _

/-- Cramér–Rao Fisher-information lower bound for the Gaussian-smoothed density: for any
probability measure $P_X$ with finite second moment (`MemLp id 2 P_X`) and $\tau > 0$,
$((\int x^2\,\mathrm{d}P_X(x)) + \tau)^{-1} \le J_{P_X}(\tau)$. -/
theorem inv_integral_sq_add_le_gaussianSmoothedFisherInfo (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {τ : ℝ} (hτ : 0 < τ) :
    1 / ((∫ x, x ^ 2 ∂P_X) + τ) ≤ ProbabilityTheory.gaussianSmoothedFisherInfo P_X τ := by
  set m₂ := ∫ x, x ^ 2 ∂P_X
  have hm₂ : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hmτ : 0 < m₂ + τ := by linarith
  set c := 1 / (m₂ + τ)
  have h1 := ProbabilityTheory.integrable_gaussianSmoothedFisherInfo P_X hτ
  have h2 : Integrable (fun y ↦ 2 * c * (y * deriv (gaussianSmoothedPDF P_X τ) y)) volume :=
    (ProbabilityTheory.integrable_mul_deriv_gaussianSmoothedPDF P_X hX hτ).const_mul (2 * c)
  have h3 : Integrable (fun y ↦ c ^ 2 * (y ^ 2 * gaussianSmoothedPDF P_X τ y)) volume :=
    (ProbabilityTheory.integrable_sq_mul_gaussianSmoothedPDF P_X hX hτ).const_mul (c ^ 2)
  have h12 : Integrable (fun y ↦
      (deriv (gaussianSmoothedPDF P_X τ) y) ^ 2 / gaussianSmoothedPDF P_X τ y +
        2 * c * (y * deriv (gaussianSmoothedPDF P_X τ) y)) volume := h1.add h2
  have h_nn : 0 ≤ ∫ y, (((deriv (gaussianSmoothedPDF P_X τ) y) ^ 2 / gaussianSmoothedPDF P_X τ y +
      2 * c * (y * deriv (gaussianSmoothedPDF P_X τ) y)) +
      c ^ 2 * (y ^ 2 * gaussianSmoothedPDF P_X τ y)) := by
    refine integral_nonneg fun y ↦ ?_
    have hq : 0 < gaussianSmoothedPDF P_X τ y := gaussianSmoothedPDF_pos P_X hτ y
    have hid : ((deriv (gaussianSmoothedPDF P_X τ) y) ^ 2 / gaussianSmoothedPDF P_X τ y +
        2 * c * (y * deriv (gaussianSmoothedPDF P_X τ) y)) +
        c ^ 2 * (y ^ 2 * gaussianSmoothedPDF P_X τ y) =
        (deriv (gaussianSmoothedPDF P_X τ) y + c * y * gaussianSmoothedPDF P_X τ y) ^ 2 /
          gaussianSmoothedPDF P_X τ y := by
      field_simp [hq.ne']; ring
    rw [hid]; exact div_nonneg (sq_nonneg _) hq.le
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    ← gaussianSmoothedFisherInfo_def,
    ProbabilityTheory.integral_mul_deriv_gaussianSmoothedPDF_eq_neg_one P_X hX hτ,
    ProbabilityTheory.integral_sq_mul_gaussianSmoothedPDF P_X hX hτ] at h_nn
  have h_cancel : 2 * c * (-1) + c ^ 2 * (m₂ + τ) = -c := by
    dsimp [c]; field_simp [hmτ.ne']; ring
  linarith

/-- If $\int x^2\,\mathrm{d}P_X(x) \le A^2$ and $\tau > 0$, the Gaussian-smoothed Fisher
information satisfies $(A^2 + \tau)^{-1} \le J_{P_X}(\tau)$. -/
lemma inv_sq_add_le_gaussianSmoothedFisherInfo (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {A τ : ℝ} (h_sq : ∫ x, x ^ 2 ∂P_X ≤ A ^ 2) (hτ : 0 < τ) :
    1 / (A ^ 2 + τ) ≤ ProbabilityTheory.gaussianSmoothedFisherInfo P_X τ := by
  have hm₂ : 0 ≤ ∫ x, x ^ 2 ∂P_X := integral_nonneg fun _ ↦ sq_nonneg _
  exact (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans
    (inv_integral_sq_add_le_gaussianSmoothedFisherInfo P_X hX hτ)

/-- Under an average power constraint $\int x^2\,\mathrm{d}P_X(x) \le A^2$ and $0 < \sigma_1 \le
\sigma_2$, the wiretap secrecy rate is bounded above by $\bar{C}_s(\sigma_1, \sigma_2, A)$. -/
theorem secrecyRate_le_avgPowerSecrecyCapacityBound_of_integral_sq_le (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ₁ σ₂ A : ℝ}
    (h_sq : ∫ x, x ^ 2 ∂P_X ≤ A ^ 2) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) :
    secrecyRate P_X σ₁ σ₂ ≤ avgPowerSecrecyCapacityBound σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  set Φ : ℝ → ℝ := fun τ ↦
    ProbabilityTheory.gaussianSmoothedNegentropy P_X τ + (1 / 2) * Real.log (A ^ 2 + τ)
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ
      (-(1 / 2 : ℝ) * ProbabilityTheory.gaussianSmoothedFisherInfo P_X τ +
        (1 / 2 : ℝ) * (1 / (A ^ 2 + τ))) τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := hτ
    have hAτ : 0 < A ^ 2 + τ := by positivity
    have hlog : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log (A ^ 2 + s))
        ((1 / 2 : ℝ) * (1 / (A ^ 2 + τ))) τ := by
      have h1 : HasDerivAt (fun s ↦ A ^ 2 + s) 1 τ := (hasDerivAt_id τ).const_add (A ^ 2)
      exact ((h1.log hAτ.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (ProbabilityTheory.hasDerivAt_gaussianSmoothedNegentropy P_X hX hτ_pos).add hlog
  have hanti : AntitoneOn Φ (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := interior_subset hτ
    rw [(hderiv τ hτ_pos).deriv]
    linarith [inv_sq_add_le_gaussianSmoothedFisherInfo P_X hX h_sq hτ_pos]
  have hτ_le : σ₁ ^ 2 ≤ σ₂ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂])
  have hΦ_le := hanti (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂) hτ_le
  dsimp only [Φ] at hΦ_le
  have h1 : 0 < A ^ 2 + σ₁ ^ 2 := by positivity
  have h2 : 0 < A ^ 2 + σ₂ ^ 2 := by positivity
  have hlog_id : (1 / 2 : ℝ) * Real.log (A ^ 2 + σ₁ ^ 2) -
      (1 / 2 : ℝ) * Real.log (A ^ 2 + σ₂ ^ 2) + Real.log (σ₂ / σ₁) =
      avgPowerSecrecyCapacityBound σ₁ σ₂ A := by
    rw [avgPowerSecrecyCapacityBound_def,
      show (1 + A ^ 2 / σ₁ ^ 2) / (1 + A ^ 2 / σ₂ ^ 2) =
        ((A ^ 2 + σ₁ ^ 2) / (A ^ 2 + σ₂ ^ 2)) * (σ₂ / σ₁) ^ 2 by
        field_simp [hσ₁.ne', hσ₂.ne', h2.ne']; ring,
      Real.log_mul (div_pos h1 h2).ne' (sq_pos_of_pos (div_pos hσ₂ hσ₁)).ne',
      Real.log_div h1.ne' h2.ne', Real.log_pow]; push_cast; ring
  rw [secrecyRate_eq_negentropy_sub_add_log P_X hX hσ₁ hσ₂]
  linarith

/-- For any amplitude-constrained input distribution $P_X$ ($|X| \le A$) and $0 < \sigma_1 \le
\sigma_2$, the secrecy rate satisfies $R_s(P_X) \le \bar{C}_s(\sigma_1, \sigma_2, A)$. -/
theorem secrecyRate_le_avgPowerSecrecyCapacityBound {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) :
    secrecyRate P_X σ₁ σ₂ ≤ avgPowerSecrecyCapacityBound σ₁ σ₂ A := by
  have := hP.1
  exact secrecyRate_le_avgPowerSecrecyCapacityBound_of_integral_sq_le P_X hP.memLp_id_two
    hP.integral_sq_le hσ₁ hσ₁₂

/-- Average-power upper bound $C_s(\sigma_1, \sigma_2, A) \le \bar{C}_s(\sigma_1, \sigma_2, A)$ on
the amplitude-constrained secrecy capacity for $A \ge 0$ and $0 < \sigma_1 \le \sigma_2$. -/
theorem secrecyCapacity_le_avgPowerSecrecyCapacityBound {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) :
    secrecyCapacity σ₁ σ₂ A ≤ avgPowerSecrecyCapacityBound σ₁ σ₂ A := by
  rw [secrecyCapacity_def]
  refine csSup_le ⟨0, ⟨Measure.dirac 0, isAmplitudeConstrained_dirac_zero hA,
    secrecyRate_dirac 0 σ₁ σ₂⟩⟩ ?_
  rintro _ ⟨P_X, hP, rfl⟩
  exact secrecyRate_le_avgPowerSecrecyCapacityBound hP hσ₁ hσ₁₂

/-- Nonnegativity $0 \le C_s(\sigma_1, \sigma_2, A)$ of the secrecy capacity for $A \ge 0$ and
$0 < \sigma_1 \le \sigma_2$. -/
theorem secrecyCapacity_nonneg {σ₁ σ₂ A : ℝ} (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) :
    0 ≤ secrecyCapacity σ₁ σ₂ A := by
  rw [secrecyCapacity_def]
  refine le_csSup ⟨avgPowerSecrecyCapacityBound σ₁ σ₂ A, ?_⟩
    ⟨Measure.dirac 0, isAmplitudeConstrained_dirac_zero hA, secrecyRate_dirac 0 σ₁ σ₂⟩
  rintro _ ⟨P_X, hP, rfl⟩
  exact secrecyRate_le_avgPowerSecrecyCapacityBound hP hσ₁ hσ₁₂

/-- For $A \ge 0$ and $0 < \sigma_1 < \sigma_2$, `radiusConstD2 σ₁ σ₂ A` is strictly positive. -/
theorem radiusConstD2_pos {σ₁ σ₂ A : ℝ} (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < radiusConstD2 σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hCs : 0 ≤ secrecyCapacity σ₁ σ₂ A := secrecyCapacity_nonneg hA hσ₁ hσ₁₂.le
  rw [radiusConstD2_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- For $A \ge 0$ and $0 < \sigma_1 < \sigma_2$, the zero-concentration radius satisfies $A < R$. -/
theorem lt_zeroConcentrationRadius {σ₁ σ₂ A : ℝ} (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    A < zeroConcentrationRadius σ₁ σ₂ A := by
  rw [zeroConcentrationRadius_def]
  have hd1 : 1 ≤ radiusCoeffD1 σ₁ σ₂ := (one_lt_radiusCoeffD1 hσ₁ hσ₁₂).le
  have hd2 : 0 < radiusConstD2 σ₁ σ₂ A := radiusConstD2_pos hA hσ₁ hσ₁₂
  nlinarith

/-- Monotonicity bound $d_2 \le \bar{d}_2$ between `radiusConstD2` and `radiusConstD2Bar` for
$A \ge 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem radiusConstD2_le_radiusConstD2Bar {σ₁ σ₂ A : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    radiusConstD2 σ₁ σ₂ A ≤ radiusConstD2Bar σ₁ σ₂ A := by
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  rw [radiusConstD2_def, radiusConstD2Bar_def]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hinv.le)
  linarith [secrecyCapacity_le_avgPowerSecrecyCapacityBound hA hσ₁ hσ₁₂.le]

end AveragePowerBound

/-! ### 2. Quadratic Lower Bound on $g(y)$ and Zero Concentration on $[-R, R]$ -/

section ZeroConcentrationLemma

/-- For an amplitude-constrained input distribution $P_X$ ($|X| \le A$), $\sigma_1 > 0$, and
$|y| \ge A$, the marginal output density satisfies $f_{Y_1}(y) \le \phi_{\sigma_1}(|y| - A)$. -/
theorem wiretapOutputPDF_le_gaussianPDF_abs_sub {P_X : Measure ℝ} {σ₁ A y : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hy : A ≤ |y|) :
    wiretapOutputPDF P_X σ₁ y ≤ gaussianPDF σ₁ (|y| - A) := by
  have := hP.1
  rw [wiretapOutputPDF_eq_integral]
  refine (integral_mono_ae
    ((ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ₁) y).congr
      (ae_of_all P_X fun x ↦ gaussianPDFReal_eq_gaussianPDF_sub x σ₁ y))
    (integrable_const _) (hP.ae_abs_le.mono fun x hx ↦ ?_)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  dsimp only
  rw [gaussianPDF_of_pos hσ₁ (y - x), gaussianPDF_of_pos hσ₁ (|y| - A)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : 0 ≤ |y| - A := sub_nonneg.mpr hy
  have h2 : |y| - A ≤ |y - x| := by linarith [abs_sub_abs_le_abs_sub y x]
  nlinarith [sq_abs (y - x)]

/-- Global Gaussian upper bound $f_{Y_1}(y) \le \phi_{\sigma_1}(|y| - A) \exp(A^2 / (2\sigma_1^2))$
valid for all $y \in \mathbb{R}$ when $P_X$ is amplitude-constrained by $A$. -/
private lemma wiretapOutputPDF_le_gaussianPDF_mul_exp {P_X : Measure ℝ} {σ₁ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (y : ℝ) :
    wiretapOutputPDF P_X σ₁ y ≤
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ *
        Real.exp (-((|y| - A) ^ 2 - A ^ 2) / (2 * σ₁ ^ 2)) := by
  have := hP.1
  rw [wiretapOutputPDF_eq_integral]
  refine (integral_mono_ae
    ((ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ₁) y).congr
      (ae_of_all P_X fun x ↦ gaussianPDFReal_eq_gaussianPDF_sub x σ₁ y))
    (integrable_const _) (hP.ae_abs_le.mono fun x hx ↦ ?_)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  dsimp only
  rw [gaussianPDF_of_pos hσ₁ (y - x)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hA : 0 ≤ A := hP.nonneg
  rcases le_or_gt A |y| with hy | hy
  · have h2 : |y| - A ≤ |y - x| := by linarith [abs_sub_abs_le_abs_sub y x]
    nlinarith [sq_abs (y - x), sq_nonneg A]
  · nlinarith [sq_nonneg (y - x), abs_nonneg y]

/-- Jensen lower bound $\log f_{Y_2}(u) \ge -\frac{1}{2}\log(2\pi\sigma_2^2) - \frac{1}{2\sigma_2^2}
\int (u - x)^2\,\mathrm{d}P_X(x)$ for any probability measure $P_X$ with finite second moment and
$\sigma_2 > 0$. -/
private lemma log_wiretapOutputPDF_ge_jensen (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (u : ℝ) :
    -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
        (∫ x, (u - x) ^ 2 ∂P_X) / (2 * σ₂ ^ 2) ≤
      Real.log (wiretapOutputPDF P_X σ₂ u) := by
  have h2π : 0 < 2 * Real.pi * σ₂ ^ 2 := by positivity
  have h_sq_int : Integrable (fun x : ℝ ↦ (u - x) ^ 2) P_X :=
    ((memLp_const u).sub hX).integrable_sq
  have hf_int : Integrable (fun x : ℝ ↦ -(u - x) ^ 2 / (2 * σ₂ ^ 2)) P_X :=
    (h_sq_int.neg).div_const (2 * σ₂ ^ 2)
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(u - x) ^ 2 / (2 * σ₂ ^ 2))) P_X :=
    (integrable_const (1 : ℝ)).mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (ae_of_all P_X fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all P_X fun _ ↦ Set.mem_univ _) hf_int (show Integrable (Real.exp ∘ _) P_X from hexp_int)
  have h_pdf : wiretapOutputPDF P_X σ₂ u =
      (Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ *
        ∫ x, Real.exp (-(u - x) ^ 2 / (2 * σ₂ ^ 2)) ∂P_X := by
    rw [wiretapOutputPDF_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all P_X fun x ↦ gaussianPDF_of_pos hσ₂ (u - x))
  have h_ge : (Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ *
      Real.exp (∫ x, -(u - x) ^ 2 / (2 * σ₂ ^ 2) ∂P_X) ≤ wiretapOutputPDF P_X σ₂ u := by
    rw [h_pdf]; exact mul_le_mul_of_nonneg_left hjensen (by positivity)
  have hlog := Real.log_le_log (by positivity) h_ge
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2π).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2π.le, Real.log_exp, integral_div, integral_neg, neg_div] at hlog
  linarith

/-- Lower bound on $\mathbb{E}[\log f_{Y_2}(y + N)]$ under $N \sim \mathcal{N}(0, \sigma_2^2 -
\sigma_1^2)$ for any amplitude-constrained input distribution $P_X$ ($|X| \le A$), $0 < \sigma_1 <
\sigma_2$, and $y \in \mathbb{R}$. -/
theorem integral_log_wiretapOutputPDF_ge {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) ≤
      ∫ n, Real.log (wiretapOutputPDF P_X σ₂ (y + n))
        ∂(ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) := by
  have := hP.1; have hX := hP.memLp_id_two; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  set ν := ProbabilityTheory.gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal
  have hx_int : Integrable (fun x : ℝ ↦ x) P_X := hX.integrable one_le_two
  have hyx_int : Integrable (fun x : ℝ ↦ (y - x) ^ 2) P_X :=
    ((memLp_const y).sub hX).integrable_sq
  have hyx_le : ∫ x, (y - x) ^ 2 ∂P_X ≤ (|y| + A) ^ 2 := by
    refine (integral_mono_ae hyx_int (integrable_const _)
      (hP.ae_abs_le.mono fun x hx ↦ ?_)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    dsimp only; have h1 : |y - x| ≤ |y| + A := (abs_sub y x).trans (by linarith)
    nlinarith [sq_abs (y - x), abs_nonneg (y - x)]
  set m₁ := ∫ x, (y - x) ∂P_X
  have hm₁_int : Integrable (fun x : ℝ ↦ y - x) P_X := (integrable_const y).sub hx_int
  have h_pt : ∀ n : ℝ,
      -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
        ((|y| + A) ^ 2 + 2 * m₁ * n + n ^ 2) / (2 * σ₂ ^ 2) ≤
        Real.log (wiretapOutputPDF P_X σ₂ (y + n)) := fun n ↦ by
    have hm₁_mul : Integrable (fun x : ℝ ↦ 2 * n * (y - x)) P_X := hm₁_int.const_mul (2 * n)
    have h_sum1 : Integrable (fun x : ℝ ↦ (y - x) ^ 2 + 2 * n * (y - x)) P_X :=
      hyx_int.add hm₁_mul
    have hexp : ∫ x, (y + n - x) ^ 2 ∂P_X =
        (∫ x, (y - x) ^ 2 ∂P_X) + 2 * m₁ * n + n ^ 2 := by
      have h_eq : (fun x : ℝ ↦ (y + n - x) ^ 2) =
          fun x ↦ ((y - x) ^ 2 + 2 * n * (y - x)) + n ^ 2 := by ext x; ring
      rw [h_eq, integral_add h_sum1 (integrable_const (n ^ 2)),
        integral_add hyx_int hm₁_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]; dsimp [m₁]; ring
    refine (?_ : _ ≤ -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
        (∫ x, (y + n - x) ^ 2 ∂P_X) / (2 * σ₂ ^ 2)).trans
      (log_wiretapOutputPDF_ge_jensen P_X hX hσ₂ (y + n))
    rw [hexp]
    linarith [div_le_div_of_nonneg_right
      (by linarith : (∫ x, (y - x) ^ 2 ∂P_X) + 2 * m₁ * n + n ^ 2 ≤
        (|y| + A) ^ 2 + 2 * m₁ * n + n ^ 2) (by positivity : 0 ≤ 2 * σ₂ ^ 2)]
  have hn1 : Integrable (fun n : ℝ ↦ n) ν := (memLp_id_gaussianReal 1).integrable le_rfl
  have hn1_mul : Integrable (fun n : ℝ ↦ 2 * m₁ * n) ν := hn1.const_mul (2 * m₁)
  have hn2 : Integrable (fun n : ℝ ↦ n ^ 2) ν := (memLp_id_gaussianReal 2).integrable_sq
  have h_poly1 : Integrable (fun n : ℝ ↦ (|y| + A) ^ 2 + 2 * m₁ * n) ν :=
    (integrable_const ((|y| + A) ^ 2)).add hn1_mul
  have h_poly2 : Integrable (fun n : ℝ ↦ ((|y| + A) ^ 2 + 2 * m₁ * n) + n ^ 2) ν :=
    h_poly1.add hn2
  have h_poly_div : Integrable
      (fun n : ℝ ↦ (((|y| + A) ^ 2 + 2 * m₁ * n) + n ^ 2) / (2 * σ₂ ^ 2)) ν :=
    h_poly2.div_const (2 * σ₂ ^ 2)
  have h_lhs_int : Integrable (fun n : ℝ ↦
      -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
        (((|y| + A) ^ 2 + 2 * m₁ * n) + n ^ 2) / (2 * σ₂ ^ 2)) ν :=
    (integrable_const _).sub h_poly_div
  have h_rhs_int := integrable_log_wiretapOutputPDF_add_gaussianReal P_X hX hσ₂
    (σ₂ ^ 2 - σ₁ ^ 2).toNNReal y
  refine (?_ : _ ≤ ∫ n, (-(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
      (((|y| + A) ^ 2 + 2 * m₁ * n) + n ^ 2) / (2 * σ₂ ^ 2)) ∂ν).trans
    (integral_mono h_lhs_int h_rhs_int h_pt)
  rw [integral_sub (integrable_const _) h_poly_div,
    integral_div, integral_add h_poly1 hn2,
    integral_add (integrable_const ((|y| + A) ^ 2)) hn1_mul,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul, show ∫ n : ℝ, n ∂ν = 0 by simp [ν],
    show ∫ n : ℝ, n ^ 2 ∂ν = σ₂ ^ 2 - σ₁ ^ 2 by
      dsimp only [ν]; rw [integral_sq_gaussianReal, Real.coe_toNNReal _ hdiff.le]; ring]
  ring_nf; linarith

/-- Quadratic lower bound on `auxFunctionG P_X σ₁ σ₂ y` for $|y| \ge A$ when $P_X$ is
amplitude-constrained by $A$ and $0 < \sigma_1 < \sigma_2$. -/
theorem auxFunctionG_ge_quadratic {P_X : Measure ℝ} {σ₁ σ₂ A y : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hy : A ≤ |y|) :
    Real.log (σ₁ / σ₂) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) + (|y| - A) ^ 2 / (2 * σ₁ ^ 2) ≤
      auxFunctionG P_X σ₁ σ₂ y := by
  have := hP.1; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h2π₁ : 0 < 2 * Real.pi * σ₁ ^ 2 := by positivity
  have h_ub := Real.log_le_log (wiretapOutputPDF_pos P_X hσ₁ y)
    (wiretapOutputPDF_le_gaussianPDF_abs_sub hP hσ₁ hy)
  rw [gaussianPDF_of_pos hσ₁ (|y| - A),
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2π₁).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2π₁.le, Real.log_exp, neg_div] at h_ub
  have h_lb := integral_log_wiretapOutputPDF_ge hP hσ₁ hσ₁₂ y
  have h_log_diff : -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
      (-(Real.log (2 * Real.pi * σ₁ ^ 2) / 2)) = Real.log (σ₁ / σ₂) := by
    rw [Real.log_mul Real.two_pi_pos.ne' (sq_pos_of_pos hσ₂).ne',
      Real.log_mul Real.two_pi_pos.ne' (sq_pos_of_pos hσ₁).ne',
      Real.log_pow, Real.log_pow, Real.log_div hσ₁.ne' hσ₂.ne']; push_cast; ring
  rw [auxFunctionG_eq_integral_sub_log P_X hP.memLp_id_two hσ₁ hσ₂ y]
  linarith

/-- Quadratic lower bound on $g(y) + \kappa_1$ for $|y| \ge A$ when $P_X$ is
amplitude-constrained by $A$ and $0 < \sigma_1 < \sigma_2$. -/
theorem auxFunctionG_add_kktThresholdKappa1_ge_quadratic {P_X : Measure ℝ} {σ₁ σ₂ A y : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (hy : A ≤ |y|) :
    (|y| - A) ^ 2 / (2 * σ₁ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A ≤
      auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h := auxFunctionG_ge_quadratic hP hσ₁ hσ₁₂ hy
  have hlog : Real.log (σ₁ / σ₂) + Real.log (σ₂ / σ₁) = 0 := by
    rw [Real.log_div hσ₁.ne' hσ₂.ne', Real.log_div hσ₂.ne' hσ₁.ne']; ring
  rw [kktThresholdKappa1_def]; linarith

/-- Global quadratic lower bound on $g(y) + \kappa_1$ valid for all $y \in \mathbb{R}$. -/
theorem auxFunctionG_add_kktThresholdKappa1_ge_global {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) (y : ℝ) :
    ((|y| - A) ^ 2 - A ^ 2) / (2 * σ₁ ^ 2) - (|y| + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A ≤
      auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A := by
  have := hP.1; have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have h2π₁ : 0 < 2 * Real.pi * σ₁ ^ 2 := by positivity
  have h_ub := Real.log_le_log (wiretapOutputPDF_pos P_X hσ₁ y)
    (wiretapOutputPDF_le_gaussianPDF_mul_exp hP hσ₁ y)
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2π₁).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2π₁.le, Real.log_exp, neg_div] at h_ub
  have h_lb := integral_log_wiretapOutputPDF_ge hP hσ₁ hσ₁₂ y
  have h_log_diff : -(1 / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) -
      (-(Real.log (2 * Real.pi * σ₁ ^ 2) / 2)) + Real.log (σ₂ / σ₁) = 0 := by
    rw [Real.log_mul Real.two_pi_pos.ne' (sq_pos_of_pos hσ₂).ne',
      Real.log_mul Real.two_pi_pos.ne' (sq_pos_of_pos hσ₁).ne',
      Real.log_pow, Real.log_pow, Real.log_div hσ₂.ne' hσ₁.ne']; push_cast; ring
  rw [auxFunctionG_eq_integral_sub_log P_X hP.memLp_id_two hσ₁ hσ₂ y, kktThresholdKappa1_def]
  linarith

/-- Algebraic decomposition of the quadratic lower bound at $u = A d_1 + \Delta$. -/
private lemma quadratic_decomp_at_radius {σ₁ σ₂ A u : ℝ}
    (hA : 0 ≤ A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    let Δ := u - A * radiusCoeffD1 σ₁ σ₂
    let d₂ := radiusConstD2 σ₁ σ₂ A
    (u - A) ^ 2 / (2 * σ₁ ^ 2) - (u + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A =
      2 * A * Δ / (σ₁ * σ₂) + (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * (Δ ^ 2 - d₂ ^ 2) := by
  intro Δ d₂
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hsub : σ₂ - σ₁ ≠ 0 := (sub_pos.mpr hσ₁₂).ne'
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hCs : 0 ≤ secrecyCapacity σ₁ σ₂ A := secrecyCapacity_nonneg hA hσ₁ hσ₁₂.le
  have hd2_sq : (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * d₂ ^ 2 =
      (σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * secrecyCapacity σ₁ σ₂ A := by
    dsimp only [d₂, radiusConstD2]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hinv.ne']
  have h_alg : (u - A) ^ 2 / (2 * σ₁ ^ 2) - (u + A) ^ 2 / (2 * σ₂ ^ 2) =
      2 * A * Δ / (σ₁ * σ₂) + (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * Δ ^ 2 := by
    dsimp only [Δ, radiusCoeffD1]
    field_simp [hσ₁.ne', hσ₂.ne', hsub]; ring
  calc (u - A) ^ 2 / (2 * σ₁ ^ 2) - (u + A) ^ 2 / (2 * σ₂ ^ 2) -
        (σ₂ ^ 2 - σ₁ ^ 2) / (2 * σ₂ ^ 2) - secrecyCapacity σ₁ σ₂ A
      = 2 * A * Δ / (σ₁ * σ₂) + (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * Δ ^ 2 -
          (1 / 2) * ((σ₂ ^ 2 - σ₁ ^ 2) / σ₂ ^ 2 + 2 * secrecyCapacity σ₁ σ₂ A) := by
        rw [h_alg]; ring
    _ = 2 * A * Δ / (σ₁ * σ₂) + (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * (Δ ^ 2 - d₂ ^ 2) := by
        rw [← hd2_sq]; ring

/-- For $A > 0$, $0 < \sigma_1 < \sigma_2$, and $|y| \ge R(\sigma_1, \sigma_2, A)$, the shifted
auxiliary function satisfies $0 < g(y) + \kappa_1$. -/
theorem auxFunctionG_add_kktThresholdKappa1_pos_of_le_abs {P_X : Measure ℝ} {σ₁ σ₂ A y : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hA : 0 < A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hy : zeroConcentrationRadius σ₁ σ₂ A ≤ |y|) :
    0 < auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hA_le_y : A ≤ |y| := (lt_zeroConcentrationRadius hA.le hσ₁ hσ₁₂).le.trans hy
  refine lt_of_lt_of_le ?_ (auxFunctionG_add_kktThresholdKappa1_ge_quadratic hP hσ₁ hσ₁₂ hA_le_y)
  rw [quadratic_decomp_at_radius hA.le hσ₁ hσ₁₂]
  set Δ := |y| - A * radiusCoeffD1 σ₁ σ₂
  set d₂ := radiusConstD2 σ₁ σ₂ A
  have hd₂_pos : 0 < d₂ := radiusConstD2_pos hA.le hσ₁ hσ₁₂
  have hΔ_ge : d₂ ≤ Δ := by
    dsimp [Δ, d₂]; rw [zeroConcentrationRadius_def] at hy; linarith
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hΔ_sq : 0 ≤ Δ ^ 2 - d₂ ^ 2 := by nlinarith
  have h1 : 0 < 2 * A * Δ / (σ₁ * σ₂) := by
    have : 0 < Δ := hd₂_pos.trans_le hΔ_ge
    positivity
  have h2 : 0 ≤ (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * (Δ ^ 2 - d₂ ^ 2) := by positivity
  linarith

/-- For $A \ge 0$, $0 < \sigma_1 < \sigma_2$, and $|y| > R(\sigma_1, \sigma_2, A)$, the shifted
auxiliary function satisfies $0 < g(y) + \kappa_1$. -/
theorem auxFunctionG_add_kktThresholdKappa1_pos_of_lt_abs {P_X : Measure ℝ} {σ₁ σ₂ A y : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hy : zeroConcentrationRadius σ₁ σ₂ A < |y|) :
    0 < auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A := by
  have hA : 0 ≤ A := hP.nonneg
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hA_le_y : A ≤ |y| := ((lt_zeroConcentrationRadius hA hσ₁ hσ₁₂).trans hy).le
  refine lt_of_lt_of_le ?_ (auxFunctionG_add_kktThresholdKappa1_ge_quadratic hP hσ₁ hσ₁₂ hA_le_y)
  rw [quadratic_decomp_at_radius hA hσ₁ hσ₁₂]
  set Δ := |y| - A * radiusCoeffD1 σ₁ σ₂
  set d₂ := radiusConstD2 σ₁ σ₂ A
  have hd₂_pos : 0 < d₂ := radiusConstD2_pos hA hσ₁ hσ₁₂
  have hΔ_gt : d₂ < Δ := by
    dsimp [Δ, d₂]; rw [zeroConcentrationRadius_def] at hy; linarith
  have hinv : 0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := one_div_sq_sub_one_div_sq_pos hσ₁ hσ₁₂
  have hΔ_sq : 0 < Δ ^ 2 - d₂ ^ 2 := by nlinarith
  have h1 : 0 ≤ 2 * A * Δ / (σ₁ * σ₂) := by
    have : 0 < Δ := hd₂_pos.trans hΔ_gt
    positivity
  have h2 : 0 < (1 / 2) * (1 / σ₁ ^ 2 - 1 / σ₂ ^ 2) * (Δ ^ 2 - d₂ ^ 2) := by positivity
  linarith

/-- Zero-count concentration identity $\mathrm{N}(\mathbb{R}, g + \kappa_1) = \mathrm{N}([-R, R],
g + \kappa_1)$ for any amplitude-constrained input distribution $P_X$ and $0 < \sigma_1 <
\sigma_2$. -/
theorem zeroCountOn_auxFunctionG_add_kktThresholdKappa1_univ_eq_Icc {P_X : Measure ℝ}
    {σ₁ σ₂ A : ℝ} (hP : IsAmplitudeConstrained P_X A) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    Real.zeroCountOn Set.univ (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) =
      Real.zeroCountOn
        (Set.Icc (-zeroConcentrationRadius σ₁ σ₂ A) (zeroConcentrationRadius σ₁ σ₂ A))
        (fun y ↦ auxFunctionG P_X σ₁ σ₂ y + kktThresholdKappa1 σ₁ σ₂ A) :=
  zeroCountOn_univ_eq_Icc_of_forall_abs_gt_ne_zero fun _ hy ↦
    (auxFunctionG_add_kktThresholdKappa1_pos_of_lt_abs hP hσ₁ hσ₁₂ hy).ne'

end ZeroConcentrationLemma

end Papers.arxiv_2109_01566
