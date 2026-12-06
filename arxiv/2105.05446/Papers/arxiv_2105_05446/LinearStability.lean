module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Papers.arxiv_2105_05446.AdaptiveParametersAndRollouts

/-!
# Linear Stability Polynomials, Dahlquist Derivations, and Regions (`arXiv:2105.05446`)

This module formalizes the linear stability polynomials, Dahlquist test-equation derivations,
boundedness and non-$A$-stability theorems, exact nonpositive real stability intervals,
positive real stability lobes, and imaginary-reach separation witnesses from Figure 1
(`Stability.eps`) and Table 1 of Samala Rathan and Deepit Shah, *Construction and comparative
study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **Stability polynomials and un-truncated/modified Dahlquist factors (Figure 1, Table 1)**:
  `Papers.arxiv_2105_05446.eulerStabilityPoly`,
  `Papers.arxiv_2105_05446.natDegree_eulerStabilityPoly`,
  `Papers.arxiv_2105_05446.eulerStabilityPoly_eval_eq_forwardEulerTableau`,
  `Papers.arxiv_2105_05446.eulerStabilityPoly_eval_eq_expTaylorPoly_one`,
  `Papers.arxiv_2105_05446.imqStabilityPoly`,
  `Papers.arxiv_2105_05446.natDegree_imqStabilityPoly`,
  `Papers.arxiv_2105_05446.iqStabilityPoly`,
  `Papers.arxiv_2105_05446.natDegree_iqStabilityPoly`,
  `Papers.arxiv_2105_05446.imqDahlquistAmpReal`,
  `Papers.arxiv_2105_05446.modImqDahlquistPoly`,
  `Papers.arxiv_2105_05446.iqDahlquistAmp`,
  `Papers.arxiv_2105_05446.modIqDahlquistPoly`.
* **Dahlquist test-equation derivations**:
  `Papers.arxiv_2105_05446.eulerNonautoStep_dahlquist_eq`,
  `Papers.arxiv_2105_05446.imqParamC1_dahlquist`,
  `Papers.arxiv_2105_05446.iqParamC1_dahlquist`,
  `Papers.arxiv_2105_05446.modImqEulerStep_dahlquist_eq`,
  `Papers.arxiv_2105_05446.imqEulerStep_dahlquist_eq`,
  `Papers.arxiv_2105_05446.imqEulerStep_dahlquist_sub_le`,
  `Papers.arxiv_2105_05446.modIqEulerStep_dahlquist_eq`,
  `Papers.arxiv_2105_05446.iqEulerStep_dahlquist_eq`,
  `Papers.arxiv_2105_05446.iqEulerStep_dahlquist_eq_amp`.
* **Stability regions, intervals, and imaginary-reach witnesses (Figure 1)**:
  `Papers.arxiv_2105_05446.isBounded_stabilityRegion_euler`,
  `Papers.arxiv_2105_05446.isBounded_stabilityRegion_imq`,
  `Papers.arxiv_2105_05446.isBounded_stabilityRegion_iq`,
  `Papers.arxiv_2105_05446.not_isAStableAmplification_euler`,
  `Papers.arxiv_2105_05446.not_isAStableAmplification_imq`,
  `Papers.arxiv_2105_05446.not_isAStableAmplification_iq`,
  `Papers.arxiv_2105_05446.stabilityRegion_euler_eq_closedBall`,
  `Papers.arxiv_2105_05446.euler_stabilityRegion_im_le_one`,
  `Papers.arxiv_2105_05446.real_mem_stabilityRegion_euler_iff`,
  `Papers.arxiv_2105_05446.sqrt5_bounds`,
  `Papers.arxiv_2105_05446.real_mem_stabilityRegion_imq_iff`,
  `Papers.arxiv_2105_05446.real_nonpos_stabilityRegion_imq_eq`,
  `Papers.arxiv_2105_05446.pos_mem_stabilityRegion_imq`,
  `Papers.arxiv_2105_05446.real_mem_stabilityRegion_iq_iff`,
  `Papers.arxiv_2105_05446.real_nonpos_stabilityRegion_iq_eq`,
  `Papers.arxiv_2105_05446.pos_mem_stabilityRegion_iq`,
  `Papers.arxiv_2105_05446.real_stabilityInterval_ssubset`,
  `Papers.arxiv_2105_05446.imqDahlquistAmpReal_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.modImqDahlquistPoly_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.iqDahlquistAmp_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.modIqDahlquistPoly_nonpos_stability_ssubset`,
  `Papers.arxiv_2105_05446.imq_imaginary_reach_witness`,
  `Papers.arxiv_2105_05446.iq_imaginary_reach_witness`,
  `Papers.arxiv_2105_05446.stability_intervals_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Figure 1 (`Stability.eps`, lines 544–549) and Table 1 (line 553): `eulerStabilityPoly`,
  `imqStabilityPoly`, `iqStabilityPoly`, `eulerStabilityPoly_eval_eq_forwardEulerTableau`,
  `imqDahlquistAmpReal`, `modImqDahlquistPoly`, `iqDahlquistAmp`, `modIqDahlquistPoly`,
  `modImqEulerStep_dahlquist_eq`, `imqEulerStep_dahlquist_eq`, `imqEulerStep_dahlquist_sub_le`,
  `modIqEulerStep_dahlquist_eq`, `iqEulerStep_dahlquist_eq`,
  `stabilityRegion_euler_eq_closedBall`, `real_mem_stabilityRegion_euler_iff`,
  `real_mem_stabilityRegion_imq_iff`, `real_mem_stabilityRegion_iq_iff`,
  `real_stabilityInterval_ssubset`, `imqDahlquistAmpReal_nonpos_stability_ssubset`,
  `modImqDahlquistPoly_nonpos_stability_ssubset`, `iqDahlquistAmp_nonpos_stability_ssubset`,
  `modIqDahlquistPoly_nonpos_stability_ssubset`, `imq_imaginary_reach_witness`,
  `iq_imaginary_reach_witness`.

## Formalization Notes

* Figure 1 (`Stability.eps`, lines 543–549 of `Adaptive-Euler.tex`) omits explicit amplification
  formulas in the TeX text. Its plotted curves correspond to the degree-$3$ Taylor-truncated
  amplification polynomials `imqStabilityPoly` ($1 + z + z^2/2 - z^3/2$) and `iqStabilityPoly`
  ($1 + z + z^2/2 - z^3/4$) restricted to $\mathrm{Re}\, z \le 0$ (matching the Figure 1 real-axis
  crossings at $-1$ and $1 - \sqrt{5} \approx -1.236$ and imaginary reaches $\approx 1.06$ and
  $\approx 1.23$, while omitting the detached positive-real stability lobes witnessed by
  `pos_mem_stabilityRegion_imq` and `pos_mem_stabilityRegion_iq`).
* Applying the un-truncated schemes (`imqEulerStep`, `iqEulerStep`) and modified polynomial schemes
  (`modImqEulerStep`, `modIqEulerStep`) to the Dahlquist test equation $u' = \lambda u$ with C1
  shape parameters $\varepsilon^2 = -\lambda^2$ (IMQ) and $\varepsilon^2 = -\lambda^2 / 2$ (IQ)
  retains $O(z^4)$ / $O(z^5)$ remainder terms (`imqEulerStep_dahlquist_eq`,
  `modImqEulerStep_dahlquist_eq`, `iqEulerStep_dahlquist_eq`, `modIqEulerStep_dahlquist_eq`).
  Consequently, in the non-singular RBF regime ($1 + \varepsilon^2 h^2 > 0$, and $[-2, 0]$ for
  `modIqDahlquistPoly`), their nonpositive real stability sets are strictly smaller than the
  truncated intervals $[-1, 0]$ and $[1 - \sqrt{5}, 0]$ (for instance, $-3/4$ and $-1$ already lie
  outside the un-truncated IMQ and IQ stability sets, respectively), proved in
  `imqDahlquistAmpReal_nonpos_stability_ssubset`,
  `modImqDahlquistPoly_nonpos_stability_ssubset`,
  `iqDahlquistAmp_nonpos_stability_ssubset`, and
  `modIqDahlquistPoly_nonpos_stability_ssubset`.
-/

public section

namespace Papers.arxiv_2105_05446

/-! ### 1. Complex Stability Polynomials and Degrees (``, ``) -/

private lemma natDegree_cubic_poly {a : ℂ} (ha : a ≠ 0) :
    (1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
        Polynomial.C a * Polynomial.X ^ 3).natDegree = 3 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
  · rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    simpa using ha

/-- Complex amplification polynomial $R_{\mathrm{Euler}}(z) = 1 + z$ for Forward Euler
(Figure 1 ``, Table 1 ``). -/
noncomputable def eulerStabilityPoly : Polynomial ℂ := 1 + Polynomial.X

/-- Definitional unfolding of `eulerStabilityPoly`. -/
theorem eulerStabilityPoly_def : eulerStabilityPoly = 1 + Polynomial.X := by rfl

/-- Evaluation formula for `eulerStabilityPoly`. -/
@[simp, grind =]
theorem eulerStabilityPoly_eval (z : ℂ) : eulerStabilityPoly.eval z = 1 + z := by
  simp [eulerStabilityPoly_def]

/-- `eulerStabilityPoly` has natural degree `1`. -/
theorem natDegree_eulerStabilityPoly : eulerStabilityPoly.natDegree = 1 := by
  rw [eulerStabilityPoly_def, add_comm]
  exact Polynomial.natDegree_X_add_C 1

/-- `eulerStabilityPoly.eval` agrees everywhere with `forwardEulerTableau.stabilityFunction`. -/
theorem eulerStabilityPoly_eval_eq_forwardEulerTableau (z : ℂ) :
    eulerStabilityPoly.eval z = forwardEulerTableau.stabilityFunction z := by
  have hpencil : forwardEulerTableau.stabilityPencil z = 1 := by
    ext i j
    simp [ButcherTableau.stabilityPencil_apply]
  have hdet : (forwardEulerTableau.stabilityPencil z).det ≠ 0 := by
    rw [hpencil, Matrix.det_one]
    exact one_ne_zero
  rw [eulerStabilityPoly_eval, forwardEulerTableau.stabilityFunction_of_det_ne_zero hdet,
    hpencil, inv_one, Matrix.one_mulVec]
  simp [dotProduct]

/-- `eulerStabilityPoly.eval` agrees with `Dahlquist.expTaylorPoly 1`. -/
theorem eulerStabilityPoly_eval_eq_expTaylorPoly_one (z : ℂ) :
    eulerStabilityPoly.eval z = Dahlquist.expTaylorPoly 1 z := by
  rw [eulerStabilityPoly_eval, Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero]
  simp

/-- Complex cubic amplification polynomial
$R_{\mathrm{IMQ}}(z) = 1 + z + \frac{1}{2} z^2 - \frac{1}{2} z^3$
for adaptive IMQ-RBF Euler (Figure 1 ``). -/
noncomputable def imqStabilityPoly : Polynomial ℂ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
    Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 3

/-- Definitional unfolding of `imqStabilityPoly`. -/
theorem imqStabilityPoly_def :
    imqStabilityPoly = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 3 := by rfl

/-- Evaluation formula for `imqStabilityPoly`. -/
@[simp, grind =]
theorem imqStabilityPoly_eval (z : ℂ) :
    imqStabilityPoly.eval z = 1 + z + z ^ 2 / 2 - z ^ 3 / 2 := by
  rw [imqStabilityPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  ring

/-- `imqStabilityPoly` has natural degree `3`. -/
theorem natDegree_imqStabilityPoly : imqStabilityPoly.natDegree = 3 := by
  rw [imqStabilityPoly_def]
  exact natDegree_cubic_poly (by norm_num)

/-- Complex cubic amplification polynomial
$R_{\mathrm{IQ}}(z) = 1 + z + \frac{1}{2} z^2 - \frac{1}{4} z^3$
for adaptive IQ-RBF Euler (Figure 1 ``). -/
noncomputable def iqStabilityPoly : Polynomial ℂ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
    Polynomial.C (1 / 4 : ℂ) * Polynomial.X ^ 3

/-- Definitional unfolding of `iqStabilityPoly`. -/
theorem iqStabilityPoly_def :
    iqStabilityPoly = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 4 : ℂ) * Polynomial.X ^ 3 := by rfl

/-- Evaluation formula for `iqStabilityPoly`. -/
@[simp, grind =]
theorem iqStabilityPoly_eval (z : ℂ) :
    iqStabilityPoly.eval z = 1 + z + z ^ 2 / 2 - z ^ 3 / 4 := by
  rw [iqStabilityPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  ring

/-- `iqStabilityPoly` has natural degree `3`. -/
theorem natDegree_iqStabilityPoly : iqStabilityPoly.natDegree = 3 := by
  rw [iqStabilityPoly_def]
  exact natDegree_cubic_poly (by norm_num)

/-- Un-truncated real Dahlquist amplification factor
$((1 - z^2) z + 1) / \sqrt{1 - z^2}$ for `imqEulerStep` with C1 shape parameter
$\varepsilon^2 = -\lambda^2$ ($z = h \lambda$). -/
noncomputable def imqDahlquistAmpReal (z : ℝ) : ℝ :=
  ((1 - z ^ 2) * z + 1) / Real.sqrt (1 - z ^ 2)

/-- Definitional unfolding of `imqDahlquistAmpReal`. -/
theorem imqDahlquistAmpReal_def :
    imqDahlquistAmpReal = fun z : ℝ ↦ ((1 - z ^ 2) * z + 1) / Real.sqrt (1 - z ^ 2) := by rfl

/-- Evaluation formula for `imqDahlquistAmpReal`. -/
@[simp, grind =]
theorem imqDahlquistAmpReal_apply (z : ℝ) :
    imqDahlquistAmpReal z = ((1 - z ^ 2) * z + 1) / Real.sqrt (1 - z ^ 2) := by rfl

/-- Complex degree-$5$ Dahlquist amplification polynomial
$1 + z + \frac{1}{2} z^2 - \frac{1}{2} z^3 - \frac{1}{2} z^5$
for `modImqEulerStep` with C1 shape parameter $\varepsilon^2 = -\lambda^2$. -/
noncomputable def modImqDahlquistPoly : Polynomial ℂ :=
  imqStabilityPoly - Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 5

/-- Definitional unfolding of `modImqDahlquistPoly`. -/
theorem modImqDahlquistPoly_def :
    modImqDahlquistPoly =
      imqStabilityPoly - Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 5 := by rfl

/-- Evaluation formula for `modImqDahlquistPoly`. -/
@[simp, grind =]
theorem modImqDahlquistPoly_eval (z : ℂ) :
    modImqDahlquistPoly.eval z = 1 + z + z ^ 2 / 2 - z ^ 3 / 2 - z ^ 5 / 2 := by
  rw [modImqDahlquistPoly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, imqStabilityPoly_eval]
  ring

/-- Un-truncated complex rational Dahlquist amplification function
$(z (1 - z^2/2)(2 - z^2/2) + 2) / (2 (1 - z^2/2))$ for `iqEulerStep` with C1 shape
parameter $\varepsilon^2 = -\lambda^2 / 2$ ($z = h \lambda$). -/
noncomputable def iqDahlquistAmp (z : ℂ) : ℂ :=
  (z * (1 - z ^ 2 / 2) * (2 - z ^ 2 / 2) + 2) / (2 * (1 - z ^ 2 / 2))

/-- Definitional unfolding of `iqDahlquistAmp`. -/
theorem iqDahlquistAmp_def :
    iqDahlquistAmp = fun z : ℂ ↦
      (z * (1 - z ^ 2 / 2) * (2 - z ^ 2 / 2) + 2) / (2 * (1 - z ^ 2 / 2)) := by rfl

/-- Evaluation formula for `iqDahlquistAmp`. -/
@[simp, grind =]
theorem iqDahlquistAmp_apply (z : ℂ) :
    iqDahlquistAmp z =
      (z * (1 - z ^ 2 / 2) * (2 - z ^ 2 / 2) + 2) / (2 * (1 - z ^ 2 / 2)) := by rfl

/-- Complex degree-$7$ Dahlquist amplification polynomial
$1 + z + \frac{1}{2} z^2 - \frac{1}{4} z^3 - \frac{1}{4} z^5 + \frac{1}{16} z^7$
for `modIqEulerStep` with C1 shape parameter $\varepsilon^2 = -\lambda^2 / 2$. -/
noncomputable def modIqDahlquistPoly : Polynomial ℂ :=
  iqStabilityPoly - Polynomial.C (1 / 4 : ℂ) * Polynomial.X ^ 5 +
    Polynomial.C (1 / 16 : ℂ) * Polynomial.X ^ 7

/-- Definitional unfolding of `modIqDahlquistPoly`. -/
theorem modIqDahlquistPoly_def :
    modIqDahlquistPoly =
      iqStabilityPoly - Polynomial.C (1 / 4 : ℂ) * Polynomial.X ^ 5 +
        Polynomial.C (1 / 16 : ℂ) * Polynomial.X ^ 7 := by rfl

/-- Evaluation formula for `modIqDahlquistPoly`. -/
@[simp, grind =]
theorem modIqDahlquistPoly_eval (z : ℂ) :
    modIqDahlquistPoly.eval z =
      1 + z + z ^ 2 / 2 - z ^ 3 / 4 - z ^ 5 / 4 + z ^ 7 / 16 := by
  rw [modIqDahlquistPoly_def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_X, iqStabilityPoly_eval]
  ring

/-! ### 2. Dahlquist Test-Equation Derivations -/

private lemma imqStabilityPoly_eval_re (r : ℝ) :
    (imqStabilityPoly.eval (r : ℂ)).re = 1 + r + r ^ 2 / 2 - r ^ 3 / 2 := by
  rw [imqStabilityPoly_eval]
  have h : (1 : ℂ) + (r : ℂ) + (r : ℂ) ^ 2 / 2 - (r : ℂ) ^ 3 / 2 =
      ((1 + r + r ^ 2 / 2 - r ^ 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_re]

private lemma iqStabilityPoly_eval_re (r : ℝ) :
    (iqStabilityPoly.eval (r : ℂ)).re = 1 + r + r ^ 2 / 2 - r ^ 3 / 4 := by
  rw [iqStabilityPoly_eval]
  have h : (1 : ℂ) + (r : ℂ) + (r : ℂ) ^ 2 / 2 - (r : ℂ) ^ 3 / 4 =
      ((1 + r + r ^ 2 / 2 - r ^ 3 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_re]

/-- Applying `eulerNonautoStep` to the Dahlquist test equation $u' = \lambda u$ multiplies $u$
by $R_{\mathrm{Euler}}(h \lambda)$. -/
theorem eulerNonautoStep_dahlquist_eq (lam h t u : ℝ) :
    eulerNonautoStep (fun _ y ↦ lam * y) h t u =
      (eulerStabilityPoly.eval ((h * lam : ℝ) : ℂ)).re * u := by
  rw [eulerNonautoStep_apply, eulerStabilityPoly_eval]
  simp
  ring

/-- For any solution state $u \ne 0$ of $u' = \lambda u$ with $u'' = \lambda^2 u$, condition C1
for IMQ-RBF gives $\varepsilon^2 = -\lambda^2$. -/
theorem imqParamC1_dahlquist (lam : ℝ) {u : ℝ} (hu : u ≠ 0) :
    imqParamC1 u (lam ^ 2 * u) = -lam ^ 2 := by
  rw [imqParamC1_of_ne_zero hu]
  field_simp [hu]

/-- For any solution state $u \ne 0$ of $u' = \lambda u$ with $u'' = \lambda^2 u$, condition C1
for IQ-RBF gives $\varepsilon^2 = -\lambda^2 / 2$. -/
theorem iqParamC1_dahlquist (lam : ℝ) {u : ℝ} (hu : u ≠ 0) :
    iqParamC1 u (lam ^ 2 * u) = -lam ^ 2 / 2 := by
  rw [iqParamC1_of_ne_zero hu]
  field_simp [hu]

/-- Applying `modImqEulerStep` to $u' = \lambda u$ with $\varepsilon^2 = -\lambda^2$ gives
$(R_{\mathrm{IMQ}}(h \lambda) - (h \lambda)^5 / 2) u$, whose degree-$\le 3$ truncation is
$R_{\mathrm{IMQ}}(h \lambda) u$. -/
theorem modImqEulerStep_dahlquist_eq (lam h t u : ℝ) :
    modImqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2) h t u =
      ((imqStabilityPoly.eval ((h * lam : ℝ) : ℂ)).re - (h * lam) ^ 5 / 2) * u := by
  rw [modImqEulerStep_apply, imqStabilityPoly_eval_re]
  ring

/-- Applying `imqEulerStep` to $u' = \lambda u$ with $\varepsilon^2 = -\lambda^2$ agrees with
$R_{\mathrm{IMQ}}(h \lambda) u$ up to an explicit $O((h \lambda)^4)$ remainder whenever
$(h \lambda)^2 \le 1/2$. -/
theorem imqEulerStep_dahlquist_sub_le {lam h : ℝ} (hz : (h * lam) ^ 2 ≤ 1 / 2) (t u : ℝ) :
    |imqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2) h t u -
        (imqStabilityPoly.eval ((h * lam : ℝ) : ℂ)).re * u| ≤
      (7 / 2 * (h * lam) ^ 4 + |h * lam| ^ 5 / 2) * |u| := by
  set z : ℝ := h * lam
  have hy_pos : 0 < 1 - z ^ 2 := by linarith
  set s : ℝ := Real.sqrt (1 - z ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hy_pos.le
  have hs_ge : 1 / 2 < s := by
    have : (1 / 2 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
    nlinarith
  have himq :
      imqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2) h t u = ((1 + z - z ^ 3) / s) * u := by
    rw [imqEulerStep_apply, show 1 + (-lam ^ 2) * h ^ 2 = 1 - z ^ 2 by dsimp only [z]; ring]
    change ((1 - z ^ 2) * h * (lam * u) + u) / s = ((1 + z - z ^ 3) / s) * u
    dsimp only [z]
    ring
  have hinv_diff : 1 / s - (1 + z ^ 2 / 2) =
      z ^ 4 * (3 + z ^ 2) / (4 * s * (1 + (1 + z ^ 2 / 2) * s)) := by
    have hden1 : 1 + (1 + z ^ 2 / 2) * s ≠ 0 := by positivity
    have hnum : 1 - (1 + z ^ 2 / 2) ^ 2 * (1 - z ^ 2) = z ^ 4 * (3 + z ^ 2) / 4 := by ring
    field_simp [hs_pos.ne', hden1]
    nlinarith [hs_sq, hnum]
  have hinv_nonneg : 0 ≤ 1 / s - (1 + z ^ 2 / 2) := by rw [hinv_diff]; positivity
  have hinv_le : 1 / s - (1 + z ^ 2 / 2) ≤ 7 / 4 * z ^ 4 := by
    rw [hinv_diff]
    have hden_ge : 2 ≤ 4 * s * (1 + (1 + z ^ 2 / 2) * s) := by
      nlinarith [show 1 ≤ 1 + (1 + z ^ 2 / 2) * s by nlinarith [hs_pos, sq_nonneg z]]
    have hnum_le := mul_le_mul_of_nonneg_left (by linarith : 3 + z ^ 2 ≤ 7 / 2)
      (by positivity : 0 ≤ z ^ 4)
    exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq (by ring)
  have hcoeff_abs : |1 + z - z ^ 3| ≤ 2 := by
    have hz_abs : |z| ≤ 1 := by
      have : |z| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg z]
    have hz1 : |z * (1 - z ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hy_pos]
      nlinarith [abs_nonneg z, sq_nonneg z]
    have htri := abs_add_le (1 : ℝ) (z * (1 - z ^ 2))
    rw [show (1 : ℝ) + z - z ^ 3 = 1 + z * (1 - z ^ 2) by ring]
    rw [abs_one] at htri
    linarith
  rw [show imqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2) h t u -
      (imqStabilityPoly.eval ((z : ℝ) : ℂ)).re * u =
      ((1 + z - z ^ 3) * (1 / s - (1 + z ^ 2 / 2)) - z ^ 5 / 2) * u by
    rw [himq, imqStabilityPoly_eval_re]; ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
  have h1 : |(1 + z - z ^ 3) * (1 / s - (1 + z ^ 2 / 2))| ≤ 7 / 2 * z ^ 4 := by
    rw [abs_mul, abs_of_nonneg hinv_nonneg]
    exact (mul_le_mul hcoeff_abs hinv_le hinv_nonneg zero_le_two).trans_eq (by ring)
  have h2 : |z ^ 5 / 2| = |z| ^ 5 / 2 := by rw [abs_div, abs_pow, abs_two]
  exact le_trans (abs_sub _ _) (by linarith)

/-- Applying `modIqEulerStep` to $u' = \lambda u$ with $\varepsilon^2 = -\lambda^2 / 2$ gives
$(R_{\mathrm{IQ}}(h \lambda) - (h \lambda)^5 / 4 + (h \lambda)^7 / 16) u$, whose degree-$\le 3$
truncation is $R_{\mathrm{IQ}}(h \lambda) u$. -/
theorem modIqEulerStep_dahlquist_eq (lam h t u : ℝ) :
    modIqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2 / 2) h t u =
      ((iqStabilityPoly.eval ((h * lam : ℝ) : ℂ)).re -
        (h * lam) ^ 5 / 4 + (h * lam) ^ 7 / 16) * u := by
  rw [modIqEulerStep_apply, iqStabilityPoly_eval_re]
  ring

/-- Applying `iqEulerStep` to $u' = \lambda u$ with $\varepsilon^2 = -\lambda^2 / 2$ (for
$1 - (h \lambda)^2 / 2 \ne 0$) gives
$(R_{\mathrm{IQ}}(h \lambda) + \frac{(h \lambda)^4}{4 (1 - (h \lambda)^2 / 2)}) u$. -/
theorem iqEulerStep_dahlquist_eq {lam h : ℝ} (hne : 1 - (h * lam) ^ 2 / 2 ≠ 0) (t u : ℝ) :
    iqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2 / 2) h t u =
      ((iqStabilityPoly.eval ((h * lam : ℝ) : ℂ)).re +
        (h * lam) ^ 4 / (4 * (1 - (h * lam) ^ 2 / 2))) * u := by
  have hy_ne : 1 + (-lam ^ 2 / 2) * h ^ 2 ≠ 0 := by convert hne using 1; ring
  have hne2 : 2 - lam ^ 2 * h ^ 2 ≠ 0 := fun h0 ↦ hne (by linarith)
  rw [iqEulerStep_eq_add _ hy_ne, iqStabilityPoly_eval_re,
    show 1 + (-lam ^ 2 / 2) * h ^ 2 = 1 - (h * lam) ^ 2 / 2 by ring]
  field_simp [hne, hne2]
  ring

/-- Exact Dahlquist amplification identity for un-truncated `imqEulerStep`:
`imqEulerStep` with $\varepsilon^2 = -\lambda^2$ multiplies `u` by
`imqDahlquistAmpReal (h * lam)`. -/
theorem imqEulerStep_dahlquist_eq (lam h t u : ℝ) :
    imqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2) h t u =
      imqDahlquistAmpReal (h * lam) * u := by
  rw [imqEulerStep_apply, imqDahlquistAmpReal_apply]
  rw [show 1 + (-lam ^ 2) * h ^ 2 = 1 - (h * lam) ^ 2 by ring]
  ring

/-- Exact complex-rational Dahlquist amplification identity for un-truncated `iqEulerStep`:
whenever `1 - (h * lam) ^ 2 / 2 ≠ 0`, `iqEulerStep` multiplies `u` by
`(iqDahlquistAmp ((h * lam : ℝ) : ℂ)).re`. -/
theorem iqEulerStep_dahlquist_eq_amp {lam h : ℝ} (hne : 1 - (h * lam) ^ 2 / 2 ≠ 0) (t u : ℝ) :
    iqEulerStep (fun _ y ↦ lam * y) (-lam ^ 2 / 2) h t u =
      (iqDahlquistAmp ((h * lam : ℝ) : ℂ)).re * u := by
  set z : ℝ := h * lam
  have hcast :
      iqDahlquistAmp (z : ℂ) =
        (((z * (1 - z ^ 2 / 2) * (2 - z ^ 2 / 2) + 2) /
          (2 * (1 - z ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [iqDahlquistAmp_apply]
    push_cast
    ring
  have hne2 : 2 - z ^ 2 ≠ 0 := fun h0 ↦ hne (by dsimp only [z]; linarith)
  have hrat :
      (z * (1 - z ^ 2 / 2) * (2 - z ^ 2 / 2) + 2) / (2 * (1 - z ^ 2 / 2)) =
        (1 + z + z ^ 2 / 2 - z ^ 3 / 4) + z ^ 4 / (4 * (1 - z ^ 2 / 2)) := by
    field_simp [hne, hne2]
    ring
  rw [show ((h * lam : ℝ) : ℂ) = (z : ℂ) from rfl, hcast, Complex.ofReal_re, hrat,
    iqEulerStep_dahlquist_eq hne, iqStabilityPoly_eval_re]

/-! ### 3. Boundedness, Non-$A$-Stability, and Exact Stability Intervals (Figure 1) -/

/-- Boundedness of the Forward Euler linear stability region. -/
theorem isBounded_stabilityRegion_euler :
    Bornology.IsBounded (Dahlquist.stabilityRegion eulerStabilityPoly.eval) :=
  Dahlquist.isBounded_stabilityRegion_poly (by rw [natDegree_eulerStabilityPoly])

/-- Boundedness of the adaptive IMQ-RBF Euler linear stability region. -/
theorem isBounded_stabilityRegion_imq :
    Bornology.IsBounded (Dahlquist.stabilityRegion imqStabilityPoly.eval) :=
  Dahlquist.isBounded_stabilityRegion_poly (by rw [natDegree_imqStabilityPoly]; norm_num)

/-- Boundedness of the adaptive IQ-RBF Euler linear stability region. -/
theorem isBounded_stabilityRegion_iq :
    Bornology.IsBounded (Dahlquist.stabilityRegion iqStabilityPoly.eval) :=
  Dahlquist.isBounded_stabilityRegion_poly (by rw [natDegree_iqStabilityPoly]; norm_num)

/-- Forward Euler is not $A$-stable. -/
theorem not_isAStableAmplification_euler :
    ¬ Dahlquist.IsAStableAmplification eulerStabilityPoly.eval :=
  Dahlquist.not_isAStableAmplification_poly (by rw [natDegree_eulerStabilityPoly])

/-- Adaptive IMQ-RBF Euler is not $A$-stable. -/
theorem not_isAStableAmplification_imq :
    ¬ Dahlquist.IsAStableAmplification imqStabilityPoly.eval :=
  Dahlquist.not_isAStableAmplification_poly (by rw [natDegree_imqStabilityPoly]; norm_num)

/-- Adaptive IQ-RBF Euler is not $A$-stable. -/
theorem not_isAStableAmplification_iq :
    ¬ Dahlquist.IsAStableAmplification iqStabilityPoly.eval :=
  Dahlquist.not_isAStableAmplification_poly (by rw [natDegree_iqStabilityPoly]; norm_num)

/-- The Forward Euler linear stability region is the closed unit disk centered at `-1`. -/
theorem stabilityRegion_euler_eq_closedBall :
    Dahlquist.stabilityRegion eulerStabilityPoly.eval = Metric.closedBall (-1 : ℂ) 1 := by
  ext z
  rw [Dahlquist.mem_stabilityRegion_iff, eulerStabilityPoly_eval, Metric.mem_closedBall,
    Complex.dist_eq, show z - (-1 : ℂ) = 1 + z by ring]

/-- Every point $z$ in the Forward Euler stability region has
$\lvert \mathrm{Im}\, z \rvert \le 1$. -/
theorem euler_stabilityRegion_im_le_one {z : ℂ}
    (hz : z ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval) : |z.im| ≤ 1 := by
  rw [Dahlquist.mem_stabilityRegion_iff, eulerStabilityPoly_eval] at hz
  rw [show z.im = (1 + z).im by simp]
  exact (Complex.abs_im_le_norm (1 + z)).trans hz

/-- Exact real stability interval for Forward Euler:
$(x : \mathbb{C}) \in S_{\mathrm{Euler}} \iff x \in [-2, 0]$. -/
theorem real_mem_stabilityRegion_euler_iff (x : ℝ) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval ↔ x ∈ Set.Icc (-2 : ℝ) 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, eulerStabilityPoly_eval,
    show 1 + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Explicit rational bounds on $\sqrt{5}$: $21 / 10 \le \sqrt{5}$, $2 < \sqrt{5}$,
$\sqrt{5} < 5 / 2$, and $\sqrt{5} < 3$. -/
theorem sqrt5_bounds :
    (21 / 10 : ℝ) ≤ Real.sqrt 5 ∧ 2 < Real.sqrt 5 ∧
      Real.sqrt 5 < 5 / 2 ∧ Real.sqrt 5 < 3 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (21 / 10 : ℝ) ^ 2 ≤ Real.sqrt 5 ^ 2 := by rw [hsq]; norm_num
    nlinarith
  · have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq]; norm_num
    nlinarith
  · have : Real.sqrt 5 ^ 2 < (5 / 2 : ℝ) ^ 2 := by rw [hsq]; norm_num
    nlinarith
  · have : Real.sqrt 5 ^ 2 < 3 ^ 2 := by rw [hsq]; norm_num
    nlinarith

private lemma real_mem_stabilityRegion_imq_iff_of_lt {x : ℝ} (hx : x < 2) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval ↔ x ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, imqStabilityPoly_eval,
    show 1 + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 2 =
      ((1 + x + x ^ 2 / 2 - x ^ 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le, Set.mem_Icc]
  have h2mx : 0 < 2 - x := sub_pos.mpr hx
  have hid : (-(x * (x + 1))) * ((2 - x) / 2) = 1 - (1 + x + x ^ 2 / 2 - x ^ 3 / 2) := by ring
  constructor
  · rintro ⟨_, hle1⟩
    have hnonpos : x * (x + 1) ≤ 0 := by nlinarith [div_pos h2mx zero_lt_two]
    rcases mul_nonpos_iff.mp hnonpos with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · have : x = 0 := by linarith
      subst this
      norm_num
    · exact ⟨by linarith, hx0⟩
  · rintro ⟨hge, hle⟩
    have hmul : 0 ≤ (-(x * (x + 1))) * ((2 - x) / 2) :=
      mul_nonneg (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (by linarith : 0 ≤ x + 1)])
        (div_pos h2mx zero_lt_two).le
    have hx3 : 0 ≤ -(x ^ 3 / 2) := by nlinarith [sq_nonneg x]
    have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Exact nonpositive real stability interval for adaptive IMQ-RBF Euler:
for $x \le 0$, $(x : \mathbb{C}) \in S_{\mathrm{IMQ}} \iff x \in [-1, 0]$. -/
theorem real_mem_stabilityRegion_imq_iff {x : ℝ} (hx : x ≤ 0) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval ↔ x ∈ Set.Icc (-1 : ℝ) 0 :=
  real_mem_stabilityRegion_imq_iff_of_lt (lt_of_le_of_lt hx zero_lt_two)

/-- Set-equality characterization of the nonpositive real stability interval for adaptive IMQ-RBF
Euler: $\{x \le 0 \mid (x : \mathbb{C}) \in S_{\mathrm{IMQ}}\} = [-1, 0]$. -/
theorem real_nonpos_stabilityRegion_imq_eq :
    {x : ℝ | x ≤ 0 ∧ (x : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval} =
      Set.Icc (-1 : ℝ) 0 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨hx, hm⟩ ↦ (real_mem_stabilityRegion_imq_iff hx).mp hm,
    fun hx ↦ ⟨hx.2, (real_mem_stabilityRegion_imq_iff hx.2).mpr hx⟩⟩

/-- Detached positive real witness showing `imqStabilityPoly` also has a bounded stability lobe in
`Re z > 0` (`z = 2` satisfies `R_IMQ(2) = 1`). -/
theorem pos_mem_stabilityRegion_imq :
    (2 : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval := by
  rw [Dahlquist.mem_stabilityRegion_iff, imqStabilityPoly_eval]
  norm_num

private lemma real_mem_stabilityRegion_iq_iff_of_lt {x : ℝ} (hx : x < 1 + Real.sqrt 5) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval ↔
      x ∈ Set.Icc (1 - Real.sqrt 5) 0 := by
  rw [Dahlquist.mem_stabilityRegion_iff, iqStabilityPoly_eval,
    show 1 + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 4 =
      ((1 + x + x ^ 2 / 2 - x ^ 3 / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_le, Set.mem_Icc]
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos_r : 0 < 1 + Real.sqrt 5 - x := sub_pos.mpr hx
  obtain ⟨_, hgt2, _, hlt3⟩ := sqrt5_bounds
  have hid : 1 - (1 + x + x ^ 2 / 2 - x ^ 3 / 4) =
      -(x * (x - (1 - Real.sqrt 5))) * ((1 + Real.sqrt 5 - x) / 4) := by nlinarith [hsqrt5_sq]
  constructor
  · rintro ⟨_, hle1⟩
    have hnonpos : x * (x - (1 - Real.sqrt 5)) ≤ 0 := by
      nlinarith [div_pos hpos_r (by norm_num : (0 : ℝ) < 4)]
    rcases mul_nonpos_iff.mp hnonpos with ⟨hx0, hxr⟩ | ⟨hx0, hxr⟩
    · have : x = 0 := by linarith
      subst this
      exact ⟨by linarith, le_rfl⟩
    · exact ⟨by linarith, hx0⟩
  · rintro ⟨hge, hle⟩
    have hprod : x * (x - (1 - Real.sqrt 5)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
    have hmul : 0 ≤ -(x * (x - (1 - Real.sqrt 5))) * ((1 + Real.sqrt 5 - x) / 4) :=
      mul_nonneg (by nlinarith) (div_pos hpos_r (by norm_num : (0 : ℝ) < 4)).le
    have hx3 : 0 ≤ -(x ^ 3 / 4) := by nlinarith [sq_nonneg x]
    have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Exact nonpositive real stability interval for adaptive IQ-RBF Euler:
for $x \le 0$, $(x : \mathbb{C}) \in S_{\mathrm{IQ}} \iff x \in [1 - \sqrt{5}, 0]$. -/
theorem real_mem_stabilityRegion_iq_iff {x : ℝ} (hx : x ≤ 0) :
    (x : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval ↔
      x ∈ Set.Icc (1 - Real.sqrt 5) 0 :=
  real_mem_stabilityRegion_iq_iff_of_lt
    (lt_of_le_of_lt hx (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]))

/-- Set-equality characterization of the nonpositive real stability interval for adaptive IQ-RBF
Euler: $\{x \le 0 \mid (x : \mathbb{C}) \in S_{\mathrm{IQ}}\} = [1 - \sqrt{5}, 0]$. -/
theorem real_nonpos_stabilityRegion_iq_eq :
    {x : ℝ | x ≤ 0 ∧ (x : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval} =
      Set.Icc (1 - Real.sqrt 5) 0 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨hx, hm⟩ ↦ (real_mem_stabilityRegion_iq_iff hx).mp hm,
    fun hx ↦ ⟨hx.2, (real_mem_stabilityRegion_iq_iff hx.2).mpr hx⟩⟩

/-- Detached positive real witness showing `iqStabilityPoly` also has a bounded stability lobe in
`Re z > 0` (`z = 7 / 2` satisfies `‖R_IQ(7 / 2)‖ = 3 / 32 ≤ 1`). -/
theorem pos_mem_stabilityRegion_iq :
    (7 / 2 : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
  rw [Dahlquist.mem_stabilityRegion_iff, iqStabilityPoly_eval]
  norm_num

/-- Strict containment of the nonpositive real stability intervals from Figure 1 (``):
$[-1, 0] \subset [1 - \sqrt{5}, 0] \subset [-2, 0]$, witnessed by $-11/10$ and $-3/2$. -/
theorem real_stabilityInterval_ssubset :
    Set.Icc (-1 : ℝ) 0 ⊂ Set.Icc (1 - Real.sqrt 5) 0 ∧
      Set.Icc (1 - Real.sqrt 5) 0 ⊂ Set.Icc (-2 : ℝ) 0 := by
  obtain ⟨h11, hgt2, h32, hlt3⟩ := sqrt5_bounds
  refine ⟨⟨Set.Icc_subset_Icc_left (by linarith), ?_⟩,
    ⟨Set.Icc_subset_Icc_left (by linarith), ?_⟩⟩
  · intro hsub
    have hmem : (-11 / 10 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := hsub ⟨by linarith, by norm_num⟩
    norm_num at hmem
  · intro hsub
    have hmem : (-3 / 2 : ℝ) ∈ Set.Icc (1 - Real.sqrt 5) 0 := hsub ⟨by norm_num, by norm_num⟩
    linarith [hmem.1]

/-- The nonpositive real stability set of the un-truncated IMQ Dahlquist amplification factor
`imqDahlquistAmpReal` (with nonsingular denominator $1 - x^2 > 0$) is strictly smaller than
`[-1, 0]`, witnessed by `-3 / 4 ∈ [-1, 0]` (where `|imqDahlquistAmpReal (-3 / 4)| > 1`). -/
theorem imqDahlquistAmpReal_nonpos_stability_ssubset :
    {x : ℝ | x ≤ 0 ∧ 0 < 1 - x ^ 2 ∧ |imqDahlquistAmpReal x| ≤ 1} ⊂ Set.Icc (-1 : ℝ) 0 := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · have hx_sq : x ^ 2 < 1 := by linarith [hx.2.1]
    have hx_ge : -1 ≤ x := by nlinarith
    exact ⟨hx_ge, hx.1⟩
  · have hmem := hsub (by norm_num : (-3 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 0)
    have hval : imqDahlquistAmpReal (-3 / 4) =
        (43 / 64 : ℝ) / Real.sqrt (7 / 16) := by
      rw [imqDahlquistAmpReal_apply]
      norm_num
    have hsq_lt : (Real.sqrt (7 / 16)) ^ 2 = 7 / 16 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt (7 / 16) := Real.sqrt_pos.mpr (by norm_num)
    have hle1 : (43 / 64 : ℝ) ≤ Real.sqrt (7 / 16) := by
      have hle : |imqDahlquistAmpReal (-3 / 4)| ≤ 1 := hmem.2.2
      rw [hval, abs_div, abs_of_pos (by norm_num), abs_of_pos hs_pos, div_le_one hs_pos] at hle
      exact hle
    have hsq_ge : (43 / 64 : ℝ) ^ 2 ≤ (Real.sqrt (7 / 16)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hle1 2
    rw [hsq_lt] at hsq_ge
    norm_num at hsq_ge

private lemma real_mem_Icc_imq_of_nonpos_le_one {x : ℝ} (hx0 : x ≤ 0)
    (hle1 : 1 + x + x ^ 2 / 2 - x ^ 3 / 2 ≤ 1) : x ∈ Set.Icc (-1 : ℝ) 0 := by
  have hpoly_le : |1 + x + x ^ 2 / 2 - x ^ 3 / 2| ≤ 1 := by
    by_contra hnot
    rw [not_le, lt_abs] at hnot
    rcases hnot with hgt | hlt
    · linarith
    · have hlt2 : x < -1 := by
        by_contra hxge
        push Not at hxge
        have hmem' := (real_mem_stabilityRegion_imq_iff hx0).mpr ⟨hxge, hx0⟩
        rw [Dahlquist.mem_stabilityRegion_iff, imqStabilityPoly_eval,
          show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 2 =
            ((1 + x + x ^ 2 / 2 - x ^ 3 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le] at hmem'
        linarith
      have hpoly : 1 < 1 + x + x ^ 2 / 2 - x ^ 3 / 2 := by
        have hid : 1 + x + x ^ 2 / 2 - x ^ 3 / 2 - 1 = x * (x + 1) * (2 - x) / 2 := by ring
        have hpos : 0 < x * (x + 1) * (2 - x) / 2 := by
          have h1 : 0 < x * (x + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
          have h2 : 0 < 2 - x := by linarith
          positivity
        linarith
      linarith
  have hmem_imq : (x : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval := by
    rw [Dahlquist.mem_stabilityRegion_iff, imqStabilityPoly_eval,
      show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 2 =
        ((1 + x + x ^ 2 / 2 - x ^ 3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact hpoly_le
  exact (real_mem_stabilityRegion_imq_iff hx0).mp hmem_imq

private lemma real_mem_Icc_iq_of_nonpos_le_one {x : ℝ} (hx0 : x ≤ 0)
    (hle1 : 1 + x + x ^ 2 / 2 - x ^ 3 / 4 ≤ 1) : x ∈ Set.Icc (1 - Real.sqrt 5) 0 := by
  have hpoly_le : |1 + x + x ^ 2 / 2 - x ^ 3 / 4| ≤ 1 := by
    by_contra hnot
    rw [not_le, lt_abs] at hnot
    rcases hnot with hgt | hlt
    · linarith
    · have hlt_root : x < 1 - Real.sqrt 5 := by
        by_contra hxge
        push Not at hxge
        have hmem' := (real_mem_stabilityRegion_iq_iff hx0).mpr ⟨hxge, hx0⟩
        rw [Dahlquist.mem_stabilityRegion_iff, iqStabilityPoly_eval,
          show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 4 =
            ((1 + x + x ^ 2 / 2 - x ^ 3 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le] at hmem'
        linarith
      have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hid : 1 - (1 + x + x ^ 2 / 2 - x ^ 3 / 4) =
          -(x * (x - (1 - Real.sqrt 5))) * ((1 + Real.sqrt 5 - x) / 4) := by
        nlinarith [hsqrt5_sq]
      have hneg : 1 - (1 + x + x ^ 2 / 2 - x ^ 3 / 4) < 0 := by
        rw [hid]
        have h1 : 0 < x * (x - (1 - Real.sqrt 5)) :=
          mul_pos_of_neg_of_neg (by linarith [sqrt5_bounds.2.1]) (by linarith)
        have h2 : 0 < (1 + Real.sqrt 5 - x) / 4 := by
          linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
        nlinarith
      linarith
  have hmem_iq : (x : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
    rw [Dahlquist.mem_stabilityRegion_iff, iqStabilityPoly_eval,
      show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 4 =
        ((1 + x + x ^ 2 / 2 - x ^ 3 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact hpoly_le
  exact (real_mem_stabilityRegion_iq_iff hx0).mp hmem_iq

/-- The nonpositive real stability set of the degree-$5$ modified IMQ Dahlquist polynomial
`modImqDahlquistPoly` is strictly smaller than `[-1, 0]`, witnessed by `-1 ∈ [-1, 0]` (where
`modImqDahlquistPoly.eval (-1) = 3 / 2`). -/
theorem modImqDahlquistPoly_nonpos_stability_ssubset :
    {x : ℝ | x ≤ 0 ∧ (x : ℂ) ∈ Dahlquist.stabilityRegion modImqDahlquistPoly.eval} ⊂
      Set.Icc (-1 : ℝ) 0 := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hx with ⟨hx0, hmem⟩
    rw [Dahlquist.mem_stabilityRegion_iff, modImqDahlquistPoly_eval,
      show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 2 - (x : ℂ) ^ 5 / 2 =
        ((1 + x + x ^ 2 / 2 - x ^ 3 / 2 - x ^ 5 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at hmem
    have hx5 : 0 ≤ -(x ^ 5 / 2) := by
      have h : x ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hx0
      linarith
    exact real_mem_Icc_imq_of_nonpos_le_one hx0 (by linarith [hmem.2])
  · have hmem := hsub (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0)
    have hst := hmem.2
    rw [Dahlquist.mem_stabilityRegion_iff, modImqDahlquistPoly_eval,
      show (1 : ℂ) + ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) ^ 2 / 2 - ((-1 : ℝ) : ℂ) ^ 3 / 2 -
          ((-1 : ℝ) : ℂ) ^ 5 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real, Real.norm_eq_abs] at hst
    norm_num at hst

/-- In the non-singular collocation regime $1 - x^2 / 2 > 0$, the nonpositive real stability
set of the un-truncated IQ Dahlquist amplification function `iqDahlquistAmp` is strictly smaller
than `[1 - √5, 0]`, witnessed by `-1 ∈ [1 - √5, 0]` (where `iqDahlquistAmp (-1) = 5 / 4`). -/
theorem iqDahlquistAmp_nonpos_stability_ssubset :
    {x : ℝ | x ≤ 0 ∧ 0 < 1 - x ^ 2 / 2 ∧ (x : ℂ) ∈ Dahlquist.stabilityRegion iqDahlquistAmp} ⊂
      Set.Icc (1 - Real.sqrt 5) 0 := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hx with ⟨hx0, hden, hmem⟩
    have hcast :
        iqDahlquistAmp (x : ℂ) =
          (((x * (1 - x ^ 2 / 2) * (2 - x ^ 2 / 2) + 2) /
            (2 * (1 - x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [iqDahlquistAmp_apply]
      push_cast
      ring
    rw [Dahlquist.mem_stabilityRegion_iff, hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
      at hmem
    have hden2 : 2 - x ^ 2 ≠ 0 := by linarith
    have hdiff :
        (x * (1 - x ^ 2 / 2) * (2 - x ^ 2 / 2) + 2) / (2 * (1 - x ^ 2 / 2)) =
          1 + x + x ^ 2 / 2 - x ^ 3 / 4 + x ^ 4 / (4 * (1 - x ^ 2 / 2)) := by
      field_simp [hden.ne', hden2]
      ring
    have hnonneg : 0 ≤ x ^ 4 / (4 * (1 - x ^ 2 / 2)) := by positivity
    exact real_mem_Icc_iq_of_nonpos_le_one hx0 (by linarith [hmem.2])
  · have hmem := hsub (by exact ⟨by linarith [sqrt5_bounds.2.1], by norm_num⟩ :
      (-1 : ℝ) ∈ Set.Icc (1 - Real.sqrt 5) 0)
    have hst := hmem.2.2
    rw [Dahlquist.mem_stabilityRegion_iff, iqDahlquistAmp_apply,
      show (((-1 : ℝ) : ℂ) * (1 - ((-1 : ℝ) : ℂ) ^ 2 / 2) * (2 - ((-1 : ℝ) : ℂ) ^ 2 / 2) + 2) /
          (2 * (1 - ((-1 : ℝ) : ℂ) ^ 2 / 2)) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real, Real.norm_eq_abs] at hst
    norm_num at hst

/-- On $[-2, 0]$, the nonpositive real stability set of the degree-$7$ modified IQ Dahlquist
polynomial `modIqDahlquistPoly` is strictly smaller than `[1 - √5, 0]`, witnessed by
`-11 / 10 ∈ [1 - √5, 0]` (where `‖modIqDahlquistPoly.eval (-11 / 10)‖ > 1`). -/
theorem modIqDahlquistPoly_nonpos_stability_ssubset :
    {x : ℝ | -2 ≤ x ∧ x ≤ 0 ∧
      (x : ℂ) ∈ Dahlquist.stabilityRegion modIqDahlquistPoly.eval} ⊂
      Set.Icc (1 - Real.sqrt 5) 0 := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hx with ⟨hx2, hx0, hmem⟩
    rw [Dahlquist.mem_stabilityRegion_iff, modIqDahlquistPoly_eval,
      show (1 : ℂ) + (x : ℂ) + (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 4 -
          (x : ℂ) ^ 5 / 4 + (x : ℂ) ^ 7 / 16 =
        ((1 + x + x ^ 2 / 2 - x ^ 3 / 4 - x ^ 5 / 4 + x ^ 7 / 16 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at hmem
    have hrem : 0 ≤ -(x ^ 5 / 4) + x ^ 7 / 16 := by
      have hid : -(x ^ 5 / 4) + x ^ 7 / 16 = (-(x ^ 5)) * ((4 - x ^ 2) / 16) := by ring
      have hx5_nn : 0 ≤ -(x ^ 5) := by
        have h : x ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hx0
        linarith
      have hx2_le : x ^ 2 ≤ 4 := by nlinarith
      rw [hid]
      exact mul_nonneg hx5_nn (by linarith)
    exact real_mem_Icc_iq_of_nonpos_le_one hx0 (by linarith [hmem.2])
  · have hmem := hsub (by exact ⟨by linarith [sqrt5_bounds.1], by norm_num⟩ :
      (-11 / 10 : ℝ) ∈ Set.Icc (1 - Real.sqrt 5) 0)
    have hst := hmem.2.2
    rw [Dahlquist.mem_stabilityRegion_iff, modIqDahlquistPoly_eval,
      show (1 : ℂ) + ((-11 / 10 : ℝ) : ℂ) + ((-11 / 10 : ℝ) : ℂ) ^ 2 / 2 -
          ((-11 / 10 : ℝ) : ℂ) ^ 3 / 4 - ((-11 / 10 : ℝ) : ℂ) ^ 5 / 4 +
          ((-11 / 10 : ℝ) : ℂ) ^ 7 / 16 =
        ((1 + (-11 / 10 : ℝ) + (-11 / 10 : ℝ) ^ 2 / 2 - (-11 / 10 : ℝ) ^ 3 / 4 -
          (-11 / 10 : ℝ) ^ 5 / 4 + (-11 / 10 : ℝ) ^ 7 / 16 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hst
    norm_num at hst

/-! ### 4. Imaginary-Reach Separation Witnesses and Sanity Check (``) -/

private lemma normSq_ofReal_add_mul_I (a b : ℝ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a * a + b * b := by
  rw [Complex.normSq_apply]
  simp

/-- Imaginary-reach separation witness for adaptive IMQ-RBF Euler (Figure 1 ``):
$z = -0.6 + 1.05 i$ lies in `Dahlquist.stabilityRegion imqStabilityPoly.eval` with
$\mathrm{Im}\,z > 1$ and outside `Dahlquist.stabilityRegion eulerStabilityPoly.eval`. -/
theorem imq_imaginary_reach_witness :
    ∃ z : ℂ, z.re ≤ 0 ∧ 1 < z.im ∧
      z ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval ∧
      z ∉ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
  let z : ℂ := (-3 / 5 : ℝ) + (21 / 20 : ℝ) * Complex.I
  refine ⟨z, by simp [z]; norm_num, by simp [z]; norm_num, ?_, ?_⟩
  · have hval : imqStabilityPoly.eval z = ((-1711 / 2000 : ℝ) : ℂ) +
        ((6909 / 16000 : ℝ) : ℂ) * Complex.I := by
      rw [imqStabilityPoly_eval]
      apply Complex.ext <;> simp [z, pow_two, pow_three] <;> norm_num
    rw [Dahlquist.mem_stabilityRegion_iff, hval, ← sq_le_one_iff₀ (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, normSq_ofReal_add_mul_I]
    norm_num
  · intro hmem
    have him := euler_stabilityRegion_im_le_one hmem
    simp [z] at him
    norm_num at him

/-- Imaginary-reach separation witness for adaptive IQ-RBF Euler (Figure 1 ``):
$z = -0.7 + 1.2 i$ lies in `Dahlquist.stabilityRegion iqStabilityPoly.eval` with
$\mathrm{Im}\,z > 1$ and outside both `imqStabilityPoly` and `eulerStabilityPoly` stability
regions. -/
theorem iq_imaginary_reach_witness :
    ∃ z : ℂ, z.re ≤ 0 ∧ 1 < z.im ∧
      z ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval ∧
      z ∉ Dahlquist.stabilityRegion imqStabilityPoly.eval ∧
      z ∉ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
  let z : ℂ := (-7 / 10 : ℝ) + (6 / 5 : ℝ) * Complex.I
  refine ⟨z, by simp [z]; norm_num, by simp [z]; norm_num, ?_, ?_, ?_⟩
  · have hval : iqStabilityPoly.eval z = ((-3381 / 4000 : ℝ) : ℂ) +
        ((351 / 1000 : ℝ) : ℂ) * Complex.I := by
      rw [iqStabilityPoly_eval]
      apply Complex.ext <;> simp [z, pow_two, pow_three] <;> norm_num
    rw [Dahlquist.mem_stabilityRegion_iff, hval, ← sq_le_one_iff₀ (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, normSq_ofReal_add_mul_I]
    norm_num
  · have hval : imqStabilityPoly.eval z = ((-3031 / 2000 : ℝ) : ℂ) +
        ((171 / 500 : ℝ) : ℂ) * Complex.I := by
      rw [imqStabilityPoly_eval]
      apply Complex.ext <;> simp [z, pow_two, pow_three] <;> norm_num
    rw [Dahlquist.mem_stabilityRegion_iff, hval, not_le,
      ← one_lt_sq_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, normSq_ofReal_add_mul_I]
    norm_num
  · intro hmem
    have him := euler_stabilityRegion_im_le_one hmem
    simp [z] at him
    norm_num at him

/-- Concrete sanity check witnessing the strict nonpositive real stability interval separation
$[-1, 0] \subset [1 - \sqrt{5}, 0] \subset [-2, 0]$ at `-11 / 10` and `-3 / 2`. -/
theorem stability_intervals_sanity :
    (-11 / 10 : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval ∧
      (-11 / 10 : ℂ) ∉ Dahlquist.stabilityRegion imqStabilityPoly.eval ∧
      (-11 / 10 : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval ∧
      (-3 / 2 : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval ∧
      (-3 / 2 : ℂ) ∉ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
  have h11_iq : (-11 / 10 : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
    have hx : ((-11 / 10 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
      rw [real_mem_stabilityRegion_iq_iff (by norm_num)]
      exact ⟨by linarith [sqrt5_bounds.1], by norm_num⟩
    simpa using hx
  have h11_imq : (-11 / 10 : ℂ) ∉ Dahlquist.stabilityRegion imqStabilityPoly.eval := by
    have hnot : ¬ (((-11 / 10 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion imqStabilityPoly.eval) := by
      rw [real_mem_stabilityRegion_imq_iff (by norm_num)]
      norm_num
    simpa using hnot
  have h11_euler : (-11 / 10 : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
    have hx : ((-11 / 10 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
      rw [real_mem_stabilityRegion_euler_iff]
      norm_num
    simpa using hx
  have h32_euler : (-3 / 2 : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
    have hx : ((-3 / 2 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion eulerStabilityPoly.eval := by
      rw [real_mem_stabilityRegion_euler_iff]
      norm_num
    simpa using hx
  have h32_iq : (-3 / 2 : ℂ) ∉ Dahlquist.stabilityRegion iqStabilityPoly.eval := by
    have hnot : ¬ (((-3 / 2 : ℝ) : ℂ) ∈ Dahlquist.stabilityRegion iqStabilityPoly.eval) := by
      rw [real_mem_stabilityRegion_iq_iff (by norm_num)]
      have hlt : Real.sqrt 5 < 5 / 2 := sqrt5_bounds.2.2.1
      intro ⟨hle, _⟩
      linarith
    simpa using hnot
  exact ⟨h11_iq, h11_imq, h11_euler, h32_euler, h32_iq⟩

end Papers.arxiv_2105_05446
