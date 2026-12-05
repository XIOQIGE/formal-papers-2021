module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Feng, Biqian Feng, Yongpeng Wu, Li
   Shen, Wenjun Zhang, "MIMO Transmission Under Discrete Input Signal Constraints",
   arXiv:2106.15836 (v1), https://arxiv.org/abs/2106.15836. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15836.MaxwellBoltzmann

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Source Discrepancy Counterexamples for `arXiv:2106.15836v1`

This module formalizes concrete, machine-checked counterexamples verifying the typographical
discrepancies documented in `README.md#formalization-notes` for `ICCC210629.tex`:
1. **Missing minus sign in Eq. (4) (`\label{pyx}`, `ICCC210629.tex:119`)**:
   the printed formula $(\pi\sigma^2)^{-N_r}\exp(+\|\bar{\mathbf{y}} - \mathbf{\mu}\|^2 / \sigma^2)$
   is bounded below by $(\pi\sigma^2)^{-N_r} > 0$ everywhere on $\mathbb{C}^{N_r}$, hence is not
   integrable on $\mathbb{C}^{N_r}$ and cannot be a probability density.
2. **Strict inequality and missing PSD constraint in Proposition 1 (`\label{projection}`,
   `ICCC210629.tex:182`)**:
   for $N_t = 1$, $P = 1$, and $\hat{\mathbf{\Sigma}}_G = \mathbf{I}_1$, the formula (10) yields
   $\mathbf{\Pi} = \mathbf{I}_1$ with $\mathrm{trace}(\mathbf{\Pi}\mathbf{\Pi}^H) = 1 \not< 1$,
   and no minimizer of $\|\mathbf{\Sigma}_G - \mathbf{I}_1\|_F^2$ exists on the open set
   $\{\mathbf{\Sigma}_G : \mathrm{trace}(\mathbf{\Sigma}_G\mathbf{\Sigma}_G^H) < 1\}$.
3. **Subtraction typo in the Riemannian metric (`ICCC210629.tex:246`)**:
   the printed expression $\frac{1}{2}\mathrm{Re}\{\mathrm{trace}(\mathbf{Z}_1 - \mathbf{Z}_2)\}$
   vanishes on every nonzero tangent vector $\mathbf{Z} \in \mathcal{T}_{\mathbf{I}_1}\mathcal{S}$
   and is skew-symmetric rather than symmetric positive definite.
4. **Zero-power mutual information baseline (`ICCC210629.tex:320`)**:
   at $\mathbf{\Sigma}_G = \mathbf{0}$, all pairwise exponents vanish and
   $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}}) = 0$, illustrating the baseline for the
   monotonically non-decreasing (not non-increasing) objective sequence in Algorithm 4.

## Main declarations

* `printedUnnegatedCondPDF`, `printedUnnegatedCondPDF_ge_const`,
  `not_integrable_printedUnnegatedCondPDF`: counterexample to Eq. (4) without the minus sign.
* `psdTraceProj_one_not_lt_one`, `no_minimizer_on_strict_ball`: counterexample to the strict
  inequality in Proposition 1.
* `printedRiemannianMetric`, `printedRiemannianMetric_self_eq_zero`,
  `printedRiemannianMetric_skew`: counterexample to the printed Riemannian metric formula.
* `mimoMutualInfo_sigmaG_zero`: vanishing of mutual information at zero transmit power.

## Source correspondence

* `\label{pyx}` (`ICCC210629.tex:119`): `printedUnnegatedCondPDF`,
  `not_integrable_printedUnnegatedCondPDF`.
* `\label{projection}` (`ICCC210629.tex:182`): `psdTraceProj_one_not_lt_one`,
  `no_minimizer_on_strict_ball`.
* Section III-B metric (`ICCC210629.tex:246`): `printedRiemannianMetric`,
  `printedRiemannianMetric_self_eq_zero`, `printedRiemannianMetric_skew`.
* Section III-C monotonicity wording (`ICCC210629.tex:320`): `mimoMutualInfo_sigmaG_zero`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.Frobenius
open MeasureTheory

namespace Papers.arxiv_2106_15836

/-! ### 1. Missing Minus Sign in Eq. (4) -/

section ErratumCondPDF

/-- Literal Eq. (4) printed in `ICCC210629.tex:119` without the minus sign in the exponent. -/
noncomputable def printedUnnegatedCondPDF (N_r : ℕ) (σ : ℝ)
    (mean y : Fin N_r → ℂ) : ℝ :=
  (Real.pi * σ ^ 2)⁻¹ ^ N_r * Real.exp (vecNormSq (y - mean) / σ ^ 2)

/-- For $\sigma \ne 0$, the un-negated formula is everywhere at least $(\pi\sigma^2)^{-N_r} > 0$. -/
theorem printedUnnegatedCondPDF_ge_const (N_r : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (mean y : Fin N_r → ℂ) :
    (Real.pi * σ ^ 2)⁻¹ ^ N_r ≤ printedUnnegatedCondPDF N_r σ mean y := by
  have hpi : 0 < (Real.pi * σ ^ 2)⁻¹ ^ N_r := by positivity
  have hexp : 1 ≤ Real.exp (vecNormSq (y - mean) / σ ^ 2) :=
    Real.one_le_exp (div_nonneg (vecNormSq_nonneg _) (sq_nonneg σ))
  unfold printedUnnegatedCondPDF
  nlinarith

/-- Consequently, for $N_r = 1$ and $\sigma = 1$, the un-negated formula is not integrable on
$\mathbb{C}^1$ (with respect to Lebesgue measure), so it cannot define a probability density. -/
theorem not_integrable_printedUnnegatedCondPDF :
    ¬ Integrable (printedUnnegatedCondPDF 1 1 0) (volume : Measure (Fin 1 → ℂ)) := by
  intro hint
  have hconst : Integrable (fun _ : Fin 1 → ℂ ↦ (Real.pi * (1 : ℝ) ^ 2)⁻¹ ^ 1)
      (volume : Measure (Fin 1 → ℂ)) := by
    refine hint.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact printedUnnegatedCondPDF_ge_const 1 one_ne_zero 0 y
  have hne : ((Real.pi * (1 : ℝ) ^ 2)⁻¹ ^ 1) ≠ 0 := by positivity
  have hfin := (integrable_const_iff.mp hconst).resolve_left hne
  have huniv_ne_top : (volume : Measure (Fin 1 → ℂ)) Set.univ ≠ ⊤ := hfin.measure_univ_lt_top.ne
  have hb1_ne_top : (volume : Measure (Fin 1 → ℂ)) (Metric.ball 0 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hb1_pos : 0 < ((volume : Measure (Fin 1 → ℂ)) (Metric.ball 0 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' hb1_ne_top
  set U : ℝ := ((volume : Measure (Fin 1 → ℂ)) Set.univ).toReal
  set B : ℝ := ((volume : Measure (Fin 1 → ℂ)) (Metric.ball 0 1)).toReal
  set r : ℝ := U / B + 2
  have hr_ge_one : 1 ≤ r := by
    have : 0 ≤ U / B := div_nonneg ENNReal.toReal_nonneg (le_of_lt hb1_pos)
    linarith
  have hdim_ne : Module.finrank ℝ (Fin 1 → ℂ) ≠ 0 := Nat.ne_of_gt Module.finrank_pos
  have hr_pow : r ≤ r ^ Module.finrank ℝ (Fin 1 → ℂ) := le_self_pow₀ hr_ge_one hdim_ne
  have hball_le :
      ((volume : Measure (Fin 1 → ℂ)) (Metric.ball 0 r)).toReal ≤ U :=
    ENNReal.toReal_mono huniv_ne_top (measure_mono (Set.subset_univ _))
  have hball_eq :
      ((volume : Measure (Fin 1 → ℂ)) (Metric.ball 0 r)).toReal =
        r ^ Module.finrank ℝ (Fin 1 → ℂ) * B := by
    rw [Measure.addHaar_ball volume (0 : Fin 1 → ℂ) (by linarith : 0 ≤ r),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hprod_le : r * B ≤ U := by
    have : r * B ≤ r ^ Module.finrank ℝ (Fin 1 → ℂ) * B :=
      mul_le_mul_of_nonneg_right hr_pow (le_of_lt hb1_pos)
    linarith
  have hcancel : r * B = U + 2 * B := by
    dsimp only [r]
    field_simp [ne_of_gt hb1_pos]
  linarith

end ErratumCondPDF

/-! ### 2. Strict Inequality in Proposition 1 -/

section ErratumProjection

/-- For $N_t = 1$, $P = 1$, and $\hat{\mathbf{\Sigma}}_G = \mathbf{I}_1$, the projection
formula (10) produces $\mathbf{\Pi} = \mathbf{I}_1$ with
$\mathrm{trace}(\mathbf{\Pi}\mathbf{\Pi}^H) = 1$, violating the strict inequality
$\mathrm{trace}(\mathbf{\Sigma}_G\mathbf{\Sigma}_G^H) < 1$ printed in Proposition 1. -/
theorem psdTraceProj_one_not_lt_one :
    let hI : (1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := Matrix.isHermitian_one
    ¬ ((psdTraceProj 1 hI * (psdTraceProj 1 hI)ᴴ).trace.re < 1) := by
  intro _
  let hI : (1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := Matrix.isHermitian_one
  have hpos : hI.posSemidefPart = 1 := Matrix.IsHermitian.posSemidefPart_one
  have hne : hI.posSemidefPart ≠ 0 := by
    rw [hpos]
    exact one_ne_zero
  have htr := trace_psdTraceProj_mul_conjTranspose (P := 1) zero_le_one hI hne
  change ¬ (((psdTraceProj 1 hI * (psdTraceProj 1 hI)ᴴ).trace).re < 1)
  rw [htr, Complex.ofReal_re]
  exact lt_irrefl 1

/-- Moreover, on the open set $\{\mathbf{\Sigma}_G \in \mathbb{C}^{1 \times 1} :
\mathrm{trace}(\mathbf{\Sigma}_G \mathbf{\Sigma}_G^H) < 1\}$, no minimizer of
$\|\mathbf{\Sigma}_G - \mathbf{I}_1\|_F^2$ exists. -/
theorem no_minimizer_on_strict_ball :
    ¬ ∃ S_star : Matrix (Fin 1) (Fin 1) ℂ,
      (S_star * S_starᴴ).trace.re < 1 ∧
      ∀ S_G : Matrix (Fin 1) (Fin 1) ℂ, (S_G * S_Gᴴ).trace.re < 1 →
        ‖S_star - 1‖ ^ 2 ≤ ‖S_G - 1‖ ^ 2 := by
  rintro ⟨S_star, hlt, hmin⟩
  have hnorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2 = 1 := by
      rw [← re_trace_mul_conjTranspose_eq_frobenius_norm_sq]
      simp
    nlinarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℂ)]
  have htr_star : (S_star * S_starᴴ).trace.re = ‖S_star‖ ^ 2 :=
    re_trace_mul_conjTranspose_eq_frobenius_norm_sq S_star
  rw [htr_star] at hlt
  have hnorm_lt : ‖S_star‖ < 1 := by nlinarith [norm_nonneg S_star]
  have hdist_pos : 0 < ‖S_star - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [heq, hnorm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  set r : ℝ := max (1 - ‖S_star - 1‖ / 2) 0
  have hr_nonneg : 0 ≤ r := le_max_right _ _
  have hr_lt_one : r < 1 := max_lt (by linarith) zero_lt_one
  let S_test : Matrix (Fin 1) (Fin 1) ℂ := (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have htest_tr : (S_test * S_testᴴ).trace.re < 1 := by
    rw [re_trace_mul_conjTranspose_eq_frobenius_norm_sq]
    have hnorm_test : ‖S_test‖ = r := by
      simp [S_test, norm_smul, Real.norm_of_nonneg hr_nonneg, hnorm_one]
    rw [hnorm_test]
    nlinarith
  have htest_dist : ‖S_test - 1‖ < ‖S_star - 1‖ := by
    have hsub : S_test - (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        ((r - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp only [S_test, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_one, mul_one,
      abs_of_neg (sub_neg.mpr hr_lt_one), neg_sub]
    have : 1 - ‖S_star - 1‖ / 2 ≤ r := le_max_left _ _
    linarith
  have hsq_le := hmin S_test htest_tr
  have hsq_lt : ‖S_test - 1‖ ^ 2 < ‖S_star - 1‖ ^ 2 := by
    nlinarith [norm_nonneg (S_test - 1)]
  linarith

end ErratumProjection

/-! ### 3. Subtraction Misprint in the Riemannian Metric (`ICCC210629.tex:246`) -/

section ErratumRiemannianMetric

/-- Literal Riemannian metric expression printed in `ICCC210629.tex:246` with subtraction
$\mathbf{Z}_1 - \mathbf{Z}_2$ in place of $\mathbf{Z}_1^H \mathbf{Z}_2$. -/
noncomputable def printedRiemannianMetric {N_t : ℕ}
    (Z₁ Z₂ : Matrix (Fin N_t) (Fin N_t) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Z₁ - Z₂).trace.re

/-- The printed formula vanishes identically on the diagonal, even for the nonzero tangent
vector $\mathbf{Z} = i\,\mathbf{I}_1 \in \mathcal{T}_{\mathbf{I}_1}\mathcal{S}$. -/
theorem printedRiemannianMetric_self_eq_zero :
    let Z : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    Z ∈ stiefelTangentComplex (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    Z ≠ 0 ∧
    printedRiemannianMetric Z Z = 0 := by
  intro Z
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stiefelTangentComplex_one_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Z]
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Z] at h00
  · simp [printedRiemannianMetric]

/-- Moreover, the printed formula is skew-symmetric rather than symmetric. -/
theorem printedRiemannianMetric_skew {N_t : ℕ}
    (Z₁ Z₂ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    printedRiemannianMetric Z₁ Z₂ = -printedRiemannianMetric Z₂ Z₁ := by
  simp only [printedRiemannianMetric]
  have hneg : Z₁ - Z₂ = -(Z₂ - Z₁) := (neg_sub Z₂ Z₁).symm
  rw [hneg, Matrix.trace_neg, Complex.neg_re]
  ring

end ErratumRiemannianMetric

/-! ### 4. Monotonicity Direction in Section III-C (`ICCC210629.tex:320`) -/

section ErratumMonotonicity

/-- At $\mathbf{\Sigma}_G = \mathbf{0}$, all pairwise exponents $a_{i,q}$ vanish identically, so
the discrete-input MIMO mutual information $\mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})$ equals
$0$. -/
theorem mimoMutualInfo_sigmaG_zero {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    mimoMutualInfo p Sigma_H 0 Φ Δ σ = 0 := by
  have ha0 : ∀ x_i x_p v, pairwiseExponent Sigma_H 0 Φ Δ σ x_i x_p v = 0 := by
    intro x_i x_p v
    simp [pairwiseExponent_def]
  have hsum_pmf : ∑ q : Fin N_t → Fin L × Fin L, (p q).toReal = 1 := by
    have hsum_enn : ∑ q : Fin N_t → Fin L × Fin L, p q = 1 :=
      (p.2.unique (hasSum_fintype p.1)).symm
    rw [← ENNReal.toReal_sum (fun q _ ↦ PMF.apply_ne_top p q), hsum_enn, ENNReal.toReal_one]
  rw [mimoMutualInfo_def]
  suffices h0 : ∑ idx : Fin N_t → Fin L × Fin L,
      (p idx).toReal *
        (Real.logb 2 (p idx).toReal +
          ∫ v : Fin N_r → ℂ,
            complexGaussianPDF N_r σ v *
              Real.logb 2
                (∑ q : Fin N_t → Fin L × Fin L,
                  ((p q).toReal / (p idx).toReal) *
                    Real.exp (-pairwiseExponent Sigma_H 0 Φ Δ σ
                      (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v))) = 0 by
    rw [h0, neg_zero]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p idx).toReal) with hp0 | hp_pos
  · simp [← hp0]
  · simp_rw [ha0, neg_zero, Real.exp_zero, mul_one, ← Finset.sum_div, hsum_pmf]
    rw [Real.logb_div one_ne_zero (ne_of_gt hp_pos), Real.logb_one, zero_sub,
      integral_mul_const, integral_complexGaussianPDF N_r hσ, one_mul, add_neg_cancel, mul_zero]

end ErratumMonotonicity

end Papers.arxiv_2106_15836
