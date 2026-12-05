module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SampleCovarianceLimit

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# High-Strip Stieltjes Contraction Core (`arXiv:2103.03204v1`)

This module formalizes the deterministic high-strip resolvent contraction core for Lemma
`\ref{l:mean}` (`\eqref{fn1}`–`\eqref{Del}`) and the Pastur–Stieltjes fixed-point equation
for `weightedSampleStieltjesMeasure (ws Set.univ) |ws|`:

1. `stieltjes_diff_bound`: pointwise bound on `‖∫ (1 + x q)⁻¹ dws_n(x) - (1 + x f)⁻¹ dws_n(x)‖`.
2. `contraction_limit_of_approx_stieltjes`: uniform contraction in `Im(w) > η₀` proving
   `f_n(w) → resolventTransform μ w`.
3. `pasturStieltjes_eq_of_isSignedWeightLimitMeasure`: the Pastur–Stieltjes equation
   `z f(z) = -1 + f(z) ∫ (1 + ξ f(z))⁻¹ dws(ξ)` off `ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  Lemma `\ref{l:mean}` (`\eqref{fn1}`–`\eqref{Del}`).

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204


/-! ### 1. High-strip contraction and Pastur–Stieltjes fixed-point equation -/

section ConvergenceInMean

lemma integral_sq_ge_sq_integral_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  have hv := variance_nonneg g P; rw [variance_eq_sub hg] at hv
  simpa only [Pi.pow_apply] using sub_nonneg.mp hv

lemma integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → ℝ} (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    (∫ ω, g ω * h ω ∂P) ^ 2 ≤ (∫ ω, g ω ^ 2 ∂P) * (∫ ω, h ω ^ 2 ∂P) := by
  have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hh2 := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  have hgh : Integrable (fun ω ↦ g ω * h ω) P := hg.integrable_mul hh
  set A := ∫ ω, g ω ^ 2 ∂P; set B := ∫ ω, g ω * h ω ∂P; set C := ∫ ω, h ω ^ 2 ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hq (a b : ℝ) : 0 ≤ a ^ 2 * A - 2 * a * b * B + b ^ 2 * C := by
    have hnn : 0 ≤ ∫ ω, (a * g ω - b * h ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add ((hg2.const_mul (a ^ 2)).sub (hgh.const_mul (2 * a * b)))
      (hh2.const_mul (b ^ 2))
    have h2 := integral_sub (hg2.const_mul (a ^ 2)) (hgh.const_mul (2 * a * b))
    rw [integral_const_mul, integral_const_mul] at h2
    simp only [Pi.sub_apply] at h1
    rw [h2, integral_const_mul] at h1
    have heq : (fun ω ↦ (a * g ω - b * h ω) ^ 2) =
        ((fun ω ↦ a ^ 2 * g ω ^ 2) - (fun ω ↦ 2 * a * b * (g ω * h ω))) +
          (fun ω ↦ b ^ 2 * h ω ^ 2) :=
      funext fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq] at hnn
    change 0 ≤ ∫ ω, (a ^ 2 * g ω ^ 2 - 2 * a * b * (g ω * h ω) + b ^ 2 * h ω ^ 2) ∂P at hnn
    rw [h1] at hnn
    exact hnn
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by_contra fun hBne ↦ by
      have h1 := hq ((C + 1) / (2 * B)) 1
      rw [← hA0, mul_zero, zero_sub, one_pow, one_mul] at h1
      have : 2 * ((C + 1) / (2 * B)) * 1 * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have := hq B A; nlinarith

lemma norm_inv_one_add_mul_mean_resolvent_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Ω → Matrix ι ι ℝ} (hM : ∀ ω, (M ω).IsHermitian)
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P)
    {z : ℂ} (hz : 1 ≤ z.im) (x : ℝ) :
    let fz : ℂ := ∫ ω, resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ) z ∂P
    1 + (x : ℂ) * fz ≠ 0 ∧ ‖(1 + (x : ℂ) * fz)⁻¹‖ ≤ 2 + 4 * |x| := by
  intro fz
  have hz_pos : 0 < z.im := zero_lt_one.trans_le hz
  let s : Ω → ℂ := fun ω ↦ resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ) z
  have hs_meas : AEStronglyMeasurable s P := by
    let B : Ω → Matrix ι ι ℝ := fun ω i j ↦ (hmeas i j).mk (fun ω' ↦ M ω' i j) ω
    let M' : Ω → Matrix ι ι ℝ := fun ω ↦ (1 / 2 : ℝ) • (B ω + (B ω)ᵀ)
    have hM'_meas : Measurable M' := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (((hmeas i j).measurable_mk).add ((hmeas j i).measurable_mk)).const_mul (1 / 2 : ℝ)
    have hM'_ae : M' =ᵐ[P] M := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hmeas i j).ae_eq_mk.symm]
        with ω hω
      ext i j
      have hMT : M ω j i = M ω i j := by
        simpa only [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun (hM ω).eq i) j
      change (1 / 2 : ℝ) * (B ω i j + B ω j i) = M ω i j
      dsimp only [B]; rw [hω i j, hω j i]; linarith [hMT]
    have hae_s : (fun ω ↦ ((Fintype.card ι : ℂ)⁻¹) *
        (((M' ω).map Complex.ofReal - z • 1)⁻¹).trace) =ᵐ[P] s := by
      filter_upwards [hM'_ae] with ω hω
      dsimp only [s]; rw [resolventTransform_spectralMeasure_real (hM ω) hz_pos.ne', hω]
    have hshift : Measurable (fun S : Matrix ι ι ℝ ↦ S.map Complex.ofReal - z • 1) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ by
        simp only [Matrix.sub_apply, Matrix.map_apply]
        exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub
          measurable_const
    exact (measurable_const.mul ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp
      (TauCeti.measurable_matrix_inv.comp
        (hshift.comp hM'_meas)))).aestronglyMeasurable.congr hae_s
  have hs_bdd (ω : Ω) : ‖s ω‖ ≤ (z.im)⁻¹ := by
    have hb := norm_resolventTransform_le
      (μ := ((M ω).spectralMeasure (hM ω) : Measure ℝ)) hz_pos.ne'
    rwa [probReal_univ, mul_one, abs_of_pos hz_pos] at hb
  have hs_int : Integrable s P := Integrable.of_bound hs_meas (z.im)⁻¹ (ae_of_all _ hs_bdd)
  have him_pt (ω : Ω) : z.im * ‖s ω‖ ^ 2 ≤ (s ω).im := by
    let μω : Measure ℝ := ((M ω).spectralMeasure (hM ω) : Measure ℝ)
    let g : ℝ → ℝ := fun t ↦ ‖resolvent (R := ℝ) z t‖
    have hres_cont : Continuous (resolvent (R := ℝ) z) := by
      rw [show resolvent (R := ℝ) z = fun t : ℝ ↦ ((t : ℂ) - z)⁻¹ from
        funext fun t ↦ by simp [resolvent, Ring.inverse_eq_inv']]
      exact Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun t h0 ↦
        hz_pos.ne' (by simpa using congrArg Complex.im h0)
    have hg_lp : MemLp g 2 μω := MemLp.of_bound
      (continuous_norm.comp hres_cont).aestronglyMeasurable (z.im)⁻¹ (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← abs_of_pos hz_pos]
        exact Complex.norm_resolvent_real_le z t hz_pos.ne')
    have hsn : ‖s ω‖ ≤ ∫ t, g t ∂μω := by
      dsimp only [s]; rw [resolventTransform_apply]; exact norm_integral_le_integral_norm _
    have him_eq : (s ω).im = z.im * ∫ t, g t ^ 2 ∂μω := by
      dsimp only [s]; rw [im_resolventTransform, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hns : Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      simp only [g, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv, inv_pow,
        ← Complex.normSq_eq_norm_sq, hns, div_eq_mul_inv]
    rw [him_eq]; exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hsn 2).trans (integral_sq_ge_sq_integral_prob hg_lp))
      hz_pos.le
  have him_fz : z.im * ‖fz‖ ^ 2 ≤ fz.im := by
    have hs_norm_lp : MemLp (fun ω ↦ ‖s ω‖) 2 P :=
      MemLp.of_bound hs_meas.norm (z.im)⁻¹ (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hs_bdd ω)
    rw [show fz.im = ∫ ω, (s ω).im ∂P from
      by simpa [fz] using (Complex.imCLM.integral_comp_comm hs_int).symm]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_integral_le_integral_norm s) 2).trans (integral_sq_ge_sq_integral_prob hs_norm_lp))
      hz_pos.le).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((memLp_two_iff_integrable_sq_norm hs_meas).1
      (MemLp.of_bound hs_meas (z.im)⁻¹ (ae_of_all _ hs_bdd)) |>.const_mul z.im)
      (Complex.imCLM.integrable_comp hs_int) him_pt
  by_cases hsmall : ‖(x : ℂ) * fz‖ < 1 / 2
  · have htri : (1 : ℝ) / 2 ≤ ‖1 + (x : ℂ) * fz‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((x : ℂ) * fz))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h1; linarith
    refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) htri), ?_⟩
    rw [norm_inv]
    exact ((inv_anti₀ (by norm_num) htri).trans (by norm_num : ((1 : ℝ) / 2)⁻¹ ≤ 2)).trans
      (by linarith [abs_nonneg x])
  · push Not at hsmall; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hsmall
    have hξ_pos : 0 < |x| := by_contra fun hle ↦ by
      rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), zero_mul] at hsmall; norm_num at hsmall
    have him_ge : z.im / (4 * |x|) ≤ ‖1 + (x : ℂ) * fz‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (1 + (x : ℂ) * fz))
      rw [add_im, one_im, zero_add, im_ofReal_mul, abs_mul, div_le_iff₀ (by positivity)]
      have hsq4 : 1 / 4 ≤ (|x| * ‖fz‖) ^ 2 :=
        (by norm_num : (1 : ℝ) / 4 ≤ (1 / 2) ^ 2).trans (pow_le_pow_left₀ (by norm_num) hsmall 2)
      rw [abs_of_nonneg ((mul_nonneg hz_pos.le (sq_nonneg _)).trans him_fz)]
      calc
        z.im = 4 * z.im * (1 / 4) := by ring
        _ ≤ 4 * z.im * (|x| * ‖fz‖) ^ 2 := by gcongr
        _ = 4 * |x| ^ 2 * (z.im * ‖fz‖ ^ 2) := by ring
        _ ≤ 4 * |x| ^ 2 * fz.im := by gcongr
        _ = |x| * fz.im * (4 * |x|) := by ring
    have hpos : 0 < z.im / (4 * |x|) := div_pos hz_pos (by positivity)
    have hinv : ‖1 + (x : ℂ) * fz‖⁻¹ ≤ 4 * |x| / z.im := by
      rw [← inv_div]; exact inv_anti₀ hpos him_ge
    have hdiv : 4 * |x| / z.im ≤ 4 * |x| := div_le_self (by positivity) hz
    refine ⟨norm_pos_iff.mp (hpos.trans_le him_ge), ?_⟩; rw [norm_inv]; linarith

/-- Pointwise resolvent-averaging bound (`Lemma \ref{l:mean}`): bounds the difference between the
`ws_n`-integral of `E[U / (1 + x q)]` and `E[U] * ∫ (1 + x f_n)⁻¹ dws_n(x)` in terms of the
variance of `q`, the mean error `ε_q`, and the spread `Δ ≥ ‖f_{n,α} - f_n‖`. -/
theorem stieltjes_diff_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ws_n : SignedMeasure ℝ} {M₁ C₄ C_U v_q ε_q Δ : ℝ}
    (hM₁_nn : 0 ≤ M₁) (_hC₄_nn : 0 ≤ C₄) (hCU : 0 ≤ C_U)
    (_hvq : 0 ≤ v_q) (hεq : 0 ≤ ε_q) (hΔ : 0 ≤ Δ)
    (htv_mom : ∀ p ∈ ({1, 2, 3} : Finset ℕ),
      Integrable (fun x : ℝ ↦ |x| ^ p) ws_n.totalVariation ∧
      ∫ x : ℝ, |x| ^ p ∂ws_n.totalVariation ≤ M₁)
    {q U : Ω → ℂ} {y2 : Ω → ℝ} {f_n f_na : ℂ}
    (hq_meas : AEMeasurable q P) (hU_meas : AEMeasurable U P) (hy2_lp : MemLp y2 2 P)
    (hy2_nn : ∀ ω, 0 ≤ y2 ω) (hy2_le : ∫ ω, y2 ω ∂P ≤ 2)
    (hq_norm : ∀ ω, ‖q ω‖ ≤ y2 ω) (hU_bdd : ∀ ω, ‖U ω‖ ≤ C_U * y2 ω)
    (hq_den : ∀ ω (x : ℝ), 1 + (x : ℂ) * q ω ≠ 0)
    (hU_div : ∀ ω (x : ℝ), ‖U ω / (1 + (x : ℂ) * q ω)‖ ≤ C_U * y2 ω)
    (hf_n_den : ∀ x : ℝ, 1 + (x : ℂ) * f_n ≠ 0 ∧ ‖(1 + (x : ℂ) * f_n)⁻¹‖ ≤ 2 + 4 * |x|)
    (hq_err : ‖(∫ ω, q ω ∂P) - f_na‖ ≤ ε_q) (hf_diff : ‖f_na - f_n‖ ≤ Δ)
    (hq_circ : ∫ ω, ‖q ω - ∫ ω', q ω' ∂P‖ * y2 ω ∂P ≤ Real.sqrt C₄ * Real.sqrt v_q) :
    ‖SignedMeasure.complexIntegral ws_n
        (fun x : ℝ ↦ ∫ ω, U ω / (1 + (x : ℂ) * q ω) ∂P) -
      (∫ ω, U ω ∂P) * SignedMeasure.complexIntegral ws_n
        (fun x ↦ (1 + (x : ℂ) * f_n)⁻¹)‖ ≤
    12 * C_U * M₁ * (Real.sqrt C₄ * Real.sqrt v_q + 2 * (ε_q + Δ)) := by
  have hy2_int : Integrable y2 P := hy2_lp.integrable one_le_two
  have hy2_sq_int : Integrable (fun ω ↦ y2 ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hy2_lp.aestronglyMeasurable).1 hy2_lp
  have hU_int : Integrable U P :=
    (hy2_int.const_mul C_U).mono' hU_meas.aestronglyMeasurable (.of_forall hU_bdd)
  have hdiv_meas (x : ℝ) : AEStronglyMeasurable (fun ω ↦ U ω / (1 + (x : ℂ) * q ω)) P :=
    (hU_meas.div (aemeasurable_const.add (aemeasurable_const.mul hq_meas))).aestronglyMeasurable
  have hdiv_int (x : ℝ) : Integrable (fun ω ↦ U ω / (1 + (x : ℂ) * q ω)) P :=
    (hy2_int.const_mul C_U).mono' (hdiv_meas x) (.of_forall fun ω ↦ hU_div ω x)
  have hsub_y2_le (ω : Ω) : ‖q ω - f_n‖ * y2 ω ≤ y2 ω ^ 2 + ‖f_n‖ * y2 ω := by
    have hnn := hy2_nn ω
    have h1 : ‖q ω - f_n‖ ≤ y2 ω + ‖f_n‖ := (norm_sub_le _ _).trans (add_le_add (hq_norm ω) le_rfl)
    nlinarith
  have hsub_y2_int : Integrable (fun ω ↦ ‖q ω - f_n‖ * y2 ω) P :=
    ((hy2_sq_int.add (hy2_int.const_mul ‖f_n‖)).mono'
      ((hq_meas.sub aemeasurable_const).aestronglyMeasurable.norm.mul hy2_lp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hy2_nn ω))]
        exact hsub_y2_le ω))
  have hsub_y2_l1 : ∫ ω, ‖q ω - f_n‖ * y2 ω ∂P ≤
      Real.sqrt C₄ * Real.sqrt v_q + 2 * (ε_q + Δ) := by
    have hdiff_le (ω : Ω) : ‖q ω - f_n‖ ≤ ‖q ω - ∫ ω', q ω' ∂P‖ + (ε_q + Δ) := by
      rw [show q ω - f_n = (q ω - ∫ ω', q ω' ∂P) +
        ((∫ ω', q ω' ∂P) - f_na) + (f_na - f_n) by ring]
      linarith [norm_add_le ((q ω - ∫ ω', q ω' ∂P) + ((∫ ω', q ω' ∂P) - f_na)) (f_na - f_n),
        norm_add_le (q ω - ∫ ω', q ω' ∂P) ((∫ ω', q ω' ∂P) - f_na)]
    have hq_lp : MemLp q 2 P := hy2_lp.mono' hq_meas.aestronglyMeasurable (.of_forall hq_norm)
    have hsp : (fun ω ↦ (‖q ω - ∫ ω', q ω' ∂P‖ + (ε_q + Δ)) * y2 ω) =
        fun ω ↦ ‖q ω - ∫ ω', q ω' ∂P‖ * y2 ω + (ε_q + Δ) * y2 ω := by ext ω; ring
    have hi1 : Integrable (fun ω ↦ ‖q ω - ∫ ω', q ω' ∂P‖ * y2 ω) P :=
      (hq_lp.sub (memLp_const _)).norm.integrable_mul hy2_lp
    have hm := integral_mono hsub_y2_int
      (by rw [hsp]; exact hi1.add (hy2_int.const_mul _)) fun ω ↦
        mul_le_mul_of_nonneg_right (hdiff_le ω) (hy2_nn ω)
    rw [hsp, integral_add hi1 (hy2_int.const_mul _), integral_const_mul] at hm
    nlinarith [add_nonneg hεq hΔ]
  let rem (x : ℝ) (ω : Ω) : ℂ :=
    (x : ℂ) * (U ω / (1 + (x : ℂ) * q ω)) * (q ω - f_n) * (1 + (x : ℂ) * f_n)⁻¹
  have hrem_bdd (x : ℝ) (ω : Ω) :
      ‖rem x ω‖ ≤ 6 * C_U * (|x| + |x| ^ 2) * (‖q ω - f_n‖ * y2 ω) := by
    have := hy2_nn ω
    dsimp only [rem]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb1 : |x| * ‖U ω / (1 + (x : ℂ) * q ω)‖ * ‖q ω - f_n‖ * ‖(1 + (x : ℂ) * f_n)⁻¹‖ ≤
        |x| * (C_U * y2 ω) * ‖q ω - f_n‖ * (2 + 4 * |x|) := by
      gcongr
      · exact hU_div ω x
      · exact (hf_n_den x).2
    have hb2 : |x| * (2 + 4 * |x|) ≤ 6 * (|x| + |x| ^ 2) := by
      nlinarith [abs_nonneg x, sq_nonneg |x|]
    have hmul : C_U * (|x| * (2 + 4 * |x|)) * (‖q ω - f_n‖ * y2 ω) ≤
        C_U * (6 * (|x| + |x| ^ 2)) * (‖q ω - f_n‖ * y2 ω) := by gcongr
    linarith [show |x| * (C_U * y2 ω) * ‖q ω - f_n‖ * (2 + 4 * |x|) =
      C_U * (|x| * (2 + 4 * |x|)) * (‖q ω - f_n‖ * y2 ω) by ring,
      show C_U * (6 * (|x| + |x| ^ 2)) * (‖q ω - f_n‖ * y2 ω) =
        6 * C_U * (|x| + |x| ^ 2) * (‖q ω - f_n‖ * y2 ω) by ring]
  have hrem_int (x : ℝ) : Integrable (rem x) P :=
    (hsub_y2_int.const_mul (6 * C_U * (|x| + |x| ^ 2))).mono'
      (((aestronglyMeasurable_const.mul (hdiv_meas x)).mul
        ((hq_meas.sub aemeasurable_const).aestronglyMeasurable)).mul
        aestronglyMeasurable_const) (.of_forall fun ω ↦ hrem_bdd x ω)
  have hrem_cont : Continuous (fun x : ℝ ↦ ∫ ω, rem x ω ∂P) := by
    rw [continuous_iff_continuousAt]; intro x₀; let R := |x₀| + 1
    refine continuousAt_of_dominated (F := rem)
      (bound := fun ω ↦ 6 * C_U * (R + R ^ 2) * (y2 ω ^ 2 + ‖f_n‖ * y2 ω))
      (.of_forall fun x ↦ (hrem_int x).aestronglyMeasurable) ?_
      ((hy2_sq_int.add (hy2_int.const_mul ‖f_n‖)).const_mul _)
      (.of_forall fun ω ↦ (((Complex.continuous_ofReal.mul
        (Continuous.div (continuous_const (y := U ω))
          (continuous_const.add (Complex.continuous_ofReal.mul
            (continuous_const (y := q ω)))) fun x ↦ hq_den ω x)).mul
        (continuous_const (y := q ω - f_n))).mul
        (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul
          (continuous_const (y := f_n)))) fun x ↦ (hf_n_den x).1)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine .of_forall fun ω ↦ (hrem_bdd x ω).trans ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxR : |x| ≤ R := by linarith [abs_sub_abs_le_abs_sub x x₀]
    have hsub := hsub_y2_le ω
    have hsub_nn : 0 ≤ ‖q ω - f_n‖ * y2 ω := mul_nonneg (norm_nonneg _) (hy2_nn ω)
    gcongr
  have hpt_x (x : ℝ) : (∫ ω, U ω / (1 + (x : ℂ) * q ω) ∂P) -
      (∫ ω, U ω ∂P) * (1 + (x : ℂ) * f_n)⁻¹ = -∫ ω, rem x ω ∂P := by
    rw [← integral_mul_const, ← integral_sub (hdiv_int x) (hU_int.mul_const _), ← integral_neg]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hqne := hq_den ω x; have hfne := (hf_n_den x).1
    dsimp only [rem]; field_simp [hqne, hfne]; ring
  have hintA : Integrable (fun x : ℝ ↦ ∫ ω, U ω / (1 + (x : ℂ) * q ω) ∂P)
      ws_n.totalVariation := by
    refine (integrable_const (2 * C_U)).mono' (Continuous.aestronglyMeasurable ?_)
      (.of_forall fun x ↦ (norm_integral_le_integral_norm _).trans
        ((integral_mono (hdiv_int x).norm (hy2_int.const_mul C_U) (hU_div · x)).trans
          (by rw [integral_const_mul]; nlinarith)))
    exact continuous_of_dominated (F := fun (x : ℝ) (ω : Ω) ↦ U ω / (1 + (x : ℂ) * q ω))
      (bound := fun ω ↦ C_U * y2 ω) hdiv_meas (fun x ↦ .of_forall fun ω ↦ hU_div ω x)
      (hy2_int.const_mul C_U) (.of_forall fun ω ↦ Continuous.div (continuous_const (y := U ω))
        (continuous_const.add (Complex.continuous_ofReal.mul (continuous_const (y := q ω))))
        fun (x : ℝ) ↦ hq_den ω x)
  have hintB : Integrable (fun x : ℝ ↦ (∫ ω, U ω ∂P) * (1 + (x : ℂ) * f_n)⁻¹)
      ws_n.totalVariation := by
    refine (((integrable_const 2).add ((htv_mom 1 (by simp)).1.const_mul 4)).const_mul
      ‖∫ ω, U ω ∂P‖).mono' (Continuous.aestronglyMeasurable (continuous_const.mul
        (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun x ↦ (hf_n_den x).1))) (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, pow_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf_n_den x).2 (norm_nonneg _)
  let B_rem : ℝ := 6 * C_U * (Real.sqrt C₄ * Real.sqrt v_q + 2 * (ε_q + Δ))
  have hrem_poly (x : ℝ) : ‖-∫ ω, rem x ω ∂P‖ ≤ B_rem * |x| + B_rem * |x| ^ 2 + 0 * |x| ^ 3 := by
    rw [norm_neg, zero_mul, add_zero]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hrem_int x).norm
      (hsub_y2_int.const_mul (6 * C_U * (|x| + |x| ^ 2))) (hrem_bdd x)).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsub_y2_l1 (by positivity)).trans_eq
      (by dsimp only [B_rem]; ring)
  have hB_nn : 0 ≤ B_rem := by dsimp only [B_rem]; positivity
  rw [← SignedMeasure.complexIntegral_const_mul,
    ← SignedMeasure.complexIntegral_sub ws_n hintA hintB]
  simp_rw [hpt_x]
  exact (norm_complexIntegral_tilted_le_of_poly hM₁_nn htv_mom hrem_cont.neg
    hB_nn hB_nn le_rfl hrem_poly).trans_eq (by dsimp only [B_rem]; ring)

private lemma norm_sub_mean_sq_le_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P) + 8 * (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
  have hmean_sub : ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
    rw [← integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      (integral_sq_ge_sq_integral_prob (hX.sub hY).norm)
  have hpt (ω : Ω) : ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ≤
      2 * ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 +
        4 * (‖X ω - Y ω‖ ^ 2 + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2) := by
    have htri : ‖Y ω - ∫ ω', Y ω' ∂P‖ ≤ ‖X ω - ∫ ω', X ω' ∂P‖ +
        (‖X ω - Y ω‖ + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖) := by
      rw [show Y ω - ∫ ω', Y ω' ∂P = ((X ω - ∫ ω', X ω' ∂P) - (X ω - Y ω)) +
        (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P) by ring]
      have h1 := norm_add_le ((X ω - ∫ ω', X ω' ∂P) - (X ω - Y ω))
        (∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P)
      have h2 := norm_sub_le (X ω - ∫ ω', X ω' ∂P) (X ω - Y ω)
      linarith
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖X ω - ∫ ω', X ω' ∂P‖ - (‖X ω - Y ω‖ + ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖)),
      sq_nonneg (‖X ω - Y ω‖ - ‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖)]
  have hYc := hY.sub (memLp_const (∫ ω', Y ω' ∂P))
  have hXc := hX.sub (memLp_const (∫ ω', X ω' ∂P))
  have hi_lhs := (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).1 hYc
  have hi_r1 := (memLp_two_iff_integrable_sq_norm hXc.aestronglyMeasurable).1 hXc
  have hi_r2 := (memLp_two_iff_integrable_sq_norm (hX.sub hY).aestronglyMeasurable).1 (hX.sub hY)
  have h1 := integral_add (hi_r1.const_mul 2)
    ((hi_r2.add (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2))).const_mul 4)
  rw [integral_const_mul, integral_const_mul] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_add hi_r2 (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2)),
    integral_const, probReal_univ, one_smul] at h1
  have hint := integral_mono hi_lhs
    ((hi_r1.const_mul 2).add
      ((hi_r2.add (integrable_const (‖∫ ω', X ω' ∂P - ∫ ω', Y ω' ∂P‖ ^ 2))).const_mul 4)) hpt
  simp only [Pi.add_apply] at hint
  rw [h1] at hint
  simp only [Pi.sub_apply] at hint
  linarith [hmean_sub]

theorem contraction_limit_of_approx_stieltjes
    {ws : SignedMeasure ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_eq : ∀ w : ℂ, w.im ≠ 0 →
      w * resolventTransform μ w = -1 + resolventTransform μ w *
        SignedMeasure.complexIntegral ws (fun x ↦ (1 + (x : ℂ) * resolventTransform μ w)⁻¹))
    {M₁ C_op C₄ c_lim : ℝ} (hM₁_nn : 0 ≤ M₁) (hCop_nn : 0 ≤ C_op)
    {ws_n : ℕ → SignedMeasure ℝ}
    (htv_mom : ∀ n p, p ∈ ({1, 2, 3} : Finset ℕ) →
      Integrable (fun x : ℝ ↦ |x| ^ p) (ws_n n).totalVariation ∧
      ∫ x : ℝ, |x| ^ p ∂(ws_n n).totalVariation ≤ M₁)
    (hws_univ_tend : Tendsto (fun n ↦ ws_n n Set.univ) atTop (𝓝 c_lim))
    (hws_int_tend : ∀ u : ℂ, 0 < u.im →
      (∀ x : ℝ, 1 + (x : ℂ) * u ≠ 0 ∧ ‖(1 + (x : ℂ) * u)⁻¹‖ ≤ ‖u‖ / u.im) →
      Tendsto (fun n ↦ SignedMeasure.complexIntegral (ws_n n) (fun x ↦ (1 + (x : ℂ) * u)⁻¹))
        atTop (𝓝 (SignedMeasure.complexIntegral ws (fun x ↦ (1 + (x : ℂ) * u)⁻¹))))
    {w : ℂ} (hw_ge1 : 1 ≤ w.im) (hw_pos : 0 < w.im) (hw_ne : w.im ≠ 0)
    (hw_high :
      let C_1 := |c_lim| + 1 + 42 * M₁
      let C_3 := |c_lim| + 1 + 6 * M₁
      let C_Δ := C_3 + 24 * M₁ + 24 * C_op * M₁
      max 1 (max (C_1 + 1) (C_3 + C_Δ + 1)) < w.im)
    {m : ℕ → ℕ} (hm_ev : ∀ᶠ n in atTop, 0 < m n)
    {f_n : ℕ → ℂ} (hf_n_norm : ∀ n, ‖f_n n‖ ≤ 1)
    (hf_n_den : ∀ n (x : ℝ), 1 + (x : ℂ) * f_n n ≠ 0 ∧ ‖(1 + (x : ℂ) * f_n n)⁻¹‖ ≤ 2 + 4 * |x|)
    {f_na tr_Q q_int : ∀ n, Fin (m n) → ℂ} {p_int : ∀ n, Fin (m n) → Fin (m n) → ℂ}
    {q_st : ∀ n, Fin (m n) → ℂ} {p_st : ∀ n, Fin (m n) → Fin (m n) → ℂ}
    {ε_tr ε_q ε_p v_q : ℕ → ℝ}
    (hε_tr_nn : ∀ n, 0 ≤ ε_tr n) (hε_q_nn : ∀ n, 0 ≤ ε_q n)
    (hε_p_nn : ∀ n, 0 ≤ ε_p n)
    (hε_tr_tend : Tendsto ε_tr atTop (𝓝 0)) (hε_q_tend : Tendsto ε_q atTop (𝓝 0))
    (hε_p_tend : Tendsto ε_p atTop (𝓝 0)) (hv_q_tend : Tendsto v_q atTop (𝓝 0))
    (hf_n_id : ∀ᶠ n in atTop, w * f_n n + 1 = ((m n : ℂ)⁻¹) * ∑ α : Fin (m n), q_st n α)
    (hf_na_id : ∀ᶠ n in atTop, ∀ α : Fin (m n),
      w * f_na n α + tr_Q n α = ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), p_st n α β)
    (htr_err : ∀ n (α : Fin (m n)), ‖1 - tr_Q n α‖ ≤ ε_tr n)
    (hq_mean_err : ∀ᶠ n in atTop, ∀ α : Fin (m n), ‖q_int n α - f_na n α‖ ≤ ε_q n)
    (hp_avg_err : ∀ᶠ n in atTop, ∀ α : Fin (m n),
      ‖((m n : ℂ)⁻¹) * ∑ β : Fin (m n), p_int n α β - f_na n α‖ ≤ ε_p n)
    (hq_st_err : ∀ᶠ n in atTop, ∀ β : Fin (m n),
      ‖q_st n β - q_int n β * SignedMeasure.complexIntegral (ws_n n)
        (fun x ↦ (1 + (x : ℂ) * f_n n)⁻¹)‖ ≤
      12 * M₁ * (Real.sqrt C₄ * Real.sqrt (v_q n) +
        2 * (ε_q n + ⨆ γ : Fin (m n), ‖f_na n γ - f_n n‖)))
    (hp_st_err : ∀ᶠ n in atTop, ∀ α β : Fin (m n),
      ‖p_st n α β - p_int n α β * SignedMeasure.complexIntegral (ws_n n)
        (fun x ↦ (1 + (x : ℂ) * f_n n)⁻¹)‖ ≤
      12 * C_op * M₁ * (Real.sqrt C₄ * Real.sqrt (v_q n) +
        2 * (ε_q n + ⨆ γ : Fin (m n), ‖f_na n γ - f_n n‖))) :
    Tendsto f_n atTop (𝓝 (resolventTransform μ w)) := by
  let C_1 : ℝ := |c_lim| + 1 + 42 * M₁
  let C_3 : ℝ := |c_lim| + 1 + 6 * M₁
  let C_Δ : ℝ := C_3 + 24 * M₁ + 24 * C_op * M₁
  let η₀ : ℝ := max 1 (max (C_1 + 1) (C_3 + C_Δ + 1))
  have hw_norm_ge : η₀ ≤ ‖w‖ :=
    hw_high.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  let Δ (n : ℕ) : ℝ := ⨆ α : Fin (m n), ‖f_na n α - f_n n‖
  let I_n (n : ℕ) (u : ℂ) : ℂ :=
    SignedMeasure.complexIntegral (ws_n n) (fun x ↦ (1 + (x : ℂ) * u)⁻¹)
  let R_fn (n : ℕ) : ℂ := (w * f_n n + 1) - f_n n * I_n n (f_n n)
  let R_na (n : ℕ) (α : Fin (m n)) : ℂ := (w * f_na n α + tr_Q n α) - f_na n α * I_n n (f_n n)
  have hI_fn_bound : ∀ᶠ n in atTop, ‖I_n n (f_n n)‖ ≤ C_3 := by
    filter_upwards [hws_univ_tend.eventually (Metric.ball_mem_nhds c_lim zero_lt_one)] with n hws1
    rw [Real.dist_eq] at hws1
    have hws_le : |ws_n n Set.univ| ≤ |c_lim| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (ws_n n Set.univ) c_lim]
    have hfn_split : (fun x : ℝ ↦ (1 + (x : ℂ) * f_n n)⁻¹) =
        fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) * f_n n * (1 + (x : ℂ) * f_n n)⁻¹ := by
      ext x; have hne := (hf_n_den n x).1; field_simp [hne]; ring
    have hpt_le (x : ℝ) : ‖(x : ℂ) * f_n n * (1 + (x : ℂ) * f_n n)⁻¹‖ ≤
        2 * |x| + 4 * |x| ^ 2 + 0 * |x| ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |x| * ‖f_n n‖ * ‖(1 + (x : ℂ) * f_n n)⁻¹‖ ≤ |x| * 1 * (2 + 4 * |x|) := by
        gcongr
        · exact hf_n_norm n
        · exact (hf_n_den n x).2
      linarith [show |x| * 1 * (2 + 4 * |x|) = 2 * |x| + 4 * |x| ^ 2 + 0 * |x| ^ 3 by ring]
    have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) * f_n n * (1 + (x : ℂ) * f_n n)⁻¹) :=
      (Complex.continuous_ofReal.mul continuous_const).mul (Continuous.inv₀
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun x ↦ (hf_n_den n x).1)
    have hint2 : Integrable (fun x : ℝ ↦ (x : ℂ) * f_n n * (1 + (x : ℂ) * f_n n)⁻¹)
        (ws_n n).totalVariation :=
      (((htv_mom n 1 (by simp)).1.const_mul 2).add ((htv_mom n 2 (by simp)).1.const_mul 4)).mono'
        hcont.aestronglyMeasurable (.of_forall fun x ↦ (hpt_le x).trans_eq (by simp))
    have hsub_int : I_n n (f_n n) = (ws_n n Set.univ : ℂ) -
        SignedMeasure.complexIntegral (ws_n n)
          (fun x : ℝ ↦ (x : ℂ) * f_n n * (1 + (x : ℂ) * f_n n)⁻¹) := by
      dsimp only [I_n]; rw [hfn_split,
        SignedMeasure.complexIntegral_sub (ws_n n) (integrable_const 1) hint2,
        SignedMeasure.complexIntegral_const, mul_one]
    have hpoly := norm_complexIntegral_tilted_le_of_poly hM₁_nn (htv_mom n) (a₁ := 2) (a₂ := 4)
      (a₃ := 0) hcont (by norm_num) (by norm_num) (by norm_num) hpt_le
    rw [hsub_int]; refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [C_3]; linarith
  have hR_fn_bound : ∀ᶠ n in atTop,
      ‖R_fn n‖ ≤ (C_3 + 24 * M₁) * ε_q n + 12 * M₁ * Real.sqrt C₄ * Real.sqrt (v_q n) +
        (C_3 + 24 * M₁) * Δ n := by
    filter_upwards [hm_ev, hf_n_id, hq_mean_err, hq_st_err, hI_fn_bound] with
      n hm_pos hfid hq_err hq_st hI_bdd
    have hm_pos' : (0 : ℝ) < m n := Nat.cast_pos.mpr hm_pos
    have hm_ne : (m n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hterm_le (β : Fin (m n)) : ‖q_st n β - f_n n * I_n n (f_n n)‖ ≤
        (C_3 + 24 * M₁) * ε_q n + 12 * M₁ * Real.sqrt C₄ * Real.sqrt (v_q n) +
          (C_3 + 24 * M₁) * Δ n := by
      have hΔ_le : ‖f_na n β - f_n n‖ ≤ Δ n :=
        le_ciSup (Finite.bddAbove_range fun α : Fin (m n) ↦ ‖f_na n α - f_n n‖) β
      have hdiff_c : ‖q_int n β - f_n n‖ ≤ ε_q n + Δ n := by
        rw [show q_int n β - f_n n = (q_int n β - f_na n β) + (f_na n β - f_n n) by ring]
        linarith [norm_add_le (q_int n β - f_na n β) (f_na n β - f_n n), hq_err β]
      have h2 : ‖(q_int n β - f_n n) * I_n n (f_n n)‖ ≤ C_3 * (ε_q n + Δ n) := by
        rw [norm_mul, mul_comm]; exact mul_le_mul hI_bdd hdiff_c (norm_nonneg _) (by positivity)
      rw [show q_st n β - f_n n * I_n n (f_n n) =
        (q_st n β - q_int n β * I_n n (f_n n)) + (q_int n β - f_n n) * I_n n (f_n n) by ring]
      have h1 := hq_st β; dsimp only [I_n, Δ] at h1 ⊢
      linarith [norm_add_le (q_st n β - q_int n β * I_n n (f_n n))
        ((q_int n β - f_n n) * I_n n (f_n n))]
    have hR_eq : R_fn n =
        ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), (q_st n β - f_n n * I_n n (f_n n)) := by
      dsimp only [R_fn]; rw [hfid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [show ((m n : ℂ)⁻¹) * ((m n : ℂ) * (f_n n * I_n n (f_n n))) =
        f_n n * I_n n (f_n n) by field_simp [hm_ne]]
    rw [hR_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ β : Fin (m n), (q_st n β - f_n n * I_n n (f_n n))‖ ≤
        (m n : ℝ) * ((C_3 + 24 * M₁) * ε_q n + 12 * M₁ * Real.sqrt C₄ * Real.sqrt (v_q n) +
          (C_3 + 24 * M₁) * Δ n) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ ↦ hterm_le β).trans_eq
        (by simp [nsmul_eq_mul]; ring))
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (inv_mul_cancel_left₀ hm_pos'.ne' _)
  have hR_na_bound : ∀ᶠ n in atTop, ∀ α : Fin (m n),
      ‖R_na n α‖ ≤ C_3 * ε_p n + 12 * C_op * M₁ * Real.sqrt C₄ * Real.sqrt (v_q n) +
        24 * C_op * M₁ * ε_q n + 24 * C_op * M₁ * Δ n := by
    filter_upwards [hm_ev, hf_na_id, hp_avg_err, hp_st_err, hI_fn_bound] with
      n hm_pos hfnaid hp_err hp_st hI_bdd α
    have hm_pos' : (0 : ℝ) < m n := Nat.cast_pos.mpr hm_pos
    rw [show R_na n α = (((m n : ℂ)⁻¹) * ∑ β : Fin (m n), p_int n α β - f_na n α) *
        I_n n (f_n n) +
      ((m n : ℂ)⁻¹) * ∑ β : Fin (m n), (p_st n α β - p_int n α β * I_n n (f_n n)) by
      dsimp only [R_na]
      rw [hfnaid α, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, sub_mul]; ring]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(((m n : ℂ)⁻¹) * ∑ β : Fin (m n), p_int n α β - f_na n α) * I_n n (f_n n)‖ ≤
        C_3 * ε_p n := by
      rw [norm_mul, mul_comm]; exact mul_le_mul hI_bdd (hp_err α) (norm_nonneg _) (by positivity)
    have hsum_le : ‖∑ β : Fin (m n), (p_st n α β - p_int n α β * I_n n (f_n n))‖ ≤
        (m n : ℝ) * (12 * C_op * M₁ * (Real.sqrt C₄ * Real.sqrt (v_q n) +
          2 * (ε_q n + Δ n))) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ ↦ hp_st α β).trans_eq
        (by dsimp only [Δ]; simp [nsmul_eq_mul]))
    have h2 : ‖((m n : ℂ)⁻¹) * ∑ β : Fin (m n), (p_st n α β - p_int n α β * I_n n (f_n n))‖ ≤
        12 * C_op * M₁ * (Real.sqrt C₄ * Real.sqrt (v_q n) + 2 * (ε_q n + Δ n)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hm_pos'.ne' _)
    linarith
  have hΔ_tend : Tendsto Δ atTop (𝓝 0) := by
    let err_tot (n : ℕ) : ℝ := ε_tr n + C_3 * ε_p n + C_Δ * ε_q n +
      (12 * M₁ * Real.sqrt C₄ + 12 * C_op * M₁ * Real.sqrt C₄) * Real.sqrt (v_q n)
    have herr_tend : Tendsto err_tot atTop (𝓝 0) := by
      have h1 := hε_tr_tend.add ((tendsto_const_nhds (x := C_3)).mul hε_p_tend)
      have h2 := h1.add ((tendsto_const_nhds (x := C_Δ)).mul hε_q_tend)
      simpa [err_tot] using h2.add (tendsto_const_nhds.mul hv_q_tend.sqrt)
    refine squeeze_zero' (.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) ?_ herr_tend
    filter_upwards [hm_ev, hI_fn_bound, hR_fn_bound, hR_na_bound] with n hm_pos hI_bdd hR1 hR2
    have hlow : C_Δ + 1 ≤ ‖w - I_n n (f_n n)‖ := by
      have h1 := norm_sub_norm_le w (I_n n (f_n n))
      have h2 : C_3 + C_Δ + 1 ≤ η₀ := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hCΔ_pos : 0 < C_Δ + 1 := by dsimp only [C_Δ, C_3]; positivity
    have hpt (α : Fin (m n)) : ‖f_na n α - f_n n‖ ≤ (err_tot n + C_Δ * Δ n) / (C_Δ + 1) := by
      have heq : (w - I_n n (f_n n)) * (f_na n α - f_n n) =
          (1 - tr_Q n α) + R_na n α - R_fn n := by dsimp only [R_fn, R_na]; ring
      have hrhs : ‖(1 - tr_Q n α) + R_na n α - R_fn n‖ ≤ err_tot n + C_Δ * Δ n := by
        have h1 : ‖(1 - tr_Q n α) + R_na n α - R_fn n‖ ≤
            ‖1 - tr_Q n α‖ + ‖R_na n α‖ + ‖R_fn n‖ :=
          (norm_sub_le ((1 - tr_Q n α) + R_na n α) (R_fn n)).trans
            (add_le_add (norm_add_le (1 - tr_Q n α) (R_na n α)) le_rfl)
        have h2 := htr_err n α; have h3 := hR2 α; dsimp only [err_tot, C_Δ]; linarith
      have hlhs : (C_Δ + 1) * ‖f_na n α - f_n n‖ ≤
          ‖(w - I_n n (f_n n)) * (f_na n α - f_n n)‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
      rw [heq] at hlhs; exact (le_div_iff₀' hCΔ_pos).mpr (hlhs.trans hrhs)
    have hrhs_nn : 0 ≤ (err_tot n + C_Δ * Δ n) / (C_Δ + 1) := by
      have := hε_tr_nn n; have := hε_p_nn n; have := hε_q_nn n
      have := Real.iSup_nonneg fun α : Fin (m n) ↦ norm_nonneg (f_na n α - f_n n)
      dsimp only [err_tot, C_Δ, C_3, Δ]; positivity
    have hsup : Δ n ≤ (err_tot n + C_Δ * Δ n) / (C_Δ + 1) := Real.iSup_le hpt hrhs_nn
    rw [le_div_iff₀' hCΔ_pos] at hsup; linarith
  have hR_fn_tend : Tendsto R_fn atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hR_fn_bound ?_
    have h1 := ((tendsto_const_nhds (x := C_3 + 24 * M₁)).mul hε_q_tend).add
      ((tendsto_const_nhds (x := 12 * M₁ * Real.sqrt C₄)).mul hv_q_tend.sqrt)
    simpa using h1.add ((tendsto_const_nhds (x := C_3 + 24 * M₁)).mul hΔ_tend)
  let f_star : ℂ := resolventTransform μ w
  have hf_star_norm : ‖f_star‖ ≤ 1 := by
    have hb := norm_resolventTransform_le (μ := μ) hw_ne
    rw [probReal_univ, mul_one, abs_of_pos hw_pos] at hb
    exact hb.trans (inv_le_one_of_one_le₀ hw_ge1)
  have hf_star_im : 0 < f_star.im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero μ) hw_pos
  have hf_star_den (x : ℝ) :
      1 + (x : ℂ) * f_star ≠ 0 ∧ ‖(1 + (x : ℂ) * f_star)⁻¹‖ ≤ 2 + 4 * |x| := by
    refine ⟨one_add_mul_resolventTransform_ne_zero μ x hw_ne, ?_⟩
    refine (norm_inv_one_add_mul_resolventTransform_le_of_isProbabilityMeasure μ x hw_ne).trans ?_
    rw [abs_of_pos hw_pos]
    exact max_le (by linarith [abs_nonneg x])
      (by linarith [div_le_self (by positivity : 0 ≤ 4 * |x|) hw_ge1])
  have hf_star_unif (x : ℝ) :
      1 + (x : ℂ) * f_star ≠ 0 ∧ ‖(1 + (x : ℂ) * f_star)⁻¹‖ ≤ ‖f_star‖ / f_star.im := by
    refine ⟨(hf_star_den x).1, ?_⟩
    have hlow : f_star.im ≤ ‖f_star‖ * ‖1 + (x : ℂ) * f_star‖ := by
      refine (sq_le_sq₀ hf_star_im.le (by positivity)).mp ?_
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero, add_im, one_im, mul_im, add_zero, zero_add]
      nlinarith [sq_nonneg ((f_star.re * f_star.re + f_star.im * f_star.im) * x + f_star.re)]
    rw [norm_inv, inv_eq_one_div,
      div_le_div_iff₀ (norm_pos_iff.mpr (hf_star_den x).1) hf_star_im, one_mul]
    exact hlow
  let I_inf (u : ℂ) : ℂ := SignedMeasure.complexIntegral ws (fun x ↦ (1 + (x : ℂ) * u)⁻¹)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hR_fn_tend.norm.add ((tendsto_const_nhds (x := ‖f_star‖)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp (hws_int_tend f_star hf_star_im hf_star_unif))))
  filter_upwards [hI_fn_bound] with n hI_bdd
  let K_n : ℂ := f_star * SignedMeasure.complexIntegral (ws_n n)
    (fun x : ℝ ↦ (x : ℂ) * (1 + (x : ℂ) * f_n n)⁻¹ * (1 + (x : ℂ) * f_star)⁻¹)
  have hK_bdd : ‖K_n‖ ≤ 36 * M₁ := by
    have hpoly := norm_complexIntegral_tilted_le_of_poly hM₁_nn (htv_mom n) (a₁ := 4) (a₂ := 16)
      (a₃ := 16) (((Complex.continuous_ofReal.mul (Continuous.inv₀
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun x ↦ (hf_n_den n x).1)).mul (Continuous.inv₀
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun x ↦ (hf_star_den x).1)))
      (by norm_num) (by norm_num) (by norm_num) fun x ↦ by
        change ‖(x : ℂ) * (1 + (x : ℂ) * f_n n)⁻¹ * (1 + (x : ℂ) * f_star)⁻¹‖ ≤
          4 * |x| + 16 * |x| ^ 2 + 16 * |x| ^ 3
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |x| * ‖(1 + (x : ℂ) * f_n n)⁻¹‖ * ‖(1 + (x : ℂ) * f_star)⁻¹‖ ≤
            |x| * (2 + 4 * |x|) * (2 + 4 * |x|) := by
          gcongr
          · exact (hf_n_den n x).2
          · exact (hf_star_den x).2
        linarith [show |x| * (2 + 4 * |x|) * (2 + 4 * |x|) =
          4 * |x| + 16 * |x| ^ 2 + 16 * |x| ^ 3 by ring]
    dsimp only [K_n]; rw [norm_mul]
    exact (mul_le_mul hf_star_norm hpoly (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hdiff_I : f_star * (I_n n (f_n n) - I_n n f_star) = -K_n * (f_n n - f_star) := by
    have hint (u : ℂ) (hu : ∀ x : ℝ, 1 + (x : ℂ) * u ≠ 0 ∧ ‖(1 + (x : ℂ) * u)⁻¹‖ ≤ 2 + 4 * |x|) :
        Integrable (fun x : ℝ ↦ (1 + (x : ℂ) * u)⁻¹) (ws_n n).totalVariation :=
      ((integrable_const 2).add ((htv_mom n 1 (by simp)).1.const_mul 4)).mono'
        (Continuous.aestronglyMeasurable (Continuous.inv₀
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun x ↦ (hu x).1)) (.of_forall fun x ↦ by
            simp only [Pi.add_apply, pow_one]; exact (hu x).2)
    have hlhs : f_star * (I_n n (f_n n) - I_n n f_star) = SignedMeasure.complexIntegral (ws_n n)
        (fun x : ℝ ↦ f_star * ((1 + (x : ℂ) * f_n n)⁻¹ - (1 + (x : ℂ) * f_star)⁻¹)) := by
      dsimp only [I_n]
      rw [← SignedMeasure.complexIntegral_sub (ws_n n) (hint _ (hf_n_den n)) (hint _ hf_star_den),
        ← SignedMeasure.complexIntegral_const_mul]
    have hrhs : -K_n * (f_n n - f_star) = SignedMeasure.complexIntegral (ws_n n)
        (fun x : ℝ ↦ -(f_star * ((x : ℂ) * (1 + (x : ℂ) * f_n n)⁻¹ *
          (1 + (x : ℂ) * f_star)⁻¹ * (f_n n - f_star)))) := by
      dsimp only [K_n]
      rw [neg_mul, mul_assoc, ← SignedMeasure.complexIntegral_mul_const,
        ← SignedMeasure.complexIntegral_const_mul, ← SignedMeasure.complexIntegral_neg_right]
    rw [hlhs, hrhs]; congr 1; ext x
    have hn1 : 1 + (x : ℂ) * f_n n ≠ 0 := (hf_n_den n x).1
    have hn2 : 1 + (x : ℂ) * f_star ≠ 0 := (hf_star_den x).1
    apply mul_left_cancel₀ hn1
    apply mul_left_cancel₀ hn2
    calc
      (1 + (x : ℂ) * f_star) * ((1 + (x : ℂ) * f_n n) *
          (f_star * ((1 + (x : ℂ) * f_n n)⁻¹ - (1 + (x : ℂ) * f_star)⁻¹)))
          = f_star * ((1 + (x : ℂ) * f_star) * ((1 + (x : ℂ) * f_n n) * (1 + (x : ℂ) * f_n n)⁻¹) -
              (1 + (x : ℂ) * f_n n) * ((1 + (x : ℂ) * f_star) * (1 + (x : ℂ) * f_star)⁻¹)) := by
            ring
      _ = f_star * ((1 + (x : ℂ) * f_star) - (1 + (x : ℂ) * f_n n)) := by
            rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn2, mul_one, mul_one]
      _ = -(f_star * ((x : ℂ) * (f_n n - f_star))) := by ring
      _ = (1 + (x : ℂ) * f_star) * ((1 + (x : ℂ) * f_n n) *
            (-(f_star * ((x : ℂ) * (1 + (x : ℂ) * f_n n)⁻¹ *
              (1 + (x : ℂ) * f_star)⁻¹ * (f_n n - f_star))))) := by
            calc
              -(f_star * ((x : ℂ) * (f_n n - f_star)))
                  = -(f_star * ((x : ℂ) * ((1 + (x : ℂ) * f_n n) * (1 + (x : ℂ) * f_n n)⁻¹) *
                      ((1 + (x : ℂ) * f_star) * (1 + (x : ℂ) * f_star)⁻¹) *
                      (f_n n - f_star))) := by
                    rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn2, mul_one, mul_one]
              _ = _ := by ring
  have hmain_id : (w - I_n n (f_n n) + K_n) * (f_n n - f_star) =
      R_fn n + f_star * (I_n n f_star - I_inf f_star) := by
    have h1 : w * f_n n + 1 = f_n n * I_n n (f_n n) + R_fn n := by dsimp only [R_fn]; ring
    have h2 : w * f_star + 1 = f_star * I_inf f_star := by linear_combination hμ_eq w hw_ne
    have h3 : f_star * I_n n (f_n n) - f_star * I_n n f_star = -K_n * (f_n n - f_star) := by
      rw [← mul_sub, hdiff_I]
    linear_combination h1 - h2 + h3
  have hlow : 1 ≤ ‖w - I_n n (f_n n) + K_n‖ := by
    have h1 := norm_sub_norm_le (w - I_n n (f_n n)) (-K_n)
    have h2 := norm_sub_norm_le w (I_n n (f_n n))
    have h3 : C_1 + 1 ≤ η₀ := (le_max_left _ _).trans (le_max_right _ _)
    rw [sub_neg_eq_add, norm_neg] at h1; dsimp only [C_1, C_3] at h3 hI_bdd; linarith
  calc
    ‖f_n n - f_star‖ ≤ ‖w - I_n n (f_n n) + K_n‖ * ‖f_n n - f_star‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hlow
    _ = ‖R_fn n + f_star * (I_n n f_star - I_inf f_star)‖ := by rw [← norm_mul, hmain_id]
    _ ≤ ‖R_fn n‖ + ‖f_star‖ * ‖I_n n f_star - I_inf f_star‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]

theorem pasturStieltjes_eq_of_isSignedWeightLimitMeasure
    {ws : SignedMeasure ℝ} (hws : IsSignedWeightLimitMeasure ws) {z : ℂ} (hz : z.im ≠ 0) :
    let μ := weightedSampleStieltjesMeasure (ws Set.univ)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))
    z * resolventTransform μ z = -1 + resolventTransform μ z *
      SignedMeasure.complexIntegral ws (fun x ↦ (1 + (x : ℂ) * resolventTransform μ z)⁻¹) := by
  intro μ
  have hfin_abs : IsFiniteMeasure (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) :=
    ⟨by
      have hi1 : Integrable (fun x : ℝ ↦ |x|) ws.totalVariation := by
        simpa using (isSignedWeightLimitMeasure_iff.mp hws).2.2 1 (by simp)
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_lt_top⟩
  have hμ_prob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hsq_abs : Integrable (fun x : ℝ ↦ x ^ 2)
      (ws.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|)) := by
    rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((isSignedWeightLimitMeasure_iff.mp hws).2.2 3 (by simp)).congr
      (ae_of_all _ fun x ↦ by
        simp [ENNReal.toReal_ofReal (abs_nonneg x), pow_succ, abs_mul_abs_self])
  have h1 := resolventTransform_weightedSampleStieltjesMeasure_eq (ws Set.univ) hsq_abs hz
  have h2 := mul_complexIntegral_inv_one_add_mul_resolventTransform hws μ hz
  dsimp only [μ] at h2 ⊢; linear_combination h1 - h2

end ConvergenceInMean

end Papers.arxiv_2103_03204
