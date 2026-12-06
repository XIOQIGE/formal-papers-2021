module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.AppendixFourier

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2): Fourier Transforms of $\frac{\Theta(x)}{x}$, $\mathrm{Pf}\frac{1}{|x|}$,
and $\frac{\Theta(x)}{x^{n+1}}$

This module establishes the explicit regular-distribution Fourier transform formulas of Section 1.1
(`Eq. (6)`) and Appendix A (`Eq. (13)`) of
Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered
distributions*, `arXiv:2110.00638`:

1. **`paperFourierDist_heavisideDivXDist`** and
   **`paperFourierDist_heavisideDivXDist_eq_real_imag`** (`Eq. (6)`):
   $$\mathscr{F}\left[\frac{\Theta(x)}{x}\right](\varphi) =
     \int_{-\infty}^\infty (-\gamma - \ln(ik))\,\varphi(k)\,\mathrm{d}k =
     \int_{-\infty}^\infty \left(-\gamma - \ln|k| - i\frac{\pi}{2}\mathrm{sign}(k)\right)
       \varphi(k)\,\mathrm{d}k.$$
2. **`paperFourierDist_pfAbsInvDist`** (`Appendix A`, `Eq. (13)`):
   $$\mathscr{F}\left[\mathrm{Pf}\frac{1}{|x|}\right](\varphi) =
     \int_{-\infty}^\infty (-2\gamma - 2\ln|k|)\,\varphi(k)\,\mathrm{d}k.$$
3. **`paperFourierDist_heavisideDivPowDist_eq_integral`** (combining Corollary 2.1 with Eq. `(6)`):
   $$\mathscr{F}\left[\frac{\Theta(x)}{x^{n+1}}\right](\varphi) =
     \int_{-\infty}^\infty \frac{(-ik)^n}{n!}
       \left(-\gamma - \ln(ik) + \sum_{l=1}^n \frac{1}{l}\right)\varphi(k)\,\mathrm{d}k.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter MeasureTheory Set
open scoped BigOperators Finset SchwartzMap Topology

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv :
      ∀ s ∈ convexHull ℝ ({0, θ} : Set ℝ),
        HasDerivWithinAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
          (Complex.exp ((s : ℂ) * Complex.I) * Complex.I)
          (convexHull ℝ ({0, θ} : Set ℝ)) s := by
    intro s _
    have hl : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const Complex.I
    exact ((Complex.hasDerivAt_exp _).comp s hl).hasDerivWithinAt
  have hbound :
      ∀ s ∈ convexHull ℝ ({0, θ} : Set ℝ),
        ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro s _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_convexHull ℝ ({0, θ} : Set ℝ))
    (subset_convexHull ℝ ({0, θ} : Set ℝ) (Or.inl rfl))
    (subset_convexHull ℝ ({0, θ} : Set ℝ) (Or.inr rfl))
  simpa [sub_zero, Real.norm_eq_abs] using hmvt

private lemma integrableOn_schwartz_sub_exp_Ioi (ψ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
      (Set.Ioi (0 : ℝ)) volume := by
  have hioc :
      IntegrableOn (fun x : ℝ ↦ (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
        (Set.Ioc (0 : ℝ) 1) volume := by
    let f : ℝ → ℂ := fun x ↦ ψ x - ψ 0 * Complex.exp (-(x : ℂ))
    have hf_cont : Continuous f :=
      ψ.continuous.sub
        (continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg))
    have hf_diff : Differentiable ℝ f := fun x ↦
      (ψ.differentiable x).sub
        ((Complex.differentiable_exp.comp
          (Complex.ofRealCLM.differentiable.comp differentiable_id).neg).differentiableAt.const_mul
          (ψ 0))
    have hd : ContinuousOn (dslope f 0) univ :=
      (continuousOn_dslope (univ_mem)).mpr ⟨hf_cont.continuousOn, hf_diff 0⟩
    refine Integrable.congr
      (((hd.mono (Set.subset_univ _)).intervalIntegrable (a := 0) (b := 1)).1) ?_
    have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    simp [f, dslope_of_ne _ hx, slope_def_module, Complex.real_smul]
    ring
  have hioi :
      IntegrableOn (fun x : ℝ ↦ (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
        (Set.Ioi (1 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ ψ x / (x : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
      let C : ℝ := SchwartzMap.seminorm ℂ 2 0 ψ
      refine Integrable.mono'
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C)
        ((ContinuousOn.div ψ.continuous.continuousOn Complex.continuous_ofReal.continuousOn
          (fun x hx ↦ Complex.ofReal_ne_zero.mpr
            (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have hsem := ψ.le_seminorm' ℂ 2 0 x
      simp only [iteratedDeriv_zero, abs_of_pos hx0] at hsem
      have hinv1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1.le
      have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
      calc
        ‖ψ x‖ / x = (x ^ 2 * ‖ψ x‖) * (x ^ 2)⁻¹ * x⁻¹ := by field_simp [hx0.ne']
        _ ≤ C * (x ^ 2)⁻¹ * 1 := by
              have hC : 0 ≤ C := apply_nonneg _ _
              gcongr
        _ = C * x ^ (-2 : ℝ) := by rw [hrpow, mul_one]
    have h2 :
        IntegrableOn (fun x : ℝ ↦ (ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
          (Set.Ioi (1 : ℝ)) volume := by
      have hcont2 : Continuous fun x : ℝ ↦ ψ 0 * Complex.exp (-(x : ℂ)) :=
        continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul ‖ψ 0‖).mono'
        ((ContinuousOn.div hcont2.continuousOn Complex.continuous_ofReal.continuousOn
          (fun x hx ↦ Complex.ofReal_ne_zero.mpr
            (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0]
      have hre : (-(x : ℂ)).re = -1 * x := by simp
      rw [hre]
      exact div_le_self (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hx1.le
    refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hioc.union hioi

private lemma heavisideDivXDist_eq_integral_sub_exp (ψ : 𝓢(ℝ, ℂ)) :
    heavisideDivXDist ψ =
      (∫ x in Set.Ioi (0 : ℝ), (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ)) -
        (Real.eulerMascheroniConstant : ℂ) * ψ 0 := by
  have h01 : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [heavisideDivXDist_apply, eulerMascheroniConstant_eq_integral_Ioc_sub_Ioi,
    ← h01,
    MeasureTheory.setIntegral_union
      (s := Set.Ioc (0 : ℝ) 1) (t := Set.Ioi (1 : ℝ))
      (f := fun x : ℝ ↦ (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_schwartz_sub_exp_Ioi ψ).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_schwartz_sub_exp_Ioi ψ).mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hioc_exp :
      IntegrableOn (fun x : ℝ ↦ (((1 - Real.exp (-x)) / x : ℝ) : ℂ))
        (Set.Ioc (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).measurable.div
          measurable_id)).aemeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_one hx0]
    have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h2 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [abs_of_nonneg h2]
    exact h1
  have hioi_exp :
      IntegrableOn (fun x : ℝ ↦ ((Real.exp (-x) / x : ℝ) : ℂ)) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).mono'
      ((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.comp continuous_neg).measurable.div
          measurable_id)).aemeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hx0,
      show (-x : ℝ) = -1 * x by ring]
    exact div_le_self (Real.exp_pos _).le hx1.le
  have hioc_eq :
      (∫ x in Set.Ioc (0 : ℝ) 1, (ψ x - ψ 0) / (x : ℂ)) =
        (∫ x in Set.Ioc (0 : ℝ) 1, (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ)) -
          (∫ x in Set.Ioc (0 : ℝ) 1, (((1 - Real.exp (-x)) / x : ℝ) : ℂ)) * ψ 0 := by
    rw [← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_sub
        ((integrableOn_schwartz_sub_exp_Ioi ψ).mono_set Set.Ioc_subset_Ioi_self)
        (hioc_exp.mul_const (ψ 0))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    push_cast
    ring
  have hioi_eq :
      (∫ x in Set.Ioi (1 : ℝ), ψ x / (x : ℂ)) =
        (∫ x in Set.Ioi (1 : ℝ), (ψ x - ψ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ)) +
          (∫ x in Set.Ioi (1 : ℝ), ((Real.exp (-x) / x : ℝ) : ℂ)) * ψ 0 := by
    rw [← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_add
        ((integrableOn_schwartz_sub_exp_Ioi ψ).mono_set (Set.Ioi_subset_Ioi zero_le_one))
        (hioi_exp.mul_const (ψ 0))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    push_cast
    ring
  rw [hioc_eq, hioi_eq]
  ring

private lemma integrable_log_abs_mul_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ |Real.log (|k|)| * ‖φ k‖) volume := by
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  have hM : ∀ k : ℝ, ‖φ k‖ ≤ M := fun k ↦ by
    simpa [M] using φ.le_seminorm' ℂ 0 0 k
  have h1 : IntegrableOn (fun k : ℝ ↦ |Real.log (|k|)| * ‖φ k‖) (Set.Ioc (-1 : ℝ) 1) volume := by
    refine ((intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).1.norm.const_mul
      M).mono'
      (((Real.measurable_log.comp measurable_norm).norm.mul
        φ.continuous.norm.measurable).aemeasurable.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k _
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      Real.log_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM k) (abs_nonneg (Real.log k))
  have h2 :
      IntegrableOn (fun k : ℝ ↦ |Real.log (|k|)| * ‖φ k‖) (Set.Ioc (-1 : ℝ) 1)ᶜ volume := by
    refine (φ.integrable_pow_mul volume 1).integrableOn.mono'
      (((Real.measurable_log.comp measurable_norm).norm.mul
        φ.continuous.norm.measurable).aemeasurable.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with k hk
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hk
    have hk_ge1 : 1 ≤ |k| := by
      rcases hk with hle | hgt
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · exact le_abs_self k |>.trans' hgt.le
    have hk_pos : 0 < |k| := by linarith
    have hlog_nonneg : 0 ≤ Real.log |k| := Real.log_nonneg hk_ge1
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg hlog_nonneg, pow_one, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hk_pos).trans (by linarith))
      (norm_nonneg _)
  rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Set.Ioc (-1 : ℝ) 1)]
  exact h1.union h2

private lemma integrable_gamma_sub_log_mul_schwartz (ψ : 𝓢(ℝ, ℂ)) :
    Integrable
      (fun k : ℝ ↦
        (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * ψ k)
      volume := by
  have hne_ae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  let C₀ : ℝ := ‖(Real.eulerMascheroniConstant : ℂ)‖ + Real.log 2 + 1 + 2 * Real.pi
  refine ((ψ.integrable_pow_mul volume 0).const_mul C₀
    |>.add (integrable_log_abs_mul_schwartz ψ)
    |>.add (ψ.integrable_pow_mul volume 1)).mono' ?_ ?_
  · exact ((measurable_const.sub
      (Complex.measurable_log.comp
        (measurable_const.mul Complex.measurable_ofReal))).mul
      ψ.continuous.measurable).aemeasurable.aestronglyMeasurable
  · filter_upwards [hne_ae] with k hk
    rw [norm_mul, complex_log_I_mul_real hk]
    simp only [pow_zero, one_mul, pow_one, Real.norm_eq_abs]
    have hsign : |Real.sign k| ≤ 1 := by
      rcases lt_trichotomy k 0 with hneg | rfl | hpos
      · simp [Real.sign_of_neg hneg]
      · exact (hk rfl).elim
      · simp [Real.sign_of_pos hpos]
    have hnorm_le :
        ‖-((Real.eulerMascheroniConstant : ℂ)) -
            ((Real.log |k| : ℂ) + Complex.I * ((Real.pi : ℂ) / 2) * (Real.sign k : ℂ))‖ ≤
          ‖(Real.eulerMascheroniConstant : ℂ)‖ + |Real.log (|k|)| + Real.pi := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖-((Real.eulerMascheroniConstant : ℂ))‖ = ‖(Real.eulerMascheroniConstant : ℂ)‖ :=
        norm_neg _
      have h2 :
          ‖(Real.log |k| : ℂ) + Complex.I * ((Real.pi : ℂ) / 2) * (Real.sign k : ℂ)‖ ≤
            |Real.log (|k|)| + Real.pi := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, one_mul,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [Real.pi_pos]
      linarith
    have hC₀ : 0 ≤ C₀ := by positivity
    have hnonneg : 0 ≤ C₀ * ‖ψ k‖ + |Real.log (|k|)| * ‖ψ k‖ := by positivity
    dsimp only [C₀, Pi.add_apply]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)) ?_
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith [norm_nonneg (ψ k), Real.pi_pos, abs_nonneg k]

/-- **Equation `(6)`** (`arXiv:2110.00638`, Section 1.1 & Appendix A,
lines 134 & 317):
$$\mathscr{F}\left[\frac{\Theta(x)}{x}\right](\varphi) =
  \int_{-\infty}^\infty (-\gamma - \ln(ik))\,\varphi(k)\,\mathrm{d}k.$$ -/
theorem paperFourierDist_heavisideDivXDist (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist heavisideDivXDist φ =
      ∫ k : ℝ,
        (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * φ k := by
  rw [paperFourierDist_apply, heavisideDivXDist_eq_integral_sub_exp]
  have hlim_eps_lhs :
      Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
          ((paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) /
            (x : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in Set.Ioi (0 : ℝ),
          (paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) /
            (x : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖(paperFourierSchwartz φ x -
        paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ)‖)
      (Filter.Eventually.of_forall fun ε ↦
        ((integrableOn_schwartz_sub_exp_Ioi (paperFourierSchwartz φ)).aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable))
      ?_
      (integrableOn_schwartz_sub_exp_Ioi (paperFourierSchwartz φ)).norm
      ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(ε : ℂ) * (x : ℂ)).re = -ε * x := by simp
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hexp_lim :
          Tendsto (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
        have h0 :
            Tendsto (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have h1 := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
          have hval : Complex.exp (-((0 : ℝ) : ℂ) * (x : ℂ)) = 1 := by simp
          rw [← hval]
          exact h1
        exact h0
      have hmul := hexp_lim.const_mul
        ((paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) / (x : ℂ))
      rw [mul_one] at hmul
      exact hmul
  have hlim_eps_rhs :
      Tendsto (fun ε : ℝ ↦ ∫ k : ℝ,
          (Complex.log ((ε : ℂ) + 1) - Complex.log ((ε : ℂ) + Complex.I * (k : ℂ))) * φ k)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ k : ℝ, (-Complex.log (Complex.I * (k : ℂ))) * φ k)) := by
    let bound : ℝ → ℝ :=
      fun k ↦ (Real.log 2 + |Real.log (|k|)| + 1 + |k| + 2 * Real.pi) * ‖φ k‖
    have hbound_int : Integrable bound volume := by
      have h0 := (φ.integrable_pow_mul volume 0).const_mul (Real.log 2 + 1 + 2 * Real.pi)
      have h1 := φ.integrable_pow_mul volume 1
      have hlog := integrable_log_abs_mul_schwartz φ
      have hsum := (h0.add hlog).add h1
      have hm_bound : Measurable bound :=
        (((((measurable_const.add (Real.measurable_log.comp measurable_norm).norm).add
          measurable_const).add continuous_norm.measurable).add measurable_const).mul
          φ.continuous.norm.measurable)
      refine hsum.mono' hm_bound.aemeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [bound, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      simp only [pow_zero, one_mul, pow_one, Real.norm_eq_abs]
      linarith [norm_nonneg (φ k)]
    have hne_ae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall fun ε ↦ ?_)
      ?_
      hbound_int
      ?_
    · have hm_log : Measurable fun k : ℝ ↦ Complex.log ((ε : ℂ) + Complex.I * (k : ℂ)) :=
        Complex.measurable_log.comp
          (measurable_const.add (measurable_const.mul Complex.measurable_ofReal))
      exact (((measurable_const.sub hm_log).mul
        φ.continuous.measurable).aemeasurable.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [hne_ae] with k hk
      dsimp only [bound]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hlog1 : ‖Complex.log ((ε : ℂ) + 1)‖ ≤ Real.log 2 + Real.pi := by
        rw [Complex.log]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hnorm_ge : 1 ≤ ‖(ε : ℂ) + 1‖ := by
          have hre : ((ε : ℂ) + 1).re = ε + 1 := by simp
          calc
            (1 : ℝ) ≤ ε + 1 := by linarith [hε.1]
            _ = ((ε : ℂ) + 1).re := hre.symm
            _ ≤ ‖(ε : ℂ) + 1‖ := Complex.re_le_norm _
        have hnorm_le : ‖(ε : ℂ) + 1‖ ≤ 2 := by
          calc
            ‖(ε : ℂ) + 1‖ ≤ ‖(ε : ℂ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ = ε + 1 := by simp [abs_of_pos hε.1]
            _ ≤ 2 := by linarith [hε.2]
        have hlog_nn : 0 ≤ Real.log ‖(ε : ℂ) + 1‖ := Real.log_nonneg hnorm_ge
        rw [abs_of_nonneg hlog_nn]
        linarith [Real.log_le_log (by linarith) hnorm_le, Complex.abs_arg_le_pi ((ε : ℂ) + 1)]
      have hlog2 :
          ‖Complex.log ((ε : ℂ) + Complex.I * (k : ℂ))‖ ≤
            |Real.log (|k|)| + 1 + |k| + Real.pi := by
        rw [Complex.log]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hnorm_ge : |k| ≤ ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ := by
          have him : ((ε : ℂ) + Complex.I * (k : ℂ)).im = k := by simp
          calc
            |k| = |((ε : ℂ) + Complex.I * (k : ℂ)).im| := by rw [him]
            _ ≤ ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ := Complex.abs_im_le_norm _
        have hnorm_le : ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ ≤ 1 + |k| := by
          calc
            ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (k : ℂ)‖ := norm_add_le _ _
            _ = ε + |k| := by simp [abs_of_pos hε.1]
            _ ≤ 1 + |k| := by linarith [hε.2]
        have hk_pos : 0 < |k| := abs_pos.mpr hk
        have hlog_lo : Real.log |k| ≤ Real.log ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ :=
          Real.log_le_log hk_pos hnorm_ge
        have hlog_hi : Real.log ‖(ε : ℂ) + Complex.I * (k : ℂ)‖ ≤ Real.log (1 + |k|) :=
          Real.log_le_log (by linarith) hnorm_le
        have hlog1k : Real.log (1 + |k|) ≤ 1 + |k| :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have habs_log :
            |Real.log ‖(ε : ℂ) + Complex.I * (k : ℂ)‖| ≤ |Real.log (|k|)| + 1 + |k| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log (|k|)), abs_nonneg k]
          · linarith [abs_nonneg (Real.log (|k|))]
        linarith [Complex.abs_arg_le_pi ((ε : ℂ) + Complex.I * (k : ℂ))]
      calc
        ‖Complex.log ((ε : ℂ) + 1) - Complex.log ((ε : ℂ) + Complex.I * (k : ℂ))‖
          ≤ ‖Complex.log ((ε : ℂ) + 1)‖ + ‖Complex.log ((ε : ℂ) + Complex.I * (k : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ Real.log 2 + |Real.log (|k|)| + 1 + |k| + 2 * Real.pi := by linarith
    · filter_upwards [hne_ae] with k hk
      have h1_cont : ContinuousAt Complex.log ((0 : ℂ) + 1) :=
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt
      have hk_slit : (0 : ℂ) + Complex.I * (k : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hk]))
      have h2_cont : ContinuousAt Complex.log ((0 : ℂ) + Complex.I * (k : ℂ)) :=
        (Complex.hasDerivAt_log hk_slit).continuousAt
      have ht1 : Tendsto (fun ε : ℝ ↦ Complex.log ((ε : ℂ) + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have harg : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + 1) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) + 1)) :=
          ((Complex.continuous_ofReal.continuousAt.tendsto).add tendsto_const_nhds).mono_left
            nhdsWithin_le_nhds
        have h0 : Complex.log ((0 : ℂ) + 1) = 0 := by simp
        rw [← h0]
        exact h1_cont.tendsto.comp harg
      have ht2 :
          Tendsto (fun ε : ℝ ↦ Complex.log ((ε : ℂ) + Complex.I * (k : ℂ)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.log (Complex.I * (k : ℂ)))) := by
        have harg :
            Tendsto (fun ε : ℝ ↦ (ε : ℂ) + Complex.I * (k : ℂ))
              (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) + Complex.I * (k : ℂ))) :=
          ((Complex.continuous_ofReal.continuousAt.tendsto).add tendsto_const_nhds).mono_left
            nhdsWithin_le_nhds
        have h0 :
            Complex.log ((0 : ℂ) + Complex.I * (k : ℂ)) = Complex.log (Complex.I * (k : ℂ)) := by
          simp
        rw [← h0]
        exact h2_cont.tendsto.comp harg
      simpa using (ht1.sub ht2).mul_const (φ k)
  have hev_eps :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x in Set.Ioi (0 : ℝ),
          ((paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) /
            (x : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ))) =
        ∫ k : ℝ,
          (Complex.log ((ε : ℂ) + 1) - Complex.log ((ε : ℂ) + Complex.I * (k : ℂ))) * φ k := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint1 (x : ℝ) :
        Integrable (fun k : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * φ k) volume := by
      refine (φ.integrable_pow_mul volume 0).mono'
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          φ.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))‖ = 1 := by
        have harg : -Complex.I * (x : ℂ) * (k : ℂ) = ((-(x * k) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, one_mul, pow_zero, one_mul]
    have h_inner :
        ∀ x : ℝ, 0 < x →
          ((paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) /
            (x : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ)) =
          ∫ k : ℝ,
            ((Complex.exp (-((ε : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)) -
              Complex.exp (-((ε : ℂ) + 1) * (x : ℂ))) / (x : ℂ)) * φ k := by
      intro x hx0
      have h0_eq :
          paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ)) =
            ∫ k : ℝ, (Complex.exp (-(x : ℂ))) * φ k := by
        rw [paperFourierSchwartz_apply, ← MeasureTheory.integral_mul_const]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        simp [mul_comm]
      have hint2 : Integrable (fun k : ℝ ↦ (Complex.exp (-(x : ℂ))) * φ k) volume :=
        (φ.integrable_pow_mul volume 0).mono'
          (continuous_const.mul φ.continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun k ↦ by
            have hexp : ‖Complex.exp (-(x : ℂ))‖ ≤ 1 := by
              rw [Complex.norm_exp]
              have hre : (-(x : ℂ)).re = -x := by simp
              rw [hre]
              exact Real.exp_le_one_iff.mpr (by linarith)
            rw [norm_mul, pow_zero, one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) hexp)
      rw [h0_eq, paperFourierSchwartz_apply,
        ← MeasureTheory.integral_sub
          (f := fun k : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * φ k)
          (g := fun k : ℝ ↦ (Complex.exp (-(x : ℂ))) * φ k) (hint1 x) hint2,
        ← MeasureTheory.integral_div, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      have hexp1 :
          Complex.exp (-((ε : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)) =
            Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hexp2 :
          Complex.exp (-((ε : ℂ) + 1) * (x : ℂ)) =
            Complex.exp (-(x : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      dsimp only
      rw [hexp1, hexp2]
      ring
    have hset :
        ∫ x in Set.Ioi (0 : ℝ),
            ((paperFourierSchwartz φ x - paperFourierSchwartz φ 0 * Complex.exp (-(x : ℂ))) /
              (x : ℂ)) * Complex.exp (-(ε : ℂ) * (x : ℂ)) =
          ∫ x in Set.Ioi (0 : ℝ), ∫ k : ℝ,
            ((Complex.exp (-((ε : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)) -
              Complex.exp (-((ε : ℂ) + 1) * (x : ℂ))) / (x : ℂ)) * φ k := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ h_inner x hx
    rw [hset]
    have hfub :
        Integrable (Function.uncurry fun (x : ℝ) (k : ℝ) ↦
          ((Complex.exp (-((ε : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)) -
            Complex.exp (-((ε : ℂ) + 1) * (x : ℂ))) / (x : ℂ)) * φ k)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hprod :
          Integrable (fun p : ℝ × ℝ ↦ Real.exp (-ε * p.1) * ((|p.2| + 1) * ‖φ p.2‖))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        refine Integrable.mul_prod (f := fun x : ℝ ↦ Real.exp (-ε * x))
          (g := fun k : ℝ ↦ (|k| + 1) * ‖φ k‖)
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0) ?_
        have hsum := (φ.integrable_pow_mul volume 1).add (φ.integrable_pow_mul volume 0)
        refine hsum.mono'
          (((continuous_norm.add continuous_const).mul φ.continuous.norm).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        simp only [pow_one, pow_zero, one_mul, Real.norm_eq_abs]
        linarith
      have hae_pos : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume), 0 < p.1 := by
        rw [ae_iff]
        have hset_compl : {p : ℝ × ℝ | ¬ 0 < p.1} = (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ := by
          ext p
          simp
        rw [hset_compl, MeasureTheory.Measure.prod_prod,
          MeasureTheory.Measure.restrict_apply' measurableSet_Ioi, Set.compl_Ioi,
          Set.Iic_inter_Ioi]
        simp
      refine hprod.mono' ?_ ?_
      · exact ((((Complex.continuous_exp.comp
          ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
            continuous_snd))).neg.mul (Complex.continuous_ofReal.comp continuous_fst))).sub
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).measurable.div
          (Complex.measurable_ofReal.comp measurable_fst)).mul
          (φ.continuous.measurable.comp measurable_snd)).aemeasurable.aestronglyMeasurable
      · filter_upwards [hae_pos] with p (hp1 : 0 < p.1)
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1]
        have hfac :
            Complex.exp (-((ε : ℂ) + Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) -
                Complex.exp (-((ε : ℂ) + 1) * (p.1 : ℂ)) =
              Complex.exp (-(ε : ℂ) * (p.1 : ℂ)) *
                (Complex.exp (((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-(p.1 : ℂ))) := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
          congr 2 <;> push_cast <;> ring
        have hexp_eps : ‖Complex.exp (-(ε : ℂ) * (p.1 : ℂ))‖ = Real.exp (-ε * p.1) := by
          rw [Complex.norm_exp]
          have hre : (-(ε : ℂ) * (p.1 : ℂ)).re = -ε * p.1 := by simp
          rw [hre]
        have hdiff_le :
            ‖Complex.exp (((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I) - Complex.exp (-(p.1 : ℂ))‖ ≤
              (|p.2| + 1) * p.1 := by
          have h1 := norm_exp_ofReal_mul_I_sub_one_le (-(p.2 * p.1))
          rw [abs_neg, abs_mul, abs_of_pos hp1] at h1
          have h2 : ‖(1 : ℂ) - Complex.exp (-(p.1 : ℂ))‖ ≤ p.1 := by
            have heq : (1 : ℂ) - Complex.exp (-(p.1 : ℂ)) = ((1 - Real.exp (-p.1) : ℝ) : ℂ) := by
              push_cast
              rfl
            rw [heq, Complex.norm_real, Real.norm_eq_abs]
            have hnn : 0 ≤ 1 - Real.exp (-p.1) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
            rw [abs_of_nonneg hnn]
            linarith [Real.add_one_le_exp (-p.1)]
          calc
            ‖Complex.exp (((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I) - Complex.exp (-(p.1 : ℂ))‖
              = ‖(Complex.exp (((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I) - 1) +
                  ((1 : ℂ) - Complex.exp (-(p.1 : ℂ)))‖ := by
                congr 1
                ring
            _ ≤ ‖Complex.exp (((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I) - 1‖ +
                  ‖(1 : ℂ) - Complex.exp (-(p.1 : ℂ))‖ :=
                norm_add_le _ _
            _ ≤ |p.2| * p.1 + p.1 := add_le_add h1 h2
            _ = (|p.2| + 1) * p.1 := by ring
        have hquot_le :
            ‖Complex.exp (-((ε : ℂ) + Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) -
                Complex.exp (-((ε : ℂ) + 1) * (p.1 : ℂ))‖ / p.1 ≤
              Real.exp (-ε * p.1) * (|p.2| + 1) := by
          rw [hfac, norm_mul, hexp_eps, div_le_iff₀ hp1]
          nlinarith [Real.exp_pos (-ε * p.1)]
        nlinarith [norm_nonneg (φ p.2)]
    rw [MeasureTheory.integral_integral_swap hfub]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const,
      integral_Ioi_exp_sub_exp_div_x (by simp [hε]) (by simp; linarith)]
  have hmain := tendsto_nhds_unique (hlim_eps_lhs.congr' hev_eps) hlim_eps_rhs
  have hint_log_φ :
      Integrable (fun k : ℝ ↦ (-Complex.log (Complex.I * (k : ℂ))) * φ k) volume := by
    have heq_sub :
        (fun k : ℝ ↦ (-Complex.log (Complex.I * (k : ℂ))) * φ k) =
          fun k : ℝ ↦
            (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * φ k -
              (-((Real.eulerMascheroniConstant : ℂ))) * φ k := by
      ext k
      ring
    rw [heq_sub]
    refine (integrable_gamma_sub_log_mul_schwartz φ).sub
      (((φ.integrable_pow_mul volume 0).const_mul ‖(Real.eulerMascheroniConstant : ℂ)‖).mono'
        (continuous_const.mul φ.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ by simp))
  have hint_gamma_φ :
      Integrable (fun k : ℝ ↦ ((Real.eulerMascheroniConstant : ℂ)) * φ k) volume :=
    ((φ.integrable_pow_mul volume 0).const_mul ‖(Real.eulerMascheroniConstant : ℂ)‖).mono'
      (continuous_const.mul φ.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ by simp)
  have h0_schwartz : paperFourierSchwartz φ 0 = ∫ k : ℝ, φ k := by
    rw [paperFourierSchwartz_apply]
    simp
  rw [hmain, h0_schwartz, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub
      (f := fun k : ℝ ↦ (-Complex.log (Complex.I * (k : ℂ))) * φ k)
      (g := fun k : ℝ ↦ ((Real.eulerMascheroniConstant : ℂ)) * φ k) hint_log_φ hint_gamma_φ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  ring

/-- **Equation `(6)`** in real and imaginary parts
(`arXiv:2110.00638`, lines 134 & 317):
$$\mathscr{F}\left[\frac{\Theta(x)}{x}\right](\varphi) =
  \int_{-\infty}^\infty
    \left(-\gamma - \ln|k| - i\frac{\pi}{2}\mathrm{sign}(k)\right)\varphi(k)\,\mathrm{d}k.$$ -/
theorem paperFourierDist_heavisideDivXDist_eq_real_imag (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist heavisideDivXDist φ =
      ∫ k : ℝ,
        (-((Real.eulerMascheroniConstant : ℂ)) - (Real.log |k| : ℂ) -
          Complex.I * ((Real.pi : ℂ) / 2) * (Real.sign k : ℂ)) * φ k := by
  rw [paperFourierDist_heavisideDivXDist]
  refine MeasureTheory.integral_congr_ae ?_
  have hne_ae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne_ae] with k hk
  rw [complex_log_I_mul_real hk]
  push_cast
  ring

/-- **Appendix A (`Eq. (13)`, line 308)**:
$$\mathscr{F}\left[\mathrm{Pf}\frac{1}{|x|}\right](\varphi) =
  \int_{-\infty}^\infty (-2\gamma - 2\ln|k|)\,\varphi(k)\,\mathrm{d}k.$$ -/
theorem paperFourierDist_pfAbsInvDist (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist pfAbsInvDist φ =
      ∫ k : ℝ, (-2 * (Real.eulerMascheroniConstant : ℂ) - 2 * (Real.log |k| : ℂ)) * φ k := by
  rw [pfAbsInvDist_eq_two_mul_heavisideDivX_sub_pvInv, paperFourierDist_sub,
    paperFourierDist_smul, sub_apply, smul_apply, smul_eq_mul,
    paperFourierDist_heavisideDivXDist_eq_real_imag, paperFourierDist_pvInvDist]
  have hint1 :
      Integrable
        (fun k : ℝ ↦
          (-((Real.eulerMascheroniConstant : ℂ)) - (Real.log |k| : ℂ) -
            Complex.I * ((Real.pi : ℂ) / 2) * (Real.sign k : ℂ)) * φ k) volume := by
    have hne_ae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
    have heq :
        (fun k : ℝ ↦
          (-((Real.eulerMascheroniConstant : ℂ)) - (Real.log |k| : ℂ) -
            Complex.I * ((Real.pi : ℂ) / 2) * (Real.sign k : ℂ)) * φ k) =ᵐ[volume]
        (fun k : ℝ ↦
          (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * φ k) := by
      filter_upwards [hne_ae] with k hk
      rw [complex_log_I_mul_real hk]
      push_cast
      ring
    exact (integrable_gamma_sub_log_mul_schwartz φ).congr heq.symm
  have hint2 :
      Integrable (fun k : ℝ ↦ (-Complex.I * (Real.pi : ℂ) * (Real.sign k : ℂ)) * φ k) volume := by
    have hmeas_sign : Measurable Real.sign := by
      have heq :
          Real.sign = fun x : ℝ ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · simp [Real.sign_of_neg hx, hx, not_lt.mpr hx.le]
        · simp
        · simp [Real.sign_of_pos hx, hx]
      rw [heq]
      exact measurable_const.ite measurableSet_Ioi
        (measurable_const.ite measurableSet_Iio measurable_const)
    refine ((φ.integrable_pow_mul volume 0).const_mul Real.pi).mono' ?_
      (Filter.Eventually.of_forall fun k ↦ ?_)
    · exact ((measurable_const.mul (Complex.measurable_ofReal.comp hmeas_sign)).mul
        φ.continuous.measurable).aemeasurable.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
      have hsign : |Real.sign k| ≤ 1 := by
        rcases lt_trichotomy k 0 with hneg | rfl | hpos
        · simp [Real.sign_of_neg hneg]
        · simp
        · simp [Real.sign_of_pos hpos]
      simp only [pow_zero, one_mul, Real.norm_eq_abs]
      nlinarith [Real.pi_pos, norm_nonneg (φ k), mul_nonneg Real.pi_pos.le (norm_nonneg (φ k))]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub (hint1.const_mul 2) hint2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  push_cast
  ring

/-- Explicit regular-distribution formula for $\mathscr{F}[\Theta(x)/x^{n+1}]$ obtained by
combining Corollary 2.1 (`paperFourierDist_heavisideDivPowDist`) with Eq. `(6)`
(`paperFourierDist_heavisideDivXDist`):
$$\mathscr{F}\left[\frac{\Theta(x)}{x^{n+1}}\right](\varphi) =
  \int_{-\infty}^\infty \frac{(-ik)^n}{n!}
    \left(-\gamma - \ln(ik) + \sum_{l=1}^n \frac{1}{l}\right)\varphi(k)\,\mathrm{d}k.$$ -/
theorem paperFourierDist_heavisideDivPowDist_eq_integral (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist (heavisideDivPowDist n) φ =
      ∫ k : ℝ,
        (((-Complex.I * (k : ℂ)) ^ n / (n.factorial : ℂ)) *
          (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ)) +
            ∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ)))) * φ k := by
  rw [paperFourierDist_heavisideDivPowDist, paperFourierDist_heavisideDivXDist,
    ← MeasureTheory.integral_const_mul]
  let w : ℝ → ℂ := fun k ↦ (-Complex.I * (k : ℂ)) ^ n / (n.factorial : ℂ)
  have hw_tg : Function.HasTemperateGrowth w := by
    have h1 : Function.HasTemperateGrowth (fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n) :=
      ((Function.HasTemperateGrowth.const (-Complex.I)).mul
        Complex.hasTemperateGrowth_ofReal).pow n
    have h2 := h1.mul (Function.HasTemperateGrowth.const ((n.factorial : ℂ)⁻¹))
    convert h2 using 1
    ext x
    simp [w, div_eq_mul_inv]
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ w φ
  have hψ_apply (k : ℝ) : ψ k = w k * φ k :=
    SchwartzMap.smulLeftCLM_apply_apply hw_tg φ k
  have hint_a :
      Integrable
        (fun k : ℝ ↦
          (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * ψ k)
        volume :=
    integrable_gamma_sub_log_mul_schwartz ψ
  have hint_b :
      Integrable
        (fun k : ℝ ↦ (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) * (w k * φ k)) volume := by
    have h_eq :
        (fun k : ℝ ↦ (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) * (w k * φ k)) =
          fun k : ℝ ↦ (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) * ψ k := by
      ext k
      rw [hψ_apply k]
    rw [h_eq]
    exact (ψ.integrable_pow_mul volume 0).const_mul
      ‖∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))‖ |>.mono'
      (continuous_const.mul ψ.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ by simp)
  change (∫ k : ℝ,
      (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * ψ k) +
    (∫ k : ℝ, (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) * (w k * φ k)) = _
  rw [← MeasureTheory.integral_add hint_a hint_b]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [hψ_apply k]
  dsimp only [w]
  simp only [mul_add, add_mul, sub_mul, mul_sub]
  ring

/-! ### 4. Regular-Distribution Representatives and Section 1.1 Eq. `(5)` -/

/-- Explicit regular-distribution density of $\mathscr{F}[\Theta(x)/x^m]$ (`m ≥ 1`) obtained from
Corollary 2.1 and Eq. `(6)`:
$$\mathscr{F}\left[\frac{\Theta(x)}{x^m}\right](z) =
  \frac{(-iz)^{m-1}}{(m-1)!}\left(-\gamma - \ln(iz) + \sum_{l=1}^{m-1} \frac{1}{l}\right).$$ -/
@[expose] noncomputable def fourierHeavisideDivPowRep (m : ℕ) (z : ℂ) : ℂ :=
  ((-Complex.I * z) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
    (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * z) +
      ∑ l ∈ Finset.range (m - 1), (1 / ((l + 1 : ℕ) : ℂ)))

theorem fourierHeavisideDivPowRep_apply (m : ℕ) (z : ℂ) :
    fourierHeavisideDivPowRep m z =
      ((-Complex.I * z) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
        (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * z) +
          ∑ l ∈ Finset.range (m - 1), (1 / ((l + 1 : ℕ) : ℂ))) := rfl

/-- Explicit regular-distribution density of $\mathscr{F}[\Theta(x)/x]$ (`Eq. (6)`):
$\mathscr{F}[\Theta(x)/x](z) = -\gamma - \ln(iz)$. -/
@[expose] noncomputable def fourierHeavisideDivXRep (z : ℂ) : ℂ :=
  fourierHeavisideDivPowRep 1 z

@[simp]
theorem fourierHeavisideDivXRep_apply (z : ℂ) :
    fourierHeavisideDivXRep z =
      -((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * z) := by
  simp [fourierHeavisideDivXRep, fourierHeavisideDivPowRep]

theorem paperFourierDist_heavisideDivXDist_eq_integral_rep (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist heavisideDivXDist φ =
      ∫ k : ℝ, fourierHeavisideDivXRep (k : ℂ) * φ k := by
  rw [paperFourierDist_heavisideDivXDist]
  simp [fourierHeavisideDivXRep_apply]

theorem paperFourierDist_heavisideDivPowDist_eq_integral_rep {m : ℕ} (hm : 1 ≤ m)
    (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist (heavisideDivPowDist (m - 1)) φ =
      ∫ k : ℝ, fourierHeavisideDivPowRep m (k : ℂ) * φ k := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  simpa [fourierHeavisideDivPowRep] using
    paperFourierDist_heavisideDivPowDist_eq_integral (m - 1) φ

/-- **Section 1.1 Equation `(5)`** (`arXiv:2110.00638`, lines 129–140):
for every $k \ne 0$,
$$\int_0^\infty \frac{\sin(kx)}{x}\,\mathrm{d}x =
  \frac{1}{2i}\mathscr{F}\left[\frac{\Theta(x)}{x}\right]_{-k} -
  \frac{1}{2i}\mathscr{F}\left[\frac{\Theta(x)}{x}\right]_{k},$$
reconciled with `\label{formula2}` via Eq. `(6)`. -/
theorem improperDirichletIntegral_sin_mul_div_eq_dist_diff {k : ℝ} (hk : k ≠ 0) :
    ((limUnder atTop (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x) : ℝ) : ℂ) =
      (1 / (2 * Complex.I)) * fourierHeavisideDivXRep ((-k : ℝ) : ℂ) -
        (1 / (2 * Complex.I)) * fourierHeavisideDivXRep (k : ℂ) := by
  rw [(tendsto_integral_sin_mul_div_x k).limUnder_eq]
  simp only [fourierHeavisideDivXRep_apply]
  have h := dirichletDistPairing_eq_pi_mul_sign hk
  linear_combination -h

/-- **Distributional pairing form of Equation `(5)`** in `𝓢'(ℝ, ℂ)`:
for every test function $\psi \in \mathscr{S}(\mathbb{R}, \mathbb{C})$,
$$\int_{-\infty}^\infty \left(\int_0^\infty \frac{\sin(kx)}{x}\,\mathrm{d}x\right)\psi(k)\,
    \mathrm{d}k =
  \frac{1}{2i}\left(\mathscr{F}\left[\frac{\Theta(x)}{x}\right](\psi(-\cdot)) -
    \mathscr{F}\left[\frac{\Theta(x)}{x}\right](\psi)\right).$$ -/
theorem distributional_dirichlet_integral_eq (ψ : 𝓢(ℝ, ℂ)) :
    (∫ k : ℝ,
        ((limUnder atTop (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x) : ℝ) : ℂ) * ψ k) =
      (1 / (2 * Complex.I)) *
        (paperFourierDist heavisideDivXDist
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv ψ) -
          paperFourierDist heavisideDivXDist ψ) := by
  let ψ_neg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv ψ
  have hneg_int :
      paperFourierDist heavisideDivXDist ψ_neg =
        ∫ k : ℝ, fourierHeavisideDivXRep ((-k : ℝ) : ℂ) * ψ k := by
    rw [paperFourierDist_heavisideDivXDist_eq_integral_rep]
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun k : ℝ ↦ fourierHeavisideDivXRep (k : ℂ) * ψ_neg k)
    rw [← hmp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp [ψ_neg]
  have hpos_int :
      paperFourierDist heavisideDivXDist ψ =
        ∫ k : ℝ, fourierHeavisideDivXRep (k : ℂ) * ψ k :=
    paperFourierDist_heavisideDivXDist_eq_integral_rep ψ
  have hint_neg : Integrable (fun k : ℝ ↦ fourierHeavisideDivXRep ((-k : ℝ) : ℂ) * ψ k) volume := by
    have h1 := integrable_gamma_sub_log_mul_schwartz ψ_neg
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (g := fun k : ℝ ↦
          (-((Real.eulerMascheroniConstant : ℂ)) - Complex.log (Complex.I * (k : ℂ))) * ψ_neg k)
    have h2 := hmp.mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun k ↦ ?_)
    simp [ψ_neg, fourierHeavisideDivXRep_apply]
  have hint_pos : Integrable (fun k : ℝ ↦ fourierHeavisideDivXRep (k : ℂ) * ψ k) volume := by
    refine (integrable_gamma_sub_log_mul_schwartz ψ).congr (Filter.Eventually.of_forall fun k ↦ ?_)
    simp [fourierHeavisideDivXRep_apply]
  change _ = (1 / (2 * Complex.I)) *
    (paperFourierDist heavisideDivXDist ψ_neg - paperFourierDist heavisideDivXDist ψ)
  rw [hneg_int, hpos_int, ← MeasureTheory.integral_sub hint_neg hint_pos,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  have hne_ae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne_ae] with k hk
  rw [improperDirichletIntegral_sin_mul_div_eq_dist_diff hk]
  ring

end Papers.arxiv_2110_00638
