module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ConditionalExamples
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.OligopolyODEExistence
public import Papers.arxiv_2107_12094.OligopolyODEUniqueness
public import Papers.arxiv_2107_12094.CounterexamplesMonopolist

import PaperLib.Probability.Density.LogConcaveConvolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2107_12094.GaussianRatios
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Source-Errata Counterexamples: Oligopoly Existence and Tail Uniqueness (`arXiv:2107.12094`)

Formalizes compiling genuine-carrier counterexamples under all standing assumptions for:
- Erratum 7 (`July26.tex:944, 961`, `Ass B.3` / `AssODEEx` and `Thm 2.16` `P'_*(n) → ±∞` at
  `γd = 0` via standard Gaussian `S` and standard logistic `M`),
- Erratum 8 (`July26.tex:941`, `Ass B.4` / `AssODEUniLiteral` inverted tail exponent via smooth
  Student/Pareto density `(3/4) (1 + z^2)^(-5/2)` and `g(y) = y / 2`),
- Erratum 9 (`July26.tex:1027–1034`, `\eqref{eq:pf:thm:ODE:Bz}` Appendix B gap monotonicity on
  `[y_-, (id - g)⁻¹(0)]` failing under `AssODEEx ∧ AssODEUni ∧ AssG` via a two-Gaussian mixture).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2107_12094

section Erratum7_AssODEExLogistic

/-- Standard logistic probability density `fM(m) = exp (-m) / (1 + exp (-m))^2`. -/
noncomputable def logisticPDF (m : ℝ) : ℝ := Real.exp (-m) / (1 + Real.exp (-m)) ^ 2

theorem logisticPDF_def (m : ℝ) :
    logisticPDF m = Real.exp (-m) / (1 + Real.exp (-m)) ^ 2 := by rfl

private lemma logisticPDF_pos (m : ℝ) : 0 < logisticPDF m := by
  dsimp [logisticPDF]; positivity

private lemma logisticPDF_even (m : ℝ) : logisticPDF (-m) = logisticPDF m := by
  dsimp [logisticPDF]; rw [neg_neg, Real.exp_neg]; field_simp [(Real.exp_pos m).ne']; ring

private lemma continuous_logisticPDF : Continuous logisticPDF :=
  (Real.continuous_exp.comp continuous_neg).div
    ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2)
    fun m ↦ pow_ne_zero 2 (by positivity)

private noncomputable def logisticScore (u : ℝ) : ℝ :=
  (1 - Real.exp (-u)) / (1 + Real.exp (-u))

private lemma abs_logisticScore_lt_one (u : ℝ) : |logisticScore u| < 1 := by
  have hden : 1 + Real.exp (-u) ≠ 0 := by positivity
  have h1_eq : 1 - logisticScore u = 2 * Real.exp (-u) / (1 + Real.exp (-u)) := by
    dsimp [logisticScore]; field_simp [hden]; ring
  have h2_eq : 1 + logisticScore u = 2 / (1 + Real.exp (-u)) := by
    dsimp [logisticScore]; field_simp [hden]; ring
  have h1 : 0 < 1 - logisticScore u := by rw [h1_eq]; positivity
  have h2 : 0 < 1 + logisticScore u := by rw [h2_eq]; positivity
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_logisticPDF (u : ℝ) :
    HasDerivAt logisticPDF (-logisticScore u * logisticPDF u) u := by
  have hden : 1 + Real.exp (-u) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
    (hasDerivAt_neg u).exp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-x)) ^ 2)
      (2 * (1 + Real.exp (-u)) * (-Real.exp (-u))) u := by
    have h2' : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-x)) ^ 2)
        ((2 : ℕ) * (1 + Real.exp (-u)) ^ (2 - 1) * (-Real.exp (-u))) u :=
      (h1.const_add 1).pow 2
    exact h2'.congr_deriv (by ring)
  refine (h1.div h2 (pow_ne_zero 2 hden)).congr_deriv ?_
  dsimp [logisticScore, logisticPDF]; field_simp [hden]; ring

/-- The standard logistic density `logisticPDF` is log-concave on `ℝ`. -/
lemma isLogConcavePDF_logisticPDF : IsLogConcavePDF logisticPDF := by
  have hd_cdf (m : ℝ) : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) (logisticPDF m) m := by
    have hden : 1 + Real.exp (-m) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-m)) m :=
      ((hasDerivAt_neg m).exp.const_add 1).congr_deriv (by ring)
    exact (h1.inv hden).congr_deriv (by dsimp [logisticPDF]; ring)
  have hlim : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) atTop (𝓝 1) := by
    have he : Tendsto (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) atTop (𝓝 ((1 + 0 : ℝ)⁻¹)) :=
      ((tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))).inv₀
        (by norm_num)
    simpa using he
  have hi_pos : IntegrableOn logisticPDF (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun m _ ↦ hd_cdf m)
      (fun m _ ↦ (logisticPDF_pos m).le) hlim
  have hint_pos : ∫ m in Ioi (0 : ℝ), logisticPDF m = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (fun m _ ↦ hd_cdf m)
      (fun m _ ↦ (logisticPDF_pos m).le) hlim, neg_zero, Real.exp_zero]
    norm_num
  have mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hi_neg : IntegrableOn logisticPDF (Iio (0 : ℝ)) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := logisticPDF) (s := Iio (0 : ℝ))
    rw [hmap, show (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at him
    exact him.mpr (hi_pos.congr_fun (fun x _ ↦ (logisticPDF_even x).symm) measurableSet_Ioi)
  have hint_neg : ∫ m in Iio (0 : ℝ), logisticPDF m = 1 / 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have heq : (fun m : ℝ ↦ (Iio (0 : ℝ)).indicator logisticPDF (-m)) =
        (Ioi (0 : ℝ)).indicator logisticPDF := funext fun m ↦ by
      by_cases hm : 0 < m
      · simp [hm, show -m < 0 by linarith, logisticPDF_even]
      · have hm' : ¬(-m < 0) := by linarith
        simp [hm, hm']
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi, hint_pos]
  have hi_all : Integrable logisticPDF volume := by
    have hi_neg' : IntegrableOn logisticPDF (Iic (0 : ℝ)) := by
      change Integrable logisticPDF (volume.restrict (Iic (0 : ℝ)))
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
      exact hi_neg
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
    exact IntegrableOn.union hi_neg' hi_pos
  have hint_all : ∫ m, logisticPDF m = 1 := by
    have hsp := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hi_all
    rw [Set.compl_Iio, integral_Ici_eq_integral_Ioi, hint_neg, hint_pos] at hsp
    linarith
  let φ : ℝ → ℝ := fun m ↦ -m - 2 * Real.log (1 + Real.exp (-m))
  have hd_φ (m : ℝ) : HasDerivAt φ (1 - 2 / (1 + Real.exp (-m))) m := by
    have h0 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-m)) m :=
      ((hasDerivAt_neg m).exp.const_add 1).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (-x)))
        ((-Real.exp (-m)) / (1 + Real.exp (-m))) m :=
      h0.log (by positivity)
    refine (((hasDerivAt_id' m).neg).sub (h1.const_mul 2)).congr_deriv ?_
    have hden : 1 + Real.exp (-m) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hanti_φ' : Antitone (deriv φ) := fun a b hab ↦ by
    rw [(hd_φ a).deriv, (hd_φ b).deriv]
    have hexp : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
    have hdiv : 2 / (1 + Real.exp (-a)) ≤ 2 / (1 + Real.exp (-b)) :=
      div_le_div_of_nonneg_left two_pos.le (by positivity) (by linarith)
    linarith
  have hconc : ConcaveOn ℝ univ φ :=
    hanti_φ'.concaveOn_univ_of_deriv fun m ↦ (hd_φ m).differentiableAt
  have hexp_φ : (fun m ↦ ENNReal.ofReal (logisticPDF m)) =
      fun m ↦ ENNReal.ofReal (Real.exp (φ m)) := funext fun m ↦ by
    congr 1; dsimp [φ, logisticPDF]
    rw [Real.exp_sub, show 2 * Real.log (1 + Real.exp (-m)) =
        Real.log ((1 + Real.exp (-m)) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  refine isLogConcavePDF_iff.mpr ⟨fun m ↦ (logisticPDF_pos m).le, hi_all, hint_all,
    hexp_φ ▸ TauCeti.logConcave_ofReal_exp_iff.mpr hconc⟩

private lemma logistic_eff_integrable_facts (y : ℝ) :
    let fS := gaussianPDFReal 0 (1 : ℝ≥0)
    effDensity logisticPDF fS 1 y = ∫ s : ℝ, fS s * logisticPDF (s - y) ∧
      (∫ m : ℝ, (y + 1 * m) * fS (y + 1 * m) * logisticPDF m) =
        ∫ s : ℝ, s * fS s * logisticPDF (s - y) ∧
      Integrable (fun s : ℝ ↦ fS s * logisticPDF (s - y)) volume ∧
      Integrable (fun s : ℝ ↦ s * fS s * logisticPDF (s - y)) volume ∧
      Integrable (fun s : ℝ ↦ (-logisticScore (s - y)) * (fS s * logisticPDF (s - y))) volume ∧
      (∫ s : ℝ, s * fS s * logisticPDF (s - y)) =
        ∫ s : ℝ, (-logisticScore (s - y)) * (fS s * logisticPDF (s - y)) := by
  intro fS
  have hfS_lc := isLogConcavePDF_gaussianPDFReal 0 one_ne_zero
  have hl_bd (u : ℝ) : logisticPDF u ≤ 1 := by
    dsimp [logisticPDF]
    have hexp : Real.exp (-u) ≤ 1 + Real.exp (-u) := by linarith
    have hsq : 1 + Real.exp (-u) ≤ (1 + Real.exp (-u)) ^ 2 := by
      nlinarith [Real.exp_pos (-u)]
    exact (div_le_one (by positivity)).mpr (hexp.trans hsq)
  have hfS_cont : Continuous fS :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  have hi0 : Integrable (fun s : ℝ ↦ fS s * logisticPDF (s - y)) volume := by
    refine hfS_lc.integrable.mono' (hfS_cont.mul
      (continuous_logisticPDF.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    have h1 : ‖fS s * logisticPDF (s - y)‖ = fS s * logisticPDF (s - y) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 s)
        (logisticPDF_pos _).le)]
    rw [h1]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 s) (hl_bd _)
  have hi1 : Integrable (fun s : ℝ ↦ s * fS s * logisticPDF (s - y)) volume := by
    have hs1 := (hfS_lc.integrable_pow_mul 1).norm
    refine hs1.mono' (((continuous_id.mul hfS_cont).mul
      (continuous_logisticPDF.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    have h1 : ‖s * fS s * logisticPDF (s - y)‖ = |s| * fS s * logisticPDF (s - y) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 s),
        abs_of_nonneg (logisticPDF_pos _).le]
    have h2 : ‖s ^ 1 * gaussianPDFReal 0 1 s‖ = |s| * fS s := by
      rw [Real.norm_eq_abs, pow_one, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 s)]
    calc ‖s * fS s * logisticPDF (s - y)‖ = |s| * fS s * logisticPDF (s - y) := h1
      _ ≤ |s| * fS s * 1 := mul_le_mul_of_nonneg_left (hl_bd _)
          (mul_nonneg (abs_nonneg s) (gaussianPDFReal_nonneg 0 1 s))
      _ = ‖s ^ 1 * gaussianPDFReal 0 1 s‖ := by rw [mul_one, h2]
  have hq0 : Integrable (fun s : ℝ ↦ logisticScore (s - y) * (fS s * logisticPDF (s - y)))
      volume := by
    have hmc : Continuous (fun s ↦ logisticScore (s - y)) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_id.sub continuous_const).neg)).div
        (continuous_const.add (Real.continuous_exp.comp
          (continuous_id.sub continuous_const).neg))
        fun s ↦ by positivity
    refine hi0.mono' (hmc.mul (hfS_cont.mul
      (continuous_logisticPDF.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    have h1 : ‖logisticScore (s - y) * (fS s * logisticPDF (s - y))‖ =
        |logisticScore (s - y)| * (fS s * logisticPDF (s - y)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg 0 1 s) (logisticPDF_pos _).le)]
    rw [h1]
    simpa [fS] using mul_le_mul_of_nonneg_right (abs_logisticScore_lt_one (s - y)).le
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 s) (logisticPDF_pos (s - y)).le)
  have hq0_neg : Integrable
      (fun s : ℝ ↦ (-logisticScore (s - y)) * (fS s * logisticPDF (s - y))) volume := by
    simpa [neg_mul] using hq0.neg
  have hibp : ∫ s : ℝ, (s * fS s * logisticPDF (s - y) +
      logisticScore (s - y) * (fS s * logisticPDF (s - y))) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun s ↦ (-fS s) * logisticPDF (s - y))
      (fun s ↦ ?_) (hi1.add hq0) (hi0.neg.congr (ae_of_all _ fun s ↦ by dsimp; ring))
    have hfd : HasDerivAt (fun x : ℝ ↦ -fS x) (s * fS s) s := by
      have h0 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s).neg
      refine h0.congr_deriv ?_; simp only [sub_zero, NNReal.coe_one, div_one]; ring
    have hld : HasDerivAt (fun x : ℝ ↦ logisticPDF (x - y))
        (-logisticScore (s - y) * logisticPDF (s - y)) s := by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - y) 1 s := (hasDerivAt_id' s).sub_const y
      refine ((hasDerivAt_logisticPDF (s - y)).comp s hsub).congr_deriv ?_; ring
    refine (hfd.mul hld).congr_deriv ?_; ring
  have heq_ibp : (∫ s : ℝ, s * fS s * logisticPDF (s - y)) =
      ∫ s : ℝ, (-logisticScore (s - y)) * (fS s * logisticPDF (s - y)) := by
    have hadd : (∫ s : ℝ, (s * fS s * logisticPDF (s - y) +
        logisticScore (s - y) * (fS s * logisticPDF (s - y)))) =
        (∫ s : ℝ, s * fS s * logisticPDF (s - y)) +
        ∫ s : ℝ, logisticScore (s - y) * (fS s * logisticPDF (s - y)) :=
      integral_add hi1 hq0
    rw [hadd] at hibp
    have hneg : ∫ s : ℝ, (-logisticScore (s - y)) * (fS s * logisticPDF (s - y)) =
        -(∫ s : ℝ, logisticScore (s - y) * (fS s * logisticPDF (s - y))) := by
      simp_rw [neg_mul, integral_neg]
    linarith
  have hshift0 : effDensity logisticPDF fS 1 y = ∫ s : ℝ, fS s * logisticPDF (s - y) := by
    rw [effDensity_def, ← integral_add_left_eq_self (μ := volume)
      (fun s ↦ fS s * logisticPDF (s - y)) y]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    simp only [one_mul, add_sub_cancel_left]
  have hshift1 : (∫ m : ℝ, (y + 1 * m) * fS (y + 1 * m) * logisticPDF m) =
      ∫ s : ℝ, s * fS s * logisticPDF (s - y) := by
    rw [← integral_add_left_eq_self (μ := volume) (fun s ↦ s * fS s * logisticPDF (s - y)) y]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    simp only [one_mul, add_sub_cancel_left]
  exact ⟨hshift0, hshift1, hi0, hi1, hq0_neg, heq_ibp⟩

private lemma logistic_abs_condMean_lt_one (y : ℝ) :
    |condMean logisticPDF (gaussianPDFReal 0 (1 : ℝ≥0)) 1 y| < 1 := by
  let fS := gaussianPDFReal 0 (1 : ℝ≥0)
  have hfS_cont : Continuous fS :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  obtain ⟨hden_eq, hnum_eq, hi0, _, hq0_neg, heq_ibp⟩ := logistic_eff_integrable_facts y
  have hpos_int : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ s, 0 < φ s) → Integrable φ volume →
      0 < ∫ s, φ s := fun {φ} hc hpos hi ↦ by
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
    have h01 : 0 < ∫ s in Ioc (0 : ℝ) 1, φ s := by
      have hc0 : 0 < ∫ _ in Ioc (0 : ℝ) 1, φ m := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
        exact hpos m
      exact hc0.trans_le (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hi.integrableOn measurableSet_Ioc fun s hs ↦ hm (Ioc_subset_Icc_self hs))
    exact h01.trans_le (setIntegral_le_integral hi (ae_of_all _ fun s ↦ (hpos s).le))
  have hf_pos : 0 < effDensity logisticPDF fS 1 y := by
    rw [hden_eq]
    exact hpos_int (hfS_cont.mul (continuous_logisticPDF.comp (continuous_id.sub continuous_const)))
      (fun s ↦ mul_pos (gaussianPDFReal_pos 0 1 s one_ne_zero) (logisticPDF_pos _)) hi0
  have hq_cont : Continuous (fun s ↦ logisticScore (s - y)) :=
    (continuous_const.sub (Real.continuous_exp.comp
      (continuous_id.sub continuous_const).neg)).div
      (continuous_const.add (Real.continuous_exp.comp
        (continuous_id.sub continuous_const).neg))
      fun s ↦ by positivity
  have hker_cont : Continuous (fun s ↦ fS s * logisticPDF (s - y)) :=
    hfS_cont.mul (continuous_logisticPDF.comp (continuous_id.sub continuous_const))
  have hplus_pos : 0 < effDensity logisticPDF fS 1 y +
      ∫ s : ℝ, s * fS s * logisticPDF (s - y) := by
    rw [hden_eq, heq_ibp, ← integral_add hi0 hq0_neg]
    have hc : Continuous (fun s ↦ (1 + -logisticScore (s - y)) * (fS s * logisticPDF (s - y))) :=
      ((continuous_const (y := (1 : ℝ))).add hq_cont.neg).mul hker_cont
    refine hpos_int (hc.congr fun s ↦ by ring) (fun s ↦ ?_) (hi0.add hq0_neg)
    have h1 := (abs_lt.mp (abs_logisticScore_lt_one (s - y))).2
    have h2 : 0 < fS s * logisticPDF (s - y) :=
      mul_pos (gaussianPDFReal_pos 0 1 s one_ne_zero) (logisticPDF_pos _)
    change 0 < fS s * logisticPDF (s - y) + (-logisticScore (s - y)) * (fS s * logisticPDF (s - y))
    nlinarith
  have hminus_pos : 0 < effDensity logisticPDF fS 1 y -
      ∫ s : ℝ, s * fS s * logisticPDF (s - y) := by
    rw [hden_eq, heq_ibp, ← integral_sub hi0 hq0_neg]
    have hc : Continuous (fun s ↦ (1 - -logisticScore (s - y)) * (fS s * logisticPDF (s - y))) :=
      ((continuous_const (y := (1 : ℝ))).sub hq_cont.neg).mul hker_cont
    refine hpos_int (hc.congr fun s ↦ by ring) (fun s ↦ ?_) (hi0.sub hq0_neg)
    have h1 := (abs_lt.mp (abs_logisticScore_lt_one (s - y))).1
    have h2 : 0 < fS s * logisticPDF (s - y) :=
      mul_pos (gaussianPDFReal_pos 0 1 s one_ne_zero) (logisticPDF_pos _)
    change 0 < fS s * logisticPDF (s - y) - (-logisticScore (s - y)) * (fS s * logisticPDF (s - y))
    nlinarith
  rw [condMean_def, show (∫ m : ℝ, fS (y + 1 * m) * logisticPDF m) = effDensity logisticPDF fS 1 y
      from (effDensity_def _ _ _ _).symm, hnum_eq, abs_div, abs_of_pos hf_pos, div_lt_one hf_pos]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma logistic_condMean_odd (y : ℝ) :
    condMean logisticPDF (gaussianPDFReal 0 (1 : ℝ≥0)) 1 (-y) =
      -condMean logisticPDF (gaussianPDFReal 0 (1 : ℝ≥0)) 1 y := by
  let fS := gaussianPDFReal 0 (1 : ℝ≥0)
  rw [condMean_def, condMean_def]
  have hden : (∫ m : ℝ, fS (-y + 1 * m) * logisticPDF m) =
      ∫ m : ℝ, fS (y + 1 * m) * logisticPDF m := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    have harg : -y + 1 * -m = -(y + 1 * m) := by ring
    dsimp only [fS]
    rw [harg, TauCeti.Probability.gaussianPDFReal_zero_neg 1 (y + 1 * m), logisticPDF_even]
  have hnum : (∫ m : ℝ, (-y + 1 * m) * fS (-y + 1 * m) * logisticPDF m) =
      -(∫ m : ℝ, (y + 1 * m) * fS (y + 1 * m) * logisticPDF m) := by
    rw [← integral_neg, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    have harg : -y + 1 * -m = -(y + 1 * m) := by ring
    dsimp only [fS]
    rw [harg, TauCeti.Probability.gaussianPDFReal_zero_neg 1 (y + 1 * m), logisticPDF_even]
    ring
  rw [hden, hnum, neg_div]

private lemma logistic_assGOli :
    AssGOli (condMean logisticPDF (gaussianPDFReal 0 (1 : ℝ≥0)) 1) := by
  let fS := gaussianPDFReal 0 (1 : ℝ≥0)
  let fM := logisticPDF
  let g := condMean fM fS 1
  have hAss_ex : ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)), AssType fM fS ε S M μ :=
    exists_assType_of_isLogConcavePDF isLogConcavePDF_logisticPDF logisticPDF_pos
      (isLogConcavePDF_gaussianPDFReal 0 one_ne_zero)
      (fun s ↦ gaussianPDFReal_pos 0 1 s one_ne_zero)
  obtain ⟨_, _, _, _, hAss⟩ := hAss_ex
  have hg_cd : ContDiff ℝ 1 g := contDiff_condMean hAss one_pos
  let hExp : ℝ → ℝ := fun s ↦ fS s * Real.exp s
  have hhExp_eq : hExp = fun s ↦ Real.exp (1 / 2) * gaussianPDFReal 1 (1 : ℝ≥0) s :=
    funext fun s ↦ by
      simp only [hExp, fS, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hlhs : (√(2 * π))⁻¹ * Real.exp (-s ^ 2 / 2) * Real.exp s =
          (√(2 * π))⁻¹ * (Real.exp (-s ^ 2 / 2) * Real.exp s) := by ring
      have hrhs : Real.exp (1 / 2) * ((√(2 * π))⁻¹ * Real.exp (-(s - 1) ^ 2 / 2)) =
          (√(2 * π))⁻¹ * (Real.exp (1 / 2) * Real.exp (-(s - 1) ^ 2 / 2)) := by ring
      rw [hlhs, hrhs, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
  have hhExp_cont : Continuous hExp :=
    ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous).mul Real.continuous_exp
  have hhExp_nn : ∀ s, 0 ≤ hExp s := fun s ↦
    mul_nonneg (gaussianPDFReal_nonneg 0 1 s) (Real.exp_pos s).le
  have hhExp_int : Integrable hExp volume := by
    rw [hhExp_eq]; exact (integrable_gaussianPDFReal 1 1).const_mul _
  have hhExp_val : ∫ s, hExp s = Real.exp (1 / 2) := by
    rw [hhExp_eq, integral_const_mul, integral_gaussianPDFReal_eq_one 1 one_ne_zero, mul_one]
  let aKer : ℝ → ℝ → ℝ := fun y s ↦ hExp s / (1 + Real.exp (s - y)) ^ 2
  let aKer' : ℝ → ℝ → ℝ := fun y s ↦ 2 * hExp s * Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 3
  let bKer : ℝ → ℝ → ℝ := fun y s ↦ hExp s * (1 - Real.exp (s - y)) / (1 + Real.exp (s - y)) ^ 3
  let bKer' : ℝ → ℝ → ℝ := fun y s ↦
    hExp s * Real.exp (s - y) * (4 - 2 * Real.exp (s - y)) / (1 + Real.exp (s - y)) ^ 4
  have haKer_cont (y : ℝ) : Continuous (aKer y) :=
    hhExp_cont.div ((continuous_const.add (Real.continuous_exp.comp
      (continuous_id.sub continuous_const))).pow 2) fun s ↦ pow_ne_zero 2 (by positivity)
  have haKer'_cont (y : ℝ) : Continuous (aKer' y) :=
    ((continuous_const.mul hhExp_cont).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))).div
      ((continuous_const.add (Real.continuous_exp.comp
        (continuous_id.sub continuous_const))).pow 3) fun s ↦ pow_ne_zero 3 (by positivity)
  have hbKer_cont (y : ℝ) : Continuous (bKer y) :=
    (hhExp_cont.mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)))).div
      ((continuous_const.add (Real.continuous_exp.comp
        (continuous_id.sub continuous_const))).pow 3) fun s ↦ pow_ne_zero 3 (by positivity)
  have hbKer'_cont (y : ℝ) : Continuous (bKer' y) :=
    ((hhExp_cont.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))).mul
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.sub continuous_const))))).div
      ((continuous_const.add (Real.continuous_exp.comp
        (continuous_id.sub continuous_const))).pow 4) fun s ↦ pow_ne_zero 4 (by positivity)
  have haKer_bd (y s : ℝ) : ‖aKer y s‖ ≤ hExp s := by
    have hden : 1 ≤ (1 + Real.exp (s - y)) ^ 2 := by nlinarith [Real.exp_pos (s - y)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hhExp_nn s) (by positivity))]
    exact div_le_self (hhExp_nn s) hden
  have haKer'_bd (y s : ℝ) : ‖aKer' y s‖ ≤ 2 * hExp s := by
    have hu : 0 < Real.exp (s - y) := Real.exp_pos _
    have hpow : Real.exp (s - y) ≤ (1 + Real.exp (s - y)) ^ 3 := by
      nlinarith [hu, sq_nonneg (Real.exp (s - y))]
    have hnn : 0 ≤ 2 * hExp s * Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 3 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hhExp_nn s)) hu.le) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hpow (by linarith [hhExp_nn s])
  have hbKer_bd (y s : ℝ) : ‖bKer y s‖ ≤ hExp s := by
    have hu : 0 < Real.exp (s - y) := Real.exp_pos _
    have habs : |1 - Real.exp (s - y)| ≤ 1 + Real.exp (s - y) :=
      (abs_sub _ _).trans (by simp [abs_of_pos hu])
    have hpow : 1 + Real.exp (s - y) ≤ (1 + Real.exp (s - y)) ^ 3 := by
      have h1 : 1 ≤ 1 + Real.exp (s - y) := by linarith
      nlinarith [sq_nonneg (1 + Real.exp (s - y))]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hhExp_nn s),
      abs_of_nonneg (by positivity : 0 ≤ (1 + Real.exp (s - y)) ^ 3),
      div_le_iff₀ (by positivity)]
    calc hExp s * |1 - Real.exp (s - y)|
        ≤ hExp s * (1 + Real.exp (s - y)) := mul_le_mul_of_nonneg_left habs (hhExp_nn s)
      _ ≤ hExp s * (1 + Real.exp (s - y)) ^ 3 := mul_le_mul_of_nonneg_left hpow (hhExp_nn s)
  have hbKer'_bd (y s : ℝ) : ‖bKer' y s‖ ≤ 4 * hExp s := by
    have hu : 0 < Real.exp (s - y) := Real.exp_pos _
    have habs : |4 - 2 * Real.exp (s - y)| ≤ 4 * (1 + Real.exp (s - y)) := by
      have h1 : |4 - 2 * Real.exp (s - y)| ≤ 4 + 2 * Real.exp (s - y) := by
        simpa [abs_of_pos hu] using abs_sub (4 : ℝ) (2 * Real.exp (s - y))
      linarith
    have hmul : Real.exp (s - y) * |4 - 2 * Real.exp (s - y)| ≤
        4 * (1 + Real.exp (s - y)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left habs hu.le]
    have hpow : (1 + Real.exp (s - y)) ^ 2 ≤ (1 + Real.exp (s - y)) ^ 4 := by
      have h1 : 1 ≤ (1 + Real.exp (s - y)) ^ 2 := by nlinarith [hu]
      nlinarith [sq_nonneg ((1 + Real.exp (s - y)) ^ 2)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (hhExp_nn s),
      abs_of_pos hu, abs_of_nonneg (by positivity : 0 ≤ (1 + Real.exp (s - y)) ^ 4),
      div_le_iff₀ (by positivity), mul_assoc]
    calc hExp s * (Real.exp (s - y) * |4 - 2 * Real.exp (s - y)|)
        ≤ hExp s * (4 * (1 + Real.exp (s - y)) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (hhExp_nn s)
      _ ≤ hExp s * (4 * (1 + Real.exp (s - y)) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (hhExp_nn s)
      _ = 4 * hExp s * (1 + Real.exp (s - y)) ^ 4 := by ring
  have haKer_int (y : ℝ) : Integrable (aKer y) volume :=
    hhExp_int.mono' (haKer_cont y).aestronglyMeasurable (ae_of_all _ (haKer_bd y))
  have hbKer_int (y : ℝ) : Integrable (bKer y) volume :=
    hhExp_int.mono' (hbKer_cont y).aestronglyMeasurable (ae_of_all _ (hbKer_bd y))
  have haKer_hd (s y : ℝ) : HasDerivAt (fun x ↦ aKer x s) (aKer' y s) y := by
    have hden : 1 + Real.exp (s - y) ≠ 0 := by positivity
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (s - x)) (-Real.exp (s - y)) y := by
      refine (((hasDerivAt_const y s).sub (hasDerivAt_id' y)).exp).congr_deriv ?_
      simp only [Pi.sub_apply]; ring
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (s - x)) ^ 2)
        (2 * (1 + Real.exp (s - y)) * (-Real.exp (s - y))) y := by
      have hd' : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (s - x)) ^ 2)
          ((2 : ℕ) * (1 + Real.exp (s - y)) ^ (2 - 1) * (-Real.exp (s - y))) y :=
        (he.const_add 1).pow 2
      exact hd'.congr_deriv (by ring)
    refine ((hasDerivAt_const y (hExp s)).div hd (pow_ne_zero 2 hden)).congr_deriv ?_
    dsimp [aKer']; field_simp [hden]; ring
  have hbKer_hd (s y : ℝ) : HasDerivAt (fun x ↦ bKer x s) (bKer' y s) y := by
    have hden : 1 + Real.exp (s - y) ≠ 0 := by positivity
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (s - x)) (-Real.exp (s - y)) y := by
      refine (((hasDerivAt_const y s).sub (hasDerivAt_id' y)).exp).congr_deriv ?_
      simp only [Pi.sub_apply]; ring
    have hnum : HasDerivAt (fun x : ℝ ↦ hExp s * (1 - Real.exp (s - x)))
        (hExp s * Real.exp (s - y)) y := by
      refine (((hasDerivAt_const y 1).sub he).const_mul (hExp s)).congr_deriv ?_
      ring
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (s - x)) ^ 3)
        (3 * (1 + Real.exp (s - y)) ^ 2 * (-Real.exp (s - y))) y := by
      have hd' : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (s - x)) ^ 3)
          ((3 : ℕ) * (1 + Real.exp (s - y)) ^ (3 - 1) * (-Real.exp (s - y))) y :=
        (he.const_add 1).pow 3
      exact hd'.congr_deriv (by ring)
    refine (hnum.div hd (pow_ne_zero 3 hden)).congr_deriv ?_
    dsimp [bKer']; field_simp [hden]; ring
  let A : ℝ → ℝ := fun y ↦ ∫ s, aKer y s
  let B : ℝ → ℝ := fun y ↦ ∫ s, bKer y s
  have hA_hd (y : ℝ) : HasDerivAt A (∫ s, aKer' y s) y :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := aKer) (F' := aKer') univ_mem
      (Eventually.of_forall fun x ↦ (haKer_cont x).aestronglyMeasurable) (haKer_int y)
      (haKer'_cont y).aestronglyMeasurable (ae_of_all _ fun s x _ ↦ haKer'_bd x s)
      (hhExp_int.const_mul 2) (ae_of_all _ fun s x _ ↦ haKer_hd s x)).2
  have hB_hd (y : ℝ) : HasDerivAt B (∫ s, bKer' y s) y :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := bKer) (F' := bKer') univ_mem
      (Eventually.of_forall fun x ↦ (hbKer_cont x).aestronglyMeasurable) (hbKer_int y)
      (hbKer'_cont y).aestronglyMeasurable (ae_of_all _ fun s x _ ↦ hbKer'_bd x s)
      (hhExp_int.const_mul 4) (ae_of_all _ fun s x _ ↦ hbKer_hd s x)).2
  have hg_eq_BA (y : ℝ) : g y = B y / A y ∧ 0 < A y := by
    obtain ⟨hden_eq, hnum_eq, hi0, _, _, heq_ibp⟩ := logistic_eff_integrable_facts y
    have hA_eq : A y = Real.exp y * effDensity fM fS 1 y := by
      rw [hden_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      have hs_pos : 0 < Real.exp (s - y) := Real.exp_pos _
      have he1 : Real.exp y * Real.exp (s - y) = Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      dsimp [aKer, hExp, fM, logisticPDF]
      rw [Real.exp_neg (s - y)]
      have hrw : (Real.exp (s - y))⁻¹ / (1 + (Real.exp (s - y))⁻¹) ^ 2 =
          Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [hrw]
      calc fS s * Real.exp s / (1 + Real.exp (s - y)) ^ 2
          = fS s * (Real.exp y * Real.exp (s - y)) / (1 + Real.exp (s - y)) ^ 2 := by rw [he1]
        _ = Real.exp y * (fS s * (Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 2)) := by ring
    have hB_eq : B y = Real.exp y * ∫ s, s * fS s * fM (s - y) := by
      rw [heq_ibp, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      have hs_pos : 0 < Real.exp (s - y) := Real.exp_pos _
      dsimp [bKer, hExp, fM, logisticPDF, logisticScore]
      rw [Real.exp_neg (s - y)]
      have he1 : Real.exp y * Real.exp (s - y) = Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      have hrw1 : -(1 - (Real.exp (s - y))⁻¹) / (1 + (Real.exp (s - y))⁻¹) =
          (1 - Real.exp (s - y)) / (1 + Real.exp (s - y)) := by
        field_simp [hs_pos.ne']; ring
      have hrw2 : (Real.exp (s - y))⁻¹ / (1 + (Real.exp (s - y))⁻¹) ^ 2 =
          Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 2 := by
        field_simp [hs_pos.ne']; ring
      rw [show -((1 - (Real.exp (s - y))⁻¹) / (1 + (Real.exp (s - y))⁻¹)) =
          -(1 - (Real.exp (s - y))⁻¹) / (1 + (Real.exp (s - y))⁻¹) by ring, hrw1, hrw2]
      have hden_ne : 1 + Real.exp (s - y) ≠ 0 := by positivity
      calc hExp s * (1 - Real.exp (s - y)) / (1 + Real.exp (s - y)) ^ 3
          = (fS s * (Real.exp y * Real.exp (s - y))) * (1 - Real.exp (s - y)) /
              (1 + Real.exp (s - y)) ^ 3 := by dsimp [hExp]; rw [he1]
        _ = Real.exp y * ((1 - Real.exp (s - y)) / (1 + Real.exp (s - y)) *
              (fS s * (Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 2))) := by
            field_simp [hden_ne]
    have hf_pos : 0 < effDensity fM fS 1 y := effDensity_pos hAss one_pos y
    have hA_pos : 0 < A y := by rw [hA_eq]; exact mul_pos (Real.exp_pos y) hf_pos
    refine ⟨?_, hA_pos⟩
    dsimp [g]; rw [condMean_def, show (∫ m, fS (y + 1 * m) * fM m) = effDensity fM fS 1 y from
      (effDensity_def _ _ _ _).symm, hnum_eq, hB_eq, hA_eq,
      mul_div_mul_left _ _ (Real.exp_pos y).ne']
  have hexp_lim (s : ℝ) : Tendsto (fun y : ℝ ↦ Real.exp (s - y)) atTop (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ Real.exp s * Real.exp (-y)) atTop (𝓝 (Real.exp s * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [mul_zero] at ht
    exact ht.congr fun y ↦ by rw [← Real.exp_add, ← sub_eq_add_neg]
  have hA_lim : Tendsto A atTop (𝓝 (Real.exp (1 / 2))) := by
    rw [← hhExp_val]
    refine tendsto_integral_filter_of_dominated_convergence hExp
      (Eventually.of_forall fun y ↦ (haKer_cont y).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ (haKer_bd y)) hhExp_int
      (ae_of_all _ fun s ↦ ?_)
    have ht : Tendsto (fun y : ℝ ↦ hExp s / (1 + Real.exp (s - y)) ^ 2) atTop
        (𝓝 (hExp s / (1 + 0) ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.add (hexp_lim s)).pow 2) (by norm_num)
    simpa using ht
  have hB_lim : Tendsto B atTop (𝓝 (Real.exp (1 / 2))) := by
    rw [← hhExp_val]
    refine tendsto_integral_filter_of_dominated_convergence hExp
      (Eventually.of_forall fun y ↦ (hbKer_cont y).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ (hbKer_bd y)) hhExp_int
      (ae_of_all _ fun s ↦ ?_)
    have ht : Tendsto (fun y : ℝ ↦ hExp s * (1 - Real.exp (s - y)) / (1 + Real.exp (s - y)) ^ 3)
        atTop (𝓝 (hExp s * (1 - 0) / (1 + 0) ^ 3)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hexp_lim s))).div
        ((tendsto_const_nhds.add (hexp_lim s)).pow 3) (by norm_num)
    simpa using ht
  have hA'_lim : Tendsto (fun y : ℝ ↦ ∫ s, aKer' y s) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 2 * hExp s)
      (Eventually.of_forall fun y ↦ (haKer'_cont y).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ (haKer'_bd y)) (hhExp_int.const_mul 2)
      (ae_of_all _ fun s ↦ ?_)
    have ht : Tendsto (fun y : ℝ ↦ 2 * hExp s * Real.exp (s - y) / (1 + Real.exp (s - y)) ^ 3)
        atTop (𝓝 (2 * hExp s * 0 / (1 + 0) ^ 3)) :=
      (tendsto_const_nhds.mul (hexp_lim s)).div
        ((tendsto_const_nhds.add (hexp_lim s)).pow 3) (by norm_num)
    simpa using ht
  have hB'_lim : Tendsto (fun y : ℝ ↦ ∫ s, bKer' y s) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 4 * hExp s)
      (Eventually.of_forall fun y ↦ (hbKer'_cont y).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ae_of_all _ (hbKer'_bd y)) (hhExp_int.const_mul 4)
      (ae_of_all _ fun s ↦ ?_)
    have ht : Tendsto (fun y : ℝ ↦ hExp s * Real.exp (s - y) * (4 - 2 * Real.exp (s - y)) /
        (1 + Real.exp (s - y)) ^ 4) atTop (𝓝 (hExp s * 0 * (4 - 2 * 0) / (1 + 0) ^ 4)) :=
      ((tendsto_const_nhds.mul (hexp_lim s)).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hexp_lim s)))).div
        ((tendsto_const_nhds.add (hexp_lim s)).pow 4) (by norm_num)
    simpa using ht
  have hderiv_eq (y : ℝ) :
      deriv g y = ((∫ s, bKer' y s) * A y - B y * (∫ s, aKer' y s)) / A y ^ 2 := by
    have hq := (hB_hd y).div (hA_hd y) (hg_eq_BA y).2.ne'
    have heq : g = fun x ↦ B x / A x := funext fun x ↦ (hg_eq_BA x).1
    rw [heq]; exact hq.deriv
  have htop : Tendsto (deriv g) atTop (𝓝 0) := by
    have hlim := ((hB'_lim.mul hA_lim).sub (hB_lim.mul hA'_lim)).div (hA_lim.pow 2)
      (pow_ne_zero 2 (Real.exp_pos _).ne')
    rw [zero_mul, mul_zero, sub_zero, zero_div] at hlim
    exact hlim.congr fun y ↦ (hderiv_eq y).symm
  have hbot : Tendsto (deriv g) atBot (𝓝 0) := by
    have heven (y : ℝ) : deriv g (-y) = deriv g y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ g (-x)) (-deriv g (-y)) y :=
        ((hg_cd.differentiable one_ne_zero (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ -g x) (-(deriv g y)) y :=
        (hg_cd.differentiable one_ne_zero y).hasDerivAt.neg
      have heq : (fun x : ℝ ↦ g (-x)) = fun x ↦ -g x := funext logistic_condMean_odd
      rw [heq] at h1
      linarith [h1.unique h2]
    exact (htop.comp tendsto_neg_atBot_atTop).congr fun y ↦ heven y
  exact assGOli_iff.mpr ⟨hg_cd, 1 / 2, by norm_num,
    htop.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hbot.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))⟩

/-- **Erratum 7 (`July26.tex:944, 961`, `Ass B.3` / `AssODEEx` and `Thm 2.16` `P'_*(n) → ±∞` at
`γd = 0`)**:
For `S ~ N(0, 1)`, `M ~ Logistic` (`fM(m) = exp(-m) / (1 + exp(-m))^2`), `γc = 1`, `γd = 0`,
`K = 2`, both `AssType` and `AssGOli` hold and `|g(y)| < 1` globally, yet:
1. `AssODEEx 2 1 0 f g` fails (because `1 - g' ≤ Cg < 1` forces `g' ≥ 1 - Cg > 0`, contradicting
   `|g| < 1`), and
2. the unique equilibrium ODE solution `pStar` from `thm_ODE_of_assType` is globally bounded on
   `{0}ᶜ`, hence fails `Tendsto pStar atBot atBot` and `Tendsto pStar atTop atTop`. -/
theorem erratum_ass_ode_ex_logistic_counterexample :
    let fS := gaussianPDFReal 0 (1 : ℝ≥0)
    let fM := logisticPDF
    let f := effDensity fM fS 1
    let g := condMean fM fS 1
    (∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)), AssType fM fS ε S M μ) ∧
      (∀ y : ℝ, |g y| < 1) ∧ AssGOli g ∧ ¬ AssODEEx 2 1 0 f g ∧
      ∃ pStar : ℝ → ℝ, IsOligopolyODESol 2 1 0 f g pStar ∧
        (∀ n ≠ 0, |pStar n| < 1 + max (effCDF f 0 / f 0) (effSurvival f 0 / f 0)) ∧
        ¬ Tendsto pStar atBot atBot ∧ ¬ Tendsto pStar atTop atTop := by
  intro fS fM f g
  obtain ⟨ε, S, M, μ, hAss⟩ := exists_assType_of_isLogConcavePDF isLogConcavePDF_logisticPDF
    logisticPDF_pos (isLogConcavePDF_gaussianPDFReal 0 one_ne_zero)
    (fun s ↦ gaussianPDFReal_pos 0 1 s one_ne_zero)
  have hg_bd : ∀ y : ℝ, |g y| < 1 := logistic_abs_condMean_lt_one
  have hGOli : AssGOli g := logistic_assGOli
  have hEx_not : ¬ AssODEEx 2 1 0 f g := by
    intro hEx
    rcases assODEEx_def 2 1 0 f g ▸ hEx with
      ⟨_, hg_cd, _, δ, Cg, Cf, _, _, _, hCg_lt, hg_bnd, _, _⟩
    have hCg_lt1 : Cg < 1 := by
      have : ((0 : ℝ) + (2 : ℕ) * (1 : ℝ)) / ((2 : ℕ) * (1 : ℝ)) = 1 := by norm_num
      linarith
    have hc_pos : 0 < 1 - Cg := sub_pos.mpr hCg_lt1
    let R : ℝ := 3 / (1 - Cg)
    have hR_pos : 0 < R := by positivity
    obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope g hR_pos hg_cd.continuous.continuousOn
      ((hg_cd.differentiable one_ne_zero).differentiableOn)
    have hd_ge : 1 - Cg ≤ deriv g ξ := by linarith [(hg_bnd ξ).2]
    have hdiff_ge : 3 ≤ g R - g 0 := by
      rw [hξ, sub_zero, le_div_iff₀ hR_pos] at hd_ge
      have hmul : (1 - Cg) * R = 3 := by dsimp [R]; field_simp [hc_pos.ne']
      linarith
    have hR_lt := (abs_lt.mp (hg_bd R)).2
    have h0_gt := (abs_lt.mp (hg_bd 0)).1
    linarith
  obtain ⟨pStar, hp_sol, _, hpM_bar, hpP_bar, _, _⟩ :=
    thm_ODE_of_assType (K := 2) (γd := 0) le_rfl one_pos le_rfl hAss hGOli
  obtain ⟨δ, Cf, hB⟩ := assType_assGOli_satisfies_barrier_hypotheses (K := 2) (γd := 0)
    le_rfl one_pos le_rfl hAss hGOli
  have hw_s := odeUpperMinus_props hB
  have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  have hz0_eq : Function.invFun (fun u : ℝ ↦ u - g u) 0 = 0 := by
    have hg0 : g 0 = 0 := by
      have h0 := logistic_condMean_odd 0
      rw [neg_zero] at h0
      linarith
    have hsm : StrictMono (fun u : ℝ ↦ u - g u) := strictMono_of_deriv_pos fun y ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ u - g u) (1 - deriv g y) y :=
        (hasDerivAt_id' y).sub
          ((contDiff_condMean hAss one_pos).differentiable one_ne_zero y).hasDerivAt
      rw [hd.deriv]; linarith [deriv_lt_one_condMean hAss one_pos y]
    have hinv : Function.invFun (fun u : ℝ ↦ u - g u) (0 - g 0) = 0 :=
      Function.leftInverse_invFun hsm.injective 0
    simpa [hg0] using hinv
  have hw_bd (n : ℝ) : |odeUpperMinus 2 1 0 g n| < 1 := by
    have hA0 := hw_s.2.2.2.1 n
    rw [odeNumA_apply, zero_mul, zero_sub] at hA0
    have heq : odeUpperMinus 2 1 0 g n = g (odeUpperMinus 2 1 0 g n + (2 : ℕ) * 1 * n) := by
      linarith
    rw [heq]; exact hg_bd _
  let B : ℝ := 1 + max (effCDF f 0 / f 0) (effSurvival f 0 / f 0)
  have hp_bd (n : ℝ) (hn : n ≠ 0) : |pStar n| < B := by
    rcases lt_or_gt_of_ne hn with hn_lt | hn_gt
    · have hbar : odeLowerMinus 2 1 0 f g n < pStar n ∧ pStar n < odeUpperMinus 2 1 0 g n :=
        hpM_bar n hn_lt
      have hw_hi : odeUpperMinus 2 1 0 g n < 1 := (abs_lt.mp (hw_bd n)).2
      obtain ⟨_, hv_lt_z0, hv_B0⟩ := hv_s.2.2.1 n hn_lt.le
      rw [hz0_eq] at hv_lt_z0
      rw [odeDenMinus_def, odeNumA_apply, zero_mul, zero_sub] at hv_B0
      have hv_eq : odeLowerMinus 2 1 0 f g n =
          g (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) -
            effCDF f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
              f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) := by linarith
      have hr_le : effCDF f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
          f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) ≤ effCDF f 0 / f 0 :=
        monotone_effCDF_div hAss one_pos hv_lt_z0.le
      have hg_gt : -1 < g (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) :=
        (abs_lt.mp (hg_bd _)).1
      have hB_ge : effCDF f 0 / f 0 ≤ max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) :=
        le_max_left _ _
      have hFb_nn : 0 ≤ max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) :=
        (div_pos (effCDF_pos hAss one_pos 0) (effDensity_pos hAss one_pos 0)).le.trans hB_ge
      have hlo : -B < pStar n := by
        calc -B = -1 - max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) := by dsimp [B]; ring
          _ ≤ -1 - effCDF f 0 / f 0 := sub_le_sub_left hB_ge (-1)
          _ ≤ -1 - effCDF f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
              f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) := sub_le_sub_left hr_le (-1)
          _ < g (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) -
              effCDF f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
                f (odeLowerMinus 2 1 0 f g n + (2 : ℕ) * 1 * n) := sub_lt_sub_right hg_gt _
          _ = odeLowerMinus 2 1 0 f g n := hv_eq.symm
          _ < pStar n := hbar.1
      have hhi : pStar n < B := by dsimp [B]; linarith [hbar.2]
      exact abs_lt.mpr ⟨hlo, hhi⟩
    · have hbar : odeLowerPlus 2 1 0 g n < pStar n ∧ pStar n < odeUpperPlus 2 1 0 f g n :=
        hpP_bar n hn_gt
      have hw_lo : -1 < odeLowerPlus 2 1 0 g n := by
        rw [hw_s.1]; exact (abs_lt.mp (hw_bd n)).1
      obtain ⟨_, hv_gt_z0, hv_B0⟩ := hvP_s.2.2.1 n hn_gt.le
      rw [hz0_eq] at hv_gt_z0
      rw [odeDenPlus_def, odeNumA_apply, zero_mul, zero_sub] at hv_B0
      have hv_eq : odeUpperPlus 2 1 0 f g n =
          g (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) +
            effSurvival f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
              f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) := by linarith
      have hr_neg : -(effSurvival f 0 / f 0) ≤
          -(effSurvival f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
            f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n)) :=
        monotone_neg_effSurvival_div hAss one_pos hv_gt_z0.le
      have hg_lt : g (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) < 1 :=
        (abs_lt.mp (hg_bd _)).2
      have hB_ge : effSurvival f 0 / f 0 ≤ max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) :=
        le_max_right _ _
      have hF_nn : 0 ≤ max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) :=
        (div_pos (effCDF_pos hAss one_pos 0) (effDensity_pos hAss one_pos 0)).le.trans
          (le_max_left _ _)
      have hlo : -B < pStar n := by dsimp [B]; linarith [hbar.1]
      have hhi : pStar n < B := by
        calc pStar n < odeUpperPlus 2 1 0 f g n := hbar.2
          _ = g (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) +
              effSurvival f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
                f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) := hv_eq
          _ < 1 + effSurvival f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
              f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) := add_lt_add_left hg_lt _
          _ = 1 - -(effSurvival f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n) /
              f (odeUpperPlus 2 1 0 f g n + (2 : ℕ) * 1 * n)) := by ring
          _ ≤ 1 - -(effSurvival f 0 / f 0) := sub_le_sub_left hr_neg 1
          _ = 1 + effSurvival f 0 / f 0 := by ring
          _ ≤ 1 + max (effCDF f 0 / f 0) (effSurvival f 0 / f 0) := add_le_add_right hB_ge 1
          _ = B := rfl
      exact abs_lt.mpr ⟨hlo, hhi⟩
  have hnot_bot : ¬ Tendsto pStar atBot atBot := by
    intro ht
    obtain ⟨n, hn_lt, hn_le⟩ := ((eventually_lt_atBot (0 : ℝ)).and
      (ht.eventually (eventually_le_atBot (-B)))).exists
    have := (abs_lt.mp (hp_bd n hn_lt.ne)).1
    linarith
  have hnot_top : ¬ Tendsto pStar atTop atTop := by
    intro ht
    obtain ⟨n, hn_gt, hn_ge⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (ht.eventually (eventually_ge_atTop B))).exists
    have := (abs_lt.mp (hp_bd n hn_gt.ne')).2
    linarith
  exact ⟨⟨ε, S, M, μ, hAss⟩, hg_bd, hGOli, hEx_not, pStar, hp_sol, hp_bd, hnot_bot, hnot_top⟩

end Erratum7_AssODEExLogistic

section Erratum8_AssODEUniLiteral

/-- Smooth heavy-tailed probability density `(3/4) (1 + z^2)^(-5/2)` (`Student-t` with `4`
degrees of freedom up to scale, `F(z), F̄(z) ~ (1/4) |z|^{-3}`). -/
noncomputable def paretoSmoothPDF (z : ℝ) : ℝ :=
  (3 / 4 : ℝ) / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2))

theorem paretoSmoothPDF_def (z : ℝ) :
    paretoSmoothPDF z = (3 / 4 : ℝ) / ((1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) := by rfl

private lemma paretoSmoothPDF_pos (z : ℝ) : 0 < paretoSmoothPDF z := by
  have h1 : 0 < 1 + z ^ 2 := by positivity
  dsimp [paretoSmoothPDF]; positivity

private lemma paretoSmoothPDF_even (z : ℝ) : paretoSmoothPDF (-z) = paretoSmoothPDF z := by
  simp [paretoSmoothPDF]

private lemma contDiff_paretoSmoothPDF : ContDiff ℝ 1 paretoSmoothPDF := by
  have hbase : ContDiff ℝ 1 (fun z : ℝ ↦ 1 + z ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hden : ContDiff ℝ 1 (fun z : ℝ ↦ (1 + z ^ 2) ^ 2 * Real.sqrt (1 + z ^ 2)) :=
    (hbase.pow 2).mul (hbase.sqrt fun z ↦ by positivity)
  exact contDiff_const.div hden fun z ↦ by
    have h1 : 0 < 1 + z ^ 2 := by positivity
    positivity

private noncomputable def paretoAntideriv (z : ℝ) : ℝ :=
  (3 * z + 2 * z ^ 3) / (4 * (1 + z ^ 2) * Real.sqrt (1 + z ^ 2))

private lemma hasDerivAt_paretoAntideriv (z : ℝ) :
    HasDerivAt paretoAntideriv (paretoSmoothPDF z) z := by
  have hr_pos : 0 < 1 + z ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr hr_pos
  have hs_sq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hr_pos.le
  have hr_d : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have hs_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (2 * z / (2 * Real.sqrt (1 + z ^ 2))) z :=
    hr_d.sqrt hr_pos.ne'
  have hnum_d : HasDerivAt (fun x : ℝ ↦ 3 * x + 2 * x ^ 3) (3 + 6 * z ^ 2) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 z := by
      simpa using (hasDerivAt_id' z).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * z ^ 2) z := by
      simpa [mul_assoc] using ((hasDerivAt_pow 3 z).const_mul 2).congr_deriv (by norm_num; ring)
    exact h1.add h2
  have hden_d : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x ^ 2) * Real.sqrt (1 + x ^ 2))
      (4 * (2 * z) * Real.sqrt (1 + z ^ 2) +
        4 * (1 + z ^ 2) * (2 * z / (2 * Real.sqrt (1 + z ^ 2)))) z :=
    (hr_d.const_mul 4).mul hs_d
  refine (hnum_d.div hden_d (by positivity)).congr_deriv ?_
  dsimp [paretoSmoothPDF]
  field_simp [hs_pos.ne', hr_pos.ne']
  rw [hs_sq]; ring

private lemma tendsto_paretoAntideriv_atTop :
    Tendsto paretoAntideriv atTop (𝓝 (1 / 2 : ℝ)) := by
  have heq : ∀ᶠ z in atTop,
      paretoAntideriv z = (3 / z ^ 2 + 2) /
        (4 * (1 / z ^ 2 + 1) * Real.sqrt (1 / z ^ 2 + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have h1 : 1 + z ^ 2 = z ^ 2 * (1 / z ^ 2 + 1) := by field_simp [hz.ne']
    have hsq : Real.sqrt (1 + z ^ 2) = z * Real.sqrt (1 / z ^ 2 + 1) := by
      rw [h1, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
    dsimp [paretoAntideriv]
    rw [hsq]
    have hs_pos : 0 < Real.sqrt (1 / z ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hz.ne', hs_pos.ne']
  have hinv2 : Tendsto (fun z : ℝ ↦ 1 / z ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlim : Tendsto (fun z : ℝ ↦
      (3 / z ^ 2 + 2) / (4 * (1 / z ^ 2 + 1) * Real.sqrt (1 / z ^ 2 + 1))) atTop
      (𝓝 ((3 * 0 + 2) / (4 * (0 + 1) * Real.sqrt (0 + 1)))) := by
    have h3z : Tendsto (fun z : ℝ ↦ 3 / z ^ 2) atTop (𝓝 (3 * 0)) := by
      simpa only [mul_div_assoc', mul_one, mul_zero] using hinv2.const_mul 3
    have hr : Tendsto (fun z : ℝ ↦ Real.sqrt (1 / z ^ 2 + 1)) atTop
        (𝓝 (Real.sqrt (0 + 1))) :=
      (Real.continuous_sqrt.tendsto _).comp (hinv2.add tendsto_const_nhds)
    exact (h3z.add tendsto_const_nhds).div
      ((tendsto_const_nhds.mul (hinv2.add tendsto_const_nhds)).mul hr) (by norm_num)
  have hlim_val : (3 * (0 : ℝ) + 2) / (4 * (0 + 1) * Real.sqrt (0 + 1)) = 1 / 2 := by norm_num
  rw [hlim_val] at hlim
  exact hlim.congr' (heq.mono fun z hz ↦ hz.symm)

private lemma paretoSmoothPDF_integrable_and_survival :
    Integrable paretoSmoothPDF volume ∧ (∫ z : ℝ, paretoSmoothPDF z = 1) ∧
      (∀ z : ℝ, effSurvival paretoSmoothPDF z = 1 / 2 - paretoAntideriv z) ∧
      (∀ z : ℝ, effCDF paretoSmoothPDF z = effSurvival paretoSmoothPDF (-z)) := by
  have hi_pos (a : ℝ) : IntegrableOn paretoSmoothPDF (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := a) (fun z _ ↦ hasDerivAt_paretoAntideriv z)
      (fun z _ ↦ (paretoSmoothPDF_pos z).le) tendsto_paretoAntideriv_atTop
  have hsurv (z : ℝ) : effSurvival paretoSmoothPDF z = 1 / 2 - paretoAntideriv z := by
    rw [effSurvival_def]
    exact integral_Ioi_of_hasDerivAt_of_nonneg' (a := z)
      (fun t _ ↦ hasDerivAt_paretoAntideriv t) (fun t _ ↦ (paretoSmoothPDF_pos t).le)
      tendsto_paretoAntideriv_atTop
  have hi0 : IntegrableOn paretoSmoothPDF (Ioi (0 : ℝ)) := hi_pos 0
  have mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hi_neg : IntegrableOn paretoSmoothPDF (Iio (0 : ℝ)) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := paretoSmoothPDF) (s := Iio (0 : ℝ))
    rw [hmap, show (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at him
    exact him.mpr (hi0.congr_fun (fun x _ ↦ (paretoSmoothPDF_even x).symm) measurableSet_Ioi)
  have hi_all : Integrable paretoSmoothPDF volume := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
    exact IntegrableOn.union (hi_neg.congr_set_ae Iio_ae_eq_Iic.symm) hi0
  have hcdf_eq (z : ℝ) : effCDF paretoSmoothPDF z = effSurvival paretoSmoothPDF (-z) := by
    rw [effCDF_def, effSurvival_def, setIntegral_congr_set Iio_ae_eq_Iic.symm,
      ← MeasureTheory.integral_indicator measurableSet_Iio, ← integral_neg_eq_self]
    have heq : (fun y : ℝ ↦ (Iio z).indicator paretoSmoothPDF (-y)) =
        (Ioi (-z)).indicator paretoSmoothPDF := funext fun y ↦ by
      by_cases hy : -z < y
      · simp [hy, show -y < z by linarith, paretoSmoothPDF_even]
      · have hy' : ¬(-y < z) := by linarith
        simp [hy, hy']
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi]
  have hint_all : ∫ z : ℝ, paretoSmoothPDF z = 1 := by
    have hsp := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi_all
    rw [Set.compl_Iic, ← effCDF_def, ← effSurvival_def, hcdf_eq 0, neg_zero, hsurv 0] at hsp
    have h0 : paretoAntideriv 0 = 0 := by simp [paretoAntideriv]
    linarith [h0]
  exact ⟨hi_all, hint_all, hsurv, hcdf_eq⟩

private lemma paretoSmoothPDF_survival_bounds {z : ℝ} (hz : 1 ≤ z) :
    3 / (208 * z ^ 4) ≤ effSurvival paretoSmoothPDF z ∧
      effSurvival paretoSmoothPDF z ≤ 7 / (16 * z ^ 4) := by
  have hz_pos : 0 < z := zero_lt_one.trans_le hz
  have hsurv := paretoSmoothPDF_integrable_and_survival.2.2.1 z
  let r : ℝ := 1 + z ^ 2
  let s : ℝ := Real.sqrt r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hpos_conj : 0 < 2 * r * s + (3 * z + 2 * z ^ 3) := by positivity
  have hsurv_eq : effSurvival paretoSmoothPDF z =
      (4 + 3 * z ^ 2) / (4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3))) := by
    rw [hsurv]; dsimp [paretoAntideriv, r, s]
    field_simp [hs_pos.ne', hr_pos.ne', hpos_conj.ne']
    have hdiff_sq : (2 * r * s) ^ 2 - (3 * z + 2 * z ^ 3) ^ 2 = 4 + 3 * z ^ 2 := by
      have h1 : (2 * r * s) ^ 2 = 4 * r ^ 3 := by
        calc (2 * r * s) ^ 2 = 4 * r ^ 2 * s ^ 2 := by ring
          _ = 4 * r ^ 2 * r := by rw [hs_sq]
          _ = 4 * r ^ 3 := by ring
      rw [h1]; dsimp [r]; ring
    nlinarith [hdiff_sq]
  have hr_lo : z ^ 2 ≤ r := by dsimp [r]; linarith
  have hr_hi : r ≤ 2 * z ^ 2 := by dsimp [r]; nlinarith [hz]
  have hs_lo : z ≤ s := by
    rw [← Real.sqrt_sq hz_pos.le]; exact Real.sqrt_le_sqrt hr_lo
  have hs_hi : s ≤ 2 * z := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * z)]
    exact Real.sqrt_le_sqrt (by dsimp [r]; nlinarith [hz])
  have hconj_lo : 4 * z ^ 3 ≤ 2 * r * s + (3 * z + 2 * z ^ 3) := by
    have hrs : z ^ 3 ≤ r * s := by
      nlinarith [mul_le_mul hr_lo hs_lo (by positivity) (by positivity)]
    nlinarith [hz_pos]
  have hconj_hi : 2 * r * s + (3 * z + 2 * z ^ 3) ≤ 13 * z ^ 3 := by
    have hrs : r * s ≤ 4 * z ^ 3 := by
      calc r * s ≤ (2 * z ^ 2) * (2 * z) := mul_le_mul hr_hi hs_hi hs_pos.le (by positivity)
        _ = 4 * z ^ 3 := by ring
    have h3z : 3 * z ≤ 3 * z ^ 3 := by nlinarith [sq_nonneg (z - 1)]
    linarith
  have hD_lo : 16 * z ^ 6 ≤ 4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3)) := by
    have hrs : z ^ 3 ≤ r * s := by
      nlinarith [mul_le_mul hr_lo hs_lo (by positivity) (by positivity)]
    calc 16 * z ^ 6 = (4 * z ^ 3) * (4 * z ^ 3) := by ring
      _ ≤ (4 * (r * s)) * (2 * r * s + (3 * z + 2 * z ^ 3)) :=
          mul_le_mul (by linarith) hconj_lo (by positivity) (by positivity)
      _ = 4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3)) := by ring
  have hD_hi : 4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3)) ≤ 208 * z ^ 6 := by
    have hrs : r * s ≤ 4 * z ^ 3 := by
      calc r * s ≤ (2 * z ^ 2) * (2 * z) := mul_le_mul hr_hi hs_hi hs_pos.le (by positivity)
        _ = 4 * z ^ 3 := by ring
    calc 4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3))
        = (4 * (r * s)) * (2 * r * s + (3 * z + 2 * z ^ 3)) := by ring
      _ ≤ (16 * z ^ 3) * (13 * z ^ 3) :=
          mul_le_mul (by linarith) hconj_hi (by positivity) (by positivity)
      _ = 208 * z ^ 6 := by ring
  have hN_lo : 3 * z ^ 2 ≤ 4 + 3 * z ^ 2 := by linarith
  have hN_hi : 4 + 3 * z ^ 2 ≤ 7 * z ^ 2 := by nlinarith [hz]
  rw [hsurv_eq]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 3 * (4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3)))
        ≤ 3 * (208 * z ^ 6) := mul_le_mul_of_nonneg_left hD_hi (by norm_num)
      _ = 208 * z ^ 4 * (3 * z ^ 2) := by ring
      _ ≤ 208 * z ^ 4 * (4 + 3 * z ^ 2) := mul_le_mul_of_nonneg_left hN_lo (by positivity)
      _ = (4 + 3 * z ^ 2) * (208 * z ^ 4) := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (4 + 3 * z ^ 2) * (16 * z ^ 4)
        ≤ (7 * z ^ 2) * (16 * z ^ 4) := mul_le_mul_of_nonneg_right hN_hi (by positivity)
      _ = 7 * (16 * z ^ 6) := by ring
      _ ≤ 7 * (4 * r * s * (2 * r * s + (3 * z + 2 * z ^ 3))) :=
          mul_le_mul_of_nonneg_left hD_lo (by norm_num)

/-- **Erratum 8 (`July26.tex:941`, `Ass B.4` / `AssODEUniLiteral` inverted tail exponent)**:
For `K = 2`, `γc = 1`, `γd = 0`, `g(y) = y / 2` (`δ± = 1/2`), and the smooth probability density
`f(z) = (3/4) (1 + z^2)^(-5/2)`, `AssODEUniLiteral 2 1 0 f g` holds (requiring only
`|z|^2 F̄(z) → 0`), whereas repaired `AssODEUni 2 1 0 f g` fails (requiring `|z|^8 F̄(z) → 0`). -/
theorem erratum_ass_ode_uni_literal_counterexample :
    let f := paretoSmoothPDF
    let g : ℝ → ℝ := fun y ↦ y / 2
    (∀ z : ℝ, 0 < f z) ∧ Integrable f volume ∧ (∫ z : ℝ, f z = 1) ∧
      AssODEUniLiteral 2 1 0 f g ∧ ¬ AssODEUni 2 1 0 f g := by
  intro f g
  have hprops := paretoSmoothPDF_integrable_and_survival
  have hg_cd : ContDiff ℝ 1 g := contDiff_id.div_const 2
  have hgd (y : ℝ) : deriv g y = 1 / 2 := by
    have hd : HasDerivAt g (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id' y).div_const 2
    exact hd.deriv
  have htop_lit : Tendsto
      (fun z : ℝ ↦ |z| ^ (((2 : ℕ) - 1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ((2 : ℕ) + 0 / 1))) *
        effSurvival f z) atTop (𝓝 0) := by
    have hexp : (((2 : ℕ) : ℝ) - 1) / ((1 / 2 : ℝ) ^ 2 * ((2 : ℕ) + 0 / 1)) = 2 := by norm_num
    simp_rw [hexp]
    have hzero : Tendsto (fun z : ℝ ↦ (7 / 16 : ℝ) / z ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    refine squeeze_zero' (Eventually.of_forall fun z ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg z) 2) (by
        have h1 := integral_nonneg_of_ae (μ := volume.restrict (Ioi z))
          (ae_of_all _ fun t ↦ (paretoSmoothPDF_pos t).le)
        simpa only [effSurvival_def] using h1)) ?_ hzero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    have hbd := (paretoSmoothPDF_survival_bounds hz).2
    rw [abs_of_pos hz_pos, Real.rpow_two]
    calc z ^ 2 * effSurvival f z ≤ z ^ 2 * (7 / (16 * z ^ 4)) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg z)
      _ = (7 / 16 : ℝ) / z ^ 2 := by field_simp [hz_pos.ne']
  have hbot_lit : Tendsto
      (fun z : ℝ ↦ |z| ^ (((2 : ℕ) - 1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ((2 : ℕ) + 0 / 1))) *
        effCDF f z) atBot (𝓝 0) := by
    have ht := htop_lit.comp tendsto_neg_atBot_atTop
    refine ht.congr fun z ↦ ?_
    simp only [Function.comp_apply, abs_neg]
    rw [hprops.2.2.2 z]
  have hLit : AssODEUniLiteral 2 1 0 f g := by
    rw [assODEUniLiteral_def]
    exact ⟨contDiff_paretoSmoothPDF, hg_cd, 0, 0, 1 / 2, 1 / 2, le_rfl, le_rfl, by norm_num,
      by norm_num, fun y _ ↦ by rw [hgd y]; norm_num, fun y _ ↦ by rw [hgd y]; norm_num,
      hbot_lit, htop_lit⟩
  have hUni_not : ¬ AssODEUni 2 1 0 f g := by
    intro hUni
    rw [assODEUni_def] at hUni
    rcases hUni with
      ⟨_, _, _, nPlus, _, δPlus, _, _, _, hδPlus, _, hderivP, _, htailP⟩
    have hδP_le : δPlus ≤ 1 / 2 := by
      have h1 := hderivP nPlus le_rfl
      rw [hgd nPlus] at h1
      linarith
    let α : ℝ := ((2 : ℕ) + (0 : ℝ) / 1) / (((2 : ℕ) - 1) * δPlus ^ 2)
    have hα_ge : 8 ≤ α := by
      have hsq : δPlus ^ 2 ≤ 1 / 4 := by nlinarith [hδPlus, hδP_le]
      dsimp [α]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hsq]
    have hge_pos : ∀ᶠ z in atTop, (3 / 208 : ℝ) ≤ |z| ^ α * effSurvival f z := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hz_pos : 0 < z := zero_lt_one.trans_le hz
      have hbd := (paretoSmoothPDF_survival_bounds hz).1
      have hrpow : z ^ 8 ≤ |z| ^ α := by
        rw [abs_of_pos hz_pos, ← Real.rpow_natCast z 8]
        exact Real.rpow_le_rpow_of_exponent_le hz hα_ge
      have hprod := mul_le_mul hrpow hbd (by positivity) (Real.rpow_nonneg (abs_nonneg z) α)
      calc (3 / 208 : ℝ) = z ^ 8 * (3 / (208 * z ^ 4)) * (z ^ 4)⁻¹ := by
            field_simp [hz_pos.ne']
        _ ≤ z ^ 8 * (3 / (208 * z ^ 4)) := by
            have hz4 : 1 ≤ z ^ 4 := one_le_pow₀ hz
            have hz_nn : 0 ≤ z ^ 8 * (3 / (208 * z ^ 4)) := by positivity
            have : (z ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz4
            nlinarith
        _ ≤ |z| ^ α * effSurvival f z := hprod
    have hlim_ge := ge_of_tendsto htailP hge_pos
    norm_num at hlim_ge
  exact ⟨paretoSmoothPDF_pos, hprops.1, hprops.2.1, hLit, hUni_not⟩

end Erratum8_AssODEUniLiteral

section Erratum9_AssODEExGap

/-- Two-Gaussian mixture probability density `(99/100) φ_{0,1} + (1/100) φ_{-1/4, 1/2500}`
for Erratum 9 (`July26.tex:1027–1034`). -/
noncomputable def gapMixPDF (y : ℝ) : ℝ :=
  (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y +
    (1 / 100 : ℝ) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y

theorem gapMixPDF_def (y : ℝ) :
    gapMixPDF y = (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y +
      (1 / 100 : ℝ) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y := by rfl

@[simp, grind =]
theorem gapMixPDF_apply (y : ℝ) :
    gapMixPDF y = (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y +
      (1 / 100 : ℝ) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y := by rw [gapMixPDF_def]

private lemma gapMixPDF_v2_ne : (1 / 2500 : ℝ≥0) ≠ 0 := by norm_num

private lemma gapMixPDF_sqrt_v2 : Real.sqrt (1 / 2500 : ℝ) = 1 / 50 := by
  rw [show (1 / 2500 : ℝ) = (1 / 50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private noncomputable def gapMixDeriv (y : ℝ) : ℝ :=
  (99 / 100 : ℝ) * (-y * gaussianPDFReal 0 (1 : ℝ≥0) y) +
    (1 / 100 : ℝ) * (-2500 * (y + 1 / 4) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y)

private lemma gapMixPDF_basic :
    (∀ y : ℝ, 0 < gapMixPDF y) ∧ ContDiff ℝ 1 gapMixPDF ∧
      Integrable gapMixPDF volume ∧ (∫ y : ℝ, gapMixPDF y = 1) ∧
      Integrable (fun y : ℝ ↦ y ^ 2 * gapMixPDF y) volume ∧
      (∀ y : ℝ, HasDerivAt gapMixPDF (gapMixDeriv y) y) := by
  have hi1 := integrable_gaussianPDFReal 0 (1 : ℝ≥0)
  have hi2 := integrable_gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0)
  have hfn : gapMixPDF = fun y ↦ (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y +
      (1 / 100 : ℝ) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y := funext gapMixPDF_apply
  refine ⟨fun y ↦ ?_, ?_, hfn ▸ (hi1.const_mul _).add (hi2.const_mul _), ?_, ?_, fun y ↦ ?_⟩
  · rw [gapMixPDF_apply]; exact add_pos
      (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 y one_ne_zero))
      (mul_pos (by norm_num) (gaussianPDFReal_pos (-1 / 4) (1 / 2500) y gapMixPDF_v2_ne))
  · rw [hfn]; exact
      ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1).const_smul (99 / 100 : ℝ)).add
      ((TauCeti.Probability.contDiff_gaussianPDFReal (-1 / 4) (1 / 2500)).const_smul (1 / 100 : ℝ))
  · simp_rw [gapMixPDF_apply]; rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      integral_gaussianPDFReal_eq_one (-1 / 4) gapMixPDF_v2_ne]; norm_num
  · rw [show (fun y : ℝ ↦ y ^ 2 * gapMixPDF y) = fun y ↦ (99 / 100 : ℝ) * (y ^ 2 *
        gaussianPDFReal 0 (1 : ℝ≥0) y) + (1 / 100 : ℝ) * (y ^ 2 * gaussianPDFReal (-1 / 4)
        (1 / 2500 : ℝ≥0) y) from funext fun y ↦ by rw [gapMixPDF_apply]; ring]
    exact ((isLogConcavePDF_gaussianPDFReal 0 one_ne_zero).integrable_pow_mul 2 |>.const_mul _)
      |>.add ((isLogConcavePDF_gaussianPDFReal (-1 / 4) gapMixPDF_v2_ne).integrable_pow_mul 2
        |>.const_mul _)
  · rw [hfn]; refine (((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 (1 : ℝ≥0) y).const_mul
      _).add ((TauCeti.Probability.hasDerivAt_gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0)
      y).const_mul _)).congr_deriv ?_; dsimp [gapMixDeriv]; norm_num; ring

private lemma gapMixPDF_eff_formulas (y : ℝ) :
    effCDF gapMixPDF y =
        (99 / 100 : ℝ) * gaussianQ (-y) + (1 / 100 : ℝ) * gaussianQ (-50 * (y + 1 / 4)) ∧
      effSurvival gapMixPDF y =
        (99 / 100 : ℝ) * gaussianQ y + (1 / 100 : ℝ) * gaussianQ (50 * (y + 1 / 4)) := by
  have h1c := effCDF_gaussianPDFReal_eq_gaussianQ 0 one_ne_zero y
  have h2c := effCDF_gaussianPDFReal_eq_gaussianQ (-1 / 4) gapMixPDF_v2_ne y
  have h1s := effSurvival_gaussianPDFReal 0 one_ne_zero y
  have h2s := effSurvival_gaussianPDFReal (-1 / 4) gapMixPDF_v2_ne y
  rw [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one] at h1c h1s; push_cast at h2c h2s
  rw [gapMixPDF_sqrt_v2, show -((y - -1 / 4) / (1 / 50)) = -50 * (y + 1 / 4) by ring] at h2c
  rw [gapMixPDF_sqrt_v2, show (y - -1 / 4) / (1 / 50) = 50 * (y + 1 / 4) by ring] at h2s
  refine ⟨?_, ?_⟩
  · rw [effCDF_def]; simp_rw [gapMixPDF_apply]
    rw [integral_add ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      ((integrable_gaussianPDFReal (-1 / 4) (1 / 2500)).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul, ← effCDF_def, ← effCDF_def, h1c, h2c]
  · rw [effSurvival_def]; simp_rw [gapMixPDF_apply]
    rw [integral_add ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      ((integrable_gaussianPDFReal (-1 / 4) (1 / 2500)).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul, ← effSurvival_def, ← effSurvival_def, h1s, h2s]

private lemma gapMixPDF_eff_derivs (y : ℝ) :
    HasDerivAt (effCDF gapMixPDF) (gapMixPDF y) y ∧
      HasDerivAt (effSurvival gapMixPDF) (-gapMixPDF y) y ∧
      HasDerivAt (fun u ↦ effCDF gapMixPDF u / gapMixPDF u)
        (1 - effCDF gapMixPDF y * gapMixDeriv y / gapMixPDF y ^ 2) y ∧
      HasDerivAt (fun u ↦ effSurvival gapMixPDF u / gapMixPDF u)
        (-1 - effSurvival gapMixPDF y * gapMixDeriv y / gapMixPDF y ^ 2) y := by
  have hbas := gapMixPDF_basic; have hf_ne : gapMixPDF y ≠ 0 := (hbas.1 y).ne'
  have hp2_sc : 50 * gaussianPDFReal 0 (1 : ℝ≥0) (50 * (y + 1 / 4)) =
      gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-1 / 4) (1 / 2500 : ℝ≥0)]
    push_cast; rw [gapMixPDF_sqrt_v2, show (y - -1 / 4) / (1 / 50) = 50 * (y + 1 / 4) by ring]; ring
  have hF : HasDerivAt (effCDF gapMixPDF) (gapMixPDF y) y := by
    rw [show effCDF gapMixPDF = fun u ↦ (99 / 100 : ℝ) * gaussianQ (-u) + (1 / 100 : ℝ) *
      gaussianQ (-50 * (u + 1 / 4)) from funext fun u ↦ (gapMixPDF_eff_formulas u).1]
    refine ((((hasDerivAt_gaussianQ (-y)).comp y (hasDerivAt_neg y)).const_mul _).add
      (((hasDerivAt_gaussianQ _).comp y (by simpa using
        ((hasDerivAt_id' y).add_const (1 / 4 : ℝ)).const_mul (-50 : ℝ) :
        HasDerivAt (fun u : ℝ ↦ -50 * (u + 1 / 4)) (-50) y)).const_mul _)).congr_deriv ?_
    rw [gapMixPDF_apply, TauCeti.Probability.gaussianPDFReal_zero_neg 1 y, show -50 * (y + 1 / 4) =
      -(50 * (y + 1 / 4)) by ring, TauCeti.Probability.gaussianPDFReal_zero_neg 1 _, ← hp2_sc]; ring
  have hS : HasDerivAt (effSurvival gapMixPDF) (-gapMixPDF y) y := by
    rw [show effSurvival gapMixPDF = fun u ↦ (99 / 100 : ℝ) * gaussianQ u + (1 / 100 : ℝ) *
      gaussianQ (50 * (u + 1 / 4)) from funext fun u ↦ (gapMixPDF_eff_formulas u).2]
    refine (((hasDerivAt_gaussianQ y).const_mul _).add (((hasDerivAt_gaussianQ _).comp y (by
      simpa using ((hasDerivAt_id' y).add_const (1 / 4 : ℝ)).const_mul (50 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ 50 * (u + 1 / 4)) 50 y)).const_mul _)).congr_deriv ?_
    rw [gapMixPDF_apply, ← hp2_sc]; ring
  exact ⟨hF, hS, (hF.div (hbas.2.2.2.2.2 y) hf_ne).congr_deriv (by field_simp [hf_ne]),
    (hS.div (hbas.2.2.2.2.2 y) hf_ne).congr_deriv (by field_simp [hf_ne])⟩

private lemma gapMixPDF_tail_ratio {y : ℝ} (hy : 20 ≤ 1250 * (y + 1 / 4) ^ 2 - y ^ 2 / 2) :
    gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y ≤
      (50 / 1048576 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y := by
  have hexp20 : (1048576 : ℝ) ≤ Real.exp 20 := by
    rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1048576 : ℝ) = 2 ^ 20) ▸
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
  have hexp_neg : Real.exp (y ^ 2 / 2 - 1250 * (y + 1 / 4) ^ 2) ≤ 1 / 1048576 :=
    (Real.exp_le_exp.mpr (by linarith : y ^ 2 / 2 - 1250 * (y + 1 / 4) ^ 2 ≤ -20)).trans
      (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp20)
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-1 / 4) (1 / 2500 : ℝ≥0)]
  push_cast; rw [gapMixPDF_sqrt_v2, TauCeti.Probability.gaussianPDFReal_zero_one ((y - -1 / 4) /
    (1 / 50)), TauCeti.Probability.gaussianPDFReal_zero_one y, show -(((y - -1 / 4) /
    (1 / 50)) ^ 2 / 2) = -1250 * (y + 1 / 4) ^ 2 by ring, show (-1250 * (y + 1 / 4) ^ 2) =
    -(y ^ 2 / 2) + (y ^ 2 / 2 - 1250 * (y + 1 / 4) ^ 2) by ring, Real.exp_add]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(y ^ 2 / 2)) *
        Real.exp (y ^ 2 / 2 - 1250 * (y + 1 / 4) ^ 2)) / (1 / 50)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(y ^ 2 / 2)) * (1 / 1048576)) / (1 / 50) := by
        gcongr
    _ = (50 / 1048576 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) := by ring

private lemma gapMixPDF_ratio_sq_le {A B z y : ℝ} (hz : 0 ≤ z) (hA0 : 0 ≤ A)
    (hAQ : A ≤ gaussianQ z) (hB0 : 0 ≤ B) (hBp : B ≤ z * gaussianPDFReal 0 (1 : ℝ≥0) y)
    (hQp : gaussianQ z = millsRatio z * gaussianPDFReal 0 (1 : ℝ≥0) y) :
    0 ≤ A * B / gapMixPDF y ^ 2 ∧ A * B / gapMixPDF y ^ 2 ≤ 5 / 4 := by
  have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) y one_ne_zero
  have hf_lo : (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y ≤ gapMixPDF y := by
    rw [gapMixPDF_apply]; linarith [gaussianPDFReal_pos (-1 / 4) (1 / 2500 : ℝ≥0) y gapMixPDF_v2_ne]
  refine ⟨div_nonneg (mul_nonneg hA0 hB0) (sq_nonneg _), ?_⟩
  calc A * B / gapMixPDF y ^ 2 ≤ (gaussianQ z * (z * gaussianPDFReal 0 (1 : ℝ≥0) y)) /
          ((99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y) ^ 2 :=
        div_le_div₀ (mul_nonneg (gaussianQ_nonneg z) (mul_nonneg hz hp1.le))
          (mul_le_mul hAQ hBp hB0 (gaussianQ_nonneg z)) (by positivity)
          (pow_le_pow_left₀ (by positivity) hf_lo 2)
    _ = (10000 / 9801 : ℝ) * (z * millsRatio z) := by rw [hQp]; field_simp [hp1.ne']; ring
    _ ≤ 5 / 4 := by nlinarith [mul_millsRatio_lt_one z]

private lemma gapMixPDF_left_bounds {y : ℝ} (hy : y ≤ -1) :
    effCDF gapMixPDF y ≤ gaussianQ (-y) ∧
      1 / 4 ≤ 1 + deriv (fun u ↦ effCDF gapMixPDF u / gapMixPDF u) y - 1 / 2 ∧
      1 + deriv (fun u ↦ effCDF gapMixPDF u / gapMixPDF u) y - 1 / 2 ≤ 3 / 2 := by
  have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) y one_ne_zero
  have hp2 := gaussianPDFReal_pos (-1 / 4) (1 / 2500 : ℝ≥0) y gapMixPDF_v2_ne
  have hp2_le := gapMixPDF_tail_ratio (y := y) (by nlinarith [sq_nonneg (y + 1)])
  have hQ_cmp : gaussianQ (-50 * (y + 1 / 4)) ≤ gaussianQ (-y) := antitone_gaussianQ (by linarith)
  have hF_le : effCDF gapMixPDF y ≤ gaussianQ (-y) := by
    rw [(gapMixPDF_eff_formulas y).1]; linarith
  have hF0 : 0 ≤ effCDF gapMixPDF y :=
    effCDF_def gapMixPDF y ▸ MeasureTheory.integral_nonneg fun u ↦ (gapMixPDF_basic.1 u).le
  have hd0 : 0 ≤ gapMixDeriv y := by
    dsimp [gapMixDeriv]; refine add_nonneg ?_ ?_ <;> exact mul_nonneg (by norm_num)
      (mul_nonneg (by linarith) (by first | exact hp1.le | exact hp2.le))
  have hd_le : gapMixDeriv y ≤ (-y) * gaussianPDFReal 0 (1 : ℝ≥0) y := by
    have h1 : 2500 * -(y + 1 / 4) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y ≤
        2500 * (-y) * ((50 / 1048576 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        hp2_le hp2.le (mul_nonneg (by norm_num) (by linarith))
    dsimp [gapMixDeriv]; linarith [mul_nonneg (by linarith : 0 ≤ -y) hp1.le]
  have hr := gapMixPDF_ratio_sq_le (B := gapMixDeriv y) (by linarith : 0 ≤ -y) hF0 hF_le hd0 hd_le
    ((gaussianQ_eq_millsRatio_mul_gaussianPDFReal (-y)).trans
      (by rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 y]))
  rw [(gapMixPDF_eff_derivs y).2.2.1.deriv]
  exact ⟨hF_le, by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩

private lemma gapMixPDF_right_bounds {y : ℝ} (hy : 1 ≤ y) :
    effSurvival gapMixPDF y ≤ gaussianQ y ∧
      1 / 4 ≤ 1 - deriv (fun u ↦ effSurvival gapMixPDF u / gapMixPDF u) y - 1 / 2 ∧
      1 - deriv (fun u ↦ effSurvival gapMixPDF u / gapMixPDF u) y - 1 / 2 ≤ 3 / 2 := by
  have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) y one_ne_zero
  have hp2 := gaussianPDFReal_pos (-1 / 4) (1 / 2500 : ℝ≥0) y gapMixPDF_v2_ne
  have hp2_le := gapMixPDF_tail_ratio (y := y) (by nlinarith [sq_nonneg (y - 1)])
  have hQ_cmp : gaussianQ (50 * (y + 1 / 4)) ≤ gaussianQ y := antitone_gaussianQ (by linarith)
  have hS_le : effSurvival gapMixPDF y ≤ gaussianQ y := by
    rw [(gapMixPDF_eff_formulas y).2]; linarith
  have hS0 : 0 ≤ effSurvival gapMixPDF y :=
    effSurvival_def gapMixPDF y ▸ MeasureTheory.integral_nonneg fun u ↦ (gapMixPDF_basic.1 u).le
  have hd0 : 0 ≤ -gapMixDeriv y := by
    have h1 : 0 ≤ y * gaussianPDFReal 0 (1 : ℝ≥0) y := mul_nonneg (by linarith) hp1.le
    have h2 : 0 ≤ (y + 1 / 4) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y :=
      mul_nonneg (by linarith) hp2.le
    dsimp [gapMixDeriv]; linarith
  have hd_le : -gapMixDeriv y ≤ y * gaussianPDFReal 0 (1 : ℝ≥0) y := by
    have h1 : 2500 * (y + 1 / 4) * gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) y ≤
        2500 * (5 / 4 * y) * ((50 / 1048576 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        hp2_le hp2.le (mul_nonneg (by norm_num) (by linarith))
    dsimp [gapMixDeriv]; linarith [mul_nonneg (by linarith : 0 ≤ y) hp1.le]
  have hr := gapMixPDF_ratio_sq_le (B := -gapMixDeriv y) (by linarith : 0 ≤ y) hS0 hS_le hd0 hd_le
    (gaussianQ_eq_millsRatio_mul_gaussianPDFReal y)
  have heq : -1 - effSurvival gapMixPDF y * gapMixDeriv y / gapMixPDF y ^ 2 =
      -1 + effSurvival gapMixPDF y * (-gapMixDeriv y) / gapMixPDF y ^ 2 := by ring
  rw [(gapMixPDF_eff_derivs y).2.2.2.deriv, heq]
  exact ⟨hS_le, by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩

private lemma gapMixPDF_tail_div_lt {A y z : ℝ} (hz : 2 ≤ z) (hA : A ≤ gaussianQ z)
    (hQp : gaussianQ z = millsRatio z * gaussianPDFReal 0 (1 : ℝ≥0) y) :
    A / gapMixPDF y < 50 / 99 := by
  have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) y one_ne_zero
  have hf_lo : (99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y ≤ gapMixPDF y := by
    rw [gapMixPDF_apply]; linarith [gaussianPDFReal_pos (-1 / 4) (1 / 2500 : ℝ≥0) y gapMixPDF_v2_ne]
  have hinv : z⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc A / gapMixPDF y ≤ gaussianQ z / ((99 / 100 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y) :=
        div_le_div₀ (gaussianQ_nonneg z) hA (by positivity) hf_lo
    _ = (100 / 99 : ℝ) * millsRatio z := by rw [hQp]; field_simp [hp1.ne']
    _ < (100 / 99 : ℝ) * (1 / 2) :=
        mul_lt_mul_of_pos_left ((millsRatio_lt_inv (by linarith)).trans_le hinv) (by norm_num)
    _ = 50 / 99 := by norm_num

private lemma gapMixPDF_half_lt_div {A y : ℝ} (hy : y = -1 ∨ y = 1)
    (hA : (396 / 700 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) y < A) : (1 / 2 : ℝ) < A / gapMixPDF y := by
  have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) y one_ne_zero
  have hp2 := gapMixPDF_tail_ratio (y := y) (by rcases hy with rfl | rfl <;> norm_num)
  have hf_hi : gapMixPDF y ≤ gaussianPDFReal 0 (1 : ℝ≥0) y := by rw [gapMixPDF_apply]; linarith
  rw [lt_div_iff₀ (gapMixPDF_basic.1 y)]; nlinarith

private lemma gapMixPDF_root_bounds :
    sInf {u : ℝ | effCDF gapMixPDF u / gapMixPDF u + u - u / 2 = 0} ≤ -1 ∧
      1 ≤ sSup {u : ℝ | -(effSurvival gapMixPDF u / gapMixPDF u) + u - u / 2 = 0} := by
  have hbas := gapMixPDF_basic
  have hQ1_lo : (4 / 7 : ℝ) * gaussianPDFReal 0 (1 : ℝ≥0) 1 < gaussianQ 1 := by
    have hs : Real.sqrt ((1 : ℝ) ^ 2 + 4) < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hp1 := gaussianPDFReal_pos 0 (1 : ℝ≥0) 1 one_ne_zero
    exact (by rw [lt_div_iff₀ (by positivity)]; nlinarith [hp1, hs] : (4 / 7 : ℝ) *
      gaussianPDFReal 0 (1 : ℝ≥0) 1 < 2 * gaussianPDFReal 0 (1 : ℝ≥0) 1 /
      (Real.sqrt ((1 : ℝ) ^ 2 + 4) + 1)).trans (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1)
  let φM : ℝ → ℝ := fun u ↦ effCDF gapMixPDF u / gapMixPDF u + u - u / 2
  have hφM_neg : ∀ u ≤ -2, φM u < 0 := fun u hu ↦ by
    have hr := gapMixPDF_tail_div_lt (y := u) (by linarith : 2 ≤ -u)
      (gapMixPDF_left_bounds (by linarith)).1 ((gaussianQ_eq_millsRatio_mul_gaussianPDFReal
        (-u)).trans (by rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 u]))
    dsimp [φM]; linarith
  obtain ⟨uM, huM_mem, huM_eq⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1)
    ((((continuous_iff_continuousAt.mpr fun u ↦ (gapMixPDF_eff_derivs u).1.continuousAt).div
      hbas.2.1.continuous fun u ↦ (hbas.1 u).ne').add continuous_id).sub
      (continuous_id.div_const 2)).continuousOn ⟨(hφM_neg (-2) le_rfl).le, (by
        have hr := gapMixPDF_half_lt_div (A := effCDF gapMixPDF (-1)) (Or.inl rfl) (by
          rw [(gapMixPDF_eff_formulas (-1)).1, neg_neg,
            TauCeti.Probability.gaussianPDFReal_zero_neg 1 1]
          nlinarith [hQ1_lo, gaussianQ_pos (-50 * ((-1 : ℝ) + 1 / 4))])
        dsimp [φM]; linarith : (0 : ℝ) ≤ φM (-1))⟩
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival gapMixPDF u / gapMixPDF u) + u - u / 2
  have hφP_pos : ∀ u ≥ 2, 0 < φP u := fun u hu ↦ by
    have hr := gapMixPDF_tail_div_lt (y := u) hu (gapMixPDF_right_bounds (by linarith)).1
      (gaussianQ_eq_millsRatio_mul_gaussianPDFReal u)
    dsimp [φP]; linarith
  obtain ⟨uP, huP_mem, huP_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    ((((continuous_iff_continuousAt.mpr fun u ↦ (gapMixPDF_eff_derivs u).2.1.continuousAt).div
      hbas.2.1.continuous fun u ↦ (hbas.1 u).ne').neg.add continuous_id).sub
      (continuous_id.div_const 2)).continuousOn ⟨(by
        have hr := gapMixPDF_half_lt_div (A := effSurvival gapMixPDF 1) (Or.inr rfl) (by
          rw [(gapMixPDF_eff_formulas 1).2]
          nlinarith [hQ1_lo, gaussianQ_pos (50 * ((1 : ℝ) + 1 / 4))])
        dsimp [φP]; linarith : φP 1 ≤ 0), (hφP_pos 2 le_rfl).le⟩
  exact ⟨(csInf_le ⟨-2, fun u hu ↦ by by_contra! hlt; exact (hφM_neg u hlt.le).ne hu⟩
      huM_eq).trans huM_mem.2,
    huP_mem.1.trans (le_csSup ⟨2, fun u hu ↦ by by_contra! hgt; exact (hφP_pos u hgt.le).ne' hu⟩
      huP_eq)⟩

private lemma gapMixPDF_assODEEx_and_uni :
    AssG (fun y : ℝ ↦ y / 2) ∧ AssODEEx 2 1 1 gapMixPDF (fun y : ℝ ↦ y / 2) ∧
      AssODEUni 2 1 1 gapMixPDF (fun y : ℝ ↦ y / 2) := by
  let g : ℝ → ℝ := fun y ↦ y / 2; have hg_cd : ContDiff ℝ 1 g := contDiff_id.div_const 2
  have hgd (y : ℝ) : deriv g y = 1 / 2 :=
    (by simpa using (hasDerivAt_id' y).div_const 2 : HasDerivAt g (1 / 2 : ℝ) y).deriv
  have hbas := gapMixPDF_basic; have hroots := gapMixPDF_root_bounds
  have htopQ : Tendsto (fun z : ℝ ↦ |z| ^ (12 : ℝ) * gaussianQ z) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun z ↦ mul_nonneg (Real.rpow_nonneg
      (abs_nonneg z) 12) (gaussianQ_nonneg z)) ?_ (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) : Tendsto (fun z : ℝ ↦ (322560 : ℝ) / z ^ 2)
      atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    rw [abs_of_pos hz_pos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc z ^ 12 * gaussianQ z ≤ z ^ 12 * ((1 / 2 : ℝ) * Real.exp (-z ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (gaussianQ_le_half_mul_exp_neg_sq_div_two hz_pos.le)
            (by positivity)
      _ ≤ z ^ 12 * ((1 / 2 : ℝ) * ((5040 : ℝ) / (z ^ 2 / 2) ^ 7)) := by
          gcongr; rw [show (-z ^ 2 / 2 : ℝ) = -(z ^ 2 / 2) by ring, Real.exp_neg, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
          have h7 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 7 : ℝ))).mp
            (Real.pow_div_factorial_le_exp (z ^ 2 / 2) (by positivity) 7)
          rwa [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]] at h7
      _ = (322560 : ℝ) / z ^ 2 := by field_simp [hz_pos.ne']; ring
  have hexp : (((2 : ℕ) : ℝ) + 1 / 1) / (((2 : ℕ) - 1 : ℝ) * (1 / 2 : ℝ) ^ 2) = 12 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [assG_iff]; refine ⟨hg_cd, 1, one_pos, fun y ↦ ?_⟩
    rw [one_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_nonneg y]
  · rw [assODEEx_def]; refine ⟨hbas.2.1, hg_cd, hbas.1, 1 / 4, 1 / 2, 3 / 2, by norm_num,
      by norm_num, by norm_num, by norm_num, fun y ↦ by rw [hgd y]; norm_num,
      fun y hy ↦ by rw [hgd y]; exact (gapMixPDF_left_bounds (hy.trans hroots.1)).2,
      fun y hy ↦ by rw [hgd y]; exact (gapMixPDF_right_bounds (hroots.2.trans hy)).2⟩
  · rw [assODEUni_def]; refine ⟨hbas.2.1, hg_cd, 0, 0, 1 / 2, 1 / 2, le_rfl, le_rfl, by norm_num,
      by norm_num, fun y _ ↦ by rw [hgd y]; norm_num, fun y _ ↦ by rw [hgd y]; norm_num, ?_, ?_⟩
    · simpa only [hexp] using squeeze_zero' (Eventually.of_forall fun z ↦ mul_nonneg
        (Real.rpow_nonneg (abs_nonneg z) 12)
        (effCDF_def gapMixPDF z ▸ MeasureTheory.integral_nonneg fun u ↦ (hbas.1 u).le))
        ((eventually_le_atBot (-1 : ℝ)).mono fun z hz ↦ mul_le_mul_of_nonneg_left
          (gapMixPDF_left_bounds hz).1 (Real.rpow_nonneg (abs_nonneg z) 12))
        ((htopQ.comp tendsto_neg_atBot_atTop).congr fun z ↦ by simp [abs_neg])
    · simpa only [hexp] using squeeze_zero' (Eventually.of_forall fun z ↦ mul_nonneg
        (Real.rpow_nonneg (abs_nonneg z) 12)
        (effSurvival_def gapMixPDF z ▸ MeasureTheory.integral_nonneg fun u ↦ (hbas.1 u).le))
        ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ mul_le_mul_of_nonneg_left
          (gapMixPDF_right_bounds hz).1 (Real.rpow_nonneg (abs_nonneg z) 12)) htopQ

/-- **Erratum 9 (`July26.tex:1027–1034`, `\eqref{eq:pf:thm:ODE:Bz}` Appendix B gap)**:
For `K = 2`, `γc = 1`, `γd = 1`, `g(y) = y / 2`, and the smooth two-Gaussian mixture
`gapMixPDF y = (99/100) φ_{0,1}(y) + (1/100) φ_{-1/4, 1/2500}(y)`, all hypotheses `AssG`,
`AssODEEx`, `AssODEUni`, positivity, `L¹`-normalization, and finite second moment hold, yet
the claimed Appendix B interior lower bound `δ ≤ 1 + (F/f)'(y) - g'(y)` fails strictly at
`y = -27 / 100 ∈ (y_-, (id - g)⁻¹(0))`. -/
theorem erratum_ass_ode_ex_gap_counterexample :
    let f := gapMixPDF
    let g : ℝ → ℝ := fun y ↦ y / 2
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧ (∫ y : ℝ, f y = 1) ∧
      Integrable (fun y : ℝ ↦ y ^ 2 * f y) volume ∧
      AssG g ∧ AssODEEx 2 1 1 f g ∧ AssODEUni 2 1 1 f g ∧
      ∃ y ∈ Set.Ioo yMinus z0,
        1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y < 0 := by
  intro f g yMinus z0
  have hbas := gapMixPDF_basic; have hass := gapMixPDF_assODEEx_and_uni
  have hz0 : z0 = 0 := by
    have hval : z0 - g z0 = 0 := Function.invFun_eq (⟨(0 : ℝ), by simp [g]⟩ : ∃ x : ℝ, x - g x = 0)
    dsimp [g] at hval; linarith
  let yStar : ℝ := -27 / 100
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹; have hc_pos : 0 < c := by dsimp [c]; positivity
  have hp2_eq : gaussianPDFReal (-1 / 4) (1 / 2500 : ℝ≥0) yStar =
      50 * (c * Real.exp (-(1 / 2 : ℝ))) := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-1 / 4) (1 / 2500 : ℝ≥0)]
    push_cast; rw [gapMixPDF_sqrt_v2, TauCeti.Probability.gaussianPDFReal_zero_one ((yStar - -1 / 4)
      / (1 / 50)), show -(((yStar - -1 / 4) / (1 / 50)) ^ 2 / 2) = -(1 / 2 : ℝ) by
      dsimp [yStar]; norm_num]; dsimp [c]; ring
  have hf_hi : gapMixPDF yStar ≤ (397 / 300 : ℝ) * c :=
    calc gapMixPDF yStar = 99 / 100 * gaussianPDFReal 0 (1 : ℝ≥0) yStar +
          1 / 100 * (50 * (c * Real.exp (-(1 / 2 : ℝ)))) := by rw [gapMixPDF_apply, hp2_eq]
      _ ≤ 99 / 100 * c + 1 / 100 * (50 * (c * (2 / 3 : ℝ))) := by
          gcongr
          · rw [TauCeti.Probability.gaussianPDFReal_zero_one yStar]; exact mul_le_of_le_one_right
              hc_pos.le (Real.exp_le_one_iff.mpr (by dsimp [yStar]; norm_num))
          · have hgt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
              nlinarith [Real.exp_one_gt_d9, hexp_sq, Real.exp_pos (1 / 2 : ℝ)]
            rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; linarith
      _ = (397 / 300 : ℝ) * c := by ring
  have hf'_lo : (100 / 7 : ℝ) * c < gapMixDeriv yStar := by
    have h1 : 0 ≤ 99 / 100 * (-yStar * gaussianPDFReal 0 (1 : ℝ≥0) yStar) := mul_nonneg
      (by norm_num) (mul_nonneg (by dsimp [yStar]; norm_num)
        (gaussianPDFReal_pos 0 1 yStar one_ne_zero).le)
    have hlt : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
      nlinarith [Real.exp_one_lt_d9, hexp_sq, Real.exp_pos (1 / 2 : ℝ)]
    have hexp_lo : (4 / 7 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]; linarith
    have h2 : (4 / 7 : ℝ) * c < c * Real.exp (-(1 / 2 : ℝ)) := by nlinarith
    dsimp [gapMixDeriv]; rw [hp2_eq]; dsimp [yStar] at h1 ⊢; linarith
  have hF_lo : (4 / 5 : ℝ) * c < effCDF gapMixPDF yStar := by
    rw [(gapMixPDF_eff_formulas yStar).1]
    have hp1_lo : (19271 / 20000 : ℝ) * c ≤ gaussianPDFReal 0 (1 : ℝ≥0) (-yStar) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one (-yStar), show -((-yStar) ^ 2 / 2) =
        -(729 / 20000 : ℝ) by dsimp [yStar]; norm_num, mul_comm c]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(729 / 20000 : ℝ))])
        hc_pos.le
    have hs : Real.sqrt ((-yStar) ^ 2 + 4) ≤ 21 / 10 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; dsimp [yStar]; norm_num
    linarith [(by rw [lt_div_iff₀ (by dsimp [yStar]; positivity)]
                  dsimp [yStar] at hs ⊢; nlinarith [hp1_lo, hs, hc_pos] : (400 / 495 : ℝ) * c <
        2 * gaussianPDFReal 0 (1 : ℝ≥0) (-yStar) / (Real.sqrt ((-yStar) ^ 2 + 4) + (-yStar))).trans
        (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (-yStar)),
      gaussianQ_nonneg (-50 * (yStar + 1 / 4))]
  have hnum_gt : (3 / 2 : ℝ) * gapMixPDF yStar ^ 2 < effCDF gapMixPDF yStar * gapMixDeriv yStar :=
    calc (3 / 2 : ℝ) * gapMixPDF yStar ^ 2 ≤ (3 / 2 : ℝ) * ((397 / 300 : ℝ) * c) ^ 2 := by
          gcongr; exact (hbas.1 yStar).le
      _ < (4 / 5 : ℝ) * c * ((100 / 7 : ℝ) * c) := by nlinarith [sq_pos_of_pos hc_pos]
      _ < effCDF gapMixPDF yStar * gapMixDeriv yStar := mul_lt_mul' hF_lo.le hf'_lo (by positivity)
          ((mul_pos (by norm_num) hc_pos).trans hF_lo)
  refine ⟨hbas.1, hbas.2.2.1, hbas.2.2.2.1, hbas.2.2.2.2.1, hass.1, hass.2.1, hass.2.2, yStar,
    hz0 ▸ ⟨lt_of_le_of_lt gapMixPDF_root_bounds.1 (by norm_num), by norm_num⟩, ?_⟩
  change 1 + deriv (fun u ↦ effCDF gapMixPDF u / gapMixPDF u) yStar - deriv g yStar < 0
  rw [(gapMixPDF_eff_derivs yStar).2.2.1.deriv,
    (by simpa using (hasDerivAt_id' yStar).div_const 2 : HasDerivAt g (1 / 2 : ℝ) yStar).deriv]
  linarith [(lt_div_iff₀ (sq_pos_of_pos (hbas.1 yStar))).mpr hnum_gt]

end Erratum9_AssODEExGap
end Papers.arxiv_2107_12094
