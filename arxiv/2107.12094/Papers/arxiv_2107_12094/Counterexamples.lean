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
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Source-Errata Counterexamples: Oligopoly and Lemma C.2 (`arXiv:2107.12094`)

Formalizes compiling genuine-carrier counterexamples under all standing assumptions for the
remaining verified errata in `July26.tex` (`arXiv:2107.12094v1`):
- Erratum 2 (`July26.tex:431`, `Ass 2.18` / `AssFOliLiteral` missing minus sign on `F̄/f`),
- Erratum 5 (`July26.tex:452`, `Rem 2.20` missing `σ_M^2` in `\sqrt{σ_S^2 + γ_c^2}`),
- Erratum 6 (`July26.tex:1367-1373`, Lemma C.2 sign reversal and unbounded `g` with `|G| ≤ H`),
- Erratum 7 (`July26.tex:944, 961`, `Ass B.3` and `Thm 2.16` `P'_*(n) → ±∞` at `γd = 0`),
- Erratum 8 (`July26.tex:941`, `Ass B.4` / `AssODEUniLiteral` inverted tail exponent).
-/

public section

open Filter intervalIntegral MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2107_12094

section Erratum2_AssFOliLiteral

private lemma gaussian_shifted_eff_ratios (μM : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let f₀S := gaussianPDFReal 0 vS
    let f₀M := gaussianPDFReal μM vM
    let f := effDensity f₀M f₀S 1
    let g := condMean f₀M f₀S 1
    let μY := -μM
    let vY : ℝ≥0 := vS + vM
    let σY := Real.sqrt (vY : ℝ)
    let β := (vS : ℝ) / (vY : ℝ)
    (∀ y, f y = gaussianPDFReal μY vY y) ∧
      (∀ y, g y = β * μM + β * y) ∧
      (∀ y, deriv g y = β) ∧
      (∀ y, effSurvival f y = gaussianQ ((y - μY) / σY)) ∧
      (∀ y, effCDF f y = gaussianQ (-((y - μY) / σY))) ∧
      (∀ y, deriv (fun u ↦ effCDF f u / f u) y =
        1 - ((μY - y) / σY) * millsRatio ((μY - y) / σY)) ∧
      (∀ y, deriv (fun u ↦ effSurvival f u / f u) y =
        ((y - μY) / σY) * millsRatio ((y - μY) / σY) - 1) ∧
      (∀ y, deriv (fun u ↦ -(effSurvival f u / f u)) y =
        1 - ((y - μY) / σY) * millsRatio ((y - μY) / σY)) := by
  intro f₀S f₀M f g μY vY σY β
  have hvY_ne : vY ≠ 0 :=
    pos_iff_ne_zero.mp (add_pos (pos_iff_ne_zero.mpr hvS) (pos_iff_ne_zero.mpr hvM))
  have hσ_pos : 0 < σY := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY_ne))
  have hf_eq : ∀ y, f y = gaussianPDFReal μY vY y := fun y ↦ by
    have hv_eq : vS + ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ * vM = vY := by
      have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
      rw [h1]; exact congrArg (vS + ·) (one_mul vM)
    dsimp only [f, f₀M, f₀S]
    rw [effDensity_gaussian μM 0 hvM hvS 1 y, zero_sub, one_mul, hv_eq]
  have hg_eq : ∀ y, g y = β * μM + β * y := fun y ↦ by
    have hc := condMean_gaussian μM 0 hvM hvS 1 y
    simp only [one_pow, one_mul, mul_one, mul_zero, zero_add] at hc
    dsimp only [g, f₀M, f₀S, β, vY]
    rw [NNReal.coe_add]
    exact hc
  have hgd : ∀ y, deriv g y = β := fun y ↦ by
    rw [show g = fun u ↦ β * μM + β * u from funext hg_eq]
    have hd : HasDerivAt (fun u ↦ β * μM + β * u) β y := by
      simpa using ((hasDerivAt_id y).const_mul β).const_add (β * μM)
    exact hd.deriv
  have hsurv : ∀ y, effSurvival f y = gaussianQ ((y - μY) / σY) := fun y ↦ by
    rw [effSurvival_def, show f = gaussianPDFReal μY vY from funext hf_eq,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf μY hvY_ne y, gaussianQ_eq_cdf_neg]
    congr 2; dsimp [σY]; ring
  have hcdf : ∀ y, effCDF f y = gaussianQ (-((y - μY) / σY)) := fun y ↦ by
    have hf_lc := isLogConcavePDF_gaussianPDFReal μY hvY_ne
    have hsum : effCDF f y + effSurvival f y = 1 := by
      rw [effCDF_def, effSurvival_def, show f = gaussianPDFReal μY vY from funext hf_eq,
        ← Set.compl_Iic, integral_add_compl measurableSet_Iic hf_lc.integrable,
        hf_lc.integral_eq_one]
    rw [hsurv y] at hsum; rw [gaussianQ_neg]; linarith
  have hpdf_pos (y : ℝ) : f y = gaussianPDFReal 0 1 ((y - μY) / σY) / σY := by
    rw [hf_eq y, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μY vY y]
  have hpdf_neg (y : ℝ) : f y = gaussianPDFReal 0 1 (-((y - μY) / σY)) / σY := by
    rw [hpdf_pos y, TauCeti.Probability.gaussianPDFReal_zero_neg 1]
  have hrat_cdf : (fun u ↦ effCDF f u / f u) =
      fun u ↦ σY * millsRatio ((μY - u) / σY) := funext fun u ↦ by
    rw [hcdf u, hpdf_neg u, millsRatio_def, div_div_eq_mul_div,
      show -((u - μY) / σY) = (μY - u) / σY by ring]; ring
  have hrat_surv : (fun u ↦ effSurvival f u / f u) =
      fun u ↦ σY * millsRatio ((u - μY) / σY) := funext fun u ↦ by
    rw [hsurv u, hpdf_pos u, millsRatio_def, div_div_eq_mul_div]; ring
  have hd_cdf (y : ℝ) : deriv (fun u ↦ effCDF f u / f u) y =
      1 - ((μY - y) / σY) * millsRatio ((μY - y) / σY) := by
    rw [hrat_cdf]
    have hlin : HasDerivAt (fun u : ℝ ↦ (μY - u) / σY) (-σY⁻¹) y :=
      (((hasDerivAt_const y μY).sub (hasDerivAt_id y)).div_const σY).congr_deriv (by ring)
    have hmr := ((hasDerivAt_millsRatio ((μY - y) / σY)).comp y hlin).const_mul σY
    refine hmr.deriv.trans ?_; field_simp [hσ_pos.ne']; ring
  have hd_surv_at (y : ℝ) : HasDerivAt (fun u ↦ effSurvival f u / f u)
      (((y - μY) / σY) * millsRatio ((y - μY) / σY) - 1) y := by
    rw [hrat_surv]
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - μY) / σY) σY⁻¹ y :=
      (((hasDerivAt_id y).sub_const μY).div_const σY).congr_deriv (by ring)
    have hmr := ((hasDerivAt_millsRatio ((y - μY) / σY)).comp y hlin).const_mul σY
    refine hmr.congr_deriv ?_; field_simp [hσ_pos.ne']
  have hd_surv (y : ℝ) : deriv (fun u ↦ effSurvival f u / f u) y =
      ((y - μY) / σY) * millsRatio ((y - μY) / σY) - 1 :=
    (hd_surv_at y).deriv
  have hd_neg_surv (y : ℝ) : deriv (fun u ↦ -(effSurvival f u / f u)) y =
      1 - ((y - μY) / σY) * millsRatio ((y - μY) / σY) :=
    ((hd_surv_at y).neg.congr_deriv (by ring)).deriv
  exact ⟨hf_eq, hg_eq, hgd, hsurv, hcdf, hd_cdf, hd_surv, hd_neg_surv⟩

/-- **Erratum 2 (`July26.tex:431`, Assumption 2.18 / `AssFOliLiteral` missing minus sign)**:
For `S ~ N(0, 1)`, `M ~ N(-100, 9)`, `γc = 1`, `γd = 0`, `K = 2`, both `AssType` and `AssGOli` hold,
and the unique oligopoly ODE solution `pStar` satisfies `AssFOliLiteral 1 0 f g pStar` while
failing repaired `AssFOli 1 0 f g pStar` (`p0Plus < 100 = μY`, where
`(-F̄/f)'(100) - g'(100) = 9/10`). -/
theorem erratum_ass_f_oli_literal_counterexample :
    let fS := gaussianPDFReal 0 (1 : ℝ≥0)
    let fM := gaussianPDFReal (-100) (9 : ℝ≥0)
    let f := effDensity fM fS 1
    let g := condMean fM fS 1
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (pStar : ℝ → ℝ),
      AssType fM fS ε S M μ ∧ AssGOli g ∧
      IsOligopolyODESol 2 1 0 f g pStar ∧
      AssFOliLiteral 1 0 f g pStar ∧ ¬ AssFOli 1 0 f g pStar := by
  intro fS fM f g
  have hvM : (9 : ℝ≥0) ≠ 0 := by norm_num
  have hvS : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness (-100) 0 hvM hvS
  have hGOli : AssGOli g := assGOli_condMean_gaussian (-100) 0 hvM hvS one_ne_zero
  obtain ⟨hf_eq0, hg_eq0, hgd0, hsurv0, _, hd_cdf0, hd_surv0, hd_neg_surv0⟩ :=
    gaussian_shifted_eff_ratios (-100) hvM hvS
  have hvY_coe : (((1 : ℝ≥0) + (9 : ℝ≥0) : ℝ≥0) : ℝ) = 10 := by
    rw [NNReal.coe_add]; norm_num
  have hσ_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hσ_lt : Real.sqrt 10 < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hf_eq : ∀ y, f y = gaussianPDFReal 100 ((1 : ℝ≥0) + (9 : ℝ≥0)) y := fun y ↦ by
    have h := hf_eq0 y; rwa [neg_neg] at h
  have hg_eq : ∀ y, g y = (1 / 10 : ℝ) * (-100) + (1 / 10 : ℝ) * y := fun y ↦ by
    have h := hg_eq0 y; rwa [NNReal.coe_one, hvY_coe] at h
  have hgd : ∀ y, deriv g y = 1 / 10 := fun y ↦ by
    have h := hgd0 y; rwa [NNReal.coe_one, hvY_coe] at h
  have hsurv : ∀ y, effSurvival f y = gaussianQ ((y - 100) / Real.sqrt 10) := fun y ↦ by
    have h := hsurv0 y; rwa [neg_neg, hvY_coe] at h
  have hd_cdf : ∀ y, deriv (fun u ↦ effCDF f u / f u) y =
      1 - ((100 - y) / Real.sqrt 10) * millsRatio ((100 - y) / Real.sqrt 10) := fun y ↦ by
    have h := hd_cdf0 y; rwa [neg_neg, hvY_coe] at h
  have hd_surv : ∀ y, deriv (fun u ↦ effSurvival f u / f u) y =
      ((y - 100) / Real.sqrt 10) * millsRatio ((y - 100) / Real.sqrt 10) - 1 := fun y ↦ by
    have h := hd_surv0 y; rwa [neg_neg, hvY_coe] at h
  have hd_neg_surv : ∀ y, deriv (fun u ↦ -(effSurvival f u / f u)) y =
      1 - ((y - 100) / Real.sqrt 10) * millsRatio ((y - 100) / Real.sqrt 10) := fun y ↦ by
    have h := hd_neg_surv0 y; rwa [neg_neg, hvY_coe] at h
  have hz0_eq : Function.invFun (fun u : ℝ ↦ u - g u) 0 = -(100 / 9 : ℝ) := by
    have hinj : Function.Injective (fun u : ℝ ↦ u - g u) := fun u₁ u₂ h ↦ by
      dsimp only at h; rw [hg_eq u₁, hg_eq u₂] at h; linarith
    have heq := Function.invFun_eq (⟨-(100 / 9 : ℝ), by rw [hg_eq]; norm_num⟩ :
      ∃ u : ℝ, u - g u = 0)
    exact hinj (heq.trans (by dsimp only; rw [hg_eq]; norm_num))
  obtain ⟨pStar, hp_sol, _, _, hpP_bar, _, p0M, p0P, h0M, h0P,
    _, _, hp0M_le, _, _⟩ := thm_ODE_of_assType (K := 2) (γd := 0) le_rfl one_pos le_rfl hAss hGOli
  rw [hz0_eq] at hp0M_le
  have hp0M_eq : limUnder (𝓝[<] 0) pStar = p0M := h0M.limUnder_eq
  have hp0P_eq : limUnder (𝓝[>] 0) pStar = p0P := h0P.limUnder_eq
  have hLit : AssFOliLiteral 1 0 f g pStar := by
    rw [assFOliLiteral_def, hp0M_eq, zero_div]
    refine ⟨fun y hy ↦ ?_, fun y _ ↦ ?_⟩
    · rw [hd_cdf y, hgd y]
      have hy_le : y ≤ -(100 / 9 : ℝ) := hy.trans hp0M_le
      set t := (100 - y) / Real.sqrt 10
      have ht_gt : 27 < t := by
        dsimp [t]; rw [lt_div_iff₀ hσ_pos]; linarith [hσ_lt, hy_le]
      have hdiv := div_add_one_lt_millsRatio t
      have ht_mul : t ^ 2 / (t ^ 2 + 1) < t * millsRatio t := by
        have h := mul_lt_mul_of_pos_left hdiv (by linarith : 0 < t)
        rwa [← mul_div_assoc, ← sq] at h
      have hinv : 1 - t * millsRatio t < 1 / (t ^ 2 + 1) := by
        have hsq : (0 : ℝ) < t ^ 2 + 1 := by positivity
        have heq1 : 1 - t ^ 2 / (t ^ 2 + 1) = 1 / (t ^ 2 + 1) := by field_simp; ring
        linarith
      have h10 : 1 / (t ^ 2 + 1) < (1 / 10 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [ht_gt]
      linarith
    · rw [hd_surv y, hgd y]
      linarith [mul_millsRatio_lt_one ((y - 100) / Real.sqrt 10)]
  have hp0P_lt_100 : p0P < 100 := by
    by_contra! hge100
    obtain ⟨_, _, hB⟩ := assType_assGOli_satisfies_barrier_hypotheses (K := 2) (γd := 0)
      le_rfl one_pos le_rfl hAss hGOli
    have hvP_s := odeUpperPlus_props hB
    have hw_s := odeUpperMinus_props hB
    let vP := odeUpperPlus 2 1 0 f g
    let wP := odeLowerPlus 2 1 0 g
    have hwP_eq : ∀ n : ℝ, wP n = (2 / 9 : ℝ) * n - 100 / 9 := fun n ↦ by
      have hA := hw_s.2.2.2.1 n; rw [← hw_s.1] at hA
      change odeNumA 2 1 0 g n (wP n) = 0 at hA
      rw [odeNumA_apply, zero_mul, zero_sub, hg_eq] at hA
      simp only [Nat.cast_ofNat, mul_one] at hA
      linarith
    have hv0_lt : vP 0 < 250 := by
      have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
      change odeDenPlus 2 1 0 f g 0 (vP 0) = 0 at hB0
      rw [odeDenPlus_def, odeNumA_apply, mul_zero, add_zero, zero_mul, zero_sub] at hB0
      by_contra! hge250
      let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
      have hφP_sm : StrictMono φP := by
        have h1 : Monotone (fun u ↦ -(effSurvival f u / f u)) :=
          monotone_neg_effSurvival_div hAss one_pos
        intro a b hab
        have h2 := h1 hab.le
        have h3 : a - g a < b - g b := by rw [hg_eq a, hg_eq b]; linarith
        dsimp [φP]; linarith
      have hval250 : 0 < φP 250 := by
        dsimp [φP]
        have hrat : effSurvival f 250 / f 250 =
            Real.sqrt 10 * millsRatio ((250 - 100) / Real.sqrt 10) := by
          rw [hsurv 250, hf_eq 250,
            TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
            millsRatio_def, hvY_coe, div_div_eq_mul_div]; ring
        rw [hrat, hg_eq 250]
        have harg_pos : 0 < (250 - 100) / Real.sqrt 10 := by positivity
        have hmr := millsRatio_lt_inv harg_pos
        have hprod : Real.sqrt 10 * millsRatio ((250 - 100) / Real.sqrt 10) < 1 := by
          have h1 := mul_lt_mul_of_pos_left hmr hσ_pos
          have heq : Real.sqrt 10 * ((250 - 100) / Real.sqrt 10)⁻¹ = ((10 : ℝ) / 150) := by
            rw [inv_div, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
          linarith
        linarith
      have hv_0_eq : φP (vP 0) = 0 := by dsimp [φP]; linarith [hB0]
      linarith [hφP_sm.monotone hge250]
    have hv_gap_le (n : ℝ) (hn : 0 ≤ n) : vP n - wP n ≤ vP 0 - wP 0 := by
      have hvB := (hvP_s.2.2.1 n hn).2.2
      have hvB0 := (hvP_s.2.2.1 0 le_rfl).2.2
      change odeDenPlus 2 1 0 f g n (vP n) = 0 at hvB
      change odeDenPlus 2 1 0 f g 0 (vP 0) = 0 at hvB0
      rw [odeDenPlus_def, odeNumA_apply, zero_mul, zero_sub] at hvB hvB0
      rw [mul_zero, add_zero] at hvB0
      have hvB' : -(effSurvival f (vP n + 2 * n) / f (vP n + 2 * n)) -
          (-vP n + g (vP n + 2 * n)) = 0 := by
        simpa only [Nat.cast_ofNat, mul_one] using hvB
      have hw0 : wP 0 = -(100 / 9 : ℝ) := by simpa using hwP_eq 0
      have hv_mono : vP 0 ≤ vP n + 2 * n := by
        let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
        have hφP_sm : StrictMono φP := by
          have h1 : Monotone (fun u ↦ -(effSurvival f u / f u)) :=
            monotone_neg_effSurvival_div hAss one_pos
          intro a b hab
          have h2 := h1 hab.le
          have h3 : a - g a < b - g b := by rw [hg_eq a, hg_eq b]; linarith
          dsimp [φP]; linarith
        refine hφP_sm.le_iff_le.mp ?_
        dsimp [φP]
        have h1 : -(effSurvival f (vP 0) / f (vP 0)) + vP 0 - g (vP 0) = 0 := by linarith [hvB0]
        have h2 : -(effSurvival f (vP n + 2 * n) / f (vP n + 2 * n)) +
            (vP n + 2 * n) - g (vP n + 2 * n) = 2 * n := by linarith [hvB']
        linarith
      have hrat (u : ℝ) : effSurvival f u / f u =
          Real.sqrt 10 * millsRatio ((u - 100) / Real.sqrt 10) := by
        rw [hsurv u, hf_eq u, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
          millsRatio_def, hvY_coe, div_div_eq_mul_div]; ring
      have hanti : effSurvival f (vP n + 2 * n) / f (vP n + 2 * n) ≤
          effSurvival f (vP 0) / f (vP 0) := by
        rw [hrat, hrat]
        exact mul_le_mul_of_nonneg_left (antitone_millsRatio
          (div_le_div_of_nonneg_right (by linarith) hσ_pos.le)) hσ_pos.le
      rw [hg_eq] at hvB' hvB0
      have h1 : (9 / 10 : ℝ) * (vP n - wP n) = effSurvival f (vP n + 2 * n) / f (vP n + 2 * n) := by
        rw [hwP_eq n]; linarith [hvB']
      have h2 : (9 / 10 : ℝ) * (vP 0 - wP 0) = effSurvival f (vP 0) / f (vP 0) := by
        rw [hw0]; linarith [hvB0]
      linarith
    let c₀ : ℝ := (1 / 3 : ℝ) * vP 0 + (2 / 3 : ℝ) * (-(100 / 9 : ℝ))
    let φ : ℝ → ℝ := fun n ↦ c₀ + (2 / 9 : ℝ) * n
    have hc₀_lt : c₀ < 80 := by dsimp [c₀]; linarith
    have hp_gt : ∀ n > 0, 100 < pStar n := fun n hn ↦ by
      have hp_sm := (isOligopolyODESol_iff.mp hp_sol).1
      have h_half := hp_sm (by positivity : (n / 2) ≠ 0) hn.ne' (by linarith)
      have h_ge : p0P ≤ pStar (n / 2) := le_of_tendsto h0P
        (eventually_of_mem (Ioo_mem_nhdsGT (by linarith : 0 < n / 2)) fun t ht ↦
          (hp_sm ht.1.ne' (by linarith : (n / 2) ≠ 0) ht.2).le)
      exact (hge100.trans h_ge).trans_lt h_half
    have hderiv_ge : ∀ n > 0, φ n ≤ pStar n → (9 / 40 : ℝ) ≤ deriv pStar n := by
      intro n hn hφ_le
      have hB_eq : -odeDenPlus 2 1 0 f g n (pStar n) =
          (-(effSurvival f (vP n + 2 * n) / f (vP n + 2 * n)) + (vP n + 2 * n) -
            g (vP n + 2 * n)) -
          (-(effSurvival f (pStar n + 2 * n) / f (pStar n + 2 * n)) + (pStar n + 2 * n) -
            g (pStar n + 2 * n)) := by
        have hvB := (hvP_s.2.2.1 n hn.le).2.2
        change odeDenPlus 2 1 0 f g n (vP n) = 0 at hvB
        rw [odeDenPlus_def, odeNumA_apply] at hvB ⊢
        simp only [Nat.cast_ofNat, mul_one, zero_mul, zero_sub] at hvB ⊢
        linarith
      have hφ_psi : (1 / 3 : ℝ) * vP n + (2 / 3 : ℝ) * wP n ≤ φ n := by
        dsimp [φ, c₀]
        have hgap := hv_gap_le n hn.le
        rw [hwP_eq n, show wP 0 = -(100 / 9 : ℝ) by simpa using hwP_eq 0] at hgap
        rw [hwP_eq n]; linarith
      have h_le_vP : pStar n < vP n := (hpP_bar n hn).2
      have hmvt : ∃ ξ ∈ Ioo (pStar n + 2 * n) (vP n + 2 * n),
          deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) ξ =
            (-odeDenPlus 2 1 0 f g n (pStar n)) / (vP n - pStar n) := by
        have hlt_end : pStar n + 2 * n < vP n + 2 * n := by linarith
        have hg_cd := contDiff_condMean hAss one_pos
        have hcd_all : ContDiff ℝ 1 (fun u ↦ -(effSurvival f u / f u) + u - g u) := by
          have h1 : (fun u ↦ -(effSurvival f u / f u)) =
              fun u ↦ -(Real.sqrt 10 * millsRatio ((u - 100) / Real.sqrt 10)) :=
            funext fun u ↦ by
              rw [hsurv u, hf_eq u,
                TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
                millsRatio_def, hvY_coe, div_div_eq_mul_div]; ring
          exact ((h1 ▸ (contDiff_const.mul (contDiff_millsRatio.comp
            ((contDiff_id.sub contDiff_const).div_const _))).neg).add contDiff_id).sub hg_cd
        have hres := exists_deriv_eq_slope (fun u ↦ -(effSurvival f u / f u) + u - g u) hlt_end
          hcd_all.continuous.continuousOn fun x _ ↦
            (hcd_all.differentiable one_ne_zero x).differentiableWithinAt
        obtain ⟨ξ, hξ, hξ_eq⟩ := hres
        refine ⟨ξ, hξ, ?_⟩
        rw [hξ_eq, hB_eq, show (vP n + 2 * n) - (pStar n + 2 * n) = vP n - pStar n by ring]
      obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt
      have hξ_gt : 100 < ξ := by linarith [hp_gt n hn, hξ.1]
      have hd_ξ_le : deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) ξ ≤ 2 := by
        have h1 : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
            (1 - ((ξ - 100) / Real.sqrt 10) * millsRatio ((ξ - 100) / Real.sqrt 10)) ξ := by
          rw [← hd_neg_surv ξ]
          have hcd_ns : DifferentiableAt ℝ (fun u ↦ -(effSurvival f u / f u)) ξ := by
            have h2 : (fun u ↦ -(effSurvival f u / f u)) =
                fun u ↦ -(Real.sqrt 10 * millsRatio ((u - 100) / Real.sqrt 10)) :=
              funext fun u ↦ by
                rw [hsurv u, hf_eq u,
                  TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
                  millsRatio_def, hvY_coe, div_div_eq_mul_div]; ring
            exact h2 ▸ (contDiff_const.mul (contDiff_millsRatio.comp
              ((contDiff_id.sub contDiff_const).div_const _))).neg.differentiable one_ne_zero ξ
          exact hcd_ns.hasDerivAt
        have hg_dξ : HasDerivAt g (1 / 10 : ℝ) ξ := by
          rw [← hgd ξ]
          exact ((contDiff_condMean hAss one_pos).differentiable one_ne_zero ξ).hasDerivAt
        have htot := (h1.fun_add (hasDerivAt_id' ξ)).fun_sub hg_dξ
        rw [htot.deriv]
        have hmr_nn : 0 ≤ ((ξ - 100) / Real.sqrt 10) * millsRatio ((ξ - 100) / Real.sqrt 10) :=
          mul_nonneg (div_nonneg (by linarith) hσ_pos.le) (millsRatio_nonneg _)
        linarith
      have hB_le : -odeDenPlus 2 1 0 f g n (pStar n) ≤ 2 * (vP n - pStar n) := by
        rw [hξ_eq, div_le_iff₀ (by linarith)] at hd_ξ_le
        exact hd_ξ_le
      have hB_pos : 0 < -odeDenPlus 2 1 0 f g n (pStar n) := by
        obtain ⟨_, hAp, _⟩ := odeSol_apriori_estimates (K := 2) le_rfl one_pos
          (effDensity_pos hAss one_pos) (effCDF_pos hAss one_pos)
          (effSurvival_pos hAss one_pos) hp_sol
        linarith [(hAp n hn).1]
      have hA_eq : -odeNumA 2 1 0 g n (pStar n) = (9 / 10 : ℝ) * (pStar n - wP n) := by
        rw [odeNumA_apply, zero_mul, zero_sub, hg_eq, hwP_eq n]
        simp only [Nat.cast_ofNat, mul_one]; ring
      have hode := (isOligopolyODESol_iff.mp hp_sol).2.2.2 n hn |>.2
      rw [hode, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul, one_mul,
        show odeNumA 2 1 0 g n (pStar n) / odeDenPlus 2 1 0 f g n (pStar n) =
          (-odeNumA 2 1 0 g n (pStar n)) / (-odeDenPlus 2 1 0 f g n (pStar n)) by ring,
        hA_eq, le_div_iff₀ hB_pos]
      have hgap1 : (1 / 3 : ℝ) * (vP n - wP n) ≤ pStar n - wP n := by linarith
      have hgap2 : vP n - pStar n ≤ (2 / 3 : ℝ) * (vP n - wP n) := by linarith
      nlinarith
    have h0_near : ∃ n₀ ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ pStar n₀ - φ n₀ := by
      have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 (c₀ + (2 / 9 : ℝ) * 0)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt.tendsto
      rw [mul_zero, add_zero] at hφ_lim
      have hlim : Tendsto (fun n ↦ pStar n - φ n) (𝓝[>] 0) (𝓝 (p0P - c₀)) := h0P.sub hφ_lim
      obtain ⟨n₀, hn₀_ge, hn₀_Ioo⟩ :=
        ((hlim.eventually (Ici_mem_nhds (by linarith [hc₀_lt, hge100] : 1 < p0P - c₀))).and
          (Ioo_mem_nhdsGT one_pos)).exists
      exact ⟨n₀, hn₀_Ioo, hn₀_ge⟩
    obtain ⟨n₀, ⟨hn₀_pos, _⟩, hn₀_ge⟩ := h0_near
    have hp_cd : ContDiffOn ℝ 1 pStar ({0}ᶜ) := (isOligopolyODESol_iff.mp hp_sol).2.1
    have hsub_pos (a b : ℝ) (ha : 0 < a) : Set.Icc a b ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦
      (ha.trans_le hx.1).ne'
    have hψ_diff (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun u ↦ pStar u - φ u) (deriv pStar t - 2 / 9) t := by
      have hpd := ((hp_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds ht.ne')).hasDerivAt
      have hφd : HasDerivAt φ (2 / 9 : ℝ) t :=
        ((hasDerivAt_id' t).const_mul (2 / 9 : ℝ)).const_add c₀ |>.congr_deriv (by ring)
      exact hpd.fun_sub hφd
    have hfwd : ∀ n ≥ n₀, φ n ≤ pStar n := by
      intro n hn
      by_contra! hlt
      let ψ : ℝ → ℝ := fun t ↦ pStar t - φ t
      let S₀ : Set ℝ := {t ∈ Icc n₀ n | ψ t ≤ 0}
      have hS₀_ne : S₀.Nonempty := ⟨n, ⟨hn, le_rfl⟩, by linarith⟩
      have hS₀_bdd : BddBelow S₀ := ⟨n₀, fun _ h ↦ h.1.1⟩
      have hψ_cont : ContinuousOn ψ (Icc n₀ n) :=
        (hp_cd.continuousOn.mono (hsub_pos n₀ n hn₀_pos)).sub
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      have hS₀_cl : IsClosed S₀ := by
        rw [show S₀ = Icc n₀ n ∩ ψ ⁻¹' Iic 0 from rfl]
        exact hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let t₁ := sInf S₀
      have ht₁_mem : t₁ ∈ S₀ := hS₀_cl.csInf_mem hS₀_ne hS₀_bdd
      have ht₁_gt : n₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
        have hmem := ht₁_mem.2; rw [← heq] at hmem; linarith
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope ψ ht₁_gt
        (hψ_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
        fun x hx ↦ (hψ_diff x (hn₀_pos.trans hx.1)).differentiableAt.differentiableWithinAt
      have hξ_pos : 0 < ψ ξ := by
        by_contra! hle
        exact absurd (csInf_le hS₀_bdd ⟨⟨hξ.1.le, hξ.2.le.trans ht₁_mem.1.2⟩, hle⟩) hξ.2.not_ge
      have hderiv_ξ := hderiv_ge ξ (hn₀_pos.trans hξ.1) (by dsimp [ψ] at hξ_pos; linarith)
      have hd_pos : 0 < deriv ψ ξ := by
        rw [(hψ_diff ξ (hn₀_pos.trans hξ.1)).deriv]; linarith
      rw [hξ_eq, lt_div_iff₀ (sub_pos.mpr ht₁_gt)] at hd_pos
      linarith [ht₁_mem.2]
    let n₁ : ℝ := n₀ + 360 * 200
    have hψ_cont1 : ContinuousOn (fun t ↦ pStar t - φ t) (Icc n₀ n₁) :=
      (hp_cd.continuousOn.mono (hsub_pos n₀ n₁ hn₀_pos)).sub
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (fun t ↦ pStar t - φ t)
      (by dsimp [n₁]; linarith : n₀ < n₁) hψ_cont1
      fun x hx ↦ (hψ_diff x (hn₀_pos.trans hx.1)).differentiableAt.differentiableWithinAt
    have hd_ge : (1 / 360 : ℝ) ≤ deriv (fun t ↦ pStar t - φ t) ξ := by
      rw [(hψ_diff ξ (hn₀_pos.trans hξ.1)).deriv]
      linarith [hderiv_ge ξ (hn₀_pos.trans hξ.1) (hfwd ξ hξ.1.le)]
    have hn₁_lb : φ n₁ + 201 ≤ pStar n₁ := by
      rw [hξ_eq, le_div_iff₀ (by dsimp [n₁]; linarith)] at hd_ge
      have hdiff : n₁ - n₀ = 360 * 200 := by dsimp [n₁]; ring
      rw [hdiff] at hd_ge; linarith
    have hn₁_ub : pStar n₁ < vP n₁ := (hpP_bar n₁ (by dsimp [n₁]; linarith)).2
    have hvP_ub : vP n₁ ≤ φ n₁ + (2 / 3 : ℝ) * (vP 0 + 100 / 9) := by
      have hgap := hv_gap_le n₁ (by dsimp [n₁]; linarith)
      rw [hwP_eq n₁, show wP 0 = -(100 / 9 : ℝ) by simpa using hwP_eq 0] at hgap
      dsimp [φ, c₀]; linarith
    linarith
  have hF_not : ¬ AssFOli 1 0 f g pStar := fun hF ↦ by
    rw [assFOli_def, hp0P_eq, zero_div] at hF
    have h100 := hF.2 100 hp0P_lt_100.le
    rw [hd_neg_surv 100, hgd 100] at h100
    simp only [sub_self, zero_div, zero_mul, sub_zero] at h100
    norm_num at h100
  exact ⟨ε, S, M, μ, pStar, hAss, hGOli, hp_sol, hLit, hF_not⟩

end Erratum2_AssFOliLiteral

section Erratum5_Rem220

private lemma rem220_numeric_ineqs :
    let t : ℝ := (1 / 5 : ℝ) / Real.sqrt (3 / 100 : ℝ)
    1 / 2 + (1 / 2) * millsRatio t * ((1 : ℝ) * |(1 / 5 : ℝ)| /
      Real.sqrt ((1 / 50 : ℝ) + (1 : ℝ) ^ 2)) ≤ (2 / 3 : ℝ) ∧
    ¬ (1 / 2 + (1 / 2) * millsRatio t * ((1 : ℝ) * |(1 / 5 : ℝ)| /
      Real.sqrt (3 / 100 : ℝ)) ≤ (2 / 3 : ℝ)) := by
  intro t
  have hσ_pos : 0 < Real.sqrt (3 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ht_pos : 0 < t := by positivity
  have ht_sq : t ^ 2 = 4 / 3 := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · have ht_gt1 : 1 < t := by
      rw [← Real.sqrt_sq ht_pos.le, ht_sq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hmr_lt1 : millsRatio t < 1 :=
      (millsRatio_lt_inv ht_pos).trans (inv_lt_one_of_one_lt₀ ht_gt1)
    have hden_gt1 : 1 < Real.sqrt ((1 / 50 : ℝ) + (1 : ℝ) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hq_lt : (1 : ℝ) * |(1 / 5 : ℝ)| / Real.sqrt ((1 / 50 : ℝ) + (1 : ℝ) ^ 2) < 1 / 5 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), one_mul]
      exact div_lt_self (by norm_num) hden_gt1
    have hmr_nn : 0 ≤ millsRatio t := millsRatio_nonneg t
    have hq_nn : 0 ≤ (1 : ℝ) * |(1 / 5 : ℝ)| / Real.sqrt ((1 / 50 : ℝ) + (1 : ℝ) ^ 2) := by
      positivity
    nlinarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), one_mul]
    change ¬ (1 / 2 + (1 / 2) * millsRatio t * t ≤ 2 / 3)
    have hbirn := birnbaum_lt_millsRatio t
    have hsq4 : Real.sqrt (t ^ 2 + 4) = 2 * t := by
      rw [show t ^ 2 + 4 = (2 * t) ^ 2 by nlinarith [ht_sq], Real.sqrt_sq (by positivity)]
    rw [hsq4] at hbirn
    have hmr_gt : t / 2 < millsRatio t := by linarith
    have hprod : t ^ 2 / 4 < (1 / 2) * millsRatio t * t := by nlinarith [ht_pos]
    linarith [ht_sq]

private lemma rem220_not_assFOli {f g pStar : ℝ → ℝ}
    (hmono_cdf : Monotone (fun u ↦ effCDF f u / f u))
    (hsum_cdf : ∀ y, effCDF f y + effSurvival f y = 1)
    (hyM_root :
      let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
      effCDF f yM / f yM + yM - g yM = 0)
    (hf_pdf : ∀ y,
      f y = gaussianPDFReal 0 1 ((y + 1 / 5) / Real.sqrt (3 / 100 : ℝ)) /
        Real.sqrt (3 / 100 : ℝ))
    (hg_eq : ∀ y, g y = (2 / 3 : ℝ) * (1 / 5) + (2 / 3 : ℝ) * y)
    (hgd : ∀ y, deriv g y = 2 / 3)
    (hsurv : ∀ y, effSurvival f y = gaussianQ ((y + 1 / 5) / Real.sqrt (3 / 100 : ℝ)))
    (hd_cdf : ∀ y, deriv (fun u ↦ effCDF f u / f u) y =
      1 - ((-(1 / 5 : ℝ) - y) / Real.sqrt (3 / 100 : ℝ)) *
        millsRatio ((-(1 / 5 : ℝ) - y) / Real.sqrt (3 / 100 : ℝ)))
    {p0M : ℝ} (h0M : Tendsto pStar (𝓝[<] 0) (𝓝 p0M))
    (hpM_gt : sInf {u : ℝ | effCDF f u / f u + u - g u = 0} < p0M) :
    ¬ AssFOli 1 0 f g pStar := by
  intro hF
  have hp0M_eq : limUnder (𝓝[<] 0) pStar = p0M := h0M.limUnder_eq
  rw [assFOli_def, hp0M_eq, zero_div] at hF
  have hσ_pos : 0 < Real.sqrt (3 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsm_φM : StrictMono (fun u : ℝ ↦ effCDF f u / f u + u - g u) := by
    intro a b hab
    have h2 := hmono_cdf hab.le
    have h3 : a - g a < b - g b := by rw [hg_eq a, hg_eq b]; linarith
    linarith
  set y₀ : ℝ := -(24 / 100 : ℝ)
  set u₀ : ℝ := (-(1 / 5 : ℝ) - y₀) / Real.sqrt (3 / 100 : ℝ)
  have hu₀_eq : u₀ = (4 / 3 : ℝ) * Real.sqrt (3 / 100 : ℝ) := by
    dsimp [u₀, y₀]
    rw [div_eq_iff hσ_pos.ne', mul_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hrat_y₀ : effCDF f y₀ / f y₀ = Real.sqrt (3 / 100 : ℝ) * millsRatio u₀ := by
    have hu_neg : (y₀ + 1 / 5) / Real.sqrt (3 / 100 : ℝ) = -u₀ := by dsimp [u₀, y₀]; ring
    have hcdf_eq : effCDF f y₀ = gaussianQ u₀ := by
      have hsum := hsum_cdf y₀
      rw [hsurv y₀, hu_neg, gaussianQ_neg] at hsum
      linarith
    have hpdf_eq : f y₀ = gaussianPDFReal 0 1 u₀ / Real.sqrt (3 / 100 : ℝ) := by
      rw [hf_pdf y₀, hu_neg, TauCeti.Probability.gaussianPDFReal_zero_neg 1]
    rw [hcdf_eq, hpdf_eq, millsRatio_def, div_div_eq_mul_div]; ring
  have hφM_y₀ : effCDF f y₀ / f y₀ + y₀ - g y₀ < 0 := by
    have hmit := millsRatio_le_mitrinovic (by rw [hu₀_eq]; positivity : 0 ≤ u₀)
    have hpi : (5 / 2 : ℝ) < 8 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]
    have hrad : (26 / 3 : ℝ) * Real.sqrt (3 / 100 : ℝ) <
        Real.sqrt (u₀ ^ 2 + 8 / Real.pi) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (26 / 3 : ℝ) * Real.sqrt (3 / 100 : ℝ))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), hu₀_eq, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hden_gt : 10 * Real.sqrt (3 / 100 : ℝ) < u₀ + Real.sqrt (u₀ ^ 2 + 8 / Real.pi) := by
      linarith [hu₀_eq]
    have hmr_lt : Real.sqrt (3 / 100 : ℝ) * millsRatio u₀ < 1 / 5 := by
      have h1 : millsRatio u₀ < 2 / (10 * Real.sqrt (3 / 100 : ℝ)) :=
        hmit.trans_lt (div_lt_div_of_pos_left two_pos (by positivity) hden_gt)
      have h2 := mul_lt_mul_of_pos_left h1 hσ_pos
      rwa [← mul_div_assoc, mul_comm (Real.sqrt (3 / 100 : ℝ)) 2,
        mul_div_mul_right _ _ hσ_pos.ne', show (2 : ℝ) / 10 = 1 / 5 by norm_num] at h2
    rw [hrat_y₀, hg_eq y₀]; dsimp [y₀] at hmr_lt ⊢; linarith
  have hy₀_lt_yM : y₀ < sInf {u : ℝ | effCDF f u / f u + u - g u = 0} :=
    hsm_φM.lt_iff_lt.mp (by dsimp only at hyM_root; rw [hyM_root]; exact hφM_y₀)
  have hy₀_lt_p0M : y₀ < p0M := hy₀_lt_yM.trans hpM_gt
  set y₁ : ℝ := min p0M (-(1 / 5 : ℝ))
  have hy₁_le : y₁ ≤ p0M := min_le_left _ _
  have hy₁_gt : y₀ < y₁ := lt_min hy₀_lt_p0M (by dsimp [y₀]; norm_num)
  have hy₁_ub : y₁ ≤ -(1 / 5 : ℝ) := min_le_right _ _
  set x₁ : ℝ := (-(1 / 5 : ℝ) - y₁) / Real.sqrt (3 / 100 : ℝ)
  have hx₁_nn : 0 ≤ x₁ := div_nonneg (sub_nonneg.mpr hy₁_ub) hσ_pos.le
  have hx₁_lt : x₁ < u₀ := div_lt_div_of_pos_right (sub_lt_sub_left hy₁_gt _) hσ_pos
  have hmr_bnd : x₁ * millsRatio x₁ < 1 / 3 := by
    have h1 : millsRatio x₁ ≤ Real.sqrt (Real.pi / 2) := by
      simpa [millsRatio_zero] using antitone_millsRatio hx₁_nn
    have hu₀_nn : 0 ≤ u₀ := by rw [hu₀_eq]; positivity
    have h2 : u₀ * Real.sqrt (Real.pi / 2) < 1 / 3 := by
      have hsq : (u₀ * Real.sqrt (Real.pi / 2)) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hu₀_eq, mul_pow, Real.sq_sqrt (by norm_num)]
        linarith [Real.pi_lt_d2]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    calc x₁ * millsRatio x₁
        ≤ u₀ * millsRatio x₁ := mul_le_mul_of_nonneg_right hx₁_lt.le (millsRatio_nonneg x₁)
      _ ≤ u₀ * Real.sqrt (Real.pi / 2) := mul_le_mul_of_nonneg_left h1 hu₀_nn
      _ < 1 / 3 := h2
  have hF_y₁ := hF.1 y₁ hy₁_le
  rw [hd_cdf y₁, hgd y₁] at hF_y₁
  have hdiff : 1 - x₁ * millsRatio x₁ - 2 / 3 = 1 / 3 - x₁ * millsRatio x₁ := by ring
  change 1 - x₁ * millsRatio x₁ - 2 / 3 ≤ 0 at hF_y₁
  rw [hdiff] at hF_y₁
  exact hmr_bnd.not_ge (sub_nonpos.mp hF_y₁)

/-- **Erratum 5 (`July26.tex:452`, Remark 2.20 missing `σ_M^2`)**:
For `S ~ N(0, 1/50)`, `M ~ N(1/5, 1/100)`, `γc = 1`, `γd = 0`, we have `β = 2/3 > 1/2` and
`γc^2 μM^2 / (vS + γc^2 vM) = 4/3 < π/2`; the literal inequality using `√(vS + γc^2)` holds
(`< 3/5 ≤ 2/3`), whereas the repaired inequality using `σY = √(vS + γc^2 vM)` fails (`> 5/6 > 2/3`)
and for `K = 2` the unique ODE solution `pStar` fails `AssFOli 1 0 f g pStar`. -/
theorem erratum_rem_normaoli_counterexample :
    let vS : ℝ≥0 := 1 / 50
    let vM : ℝ≥0 := 1 / 100
    let γc : ℝ := 1
    let μM : ℝ := 1 / 5
    let fS := gaussianPDFReal 0 vS
    let fM := gaussianPDFReal μM vM
    let f := effDensity fM fS γc
    let g := condMean fM fS γc
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    let zOli :=
      -((1 - β) / (2 * β - 1)) * (γc * |μM| / Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ)))
    1 / 2 < β ∧ γc ^ 2 * μM ^ 2 / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < Real.pi / 2 ∧
      1 / 2 + (1 / 2) * (cdf (gaussianReal 0 1) zOli / gaussianPDFReal 0 1 zOli) *
        (γc * |μM| / Real.sqrt ((vS : ℝ) + γc ^ 2)) ≤ β ∧
      ¬ (1 / 2 + (1 / 2) * (cdf (gaussianReal 0 1) zOli / gaussianPDFReal 0 1 zOli) *
        (γc * |μM| / Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))) ≤ β) ∧
      ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (pStar : ℝ → ℝ),
        AssType fM fS ε S M μ ∧ AssGOli g ∧ IsOligopolyODESol 2 1 0 f g pStar ∧
          ¬ AssFOli 1 0 f g pStar := by
  intro vS vM γc μM fS fM f g β zOli
  have hvS : vS ≠ 0 := by norm_num [vS]
  have hvM : vM ≠ 0 := by norm_num [vM]
  have hvS_coe : (vS : ℝ) = 1 / 50 := by dsimp [vS]
  have hvM_coe : (vM : ℝ) = 1 / 100 := by dsimp [vM]
  have hvY_eq : (vS : ℝ) + γc ^ 2 * (vM : ℝ) = 3 / 100 := by
    rw [hvS_coe, hvM_coe]; dsimp [γc]; norm_num
  have hβ_eq : β = 2 / 3 := by dsimp [β]; rw [hvY_eq, hvS_coe]; norm_num
  set t : ℝ := (1 / 5 : ℝ) / Real.sqrt (3 / 100 : ℝ)
  have hz_eq : zOli = -t := by
    dsimp [zOli, t]; rw [hβ_eq, hvY_eq]; dsimp [γc, μM]; norm_num
  have hrat_eq : cdf (gaussianReal 0 1) zOli / gaussianPDFReal 0 1 zOli = millsRatio t := by
    rw [hz_eq, ← gaussianQ_eq_cdf_neg t, TauCeti.Probability.gaussianPDFReal_zero_neg 1 t,
      millsRatio_def]
  obtain ⟨hlit_num, hrep_num⟩ := rem220_numeric_ineqs
  have hlit_le : 1 / 2 + (1 / 2) * (cdf (gaussianReal 0 1) zOli / gaussianPDFReal 0 1 zOli) *
      (γc * |μM| / Real.sqrt ((vS : ℝ) + γc ^ 2)) ≤ β := by
    rw [hrat_eq, hβ_eq, hvS_coe]; dsimp [γc, μM]; exact hlit_num
  have hrep_gt : ¬ (1 / 2 + (1 / 2) * (cdf (gaussianReal 0 1) zOli / gaussianPDFReal 0 1 zOli) *
      (γc * |μM| / Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))) ≤ β) := by
    rw [hrat_eq, hvY_eq, hβ_eq]; dsimp [γc, μM]; exact hrep_num
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness μM 0 hvM hvS
  have hGOli : AssGOli g := assGOli_condMean_gaussian μM 0 hvM hvS one_ne_zero
  obtain ⟨hf_eq0, hg_eq0, hgd0, hsurv0, _, hd_cdf0, _, _⟩ :=
    gaussian_shifted_eff_ratios μM hvM hvS
  have hvY_coe : (((vS + vM : ℝ≥0) : ℝ)) = 3 / 100 := by
    change (vS : ℝ) + (vM : ℝ) = 3 / 100; rw [hvS_coe, hvM_coe]; norm_num
  have hβ_rat : (vS : ℝ) / ((vS + vM : ℝ≥0) : ℝ) = 2 / 3 := by
    rw [hvS_coe, hvY_coe]; norm_num
  have hf_pdf : ∀ y,
      f y = gaussianPDFReal 0 1 ((y + 1 / 5) / Real.sqrt (3 / 100 : ℝ)) /
        Real.sqrt (3 / 100 : ℝ) := fun y ↦ by
    have h := hf_eq0 y
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hvY_coe] at h
    change f y = _ at h
    rw [h]; congr 2; dsimp [μM]; ring
  have hg_eq : ∀ y, g y = (2 / 3 : ℝ) * (1 / 5) + (2 / 3 : ℝ) * y := fun y ↦ by
    have h := hg_eq0 y; rw [hβ_rat] at h; exact h
  have hgd : ∀ y, deriv g y = 2 / 3 := fun y ↦ by
    have h := hgd0 y; rwa [hβ_rat] at h
  have hsurv : ∀ y, effSurvival f y = gaussianQ ((y + 1 / 5) / Real.sqrt (3 / 100 : ℝ)) :=
    fun y ↦ by
      have h := hsurv0 y; rw [hvY_coe] at h; change effSurvival f y = _ at h
      rw [h]; congr 2; dsimp [μM]; ring
  have hd_cdf : ∀ y, deriv (fun u ↦ effCDF f u / f u) y =
      1 - ((-(1 / 5 : ℝ) - y) / Real.sqrt (3 / 100 : ℝ)) *
        millsRatio ((-(1 / 5 : ℝ) - y) / Real.sqrt (3 / 100 : ℝ)) := fun y ↦ by
    have h := hd_cdf0 y; rw [hvY_coe] at h; exact h
  obtain ⟨pStar, hp_sol, _, _, _, _, p0M, _, h0M, _, _, hpM_gt, _, _, _⟩ :=
    thm_ODE_of_assType (K := 2) (γd := 0) le_rfl one_pos le_rfl hAss hGOli
  obtain ⟨_, _, hB⟩ := assType_assGOli_satisfies_barrier_hypotheses (K := 2) (γd := 0)
    le_rfl one_pos le_rfl hAss hGOli
  have hv_s := odeLowerMinus_props hB
  have hv0_B := (hv_s.2.2.1 0 le_rfl).2.2
  rw [odeDenMinus_def, odeNumA_apply, mul_zero, add_zero, zero_mul, zero_sub, hv_s.1] at hv0_B
  have hyM_root :
      let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
      effCDF f yM / f yM + yM - g yM = 0 := by
    dsimp only
    set yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    change effCDF f yM / f yM - (-yM + g yM) = 0 at hv0_B
    linarith [hv0_B]
  have hF_not : ¬ AssFOli 1 0 f g pStar :=
    rem220_not_assFOli (monotone_effCDF_div hAss one_pos)
      (effCDF_add_effSurvival_eq_one hAss one_pos) hyM_root hf_pdf hg_eq hgd hsurv hd_cdf
      h0M hpM_gt
  refine ⟨by rw [hβ_eq]; norm_num, ?_, hlit_le, hrep_gt,
    ε, S, M, μ, pStar, hAss, hGOli, hp_sol, hF_not⟩
  rw [hvY_eq]; dsimp [γc, μM]; linarith [Real.pi_gt_three]

end Erratum5_Rem220

section Erratum6_LemmaC2

/-- **Erratum 6 (`July26.tex:1367-1373`, Lemma C.2 sign reversal and unbounded `g` under
`|G| ≤ H`)**:
1. For `f₁(x) = exp (-x)`, `g₁(x) = 1`, `H₁(x) = x`, all Lemma C.2 hypotheses hold on `[0, ∞)`,
   yet `∫_0^∞ G₁ f₁ = +1 ≠ -1 = -∫_0^∞ g₁ F̄₁`.
2. For `f₂(x) = 2 (x + 1)^(-3)` on `[0, ∞)`, `g₂(x) = x^2 sin (x^4)`, `H₂(x) = 2`, all Lemma C.2
   hypotheses hold (`|G₂(x)| ≤ 2` and `∫_0^∞ H₂ f₂ < ∞`), yet `g₂ F̄₂` fails to be Lebesgue
   integrable on `[0, ∞)`. -/
theorem erratum_lem_c2_counterexample :
    (let f₁ : ℝ → ℝ := fun x ↦ Real.exp (-x)
     let g₁ : ℝ → ℝ := fun _ ↦ 1
     let H₁ : ℝ → ℝ := fun x ↦ x
     (∀ x ≥ 0, 0 ≤ f₁ x) ∧ IntegrableOn f₁ (Set.Ici 0) ∧
       LocallyIntegrableOn g₁ (Set.Ici 0) ∧ MonotoneOn H₁ (Set.Ici 0) ∧
       (∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g₁ t| ≤ H₁ x) ∧
       IntegrableOn (fun x ↦ H₁ x * f₁ x) (Set.Ici 0) ∧
       IntegrableOn (fun x ↦ g₁ x * effSurvival f₁ x) (Set.Ici 0) ∧
       (∫ x in Set.Ici 0, (∫ t in (0 : ℝ)..x, g₁ t) * f₁ x) = 1 ∧
       (∫ x in Set.Ici 0, g₁ x * effSurvival f₁ x) = 1 ∧
       (∫ x in Set.Ici 0, (∫ t in (0 : ℝ)..x, g₁ t) * f₁ x) ≠
         -(∫ x in Set.Ici 0, g₁ x * effSurvival f₁ x)) ∧
    (let f₂ : ℝ → ℝ := fun x ↦ if 0 ≤ x then 2 * (x + 1) ^ (-3 : ℝ) else 0
     let g₂ : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sin (x ^ 4)
     let H₂ : ℝ → ℝ := fun _ ↦ 2
     (∀ x ≥ 0, 0 ≤ f₂ x) ∧ IntegrableOn f₂ (Set.Ici 0) ∧
       LocallyIntegrableOn g₂ (Set.Ici 0) ∧ MonotoneOn H₂ (Set.Ici 0) ∧
       (∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g₂ t| ≤ H₂ x) ∧
       IntegrableOn (fun x ↦ H₂ x * f₂ x) (Set.Ici 0) ∧
       ¬ IntegrableOn (fun x ↦ g₂ x * effSurvival f₂ x) (Set.Ici 0)) := by
  refine ⟨?_, ?_⟩
  · intro f₁ g₁ H₁
    have hf₁_int : IntegrableOn f₁ (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa [f₁] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
    have hH₁f_int : IntegrableOn (fun x ↦ H₁ x * f₁ x) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa [H₁, f₁] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_pos
    have hsurv : ∀ x ≥ 0, effSurvival f₁ x = Real.exp (-x) := fun x _ ↦ by
      rw [effSurvival_def]
      have hd : ∀ t ∈ Ici x, HasDerivAt (fun u ↦ -Real.exp (-u)) (f₁ t) t := fun t _ ↦
        ((hasDerivAt_id' t).neg.exp.neg).congr_deriv (by dsimp [f₁]; ring)
      have hlim : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_zero] using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ ↦ (Real.exp_pos _).le) hlim
      simpa [f₁] using hint
    have hI_Gf : (∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g₁ t) * f₁ x) = 1 := by
      have heq : EqOn (fun x ↦ (∫ t in (0 : ℝ)..x, g₁ t) * f₁ x)
          (fun x ↦ x ^ 1 * Real.exp (-(1 * x))) (Ici 0) := fun x _ ↦ by
        simp [g₁, f₁, pow_one]
      rw [setIntegral_congr_fun measurableSet_Ici heq, integral_Ici_eq_integral_Ioi,
        TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos]
      norm_num
    have hI_gFb : (∫ x in Ici 0, g₁ x * effSurvival f₁ x) = 1 := by
      have heq : EqOn (fun x ↦ g₁ x * effSurvival f₁ x) (fun x ↦ x ^ 0 * Real.exp (-(1 * x)))
          (Ici 0) := fun x hx ↦ by
        dsimp only; rw [hsurv x hx]; simp [g₁]
      rw [setIntegral_congr_fun measurableSet_Ici heq, integral_Ici_eq_integral_Ioi,
        TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos]
      norm_num
    refine ⟨fun x _ ↦ (Real.exp_pos _).le, hf₁_int,
      continuousOn_const.locallyIntegrableOn measurableSet_Ici,
      fun _ _ _ _ h ↦ h, fun x hx ↦ ?_, hH₁f_int, ?_, hI_Gf, hI_gFb, ?_⟩
    · simp only [g₁, H₁, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        abs_of_nonneg hx, le_rfl]
    · exact hf₁_int.congr_fun (fun x hx ↦ by simp [g₁, f₁, hsurv x hx]) measurableSet_Ici
    · rw [hI_Gf, hI_gFb]; norm_num
  · intro f₂ g₂ H₂
    have hf₂_nn : ∀ x ≥ 0, 0 ≤ f₂ x := fun x hx ↦ by
      simp only [f₂, hx, ↓reduceIte]; positivity
    have hd_G : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun u : ℝ ↦ -((u + 1) ^ (-2 : ℝ))) (2 * (t + 1) ^ (-3 : ℝ)) t := fun t ht ↦ by
      have ht1 : t + 1 ≠ 0 := by linarith
      have hd : HasDerivAt (fun u : ℝ ↦ -((u + 1) ^ (-2 : ℝ)))
          (-(1 * (-2 : ℝ) * (t + 1) ^ ((-2 : ℝ) - 1))) t :=
        (((hasDerivAt_id' t).add_const (1 : ℝ)).rpow_const (p := (-2 : ℝ)) (Or.inl ht1)).fun_neg
      refine hd.congr_deriv ?_
      rw [show (-2 : ℝ) - 1 = -3 by norm_num]; ring
    have hlim_G : Tendsto (fun u : ℝ ↦ -((u + 1) ^ (-2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (u + 1) ^ (-2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          (tendsto_id.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, neg_zero] using h1.neg
    have hf₂_int : IntegrableOn f₂ (Ici 0) := by
      have hi : IntegrableOn (fun t : ℝ ↦ 2 * (t + 1) ^ (-3 : ℝ)) (Ioi (0 : ℝ)) :=
        integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun t ht ↦ hd_G t ht)
          (fun t ht ↦ mul_nonneg two_pos.le
            (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)) hlim_G
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact hi.congr_fun (fun t ht ↦ by dsimp [f₂]; simp [(mem_Ioi.mp ht).le]) measurableSet_Ioi
    have hsurv₂ : ∀ x ≥ 0, effSurvival f₂ x = (x + 1) ^ (-2 : ℝ) := fun x hx ↦ by
      rw [effSurvival_def]
      have heq : EqOn f₂ (fun t ↦ 2 * (t + 1) ^ (-3 : ℝ)) (Ioi x) := fun t ht ↦ by
        dsimp [f₂]; simp [hx.trans (mem_Ioi.mp ht).le]
      have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x)
        (fun t ht ↦ hd_G t (hx.trans ht))
        (fun t ht ↦ mul_nonneg two_pos.le
          (Real.rpow_nonneg (by linarith [hx.trans (mem_Ioi.mp ht).le]) _))
        hlim_G
      rw [setIntegral_congr_fun measurableSet_Ioi heq, hint]; ring
    have hg₂_cont : Continuous g₂ :=
      (continuous_pow 2).mul (Real.continuous_sin.comp (continuous_pow 4))
    have hG₂_bd : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g₂ t| ≤ H₂ x := fun x hx ↦ by
      have hbd_01 : ∀ y ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..y, g₂ t| ≤ 1 := fun y hy ↦ by
        have h1 : ‖∫ t in (0 : ℝ)..y, g₂ t‖ ≤ 1 * |y - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [uIoc_of_le hy.1] at ht
            have ht_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hy.2]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
            exact (mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)).trans ht_le
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1, one_mul] at h1
        exact h1.trans hy.2
      rcases le_or_gt x 1 with hx1 | hx1
      · exact (hbd_01 x ⟨hx, hx1⟩).trans (by dsimp [H₂]; norm_num)
      · have hsplit : (∫ t in (0 : ℝ)..x, g₂ t) =
            (∫ t in (0 : ℝ)..1, g₂ t) + ∫ t in (1 : ℝ)..x, g₂ t :=
          (integral_add_adjacent_intervals (hg₂_cont.intervalIntegrable 0 1)
            (hg₂_cont.intervalIntegrable 1 x)).symm
        let u : ℝ → ℝ := fun t ↦ (4 * t)⁻¹
        let u' : ℝ → ℝ := fun t ↦ -(4 * t ^ 2)⁻¹
        let v : ℝ → ℝ := fun t ↦ -Real.cos (t ^ 4)
        let v' : ℝ → ℝ := fun t ↦ 4 * t ^ 3 * Real.sin (t ^ 4)
        have hIcc_pos : ∀ t ∈ uIcc 1 x, 0 < t := fun t ht ↦ by
          rw [uIcc_of_le hx1.le] at ht; linarith [ht.1]
        have hu_d : ∀ t ∈ uIcc 1 x, HasDerivAt u (u' t) t := fun t ht ↦ by
          have ht0 := (hIcc_pos t ht).ne'
          refine (((hasDerivAt_id' t).const_mul 4).inv
            (mul_ne_zero four_ne_zero ht0)).congr_deriv ?_
          dsimp [u']; field_simp [ht0]
        have hv_d : ∀ t ∈ uIcc 1 x, HasDerivAt v (v' t) t := fun t _ ↦ by
          have hd := ((hasDerivAt_pow 4 t).cos).neg
          refine hd.congr_deriv ?_; dsimp [v']; ring
        have hu'_c : ContinuousOn u' (uIcc 1 x) := (continuousOn_inv₀.comp
          (continuousOn_const.mul (continuousOn_pow 2)) fun t ht ↦
            mul_ne_zero four_ne_zero (pow_ne_zero 2 (hIcc_pos t ht).ne')).neg
        have hv'_c : ContinuousOn v' (uIcc 1 x) :=
          (continuousOn_const.mul (continuousOn_pow 3)).mul
            (Real.continuous_sin.comp (continuous_pow 4)).continuousOn
        have hu_c : ContinuousOn u (uIcc 1 x) :=
          continuousOn_inv₀.comp (continuousOn_const.mul continuousOn_id) fun t ht ↦
            mul_ne_zero four_ne_zero (hIcc_pos t ht).ne'
        have hv_c : ContinuousOn v (uIcc 1 x) :=
          (Real.continuous_cos.comp (continuous_pow 4)).neg.continuousOn
        have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_c hv_c
          (fun t ht ↦ hu_d t (Ioo_subset_Icc_self ht))
          (fun t ht ↦ hv_d t (Ioo_subset_Icc_self ht))
          hu'_c.intervalIntegrable hv'_c.intervalIntegrable
        have heq_uv' : EqOn (fun t ↦ u t * v' t) g₂ (uIcc 1 x) := fun t ht ↦ by
          have ht0 := (hIcc_pos t ht).ne'
          dsimp [u, v', g₂]; field_simp [ht0]
        have h_ivl : |∫ t in (1 : ℝ)..x, u' t * v t| ≤ 1 / 4 := by
          have hc : ContinuousOn (fun t : ℝ ↦ (4 * t ^ 2)⁻¹) (uIcc 1 x) :=
            continuousOn_inv₀.comp (continuousOn_const.mul (continuousOn_pow 2)) fun t ht ↦
              mul_ne_zero four_ne_zero (pow_ne_zero 2 (hIcc_pos t ht).ne')
          have hanti_i : (∫ t in (1 : ℝ)..x, (4 * t ^ 2)⁻¹) = 1 / 4 - (4 * x)⁻¹ := by
            have hd : ∀ t ∈ uIcc 1 x, HasDerivAt (fun s ↦ -(4 * s)⁻¹) (4 * t ^ 2)⁻¹ t :=
              fun t ht ↦ by
                have ht0 := (hIcc_pos t ht).ne'
                refine (((hasDerivAt_id' t).const_mul 4).inv
                  (mul_ne_zero four_ne_zero ht0)).neg.congr_deriv ?_
                field_simp [ht0]
            rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
            norm_num; ring
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun t ↦ u' t * v t) hx1.le
            (ae_of_all _ fun t ht ↦ by
              have ht0 : 0 < t := by linarith [ht.1]
              dsimp [u', v]
              rw [abs_mul, abs_neg, abs_neg,
                abs_of_nonneg (by positivity : 0 ≤ (4 * t ^ 2)⁻¹)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
            (hc.intervalIntegrable (μ := volume))
          rw [Real.norm_eq_abs, hanti_i] at hnorm
          have hx_inv : 0 ≤ (4 * x)⁻¹ := by positivity
          linarith
        have h1x_le : |∫ t in (1 : ℝ)..x, g₂ t| ≤ 3 / 4 := by
          rw [← integral_congr heq_uv', hibp]
          have hux : |u x * v x| ≤ 1 / 4 := by
            dsimp [u, v]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
            have hinv : (4 * x)⁻¹ ≤ 1 / 4 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
            exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hinv
          have hu1 : |u 1 * v 1| ≤ 1 / 4 := by
            dsimp [u, v]; rw [mul_one, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
            exact (mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)).trans (by norm_num)
          have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hux hu1))
            h_ivl)
          linarith
        have h01_le := hbd_01 1 ⟨zero_le_one, le_rfl⟩
        rw [hsplit]; dsimp [H₂]
        exact (abs_add_le _ _).trans (by linarith)
    have hnot_int : ¬ IntegrableOn (fun x ↦ g₂ x * effSurvival f₂ x) (Ici 0) := by
      intro hint
      let a : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 6) ^ (1 / 4 : ℝ)
      let b : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2) ^ (1 / 4 : ℝ)
      have ha_pow (k : ℕ) : a k ^ 4 = 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 6 := by
        have hp : 0 ≤ 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 6 := by positivity
        dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
        norm_num
      have hb_pow (k : ℕ) : b k ^ 4 = 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by
        have hp : 0 ≤ 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by positivity
        dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
        norm_num
      have ha_ge1 (k : ℕ) : 1 ≤ a k := Real.one_le_rpow (by
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [Real.pi_gt_three]) (by norm_num)
      have ha_lt_b (k : ℕ) : a k < b k :=
        Real.rpow_lt_rpow (by positivity) (by linarith [Real.pi_pos]) (by norm_num)
      have hb_lt_next (k : ℕ) : b k < a (k + 1) := by
        refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
        push_cast; nlinarith [Real.pi_pos]
      have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
        intro i j hij
        have hlt_order : ∀ m n : ℕ, m < n → b m < a n := fun m n hmn ↦ by
          induction n, hmn using Nat.le_induction with
          | base => exact hb_lt_next m
          | succ n _ ih => exact ih.trans ((ha_lt_b n).trans (hb_lt_next n))
        rcases lt_or_gt_of_ne hij with h | h
        · exact Set.disjoint_left.mpr fun t h1 h2 ↦
            not_lt_of_ge h1.2 ((hlt_order i j h).trans h2.1)
        · exact Set.disjoint_left.mpr fun t h1 h2 ↦
            not_lt_of_ge h2.2 ((hlt_order j i h).trans h1.1)
      have hgap (k : ℕ) : 1 / (48 * ((k : ℝ) + 1)) ≤ b k - a k := by
        have hb1 : 1 ≤ b k := (ha_ge1 k).trans (ha_lt_b k).le
        have hb3_le : b k ^ 3 ≤ 12 * ((k : ℝ) + 1) := by
          have h1 : b k ^ 3 ≤ b k ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
          have h2 : b k ^ 4 ≤ 12 * ((k : ℝ) + 1) := by
            rw [hb_pow k]
            have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            nlinarith [Real.pi_lt_four]
          exact h1.trans h2
        have hfact : b k ^ 4 - a k ^ 4 =
            (b k - a k) * (b k ^ 3 + b k ^ 2 * a k + b k * a k ^ 2 + a k ^ 3) := by ring
        have hsum_le : b k ^ 3 + b k ^ 2 * a k + b k * a k ^ 2 + a k ^ 3 ≤ 4 * b k ^ 3 := by
          have ha_nn : 0 ≤ a k := (zero_le_one.trans (ha_ge1 k))
          have hab := (ha_lt_b k).le
          nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg (b k)),
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn hab 2) (zero_le_one.trans hb1),
            pow_le_pow_left₀ ha_nn hab 3]
        have hdiff_gt : 1 ≤ b k ^ 4 - a k ^ 4 := by
          rw [hb_pow k, ha_pow k]; linarith [Real.pi_gt_three]
        have hk_pos : (0 : ℝ) < 48 * ((k : ℝ) + 1) := by positivity
        rw [div_le_iff₀ hk_pos]
        have hba_nn : 0 ≤ b k - a k := sub_nonneg.mpr (ha_lt_b k).le
        nlinarith [mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hb3_le
          (by norm_num))) hba_nn]
      have hterm_ge (k : ℕ) : (1 / 384 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
          ∫ t in Ioc (a k) (b k), ‖g₂ t * effSurvival f₂ t‖ := by
        have hsub : Ioc (a k) (b k) ⊆ Ici 0 := fun t ht ↦
          (zero_le_one.trans (ha_ge1 k)).trans ht.1.le
        have ht_ge : ∀ t ∈ Ioc (a k) (b k), (1 / 8 : ℝ) ≤ ‖g₂ t * effSurvival f₂ t‖ :=
          fun t ht ↦ by
            have ht1 : 1 ≤ t := (ha_ge1 k).trans ht.1.le
            have ht_nn : 0 ≤ t := zero_le_one.trans ht1
            have hpow_lo : 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 6 ≤ t ^ 4 := by
              rw [← ha_pow k]; exact pow_le_pow_left₀ (zero_le_one.trans (ha_ge1 k)) ht.1.le 4
            have hpow_hi : t ^ 4 ≤ 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by
              rw [← hb_pow k]; exact pow_le_pow_left₀ ht_nn ht.2 4
            set θ : ℝ := t ^ 4 - 2 * ((k : ℝ) + 1) * Real.pi
            have hsin_eq : Real.sin (t ^ 4) = Real.sin θ := by
              rw [show t ^ 4 = θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
                dsimp [θ]; push_cast; ring, Real.sin_add_nat_mul_two_pi]
            have hsin_ge : 1 / 2 ≤ Real.sin (t ^ 4) := by
              rw [hsin_eq, ← Real.sin_pi_div_six]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos, show Real.pi / 6 ≤ θ by dsimp [θ]; linarith],
                  by dsimp [θ]; linarith⟩
                (by dsimp [θ]; linarith)
            have hsurv_eq : effSurvival f₂ t = (t + 1) ^ (-2 : ℝ) := hsurv₂ t ht_nn
            have hrat_ge : (1 / 4 : ℝ) ≤ t ^ 2 * (t + 1) ^ (-2 : ℝ) := by
              have hrw : (t + 1) ^ (-2 : ℝ) = ((t + 1) ^ 2)⁻¹ := by
                rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
              rw [hrw, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos (by linarith))]
              nlinarith
            have hprod_ge : (1 / 8 : ℝ) ≤ g₂ t * effSurvival f₂ t := by
              rw [hsurv_eq]; dsimp [g₂]
              nlinarith [mul_le_mul hrat_ge hsin_ge (by norm_num) (by positivity)]
            exact hprod_ge.trans (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm)
        have hconst_le : (1 / 8 : ℝ) * (b k - a k) ≤
            ∫ t in Ioc (a k) (b k), ‖g₂ t * effSurvival f₂ t‖ := by
          have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ)) (Ioc (a k) (b k)) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          have hc_val : ∫ _ in Ioc (a k) (b k), (1 / 8 : ℝ) = (1 / 8 : ℝ) * (b k - a k) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (ha_lt_b k).le, smul_eq_mul, mul_comm]
          rw [← hc_val]
          exact setIntegral_mono_on hc_int (IntegrableOn.mono_set hint.norm hsub)
            measurableSet_Ioc ht_ge
        calc (1 / 384 : ℝ) * (1 / ((k : ℝ) + 1))
            = (1 / 8 : ℝ) * (1 / (48 * ((k : ℝ) + 1))) := by field_simp; ring
          _ ≤ (1 / 8 : ℝ) * (b k - a k) := mul_le_mul_of_nonneg_left (hgap k) (by norm_num)
          _ ≤ ∫ t in Ioc (a k) (b k), ‖g₂ t * effSurvival f₂ t‖ := hconst_le
      have hsum_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 384 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
          ∫ t in Ici 0, ‖g₂ t * effSurvival f₂ t‖ := by
        calc ∑ k ∈ Finset.range N, (1 / 384 : ℝ) * (1 / ((k : ℝ) + 1))
            ≤ ∑ k ∈ Finset.range N, ∫ t in Ioc (a k) (b k), ‖g₂ t * effSurvival f₂ t‖ :=
              Finset.sum_le_sum fun k _ ↦ hterm_ge k
          _ = ∫ t in ⋃ k ∈ Finset.range N, Ioc (a k) (b k), ‖g₂ t * effSurvival f₂ t‖ :=
              (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
                (fun i _ j _ hij ↦ hdisj i j hij)
                (fun k _ ↦ IntegrableOn.mono_set hint.norm fun t ht ↦
                  (zero_le_one.trans (ha_ge1 k)).trans ht.1.le)).symm
          _ ≤ ∫ t in Ici 0, ‖g₂ t * effSurvival f₂ t‖ :=
              setIntegral_mono_set hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
                (Eventually.of_forall (Set.iUnion₂_subset fun k _ t ht ↦
                  (zero_le_one.trans (ha_ge1 k)).trans ht.1.le))
      have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / 384 : ℝ) * (1 / ((k : ℝ) + 1)))
          atTop atTop := by
        simp_rw [← Finset.mul_sum]
        exact Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sum_range_one_div_nat_succ_atTop
      obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_atTop
        (∫ t in Ici 0, ‖g₂ t * effSurvival f₂ t‖))).exists
      exact hN.not_ge (hsum_le N)
    refine ⟨hf₂_nn, hf₂_int, hg₂_cont.continuousOn.locallyIntegrableOn measurableSet_Ici,
      fun _ _ _ _ _ ↦ le_rfl, hG₂_bd,
      IntegrableOn.congr_fun (hf₂_int.const_mul 2) (fun x _ ↦ by dsimp [H₂])
        measurableSet_Ici, hnot_int⟩

end Erratum6_LemmaC2

end Papers.arxiv_2107_12094
