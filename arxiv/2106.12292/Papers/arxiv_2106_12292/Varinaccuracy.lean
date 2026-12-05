module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Buono, Camilla Calì, and Maria
   Longobardi, "Dispersion indices based on Kerridge inaccuracy and Kullback-Leibler divergence",
   arXiv:2106.12292 (v2), https://arxiv.org/abs/2106.12292. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12292.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Varinaccuracy: Examples, Transformation Formulas, and Uniformity Characterization

Closed-form evaluations, affine invariance, strictly monotone transformation formulas, and the
zero-dispersion characterization of varinaccuracy `VarI(f; g)`, formalizing Examples 2.1–2.2 and
Propositions 2.1–2.3 of Francesco Buono, Camilla Calì, and Maria Longobardi, *Dispersion indices
based on Kerridge inaccuracy and Kullback-Leibler divergence* (`arXiv:2106.12292v2`).

## Main declarations

- **Exponential family evaluation**:
  `Papers.arxiv_2106_12292.integrable_log_sq_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.varInaccuracy_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_one_two`,
  `Papers.arxiv_2106_12292.varInaccuracy_exponentialPDFReal_one_two`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_le`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_eq_self_iff`,
  `Papers.arxiv_2106_12292.strictMonoOn_varInaccuracy_exponentialPDFReal`.
- **Standard uniform versus power distribution evaluation**:
  `Papers.arxiv_2106_12292.integrable_log_sq_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.varInaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_two`,
  `Papers.arxiv_2106_12292.varInaccuracy_uniform_powerPDFReal_two`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_nonneg`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_eq_zero_iff`,
  `Papers.arxiv_2106_12292.not_monotoneOn_varInaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.not_antitoneOn_varInaccuracy_uniform_powerPDFReal`.
- **Affine transformation invariance**:
  `Papers.arxiv_2106_12292.affineRescaledPDF`,
  `Papers.arxiv_2106_12292.densityMeasure_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.isSupportedPDF_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.varInaccuracy_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.varInaccuracy_affine_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_affine_exponentialPDFReal_one_two`.
- **Strictly monotone transformation formula**:
  `Papers.arxiv_2106_12292.monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.measurableSet_image_of_strictMonoOrAnti`,
  `Papers.arxiv_2106_12292.densityMeasure_map_eq_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.densityMeasure_map_indicator_eq_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.isSupportedPDF_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.hasLaw_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.ae_eq_monotonePushforwardPDF_of_hasLaw`,
  `Papers.arxiv_2106_12292.ae_comp_eq_div_abs_deriv_of_hasLaw`,
  `Papers.arxiv_2106_12292.inaccuracy_monotone_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_monotone_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_sq_exponentialPDFReal_one_two`.
- **Zero-varinaccuracy characterization**:
  `Papers.arxiv_2106_12292.varInaccuracy_eq_zero_iff_densityMeasure_eq_cond`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_zero_iff_isUniform`,
  `Papers.arxiv_2106_12292.varInaccuracy_pos_of_volume_eq_top`,
  `Papers.arxiv_2106_12292.varInaccuracy_pos_Ioi`,
  `Papers.arxiv_2106_12292.varInaccuracy_power_two_uniform_eq_zero`.

## Source correspondence

In `Variance210915.tex` (`arXiv:2106.12292v2`):
- Section 2, Example 2.1 (`\label{ex1}`, lines 156–191):
  `Papers.arxiv_2106_12292.integrable_log_sq_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.varInaccuracy_exponentialPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_one_two`,
  `Papers.arxiv_2106_12292.varInaccuracy_exponentialPDFReal_one_two`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_le`,
  `Papers.arxiv_2106_12292.inaccuracy_exponentialPDFReal_eq_self_iff`,
  `Papers.arxiv_2106_12292.strictMonoOn_varInaccuracy_exponentialPDFReal`.
- Section 2, Example 2.2 (`\label{ex3}`, lines 193–233):
  `Papers.arxiv_2106_12292.integrable_log_sq_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.varInaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_two`,
  `Papers.arxiv_2106_12292.varInaccuracy_uniform_powerPDFReal_two`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_nonneg`,
  `Papers.arxiv_2106_12292.inaccuracy_uniform_powerPDFReal_eq_zero_iff`,
  `Papers.arxiv_2106_12292.not_monotoneOn_varInaccuracy_uniform_powerPDFReal`,
  `Papers.arxiv_2106_12292.not_antitoneOn_varInaccuracy_uniform_powerPDFReal`.
- Section 2, Proposition 2.1 (lines 237–243, proved for arbitrary shift `b : ℝ`, specializing
  immediately to `0 ≤ b` in line 238, with a concrete intended-domain instantiation on `Exp(1)` and
  `Exp(2)` under `x ↦ 2 * x + 3`):
  `Papers.arxiv_2106_12292.affineRescaledPDF`,
  `Papers.arxiv_2106_12292.densityMeasure_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.isSupportedPDF_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.varInaccuracy_affineRescaledPDF`,
  `Papers.arxiv_2106_12292.varInaccuracy_affine_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_affine_exponentialPDFReal_one_two`.
- Section 2, Proposition 2.2 (lines 247–281, including the intermediate inaccuracy identity on
  line 267 and a nonlinear intended-domain instantiation on `Exp(1)` and `Exp(2)` under `x ↦ x^2`):
  `Papers.arxiv_2106_12292.monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.measurableSet_image_of_strictMonoOrAnti`,
  `Papers.arxiv_2106_12292.densityMeasure_map_eq_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.densityMeasure_map_indicator_eq_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.isSupportedPDF_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.hasLaw_monotonePushforwardPDF`,
  `Papers.arxiv_2106_12292.ae_eq_monotonePushforwardPDF_of_hasLaw`,
  `Papers.arxiv_2106_12292.ae_comp_eq_div_abs_deriv_of_hasLaw`,
  `Papers.arxiv_2106_12292.inaccuracy_monotone_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_monotone_of_hasLaw`,
  `Papers.arxiv_2106_12292.varInaccuracy_sq_exponentialPDFReal_one_two`.
- Section 2, Proposition 2.3 (lines 283–289, with a concrete intended-domain instantiation on
  `Power(2)` and `U(0, 1)`):
  `Papers.arxiv_2106_12292.varInaccuracy_eq_zero_iff_densityMeasure_eq_cond`,
  `Papers.arxiv_2106_12292.varInaccuracy_eq_zero_iff_isUniform`,
  `Papers.arxiv_2106_12292.varInaccuracy_pos_of_volume_eq_top`,
  `Papers.arxiv_2106_12292.varInaccuracy_pos_Ioi`,
  `Papers.arxiv_2106_12292.varInaccuracy_power_two_uniform_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_12292

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

open InformationTheory

/-! ### 1. Exponential family `Exp(λ)` versus `Exp(η)` -/

private lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h : ENNReal.ofReal (exponentialPDFReal r x) = ENNReal.ofReal (r * Real.exp (-(r * x))) :=
    exponentialPDF_of_nonneg hx
  simpa [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x),
    ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _))] using
    congrArg ENNReal.toReal h

private lemma neg_log_exponentialPDFReal_ae_eq {lam eta : ℝ} (heta : 0 < eta) :
    (fun x ↦ -Real.log (exponentialPDFReal eta x)) =ᵐ[expMeasure lam]
      fun x ↦ -Real.log eta + eta * x := by
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with x hx
  rw [exponentialPDFReal_of_nonneg heta hx.le, Real.log_mul heta.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- Lebesgue integrability of `x ↦ exponentialPDFReal lam x * (log (exponentialPDFReal eta x))^2`
for positive exponential rates `lam > 0` and `eta > 0`. -/
theorem integrable_log_sq_exponentialPDFReal {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    Integrable (fun x ↦ exponentialPDFReal lam x * Real.log (exponentialPDFReal eta x) ^ 2)
      volume := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hLp_lin : MemLp (fun x ↦ -Real.log eta + eta * x) 2 (expMeasure lam) :=
    (memLp_const (-Real.log eta)).add ((TauCeti.Probability.memLp_id_expMeasure hlam).const_mul eta)
  have hLp :
      MemLp (fun x ↦ -Real.log (exponentialPDFReal eta x)) 2
        (densityMeasure (exponentialPDFReal lam)) := by
    rw [densityMeasure_exponentialPDFReal]
    exact hLp_lin.ae_eq (neg_log_exponentialPDFReal_ae_eq heta).symm
  have hint := (memLp_two_densityMeasure_iff (measurable_exponentialPDFReal lam).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg hlam))
    (measurable_exponentialPDFReal eta).aemeasurable.log.neg).mp hLp
  simpa [neg_sq] using hint

/-- Kerridge inaccuracy between exponential densities `Exp(lam)` and `Exp(eta)` with positive rates:
`inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) = -log eta + eta / lam`. -/
theorem inaccuracy_exponentialPDFReal {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) = -Real.log eta + eta / lam := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hx_int : Integrable (fun x : ℝ ↦ x) (expMeasure lam) :=
    (TauCeti.Probability.memLp_id_expMeasure hlam).integrable one_le_two
  rw [inaccuracy_eq_integral_densityMeasure (exponentialPDFReal eta)
      (measurable_exponentialPDFReal lam).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg hlam)),
    densityMeasure_exponentialPDFReal,
    integral_congr_ae (neg_log_exponentialPDFReal_ae_eq heta),
    integral_add (integrable_const _) (hx_int.const_mul eta),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_expMeasure hlam, div_eq_mul_inv]

/-- Varinaccuracy between exponential densities `Exp(lam)` and `Exp(eta)` with positive rates:
`varInaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) = (eta / lam) ^ 2`. -/
theorem varInaccuracy_exponentialPDFReal {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    varInaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) = (eta / lam) ^ 2 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [varInaccuracy_def, densityMeasure_exponentialPDFReal,
    variance_congr (neg_log_exponentialPDFReal_ae_eq heta),
    variance_const_add (by fun_prop) (-Real.log eta), variance_const_mul,
    show (fun x : ℝ ↦ x) = id from rfl,
    TauCeti.Probability.variance_id_expMeasure hlam]
  ring

/-- Kerridge inaccuracy of `Exp(1)` and `Exp(2)` equals `2 - log 2`. -/
theorem inaccuracy_exponentialPDFReal_one_two :
    inaccuracy (exponentialPDFReal 1) (exponentialPDFReal 2) = 2 - Real.log 2 := by
  rw [inaccuracy_exponentialPDFReal zero_lt_one zero_lt_two]
  ring

/-- Varinaccuracy of `Exp(1)` and `Exp(2)` equals `4`. -/
theorem varInaccuracy_exponentialPDFReal_one_two :
    varInaccuracy (exponentialPDFReal 1) (exponentialPDFReal 2) = 4 := by
  rw [varInaccuracy_exponentialPDFReal zero_lt_one zero_lt_two]
  norm_num

/-- Minimality of exponential Kerridge inaccuracy at `eta = lam`: for `lam > 0` and `eta > 0`,
`inaccuracy (exponentialPDFReal lam) (exponentialPDFReal lam)` is a lower bound for
`inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta)`. -/
theorem inaccuracy_exponentialPDFReal_le {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    inaccuracy (exponentialPDFReal lam) (exponentialPDFReal lam) ≤
      inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) := by
  rw [inaccuracy_exponentialPDFReal hlam hlam, inaccuracy_exponentialPDFReal hlam heta,
    div_self hlam.ne']
  have hlog : Real.log eta - Real.log lam ≤ eta / lam - 1 := by
    rw [← Real.log_div heta.ne' hlam.ne']
    exact Real.log_le_sub_one_of_pos (div_pos heta hlam)
  linarith

/-- Characterization of equality at the minimum of exponential Kerridge inaccuracy: for `lam > 0`
and `eta > 0`, `inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta)` equals
`inaccuracy (exponentialPDFReal lam) (exponentialPDFReal lam)` if and only if `eta = lam`. -/
theorem inaccuracy_exponentialPDFReal_eq_self_iff {lam eta : ℝ} (hlam : 0 < lam) (heta : 0 < eta) :
    inaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta) =
      inaccuracy (exponentialPDFReal lam) (exponentialPDFReal lam) ↔ eta = lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [inaccuracy_exponentialPDFReal hlam heta, inaccuracy_exponentialPDFReal hlam hlam,
    div_self hlam.ne'] at heq
  by_contra hne
  have hdiv_ne : eta / lam ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hlam.ne').mp h1)
  have hlt : Real.log eta - Real.log lam < eta / lam - 1 := by
    rw [← Real.log_div heta.ne' hlam.ne']
    exact Real.log_lt_sub_one_of_pos (div_pos heta hlam) hdiv_ne
  linarith

/-- Strict monotonicity of `eta ↦ varInaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta)`
on `(0, +∞)` for any fixed rate `lam > 0`. -/
theorem strictMonoOn_varInaccuracy_exponentialPDFReal {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun eta ↦ varInaccuracy (exponentialPDFReal lam) (exponentialPDFReal eta))
      (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [varInaccuracy_exponentialPDFReal hlam hx, varInaccuracy_exponentialPDFReal hlam hy]
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hlam) (div_nonneg hx.le hlam.le) two_ne_zero

/-! ### 2. Uniform `U(0, 1)` versus power distribution `Power(α)` -/

private lemma map_exp_neg_expMeasure_one :
    (expMeasure 1).map (fun t ↦ Real.exp (-t)) = TauCeti.Probability.uniformMeasure 0 1 := by
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun hx ↦ ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rw [neg_neg, Real.exp_log hx.1]
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    fun x₁ _ x₂ _ h ↦ neg_injective (Real.exp_injective h)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ioi 0) t := by
    intro t _
    simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := (1 : ℝ → ℝ≥0∞)) measurableSet_Ioi hderiv hinj
  have hdens :
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t ↦ ENNReal.ofReal |-Real.exp (-t)| * (1 : ℝ → ℝ≥0∞) (Real.exp (-t))) =
        expMeasure 1 := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.one_apply, mul_one, abs_neg, abs_of_pos (Real.exp_pos _),
      exponentialPDF_of_nonneg ht.le, one_mul]
  rw [hdens, himg, withDensity_one] at hcov
  rw [hcov, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma map_neg_log_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x ↦ -Real.log x) = expMeasure 1 := by
  rw [← map_exp_neg_expMeasure_one, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (fun x : ℝ ↦ -Real.log x) ∘ (fun t : ℝ ↦ Real.exp (-t)) = id := by
    ext t
    simp
  rw [hid, Measure.map_id]

private lemma memLp_neg_log_uniformMeasure_zero_one :
    MemLp (fun x ↦ -Real.log x) 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  have h := TauCeti.Probability.memLp_id_expMeasure one_pos
  rw [← map_neg_log_uniformMeasure_zero_one] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp h

private lemma integral_neg_log_uniformMeasure_zero_one :
    ∫ x, -Real.log x ∂TauCeti.Probability.uniformMeasure 0 1 = 1 := by
  have h := TauCeti.Probability.integral_id_expMeasure one_pos
  rw [← map_neg_log_uniformMeasure_zero_one,
    integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id] at h
  simpa using h

private lemma variance_neg_log_uniformMeasure_zero_one :
    Var[fun x ↦ -Real.log x; TauCeti.Probability.uniformMeasure 0 1] = 1 := by
  have h := TauCeti.Probability.variance_id_expMeasure one_pos
  rw [← map_neg_log_uniformMeasure_zero_one, variance_id_map (by fun_prop)] at h
  simpa using h

private lemma neg_log_powerPDFReal_ae_eq {α : ℝ} (hα : 0 < α) :
    (fun x ↦ -Real.log (powerPDFReal α x)) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      fun x ↦ -Real.log α + (α - 1) * (-Real.log x) := by
  have hmem : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Ioo 0 1 := by
    rw [← densityMeasure_uniformPDFReal]
    exact (isSupportedPDF_uniformPDFReal zero_lt_one).ae_mem_densityMeasure
  filter_upwards [hmem] with x hx
  rw [powerPDFReal_of_mem hx, Real.log_mul hα.ne' (Real.rpow_pos_of_pos hx.1 _).ne',
    Real.log_rpow hx.1]
  ring

/-- Lebesgue integrability of `x ↦ uniformPDFReal 0 1 x * (log (powerPDFReal α x))^2` for `α > 0`.
-/
theorem integrable_log_sq_uniform_powerPDFReal {α : ℝ} (hα : 0 < α) :
    Integrable (fun x ↦ TauCeti.Probability.uniformPDFReal 0 1 x * Real.log (powerPDFReal α x) ^ 2)
      volume := by
  have hLp_lin :
      MemLp (fun x ↦ -Real.log α + (α - 1) * (-Real.log x)) 2
        (TauCeti.Probability.uniformMeasure 0 1) :=
    (memLp_const (-Real.log α)).add (memLp_neg_log_uniformMeasure_zero_one.const_mul (α - 1))
  have hLp :
      MemLp (fun x ↦ -Real.log (powerPDFReal α x)) 2
        (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1)) := by
    rw [densityMeasure_uniformPDFReal]
    exact hLp_lin.ae_eq (neg_log_powerPDFReal_ae_eq hα).symm
  have hsupp := isSupportedPDF_uniformPDFReal (a := 0) (b := 1) zero_lt_one
  have hint := (memLp_two_densityMeasure_iff hsupp.aemeasurable
    (ae_of_all _ hsupp.isProbabilityDensity.nonneg)
    (measurable_powerPDFReal α).aemeasurable.log.neg).mp hLp
  simpa [neg_sq] using hint

/-- Kerridge inaccuracy between `U(0, 1)` and `Power(α)` (`α > 0`):
`inaccuracy (uniformPDFReal 0 1) (powerPDFReal α) = -log α + (α - 1)`. -/
theorem inaccuracy_uniform_powerPDFReal {α : ℝ} (hα : 0 < α) :
    inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) =
      -Real.log α + (α - 1) := by
  have hsupp := isSupportedPDF_uniformPDFReal (a := 0) (b := 1) zero_lt_one
  rw [inaccuracy_eq_integral_densityMeasure (powerPDFReal α) hsupp.aemeasurable
      (ae_of_all _ hsupp.isProbabilityDensity.nonneg),
    densityMeasure_uniformPDFReal,
    integral_congr_ae (neg_log_powerPDFReal_ae_eq hα),
    integral_add (integrable_const _)
      ((memLp_neg_log_uniformMeasure_zero_one.integrable one_le_two).const_mul (α - 1)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_neg_log_uniformMeasure_zero_one, mul_one]

/-- Varinaccuracy between `U(0, 1)` and `Power(α)` (`α > 0`):
`varInaccuracy (uniformPDFReal 0 1) (powerPDFReal α) = (α - 1) ^ 2`. -/
theorem varInaccuracy_uniform_powerPDFReal {α : ℝ} (hα : 0 < α) :
    varInaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) = (α - 1) ^ 2 := by
  rw [varInaccuracy_def, densityMeasure_uniformPDFReal,
    variance_congr (neg_log_powerPDFReal_ae_eq hα),
    variance_const_add (by fun_prop) (-Real.log α), variance_const_mul,
    variance_neg_log_uniformMeasure_zero_one, mul_one]

/-- Kerridge inaccuracy between `U(0, 1)` and the linear density `g(y) = 2y` (`Power(2)`) on
`(0, 1)` equals `1 - log 2`. -/
theorem inaccuracy_uniform_powerPDFReal_two :
    inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal 2) = 1 - Real.log 2 := by
  rw [inaccuracy_uniform_powerPDFReal zero_lt_two]
  ring

/-- Varinaccuracy between `U(0, 1)` and `Power(2)` on `(0, 1)` equals `1`. -/
theorem varInaccuracy_uniform_powerPDFReal_two :
    varInaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal 2) = 1 := by
  rw [varInaccuracy_uniform_powerPDFReal zero_lt_two]
  norm_num

/-- Nonnegativity (minimality at `α = 1`) of Kerridge inaccuracy between `U(0, 1)` and `Power(α)`
for `α > 0`. -/
theorem inaccuracy_uniform_powerPDFReal_nonneg {α : ℝ} (hα : 0 < α) :
    0 ≤ inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) := by
  rw [inaccuracy_uniform_powerPDFReal hα]
  linarith [Real.log_le_sub_one_of_pos hα]

/-- Kerridge inaccuracy between `U(0, 1)` and `Power(α)` (`α > 0`) vanishes if and only if
`α = 1`. -/
theorem inaccuracy_uniform_powerPDFReal_eq_zero_iff {α : ℝ} (hα : 0 < α) :
    inaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α) = 0 ↔ α = 1 := by
  rw [inaccuracy_uniform_powerPDFReal hα]
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hα hne]

/-- The function `α ↦ varInaccuracy (uniformPDFReal 0 1) (powerPDFReal α)` is not monotone
increasing on `(0, +∞)`. -/
theorem not_monotoneOn_varInaccuracy_uniform_powerPDFReal :
    ¬ MonotoneOn (fun α ↦ varInaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α))
      (Set.Ioi 0) := by
  intro hmono
  have hle := hmono (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  dsimp only at hle
  rw [varInaccuracy_uniform_powerPDFReal (by norm_num),
    varInaccuracy_uniform_powerPDFReal one_pos] at hle
  norm_num at hle

/-- The function `α ↦ varInaccuracy (uniformPDFReal 0 1) (powerPDFReal α)` is not antitone
(monotone decreasing) on `(0, +∞)`. -/
theorem not_antitoneOn_varInaccuracy_uniform_powerPDFReal :
    ¬ AntitoneOn (fun α ↦ varInaccuracy (TauCeti.Probability.uniformPDFReal 0 1) (powerPDFReal α))
      (Set.Ioi 0) := by
  intro hanti
  have hle := hanti (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  dsimp only at hle
  rw [varInaccuracy_uniform_powerPDFReal one_pos,
    varInaccuracy_uniform_powerPDFReal zero_lt_two] at hle
  norm_num at hle

/-! ### 3. Affine transformation invariance of varinaccuracy -/

/-- Density obtained from `f : ℝ → ℝ` by pushing forward along the affine map `x ↦ a * x + b`,
given by `|a|⁻¹ * f ((y - b) / a)`. -/
def affineRescaledPDF (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  |a|⁻¹ * f ((y - b) / a)

/-- Definitional unfolding of `affineRescaledPDF`. -/
theorem affineRescaledPDF_def (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    affineRescaledPDF a b f y = |a|⁻¹ * f ((y - b) / a) := by rfl

/-- Pointwise evaluation of `affineRescaledPDF`. -/
@[simp, grind =]
theorem affineRescaledPDF_apply (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    affineRescaledPDF a b f y = |a|⁻¹ * f ((y - b) / a) := by rfl

/-- Pushing `densityMeasure f` forward along `x ↦ a * x + b` (`a > 0`) yields
`densityMeasure (affineRescaledPDF a b f)`. -/
theorem densityMeasure_affineRescaledPDF {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ) :
    (densityMeasure f).map (fun x ↦ a * x + b) = densityMeasure (affineRescaledPDF a b f) := by
  have hfun : (fun x : ℝ ↦ a * x + b) = fun x ↦ b + a * x := funext fun x ↦ add_comm _ _
  rw [densityMeasure_def, densityMeasure_def, hfun,
    TauCeti.Probability.map_affine_withDensity_volume _ ha.ne']
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.affineDensity_apply, affineRescaledPDF_apply,
    ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg a))]

/-- If `f` is a supported PDF on `S` and `a > 0`, then `affineRescaledPDF a b f` is a supported PDF
on `(fun x ↦ a * x + b) '' S`. -/
theorem isSupportedPDF_affineRescaledPDF {f : ℝ → ℝ} {S : Set ℝ} (hf : IsSupportedPDF f S)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsSupportedPDF (affineRescaledPDF a b f) ((fun x ↦ a * x + b) '' S) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := funext fun x ↦ rfl
  have hS_meas : MeasurableSet ((fun x ↦ a * x + b) '' S) := by
    rw [← he]
    exact e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hf.measurableSet
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ (y - b) / a) volume volume := by
    have hcomp : (fun y : ℝ ↦ (y - b) / a) = (fun z : ℝ ↦ a⁻¹ • z) ∘ (fun y : ℝ ↦ y - b) := by
      ext y
      simp [div_eq_inv_mul]
    rw [hcomp]
    exact (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha.ne')).comp
      (measurePreserving_sub_right volume b).quasiMeasurePreserving
  have ham : AEMeasurable (affineRescaledPDF a b f) volume :=
    ((hf.aemeasurable.comp_quasiMeasurePreserving hqmp).const_mul |a|⁻¹).congr .rfl
  have hnn : ∀ y, 0 ≤ affineRescaledPDF a b f y := fun y ↦
    mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (hf.isProbabilityDensity.nonneg _)
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure (affineRescaledPDF a b f)) := by
    rw [← densityMeasure_affineRescaledPDF ha b f]
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob : IsProbabilityDensity (affineRescaledPDF a b f) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure ham hnn
  refine isSupportedPDF_iff.mpr ⟨hS_meas, hprob, ?_⟩
  have hae_pull : ∀ᵐ y ∂volume, (y - b) / a ∈ S ↔ 0 < f ((y - b) / a) :=
    ae_iff.mpr (hqmp.preimage_null (ae_iff.mp hf.ae_mem_iff_pos))
  filter_upwards [hae_pull] with y hy
  have himg_iff : y ∈ (fun x ↦ a * x + b) '' S ↔ (y - b) / a ∈ S := by
    refine ⟨?_, fun hmem ↦ ⟨(y - b) / a, hmem, by field_simp [ha.ne']; ring⟩⟩
    rintro ⟨x, hx, rfl⟩
    simpa [ha.ne'] using hx
  have hpos_iff : 0 < affineRescaledPDF a b f y ↔ 0 < f ((y - b) / a) := by
    rw [affineRescaledPDF_apply]
    exact mul_pos_iff_of_pos_left (inv_pos.mpr (abs_pos.mpr ha.ne'))
  exact himg_iff.trans (hy.trans hpos_iff.symm)

/-- Affine transformation invariance of `varInaccuracy` for canonical rescaled densities: if `f` and
`g` are supported PDFs on `S` and `a > 0`, then
`varInaccuracy (affineRescaledPDF a b f) (affineRescaledPDF a b g) = varInaccuracy f g`. -/
theorem varInaccuracy_affineRescaledPDF {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    varInaccuracy (affineRescaledPDF a b f) (affineRescaledPDF a b g) = varInaccuracy f g := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let e : ℝ ≃ᵐ ℝ :=
    (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv.trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := funext fun _ ↦ rfl
  rw [varInaccuracy_def, varInaccuracy_def, ← densityMeasure_affineRescaledPDF ha b f, ← he,
    variance_map_equiv]
  have hae : (fun x ↦ -Real.log (affineRescaledPDF a b g (e x))) =ᵐ[densityMeasure f]
      fun x ↦ Real.log a + (-Real.log (g x)) := by
    filter_upwards [hf.ae_pos_of_common_support hg] with x hgx
    have heval : affineRescaledPDF a b g (e x) = a⁻¹ * g x := by
      simp [e, abs_of_pos ha, ha.ne']
    rw [heval, Real.log_mul (inv_ne_zero ha.ne') hgx.ne', Real.log_inv]
    ring
  have hg_aesm : AEStronglyMeasurable (fun x ↦ -Real.log (g x)) (densityMeasure f) :=
    (hg.aemeasurable.log.neg.mono_ac (densityMeasure_absolutelyContinuous f)).aestronglyMeasurable
  rw [Function.comp_def, variance_congr hae, variance_const_add hg_aesm (Real.log a)]

/-- Affine transformation invariance of `varInaccuracy` for random variables: if `X` and `Y` have
densities `f` and `g` with common support `S`, `a > 0`, `b : ℝ`, and `f_tilde, g_tilde` are any
almost everywhere measurable, almost everywhere nonnegative densities of `a * X + b` and
`a * Y + b`, then `varInaccuracy f_tilde g_tilde = varInaccuracy f g`. -/
theorem varInaccuracy_affine_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {f g f_tilde g_tilde : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hf_tilde : AEMeasurable f_tilde volume) (hf_tilde_nn : 0 ≤ᵐ[volume] f_tilde)
    (hX_tilde : HasLaw (fun ω ↦ a * X ω + b) (densityMeasure f_tilde) P₁)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ a * Y ω + b) (densityMeasure g_tilde) P₂) :
    varInaccuracy f_tilde g_tilde = varInaccuracy f g := by
  have hf_supp := isSupportedPDF_affineRescaledPDF hf ha b
  have hg_supp := isSupportedPDF_affineRescaledPDF hg ha b
  have hf_dm : densityMeasure (affineRescaledPDF a b f) = densityMeasure f_tilde := by
    rw [← densityMeasure_affineRescaledPDF ha b f, ← hX.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
    exact hX_tilde.map_eq
  have hg_dm : densityMeasure (affineRescaledPDF a b g) = densityMeasure g_tilde := by
    rw [← densityMeasure_affineRescaledPDF ha b g, ← hY.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    exact hY_tilde.map_eq
  have hf_ae : affineRescaledPDF a b f =ᵐ[volume] f_tilde :=
    (densityMeasure_eq_iff_ae_eq hf_supp.aemeasurable hf_tilde
      (ae_of_all _ hf_supp.isProbabilityDensity.nonneg) hf_tilde_nn).mp hf_dm
  have hg_ae : affineRescaledPDF a b g =ᵐ[volume] g_tilde :=
    (densityMeasure_eq_iff_ae_eq hg_supp.aemeasurable hg_tilde
      (ae_of_all _ hg_supp.isProbabilityDensity.nonneg) hg_tilde_nn).mp hg_dm
  rw [← varInaccuracy_congr_ae hf_supp hf_ae (ae_restrict_of_ae hg_ae),
    varInaccuracy_affineRescaledPDF hf hg ha b]

/-- Concrete intended-domain affine instantiation of `varInaccuracy_affine_of_hasLaw` on `Exp(1)`
and `Exp(2)` with `a = 2` and `b = 3`, discharging all support and pushforward-law hypotheses. -/
theorem varInaccuracy_affine_exponentialPDFReal_one_two :
    varInaccuracy
      (affineRescaledPDF 2 3 (exponentialPDFReal 1))
      (affineRescaledPDF 2 3 (exponentialPDFReal 2)) = 4 := by
  have hf : IsSupportedPDF (exponentialPDFReal 1) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal zero_lt_one
  have hg : IsSupportedPDF (exponentialPDFReal 2) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal zero_lt_two
  have hX : HasLaw id (densityMeasure (exponentialPDFReal 1)) (expMeasure 1) := by
    rw [densityMeasure_exponentialPDFReal]
    exact .id
  have hY : HasLaw id (densityMeasure (exponentialPDFReal 2)) (expMeasure 2) := by
    rw [densityMeasure_exponentialPDFReal]
    exact .id
  have hf_supp := isSupportedPDF_affineRescaledPDF hf zero_lt_two 3
  have hg_supp := isSupportedPDF_affineRescaledPDF hg zero_lt_two 3
  have hX_tilde :
      HasLaw (fun ω : ℝ ↦ 2 * id ω + 3)
        (densityMeasure (affineRescaledPDF 2 3 (exponentialPDFReal 1))) (expMeasure 1) :=
    ⟨by fun_prop, by
      simpa [densityMeasure_exponentialPDFReal] using
        densityMeasure_affineRescaledPDF zero_lt_two 3 (exponentialPDFReal 1)⟩
  have hY_tilde :
      HasLaw (fun ω : ℝ ↦ 2 * id ω + 3)
        (densityMeasure (affineRescaledPDF 2 3 (exponentialPDFReal 2))) (expMeasure 2) :=
    ⟨by fun_prop, by
      simpa [densityMeasure_exponentialPDFReal] using
        densityMeasure_affineRescaledPDF zero_lt_two 3 (exponentialPDFReal 2)⟩
  rw [varInaccuracy_affine_of_hasLaw hf hg hX hY zero_lt_two 3
      hf_supp.aemeasurable (ae_of_all _ hf_supp.isProbabilityDensity.nonneg) hX_tilde
      hg_supp.aemeasurable (ae_of_all _ hg_supp.isProbabilityDensity.nonneg) hY_tilde,
    varInaccuracy_exponentialPDFReal_one_two]

/-! ### 4. Strictly monotone transformation formula -/

/-- Pushforward density of `f` on `S` along `φ : ℝ → ℝ`, given by
`f (Function.invFunOn φ S y) / |deriv φ (Function.invFunOn φ S y)|` for `y ∈ φ '' S` and `0`
outside `φ '' S`. -/
def monotonePushforwardPDF (S : Set ℝ) (φ f : ℝ → ℝ) (y : ℝ) : ℝ :=
  @ite ℝ (y ∈ φ '' S) (Classical.propDecidable _)
    (f (Function.invFunOn φ S y) / |deriv φ (Function.invFunOn φ S y)|) 0

/-- Definitional unfolding of `monotonePushforwardPDF`. -/
theorem monotonePushforwardPDF_def (S : Set ℝ) (φ f : ℝ → ℝ) (y : ℝ) :
    monotonePushforwardPDF S φ f y =
      @ite ℝ (y ∈ φ '' S) (Classical.propDecidable _)
        (f (Function.invFunOn φ S y) / |deriv φ (Function.invFunOn φ S y)|) 0 := by rfl

/-- Evaluation of `monotonePushforwardPDF S φ f` inside `φ '' S`. -/
@[simp, grind =]
theorem monotonePushforwardPDF_of_mem {S : Set ℝ} {φ f : ℝ → ℝ} {y : ℝ} (hy : y ∈ φ '' S) :
    monotonePushforwardPDF S φ f y =
      f (Function.invFunOn φ S y) / |deriv φ (Function.invFunOn φ S y)| := by
  rw [monotonePushforwardPDF_def, ite_eq_left hy]

/-- Evaluation of `monotonePushforwardPDF S φ f` outside `φ '' S`. -/
@[simp, grind =]
theorem monotonePushforwardPDF_of_notMem {S : Set ℝ} {φ f : ℝ → ℝ} {y : ℝ} (hy : y ∉ φ '' S) :
    monotonePushforwardPDF S φ f y = 0 := by
  rw [monotonePushforwardPDF_def, ite_eq_right hy]

private lemma injOn_of_strictMonoOrAnti {S : Set ℝ} {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S) : InjOn φ S :=
  hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn

private lemma continuousOn_of_differentiableAt {S : Set ℝ} {φ : ℝ → ℝ}
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) : ContinuousOn φ S :=
  fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt

private lemma measurable_indicator_of_differentiableAt {S : Set ℝ} {φ : ℝ → ℝ}
    (hS : MeasurableSet S) (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) :
    Measurable (S.indicator φ) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact ContinuousOn.measurable_piecewise (continuousOn_of_differentiableAt hdiff)
    continuous_zero.continuousOn hS

private lemma monotonePushforwardPDF_apply_image {S : Set ℝ} {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    monotonePushforwardPDF S φ f (φ x) = f x / |deriv φ x| := by
  rw [monotonePushforwardPDF_of_mem (mem_image_of_mem φ hx),
    (injOn_of_strictMonoOrAnti hmono).leftInvOn_invFunOn hx]

/-- The image `φ '' S` of a measurable set `S ⊆ ℝ` under a map `φ` that is strictly monotone or
strictly antitone on `S` and differentiable at every point of `S` is Borel measurable. -/
theorem measurableSet_image_of_strictMonoOrAnti {S : Set ℝ} {φ : ℝ → ℝ}
    (hS : MeasurableSet S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) :
    MeasurableSet (φ '' S) :=
  hS.image_of_continuousOn_injOn (continuousOn_of_differentiableAt hdiff)
    (injOn_of_strictMonoOrAnti hmono)

private lemma measurable_indicator_invFunOn {S : Set ℝ} {φ : ℝ → ℝ}
    (hS : MeasurableSet S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) :
    Measurable ((φ '' S).indicator (Function.invFunOn φ S)) := by
  have hinj : InjOn φ S := injOn_of_strictMonoOrAnti hmono
  have hcont : ContinuousOn φ S := continuousOn_of_differentiableAt hdiff
  have hφS : MeasurableSet (φ '' S) := measurableSet_image_of_strictMonoOrAnti hS hmono hdiff
  intro A hA
  have hpre : ((φ '' S).indicator (Function.invFunOn φ S)) ⁻¹' A =
      φ '' (S ∩ A) ∪ ((φ '' S)ᶜ ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' A) := by
    ext y
    by_cases hy : y ∈ φ '' S
    · rw [mem_preimage, Set.indicator_of_mem hy]
      refine ⟨fun hmemA ↦ Or.inl ⟨Function.invFunOn φ S y,
        ⟨Function.invFunOn_mem hy, hmemA⟩, Function.invFunOn_eq hy⟩, ?_⟩
      rintro (⟨x, ⟨hxS, hxA⟩, rfl⟩ | ⟨hyc, -⟩)
      · rwa [hinj.leftInvOn_invFunOn hxS]
      · exact absurd hy hyc
    · have hy_sub : y ∉ φ '' (S ∩ A) := fun ⟨x, hx, hxy⟩ ↦ hy ⟨x, hx.1, hxy⟩
      rw [mem_preimage, Set.indicator_of_notMem hy]
      simp [hy, hy_sub]
  rw [hpre]
  exact ((hS.inter hA).image_of_continuousOn_injOn (hcont.mono inter_subset_left)
    (hinj.mono inter_subset_left)).union (hφS.compl.inter (measurable_const hA))

private lemma volume_image_eq_zero_of_subset {S M : Set ℝ} {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x)
    (hM_meas : MeasurableSet M) (hMS : M ⊆ S) (hM0 : volume M = 0) :
    volume (φ '' M) = 0 := by
  have hinj : InjOn φ M := (injOn_of_strictMonoOrAnti hmono).mono hMS
  have hderivM : ∀ x ∈ M, HasDerivWithinAt φ (deriv φ x) M x :=
    fun x hx ↦ (hdiff x (hMS hx)).hasDerivAt.hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := (1 : ℝ → ℝ≥0∞)) hM_meas hderivM hinj
  rw [Measure.restrict_eq_zero.mpr hM0, withDensity_zero_left, Measure.map_zero,
    withDensity_one] at hcov
  exact Measure.restrict_eq_zero.mp hcov.symm

/-- Pushing `densityMeasure f` forward along `φ` yields
`densityMeasure (monotonePushforwardPDF S φ f)` whenever `f` is supported on `S` and `φ` is strictly
monotone or antitone on `S` with nonvanishing derivative on `S`. -/
theorem densityMeasure_map_eq_monotonePushforwardPDF {f φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0) :
    (densityMeasure f).map φ = densityMeasure (monotonePushforwardPDF S φ f) := by
  have hinj : InjOn φ S := injOn_of_strictMonoOrAnti hmono
  have hφS_meas : MeasurableSet (φ '' S) :=
    measurableSet_image_of_strictMonoOrAnti hf.measurableSet hmono hdiff
  set w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (monotonePushforwardPDF S φ f y)
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := w) hf.measurableSet
    (fun x hx ↦ (hdiff x hx).hasDerivAt.hasDerivWithinAt) hinj
  have hlhs : (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal |deriv φ x| * w (φ x)) =
      densityMeasure f := by
    rw [hf.densityMeasure_eq_restrict_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hf.measurableSet] with x hx
    dsimp only [w]
    rw [monotonePushforwardPDF_apply_image hmono f hx, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_div_cancel₀ _ (abs_ne_zero.mpr (hderiv x hx))]
  have hrhs : (volume.restrict (φ '' S)).withDensity w =
      densityMeasure (monotonePushforwardPDF S φ f) := by
    rw [densityMeasure_def, ← restrict_withDensity hφS_meas]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    change (volume.withDensity w) (φ '' S)ᶜ = 0
    rw [withDensity_apply _ hφS_meas.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [EventuallyEq, ae_restrict_iff' hφS_meas.compl]
    exact ae_of_all _ fun y hy ↦ by simp [w, monotonePushforwardPDF_of_notMem hy]
  rw [← hlhs, hcov, hrhs]

/-- Pushing `densityMeasure f` forward along `S.indicator φ` yields
`densityMeasure (monotonePushforwardPDF S φ f)` whenever `f` is supported on `S` and `φ` is strictly
monotone or antitone on `S` with nonvanishing derivative on `S`. -/
theorem densityMeasure_map_indicator_eq_monotonePushforwardPDF {f φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0) :
    (densityMeasure f).map (S.indicator φ) = densityMeasure (monotonePushforwardPDF S φ f) := by
  have hind : (S.indicator φ : ℝ → ℝ) =ᵐ[densityMeasure f] φ := by
    filter_upwards [hf.ae_mem_densityMeasure] with x hx
    exact Set.indicator_of_mem hx φ
  rw [Measure.map_congr hind, densityMeasure_map_eq_monotonePushforwardPDF hf hmono hdiff hderiv]

private lemma aemeasurable_monotonePushforwardPDF {f φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) :
    AEMeasurable (monotonePushforwardPDF S φ f) volume := by
  have hφS_meas : MeasurableSet (φ '' S) :=
    measurableSet_image_of_strictMonoOrAnti hf.measurableSet hmono hdiff
  have hψ_meas : Measurable ((φ '' S).indicator (Function.invFunOn φ S)) :=
    measurable_indicator_invFunOn hf.measurableSet hmono hdiff
  let f₀ : ℝ → ℝ := hf.aemeasurable.mk f
  let m₀ : ℝ → ℝ :=
    (φ '' S).indicator fun y ↦
      f₀ ((φ '' S).indicator (Function.invFunOn φ S) y) /
        |deriv φ ((φ '' S).indicator (Function.invFunOn φ S) y)|
  have hm₀_meas : Measurable m₀ :=
    ((hf.aemeasurable.measurable_mk.comp hψ_meas).div
      (continuous_abs.measurable.comp ((measurable_deriv φ).comp hψ_meas))).indicator hφS_meas
  let M : Set ℝ := toMeasurable volume {x | f x ≠ f₀ x} ∩ S
  have hM_meas : MeasurableSet M := (measurableSet_toMeasurable _ _).inter hf.measurableSet
  have hM0 : volume M = 0 := measure_mono_null inter_subset_left <| by
    rw [measure_toMeasurable]
    exact ae_iff.mp hf.aemeasurable.ae_eq_mk
  have hφM0 : volume (φ '' M) = 0 :=
    volume_image_eq_zero_of_subset hmono hdiff hM_meas inter_subset_right hM0
  refine hm₀_meas.aemeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr hφM0] with y hy_notM
  dsimp only [m₀]
  by_cases hy : y ∈ φ '' S
  · rw [Set.indicator_of_mem hy, monotonePushforwardPDF_of_mem hy,
      Set.indicator_of_mem hy]
    have hxS : Function.invFunOn φ S y ∈ S := Function.invFunOn_mem hy
    have hφx : φ (Function.invFunOn φ S y) = y := Function.invFunOn_eq hy
    have hx_not_to : Function.invFunOn φ S y ∉ toMeasurable volume {x | f x ≠ f₀ x} :=
      fun hto ↦ hy_notM ⟨Function.invFunOn φ S y, ⟨hto, hxS⟩, hφx⟩
    have hfx : f (Function.invFunOn φ S y) = f₀ (Function.invFunOn φ S y) := by
      by_contra hne
      exact hx_not_to (subset_toMeasurable volume {x | f x ≠ f₀ x} hne)
    rw [hfx]
  · rw [Set.indicator_of_notMem hy, monotonePushforwardPDF_of_notMem hy]

/-- If `f` is a supported PDF on `S` and `φ` is strictly monotone or antitone on `S` and
differentiable on `S` with nonvanishing derivative, then `monotonePushforwardPDF S φ f` is a
supported PDF on `φ '' S`. -/
theorem isSupportedPDF_monotonePushforwardPDF {f φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0) :
    IsSupportedPDF (monotonePushforwardPDF S φ f) (φ '' S) := by
  have hφS_meas : MeasurableSet (φ '' S) :=
    measurableSet_image_of_strictMonoOrAnti hf.measurableSet hmono hdiff
  have hind_meas : Measurable (S.indicator φ) :=
    measurable_indicator_of_differentiableAt hf.measurableSet hdiff
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure (monotonePushforwardPDF S φ f)) := by
    rw [← densityMeasure_map_indicator_eq_monotonePushforwardPDF hf hmono hdiff hderiv]
    exact ⟨by rw [Measure.map_apply hind_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have ham : AEMeasurable (monotonePushforwardPDF S φ f) volume :=
    aemeasurable_monotonePushforwardPDF hf hmono hdiff
  have hnn : ∀ y, 0 ≤ monotonePushforwardPDF S φ f y := fun y ↦ by
    by_cases hy : y ∈ φ '' S
    · rw [monotonePushforwardPDF_of_mem hy]
      exact div_nonneg (hf.isProbabilityDensity.nonneg _) (abs_nonneg _)
    · rw [monotonePushforwardPDF_of_notMem hy]
  have hprob : IsProbabilityDensity (monotonePushforwardPDF S φ f) :=
    isProbabilityDensity_of_isProbabilityMeasure_densityMeasure ham hnn
  let M : Set ℝ := toMeasurable volume {x | ¬ (x ∈ S ↔ 0 < f x)} ∩ S
  have hM_meas : MeasurableSet M := (measurableSet_toMeasurable _ _).inter hf.measurableSet
  have hM0 : volume M = 0 := measure_mono_null inter_subset_left <| by
    rw [measure_toMeasurable]
    exact ae_iff.mp hf.ae_mem_iff_pos
  have hφM0 : volume (φ '' M) = 0 :=
    volume_image_eq_zero_of_subset hmono hdiff hM_meas inter_subset_right hM0
  refine isSupportedPDF_iff.mpr ⟨hφS_meas, hprob, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hφM0] with y hy_notM
  by_cases hy : y ∈ φ '' S
  · rw [monotonePushforwardPDF_of_mem hy]
    have hxS : Function.invFunOn φ S y ∈ S := Function.invFunOn_mem hy
    have hφx : φ (Function.invFunOn φ S y) = y := Function.invFunOn_eq hy
    have hx_iff : Function.invFunOn φ S y ∈ S ↔ 0 < f (Function.invFunOn φ S y) := by
      by_contra hnot
      exact hy_notM ⟨Function.invFunOn φ S y,
        ⟨subset_toMeasurable volume {x | ¬ (x ∈ S ↔ 0 < f x)} hnot, hxS⟩, hφx⟩
    have hf_pos : 0 < f (Function.invFunOn φ S y) := hx_iff.mp hxS
    have hd_pos : 0 < |deriv φ (Function.invFunOn φ S y)| := abs_pos.mpr (hderiv _ hxS)
    exact ⟨fun _ ↦ div_pos hf_pos hd_pos, fun _ ↦ hy⟩
  · rw [monotonePushforwardPDF_of_notMem hy]
    exact ⟨fun h ↦ absurd h hy, fun h ↦ absurd h (lt_irrefl 0)⟩

/-- If `X` has law `densityMeasure f` for `IsSupportedPDF f S` and `φ` is strictly monotone or
antitone and differentiable with nonzero derivative on `S`, then `φ ∘ X` has law
`densityMeasure (monotonePushforwardPDF S φ f)`. -/
theorem hasLaw_monotonePushforwardPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hX : HasLaw X (densityMeasure f) P)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0) :
    HasLaw (fun ω ↦ φ (X ω)) (densityMeasure (monotonePushforwardPDF S φ f)) P := by
  have hind_meas : Measurable (S.indicator φ) :=
    measurable_indicator_of_differentiableAt hf.measurableSet hdiff
  have hae : (fun ω ↦ S.indicator φ (X ω)) =ᵐ[P] fun ω ↦ φ (X ω) := by
    filter_upwards [hf.ae_mem_of_hasLaw hX] with ω hω
    exact Set.indicator_of_mem hω φ
  refine ⟨(hind_meas.comp_aemeasurable hX.aemeasurable).congr hae, ?_⟩
  rw [← Measure.map_congr hae,
    show (fun ω ↦ S.indicator φ (X ω)) = S.indicator φ ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hind_meas.aemeasurable hX.aemeasurable, hX.map_eq,
    densityMeasure_map_indicator_eq_monotonePushforwardPDF hf hmono hdiff hderiv]

/-- Any almost everywhere measurable, almost everywhere nonnegative density `g_tilde` of `φ ∘ Y`
agrees `volume`-almost everywhere with `monotonePushforwardPDF S φ g`. -/
theorem ae_eq_monotonePushforwardPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {g g_tilde φ : ℝ → ℝ} {S : Set ℝ}
    (hg : IsSupportedPDF g S) (hY : HasLaw Y (densityMeasure g) P)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ φ (Y ω)) (densityMeasure g_tilde) P) :
    g_tilde =ᵐ[volume] monotonePushforwardPDF S φ g := by
  have hg_supp := isSupportedPDF_monotonePushforwardPDF hg hmono hdiff hderiv
  have hY_canon := hasLaw_monotonePushforwardPDF hg hY hmono hdiff hderiv
  have hdm : densityMeasure g_tilde = densityMeasure (monotonePushforwardPDF S φ g) :=
    hY_tilde.map_eq.symm.trans hY_canon.map_eq
  exact (densityMeasure_eq_iff_ae_eq hg_tilde hg_supp.aemeasurable hg_tilde_nn
    (ae_of_all _ hg_supp.isProbabilityDensity.nonneg)).mp hdm

private lemma ae_comp_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} {Q : α → Prop}
    (hX : HasLaw X μ P) (hQ : ∀ᵐ x ∂μ, Q x) : ∀ᵐ ω ∂P, Q (X ω) := by
  let M : Set α := toMeasurable μ {x | ¬ Q x}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_null : μ M = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hQ
  have hPM : P (X ⁻¹' M) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hM_meas, hX.map_eq, hM_null]
  filter_upwards [compl_mem_ae_iff.mpr hPM] with ω hω
  by_contra hnot
  exact hω (subset_toMeasurable μ {x | ¬ Q x} hnot)

/-- Under common support `S` of `f` and `g` and a strictly monotone or antitone differentiable
transformation `φ` with nonvanishing derivative on `S`, any nonnegative a.e. measurable density
`g_tilde` of `φ ∘ Y` satisfies `g_tilde (φ x) = g x / |deriv φ x|` for `densityMeasure f`-almost
every `x`. -/
theorem ae_comp_eq_div_abs_deriv_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {f g g_tilde φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S) (hY : HasLaw Y (densityMeasure g) P)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ φ (Y ω)) (densityMeasure g_tilde) P) :
    ∀ᵐ x ∂densityMeasure f, g_tilde (φ x) = g x / |deriv φ x| := by
  have hf_supp := isSupportedPDF_monotonePushforwardPDF hf hmono hdiff hderiv
  have hg_ae_vol := ae_eq_monotonePushforwardPDF_of_hasLaw hg hY hmono hdiff hderiv
    hg_tilde hg_tilde_nn hY_tilde
  have hg_ae_dm : g_tilde =ᵐ[densityMeasure (monotonePushforwardPDF S φ f)]
      monotonePushforwardPDF S φ g :=
    hf_supp.ae_densityMeasure_iff.mpr (ae_restrict_of_ae hg_ae_vol)
  have hlaw_id : HasLaw (fun x ↦ φ x) (densityMeasure (monotonePushforwardPDF S φ f))
      (densityMeasure f) :=
    hasLaw_monotonePushforwardPDF hf .id hmono hdiff hderiv
  filter_upwards [hf.ae_mem_densityMeasure, ae_comp_of_hasLaw hlaw_id hg_ae_dm] with x hx hgx
  exact hgx.trans (monotonePushforwardPDF_apply_image hmono g hx)

private lemma ae_log_comp_eq_sub_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {f g g_tilde φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ φ (Y ω)) (densityMeasure g_tilde) P₂) :
    (fun ω ↦ Real.log (g_tilde (φ (X ω)))) =ᵐ[P₁]
      fun ω ↦ Real.log (g (X ω)) - Real.log |deriv φ (X ω)| := by
  have hquot_dm := ae_comp_eq_div_abs_deriv_of_hasLaw hf hg hY hmono hdiff hderiv
    hg_tilde hg_tilde_nn hY_tilde
  filter_upwards [hf.ae_mem_of_hasLaw hX, hf.ae_pos_comp_of_hasLaw hg hX,
    ae_comp_of_hasLaw hX hquot_dm] with ω hXS hg_pos hquot
  rw [hquot, Real.log_div hg_pos.ne' (abs_ne_zero.mpr (hderiv (X ω) hXS))]

/-- Transformation formula for Kerridge inaccuracy under a strictly monotone or strictly antitone
differentiable map `φ` on common support `S`:
`inaccuracy f_tilde g_tilde = inaccuracy f g + ∫ ω, log |deriv φ (X ω)| ∂P₁`. -/
theorem inaccuracy_monotone_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {f g f_tilde g_tilde φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0)
    (hf_tilde : AEMeasurable f_tilde volume) (hf_tilde_nn : 0 ≤ᵐ[volume] f_tilde)
    (hX_tilde : HasLaw (fun ω ↦ φ (X ω)) (densityMeasure f_tilde) P₁)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ φ (Y ω)) (densityMeasure g_tilde) P₂)
    (hInt_g : Integrable (fun ω ↦ Real.log (g (X ω))) P₁)
    (hInt_φ : Integrable (fun ω ↦ Real.log |deriv φ (X ω)|) P₁) :
    inaccuracy f_tilde g_tilde = inaccuracy f g + ∫ ω, Real.log |deriv φ (X ω)| ∂P₁ := by
  have hg_map_aesm :
      AEStronglyMeasurable (fun y ↦ -Real.log (g_tilde y)) (P₁.map fun ω ↦ φ (X ω)) :=
    hX_tilde.map_eq ▸
      (hg_tilde.log.neg.mono_ac (densityMeasure_absolutelyContinuous f_tilde)).aestronglyMeasurable
  have hlog_neg_ae : (fun ω ↦ -Real.log (g_tilde (φ (X ω)))) =ᵐ[P₁]
      fun ω ↦ -Real.log (g (X ω)) + Real.log |deriv φ (X ω)| := by
    filter_upwards [ae_log_comp_eq_sub_of_hasLaw hf hg hX hY hmono hdiff hderiv
      hg_tilde hg_tilde_nn hY_tilde] with ω hω
    linarith
  have hInt_neg_g : Integrable (fun ω ↦ -Real.log (g (X ω))) P₁ := hInt_g.neg
  rw [inaccuracy_eq_integral_densityMeasure g_tilde hf_tilde hf_tilde_nn,
    ← hX_tilde.map_eq, integral_map hX_tilde.aemeasurable hg_map_aesm,
    integral_congr_ae hlog_neg_ae, integral_add hInt_neg_g hInt_φ,
    integral_neg_log_comp_eq_inaccuracy hf.isProbabilityDensity hg.aemeasurable hX]

/-- Transformation formula for varinaccuracy under a strictly monotone or strictly antitone
differentiable map `φ` on common support `S`:
`varInaccuracy f_tilde g_tilde` equals
`varInaccuracy f g + Var[log |deriv φ (X ·)|; P₁] - 2 * cov[log (g (X ·)), log |deriv φ (X ·)|; P₁]`
whenever `log (g (X ·))` and `log |deriv φ (X ·)|` belong to `L²(P₁)`. -/
theorem varInaccuracy_monotone_of_hasLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {f g f_tilde g_tilde φ : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hmono : StrictMonoOn φ S ∨ StrictAntiOn φ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hderiv : ∀ x ∈ S, deriv φ x ≠ 0)
    (hf_tilde : AEMeasurable f_tilde volume) (hf_tilde_nn : 0 ≤ᵐ[volume] f_tilde)
    (hX_tilde : HasLaw (fun ω ↦ φ (X ω)) (densityMeasure f_tilde) P₁)
    (hg_tilde : AEMeasurable g_tilde volume) (hg_tilde_nn : 0 ≤ᵐ[volume] g_tilde)
    (hY_tilde : HasLaw (fun ω ↦ φ (Y ω)) (densityMeasure g_tilde) P₂)
    (hLp_g : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P₁)
    (hLp_φ : MemLp (fun ω ↦ Real.log |deriv φ (X ω)|) 2 P₁) :
    varInaccuracy f_tilde g_tilde =
      varInaccuracy f g + Var[fun ω ↦ Real.log |deriv φ (X ω)|; P₁] -
        2 * cov[fun ω ↦ Real.log (g (X ω)), fun ω ↦ Real.log |deriv φ (X ω)|; P₁] := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure P₁ := hX.isProbabilityMeasure
  have hf_supp := isSupportedPDF_monotonePushforwardPDF hf hmono hdiff hderiv
  have hf_ae := ae_eq_monotonePushforwardPDF_of_hasLaw hf hX hmono hdiff hderiv
    hf_tilde hf_tilde_nn hX_tilde
  have hg_ae := ae_eq_monotonePushforwardPDF_of_hasLaw hg hY hmono hdiff hderiv
    hg_tilde hg_tilde_nn hY_tilde
  have hX_canon := hasLaw_monotonePushforwardPDF hf hX hmono hdiff hderiv
  have hg_supp := isSupportedPDF_monotonePushforwardPDF hg hmono hdiff hderiv
  have hlog_ae := ae_log_comp_eq_sub_of_hasLaw hf hg hX hY hmono hdiff hderiv
    hg_supp.aemeasurable (ae_of_all _ hg_supp.isProbabilityDensity.nonneg)
    (hasLaw_monotonePushforwardPDF hg hY hmono hdiff hderiv)
  rw [← varInaccuracy_congr_ae hf_supp hf_ae.symm (ae_restrict_of_ae hg_ae.symm),
    ← variance_neg_log_comp_eq_varInaccuracy hg_supp.aemeasurable hX_canon,
    variance_fun_neg, variance_congr hlog_ae, variance_fun_sub hLp_g hLp_φ,
    ← variance_fun_neg (X := fun ω ↦ Real.log (g (X ω))),
    variance_neg_log_comp_eq_varInaccuracy hg.aemeasurable hX]
  ring

/-- Concrete intended-domain nonlinear instantiation of `varInaccuracy_monotone_of_hasLaw` on
`(0, +∞)` for `X ~ Exp(1)`, `Y ~ Exp(2)`, and `φ(x) = x ^ 2`, simultaneously discharging all
regularity, support, pushforward-law, and `L²` integrability hypotheses. -/
theorem varInaccuracy_sq_exponentialPDFReal_one_two :
    varInaccuracy
        (monotonePushforwardPDF (Set.Ioi 0) (fun x ↦ x ^ 2) (exponentialPDFReal 1))
        (monotonePushforwardPDF (Set.Ioi 0) (fun x ↦ x ^ 2) (exponentialPDFReal 2)) =
      4 + Var[fun x ↦ Real.log |deriv (fun u : ℝ ↦ u ^ 2) x|; expMeasure 1] -
        2 * cov[fun x ↦ Real.log (exponentialPDFReal 2 x),
          fun x ↦ Real.log |deriv (fun u : ℝ ↦ u ^ 2) x|; expMeasure 1] := by
  have hf : IsSupportedPDF (exponentialPDFReal 1) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal zero_lt_one
  have hg : IsSupportedPDF (exponentialPDFReal 2) (Set.Ioi 0) :=
    isSupportedPDF_exponentialPDFReal zero_lt_two
  have hX : HasLaw id (densityMeasure (exponentialPDFReal 1)) (expMeasure 1) := by
    rw [densityMeasure_exponentialPDFReal]
    exact .id
  have hY : HasLaw id (densityMeasure (exponentialPDFReal 2)) (expMeasure 2) := by
    rw [densityMeasure_exponentialPDFReal]
    exact .id
  have hmono :
      StrictMonoOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi 0) ∨
        StrictAntiOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi 0) :=
    Or.inl ((pow_left_strictMonoOn₀ two_ne_zero).mono fun _ hx ↦ le_of_lt hx)
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ u ^ 2) x :=
    fun _ _ ↦ differentiableAt_pow 2
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (fun u : ℝ ↦ u ^ 2) x ≠ 0 := by
    intro x hx
    rw [deriv_pow_field 2]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 1 hx.ne')
  have hf_tilde := isSupportedPDF_monotonePushforwardPDF hf hmono hdiff hderiv
  have hg_tilde := isSupportedPDF_monotonePushforwardPDF hg hmono hdiff hderiv
  have hLp_g : MemLp (fun x ↦ Real.log (exponentialPDFReal 2 x)) 2 (expMeasure 1) := by
    rw [← densityMeasure_exponentialPDFReal,
      memLp_two_densityMeasure_iff hf.aemeasurable (ae_of_all _ hf.isProbabilityDensity.nonneg)
        hg.aemeasurable.log]
    exact integrable_log_sq_exponentialPDFReal zero_lt_one zero_lt_two
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hLp_φ : MemLp (fun x ↦ Real.log |deriv (fun u : ℝ ↦ u ^ 2) x|) 2 (expMeasure 1) := by
    have hLp_lin : MemLp (fun x ↦ Real.log 2 + Real.log x) 2 (expMeasure 1) :=
      (memLp_const (Real.log 2)).add (TauCeti.Probability.memLp_log_expMeasure zero_lt_one 2)
    refine hLp_lin.ae_eq ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [deriv_pow_field 2, Nat.cast_ofNat, pow_one, abs_of_pos (mul_pos zero_lt_two hx),
      Real.log_mul two_ne_zero hx.ne']
  rw [varInaccuracy_monotone_of_hasLaw hf hg hX hY hmono hdiff hderiv
      hf_tilde.aemeasurable (ae_of_all _ hf_tilde.isProbabilityDensity.nonneg)
      (hasLaw_monotonePushforwardPDF hf hX hmono hdiff hderiv)
      hg_tilde.aemeasurable (ae_of_all _ hg_tilde.isProbabilityDensity.nonneg)
      (hasLaw_monotonePushforwardPDF hg hY hmono hdiff hderiv)
      hLp_g hLp_φ,
    varInaccuracy_exponentialPDFReal_one_two]
  rfl

/-! ### 5. Characterization of zero varinaccuracy by uniformity -/

/-- Density-measure characterization of zero varinaccuracy: for supported PDFs `f` and `g` on common
support `S` with `log g ∈ L²(densityMeasure f)`, `varInaccuracy f g = 0` if and only if
`densityMeasure g` coincides with the uniform conditional Lebesgue measure `volume[|S]`. -/
theorem varInaccuracy_eq_zero_iff_densityMeasure_eq_cond {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f)) :
    varInaccuracy f g = 0 ↔ densityMeasure g = volume[|S] := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  constructor
  · intro hzero
    rw [varInaccuracy_eq_variance_log] at hzero
    set c : ℝ := ∫ x, Real.log (g x) ∂densityMeasure f
    have hlog_dm : ∀ᵐ x ∂densityMeasure f, Real.log (g x) = c :=
      ae_eq_integral_of_variance_eq_zero hLp hzero
    have hlog_S : ∀ᵐ x ∂volume.restrict S, Real.log (g x) = c :=
      hf.ae_densityMeasure_iff.mp hlog_dm
    have hg_const : g =ᵐ[volume.restrict S] fun _ ↦ Real.exp c := by
      filter_upwards [hg.ae_pos_restrict, hlog_S] with x hgx hlogx
      rw [← Real.exp_log hgx, hlogx]
    have hdm_smul : densityMeasure g = ENNReal.ofReal (Real.exp c) • volume.restrict S := by
      rw [hg.densityMeasure_eq_restrict_withDensity,
        withDensity_congr_ae (hg_const.mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
        withDensity_const]
    have hmass : ENNReal.ofReal (Real.exp c) * volume S = 1 := by
      have huniv : densityMeasure g Set.univ = 1 := measure_univ
      rw [hdm_smul, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at huniv
      exact huniv
    have hvol_ne_zero : volume S ≠ 0 := fun h0 ↦ by simp [h0] at hmass
    have hvol_ne_top : volume S ≠ ∞ := fun htop ↦ by
      have hpos : ENNReal.ofReal (Real.exp c) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos c)).ne'
      simp [htop, ENNReal.mul_top hpos] at hmass
    have hc_inv : ENNReal.ofReal (Real.exp c) = (volume S)⁻¹ := by
      calc ENNReal.ofReal (Real.exp c)
          = ENNReal.ofReal (Real.exp c) * (volume S * (volume S)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hvol_ne_zero hvol_ne_top, mul_one]
        _ = (ENNReal.ofReal (Real.exp c) * volume S) * (volume S)⁻¹ := (mul_assoc _ _ _).symm
        _ = (volume S)⁻¹ := by rw [hmass, one_mul]
    rw [hdm_smul, hc_inv, ProbabilityTheory.cond]
  · intro hcond
    have huniv : (volume[|S] : Measure ℝ) Set.univ = 1 := by
      rw [← hcond]
      exact measure_univ
    have hvol_ne_zero : volume S ≠ 0 := fun h0 ↦ by simp [ProbabilityTheory.cond, h0] at huniv
    have hvol_ne_top : volume S ≠ ∞ := fun htop ↦ by simp [ProbabilityTheory.cond, htop] at huniv
    let r : ℝ := ((volume S)⁻¹).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hofReal_r : ENNReal.ofReal r = (volume S)⁻¹ :=
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hvol_ne_zero)
    have hdm_ind : densityMeasure (S.indicator fun _ ↦ r) = volume[|S] := by
      rw [densityMeasure_def]
      have hind_eq : (fun x ↦ ENNReal.ofReal (S.indicator (fun _ ↦ r) x)) =
          S.indicator (fun _ ↦ (volume S)⁻¹) := by
        ext x
        by_cases hx : x ∈ S <;> simp [hx, hofReal_r]
      rw [hind_eq, withDensity_indicator hf.measurableSet, withDensity_const,
        ProbabilityTheory.cond]
    have hg_ae : g =ᵐ[volume] S.indicator (fun _ ↦ r) :=
      (densityMeasure_eq_iff_ae_eq hg.aemeasurable
        (measurable_const.indicator hf.measurableSet).aemeasurable
        (ae_of_all _ hg.isProbabilityDensity.nonneg)
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hr_nn) x)).mp
        (hcond.trans hdm_ind.symm)
    have hg_S : g =ᵐ[volume.restrict S] fun _ ↦ r := by
      filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_mem hf.measurableSet] with x hx hxS
      exact hx.trans (Set.indicator_of_mem hxS _)
    have hlog_const : (fun x ↦ -Real.log (g x)) =ᵐ[densityMeasure f] fun _ ↦ -Real.log r := by
      filter_upwards [hf.ae_densityMeasure_iff.mpr hg_S] with x hx
      rw [hx]
    rw [varInaccuracy_def, variance_congr hlog_const]
    simpa using variance_add_const (μ := densityMeasure f) (X := 0) aestronglyMeasurable_zero
      (-Real.log r)

/-- Characterization of zero varinaccuracy by uniformity: if `X` and `Y` have densities `f` and `g`
with common support `S` and `log (g (X ·)) ∈ L²(P₁)`, then `varInaccuracy f g = 0` if and only if
`Y` is uniformly distributed on `S` (`MeasureTheory.pdf.IsUniform Y S P₂ volume`). -/
theorem varInaccuracy_eq_zero_iff_isUniform {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hX : HasLaw X (densityMeasure f) P₁) (hY : HasLaw Y (densityMeasure g) P₂)
    (hLp : MemLp (fun ω ↦ Real.log (g (X ω))) 2 P₁) :
    varInaccuracy f g = 0 ↔ MeasureTheory.pdf.IsUniform Y S P₂ volume := by
  have hLp_dm : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f) := by
    rw [memLp_two_densityMeasure_iff hf.aemeasurable (ae_of_all _ hf.isProbabilityDensity.nonneg)
      hg.aemeasurable.log]
    exact (memLp_two_comp_of_hasLaw_densityMeasure hf.aemeasurable
      (ae_of_all _ hf.isProbabilityDensity.nonneg) hg.aemeasurable.log hX).mp hLp
  rw [varInaccuracy_eq_zero_iff_densityMeasure_eq_cond hf hg hLp_dm]
  refine ⟨fun hcond ↦ ⟨hY.aemeasurable, hY.map_eq.trans hcond⟩,
    fun hu ↦ hY.map_eq.symm.trans hu.map_eq⟩

/-- On any support `S` of infinite Lebesgue measure, `varInaccuracy f g` is strictly positive for
all supported PDFs `f` and `g` on `S` with `log g ∈ L²(densityMeasure f)`. -/
theorem varInaccuracy_pos_of_volume_eq_top {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsSupportedPDF f S) (hg : IsSupportedPDF g S)
    (hLp : MemLp (fun x ↦ Real.log (g x)) 2 (densityMeasure f)) (hvol : volume S = ∞) :
    0 < varInaccuracy f g := by
  refine (varInaccuracy_nonneg f g).lt_of_ne' fun hzero ↦ ?_
  have hcond := (varInaccuracy_eq_zero_iff_densityMeasure_eq_cond hf hg hLp).mp hzero
  let _ : IsProbabilityMeasure (densityMeasure g) := hg.isProbabilityMeasure_densityMeasure
  have huniv : densityMeasure g Set.univ = 1 := measure_univ
  rw [hcond, ProbabilityTheory.cond, hvol, ENNReal.inv_top, zero_smul, FunLike.coe_zero,
    Pi.zero_apply] at huniv
  exact zero_ne_one huniv

/-- On the positive half-line `(0, +∞)`, `varInaccuracy f g` is strictly positive for all supported
PDFs `f` and `g` with Lebesgue-integrable `f * (log g)^2`. -/
theorem varInaccuracy_pos_Ioi {f g : ℝ → ℝ}
    (hf : IsSupportedPDF f (Set.Ioi 0)) (hg : IsSupportedPDF g (Set.Ioi 0))
    (hlog2 : Integrable (fun x ↦ f x * Real.log (g x) ^ 2) volume) :
    0 < varInaccuracy f g :=
  varInaccuracy_pos_of_volume_eq_top hf hg
    ((memLp_two_densityMeasure_iff hf.aemeasurable (ae_of_all _ hf.isProbabilityDensity.nonneg)
      hg.aemeasurable.log).mpr hlog2)
    Real.volume_Ioi

/-- Concrete intended-domain instantiation of `varInaccuracy_eq_zero_iff_isUniform` on `(0, 1)`
for distinct densities `powerPDFReal 2` and `uniformPDFReal 0 1`, discharging all support,
law, and `L²` hypotheses to witness both `varInaccuracy (powerPDFReal 2) (uniformPDFReal 0 1) = 0`
and `MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (Set.Ioo 0 1) (uniformMeasure 0 1) volume`. -/
theorem varInaccuracy_power_two_uniform_eq_zero :
    varInaccuracy (powerPDFReal 2) (TauCeti.Probability.uniformPDFReal 0 1) = 0 ∧
      MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (Set.Ioo 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) volume := by
  have hf : IsSupportedPDF (powerPDFReal 2) (Set.Ioo 0 1) :=
    isSupportedPDF_powerPDFReal zero_lt_two
  have hg : IsSupportedPDF (TauCeti.Probability.uniformPDFReal 0 1) (Set.Ioo 0 1) :=
    isSupportedPDF_uniformPDFReal zero_lt_one
  let _ : IsProbabilityMeasure (densityMeasure (powerPDFReal 2)) :=
    hf.isProbabilityMeasure_densityMeasure
  have hX : HasLaw (id : ℝ → ℝ) (densityMeasure (powerPDFReal 2))
      (densityMeasure (powerPDFReal 2)) := .id
  have hY : HasLaw (id : ℝ → ℝ) (densityMeasure (TauCeti.Probability.uniformPDFReal 0 1))
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [densityMeasure_uniformPDFReal]
    exact .id
  have hlog_ae :
      (fun x : ℝ ↦ Real.log (TauCeti.Probability.uniformPDFReal 0 1 x)) =ᵐ[
        densityMeasure (powerPDFReal 2)] 0 := by
    filter_upwards [hf.ae_mem_densityMeasure] with x hx
    simp [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
  have hLp :
      MemLp (fun ω : ℝ ↦ Real.log (TauCeti.Probability.uniformPDFReal 0 1 (id ω))) 2
        (densityMeasure (powerPDFReal 2)) :=
    (MemLp.zero (p := 2) (μ := densityMeasure (powerPDFReal 2))).ae_eq hlog_ae.symm
  have hunif :
      MeasureTheory.pdf.IsUniform (id : ℝ → ℝ) (Set.Ioo 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) volume := by
    refine ⟨aemeasurable_id, ?_⟩
    rw [Measure.map_id, ProbabilityTheory.cond,
      measure_congr (Ioo_ae_eq_Ioc : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc 0 1),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, TauCeti.Probability.uniformMeasure_eq_smul,
      Real.volume_Ioc]
  exact ⟨(varInaccuracy_eq_zero_iff_isUniform hf hg hX hY hLp).mpr hunif, hunif⟩

end Papers.arxiv_2106_12292
