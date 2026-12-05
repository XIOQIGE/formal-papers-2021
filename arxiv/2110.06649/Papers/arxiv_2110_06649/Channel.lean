module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   "Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks",
   arXiv:2110.06649 (v1), https://arxiv.org/abs/2110.06649, DOI:
   https://doi.org/10.1109/LWC.2022.3143498. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_06649.Geometry
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Ground-to-Satellite Channel Model and Excess Path-Gain Mixture

This module formalizes Section II.B (Ground-to-Satellite Channel Model) and
Equations (5)--(8), (11), and (13) of Al Homssi and Al-Hourani (`arXiv:2110.06649v1`).

## Main declarations

- `freeSpacePathGain`: the free-space path-gain $l(\varphi)$ (Equation (6)).
- `receivedPower`: the uplink received power $P_{\mathrm{r}} = P_{\mathrm{t}} G_{\mathrm{s}}
  G_{\mathrm{t}} l \zeta$ (Equation (5)).
- `losProb` and `nlosProb`: the LoS and NLoS probabilities $p_{\mathrm{LoS}}(\varphi)$
  (Equation (8)) and $p_{\mathrm{NLoS}}(\varphi) = 1 - p_{\mathrm{LoS}}(\varphi)$.
- `dbToLinearFactor`: the dB-to-linear conversion factor $\rho = \ln(10) / 10$.
- `excessGainDbMeasure`: the two-component Gaussian mixture measure on $\mathbb{R}$ for the
  dB-domain excess path-gain $\zeta[\mathrm{dB}]$ (Equation (7)).
- `excessGainMean`: the mean linear excess path-gain $\bar{\zeta}$ (Equation (11)), proved equal
  to $\mathbb{E}[\exp(\rho \zeta_{\mathrm{dB}})]$ under `excessGainDbMeasure`.
- `excessGainCDF`: the CDF $F_\zeta(x)$ of the linear excess path-gain (Equation (13)), proved
  equal to the probability that $\exp(\rho \zeta_{\mathrm{dB}}) \le x$ under
  `excessGainDbMeasure` for $x > 0$.

## Source correspondence

- `SatelliteOptimizationUplink.tex`, Section II.B (Ground-to-Satellite Channel Model),
  Equations (5)--(8), (11), and (13).
-/

public section

namespace Papers.arxiv_2110_06649

open Real Set MeasureTheory ProbabilityTheory

open scoped NNReal

/-! ### Free-Space Path-Gain and Received Power (Equations 5 and 6) -/

/-- The free-space path-gain $l(\varphi) = (c / (4\pi f))^2 / d(\varphi)^2$ in terms of Earth
radius $R$, altitude $h$, and Earth-centered zenith angle $\varphi$ (Equation (6)). -/
noncomputable def freeSpacePathGain (c f R h φ : ℝ) : ℝ :=
  (c / (4 * Real.pi * f)) ^ 2 / slantDistSq R h φ

lemma freeSpacePathGain_def (c f R h φ : ℝ) :
    freeSpacePathGain c f R h φ = (c / (4 * Real.pi * f)) ^ 2 / slantDistSq R h φ := by
  unfold freeSpacePathGain
  rfl

lemma freeSpacePathGain_pos {c f R h : ℝ} (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h)
    (φ : ℝ) :
    0 < freeSpacePathGain c f R h φ := by
  rw [freeSpacePathGain_def]
  exact div_pos (sq_pos_of_pos (div_pos hc (by positivity))) (slantDistSq_pos hR hh φ)

lemma freeSpacePathGain_le_zenith {c f R h : ℝ} (hR : 0 < R) (hh : 0 < h) (φ : ℝ) :
    freeSpacePathGain c f R h φ ≤ (c / (4 * Real.pi * f)) ^ 2 / h ^ 2 := by
  rw [freeSpacePathGain_def]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hh)
    (slantDistSq_ge_sq hR hh φ)

lemma continuous_freeSpacePathGain {c f R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Continuous (freeSpacePathGain c f R h) := by
  unfold freeSpacePathGain
  simp_rw [slantDistSq_def]
  refine continuous_const.div ?_ (fun φ => by
    rw [← slantDistSq_def]
    exact ne_of_gt (slantDistSq_pos hR hh φ))
  fun_prop

/-- The uplink received power $P_{\mathrm{r}} = P_{\mathrm{t}} G_{\mathrm{s}} G_{\mathrm{t}}
l \zeta$ (Equation (5)). -/
noncomputable def receivedPower (P_t G_s G_t l ζ : ℝ) : ℝ :=
  P_t * G_s * G_t * l * ζ

lemma receivedPower_def (P_t G_s G_t l ζ : ℝ) :
    receivedPower P_t G_s G_t l ζ = P_t * G_s * G_t * l * ζ := by
  unfold receivedPower
  rfl

/-! ### Line-of-Sight Probability (Equation 8) -/

/-- The line-of-sight probability $p_{\mathrm{LoS}}(\varphi) =
\exp(-\beta \sin\varphi / (\cos\varphi - \alpha))$ (Equation (8)). -/
noncomputable def losProb (β R h φ : ℝ) : ℝ :=
  Real.exp (-β * Real.sin φ / (Real.cos φ - orbitRatio R h))

lemma losProb_def (β R h φ : ℝ) :
    losProb β R h φ = Real.exp (-β * Real.sin φ / (Real.cos φ - orbitRatio R h)) := by
  unfold losProb
  rfl

/-- The non-line-of-sight probability $p_{\mathrm{NLoS}}(\varphi) = 1 - p_{\mathrm{LoS}}(\varphi)$.
-/
noncomputable def nlosProb (β R h φ : ℝ) : ℝ :=
  1 - losProb β R h φ

lemma nlosProb_def (β R h φ : ℝ) :
    nlosProb β R h φ = 1 - losProb β R h φ := by
  unfold nlosProb
  rfl

@[simp]
lemma losProb_add_nlosProb (β R h φ : ℝ) :
    losProb β R h φ + nlosProb β R h φ = 1 := by
  rw [nlosProb_def]
  ring

lemma losProb_pos (β R h φ : ℝ) :
    0 < losProb β R h φ :=
  Real.exp_pos _

lemma losProb_le_one {β R h φ : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hh : 0 < h)
    (hφ0 : 0 ≤ φ) (hφm : φ < Real.arccos (orbitRatio R h)) :
    losProb β R h φ ≤ 1 := by
  rw [losProb_def, Real.exp_le_one_iff]
  have hα := orbitRatio_pos hR hh
  have hα1 := orbitRatio_lt_one hR hh
  have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hcos_gt : orbitRatio R h < Real.cos φ := by
    have hcos_eq : orbitRatio R h = Real.cos (Real.arccos (orbitRatio R h)) :=
      (Real.cos_arccos (by linarith) (le_of_lt hα1)).symm
    rw [hcos_eq]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφm
  have hden : 0 < Real.cos φ - orbitRatio R h := sub_pos.mpr hcos_gt
  have hnum : -β * Real.sin φ ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)

lemma nlosProb_nonneg {β R h φ : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (hh : 0 < h)
    (hφ0 : 0 ≤ φ) (hφm : φ < Real.arccos (orbitRatio R h)) :
    0 ≤ nlosProb β R h φ := by
  rw [nlosProb_def]
  linarith [losProb_le_one hβ hR hh hφ0 hφm]

lemma continuousOn_losProb {β R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    ContinuousOn (losProb β R h) (Ico 0 (Real.arccos (orbitRatio R h))) := by
  unfold losProb
  refine Real.continuous_exp.comp_continuousOn ?_
  refine (continuousOn_const.mul Real.continuous_sin.continuousOn).div
    (Real.continuous_cos.continuousOn.sub continuousOn_const) ?_
  intro φ hφ
  have hα1 := orbitRatio_lt_one hR hh
  have hα0 := orbitRatio_pos hR hh
  have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (le_of_lt hα0)
  have hcos_gt : orbitRatio R h < Real.cos φ := by
    have hcos_eq : orbitRatio R h = Real.cos (Real.arccos (orbitRatio R h)) :=
      (Real.cos_arccos (by linarith) (le_of_lt hα1)).symm
    rw [hcos_eq]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ.1 (by linarith [Real.pi_pos]) hφ.2
  linarith

/-! ### Gaussian Mixture Excess Path-Gain Measure, Mean, and CDF (Equations 7, 11, and 13) -/

/-- The dB-to-linear exponent factor $\rho = \ln 10 / 10$. -/
noncomputable def dbToLinearFactor : ℝ :=
  Real.log 10 / 10

lemma dbToLinearFactor_def :
    dbToLinearFactor = Real.log 10 / 10 := by
  unfold dbToLinearFactor
  rfl

lemma dbToLinearFactor_pos : 0 < dbToLinearFactor := by
  rw [dbToLinearFactor_def]
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  linarith

/-- The two-component Gaussian mixture measure on $\mathbb{R}$ modelling $\zeta[\mathrm{dB}] \sim
p_{\mathrm{LoS}} \mathcal{N}(-\mu_{\mathrm{LoS}}, \sigma_{\mathrm{LoS}}^2) +
p_{\mathrm{NLoS}} \mathcal{N}(-\mu_{\mathrm{NLoS}}, \sigma_{\mathrm{NLoS}}^2)$
(Equation (7)). -/
noncomputable def excessGainDbMeasure
    (pLos μLos μNlos : ℝ) (σLos σNlos : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal pLos • ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2) +
    ENNReal.ofReal (1 - pLos) • ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2)

lemma excessGainDbMeasure_def
    (pLos μLos μNlos : ℝ) (σLos σNlos : ℝ≥0) :
    excessGainDbMeasure pLos μLos μNlos σLos σNlos =
      ENNReal.ofReal pLos • ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2) +
        ENNReal.ofReal (1 - pLos) • ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2) := by
  unfold excessGainDbMeasure
  rfl

lemma isProbabilityMeasure_excessGainDbMeasure
    {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos μNlos : ℝ) (σLos σNlos : ℝ≥0) :
    IsProbabilityMeasure (excessGainDbMeasure pLos μLos μNlos σLos σNlos) := by
  constructor
  rw [excessGainDbMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  norm_num

/-- Mean linear excess path-gain $\bar{\zeta}$ for the Gaussian mixture model (Equation (11)). -/
noncomputable def excessGainMean
    (pLos μLos σLos μNlos σNlos : ℝ) : ℝ :=
  pLos * Real.exp (dbToLinearFactor ^ 2 * σLos ^ 2 / 2 - dbToLinearFactor * μLos) +
    (1 - pLos) * Real.exp (dbToLinearFactor ^ 2 * σNlos ^ 2 / 2 - dbToLinearFactor * μNlos)

lemma excessGainMean_def (pLos μLos σLos μNlos σNlos : ℝ) :
    excessGainMean pLos μLos σLos μNlos σNlos =
      pLos * Real.exp (dbToLinearFactor ^ 2 * σLos ^ 2 / 2 - dbToLinearFactor * μLos) +
        (1 - pLos) *
          Real.exp (dbToLinearFactor ^ 2 * σNlos ^ 2 / 2 - dbToLinearFactor * μNlos) := by
  unfold excessGainMean
  rfl

lemma excessGainMean_pos {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos σLos μNlos σNlos : ℝ) :
    0 < excessGainMean pLos μLos σLos μNlos σNlos := by
  rw [excessGainMean_def]
  have he1 : 0 < Real.exp (dbToLinearFactor ^ 2 * σLos ^ 2 / 2 - dbToLinearFactor * μLos) :=
    Real.exp_pos _
  have he2 : 0 < Real.exp (dbToLinearFactor ^ 2 * σNlos ^ 2 / 2 - dbToLinearFactor * μNlos) :=
    Real.exp_pos _
  rcases eq_or_lt_of_le hp0 with rfl | hgt
  · nlinarith
  · have h1 :
        0 < pLos * Real.exp (dbToLinearFactor ^ 2 * σLos ^ 2 / 2 - dbToLinearFactor * μLos) :=
      mul_pos hgt he1
    have h2 : 0 ≤ (1 - pLos) *
        Real.exp (dbToLinearFactor ^ 2 * σNlos ^ 2 / 2 - dbToLinearFactor * μNlos) :=
      mul_nonneg (sub_nonneg.mpr hp1) (le_of_lt he2)
    linarith

lemma excessGainMean_continuous_of_continuous {α : Type*} [TopologicalSpace α]
    {pLos : α → ℝ} (hp : Continuous pLos) (μLos σLos μNlos σNlos : ℝ) :
    Continuous (fun a => excessGainMean (pLos a) μLos σLos μNlos σNlos) := by
  unfold excessGainMean
  fun_prop

/-- Derivation of Equation (11): the expectation $\mathbb{E}[\zeta]$ of the linear excess
path-gain $\zeta = 10^{\zeta_{\mathrm{dB}}/10} = \exp(\rho \zeta_{\mathrm{dB}})$ under the
Gaussian mixture measure `excessGainDbMeasure` equals `excessGainMean`. -/
theorem integral_linearExcessGain_eq_excessGainMean
    {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos μNlos : ℝ) (σLos σNlos : ℝ≥0) :
    (∫ z, (10 : ℝ) ^ (z / 10) ∂excessGainDbMeasure pLos μLos μNlos σLos σNlos) =
      excessGainMean pLos μLos (σLos : ℝ) μNlos (σNlos : ℝ) := by
  have hfun : (fun z : ℝ => (10 : ℝ) ^ (z / 10)) = fun z => Real.exp (dbToLinearFactor * z) := by
    ext z
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), dbToLinearFactor_def]
    congr 1
    ring
  rw [hfun, excessGainDbMeasure_def]
  have hint1 :
      Integrable (fun z => Real.exp (dbToLinearFactor * z))
        (ENNReal.ofReal pLos • ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2)) :=
    (ProbabilityTheory.integrable_exp_mul_gaussianReal dbToLinearFactor).smul_measure
      ENNReal.ofReal_ne_top
  have hint2 :
      Integrable (fun z => Real.exp (dbToLinearFactor * z))
        (ENNReal.ofReal (1 - pLos) • ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2)) :=
    (ProbabilityTheory.integrable_exp_mul_gaussianReal dbToLinearFactor).smul_measure
      ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_add_measure hint1 hint2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have hmgf1 :
      (∫ z, Real.exp (dbToLinearFactor * z) ∂ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2)) =
        Real.exp (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) := by
    have hm := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := -μLos) (v := σLos ^ 2))
      dbToLinearFactor
    rw [ProbabilityTheory.mgf] at hm
    dsimp only at hm
    convert hm using 2
    push_cast
    ring
  have hmgf2 :
      (∫ z, Real.exp (dbToLinearFactor * z)
          ∂ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2)) =
        Real.exp (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos) := by
    have hm := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := -μNlos) (v := σNlos ^ 2))
      dbToLinearFactor
    rw [ProbabilityTheory.mgf] at hm
    dsimp only at hm
    convert hm using 2
    push_cast
    ring
  rw [hmgf1, hmgf2, excessGainMean_def, smul_eq_mul, smul_eq_mul]

/-- The cumulative distribution function $F_\zeta(x)$ of the linear excess path-gain
(Equation (13)). -/
noncomputable def excessGainCDF
    (pLos μLos σLos μNlos σNlos x : ℝ) : ℝ :=
  1 / 2 +
    (pLos / 2) * TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) +
    ((1 - pLos) / 2) * TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))

lemma excessGainCDF_def (pLos μLos σLos μNlos σNlos x : ℝ) :
    excessGainCDF pLos μLos σLos μNlos σNlos x =
      1 / 2 +
        (pLos / 2) * TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) +
        ((1 - pLos) / 2) *
          TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos)) := by
  unfold excessGainCDF
  rfl

lemma excessGainCDF_nonneg {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos σLos μNlos σNlos x : ℝ) :
    0 ≤ excessGainCDF pLos μLos σLos μNlos σNlos x := by
  rw [excessGainCDF_def]
  have h1 : -1 ≤ TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) :=
    le_of_lt (TauCeti.Real.neg_one_lt_erf _)
  have h2 : -1 ≤ TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos)) :=
    le_of_lt (TauCeti.Real.neg_one_lt_erf _)
  have hm1 : -(pLos / 2) ≤ (pLos / 2) *
      TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) := by nlinarith
  have hm2 : -((1 - pLos) / 2) ≤ ((1 - pLos) / 2) *
      TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos)) := by nlinarith
  linarith

lemma excessGainCDF_le_one {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos σLos μNlos σNlos x : ℝ) :
    excessGainCDF pLos μLos σLos μNlos σNlos x ≤ 1 := by
  rw [excessGainCDF_def]
  have h1 : TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) ≤ 1 :=
    TauCeti.Real.erf_le_one _
  have h2 : TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos)) ≤ 1 :=
    TauCeti.Real.erf_le_one _
  have hm1 : (pLos / 2) *
      TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos)) ≤ pLos / 2 := by
    nlinarith
  have hm2 : ((1 - pLos) / 2) *
      TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos)) ≤
      (1 - pLos) / 2 := by nlinarith
  linarith

lemma continuousOn_excessGainCDF {α : Type*} [TopologicalSpace α]
    {pLos g : α → ℝ} {s : Set α} (hp : ContinuousOn pLos s) (hg : ContinuousOn g s)
    (hg_pos : ∀ a ∈ s, 0 < g a) (μLos σLos μNlos σNlos : ℝ) :
    ContinuousOn (fun a => excessGainCDF (pLos a) μLos σLos μNlos σNlos (g a)) s := by
  unfold excessGainCDF
  have hlog : ContinuousOn (fun a => Real.logb 10 (g a)) s := by
    refine ContinuousOn.congr (f := fun a => Real.log (g a) / Real.log 10) ?_ ?_
    · exact (Real.continuousOn_log.comp hg (fun a ha => ne_of_gt (hg_pos a ha))).div_const _
    · intro a _
      rfl
  refine (continuousOn_const.add ?_).add ?_
  · refine (hp.div_const 2).mul (TauCeti.Real.continuous_erf.comp_continuousOn ?_)
    exact ((continuousOn_const.mul hlog).add continuousOn_const).div_const _
  · refine ((continuousOn_const.sub hp).div_const 2).mul
      (TauCeti.Real.continuous_erf.comp_continuousOn ?_)
    exact ((continuousOn_const.mul hlog).add continuousOn_const).div_const _

/-- Derivation of Equation (13): for $x > 0$ and
$\sigma_{\mathrm{LoS}}, \sigma_{\mathrm{NLoS}} > 0$,
the probability $\mathbb{P}(10^{\zeta_{\mathrm{dB}}/10} \le x)$ under `excessGainDbMeasure`
equals `excessGainCDF`. -/
theorem measureReal_excessGain_le_eq_excessGainCDF
    {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    (μLos μNlos : ℝ) {σLos σNlos : ℝ≥0} (hσLos : 0 < σLos) (hσNlos : 0 < σNlos)
    {x : ℝ} (hx : 0 < x) :
    (excessGainDbMeasure pLos μLos μNlos σLos σNlos).real {z | (10 : ℝ) ^ (z / 10) ≤ x} =
      excessGainCDF pLos μLos (σLos : ℝ) μNlos (σNlos : ℝ) x := by
  have hset : {z : ℝ | (10 : ℝ) ^ (z / 10) ≤ x} = Iic (10 * Real.logb 10 x) := by
    ext z
    rw [mem_ofPred_eq, mem_Iic]
    have hlog : (10 : ℝ) ^ Real.logb 10 x = x :=
      Real.rpow_logb (by norm_num) (by norm_num) hx
    calc (10 : ℝ) ^ (z / 10) ≤ x
        ↔ (10 : ℝ) ^ (z / 10) ≤ (10 : ℝ) ^ Real.logb 10 x := by rw [hlog]
      _ ↔ z / 10 ≤ Real.logb 10 x := Real.rpow_le_rpow_left_iff (by norm_num)
      _ ↔ z ≤ 10 * Real.logb 10 x := by
        constructor <;> intro h <;> linarith
  rw [hset, Measure.real_def, excessGainDbMeasure_def]
  have hv1 : σLos ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσLos)
  have hv2 : σNlos ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσNlos)
  have hμ1 :
      (ENNReal.ofReal pLos • ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2))
          (Iic (10 * Real.logb 10 x)) =
        ENNReal.ofReal
          (pLos * ((1 +
            TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos))) / 2)) := by
    rw [smul_apply, smul_eq_mul,
      ProbabilityTheory.gaussianReal_apply_eq_integral (-μLos) hv1,
      TauCeti.Probability.integral_Iic_gaussianPDFReal (-μLos) hv1,
      ← ENNReal.ofReal_mul hp0]
    congr 2
    have hsqrt : √(2 * ((σLos ^ 2 : ℝ≥0) : ℝ)) = √2 * (σLos : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (NNReal.coe_nonneg σLos)]
    rw [hsqrt, sub_neg_eq_add]
  have hμ2 :
      (ENNReal.ofReal (1 - pLos) • ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2))
          (Iic (10 * Real.logb 10 x)) =
        ENNReal.ofReal
          ((1 - pLos) *
            ((1 + TauCeti.Real.erf
              ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))) / 2)) := by
    rw [smul_apply, smul_eq_mul,
      ProbabilityTheory.gaussianReal_apply_eq_integral (-μNlos) hv2,
      TauCeti.Probability.integral_Iic_gaussianPDFReal (-μNlos) hv2,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
    congr 2
    have hsqrt : √(2 * ((σNlos ^ 2 : ℝ≥0) : ℝ)) = √2 * (σNlos : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (NNReal.coe_nonneg σNlos)]
    rw [hsqrt, sub_neg_eq_add]
  rw [add_apply, hμ1, hμ2, ← ENNReal.ofReal_add]
  · rw [ENNReal.toReal_ofReal, excessGainCDF_def]
    · ring
    · have ha : 0 ≤
          (1 + TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos))) / 2 := by
        linarith [TauCeti.Real.neg_one_lt_erf
          ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos))]
      have hb : 0 ≤
          (1 + TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))) / 2 := by
        linarith [TauCeti.Real.neg_one_lt_erf
          ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))]
      exact add_nonneg (mul_nonneg hp0 ha) (mul_nonneg (sub_nonneg.mpr hp1) hb)
  · have ha : 0 ≤
        (1 + TauCeti.Real.erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos))) / 2 := by
      linarith [TauCeti.Real.neg_one_lt_erf ((10 * Real.logb 10 x + μLos) / (Real.sqrt 2 * σLos))]
    exact mul_nonneg hp0 ha
  · have hb : 0 ≤
        (1 + TauCeti.Real.erf ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))) / 2 := by
      linarith [TauCeti.Real.neg_one_lt_erf
        ((10 * Real.logb 10 x + μNlos) / (Real.sqrt 2 * σNlos))]
    exact mul_nonneg (sub_nonneg.mpr hp1) hb

end Papers.arxiv_2110_06649
