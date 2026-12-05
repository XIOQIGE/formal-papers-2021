module

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2108_05091.ActiveFaultDiagnosis
public import Papers.arxiv_2108_05091.AmbiguityBox
public import Papers.arxiv_2108_05091.PiecewiseRollout
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three-Tank Benchmark System for Distributionally Robust Active Fault Diagnosis

Analytical nonlinear benchmark model, physical constants and constraints, uniform initial-level
distributions, nominal (Table I) and true (Table II) Gaussian uncertain parameter laws, fault
modes (Faultless, Fault A multiplicative actuator fault, Fault B Tank-2 circular leak), total
liquid mass-balance conservation, non-vacuity zero and strictly positive interior steady-state
trajectory witnesses on $[0, 3000]$, noisy Tank-3 Gaussian output laws, $100\ \mathrm{s}$
piecewise-constant sampling schedules, and KKT-certified Cases `(C1)` and `(C2)` overlap bounds,
formalizing Section IV (`Tables I–II`, ``, Cases `(C1)`–`(C2)`) of Ioannis
Tzortzis and Marios M. Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain
Systems: A Distributionally Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `torricelliFlow`, `continuous_torricelliFlow`, `strictMono_torricelliFlow`: signed Torricelli
  orifice flow law $\mathrm{sign}(z)\sqrt{2 g |z|}$ with global continuity and strict
  monotonicity.
- `threeTankArea`, `threeTankPipeArea`, `threeTankGravity`, `threeTankNoiseVar`,
  `threeTankHorizon`, `threeTankSamplePeriod`, `threeTankStateSet`, `threeTankInputSet`,
  `threeTankInitBox`, `threeTankInitBox_subset_stateSet`: physical parameters, constraint regions
  $\mathcal{X} = [0, 0.75]^3$ and $\mathcal{U} = [0, 10^{-4}]^2$, and initial box $[0, 0.15]^3$.
- `threeTankInitPDF`, `threeTankInitMeasure`, `hasIndependentParamPDFs_threeTankInit`,
  `ae_mem_threeTankInitBox`: independent uniform $\mathrm{Uniform}[0, 0.15]^3$ initial tank-level
  distribution and almost-everywhere support enclosure in `threeTankStateSet`.
- `effectivePump1`, `leakFlow`, `threeTankDynamics`, `threeTankOutput`, `threeTankModelFamily`:
  three-mode nonlinear dynamics (`Faultless`, `Fault A`, `Fault B`), Tank-3 noisy measurement map,
  and `NonlinearAFDModelFamily` instantiation.
- `threeTankNominalParamMeans`, `threeTankNominalParamStdDevs`, `threeTankNominalParamMeasure`,
  `hasIndependentParamPDFs_threeTankNominal`, `threeTankTrueParamMeans`,
  `threeTankTrueParamStdDevs`, `threeTankTrueParamMeasure`, `hasIndependentParamPDFs_threeTankTrue`:
  Table I nominal and Table II true independent Gaussian parameter distributions.
- `threeTankDynamics_faultA_of_alpha_eq_one`, `threeTankDynamics_faultA_of_pump1_eq_zero`,
  `threeTankDynamics_faultB_of_radius_eq_zero`, `threeTank_massBalance_algebraic`,
  `threeTank_totalVolume_hasDerivWithinAt`, `isModelSolution_threeTank_zero_equilibrium`,
  `isModelSolution_threeTank_positive_steadyState`: exact fault-mode boundary reductions, total
  liquid mass-balance ODE identity, zero-equilibrium solution, and strictly positive interior
  steady-state solutions on $[0, 3000]$ for all three modes.
- `threeTank_output_law_eq_gaussianStdMeasure`, `threeTank_modelOutput_law_eq_gaussianStdMeasure`,
  `threeTank_pairwiseCommonArea_le_momentOverlapBound`, `threeTankMeasTimes`,
  `threeTank_piecewiseInput_mem`, `threeTank_robustAFD_algorithm_kkt_certificate`,
  `threeTank_robustAFD_chebyshev_kkt_certificate`, `threeTank_robustAFD_prior_kkt_certificate`,
  `threeTank_caseC1_zero_ambiguity`, `threeTank_caseC2_unit_ambiguity`:
  Tank-3 output Gaussian laws, $100\ \mathrm{s}$ piecewise-constant input schedules, KKT-certified
  Chebyshev and prior-domain overlap upper bounds, and Cases `(C1)` ($R = 0$) and `(C2)` ($R = 1$).

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`, Section IV):
- Figure `` and lines 350–354, 441–448: `torricelliFlow`, `threeTankArea`,
  `threeTankPipeArea`, `threeTankGravity`, `threeTankNoiseVar`, `threeTankStateSet`,
  `threeTankInputSet`, `effectivePump1`, `leakFlow`, `threeTankDynamics`, `threeTankOutput`,
  `threeTankModelFamily`, `threeTank_massBalance_algebraic`,
  `threeTank_totalVolume_hasDerivWithinAt`.
- Tables I and II (``, ``, lines 413–434, 450–452):
  `threeTankInitMeasure`, `hasIndependentParamPDFs_threeTankInit`,
  `threeTankNominalParamMeasure`, `hasIndependentParamPDFs_threeTankNominal`,
  `threeTankTrueParamMeasure`, `hasIndependentParamPDFs_threeTankTrue`.
- Cases `(C1)` and `(C2)` (`100s` sampling, $T = 3000\mathrm{s}$, lines 450–461):
  `threeTankHorizon`, `threeTankSamplePeriod`, `threeTankMeasTimes`,
  `threeTank_piecewiseInput_mem`, `isModelSolution_threeTank_zero_equilibrium`,
  `isModelSolution_threeTank_positive_steadyState`, `threeTank_robustAFD_algorithm_kkt_certificate`,
  `threeTank_robustAFD_chebyshev_kkt_certificate`, `threeTank_robustAFD_prior_kkt_certificate`,
  `threeTank_caseC1_zero_ambiguity`, `threeTank_caseC2_unit_ambiguity`.

## Formalization Notes

None (see `Papers/arxiv_2108_05091/AmbiguityBox.lean` and `README.md#formalization-notes` for
the general unconstrained vs. prior-domain TV box discussion applying to Case `(C2)`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2108_05091

/-! ### 1. Signed Torricelli Orifice Flow Law -/

section TorricelliFlow

/-- Signed Torricelli orifice flow law $\mathrm{sign}(z) \sqrt{2 g |z|}$ for head difference $z$
and gravitational acceleration $g$. -/
noncomputable def torricelliFlow (g z : ℝ) : ℝ := Real.sign z * √(2 * g * |z|)

/-- Definitional unfolding of `torricelliFlow`. -/
theorem torricelliFlow_def (g z : ℝ) : torricelliFlow g z = Real.sign z * √(2 * g * |z|) := by
  rfl

@[simp, grind =]
theorem torricelliFlow_zero (g : ℝ) : torricelliFlow g 0 = 0 := by simp [torricelliFlow_def]

@[simp, grind =]
theorem torricelliFlow_neg (g z : ℝ) : torricelliFlow g (-z) = -torricelliFlow g z := by
  rw [torricelliFlow_def, torricelliFlow_def, Real.sign_neg, abs_neg, neg_mul]

/-- For nonnegative head difference $z \ge 0$, `torricelliFlow g z = √(2 * g * z)`. -/
theorem torricelliFlow_of_nonneg (g : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    torricelliFlow g z = √(2 * g * z) := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp
  · rw [torricelliFlow_def, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

/-- For nonpositive head difference $z \le 0$, `torricelliFlow g z = -√(2 * g * (-z))`. -/
theorem torricelliFlow_of_nonpos (g : ℝ) {z : ℝ} (hz : z ≤ 0) :
    torricelliFlow g z = -√(2 * g * (-z)) := by
  have h := torricelliFlow_of_nonneg g (neg_nonneg.mpr hz)
  rw [torricelliFlow_neg] at h; linarith

/-- Continuity of `torricelliFlow g` on $\mathbb{R}$ for every $g \in \mathbb{R}$. -/
theorem continuous_torricelliFlow (g : ℝ) : Continuous (torricelliFlow g) := by
  rw [continuous_iff_continuousAt]; intro z₀
  rcases lt_trichotomy z₀ 0 with hneg | rfl | hpos
  · refine (show ContinuousAt (fun z : ℝ ↦ -√(2 * g * (-z))) z₀ by fun_prop).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with z hz
    exact (torricelliFlow_of_nonpos g hz.le).symm
  · rw [ContinuousAt, torricelliFlow_zero]
    have hrad : Continuous (fun z : ℝ ↦ √(2 * g * |z|)) := by fun_prop
    have htend_hi : Tendsto (fun z : ℝ ↦ √(2 * g * |z|)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℝ ↦ √(2 * g * |z|)) 0 := hrad.continuousAt
      rwa [ContinuousAt, abs_zero, mul_zero, Real.sqrt_zero] at hc
    have htend_lo : Tendsto (fun z : ℝ ↦ -√(2 * g * |z|)) (𝓝 0) (𝓝 0) := by
      have hn := htend_hi.neg; rwa [neg_zero] at hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lo htend_hi (fun z ↦ ?_) (fun z ↦ ?_)
    · rw [torricelliFlow_def]
      rcases Real.sign_apply_eq z with hs | hs | hs <;> rw [hs]
      · linarith
      · rw [zero_mul]; linarith [Real.sqrt_nonneg (2 * g * |z|)]
      · linarith [Real.sqrt_nonneg (2 * g * |z|)]
    · rw [torricelliFlow_def]
      rcases Real.sign_apply_eq z with hs | hs | hs <;> rw [hs]
      · linarith [Real.sqrt_nonneg (2 * g * |z|)]
      · rw [zero_mul]; exact Real.sqrt_nonneg (2 * g * |z|)
      · linarith
  · refine (show ContinuousAt (fun z : ℝ ↦ √(2 * g * z)) z₀ by fun_prop).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with z hz
    exact (torricelliFlow_of_nonneg g hz.le).symm

/-- Strict monotonicity of `torricelliFlow g` on $\mathbb{R}$ whenever $g > 0$. -/
theorem strictMono_torricelliFlow {g : ℝ} (hg : 0 < g) : StrictMono (torricelliFlow g) := by
  intro x y hxy
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b → torricelliFlow g a < torricelliFlow g b := by
    intro a b ha hab
    rw [torricelliFlow_of_nonneg g ha, torricelliFlow_of_nonneg g (ha.trans hab.le)]
    exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hab (by positivity))
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg hx hxy
  · rcases le_or_gt y 0 with hy | hy
    · have hneg := hnonneg (neg_nonneg.mpr hy) (neg_lt_neg hxy)
      rw [torricelliFlow_neg, torricelliFlow_neg] at hneg; linarith
    · have hleft : torricelliFlow g x < 0 := by
        rw [torricelliFlow_of_nonpos g hx.le]
        linarith [Real.sqrt_pos.mpr (mul_pos (by positivity : 0 < 2 * g) (neg_pos.mpr hx))]
      have hright : 0 < torricelliFlow g y := by
        rw [torricelliFlow_of_nonneg g hy.le]; exact Real.sqrt_pos.mpr (by positivity)
      exact hleft.trans hright

end TorricelliFlow

/-! ### 2. Physical Parameters, Uniform Initial Conditions, and Fault-Mode Dynamics -/

section ThreeTankBenchmark

/-- Cross-sectional area $A = 0.0154\ \mathrm{m}^2$ of each cylinder in the three-tank system. -/
noncomputable def threeTankArea : ℝ := 154 / 10000

/-- Definitional unfolding of `threeTankArea`. -/
theorem threeTankArea_def : threeTankArea = 154 / 10000 := by rfl

/-- Positivity of `threeTankArea`. -/
theorem threeTankArea_pos : 0 < threeTankArea := by norm_num [threeTankArea_def]

/-- Cross-sectional area $S_p = 5 \times 10^{-5}\ \mathrm{m}^2$ of the inter-tank connection
pipes. -/
noncomputable def threeTankPipeArea : ℝ := 5 / 100000

/-- Definitional unfolding of `threeTankPipeArea`. -/
theorem threeTankPipeArea_def : threeTankPipeArea = 5 / 100000 := by rfl

/-- Positivity of `threeTankPipeArea`. -/
theorem threeTankPipeArea_pos : 0 < threeTankPipeArea := by norm_num [threeTankPipeArea_def]

/-- Gravitational acceleration $g = 9.81\ \mathrm{m/s^2}$ in the three-tank benchmark. -/
noncomputable def threeTankGravity : ℝ := 981 / 100

/-- Definitional unfolding of `threeTankGravity`. -/
theorem threeTankGravity_def : threeTankGravity = 981 / 100 := by rfl

/-- Positivity of `threeTankGravity`. -/
theorem threeTankGravity_pos : 0 < threeTankGravity := by norm_num [threeTankGravity_def]

/-- Variance $\sigma_v^2 = 0.025$ of the zero-mean Gaussian measurement noise on Tank 3. -/
noncomputable def threeTankNoiseVar : ℝ := 25 / 1000

/-- Definitional unfolding of `threeTankNoiseVar`. -/
theorem threeTankNoiseVar_def : threeTankNoiseVar = 25 / 1000 := by rfl

/-- Positivity of `threeTankNoiseVar`. -/
theorem threeTankNoiseVar_pos : 0 < threeTankNoiseVar := by norm_num [threeTankNoiseVar_def]

/-- Simulation time horizon $T = 3000\ \mathrm{s}$ in Section IV. -/
noncomputable def threeTankHorizon : ℝ := 3000

/-- Definitional unfolding of `threeTankHorizon`. -/
theorem threeTankHorizon_def : threeTankHorizon = 3000 := by rfl

/-- Positivity of `threeTankHorizon`. -/
theorem threeTankHorizon_pos : 0 < threeTankHorizon := by norm_num [threeTankHorizon_def]

/-- Measurement sampling period $100\ \mathrm{s}$ in Section IV Cases `(C1)` and `(C2)`. -/
noncomputable def threeTankSamplePeriod : ℝ := 100

/-- Definitional unfolding of `threeTankSamplePeriod`. -/
theorem threeTankSamplePeriod_def : threeTankSamplePeriod = 100 := by rfl

/-- Positivity of `threeTankSamplePeriod`. -/
theorem threeTankSamplePeriod_pos : 0 < threeTankSamplePeriod := by
  norm_num [threeTankSamplePeriod_def]

/-- Admissible liquid-level state box $\mathcal{X} = [0, 0.75]^3$ ($\mathrm{m}$) for the three
tanks. -/
def threeTankStateSet : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc 0 (3 / 4)}

/-- Definitional unfolding of `threeTankStateSet`. -/
theorem threeTankStateSet_def :
    threeTankStateSet = {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc 0 (3 / 4)} := by rfl

@[simp, grind =]
theorem mem_threeTankStateSet_iff {x : Fin 3 → ℝ} :
    x ∈ threeTankStateSet ↔ ∀ i, x i ∈ Set.Icc 0 (3 / 4) := by rfl

/-- Admissible pump flow-rate box $\mathcal{U} = [0, 10^{-4}]^2$ ($\mathrm{m^3/s}$) for pumps
$P_1$ and $P_2$. -/
def threeTankInputSet : Set (Fin 2 → ℝ) := {u : Fin 2 → ℝ | ∀ i, u i ∈ Set.Icc 0 (1 / 10000)}

/-- Definitional unfolding of `threeTankInputSet`. -/
theorem threeTankInputSet_def :
    threeTankInputSet = {u : Fin 2 → ℝ | ∀ i, u i ∈ Set.Icc 0 (1 / 10000)} := by rfl

@[simp, grind =]
theorem mem_threeTankInputSet_iff {u : Fin 2 → ℝ} :
    u ∈ threeTankInputSet ↔ ∀ i, u i ∈ Set.Icc 0 (1 / 10000) := by rfl

/-- Initial tank-level support box $[0, 0.15]^3$ ($\mathrm{m}$) in Section IV. -/
def threeTankInitBox : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc 0 (3 / 20)}

/-- Definitional unfolding of `threeTankInitBox`. -/
theorem threeTankInitBox_def :
    threeTankInitBox = {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc 0 (3 / 20)} := by rfl

@[simp, grind =]
theorem mem_threeTankInitBox_iff {x : Fin 3 → ℝ} :
    x ∈ threeTankInitBox ↔ ∀ i, x i ∈ Set.Icc 0 (3 / 20) := by rfl

/-- Every initial tank-level profile in $[0, 0.15]^3$ lies in `threeTankStateSet`
($[0, 0.75]^3$). -/
theorem threeTankInitBox_subset_stateSet : threeTankInitBox ⊆ threeTankStateSet := fun _ hx i ↦
  ⟨(hx i).1, (hx i).2.trans (by norm_num)⟩

/-- Marginal uniform probability density functions on $(0, 0.15]$ for the three initial tank
levels $x_i(0)$, $i \in \{1, 2, 3\}$. -/
noncomputable def threeTankInitPDF (_ : Fin 3) : ℝ → ℝ :=
  TauCeti.Probability.uniformPDFReal 0 (3 / 20)

/-- Definitional unfolding of `threeTankInitPDF`. -/
theorem threeTankInitPDF_def (k : Fin 3) :
    threeTankInitPDF k = TauCeti.Probability.uniformPDFReal 0 (3 / 20) := by rfl

/-- Independent product uniform law $\mathrm{Uniform}[0, 0.15]^3$ on $\mathbb{R}^3$ for the
initial tank liquid levels $x(0)$. -/
noncomputable def threeTankInitMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 (3 / 20)

/-- Definitional unfolding of `threeTankInitMeasure`. -/
theorem threeTankInitMeasure_def :
    threeTankInitMeasure =
      Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 (3 / 20) := by rfl

/-- The initial tank-level law `threeTankInitMeasure` satisfies `HasIndependentParamPDFs` on
$\mathbb{R}^3$ with densities `threeTankInitPDF`. -/
theorem hasIndependentParamPDFs_threeTankInit :
    HasIndependentParamPDFs threeTankInitMeasure id threeTankInitPDF := by
  have hprob :
      ∀ _ : Fin 3, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 20)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [hasIndependentParamPDFs_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [threeTankInitMeasure_def]
    simpa using @ProbabilityTheory.iIndepFun_pi (Fin 3) _ (fun _ ↦ ℝ) _
      (fun _ ↦ TauCeti.Probability.uniformMeasure 0 (3 / 20)) hprob
      (fun _ ↦ ℝ) _ (fun _ (z : ℝ) ↦ z) (fun _ ↦ aemeasurable_id)
  · have hfun : threeTankInitPDF k =
        Set.indicator (Set.Ioc (0 : ℝ) (3 / 20)) (fun _ ↦ (20 / 3 : ℝ)) := by
      ext z
      rw [threeTankInitPDF_def, Set.indicator_apply]
      split_ifs with hz
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hz]; norm_num
      · exact TauCeti.Probability.uniformPDFReal_of_notMem hz
    have hnn : ∀ z, 0 ≤ threeTankInitPDF k z := fun z ↦ by
      rw [hfun, Set.indicator_apply]
      split_ifs <;> norm_num
    have hint : Integrable (threeTankInitPDF k) volume := by
      rw [hfun]
      exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    have hone : ∫ z, threeTankInitPDF k z = 1 := by
      rw [hfun, MeasureTheory.integral_indicator_const (20 / 3 : ℝ) measurableSet_Ioc,
        measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      norm_num
    have hmap : threeTankInitMeasure.map (fun ω : Fin 3 → ℝ ↦ ω k) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (threeTankInitPDF k z)) := by
      have heval := (@MeasureTheory.measurePreserving_eval (Fin 3) (fun _ ↦ ℝ) _ _
        (fun _ ↦ TauCeti.Probability.uniformMeasure 0 (3 / 20)) hprob k).map_eq
      change threeTankInitMeasure.map (fun ω : Fin 3 → ℝ ↦ ω k) = _ at heval
      rw [heval, TauCeti.Probability.uniformMeasure_eq_withDensity]
      simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, threeTankInitPDF_def]
    exact ⟨TauCeti.Probability.measurable_uniformPDFReal, hnn, hint, hone, hmap⟩

/-- Almost every initial state drawn from `threeTankInitMeasure` belongs to `[0, 0.15]^3`, and
hence to `threeTankStateSet` (`[0, 0.75]^3`). -/
theorem ae_mem_threeTankInitBox :
    (∀ᵐ x ∂threeTankInitMeasure, x ∈ threeTankInitBox) ∧
      (∀ᵐ x ∂threeTankInitMeasure, x ∈ threeTankStateSet) := by
  have hprob :
      ∀ _ : Fin 3, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (3 / 20)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hcoord : ∀ k : Fin 3, ∀ᵐ x ∂threeTankInitMeasure, x k ∈ Set.Icc (0 : ℝ) (3 / 20) :=
    fun k ↦ by
      have hmp := @MeasureTheory.measurePreserving_eval (Fin 3) (fun _ ↦ ℝ) _ _
        (fun _ ↦ TauCeti.Probability.uniformMeasure 0 (3 / 20)) hprob k
      have hae := hmp.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 3 / 20))
      exact hae.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  have hbox : ∀ᵐ x ∂threeTankInitMeasure, x ∈ threeTankInitBox :=
    (ae_all_iff.mpr hcoord).mono fun _ hx ↦ mem_threeTankInitBox_iff.mpr hx
  exact ⟨hbox, hbox.mono fun _ hx ↦ threeTankInitBox_subset_stateSet hx⟩

/-- Effective inflow from pump $P_1$ across the three operation modes ($j = 0$: faultless $u_0$,
$j = 1$: multiplicative actuator fault $u_0 + (\alpha - 1) u_0$ with $\alpha = \theta_4$,
$j = 2$: faultless pump $u_0$). -/
def effectivePump1 (j : Fin 3) (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) : ℝ :=
  if j = 1 then u 0 + (θ 4 - 1) * u 0 else u 0

/-- Definitional unfolding of `effectivePump1`. -/
theorem effectivePump1_def (j : Fin 3) (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) :
    effectivePump1 j u θ = if j = 1 then u 0 + (θ 4 - 1) * u 0 else u 0 := by rfl

@[simp, grind =]
theorem effectivePump1_zero (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) : effectivePump1 0 u θ = u 0 := by
  rfl

@[simp, grind =]
theorem effectivePump1_one (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) :
    effectivePump1 1 u θ = u 0 + (θ 4 - 1) * u 0 := by rfl

@[simp, grind =]
theorem effectivePump1_two (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) : effectivePump1 2 u θ = u 0 := by
  rfl

/-- Tank-2 circular leakage outflow rate $q_f$ across the three operation modes ($j = 0, 1$: zero
leak, $j = 2$: $c_2 \pi r^2 \sqrt{2 g x_2}$ with $c_2 = \theta_1$, $r = \theta_3$, and Tank-2
level $x_1$). -/
noncomputable def leakFlow (j : Fin 3) (x : Fin 3 → ℝ) (θ : Fin 5 → ℝ) : ℝ :=
  if j = 2 then θ 1 * Real.pi * (θ 3) ^ 2 * √(2 * threeTankGravity * x 1) else 0

/-- Definitional unfolding of `leakFlow`. -/
theorem leakFlow_def (j : Fin 3) (x : Fin 3 → ℝ) (θ : Fin 5 → ℝ) :
    leakFlow j x θ =
      if j = 2 then θ 1 * Real.pi * (θ 3) ^ 2 * √(2 * threeTankGravity * x 1) else 0 := by rfl

@[simp, grind =]
theorem leakFlow_zero (x : Fin 3 → ℝ) (θ : Fin 5 → ℝ) : leakFlow 0 x θ = 0 := by rfl

@[simp, grind =]
theorem leakFlow_one (x : Fin 3 → ℝ) (θ : Fin 5 → ℝ) : leakFlow 1 x θ = 0 := by rfl

@[simp, grind =]
theorem leakFlow_two (x : Fin 3 → ℝ) (θ : Fin 5 → ℝ) :
    leakFlow 2 x θ = θ 1 * Real.pi * (θ 3) ^ 2 * √(2 * threeTankGravity * x 1) := by rfl

/-- Nonlinear state vector field $g^{[j]}(x, u, \theta)$ of the three-tank system across faultless
($j = 0$), multiplicative pump-1 fault ($j = 1$), and Tank-2 circular leak ($j = 2$) scenarios,
with parameter vector $\theta = (c_1, c_2, c_3, r, \alpha) \in \mathbb{R}^5$. -/
noncomputable def threeTankDynamics (j : Fin 3) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (θ : Fin 5 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ =>
      (-θ 0 * threeTankPipeArea * torricelliFlow threeTankGravity (x 0 - x 2) +
        effectivePump1 j u θ) / threeTankArea
  | ⟨1, _⟩ =>
      (-θ 2 * threeTankPipeArea * torricelliFlow threeTankGravity (x 1 - x 2) -
        θ 1 * threeTankPipeArea * √(2 * threeTankGravity * x 1) -
        leakFlow j x θ + u 1) / threeTankArea
  | ⟨2, _⟩ =>
      (θ 0 * threeTankPipeArea * torricelliFlow threeTankGravity (x 0 - x 2) -
        θ 2 * threeTankPipeArea * torricelliFlow threeTankGravity (x 2 - x 1)) / threeTankArea

@[simp, grind =]
theorem threeTankDynamics_zero_coord (j : Fin 3) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (θ : Fin 5 → ℝ) :
    threeTankDynamics j x u θ 0 =
      (-θ 0 * threeTankPipeArea * torricelliFlow threeTankGravity (x 0 - x 2) +
        effectivePump1 j u θ) / threeTankArea := by rfl

@[simp, grind =]
theorem threeTankDynamics_one_coord (j : Fin 3) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (θ : Fin 5 → ℝ) :
    threeTankDynamics j x u θ 1 =
      (-θ 2 * threeTankPipeArea * torricelliFlow threeTankGravity (x 1 - x 2) -
        θ 1 * threeTankPipeArea * √(2 * threeTankGravity * x 1) -
        leakFlow j x θ + u 1) / threeTankArea := by rfl

@[simp, grind =]
theorem threeTankDynamics_two_coord (j : Fin 3) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (θ : Fin 5 → ℝ) :
    threeTankDynamics j x u θ 2 =
      (θ 0 * threeTankPipeArea * torricelliFlow threeTankGravity (x 0 - x 2) -
        θ 2 * threeTankPipeArea * torricelliFlow threeTankGravity (x 2 - x 1)) /
        threeTankArea := by rfl

/-- Noisy Tank-3 liquid-level measurement map $y_0 = x_2 + v_0$. -/
def threeTankOutput (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) (i : Fin 1) : ℝ := x 2 + v i

/-- Definitional unfolding of `threeTankOutput`. -/
theorem threeTankOutput_def (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) :
    threeTankOutput x v = fun i ↦ x 2 + v i := by rfl

@[simp, grind =]
theorem threeTankOutput_apply (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) (i : Fin 1) :
    threeTankOutput x v i = x 2 + v i := by rfl

/-- Concrete instantiation of `NonlinearAFDModelFamily` ($n_f = 2$, $n_x = 3$, $n_u = 2$,
$n_\theta = 5$, $n_y = 1$, $n_v = 1$) for the three-tank benchmark system with initial tank-level
profiles `x₀`. -/
noncomputable def threeTankModelFamily (x₀ : Fin 3 → Fin 3 → ℝ) :
    NonlinearAFDModelFamily 2 3 2 5 1 1 where
  dynamics := threeTankDynamics
  output := fun _ x _ _ v ↦ threeTankOutput x v
  initState := x₀
  stateConstraint := threeTankStateSet
  inputConstraint := threeTankInputSet

@[simp, grind =]
theorem threeTankModelFamily_dynamics (x₀ : Fin 3 → Fin 3 → ℝ) :
    (threeTankModelFamily x₀).dynamics = threeTankDynamics := by rfl

@[simp, grind =]
theorem threeTankModelFamily_output (x₀ : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ)
    (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ) (v : Fin 1 → ℝ) :
    (threeTankModelFamily x₀).output j x u θ v = threeTankOutput x v := by rfl

@[simp, grind =]
theorem threeTankModelFamily_initState (x₀ : Fin 3 → Fin 3 → ℝ) :
    (threeTankModelFamily x₀).initState = x₀ := by rfl

@[simp, grind =]
theorem threeTankModelFamily_stateConstraint (x₀ : Fin 3 → Fin 3 → ℝ) :
    (threeTankModelFamily x₀).stateConstraint = threeTankStateSet := by rfl

@[simp, grind =]
theorem threeTankModelFamily_inputConstraint (x₀ : Fin 3 → Fin 3 → ℝ) :
    (threeTankModelFamily x₀).inputConstraint = threeTankInputSet := by rfl

end ThreeTankBenchmark

/-! ### 3. Table I Nominal and Table II True Uncertain Parameter Distributions -/

section ParameterDistributions

/-- Nominal Gaussian mean vector $(1, 0.8, 1, 0.002, 0.6)$ (Table I) for
$\theta = (c_1, c_2, c_3, r, \alpha)$ in the three-tank benchmark. -/
noncomputable def threeTankNominalParamMeans : Fin 5 → ℝ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 4 / 5 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 / 500 | ⟨4, _⟩ => 3 / 5

/-- Nominal Gaussian standard-deviation vector $(0.05, 0.05, 0.05, 10^{-3}, 0.02)$ corresponding
to Table I variances $(0.0025, 0.0025, 0.0025, 10^{-6}, 4 \times 10^{-4})$. -/
noncomputable def threeTankNominalParamStdDevs : Fin 5 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1 / 20 | ⟨3, _⟩ => 1 / 1000 | ⟨4, _⟩ => 1 / 50

/-- Positivity of all five nominal parameter standard deviations. -/
theorem threeTankNominalParamStdDevs_pos : ∀ k : Fin 5, 0 < threeTankNominalParamStdDevs k
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => by norm_num [threeTankNominalParamStdDevs]
  | ⟨_ + 5, hn⟩ => by omega

/-- Product Gaussian law on $\mathbb{R}^5$ for the nominal three-tank parameter vector. -/
noncomputable def threeTankNominalParamMeasure : Measure (Fin 5 → ℝ) :=
  Measure.pi fun k ↦
    gaussianStdMeasure (threeTankNominalParamMeans k) (threeTankNominalParamStdDevs k)

/-- Definitional unfolding of `threeTankNominalParamMeasure`. -/
theorem threeTankNominalParamMeasure_def :
    threeTankNominalParamMeasure =
      Measure.pi fun k ↦
        gaussianStdMeasure (threeTankNominalParamMeans k) (threeTankNominalParamStdDevs k) := by
  rfl

/-- Marginal Gaussian probability density functions for the nominal three-tank parameters. -/
noncomputable def threeTankNominalParamPDFs (k : Fin 5) : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal (threeTankNominalParamMeans k)
    (NNReal.mk (threeTankNominalParamStdDevs k ^ 2) (sq_nonneg (threeTankNominalParamStdDevs k)))

/-- Definitional unfolding of `threeTankNominalParamPDFs`. -/
theorem threeTankNominalParamPDFs_def (k : Fin 5) :
    threeTankNominalParamPDFs k =
      ProbabilityTheory.gaussianPDFReal (threeTankNominalParamMeans k)
        (NNReal.mk (threeTankNominalParamStdDevs k ^ 2)
          (sq_nonneg (threeTankNominalParamStdDevs k))) := by rfl

/-- The nominal three-tank parameter law satisfies `HasIndependentParamPDFs` on
$\Omega = \mathbb{R}^5$. -/
theorem hasIndependentParamPDFs_threeTankNominal :
    HasIndependentParamPDFs threeTankNominalParamMeasure id threeTankNominalParamPDFs :=
  hasIndependentParamPDFs_pi_gaussianStdMeasure
    threeTankNominalParamMeans threeTankNominalParamStdDevs threeTankNominalParamStdDevs_pos

/-- True Gaussian mean vector $(1, 1, 1, 0.02, 0.6)$ (Table II) for
$\theta = (c_1, c_2, c_3, r, \alpha)$ in the three-tank benchmark. -/
noncomputable def threeTankTrueParamMeans : Fin 5 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 / 50 | ⟨4, _⟩ => 3 / 5

/-- True Gaussian standard-deviation vector $(0.1, 0.1, 0.1, 10^{-3}, 0.2)$ corresponding to
Table II variances $(0.01, 0.01, 0.01, 10^{-6}, 4 \times 10^{-2})$. -/
noncomputable def threeTankTrueParamStdDevs : Fin 5 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1 / 10 | ⟨3, _⟩ => 1 / 1000 | ⟨4, _⟩ => 1 / 5

/-- Positivity of all five true parameter standard deviations. -/
theorem threeTankTrueParamStdDevs_pos : ∀ k : Fin 5, 0 < threeTankTrueParamStdDevs k
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => by norm_num [threeTankTrueParamStdDevs]
  | ⟨_ + 5, hn⟩ => by omega

/-- Product Gaussian law on $\mathbb{R}^5$ for the true three-tank parameter vector. -/
noncomputable def threeTankTrueParamMeasure : Measure (Fin 5 → ℝ) :=
  Measure.pi fun k ↦
    gaussianStdMeasure (threeTankTrueParamMeans k) (threeTankTrueParamStdDevs k)

/-- Definitional unfolding of `threeTankTrueParamMeasure`. -/
theorem threeTankTrueParamMeasure_def :
    threeTankTrueParamMeasure =
      Measure.pi fun k ↦
        gaussianStdMeasure (threeTankTrueParamMeans k) (threeTankTrueParamStdDevs k) := by rfl

/-- Marginal Gaussian probability density functions for the true three-tank parameters. -/
noncomputable def threeTankTrueParamPDFs (k : Fin 5) : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal (threeTankTrueParamMeans k)
    (NNReal.mk (threeTankTrueParamStdDevs k ^ 2) (sq_nonneg (threeTankTrueParamStdDevs k)))

/-- Definitional unfolding of `threeTankTrueParamPDFs`. -/
theorem threeTankTrueParamPDFs_def (k : Fin 5) :
    threeTankTrueParamPDFs k =
      ProbabilityTheory.gaussianPDFReal (threeTankTrueParamMeans k)
        (NNReal.mk (threeTankTrueParamStdDevs k ^ 2)
          (sq_nonneg (threeTankTrueParamStdDevs k))) := by rfl

/-- The true three-tank parameter law satisfies `HasIndependentParamPDFs` on
$\Omega = \mathbb{R}^5$. -/
theorem hasIndependentParamPDFs_threeTankTrue :
    HasIndependentParamPDFs threeTankTrueParamMeasure id threeTankTrueParamPDFs :=
  hasIndependentParamPDFs_pi_gaussianStdMeasure
    threeTankTrueParamMeans threeTankTrueParamStdDevs threeTankTrueParamStdDevs_pos

end ParameterDistributions

/-! ### 4. Fault Reductions, Mass Balance, and Positive Steady-State Witnesses -/

section FaultReductionsMassBalanceAndWitnesses

/-- Fault-A reduction at unit actuator gain: when $\alpha = \theta_4 = 1$, the multiplicative
pump-1 fault dynamics ($j = 1$) coincide identically with the faultless dynamics ($j = 0$). -/
theorem threeTankDynamics_faultA_of_alpha_eq_one (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    {θ : Fin 5 → ℝ} (hα : θ 4 = 1) :
    threeTankDynamics 1 x u θ = threeTankDynamics 0 x u θ := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | n <;> [simp [threeTankDynamics, hα]; simp [threeTankDynamics];
    simp [threeTankDynamics]; omega]

/-- Fault-A reduction at zero pump-1 inflow: when $u_0 = 0$, the multiplicative pump-1 fault
dynamics ($j = 1$) coincide identically with the faultless dynamics ($j = 0$). -/
theorem threeTankDynamics_faultA_of_pump1_eq_zero (x : Fin 3 → ℝ) {u : Fin 2 → ℝ}
    (θ : Fin 5 → ℝ) (hu0 : u 0 = 0) :
    threeTankDynamics 1 x u θ = threeTankDynamics 0 x u θ := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | n <;> [simp [threeTankDynamics, hu0]; simp [threeTankDynamics];
    simp [threeTankDynamics]; omega]

/-- Fault-B reduction at zero leak radius: when $r = \theta_3 = 0$, the Tank-2 circular leak
dynamics ($j = 2$) coincide identically with the faultless dynamics ($j = 0$). -/
theorem threeTankDynamics_faultB_of_radius_eq_zero (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    {θ : Fin 5 → ℝ} (hr : θ 3 = 0) :
    threeTankDynamics 2 x u θ = threeTankDynamics 0 x u θ := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | _ | n <;> [simp [threeTankDynamics]; simp [threeTankDynamics, hr];
    simp [threeTankDynamics]; omega]

/-- Algebraic inter-tank Torricelli cancellation and total liquid volume rate identity:
$A (\dot{x}_1 + \dot{x}_2 + \dot{x}_3) = u_1^{\mathrm{eff}} + u_2 - c_2 S_p \sqrt{2 g x_2} - q_f$.
-/
theorem threeTank_massBalance_algebraic (j : Fin 3) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (θ : Fin 5 → ℝ) :
    threeTankArea *
        (threeTankDynamics j x u θ 0 + threeTankDynamics j x u θ 1 +
          threeTankDynamics j x u θ 2) =
      effectivePump1 j u θ + u 1 -
        θ 1 * threeTankPipeArea * √(2 * threeTankGravity * x 1) - leakFlow j x θ := by
  have hA : threeTankArea ≠ 0 := threeTankArea_pos.ne'
  have hskew :
      torricelliFlow threeTankGravity (x 2 - x 1) =
        -torricelliFlow threeTankGravity (x 1 - x 2) := by
    rw [show x 2 - x 1 = -(x 1 - x 2) by ring, torricelliFlow_neg]
  rw [threeTankDynamics_zero_coord, threeTankDynamics_one_coord, threeTankDynamics_two_coord,
    hskew]
  field_simp [hA]; ring

/-- **Three-tank total liquid mass-balance law**: along any solution `x` of `threeTankModelFamily`
on $[0, T]$, the total stored liquid volume $A (x_0(t) + x_1(t) + x_2(t))$ has within-interval
derivative equal to total pump inflow minus Tank-2 nominal outlet flow and leakage outflow, with
all inter-tank Torricelli pipe flows canceling identically. -/
theorem threeTank_totalVolume_hasDerivWithinAt {x₀ : Fin 3 → Fin 3 → ℝ} {j : Fin 3}
    {T : ℝ} {u : ℝ → Fin 2 → ℝ} {θ : Fin 5 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hsol : IsModelSolution (threeTankModelFamily x₀) j T u θ x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ threeTankArea * (x s 0 + x s 1 + x s 2))
      (effectivePump1 j (u t) θ + u t 1 -
        θ 1 * threeTankPipeArea * √(2 * threeTankGravity * x t 1) - leakFlow j (x t) θ)
      (Set.Icc 0 T) t := by
  have h0 := hsol.hasDerivWithinAt ht 0
  have h1 := hsol.hasDerivWithinAt ht 1
  have h2 := hsol.hasDerivWithinAt ht 2
  have hsum :
      HasDerivWithinAt (fun s ↦ threeTankArea * (x s 0 + x s 1 + x s 2))
        (threeTankArea *
          (threeTankDynamics j (x t) (u t) θ 0 + threeTankDynamics j (x t) (u t) θ 1 +
            threeTankDynamics j (x t) (u t) θ 2))
        (Set.Icc 0 T) t := ((h0.add h1).add h2).const_mul threeTankArea
  rwa [threeTank_massBalance_algebraic] at hsum

/-- Horizon-$3000$ zero-equilibrium witness: for zero initial tank levels $x_0 = 0$, zero pump
inflows $u = 0$, and arbitrary parameter vector $\theta \in \mathbb{R}^5$, the identically zero
trajectory $x(t) = 0$ is an exact `IsModelSolution` of `threeTankModelFamily 0` on $[0, 3000]$
across all three fault scenarios $j \in \{0, 1, 2\}$. -/
theorem isModelSolution_threeTank_zero_equilibrium (j : Fin 3) (θ : Fin 5 → ℝ) :
    IsModelSolution (threeTankModelFamily 0) j threeTankHorizon 0 θ 0 := by
  rw [isModelSolution_iff]
  refine ⟨by norm_num [threeTankHorizon_def], rfl, fun _ _ ↦ ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩,
    fun _ ↦ ⟨le_rfl, by norm_num⟩⟩, fun t _ ⟨k, hk⟩ ↦ ?_⟩
  have hdyn0 : threeTankDynamics j 0 0 θ ⟨k, hk⟩ = 0 := by
    rcases k with _ | _ | _ | n
    · rcases j with ⟨_ | _ | _ | m, hm⟩ <;>
        [simp [threeTankDynamics]; simp [threeTankDynamics]; simp [threeTankDynamics]; omega]
    · rcases j with ⟨_ | _ | _ | m, hm⟩ <;>
        [simp [threeTankDynamics]; simp [threeTankDynamics]; simp [threeTankDynamics]; omega]
    · simp [threeTankDynamics]
    · omega
  rw [threeTankModelFamily_dynamics]
  change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (threeTankDynamics j 0 0 θ ⟨k, hk⟩)
    (Set.Icc 0 threeTankHorizon) t
  rw [hdyn0]
  exact hasDerivWithinAt_const t (Set.Icc 0 threeTankHorizon) (0 : ℝ)

/-- **Strictly positive interior steady-state witnesses on $[0, 3000]$**: at the Table I nominal
parameter means $\theta^* = (1, 4/5, 1, 1/500, 3/5)$ and positive interior tank levels
$x^* = (75/981, 50/981, 125/1962) \in (0, 0.15)^3 \subseteq [0, 0.75]^3$, there exist strictly
positive interior admissible constant pump controls $u^{[j]} \in (0, 10^{-4})^2$ making the
constant trajectory $x(t) = x^*$ an exact `IsModelSolution` on $[0, 3000]$ across all three
operation scenarios: faultless ($j = 0$), Fault A ($j = 1$), and Fault B ($j = 2$). -/
theorem isModelSolution_threeTank_positive_steadyState :
    let x_ss : Fin 3 → ℝ := ![75 / 981, 50 / 981, 125 / 1962]
    let u_ss : Fin 3 → Fin 2 → ℝ := fun
      | ⟨0, _⟩ => ![1 / 40000, 3 / 200000]
      | ⟨1, _⟩ => ![1 / 24000, 3 / 200000]
      | ⟨2, _⟩ => ![1 / 40000, 3 / 200000 + 4 * Real.pi / 1250000]
    (∀ i, x_ss i ∈ Set.Ioo (0 : ℝ) (3 / 20)) ∧
      x_ss ∈ threeTankInitBox ∧
      x_ss ∈ threeTankStateSet ∧
      (∀ j i, 0 < u_ss j i ∧ u_ss j i < 1 / 10000) ∧
      (∀ j, u_ss j ∈ threeTankInputSet) ∧
      (∀ j, IsModelSolution (threeTankModelFamily (fun _ ↦ x_ss)) j threeTankHorizon
        (fun _ ↦ u_ss j) threeTankNominalParamMeans (fun _ ↦ x_ss)) := by
  intro x_ss u_ss
  have hx_ioo : ∀ i, x_ss i ∈ Set.Ioo (0 : ℝ) (3 / 20) := fun i ↦ by
    fin_cases i <;> norm_num [x_ss]
  have hx_init : x_ss ∈ threeTankInitBox :=
    mem_threeTankInitBox_iff.mpr fun i ↦ ⟨(hx_ioo i).1.le, (hx_ioo i).2.le⟩
  have hx_state : x_ss ∈ threeTankStateSet := threeTankInitBox_subset_stateSet hx_init
  have hpi_gt : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hu_ioo : ∀ j i, 0 < u_ss j i ∧ u_ss j i < 1 / 10000 := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> dsimp [u_ss] <;> constructor <;> linarith
  have hu_in : ∀ j, u_ss j ∈ threeTankInputSet := fun j ↦
    mem_threeTankInputSet_iff.mpr fun i ↦ ⟨(hu_ioo j i).1.le, (hu_ioo j i).2.le⟩
  have hf02 : torricelliFlow threeTankGravity (x_ss 0 - x_ss 2) = 1 / 2 := by
    have hnn : 0 ≤ x_ss 0 - x_ss 2 := by norm_num [x_ss]
    rw [torricelliFlow_of_nonneg threeTankGravity hnn,
      show 2 * threeTankGravity * (x_ss 0 - x_ss 2) = (1 / 2) ^ 2 by
        norm_num [threeTankGravity_def, x_ss],
      Real.sqrt_sq (by norm_num)]
  have hf12 : torricelliFlow threeTankGravity (x_ss 1 - x_ss 2) = -(1 / 2) := by
    have hnp : x_ss 1 - x_ss 2 ≤ 0 := by norm_num [x_ss]
    rw [torricelliFlow_of_nonpos threeTankGravity hnp,
      show 2 * threeTankGravity * (-(x_ss 1 - x_ss 2)) = (1 / 2) ^ 2 by
        norm_num [threeTankGravity_def, x_ss],
      Real.sqrt_sq (by norm_num)]
  have hf21 : torricelliFlow threeTankGravity (x_ss 2 - x_ss 1) = 1 / 2 := by
    have hnn : 0 ≤ x_ss 2 - x_ss 1 := by norm_num [x_ss]
    rw [torricelliFlow_of_nonneg threeTankGravity hnn,
      show 2 * threeTankGravity * (x_ss 2 - x_ss 1) = (1 / 2) ^ 2 by
        norm_num [threeTankGravity_def, x_ss],
      Real.sqrt_sq (by norm_num)]
  have hsqrt1 : √(2 * threeTankGravity * x_ss 1) = 1 := by
    rw [show 2 * threeTankGravity * x_ss 1 = 1 by norm_num [threeTankGravity_def, x_ss],
      Real.sqrt_one]
  have hdyn_zero : ∀ j k, threeTankDynamics j x_ss (u_ss j) threeTankNominalParamMeans k = 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      dsimp [threeTankDynamics, effectivePump1, leakFlow, threeTankNominalParamMeans,
        threeTankPipeArea, threeTankArea, u_ss] <;>
      (try rw [hf02]) <;> (try rw [hf12]) <;> (try rw [hf21]) <;> (try rw [hsqrt1]) <;>
      norm_num
    ring
  refine ⟨hx_ioo, hx_init, hx_state, hu_ioo, hu_in, fun j ↦ ?_⟩
  rw [isModelSolution_iff]
  refine ⟨threeTankHorizon_pos.le, rfl, fun _ _ ↦ ⟨hx_state, hu_in j⟩, fun t _ k ↦ ?_⟩
  rw [threeTankModelFamily_dynamics, hdyn_zero j k]
  exact hasDerivWithinAt_const t (Set.Icc 0 threeTankHorizon) (x_ss k)

end FaultReductionsMassBalanceAndWitnesses

/-! ### 5. Tank-3 Gaussian Output Laws, Sampling Schedule, and Cases `(C1)`–`(C2)` -/

section OutputsScheduleAndCertificates

/-- Conditioned Tank-3 output law: for any Tank-3 liquid levels $x_3 : \mathrm{Fin}\,3 \to
\mathbb{R}$ and sensor noise $v : \Omega \to \mathbb{R}$ distributed as
`gaussianStdMeasure 0 √threeTankNoiseVar` under $P$, the noisy Tank-3 measurement $x_3(j) + v$ has
law `gaussianStdMeasure (x₃ j) √threeTankNoiseVar`. -/
theorem threeTank_output_law_eq_gaussianStdMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → ℝ} (hv_meas : AEMeasurable v P)
    (hv_law : P.map v = gaussianStdMeasure 0 √threeTankNoiseVar)
    (x₃ : Fin 3 → ℝ) (j : Fin 3) :
    P.map (fun ω ↦ x₃ j + v ω) = gaussianStdMeasure (x₃ j) √threeTankNoiseVar := by
  have hcomp : P.map (fun ω ↦ x₃ j + v ω) = (P.map v).map (x₃ j + ·) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_add (x₃ j)).aemeasurable hv_meas).symm
  rw [hcomp, hv_law, gaussianStdMeasure_def, gaussianStdMeasure_def,
    ProbabilityTheory.gaussianReal_map_const_add, zero_add]

/-- Model-level Tank-3 output distribution identity via `(threeTankModelFamily x₀).output`. -/
theorem threeTank_modelOutput_law_eq_gaussianStdMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → ℝ} (hv_meas : AEMeasurable v P)
    (hv_law : P.map v = gaussianStdMeasure 0 √threeTankNoiseVar)
    (x₀ : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ) (u : Fin 2 → ℝ) (θ : Fin 5 → ℝ)
    (j : Fin 3) :
    P.map (fun ω ↦ (threeTankModelFamily x₀).output j (x j) u θ (fun _ ↦ v ω) 0) =
      gaussianStdMeasure (x j 2) √threeTankNoiseVar := by
  simpa using threeTank_output_law_eq_gaussianStdMeasure hv_meas hv_law (fun i ↦ x i 2) j

/-- Closed-form moment-overlap upper bound on the three-model pairwise common area of noisy Tank-3
liquid-level measurements across the faultless, Fault-A, and Fault-B scenarios. -/
theorem threeTank_pairwiseCommonArea_le_momentOverlapBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → ℝ} (hv_meas : AEMeasurable v P)
    (hv_law : P.map v = gaussianStdMeasure 0 √threeTankNoiseVar)
    (x₃ : Fin 3 → ℝ) :
    pairwiseCommonArea (fun j : Fin 3 ↦ P.map (fun ω ↦ x₃ j + v ω)) ≤
      momentOverlapBound x₃ (fun _ ↦ √threeTankNoiseVar) := by
  have hσ : 0 < √threeTankNoiseVar := Real.sqrt_pos.mpr threeTankNoiseVar_pos
  have hmap :
      (fun j : Fin 3 ↦ P.map (fun ω ↦ x₃ j + v ω)) =
        fun j : Fin 3 ↦ gaussianStdMeasure (x₃ j) √threeTankNoiseVar := by
    ext j : 1; exact threeTank_output_law_eq_gaussianStdMeasure hv_meas hv_law x₃ j
  rw [hmap]
  exact pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound
    x₃ (fun _ ↦ √threeTankNoiseVar) (fun _ ↦ hσ)

/-- The $29$ interior $100\ \mathrm{s}$ measurement instants $100, 200, \dots, 2900\ \mathrm{s}$
partitioning the horizon $[0, 3000]$ into $30$ equal stages in Section IV Cases `(C1)` and `(C2)`.
-/
noncomputable def threeTankMeasTimes (k : Fin 29) : ℝ :=
  threeTankSamplePeriod * ((k : ℝ) + 1)

/-- Strict monotonicity of the $100\ \mathrm{s}$ measurement instants `threeTankMeasTimes`. -/
theorem strictMono_threeTankMeasTimes : StrictMono threeTankMeasTimes := fun i j hij ↦ by
  dsimp [threeTankMeasTimes]
  exact mul_lt_mul_of_pos_left
    (add_lt_add_left (Nat.cast_lt.mpr hij) 1) threeTankSamplePeriod_pos

/-- Every interior measurement instant lies in $(0, 3000)$. -/
theorem threeTankMeasTimes_mem_Ioo (k : Fin 29) :
    threeTankMeasTimes k ∈ Set.Ioo 0 threeTankHorizon := by
  dsimp [threeTankMeasTimes]
  have hk_lt : (k : ℝ) < 29 := Nat.cast_lt.mpr k.2
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [threeTankSamplePeriod_def, threeTankHorizon_def]
  exact ⟨by positivity, by linarith⟩

/-- Any $30$-stage offline schedule built from admissible stage pump controls
`uBar : Fin 30 → Fin 2 → ℝ` across the $100\ \mathrm{s}$ measurement instants stays inside
`threeTankInputSet` for all $t \in \mathbb{R}$ and is Borel measurable. -/
theorem threeTank_piecewiseInput_mem {uBar : Fin 30 → Fin 2 → ℝ}
    (hU : ∀ k, uBar k ∈ threeTankInputSet) :
    Measurable (piecewiseAFDInput threeTankMeasTimes uBar) ∧
      ∀ t : ℝ, piecewiseAFDInput threeTankMeasTimes uBar t ∈ threeTankInputSet :=
  ⟨measurable_piecewiseAFDInput threeTankMeasTimes uBar,
    piecewiseAFDInput_mem threeTankMeasTimes hU⟩

/-- End-to-end KKT-certified inner-optimization bound for the three-tank benchmark system: given
nominal Tank-3 levels $x_3 : \mathrm{Fin}\,3 \to \mathbb{R}$, ambiguity radii $R_j \ge 0$, and
enclosing intervals $[\alpha_j, \beta_j] \times [\gamma_j, \delta_j]$, there exists a box-maximizing
KKT point $(\mu^*, \sigma^*)$ whose closed-form moment bound upper-bounds the worst-case pairwise
common area across all true Gaussian Tank-3 output distributions in the ambiguity sets. -/
theorem threeTank_robustAFD_algorithm_kkt_certificate
    (x₃ R α β γ δ : Fin 3 → ℝ)
    (hR : ∀ j, 0 ≤ R j)
    (hαβ : ∀ j, α j ≤ β j) (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j)
    (hsub : ∀ j, gaussianTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j) ⊆
      Set.Icc (α j) (β j) ×ˢ Set.Icc (γ j) (δ j)) :
    ∃ μ_star σ_star lamMu sMu lamSigma sSigma : Fin 3 → ℝ,
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
      sSup ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
        {p | ∀ j, (p.1 j, p.2 j) ∈ gaussianTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j)}) ≤
        momentOverlapBound μ_star σ_star := by
  have hσ₀ : ∀ _ : Fin 3, 0 < √threeTankNoiseVar := fun _ ↦ Real.sqrt_pos.mpr threeTankNoiseVar_pos
  obtain ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt⟩ :=
    exists_isMaxOn_and_isAFDKKTPoint_afdBox α β γ δ hαβ hγ hγδ
  obtain ⟨_, _, _, _, hsup⟩ :=
    sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_sSup_afdBox
      x₃ (fun _ ↦ √threeTankNoiseVar) R α β γ δ hσ₀ hR hsub
  have hmax_sup : sSup ((fun p ↦ momentOverlapBound p.1 p.2) '' afdBox α β γ δ) ≤
      momentOverlapBound μ_star σ_star :=
    csSup_le ⟨_, ⟨(μ_star, σ_star), hmem, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)
  exact ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt, hsup.trans hmax_sup⟩

/-- **Automatic Chebyshev KKT certificate for $0 \le R_j < 1$**: on the analytical
Chebyshev–density box around nominal Tank-3 measurements $\mathcal{N}(x_3(j), \sigma_v^2)$, there
exists a KKT-certified global maximizer $(\mu^*, \sigma^*)$ upper-bounding the worst-case Gaussian
common area across the unconstrained TV ambiguity balls. -/
theorem threeTank_robustAFD_chebyshev_kkt_certificate
    (x₃ R : Fin 3 → ℝ) (hR₀ : ∀ j, 0 ≤ R j) (hR₁ : ∀ j, R j < 1) :
    let σ₀ : Fin 3 → ℝ := fun _ ↦ √threeTankNoiseVar
    let α : Fin 3 → ℝ := fun j ↦ gaussianTVLowerMu (x₃ j) (σ₀ j) (R j)
    let β : Fin 3 → ℝ := fun j ↦ gaussianTVUpperMu (x₃ j) (σ₀ j) (R j)
    let γ : Fin 3 → ℝ := fun j ↦ gaussianTVLowerSigma (σ₀ j) (R j)
    let δ : Fin 3 → ℝ := fun j ↦ gaussianTVUpperSigma (σ₀ j) (R j)
    ∃ μ_star σ_star lamMu sMu lamSigma sSigma : Fin 3 → ℝ,
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
      sSup ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) ''
        {p | ∀ j, (p.1 j, p.2 j) ∈ gaussianTVAmbiguitySet (x₃ j) (σ₀ j) (R j)}) ≤
        momentOverlapBound μ_star σ_star := by
  have hσ₀ : ∀ _ : Fin 3, 0 < √threeTankNoiseVar := fun _ ↦ Real.sqrt_pos.mpr threeTankNoiseVar_pos
  exact exists_isAFDKKTPoint_upperBound_gaussianTVAmbiguity x₃ (fun _ ↦ √threeTankNoiseVar) R
    hσ₀ hR₀ hR₁

/-- **Prior-domain KKT certificate for all $R_j \ge 0$ (including Case `(C2)`, $R_j = 1$)**: over
the Tank-3 state interval $[0, 0.75]$ with positive standard-deviation cutoff $0 < \gamma_j \le
\sqrt{\sigma_v^2} \le \delta_j$, there exists a global maximizer $(\mu^*, \sigma^*)$ on
`afdBox 0 (3 / 4) γ δ` satisfying `IsAFDKKTPoint` whose `momentOverlapBound` upper-bounds the
worst-case Gaussian pairwise common area over `gaussianPriorTVAmbiguitySet`. -/
theorem threeTank_robustAFD_prior_kkt_certificate
    (x₃ R γ δ : Fin 3 → ℝ)
    (hx₃ : ∀ j, x₃ j ∈ Set.Icc (0 : ℝ) (3 / 4))
    (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j)
    (hδ : ∀ j, √threeTankNoiseVar ≤ δ j)
    (hR : ∀ j, 0 ≤ R j) :
    let α : Fin 3 → ℝ := 0
    let β : Fin 3 → ℝ := fun _ ↦ 3 / 4
    let S := {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈
        gaussianPriorTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j) (α j) (β j) (δ j)}
    ∃ μ_star σ_star lamMu sMu lamSigma sSigma : Fin 3 → ℝ,
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
      sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
        momentOverlapBound μ_star σ_star := by
  have hσ_pos : 0 < √threeTankNoiseVar := Real.sqrt_pos.mpr threeTankNoiseVar_pos
  exact exists_isAFDKKTPoint_upperBound_gaussianPriorTVAmbiguity
    x₃ (fun _ ↦ √threeTankNoiseVar) R 0 (fun _ ↦ 3 / 4) γ δ
    hx₃ (fun j ↦ ⟨hσ_pos, hδ j⟩) hγ hγδ hR

/-- **Section IV Case `(C1)` ($R = 0$)**: under zero total-variation ambiguity, the worst-case
pairwise common area around the nominal Tank-3 output laws collapses to the nominal Gaussian
common area, bounded above by `momentOverlapBound x₃ (fun _ ↦ √threeTankNoiseVar)`. -/
theorem threeTank_caseC1_zero_ambiguity (x₃ : Fin 3 → ℝ) :
    let P₀ : Fin 3 → Measure ℝ := fun j ↦ gaussianStdMeasure (x₃ j) √threeTankNoiseVar
    worstCaseCommonArea P₀ 0 = pairwiseCommonArea P₀ ∧
      worstCaseCommonArea P₀ 0 ≤ momentOverlapBound x₃ (fun _ ↦ √threeTankNoiseVar) := by
  intro P₀
  have hσ : ∀ _ : Fin 3, 0 < √threeTankNoiseVar := fun _ ↦ Real.sqrt_pos.mpr threeTankNoiseVar_pos
  have hzero : worstCaseCommonArea P₀ 0 = pairwiseCommonArea P₀ := worstCaseCommonArea_zero P₀
  exact ⟨hzero, hzero ▸ pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound
    x₃ (fun _ ↦ √threeTankNoiseVar) hσ⟩

/-- **Section IV Case `(C2)` ($R = 1$)**: under unit total-variation ambiguity, the unconstrained
TV balls expand to $\mathbb{R} \times (0, \infty)$ with unconstrained `worstCaseCommonArea` equal
to $\binom{3}{2} = 3$, whereas restricting to the Tank-3 state box $[0, 0.75] \times (0, \delta_j]$
yields a bounded prior-domain ambiguity set certified by an explicit `IsAFDKKTPoint` global
maximizer of `momentOverlapBound`. -/
theorem threeTank_caseC2_unit_ambiguity (x₃ γ δ : Fin 3 → ℝ)
    (hx₃ : ∀ j, x₃ j ∈ Set.Icc (0 : ℝ) (3 / 4))
    (hγ : ∀ j, 0 < γ j) (hγδ : ∀ j, γ j ≤ δ j)
    (hδ : ∀ j, √threeTankNoiseVar ≤ δ j) :
    let P₀ : Fin 3 → Measure ℝ := fun j ↦ gaussianStdMeasure (x₃ j) √threeTankNoiseVar
    let R : Fin 3 → ℝ := fun _ ↦ 1
    let α : Fin 3 → ℝ := 0
    let β : Fin 3 → ℝ := fun _ ↦ 3 / 4
    let S := {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈
        gaussianPriorTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j) (α j) (β j) (δ j)}
    worstCaseCommonArea P₀ R = 3 ∧
      (∀ j, gaussianTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j) = Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ j, gaussianPriorTVAmbiguitySet (x₃ j) √threeTankNoiseVar (R j) (α j) (β j) (δ j) =
        Set.Icc (α j) (β j) ×ˢ Set.Ioc 0 (δ j)) ∧
      ∃ μ_star σ_star lamMu sMu lamSigma sSigma : Fin 3 → ℝ,
        (μ_star, σ_star) ∈ afdBox α β γ δ ∧
        IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
        IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
        sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
          momentOverlapBound μ_star σ_star := by
  intro P₀ R α β S
  have hwc : worstCaseCommonArea P₀ R = 3 := by
    change worstCaseCommonArea P₀ (fun _ ↦ 1) = 3
    rw [worstCaseCommonArea_one P₀]
    norm_num
  exact ⟨hwc, fun j ↦ gaussianTVAmbiguitySet_of_one_le le_rfl,
    fun j ↦ gaussianPriorTVAmbiguitySet_of_one_le le_rfl,
    threeTank_robustAFD_prior_kkt_certificate x₃ R γ δ hx₃ hγ hγδ hδ fun _ ↦ zero_le_one⟩

end OutputsScheduleAndCertificates

end Papers.arxiv_2108_05091
