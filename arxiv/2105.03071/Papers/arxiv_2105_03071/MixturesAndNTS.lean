module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.VarianceGamma
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Normal Variance-Mean Mixtures and Subordinated Brownian Motion

Formalization of the normal variance-mean mixture and Brownian subordination results in Section 2.1
of Piergiacomo Sabino, *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`Sabino_NCTS.tex`):
normal variance-mean mixtures (`Papers.arxiv_2105_03071.normalVarianceMeanMix`), their Gaussian
conditional distribution given the mixing variable
(`Papers.arxiv_2105_03071.condDistrib_normalVarianceMeanMix`), and subordinated Brownian motion
(`Papers.arxiv_2105_03071.subordinatedBrownianMotion`). The classical tempered stable
subordinator and Normal Tempered Stable process formalizations live in
`Papers/arxiv_2105_03071/NTSProcess.lean`.

## Main declarations

* `Papers.arxiv_2105_03071.normalVarianceMeanMix`,
  `Papers.arxiv_2105_03071.normalVarianceMeanMixKernel`,
  `Papers.arxiv_2105_03071.condDistrib_normalVarianceMeanMix`,
  `Papers.arxiv_2105_03071.condDistrib_normalVarianceMeanMix_ae`,
  `Papers.arxiv_2105_03071.condExp_normalVarianceMeanMix_indicator`,
  `Papers.arxiv_2105_03071.normalVarianceMeanMixPDF`,
  `Papers.arxiv_2105_03071.map_normalVarianceMeanMix_eq_withDensity`,
  `Papers.arxiv_2105_03071.charFun_normalVarianceMeanMix_of_hasLaw`,
  `Papers.arxiv_2105_03071.charFun_normalVarianceMeanMix`,
  `Papers.arxiv_2105_03071.unweightedNormalMixIntegrand`,
  `Papers.arxiv_2105_03071.not_integrableOn_unweightedNormalMixIntegrand`,
  `Papers.arxiv_2105_03071.integral_unweightedNormalMixIntegrand_ne_normalVarianceMeanMixPDF`,
  `Papers.arxiv_2105_03071.exists_normalVarianceMeanMix_witness`.
* `Papers.arxiv_2105_03071.subordinatedBrownianMotion`,
  `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn`,
  `Papers.arxiv_2105_03071.subordinatedBrownianMotion_eq_subordinatedProcess`,
  `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn_eq_subordinatedProcess`,
  `Papers.arxiv_2105_03071.subordinatedBrownianMotion_eq_subordinatedBrownianMotionOn`,
  `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotion`,
  `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotion_path`,
  `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotionOn_path`,
  `Papers.arxiv_2105_03071.isLevyProcessInProb_subordinatedBrownianMotion`,
  `Papers.arxiv_2105_03071.isLevyProcess_subordinatedBrownianMotion`,
  `Papers.arxiv_2105_03071.map_subordinatedBrownianMotion_eq_map_normalVarianceMeanMix`,
  `Papers.arxiv_2105_03071.HasZeroDriftSubordinatorLaw.laplace_complex_eq`,
  `Papers.arxiv_2105_03071.charFun_subordinatedBrownianMotion`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 2.1):
  * `\label{eq:nvmm}`: `Papers.arxiv_2105_03071.normalVarianceMeanMix`,
    `Papers.arxiv_2105_03071.normalVarianceMeanMixKernel`,
    `Papers.arxiv_2105_03071.condDistrib_normalVarianceMeanMix`,
    `Papers.arxiv_2105_03071.condExp_normalVarianceMeanMix_indicator`.
  * `\label{eq:pdf:nvmm}`: `Papers.arxiv_2105_03071.normalVarianceMeanMixPDF`,
    `Papers.arxiv_2105_03071.map_normalVarianceMeanMix_eq_withDensity`,
    `Papers.arxiv_2105_03071.unweightedNormalMixIntegrand`,
    `Papers.arxiv_2105_03071.not_integrableOn_unweightedNormalMixIntegrand`,
    `Papers.arxiv_2105_03071.integral_unweightedNormalMixIntegrand_ne_normalVarianceMeanMixPDF`.
  * `\label{eq:chf:nvmm}`: `Papers.arxiv_2105_03071.charFun_normalVarianceMeanMix`,
    `Papers.arxiv_2105_03071.charFun_normalVarianceMeanMix_of_hasLaw`.
  * `\label{eq:sub:bm}`: `Papers.arxiv_2105_03071.subordinatedBrownianMotion`,
    `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn`,
    `Papers.arxiv_2105_03071.subordinatedBrownianMotion_eq_subordinatedProcess`,
    `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn_eq_subordinatedProcess`,
    `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotion`,
    `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotionOn_path`,
    `Papers.arxiv_2105_03071.isLevyProcess_subordinatedBrownianMotion`,
    `Papers.arxiv_2105_03071.charFun_subordinatedBrownianMotion`.

## Formalization Notes

* In `Sabino_NCTS.tex`, the mixing density factor $f_V(v)$ is omitted from
  $\int_0^\infty (2 \pi \sigma^2 v)^{-1/2} \exp(-(x - \mu - \theta v)^2 / (2 \sigma^2 v))\,dv$;
  without $f_V(v)$, the integral diverges at infinity
  (`Papers.arxiv_2105_03071.not_integrableOn_unweightedNormalMixIntegrand`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### Part 1: Normal variance-mean mixtures -/

section NormalVarianceMeanMixture

/-- **Normal variance-mean mixture** $Y = \mu + \theta V + \sigma \sqrt{V} X$ formed from a
nonnegative mixing random variable $V$ and an independent standard Gaussian variable $X$. -/
def normalVarianceMeanMix {Ω : Type*} (μ θ σ : ℝ) (V X : Ω → ℝ) (ω : Ω) : ℝ :=
  μ + θ * V ω + σ * Real.sqrt (V ω) * X ω

/-- Defining equation for `Papers.arxiv_2105_03071.normalVarianceMeanMix`. -/
theorem normalVarianceMeanMix_def {Ω : Type*} (μ θ σ : ℝ) (V X : Ω → ℝ) :
    normalVarianceMeanMix μ θ σ V X = fun ω ↦ μ + θ * V ω + σ * Real.sqrt (V ω) * X ω := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_03071.normalVarianceMeanMix`. -/
@[simp, grind =] theorem normalVarianceMeanMix_apply {Ω : Type*} (μ θ σ : ℝ) (V X : Ω → ℝ)
    (ω : Ω) : normalVarianceMeanMix μ θ σ V X ω = μ + θ * V ω + σ * Real.sqrt (V ω) * X ω := rfl

/-- Measurability of a normal variance-mean mixture of measurable random variables. -/
@[fun_prop] theorem measurable_normalVarianceMeanMix {Ω : Type*} [MeasurableSpace Ω]
    (μ θ σ : ℝ) {V X : Ω → ℝ} (hV : Measurable V) (hX : Measurable X) :
    Measurable (normalVarianceMeanMix μ θ σ V X) := by rw [normalVarianceMeanMix_def]; fun_prop

/-- Unweighted Gaussian kernel integrand appearing when the mixing density $f_V(v)$ is omitted. -/
def unweightedNormalMixIntegrand (μ θ σ x v : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) * Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v)))

/-- Defining equation for `Papers.arxiv_2105_03071.unweightedNormalMixIntegrand`. -/
theorem unweightedNormalMixIntegrand_def (μ θ σ x v : ℝ) :
    unweightedNormalMixIntegrand μ θ σ x v =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_03071.unweightedNormalMixIntegrand`. -/
@[simp, grind =] theorem unweightedNormalMixIntegrand_apply (μ θ σ x v : ℝ) :
    unweightedNormalMixIntegrand μ θ σ x v =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) := rfl

/-- **Normal variance-mean mixture probability density function**
$f_Y(x) = \int_0^\infty (2 \pi \sigma^2 v)^{-1/2}
\exp(-(x - \mu - \theta v)^2 / (2 \sigma^2 v)) f_V(v)\,dv$. -/
def normalVarianceMeanMixPDF (μ θ σ : ℝ) (fV : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
    Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) * fV v

/-- Defining equation for `Papers.arxiv_2105_03071.normalVarianceMeanMixPDF`. -/
theorem normalVarianceMeanMixPDF_def (μ θ σ : ℝ) (fV : ℝ → ℝ) (x : ℝ) :
    normalVarianceMeanMixPDF μ θ σ fV x =
      ∫ v in Set.Ioi (0 : ℝ), (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) * fV v := rfl

private lemma gaussianReal_affine_eq {μ θ c v : ℝ} (hv : c ^ 2 = v) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ μ + θ + c * x) = gaussianReal (μ + θ) (v.toNNReal) := by
  have hcomp : (fun x : ℝ ↦ μ + θ + c * x) = (fun y : ℝ ↦ (μ + θ) + y) ∘ (fun x : ℝ ↦ c * x) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1; ext; simp [Real.coe_toNNReal _ (hv ▸ sq_nonneg c), hv]

private lemma gaussianReal_sqrt_map_eq (μ θ σ v : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ μ + θ * v + σ * Real.sqrt v * x) =
      gaussianReal (μ + θ * v) (σ ^ 2 * v).toNNReal := by
  rcases le_total 0 v with hv | hv
  · exact gaussianReal_affine_eq (by rw [mul_pow, Real.sq_sqrt hv])
  · have hsqrt : Real.sqrt v = 0 := Real.sqrt_eq_zero_of_nonpos hv
    have hnn : (σ ^ 2 * v).toNNReal = 0 :=
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hv)
    simp only [hsqrt, mul_zero, zero_mul, add_zero, hnn, gaussianReal_zero_var]
    rw [Measure.map_const, measure_univ, one_smul]

/-- **Conditional Gaussian Markov kernel of a normal variance-mean mixture** given $V = v$:
$\kappa(v, \cdot) = \mathcal{N}(\mu + \theta v, \sigma^2 v)$. -/
def normalVarianceMeanMixKernel (μ θ σ : ℝ) : Kernel ℝ ℝ where
  toFun v := gaussianReal (μ + θ * v) (σ ^ 2 * v).toNNReal
  measurable' := by
    have h1 : Measurable (fun v : ℝ ↦ μ + θ * v) := by fun_prop
    have h2 : Measurable (fun v : ℝ ↦ (σ ^ 2 * v).toNNReal) := by fun_prop
    exact measurable_gaussianReal.comp (h1.prodMk h2)

/-- Defining equation for `Papers.arxiv_2105_03071.normalVarianceMeanMixKernel`. -/
theorem normalVarianceMeanMixKernel_def (μ θ σ : ℝ) :
    (normalVarianceMeanMixKernel μ θ σ : ℝ → Measure ℝ) =
      fun v ↦ gaussianReal (μ + θ * v) (σ ^ 2 * v).toNNReal := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_03071.normalVarianceMeanMixKernel`. -/
@[simp, grind =] theorem normalVarianceMeanMixKernel_apply (μ θ σ v : ℝ) :
    normalVarianceMeanMixKernel μ θ σ v = gaussianReal (μ + θ * v) (σ ^ 2 * v).toNNReal := rfl

instance instIsMarkovKernelNormalVarianceMeanMixKernel (μ θ σ : ℝ) :
    IsMarkovKernel (normalVarianceMeanMixKernel μ θ σ) :=
  ⟨fun v ↦ by simp only [normalVarianceMeanMixKernel_apply]; infer_instance⟩

private lemma map_pair_normalVarianceMeanMix_eq_compProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ) {V X : Ω → ℝ}
    (hV : AEMeasurable V P) (hVX : IndepFun V X P) (hX : HasLaw X (gaussianReal 0 1) P) :
    Measure.map (fun ω ↦ (V ω, normalVarianceMeanMix μ θ σ V X ω)) P =
      (Measure.map V P) ⊗ₘ normalVarianceMeanMixKernel μ θ σ := by
  have hg : Measurable (fun p : ℝ × ℝ ↦ (p.1, μ + θ * p.1 + σ * Real.sqrt p.1 * p.2)) := by
    fun_prop
  have hcomp : (fun ω ↦ (V ω, normalVarianceMeanMix μ θ σ V X ω)) =
      (fun p : ℝ × ℝ ↦ (p.1, μ + θ * p.1 + σ * Real.sqrt p.1 * p.2)) ∘ (fun ω ↦ (V ω, X ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hV.prodMk hX.aemeasurable),
    hVX.map_prod_eq_prod_map_map hV hX.aemeasurable, hX.map_eq]
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
  refine lintegral_congr fun v ↦ ?_
  rw [normalVarianceMeanMixKernel_apply, ← gaussianReal_sqrt_map_eq μ θ σ v,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- **Conditional distribution of a normal variance-mean mixture given $V$** (`Sabino_NCTS.tex`
Section 2.1): if $X \sim \mathcal{N}(0, 1)$ is independent of $V$, then the conditional
distribution of $Y = \mu + \theta V + \sigma \sqrt{V} X$ given $V$ is `(P.map V)`-a.e. equal to
`normalVarianceMeanMixKernel μ θ σ` ($v \mapsto \mathcal{N}(\mu + \theta v, \sigma^2 v)$). -/
theorem condDistrib_normalVarianceMeanMix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ) {V X : Ω → ℝ}
    (hV : AEMeasurable V P) (hVX : IndepFun V X P) (hX : HasLaw X (gaussianReal 0 1) P) :
    condDistrib (normalVarianceMeanMix μ θ σ V X) V P =ᵐ[Measure.map V P]
      normalVarianceMeanMixKernel μ θ σ :=
  condDistrib_ae_eq_of_measure_eq_compProd hV
    (hV.const_mul θ |>.const_add μ |>.add ((hV.sqrt.const_mul σ).mul hX.aemeasurable))
    (map_pair_normalVarianceMeanMix_eq_compProd μ θ σ hV hVX hX)

/-- **Pathwise $P$-a.e. conditional distribution of a normal variance-mean mixture given $V$**:
for $P$-a.e. $\omega$,
`condDistrib (normalVarianceMeanMix μ θ σ V X) V P (V ω) =
gaussianReal (μ + θ * V ω) (σ ^ 2 * V ω).toNNReal`. -/
theorem condDistrib_normalVarianceMeanMix_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ) {V X : Ω → ℝ}
    (hV : AEMeasurable V P) (hVX : IndepFun V X P) (hX : HasLaw X (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, condDistrib (normalVarianceMeanMix μ θ σ V X) V P (V ω) =
      gaussianReal (μ + θ * V ω) (σ ^ 2 * V ω).toNNReal := by
  filter_upwards [ae_of_ae_map hV (condDistrib_normalVarianceMeanMix μ θ σ hV hVX hX)] with ω hω
  simpa [normalVarianceMeanMixKernel_apply] using hω

/-- **Conditional expectation of event indicators for a normal variance-mean mixture given $V$**:
$\mathbb{P}(Y \in s \mid V) = \mathcal{N}(\mu + \theta V, \sigma^2 V)(s)$ $P$-a.s. for every
measurable set $s \subseteq \mathbb{R}$. -/
theorem condExp_normalVarianceMeanMix_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ) {V X : Ω → ℝ}
    (hV : Measurable V) (hVX : IndepFun V X P) (hX : Measurable X)
    (hX_law : HasLaw X (gaussianReal 0 1) P) {s : Set ℝ} (hs : MeasurableSet s) :
    P⟦normalVarianceMeanMix μ θ σ V X ⁻¹' s | MeasurableSpace.comap V inferInstance⟧ =ᵐ[P]
      fun ω ↦ (gaussianReal (μ + θ * V ω) (σ ^ 2 * V ω).toNNReal).real s := by
  refine (condDistrib_ae_eq_condExp hV
    (measurable_normalVarianceMeanMix μ θ σ hV hX) hs).symm.trans ?_
  filter_upwards [condDistrib_normalVarianceMeanMix_ae μ θ σ hV.aemeasurable hVX hX_law] with
    ω hω
  rw [hω]

/-- **Unconditional non-vacuity witness for normal variance-mean mixtures**: on the product space
`ℝ × ℝ` equipped with `(gammaMeasure 1 1).prod (gaussianReal 0 1)`, the coordinate projections
$V = \mathrm{fst}$ and $X = \mathrm{snd}$ are independent with $V > 0$ a.e.,
$X \sim \mathcal{N}(0, 1)$, Gaussian conditional distribution given $V$, and Variance-Gamma
marginal law. -/
theorem exists_normalVarianceMeanMix_witness (μ θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V X : Ω → ℝ), Measurable V ∧ (∀ᵐ ω ∂P, 0 < V ω) ∧ IndepFun V X P ∧
      HasLaw X (gaussianReal 0 1) P ∧
      condDistrib (normalVarianceMeanMix μ θ σ V X) V P =ᵐ[Measure.map V P]
        normalVarianceMeanMixKernel μ θ σ ∧
      Measure.map (normalVarianceMeanMix μ θ σ V X) P =
        varianceGammaMeasure (√(2 / σ ^ 2 + (θ / σ ^ 2) ^ 2)) (θ / σ ^ 2) 1 μ := by
  let P : Measure (ℝ × ℝ) := (gammaMeasure 1 1).prod (gaussianReal 0 1)
  have hprobG : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hV_law : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure 1 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hX_law : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hVX : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [P, Measure.map_fst_prod, Measure.map_snd_prod])
  have hV_pos : ∀ᵐ ω ∂P, 0 < Prod.fst ω :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rw [hV_law.map_eq]; exact TauCeti.Probability.ae_pos_gammaMeasure 1 1)
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    measurable_fst, hV_pos, hVX, hX_law,
    condDistrib_normalVarianceMeanMix μ θ σ measurable_fst.aemeasurable hVX hX_law, ?_⟩
  have hbind := bind_gammaMeasure_gaussianReal_eq_varianceGammaMeasure
    (lam := 1) (r := 1) zero_lt_one zero_lt_one hσ μ θ
  simp only [mul_one] at hbind
  rw [← hbind]
  ext s hs
  have hK : Measurable (fun n : ℝ ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * σ ^ 2))) := by
    have h1 : Measurable (fun n : ℝ ↦ μ + n * θ) := by fun_prop
    have h2 : Measurable (fun n : ℝ ↦ Real.toNNReal (n * σ ^ 2)) := by fun_prop
    exact measurable_gaussianReal.comp (h1.prodMk h2)
  rw [Measure.map_apply (measurable_normalVarianceMeanMix μ θ σ measurable_fst measurable_snd) hs,
    Measure.bind_apply hs hK.aemeasurable,
    Measure.prod_apply
      ((measurable_normalVarianceMeanMix μ θ σ measurable_fst measurable_snd) hs)]
  refine lintegral_congr fun v ↦ ?_
  rw [mul_comm v θ, mul_comm v (σ ^ 2), ← gaussianReal_sqrt_map_eq μ θ σ v,
    Measure.map_apply (by fun_prop) hs]
  rfl

private lemma map_normalVarianceMeanMix_eq_prod_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ) {V X : Ω → ℝ} {μV : Measure ℝ}
    (hV : HasLaw V μV P) (hVX : IndepFun V X P) (hX : HasLaw X (gaussianReal 0 1) P) :
    Measure.map (normalVarianceMeanMix μ θ σ V X) P =
      (μV.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ μ + θ * p.1 + σ * Real.sqrt p.1 * p.2) := by
  have hg : Measurable (fun p : ℝ × ℝ ↦ μ + θ * p.1 + σ * Real.sqrt p.1 * p.2) := by fun_prop
  rw [← hV.map_eq, ← hX.map_eq, ← hVX.map_prod_eq_prod_map_map hV.aemeasurable hX.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hV.aemeasurable.prodMk hX.aemeasurable)]
  rfl

private lemma lintegral_ofReal_nvmmKernel_mul {μ θ σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v)
    {fV : ℝ → ℝ} (hfV_nn : ∀ u, 0 ≤ fV u) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) * fV v) =
      ENNReal.ofReal (fV v) * gaussianReal 0 1 {x | μ + θ * v + σ * Real.sqrt v * x ∈ s} := by
  let varV : ℝ≥0 := (σ ^ 2 * v).toNNReal
  have hvar_coe : (varV : ℝ) = σ ^ 2 * v := Real.coe_toNNReal _ (by positivity)
  have hvar_ne : varV ≠ 0 :=
    fun h0 ↦ (mul_pos (sq_pos_of_pos hσ) hv).ne' (by rw [← hvar_coe, h0]; rfl)
  have hcongr : ∀ x ∈ s, ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) * fV v) =
      ENNReal.ofReal (fV v) * gaussianPDF (μ + θ * v) varV x := by
    intro x _
    have hk : (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
        Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) =
        gaussianPDFReal (μ + θ * v) varV x := by
      rw [gaussianPDFReal_def, hvar_coe, one_div]; congr 2; · rw [mul_assoc]
      · ring
    rw [hk, mul_comm, ENNReal.ofReal_mul (hfV_nn v), gaussianPDF_def]
  rw [setLIntegral_congr_fun hs hcongr, lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  congr 1; rw [← gaussianReal_apply _ hvar_ne s, ← gaussianReal_affine_eq (μ := μ) (θ := θ * v)
    (c := σ * Real.sqrt v) (by rw [mul_pow, Real.sq_sqrt hv.le]),
    Measure.map_apply (by fun_prop) hs]
  rfl

/-- **Unconditional density of a normal variance-mean mixture**: if $X \sim \mathcal{N}(0, 1)$ is
independent of $V$ and $V$ has Lebesgue density $f_V$ supported on $(0, \infty)$, then
$Y = \mu + \theta V + \sigma \sqrt{V} X$ has density `normalVarianceMeanMixPDF μ θ σ fV`. -/
theorem map_normalVarianceMeanMix_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ θ σ : ℝ} (hσ : 0 < σ)
    {V X : Ω → ℝ} (hV : AEMeasurable V P) (hVX : IndepFun V X P)
    (hX : HasLaw X (gaussianReal 0 1) P) {fV : ℝ → ℝ} (hfV_meas : Measurable fV)
    (hfV_nn : ∀ v, 0 ≤ fV v) (hfV_zero : ∀ v ≤ 0, fV v = 0)
    (hV_law : Measure.map V P = volume.withDensity (fun v ↦ ENNReal.ofReal (fV v))) :
    Measure.map (normalVarianceMeanMix μ θ σ V X) P =
      volume.withDensity (fun x ↦ ENNReal.ofReal (normalVarianceMeanMixPDF μ θ σ fV x)) := by
  let h (v x : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * v)) *
    Real.exp (-((x - μ - θ * v) ^ 2 / (2 * σ ^ 2 * v))) * fV v
  have hh_meas : Measurable (uncurry h) :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * p.1)) *
      Real.exp (-((p.2 - μ - θ * p.1) ^ 2 / (2 * σ ^ 2 * p.1))))).mul
      (hfV_meas.comp measurable_fst)
  have hh_nn : ∀ v x, 0 ≤ h v x := fun v x ↦
    mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)) (hfV_nn v)
  let I (x : ℝ) : ℝ≥0∞ := ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (h v x)
  have hI_lint : ∫⁻ x, I x ∂volume < ⊤ := by
    rw [show ∫⁻ x, I x ∂volume = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ x in univ, ENNReal.ofReal (h v x) by
      dsimp only [I]
      rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
        hh_meas.ennreal_ofReal.aemeasurable, Measure.restrict_univ],
      setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
        rw [lintegral_ofReal_nvmmKernel_mul hσ hv hfV_nn MeasurableSet.univ,
          show {x : ℝ | μ + θ * v + σ * Real.sqrt v * x ∈ univ} = univ by ext; simp,
          measure_univ, mul_one]]
    exact (setLIntegral_le_lintegral _ _).trans_lt (by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hV_law,
        Measure.map_apply_of_aemeasurable hV MeasurableSet.univ, preimage_univ, measure_univ]
      exact ENNReal.one_lt_top)
  rw [withDensity_congr_ae (by
    filter_upwards [ae_lt_top hh_meas.ennreal_ofReal.lintegral_prod_left' hI_lint.ne] with x hx
    rw [normalVarianceMeanMixPDF_def, ofReal_integral_eq_lintegral_ofReal (f := fun v ↦ h v x)
      ⟨(hh_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
        (setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦
          Real.eNorm_eq_ofReal (hh_nn v x)).trans_lt hx⟩ (ae_of_all _ fun v ↦ hh_nn v x)]),
    map_normalVarianceMeanMix_eq_prod_map μ θ σ ⟨hV, hV_law⟩ hVX hX]
  have : IsProbabilityMeasure (volume.withDensity (fun v ↦ ENNReal.ofReal (fV v))) := by
    have : IsProbabilityMeasure (Measure.map V P) := inferInstance; rwa [← hV_law]
  have hzero_iic : (volume.withDensity (fun v ↦ ENNReal.ofReal (fV v))) (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [compl_Ioi, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
        rw [hfV_zero v hv, ENNReal.ofReal_zero], lintegral_zero]
  have hres : volume.withDensity (fun v ↦ ENNReal.ofReal (fV v)) =
      (volume.withDensity (fun v ↦ ENNReal.ofReal (fV v))).restrict (Ioi (0 : ℝ)) :=
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hzero_iic)).symm
  ext s hs
  have hm_prod : MeasurableSet ((fun p : ℝ × ℝ ↦ μ + θ * p.1 + σ * Real.sqrt p.1 * p.2) ⁻¹' s) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ μ + θ * p.1 + σ * Real.sqrt p.1 * p.2) hs
  rw [withDensity_apply _ hs, Measure.map_apply (by fun_prop) hs, Measure.prod_apply hm_prod,
    lintegral_lintegral_swap (f := fun x v ↦ ENNReal.ofReal (h v x))
      (μ := volume.restrict s) (ν := volume.restrict (Ioi (0 : ℝ)))
      (by fun_prop : Measurable (uncurry fun x v : ℝ ↦ ENNReal.ofReal (h v x))).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦
      lintegral_ofReal_nvmmKernel_mul hσ hv hfV_nn hs,
    hres, setLIntegral_withDensity_eq_setLIntegral_mul _ hfV_meas.ennreal_ofReal
      (measurable_measure_prodMk_left hm_prod) measurableSet_Ioi]
  rfl

/-- **Characteristic function of a normal variance-mean mixture** parameterized by the law `μV`:
$\varphi_Y(u) = e^{i u \mu} \varphi_V(\theta u + i \sigma^2 u^2 / 2)$. -/
theorem charFun_normalVarianceMeanMix_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ)
    {V X : Ω → ℝ} {μV : Measure ℝ} (hV : HasLaw V μV P)
    (hV_nn : ∀ᵐ v ∂μV, 0 ≤ v) (hVX : IndepFun V X P)
    (hX : HasLaw X (gaussianReal 0 1) P) (u : ℝ) :
    charFun (Measure.map (normalVarianceMeanMix μ θ σ V X) P) u =
      Complex.exp (Complex.I * (u : ℂ) * (μ : ℂ)) *
        ∫ v, Complex.exp (Complex.I *
          ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (v : ℂ)) ∂μV := by
  have : IsProbabilityMeasure μV := by
    have : IsProbabilityMeasure (Measure.map V P) := inferInstance; rwa [← hV.map_eq]
  have hint : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (((u : ℂ) *
      ((μ + θ * p.1 + σ * Real.sqrt p.1 * p.2 : ℝ) : ℂ)) * Complex.I))
      (μV.prod (gaussianReal 0 1)) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [map_normalVarianceMeanMix_eq_prod_map μ θ σ hV hVX hX, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), integral_prod _ hint]
  have hae : (fun v : ℝ ↦ ∫ x, Complex.exp (((u : ℂ) *
        ((μ + θ * v + σ * Real.sqrt v * x : ℝ) : ℂ)) * Complex.I) ∂(gaussianReal 0 1)) =ᵐ[μV]
      fun v : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (μ : ℂ)) * Complex.exp (Complex.I *
        ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (v : ℂ)) := by
    filter_upwards [hV_nn] with v hv
    simp_rw [show ∀ x : ℝ, Complex.exp (((u : ℂ) *
        ((μ + θ * v + σ * Real.sqrt v * x : ℝ) : ℂ)) * Complex.I) =
      Complex.exp (Complex.I * (u : ℂ) * (μ : ℂ) + Complex.I * (u : ℂ) * (θ : ℂ) * (v : ℂ)) *
        Complex.exp (((u * (σ * Real.sqrt v) : ℝ) : ℂ) * (x : ℂ) * Complex.I) by
      intro x; rw [← Complex.exp_add]; congr 1; push_cast; ring]
    rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; have hsq : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv
    push_cast; simp only [one_mul]
    calc Complex.I * (u : ℂ) * (μ : ℂ) + Complex.I * (u : ℂ) * (θ : ℂ) * (v : ℂ) +
          ((u : ℂ) * ((σ : ℂ) * (Real.sqrt v : ℂ)) * 0 * Complex.I -
            ((u : ℂ) * ((σ : ℂ) * (Real.sqrt v : ℂ))) ^ 2 / 2)
      _ = Complex.I * (u : ℂ) * (μ : ℂ) + Complex.I * (u : ℂ) * (θ : ℂ) * (v : ℂ) -
            (σ : ℂ) ^ 2 * ((Real.sqrt v : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 := by ring
      _ = Complex.I * (u : ℂ) * (μ : ℂ) + Complex.I *
            ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (v : ℂ) := by
        rw [hsq]; linear_combination -(σ : ℂ) ^ 2 * (v : ℂ) * (u : ℂ) ^ 2 / 2 * Complex.I_sq
  rw [integral_congr_ae hae, integral_const_mul]

/-- **Characteristic function of a normal variance-mean mixture** as an expectation on `P`:
$\varphi_Y(u) = e^{i u \mu} \mathbb{E}[\exp(i (\theta u + i \sigma^2 u^2 / 2) V)]$. -/
theorem charFun_normalVarianceMeanMix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ θ σ : ℝ)
    {V X : Ω → ℝ} (hV : Measurable V) (hV_nn : ∀ᵐ ω ∂P, 0 ≤ V ω)
    (hVX : IndepFun V X P) (hX : HasLaw X (gaussianReal 0 1) P) (u : ℝ) :
    charFun (Measure.map (normalVarianceMeanMix μ θ σ V X) P) u =
      Complex.exp (Complex.I * (u : ℂ) * (μ : ℂ)) *
        ∫ ω, Complex.exp (Complex.I *
          ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (V ω : ℂ)) ∂P := by
  rw [charFun_normalVarianceMeanMix_of_hasLaw μ θ σ ⟨hV.aemeasurable, rfl⟩
    ((ae_map_iff hV.aemeasurable measurableSet_Ici).mpr hV_nn) hVX hX u,
    integral_map hV.aemeasurable (by fun_prop)]

/-- **Erratum witness (non-integrability of unweighted normal-mixture integrand)**: omitting
$f_V(v)$ in `\label{eq:pdf:nvmm}` yields $v \mapsto (2 \pi v)^{-1/2}$ at $(0, 0, 1, 0)$, which is
not integrable on $(0, \infty)$. -/
theorem not_integrableOn_unweightedNormalMixIntegrand :
    ¬ IntegrableOn (unweightedNormalMixIntegrand 0 0 1 0) (Set.Ioi (0 : ℝ)) := by
  intro hint
  have hcongr : EqOn (unweightedNormalMixIntegrand 0 0 1 0)
      (fun v : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * v ^ (-(1 / 2 : ℝ))) (Ioi (1 : ℝ)) := by
    intro v (hv : 1 < v)
    simp only [unweightedNormalMixIntegrand_apply, sub_zero, zero_mul, sq, mul_one, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    rw [Real.sqrt_mul (by positivity), Real.rpow_neg (zero_lt_one.trans hv).le,
      ← Real.sqrt_eq_rpow]; ring
  have hint_rpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Ioi (1 : ℝ)) := by
    simpa only [IntegrableOn, integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by positivity : (1 / Real.sqrt (2 * Real.pi)) ≠ 0))] using
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun hcongr measurableSet_Ioi
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hint_rpow]

/-- **Erratum witness (integral inequality)**: the totalized Bochner integral of
`unweightedNormalMixIntegrand 0 0 1 0` on $(0, \infty)$ is `0`, whereas `normalVarianceMeanMixPDF`
with unit-exponential density $f_V(v) = e^{-v} \mathbf{1}_{v > 0}$ equals $1/\sqrt{2} > 0$. -/
theorem integral_unweightedNormalMixIntegrand_ne_normalVarianceMeanMixPDF :
    ∫ v in Set.Ioi (0 : ℝ), unweightedNormalMixIntegrand 0 0 1 0 v ≠
      normalVarianceMeanMixPDF 0 0 1 (fun v ↦ if 0 < v then Real.exp (-v) else 0) 0 := by
  rw [integral_undef not_integrableOn_unweightedNormalMixIntegrand, normalVarianceMeanMixPDF_def]
  have hcongr : EqOn
      (fun v : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * 1 ^ 2 * v)) *
        Real.exp (-((0 - 0 - 0 * v) ^ 2 / (2 * 1 ^ 2 * v))) *
        (if 0 < v then Real.exp (-v) else 0))
      (fun v : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * (v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * v))))
      (Ioi (0 : ℝ)) := by
    intro v (hv : 0 < v); dsimp only; rw [ite_eq_left hv]
    simp only [sub_zero, zero_mul, sq, mul_one, zero_div, neg_zero, Real.exp_zero, mul_one, one_mul]
    rw [Real.sqrt_mul (by positivity), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
  exact ne_of_lt (by positivity)

end NormalVarianceMeanMixture

/-! ### Part 2: Subordinated Brownian motion -/

section SubordinatedBrownianMotion

/-- **Subordinated Brownian motion** $Y(t) = \theta L(t) + \sigma W(L(t))$ on
$\Omega_1 \times \Omega_2$, defined for $t \ge 0$ using `hL_nn` and extended by `0` for $t < 0$. -/
def subordinatedBrownianMotion {Ω₁ Ω₂ : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω₁ → ℝ)
    (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω) (t : ℝ) (ω : Ω₁ × Ω₂) : ℝ :=
  if ht : 0 ≤ t then θ * L t ω.2 + σ * W ⟨L t ω.2, hL_nn ω.2 ht⟩ ω.1 else 0

/-- Defining equation for `Papers.arxiv_2105_03071.subordinatedBrownianMotion`. -/
theorem subordinatedBrownianMotion_def {Ω₁ Ω₂ : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω₁ → ℝ)
    (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω) (t : ℝ) (ω : Ω₁ × Ω₂) :
    subordinatedBrownianMotion θ σ W L hL_nn t ω =
      if ht : 0 ≤ t then θ * L t ω.2 + σ * W ⟨L t ω.2, hL_nn ω.2 ht⟩ ω.1 else 0 := rfl

/-- Evaluation of `Papers.arxiv_2105_03071.subordinatedBrownianMotion` at nonnegative times $t
\ge 0$. -/
@[simp, grind =] theorem subordinatedBrownianMotion_of_nonneg {Ω₁ Ω₂ : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω₁ → ℝ) (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω₁ × Ω₂) :
    subordinatedBrownianMotion θ σ W L hL_nn t ω =
      θ * L t ω.2 + σ * W ⟨L t ω.2, hL_nn ω.2 ht⟩ ω.1 := dite_eq_left ht

/-- Evaluation of `Papers.arxiv_2105_03071.subordinatedBrownianMotion` at negative times $t < 0$.
-/
@[simp, grind =] theorem subordinatedBrownianMotion_of_neg {Ω₁ Ω₂ : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω₁ → ℝ) (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : t < 0) (ω : Ω₁ × Ω₂) :
    subordinatedBrownianMotion θ σ W L hL_nn t ω = 0 := dite_eq_right (not_le.mpr ht)

/-- **Single-space subordinated Brownian motion** $Y(t) = \theta L(t) + \sigma W(L(t))$
on $\Omega$. -/
def subordinatedBrownianMotionOn {Ω : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (L : ℝ → Ω → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω) (t : ℝ) (ω : Ω) : ℝ :=
  if ht : 0 ≤ t then θ * L t ω + σ * W ⟨L t ω, hL_nn ω ht⟩ ω else 0

/-- Defining equation for `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn`. -/
theorem subordinatedBrownianMotionOn_def {Ω : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (L : ℝ → Ω → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω) (t : ℝ) (ω : Ω) :
    subordinatedBrownianMotionOn θ σ W L hL_nn t ω =
      if ht : 0 ≤ t then θ * L t ω + σ * W ⟨L t ω, hL_nn ω ht⟩ ω else 0 := rfl

/-- Evaluation of `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn` at nonnegative times. -/
@[simp, grind =] theorem subordinatedBrownianMotionOn_of_nonneg {Ω : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (L : ℝ → Ω → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    subordinatedBrownianMotionOn θ σ W L hL_nn t ω =
      θ * L t ω + σ * W ⟨L t ω, hL_nn ω ht⟩ ω := dite_eq_left ht

/-- Evaluation of `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn` at negative times. -/
@[simp, grind =] theorem subordinatedBrownianMotionOn_of_neg {Ω : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (L : ℝ → Ω → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : t < 0) (ω : Ω) :
    subordinatedBrownianMotionOn θ σ W L hL_nn t ω = 0 := dite_eq_right (not_le.mpr ht)

/-- **Canonical subordination bridge (product space)**: for $t \ge 0$,
`subordinatedBrownianMotion θ σ W L hL_nn t ω` coincides with
`ProbabilityTheory.subordinatedProcess` applied to
`(fun s (p : Ω₁ × Ω₂) ↦ θ * s + σ * W s.toNNReal p.1)` and `(fun s (p : Ω₁ × Ω₂) ↦ L s p.2)`. -/
theorem subordinatedBrownianMotion_eq_subordinatedProcess {Ω₁ Ω₂ : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω₁ → ℝ) (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω₁ × Ω₂) :
    subordinatedBrownianMotion θ σ W L hL_nn t ω =
      ProbabilityTheory.subordinatedProcess
        (fun s (p : Ω₁ × Ω₂) ↦ θ * s + σ * W s.toNNReal p.1)
        (fun s (p : Ω₁ × Ω₂) ↦ L s p.2) t ω := by
  rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL_nn ht ω,
    ProbabilityTheory.subordinatedProcess_apply,
    show (⟨L t ω.2, hL_nn ω.2 ht⟩ : ℝ≥0) = (L t ω.2).toNNReal from
      Subtype.ext (Real.coe_toNNReal _ (hL_nn ω.2 ht)).symm]

/-- **Canonical subordination bridge (single space)**: for $t \ge 0$,
`subordinatedBrownianMotionOn θ σ W L hL_nn t ω` coincides with
`ProbabilityTheory.subordinatedProcess (fun s ω' ↦ θ * s + σ * W s.toNNReal ω') L t ω`. -/
theorem subordinatedBrownianMotionOn_eq_subordinatedProcess {Ω : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (L : ℝ → Ω → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    subordinatedBrownianMotionOn θ σ W L hL_nn t ω =
      ProbabilityTheory.subordinatedProcess
        (fun s ω' ↦ θ * s + σ * W s.toNNReal ω') L t ω := by
  rw [subordinatedBrownianMotionOn_of_nonneg θ σ W L hL_nn ht ω,
    ProbabilityTheory.subordinatedProcess_apply,
    show (⟨L t ω, hL_nn ω ht⟩ : ℝ≥0) = (L t ω).toNNReal from
      Subtype.ext (Real.coe_toNNReal _ (hL_nn ω ht)).symm]

/-- **Product-to-single-space subordination equivalence**: `subordinatedBrownianMotion` on
`Ω₁ × Ω₂` coincides with `subordinatedBrownianMotionOn` applied to the coordinate lifts
`fun s ω ↦ W s ω.1` and `fun t ω ↦ L t ω.2`. -/
theorem subordinatedBrownianMotion_eq_subordinatedBrownianMotionOn {Ω₁ Ω₂ : Type*} (θ σ : ℝ)
    (W : ℝ≥0 → Ω₁ → ℝ) (L : ℝ → Ω₂ → ℝ) (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    (t : ℝ) (ω : Ω₁ × Ω₂) :
    subordinatedBrownianMotion θ σ W L hL_nn t ω =
      subordinatedBrownianMotionOn θ σ (fun s p ↦ W s p.1) (fun s p ↦ L s p.2)
        (fun p _ hs ↦ hL_nn p.2 hs) t ω := rfl

/-- **Pathwise càdlàg regularity of subordinated Brownian motion**: composing a continuous path
$W : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with a càdlàg nondecreasing clock
$L : \mathbb{R} \to \mathbb{R}$ yields a càdlàg path on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_subordinatedBrownianMotion {θ σ : ℝ} {W : ℝ≥0 → ℝ} {L : ℝ → ℝ}
    (hL_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t) (hW : Continuous W)
    (hL_cad : IsCadlag (fun t : ℝ≥0 ↦ L (t : ℝ))) (hL_mono : MonotoneOn L (Set.Ici (0 : ℝ))) :
    IsCadlag (fun t : ℝ≥0 ↦
      if ht : 0 ≤ (t : ℝ) then θ * L (t : ℝ) + σ * W ⟨L (t : ℝ), hL_nn ht⟩ else 0) := by
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ ⟨L (t : ℝ), hL_nn t.coe_nonneg⟩
  have hg_mono : Monotone g := fun s t hst ↦
    hL_mono s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hg_rc : IsRightContinuous g := fun t ↦ tendsto_subtype_rng.mpr (hL_cad.isRightContinuous t)
  have hWg_cad : IsCadlag (fun t : ℝ≥0 ↦ W (g t)) :=
    ⟨fun t ↦ (hW.tendsto (g t)).comp (hg_rc t),
      fun t ↦ ⟨_, (hW.tendsto _).comp (hg_mono.tendsto_nhdsLT t)⟩⟩
  rw [show (fun t : ℝ≥0 ↦
      if ht : 0 ≤ (t : ℝ) then θ * L (t : ℝ) + σ * W ⟨L (t : ℝ), hL_nn ht⟩ else 0) =
    fun t : ℝ≥0 ↦ θ * L (t : ℝ) + σ * W (g t) from funext fun t ↦ dite_eq_left t.coe_nonneg]
  exact (hL_cad.const_smul θ).add (hWg_cad.const_smul σ)

/-- Sample-path specialization of `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotion`
for `Papers.arxiv_2105_03071.subordinatedBrownianMotion`. -/
theorem isCadlag_subordinatedBrownianMotion_path {Ω₁ Ω₂ : Type*} (θ σ : ℝ)
    {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {ω : Ω₁ × Ω₂} (hW : Continuous (W · ω.1))
    (hL_cad : IsCadlag (fun t : ℝ≥0 ↦ L (t : ℝ) ω.2))
    (hL_mono : MonotoneOn (L · ω.2) (Set.Ici (0 : ℝ))) :
    IsCadlag (fun t : ℝ≥0 ↦ subordinatedBrownianMotion θ σ W L hL_nn (t : ℝ) ω) :=
  isCadlag_subordinatedBrownianMotion (fun _ ht ↦ hL_nn ω.2 ht) hW hL_cad hL_mono

/-- Sample-path specialization of `Papers.arxiv_2105_03071.isCadlag_subordinatedBrownianMotion`
for `Papers.arxiv_2105_03071.subordinatedBrownianMotionOn`. -/
theorem isCadlag_subordinatedBrownianMotionOn_path {Ω : Type*} (θ σ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {L : ℝ → Ω → ℝ} (hL_nn : ∀ ω ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ L t ω)
    {ω : Ω} (hW : Continuous (W · ω))
    (hL_cad : IsCadlag (fun t : ℝ≥0 ↦ L (t : ℝ) ω))
    (hL_mono : MonotoneOn (L · ω) (Set.Ici (0 : ℝ))) :
    IsCadlag (fun t : ℝ≥0 ↦ subordinatedBrownianMotionOn θ σ W L hL_nn (t : ℝ) ω) :=
  isCadlag_subordinatedBrownianMotion (fun _ ht ↦ hL_nn ω ht) hW hL_cad hL_mono

private def dyadicGrid (k : ℕ) (x : ℝ) : ℝ≥0 :=
  ⟨(⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) / (2 : ℝ) ^ k,
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two k)⟩

private lemma dyadicGrid_tendsto_self {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ ↦ dyadicGrid k x) atTop (𝓝 (⟨x, hx⟩ : ℝ≥0)) := by
  have hlo : Tendsto (fun k : ℕ ↦ x - ((1 / 2 : ℝ) ^ k)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_subtype_rng.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ ?_))
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
    dsimp only [dyadicGrid]; rw [sub_le_iff_le_add, one_div_pow, ← add_div, le_div_iff₀ h2pos]
    linarith
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    dsimp only [dyadicGrid]; rw [div_le_iff₀ h2pos, mul_comm]; exact Nat.floor_le (by positivity)

private lemma aemeasurable_eval_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ}
    (hWm : ∀ s : ℝ≥0, Measurable (W s)) (hWc : ∀ᵐ ω₁ ∂P₁, Continuous (W · ω₁))
    (hL : IsSubordinator P₂ L) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (subordinatedBrownianMotion θ σ W L hL.nonneg t) (P₁.prod P₂) := by
  let grid (k n : ℕ) : ℝ≥0 :=
    ⟨(n : ℝ) / (2 : ℝ) ^ k, div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two k)⟩
  have hL_t : Measurable (fun ω : Ω₁ × Ω₂ ↦ L t ω.2) :=
    (hL.1.measurable_eval ht).comp measurable_snd
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun k (ω : Ω₁ × Ω₂) ↦ θ * L t ω.2 + σ * W (dyadicGrid k (L t ω.2)) ω.1)
  · intro k
    have hcomp : (fun ω : Ω₁ × Ω₂ ↦ W (dyadicGrid k (L t ω.2)) ω.1) =
        (fun q : ℕ × Ω₁ ↦ W (grid k q.1) q.2) ∘
          (fun ω : Ω₁ × Ω₂ ↦ (⌊(2 : ℝ) ^ k * L t ω.2⌋₊, ω.1)) := rfl
    have hm_W : Measurable (fun ω : Ω₁ × Ω₂ ↦ W (dyadicGrid k (L t ω.2)) ω.1) := by
      rw [hcomp]; exact (measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω₁ ↦ W (grid k q.1) q.2) fun n ↦ hWm (grid k n)).comp
        ((Nat.measurable_floor.comp (hL_t.const_mul ((2 : ℝ) ^ k))).prodMk measurable_fst)
    exact ((hL_t.const_mul θ).add (hm_W.const_mul σ)).aemeasurable
  · filter_upwards [QuasiMeasurePreserving.ae
      measurePreserving_fst.quasiMeasurePreserving hWc] with ω hω
    rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg ht]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((hω.continuousAt.tendsto).comp (dyadicGrid_tendsto_self (hL.nonneg ω.2 ht))))

private lemma hasLaw_affine_centered_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) (m σ : ℝ) :
    HasLaw (fun ω ↦ m + σ * Z ω) (gaussianReal m (σ ^ 2 * (v : ℝ)).toNNReal) P := by
  have h1 : (fun ω ↦ m + σ * Z ω) = (fun y : ℝ ↦ m + y) ∘ (fun ω ↦ σ * Z ω) := rfl
  have h2 : (fun ω ↦ σ * Z ω) = (fun x : ℝ ↦ σ * x) ∘ Z := rfl
  refine ⟨by fun_prop, ?_⟩
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ.aemeasurable.const_mul σ),
    h2, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
    hZ.map_eq, gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1; ext; rw [NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal (σ ^ 2 * (v : ℝ)) (mul_nonneg (sq_nonneg σ) v.2)]

private lemma hasLaw_subordinated_incr_slice {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (θ σ : ℝ)
    {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω₂ : Ω₂) :
    HasLaw (fun ω₁ : Ω₁ ↦
        subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂) -
          subordinatedBrownianMotion θ σ W L hL.nonneg s (ω₁, ω₂))
      (gaussianReal (θ * (L t ω₂ - L s ω₂)) (σ ^ 2 * (L t ω₂ - L s ω₂)).toNNReal) P₁ := by
  let τs : ℝ≥0 := ⟨L s ω₂, hL.nonneg ω₂ hs⟩
  let τt : ℝ≥0 := ⟨L t ω₂, hL.nonneg ω₂ (hs.trans hst)⟩
  have hτ : τs ≤ τt := hL.monotoneOn ω₂ hs (hs.trans hst) hst
  have hnnd : nndist (τt : ℝ) (τs : ℝ) = τt - τs := by
    ext; rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτ)),
      NNReal.coe_sub hτ]
  have hsub_law : HasLaw (fun ω₁ ↦ W τt ω₁ - W τs ω₁) (gaussianReal 0 (τt - τs)) P₁ := by
    convert hW.hasLaw_sub τt τs; exact hnnd.symm
  have hfun : (fun ω₁ : Ω₁ ↦
        subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂) -
          subordinatedBrownianMotion θ σ W L hL.nonneg s (ω₁, ω₂)) =
      fun ω₁ ↦ θ * (L t ω₂ - L s ω₂) + σ * (W τt ω₁ - W τs ω₁) := by
    ext ω₁
    rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg (hs.trans hst),
      subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg hs]
    change θ * L t ω₂ + σ * W τt ω₁ - (θ * L s ω₂ + σ * W τs ω₁) = _; ring
  rw [hfun]
  have hcoe : ((τt - τs : ℝ≥0) : ℝ) = L t ω₂ - L s ω₂ := NNReal.coe_sub hτ
  simpa [hcoe] using hasLaw_affine_centered_gaussian hsub_law (θ * (L t ω₂ - L s ω₂)) σ

private lemma prob_subordinated_incr_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (θ σ : ℝ)
    {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set ℝ} (hA : MeasurableSet A) (ω₂ : Ω₂) :
    P₁ ((fun ω₁ : Ω₁ ↦ (ω₁, ω₂)) ⁻¹' ((fun ω ↦
      subordinatedBrownianMotion θ σ W L hL.nonneg t ω -
        subordinatedBrownianMotion θ σ W L hL.nonneg s ω) ⁻¹' A)) =
      gaussianReal (θ * (L t ω₂ - L s ω₂)) (σ ^ 2 * (L t ω₂ - L s ω₂)).toNNReal A := by
  have hlaw := hasLaw_subordinated_incr_slice θ σ hW hL hs hst ω₂
  change P₁ ((fun ω₁ : Ω₁ ↦ subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂) -
    subordinatedBrownianMotion θ σ W L hL.nonneg s (ω₁, ω₂)) ⁻¹' A) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA, hlaw.map_eq]

private lemma prob_subordinated_eval_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (θ σ : ℝ)
    {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L) {t : ℝ} (ht : 0 ≤ t)
    {A : Set ℝ} (hA : MeasurableSet A) (ω₂ : Ω₂) :
    P₁ ((fun ω₁ : Ω₁ ↦ (ω₁, ω₂)) ⁻¹' (subordinatedBrownianMotion θ σ W L hL.nonneg t ⁻¹' A)) =
      gaussianReal (θ * L t ω₂) (σ ^ 2 * L t ω₂).toNNReal A := by
  let τ : ℝ≥0 := ⟨L t ω₂, hL.nonneg ω₂ ht⟩
  have hfun : (fun ω₁ : Ω₁ ↦ subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂)) =
      fun ω₁ ↦ θ * L t ω₂ + σ * W τ ω₁ :=
    funext fun ω₁ ↦ subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg ht _
  have hcoe : (τ : ℝ) = L t ω₂ := rfl
  have hlaw : HasLaw (fun ω₁ : Ω₁ ↦ subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂))
      (gaussianReal (θ * L t ω₂) (σ ^ 2 * L t ω₂).toNNReal) P₁ := by
    rw [hfun]; simpa [hcoe] using hasLaw_affine_centered_gaussian (hW.hasLaw_eval τ) (θ * L t ω₂) σ
  change P₁ ((fun ω₁ : Ω₁ ↦ subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂)) ⁻¹' A) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA, hlaw.map_eq]

private lemma measurable_gaussianReal_nn {θ σ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun d : ℝ ↦ gaussianReal (θ * d) (σ ^ 2 * d).toNNReal A) :=
  (Measure.measurable_coe hA).comp
    (measurable_gaussianReal.comp ((measurable_const.mul measurable_id).prodMk
      (measurable_const.mul measurable_id).real_toNNReal))

private lemma isProb_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) : IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (Measure.map Z P) := by rw [hZ.map_eq]; infer_instance
  exact Measure.isProbabilityMeasure_of_map hZ.aemeasurable

private lemma hasIndepIncrements_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L)
    (hY_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (subordinatedBrownianMotion θ σ W L hL.nonneg t)) :
    HasIndepIncrements
      (fun t : ℝ≥0 ↦ subordinatedBrownianMotion θ σ W L hL.nonneg (t : ℝ)) (P₁.prod P₂) := by
  intro n t ht
  let Y := subordinatedBrownianMotion θ σ W L hL.nonneg
  let Δ (i : Fin n) (ω : Ω₁ × Ω₂) : ℝ := Y (t i.succ : ℝ) ω - Y (t i.castSucc : ℝ) ω
  have hΔ_meas : ∀ i : Fin n, Measurable (Δ i) := fun i ↦
    (hY_meas (t i.succ).coe_nonneg).sub (hY_meas (t i.castSucc).coe_nonneg)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let s' (i : Fin n) : Set ℝ := if i ∈ S then s i else univ
  have hs' : ∀ i : Fin n, MeasurableSet (s' i) := fun i ↦ by
    dsimp only [s']; split_ifs with hi
    · exact hs i hi
    · exact MeasurableSet.univ
  have hinter_eq : (⋂ i ∈ S, Δ i ⁻¹' s i) = ⋂ i ∈ S, Δ i ⁻¹' s' i := by
    ext ω; simp only [mem_iInter, mem_preimage, s']; exact forall₂_congr fun i hi ↦ by simp [hi]
  let g (i : Fin n) (d : ℝ) : ℝ≥0∞ := gaussianReal (θ * d) (σ ^ 2 * d).toNNReal (s' i)
  let δ (i : Fin n) (ω₂ : Ω₂) : ℝ := L (t i.succ : ℝ) ω₂ - L (t i.castSucc : ℝ) ω₂
  have hslice_eq : ∀ (i : Fin n) (ω₂ : Ω₂), P₁ {ω₁ | Δ i (ω₁, ω₂) ∈ s' i} = g i (δ i ω₂) :=
    fun i ω₂ ↦ prob_subordinated_incr_eq θ σ hW hL (t i.castSucc).coe_nonneg
      (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))) (hs' i) ω₂
  have hind_ω₂ : ∀ ω₂ : Ω₂, P₁ {ω₁ | ∀ i ∈ S, Δ i (ω₁, ω₂) ∈ s' i} = ∏ i ∈ S, g i (δ i ω₂) := by
    intro ω₂
    let τ (k : Fin (n + 1)) : ℝ≥0 := ⟨L (t k : ℝ) ω₂, hL.nonneg ω₂ (t k).coe_nonneg⟩
    have hτ : Monotone τ := fun a b hab ↦
      hL.monotoneOn ω₂ (t a).coe_nonneg (t b).coe_nonneg (NNReal.coe_le_coe.mpr (ht hab))
    have hindΔ : iIndepFun (fun (i : Fin n) (ω₁ : Ω₁) ↦ Δ i (ω₁, ω₂)) P₁ := by
      have hcomp : (fun (i : Fin n) (ω₁ : Ω₁) ↦ Δ i (ω₁, ω₂)) =
          fun i ↦ (fun x : ℝ ↦ θ * δ i ω₂ + σ * x) ∘
            (fun ω₁ ↦ W (τ i.succ) ω₁ - W (τ i.castSucc) ω₁) := by
        ext i ω₁
        change Y (t i.succ : ℝ) (ω₁, ω₂) - Y (t i.castSucc : ℝ) (ω₁, ω₂) =
          θ * (L (t i.succ : ℝ) ω₂ - L (t i.castSucc : ℝ) ω₂) +
            σ * (W (τ i.succ) ω₁ - W (τ i.castSucc) ω₁)
        dsimp only [Y]
        rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg (t i.succ).coe_nonneg,
          subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg (t i.castSucc).coe_nonneg]
        change θ * L (t i.succ : ℝ) ω₂ + σ * W (τ i.succ) ω₁ -
          (θ * L (t i.castSucc : ℝ) ω₂ + σ * W (τ i.castSucc) ω₁) = _; ring
      rw [hcomp]
      exact (hW.hasIndepIncrements n τ hτ).comp (fun i x ↦ θ * δ i ω₂ + σ * x) (fun _ ↦ by fun_prop)
    have hmul := hindΔ.measure_inter_preimage_eq_mul S (sets := s') (fun i _ ↦ hs' i)
    rw [show (⋂ i ∈ S, (fun ω₁ ↦ Δ i (ω₁, ω₂)) ⁻¹' s' i) =
      {ω₁ | ∀ i ∈ S, Δ i (ω₁, ω₂) ∈ s' i} by ext; simp] at hmul
    exact hmul.trans (Finset.prod_congr rfl fun i _ ↦ hslice_eq i ω₂)
  rw [hinter_eq,
    Finset.prod_congr rfl (fun i hi ↦ congrArg (P₁.prod P₂)
      (show Δ i ⁻¹' s i = Δ i ⁻¹' s' i by simp [s', hi])),
    Measure.prod_apply_symm (S.measurableSet_biInter fun i _ ↦ (hΔ_meas i) (hs' i))]
  simp_rw [show ∀ ω₂ : Ω₂,
      (fun ω₁ : Ω₁ ↦ (ω₁, ω₂)) ⁻¹' (⋂ i ∈ S, Δ i ⁻¹' s' i) = {ω₁ | ∀ i ∈ S, Δ i (ω₁, ω₂) ∈ s' i}
      by intro ω₂; ext ω₁; simp, hind_ω₂]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₂ ↦ g i (δ i ω₂))
    ((hL.1.hasIndepIncrements n t ht).comp g (fun i ↦ measurable_gaussianReal_nn (hs' i)))
    (fun i ↦ (measurable_gaussianReal_nn (hs' i)).comp
      ((hL.1.measurable_eval (t i.succ).coe_nonneg).sub
        (hL.1.measurable_eval (t i.castSucc).coe_nonneg)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_apply_symm ((hΔ_meas i) (hs' i))]
  exact lintegral_congr fun ω₂ ↦ (hslice_eq i ω₂).symm

private lemma stationaryIncrements_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L)
    (hY_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (subordinatedBrownianMotion θ σ W L hL.nonneg t)) :
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦
          subordinatedBrownianMotion θ σ W L hL.nonneg t ω -
            subordinatedBrownianMotion θ σ W L hL.nonneg s ω) (P₁.prod P₂) =
        Measure.map (subordinatedBrownianMotion θ σ W L hL.nonneg (t - s)) (P₁.prod P₂) := by
  intro s t hs hst; ext A hA
  have hm_sub : Measurable (fun ω ↦
      subordinatedBrownianMotion θ σ W L hL.nonneg t ω -
        subordinatedBrownianMotion θ σ W L hL.nonneg s ω) :=
    (hY_meas (hs.trans hst)).sub (hY_meas hs)
  have hm_Lsub : Measurable (fun ω₂ : Ω₂ ↦ L t ω₂ - L s ω₂) :=
    (hL.1.measurable_eval (hs.trans hst)).sub (hL.1.measurable_eval hs)
  rw [Measure.map_apply hm_sub hA, Measure.map_apply (hY_meas (sub_nonneg.mpr hst)) hA,
    Measure.prod_apply_symm (hm_sub hA),
    Measure.prod_apply_symm ((hY_meas (sub_nonneg.mpr hst)) hA)]
  simp_rw [prob_subordinated_incr_eq θ σ hW hL hs hst hA,
    prob_subordinated_eval_eq θ σ hW hL (sub_nonneg.mpr hst) hA]
  rw [← lintegral_map (measurable_gaussianReal_nn hA) hm_Lsub,
    ← lintegral_map (measurable_gaussianReal_nn hA) (hL.1.measurable_eval (sub_nonneg.mpr hst)),
    hL.1.map_sub_eq hs hst]

private lemma measure_abs_sub_gt_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P) {c : ℝ} (hc : 0 < c) :
    P {ω | c < |Z ω - m|} ≤ ENNReal.ofReal ((v : ℝ) / c ^ 2) := by
  have hZ0 : HasLaw (fun ω ↦ Z ω - m) (gaussianReal 0 v) P := by
    simpa using gaussianReal_sub_const hZ m
  have hid : IdentDistrib (fun ω ↦ Z ω - m) id P (gaussianReal 0 v) :=
    ⟨hZ0.aemeasurable, aemeasurable_id, hZ0.map_eq.trans Measure.map_id.symm⟩
  have hmem : MemLp (fun ω ↦ Z ω - m) 2 P := hid.memLp_iff.mpr (memLp_id_gaussianReal 2)
  have hint_sq : ∫ ω, (Z ω - m) ^ 2 ∂P = (v : ℝ) := by
    have hv := variance_eq_sub hmem
    have hvar : variance (fun ω ↦ Z ω - m) P = (v : ℝ) := by
      rw [hZ0.variance_eq, variance_id_gaussianReal]
    have hmean : ∫ ω, (Z ω - m) ∂P = 0 := by rw [hZ0.integral_eq, integral_id_gaussianReal]
    rw [hvar, hmean] at hv; simpa using hv.symm
  have hle : ENNReal.ofReal (c ^ 2) * P {ω | c < |Z ω - m|} ≤ ENNReal.ofReal (v : ℝ) := by
    have hsub : {ω | c < |Z ω - m|} ⊆
        {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal ((Z ω - m) ^ 2)} := by
      intro ω hω; have hω' : c < |Z ω - m| := hω
      exact ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ hc.le hω'.le 2).trans_eq (sq_abs (Z ω - m)))
    have hmark := mul_meas_ge_le_lintegral₀ (f := fun ω ↦ ENNReal.ofReal ((Z ω - m) ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hZ0.aemeasurable.pow_const 2))
      (ENNReal.ofReal (c ^ 2))
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hZ0.aemeasurable.aestronglyMeasurable).mp hmem)
      (.of_forall fun _ ↦ sq_nonneg _), hint_sq] at hmark
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub)
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c ^ 2))).trans hmark
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hc), ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact hle

private lemma prob_subordinated_incr_abs_gt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L) {s t ε η : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 < ε)
    (hη1 : |θ| * η ≤ ε / 2) {ω₂ : Ω₂} (hd : |L s ω₂ - L t ω₂| ≤ η) :
    P₁ {ω₁ | ε < |subordinatedBrownianMotion θ σ W L hL.nonneg s (ω₁, ω₂) -
        subordinatedBrownianMotion θ σ W L hL.nonneg t (ω₁, ω₂)|} ≤
      ENNReal.ofReal ((σ ^ 2 * η) / (ε / 2) ^ 2) := by
  let Y := subordinatedBrownianMotion θ σ W L hL.nonneg
  have hsub_inc : {ω₁ : Ω₁ | ε < |Y s (ω₁, ω₂) - Y t (ω₁, ω₂)|} ⊆
      {ω₁ : Ω₁ | ε / 2 < |(Y s (ω₁, ω₂) - Y t (ω₁, ω₂)) - θ * (L s ω₂ - L t ω₂)|} := by
    intro ω₁ hω₁
    change ε < |Y s (ω₁, ω₂) - Y t (ω₁, ω₂)| at hω₁
    change ε / 2 < |(Y s (ω₁, ω₂) - Y t (ω₁, ω₂)) - θ * (L s ω₂ - L t ω₂)|
    have htri : |Y s (ω₁, ω₂) - Y t (ω₁, ω₂)| ≤
        |(Y s (ω₁, ω₂) - Y t (ω₁, ω₂)) - θ * (L s ω₂ - L t ω₂)| + |θ * (L s ω₂ - L t ω₂)| := by
      simpa [sub_add_cancel] using abs_add_le
        ((Y s (ω₁, ω₂) - Y t (ω₁, ω₂)) - θ * (L s ω₂ - L t ω₂)) (θ * (L s ω₂ - L t ω₂))
    have hθd : |θ * (L s ω₂ - L t ω₂)| ≤ ε / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hd (abs_nonneg θ)).trans hη1
    linarith
  refine (measure_mono hsub_inc).trans ?_
  rcases le_total s t with hst | hts
  · have hnn : 0 ≤ L t ω₂ - L s ω₂ := sub_nonneg.mpr (hL.monotoneOn ω₂ hs ht hst)
    have hlaw_st : HasLaw (fun ω₁ : Ω₁ ↦ Y s (ω₁, ω₂) - Y t (ω₁, ω₂))
        (gaussianReal (θ * (L s ω₂ - L t ω₂)) (σ ^ 2 * (L t ω₂ - L s ω₂)).toNNReal) P₁ := by
      have hneg : (fun ω₁ : Ω₁ ↦ Y s (ω₁, ω₂) - Y t (ω₁, ω₂)) =
          Neg.neg ∘ (fun ω₁ ↦ Y t (ω₁, ω₂) - Y s (ω₁, ω₂)) := by ext; simp [Y]
      rw [hneg]; refine HasLaw.comp ⟨measurable_neg.aemeasurable, ?_⟩
        (hasLaw_subordinated_incr_slice θ σ hW hL hs hst ω₂)
      exact (gaussianReal_map_neg (μ := θ * (L t ω₂ - L s ω₂))
        (v := (σ ^ 2 * (L t ω₂ - L s ω₂)).toNNReal)).trans (by congr 1; ring)
    refine (measure_abs_sub_gt_le_of_hasLaw_gaussianReal hlaw_st (half_pos hε)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hnn)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_of_abs_le hd]) (sq_nonneg σ)) (sq_nonneg _)
  · have hnn : 0 ≤ L s ω₂ - L t ω₂ := sub_nonneg.mpr (hL.monotoneOn ω₂ ht hs hts)
    refine (measure_abs_sub_gt_le_of_hasLaw_gaussianReal
      (hasLaw_subordinated_incr_slice θ σ hW hL ht hts ω₂) (half_pos hε)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hnn)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (sq_nonneg σ)) (sq_nonneg _)

private lemma stochasticContinuity_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} (hW : IsPreBrownianReal W P₁)
    (hL : IsSubordinator P₂ L)
    (hY_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (subordinatedBrownianMotion θ σ W L hL.nonneg t)) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ (P₁.prod P₂) {ω | ε <
          ‖subordinatedBrownianMotion θ σ W L hL.nonneg s ω -
            subordinatedBrownianMotion θ σ W L hL.nonneg t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
  intro t ht ε hε; rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  obtain ⟨δ_real, _, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min hδ (ENNReal.ofReal_pos.mpr zero_lt_one))
  have hδr_pos : 0 < δ_real := ENNReal.ofReal_pos.mp hδ_lt.1
  let η : ℝ := min ((ε / 2) / (|θ| + 1)) (((δ_real / 2) * (ε / 2) ^ 2) / (σ ^ 2 + 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : |θ| * η ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg θ)).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  have hη2 : (σ ^ 2 * η) / (ε / 2) ^ 2 ≤ δ_real / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (half_pos hε))]
    exact (mul_le_mul_of_nonneg_right (by linarith) hη_pos.le).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  filter_upwards [self_mem_nhdsWithin,
    (ENNReal.tendsto_nhds_zero.mp (hL.1.tendsto_measure_norm_sub_gt ht hη_pos))
      (ENNReal.ofReal (δ_real / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδr_pos))]
    with s (hs : 0 ≤ s) hs_L
  let Y := subordinatedBrownianMotion θ σ W L hL.nonneg
  have hmeas_diff : Measurable (fun ω : Ω₁ × Ω₂ ↦ Y s ω - Y t ω) :=
    (hY_meas hs).sub (hY_meas ht)
  have hL_diff : Measurable (fun ω₂ : Ω₂ ↦ L s ω₂ - L t ω₂) :=
    (hL.1.measurable_eval hs).sub (hL.1.measurable_eval ht)
  rw [Measure.prod_apply_symm (measurableSet_lt measurable_const hmeas_diff.norm)]
  refine (le_trans ?_ (lt_of_lt_of_le hδ_lt.2 (min_le_left _ _)).le)
  calc ∫⁻ ω₂, P₁ ((fun ω₁ : Ω₁ ↦ (ω₁, ω₂)) ⁻¹' {ω : Ω₁ × Ω₂ | ε < ‖Y s ω - Y t ω‖}) ∂P₂
    _ ≤ ∫⁻ ω₂, (ENNReal.ofReal (δ_real / 2) +
          ({ω₂ : Ω₂ | η < ‖L s ω₂ - L t ω₂‖}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω₂)) ∂P₂ :=
        lintegral_mono fun ω₂ ↦ by
          by_cases hbig : η < ‖L s ω₂ - L t ω₂‖
          · rw [indicator_of_mem hbig]; exact prob_le_one.trans le_add_self
          · rw [indicator_of_notMem hbig, add_zero, show (fun ω₁ : Ω₁ ↦ (ω₁, ω₂)) ⁻¹'
              {ω : Ω₁ × Ω₂ | ε < ‖Y s ω - Y t ω‖} =
                {ω₁ : Ω₁ | ε < |Y s (ω₁, ω₂) - Y t (ω₁, ω₂)|} by ext; simp [Real.norm_eq_abs]]
            exact (prob_subordinated_incr_abs_gt θ σ hW hL hs ht hε hη1
              (by simpa [Real.norm_eq_abs] using not_lt.mp hbig)).trans
              (ENNReal.ofReal_le_ofReal hη2)
    _ = ENNReal.ofReal (δ_real / 2) + P₂ {ω₂ | η < ‖L s ω₂ - L t ω₂‖} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const (measurableSet_lt measurable_const hL_diff.norm), one_mul]
    _ ≤ ENNReal.ofReal (δ_real / 2) + ENNReal.ofReal (δ_real / 2) := add_le_add_right hs_L _
    _ = ENNReal.ofReal δ_real := by
        rw [← ENNReal.ofReal_add (half_pos hδr_pos).le (half_pos hδr_pos).le, add_halves]

/-- **Subordinated Brownian motion is a Lévy process in probability**: for any pre-Brownian
motion $W$ with measurable continuous paths and any subordinator $L$,
$Y(t) = \theta L(t) + \sigma W(L(t))$ satisfies `IsLevyProcessInProb` under `P₁.prod P₂`. -/
theorem isLevyProcessInProb_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ}
    (hW : IsPreBrownianReal W P₁) (hWm : ∀ s : ℝ≥0, Measurable (W s))
    (hWc : ∀ ω₁, Continuous (W · ω₁)) (hL : IsSubordinator P₂ L) :
    IsLevyProcessInProb (P₁.prod P₂) (subordinatedBrownianMotion θ σ W L hL.nonneg) := by
  have : IsProbabilityMeasure P₁ := isProb_of_hasLaw_gaussian (hW.hasLaw_eval 0)
  have : IsProbabilityMeasure P₂ := hL.1.isProbabilityMeasure
  let grid (k n : ℕ) : ℝ≥0 :=
    ⟨(n : ℝ) / (2 : ℝ) ^ k, div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two k)⟩
  have hW_unc : Measurable (fun p : ℝ≥0 × Ω₁ ↦ W p.1 p.2) :=
    measurable_of_tendsto_metrizable (f := fun k (p : ℝ≥0 × Ω₁) ↦ W (dyadicGrid k p.1) p.2)
      (fun k ↦ (measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω₁ ↦ W (grid k q.1) q.2) fun n ↦ hWm (grid k n)).comp
        ((Nat.measurable_floor.comp (measurable_const.mul
          (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd))
      (tendsto_pi_nhds.mpr fun p ↦ (hWc p.2).continuousAt.tendsto.comp
        (dyadicGrid_tendsto_self p.1.2))
  have hY_meas : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable (subordinatedBrownianMotion θ σ W L hL.nonneg t) := by
    intro t ht
    rw [show subordinatedBrownianMotion θ σ W L hL.nonneg t =
      fun ω : Ω₁ × Ω₂ ↦ θ * L t ω.2 + σ * W ⟨L t ω.2, hL.nonneg ω.2 ht⟩ ω.1 from
        funext (subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg ht)]
    have hL_t : Measurable (fun ω : Ω₁ × Ω₂ ↦ L t ω.2) :=
      (hL.1.measurable_eval ht).comp measurable_snd
    exact (measurable_const.mul hL_t).add
      (measurable_const.mul (hW_unc.comp (hL_t.subtype_mk.prodMk measurable_fst)))
  have hY_zero : ∀ᵐ ω ∂(P₁.prod P₂), subordinatedBrownianMotion θ σ W L hL.nonneg 0 ω = 0 := by
    filter_upwards [QuasiMeasurePreserving.ae
      measurePreserving_fst.quasiMeasurePreserving hW.eval_zero_ae_eq_zero] with ω hω
    have hτ0 : (⟨L 0 ω.2, hL.nonneg ω.2 le_rfl⟩ : ℝ≥0) = 0 := by ext; exact hL.1.2.2 ω.2
    rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg le_rfl, hτ0, hL.1.2.2 ω.2]
    change θ * 0 + σ * W 0 ω.1 = 0; simp [hω]
  exact ⟨inferInstance, hY_meas, hY_zero,
    hasIndepIncrements_subordinatedBrownianMotion θ σ hW hL hY_meas,
    stationaryIncrements_subordinatedBrownianMotion θ σ hW hL hY_meas,
    stochasticContinuity_subordinatedBrownianMotion θ σ hW hL hY_meas⟩

/-- **Subordinated Brownian motion is a càdlàg Lévy process**: for a pathwise-continuous
Brownian motion $W$ starting at $0$ and an independent subordinator $L$,
$Y(t) = \theta L(t) + \sigma W(L(t))$ is a càdlàg Lévy process on `P₁.prod P₂`. -/
theorem isLevyProcess_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ}
    (hW : IsBrownianReal W P₁) (hWm : ∀ s : ℝ≥0, Measurable (W s))
    (hWc : ∀ ω₁, Continuous (W · ω₁)) (hW0 : ∀ ω₁, W 0 ω₁ = 0)
    (hL : IsSubordinator P₂ L) :
    IsLevyProcess (P₁.prod P₂) (subordinatedBrownianMotion θ σ W L hL.nonneg) := by
  refine ⟨isLevyProcessInProb_subordinatedBrownianMotion θ σ hW.toIsPreBrownianReal hWm hWc hL,
    fun ω ↦ isCadlag_subordinatedBrownianMotion_path θ σ hL.nonneg
      (hWc ω.1) (hL.1.2.1 ω.2) (hL.monotoneOn ω.2), fun ω ↦ ?_⟩
  have hτ0 : (⟨L 0 ω.2, hL.nonneg ω.2 le_rfl⟩ : ℝ≥0) = 0 := by ext; exact hL.1.2.2 ω.2
  rw [subordinatedBrownianMotion_of_nonneg θ σ W L hL.nonneg le_rfl, hτ0, hL.1.2.2 ω.2]
  change θ * 0 + σ * W 0 ω.1 = 0; simp [hW0 ω.1]

/-- **Marginal normal variance-mean mixture law of subordinated Brownian motion**: at any fixed
time $t \ge 0$, `subordinatedBrownianMotion θ σ W L hL.nonneg t` has the same distribution as
`normalVarianceMeanMix 0 θ σ V X` whenever $V \stackrel{d}{=} L(t)$ and $X \sim \mathcal{N}(0, 1)$
are independent. -/
theorem map_subordinatedBrownianMotion_eq_map_normalVarianceMeanMix {Ω₁ Ω₂ Ω' : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω']
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ}
    (hW : IsPreBrownianReal W P₁) (hWm : ∀ s : ℝ≥0, Measurable (W s))
    (hWc : ∀ ω₁, Continuous (W · ω₁)) (hL : IsSubordinator P₂ L) {t : ℝ} (ht : 0 ≤ t)
    {V X : Ω' → ℝ} (hVX : IndepFun V X P')
    (hV : HasLaw V (Measure.map (L t) P₂) P') (hX : HasLaw X (gaussianReal 0 1) P') :
    Measure.map (subordinatedBrownianMotion θ σ W L hL.nonneg t) (P₁.prod P₂) =
      Measure.map (normalVarianceMeanMix 0 θ σ V X) P' := by
  have : IsProbabilityMeasure P₁ := isProb_of_hasLaw_gaussian (hW.hasLaw_eval 0)
  have : IsProbabilityMeasure P₂ := hL.1.isProbabilityMeasure
  have hY_meas : Measurable (subordinatedBrownianMotion θ σ W L hL.nonneg t) :=
    (isLevyProcessInProb_subordinatedBrownianMotion θ σ hW hWm hWc hL).2.1 ht
  ext A hA
  rw [map_normalVarianceMeanMix_eq_prod_map 0 θ σ hV hVX hX, Measure.map_apply hY_meas hA,
    Measure.map_apply (by fun_prop) hA, Measure.prod_apply_symm (hY_meas hA),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
      0 + θ * p.1 + σ * Real.sqrt p.1 * p.2) hA)]
  simp_rw [prob_subordinated_eval_eq θ σ hW hL ht hA]
  rw [← lintegral_map (measurable_gaussianReal_nn hA) (hL.1.measurable_eval ht)]
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_map_iff (hL.1.measurable_eval ht).aemeasurable measurableSet_Ici).mpr
    (.of_forall fun ω₂ ↦ hL.nonneg ω₂ ht)] with v hv
  change gaussianReal (θ * v) (σ ^ 2 * v).toNNReal A =
    (gaussianReal 0 1) ((fun x : ℝ ↦ 0 + θ * v + σ * Real.sqrt v * x) ⁻¹' A)
  have haff := gaussianReal_affine_eq (μ := 0) (θ := θ * v) (c := σ * Real.sqrt v)
    (by rw [mul_pow, Real.sq_sqrt hv])
  rw [zero_add] at haff; rw [← haff, Measure.map_apply (by fun_prop) hA]; simp only [zero_add]

private lemma norm_one_sub_cexp_neg_mul_le {w : ℂ} (hw : 0 ≤ w.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - Complex.exp (-w * (x : ℂ))‖ ≤ max 2 ‖w‖ * min (1 : ℝ) x := by
  rcases le_total 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]
    exact ((norm_sub_le _ _).trans (by
      rw [norm_one, Complex.norm_exp]
      linarith [Real.exp_le_one_iff.mpr (show (-w * (x : ℂ)).re ≤ 0 by simp; nlinarith)])).trans
      (le_max_left 2 ‖w‖)
  · rw [min_eq_right hx1]
    have hmul : ‖1 - Complex.exp (-w * (x : ℂ))‖ ≤ ‖w‖ * x := by
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * w * (x : ℂ)))
        (f' := fun s : ℝ ↦ -(w * (x : ℂ)) * Complex.exp (-(s : ℂ) * w * (x : ℂ))) (C := ‖w‖ * x)
        (fun s _ ↦ by
          simpa [mul_comm, neg_mul] using
            ((((Complex.ofRealCLM.hasDerivAt (x := s)).neg).mul_const w).mul_const
              (x : ℂ)).cexp.hasDerivWithinAt)
        (fun s hs ↦ by
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx,
            Complex.norm_exp]
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (by simp [neg_mul]; nlinarith [mul_nonneg hs.1 hw]))
            (mul_nonneg (norm_nonneg w) hx)).trans_eq (mul_one _))
        (convex_Icc 0 1) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    exact hmul.trans (by gcongr; exact le_max_right 2 ‖w‖)

/-- **Complex Laplace transform of a zero-drift subordinator**: for any $w \in \mathbb{C}$ with
$\mathrm{Re}(w) \ge 0$ and any $t \ge 0$,
$\mathbb{E}[e^{-w L(t)}] = \exp(-t \int_{(0, \infty)} (1 - e^{-w x})\,Q(dx))$. -/
theorem HasZeroDriftSubordinatorLaw.laplace_complex_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (hL : HasZeroDriftSubordinatorLaw P L Q) {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 0 ≤ w.re) :
    ∫ ω, Complex.exp (-w * (L t ω : ℂ)) ∂P =
      Complex.exp (-(t : ℂ) * ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-w * (x : ℂ))) ∂Q) := by
  have hsub : IsSubordinator P L := (hasZeroDriftSubordinatorLaw_iff.mp hL).1
  have hQ : IsSubordinatorLevyMeasure Q := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.1
  have hlap := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.2
  have : IsProbabilityMeasure P := hsub.1.isProbabilityMeasure
  have hLt_meas : Measurable (L t) := hsub.1.measurable_eval ht
  have hLt_nn : ∀ ω, 0 ≤ L t ω := fun ω ↦ hsub.nonneg ω ht
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F (z : ℂ) : ℂ := ∫ ω, Complex.exp (-z * (L t ω : ℂ)) ∂P
  let H (z : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-z * (x : ℂ))) ∂Q
  let G (z : ℂ) : ℂ := Complex.exp (-(t : ℂ) * H z)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hre_ball {w₀ z : ℂ} (hz : z ∈ Metric.ball w₀ (w₀.re / 2)) : w₀.re / 2 ≤ z.re := by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm (z - w₀)).trans_lt hz)).1, Complex.sub_re z w₀]
  have hd_exp (c z : ℂ) : HasDerivAt (fun u ↦ Complex.exp (-u * c))
      (-c * Complex.exp (-z * c)) z := by
    simpa [mul_comm] using (show HasDerivAt (fun u : ℂ ↦ -u * c) (-c) z by
      simpa using (hasDerivAt_id z).neg.mul_const c).cexp
  have hF_diff : DifferentiableOn ℂ F U := fun w₀ (hw₀ : 0 < w₀.re) ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ (half_pos hw₀))
      (.of_forall fun _ ↦ by fun_prop) (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
        rw [Complex.norm_exp, Real.exp_le_one_iff]; simp; nlinarith [hLt_nn ω, hw₀.le]))
      (by fun_prop) (ae_of_all _ fun ω z hz ↦ by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hLt_nn ω), Complex.norm_exp,
          show (-z * (L t ω : ℂ)).re = -z.re * L t ω by simp]
        have h1 : L t ω * Real.exp (-(w₀.re / 2) * L t ω) ≤ (w₀.re / 2)⁻¹ := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
            inv_mul_eq_div, le_div_iff₀ (half_pos hw₀), mul_comm (L t ω) _]
          linarith [Real.add_one_le_exp ((w₀.re / 2) * L t ω)]
        exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [hre_ball hz, hLt_nn ω])) (hLt_nn ω)).trans h1))
      (integrable_const _) (ae_of_all _ fun ω z _ ↦ hd_exp (L t ω : ℂ) z))
      |>.2.differentiableAt.differentiableWithinAt
  have hmin_int : IntegrableOn (fun x : ℝ ↦ min (1 : ℝ) x) (Ioi (0 : ℝ)) Q :=
    IsSubordinatorLevyMeasure.integrableOn_min_one hQ
  have hH_diff : DifferentiableOn ℂ H U := fun w₀ (hw₀ : 0 < w₀.re) ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q.restrict (Ioi (0 : ℝ)))
      (F := fun z (x : ℝ) ↦ 1 - Complex.exp (-z * (x : ℂ)))
      (F' := fun z (x : ℝ) ↦ (x : ℂ) * Complex.exp (-z * (x : ℂ)))
      (bound := fun x : ℝ ↦ max 1 (w₀.re / 2)⁻¹ * min (1 : ℝ) x)
      (Metric.ball_mem_nhds w₀ (half_pos hw₀)) (.of_forall fun _ ↦ by fun_prop)
      ((hmin_int.const_mul (max 2 ‖w₀‖)).mono' (by fun_prop)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact norm_one_sub_cexp_neg_mul_le hw₀.le hx.le))
      (by fun_prop) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
          show (-z * (x : ℂ)).re = -z.re * x by simp]
        rcases le_total 1 x with hx1 | hx1
        · rw [min_eq_left hx1, mul_one]
          have h1 : x * Real.exp (-(w₀.re / 2) * x) ≤ (w₀.re / 2)⁻¹ := by
            rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
              inv_mul_eq_div, le_div_iff₀ (half_pos hw₀), mul_comm x _]
            linarith [Real.add_one_le_exp ((w₀.re / 2) * x)]
          exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [hre_ball hz, hx.le])) hx.le).trans h1).trans
            (le_max_right (1 : ℝ) (w₀.re / 2)⁻¹)
        · rw [min_eq_right hx1]
          exact ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (by nlinarith [hre_ball hz, hx.le])) hx.le).trans_eq (mul_one x)).trans
            (by simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) hx.le))
      (hmin_int.const_mul (max 1 (w₀.re / 2)⁻¹)) (ae_of_all _ fun x z _ ↦ by
        convert (hasDerivAt_const z (1 : ℂ)).sub (hd_exp (x : ℂ) z) using 1; ring))
      |>.2.differentiableAt.differentiableWithinAt
  have hreal_eq (lam : ℝ) (hlam : 0 < lam) : F (lam : ℂ) = G (lam : ℂ) := by
    simp only [G, show F (lam : ℂ) = ((∫ ω, Real.exp (-lam * L t ω) ∂P : ℝ) : ℂ) from
        (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.ofReal_exp])).trans
          (integral_ofReal (𝕜 := ℂ)),
      show H (lam : ℂ) = ((∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q : ℝ) : ℂ) from
        (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Complex.ofReal_exp]).trans
          (integral_ofReal (𝕜 := ℂ)),
      hlap ht hlam.le, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heqU : EqOn F G U := (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_const _).mul hH_diff).cexp.analyticOnNhd hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U])
    ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha_zero))
      (.of_forall fun n h1 ↦ by linarith [Complex.ofReal_eq_one.mp h1, ha_pos n])).frequently
      (Eventually.of_forall fun n ↦ hreal_eq (1 + a n) (by linarith [ha_pos n])).frequently)
  let wseq (n : ℕ) : ℂ := w + (a n : ℂ)
  have hwseq_lim : Tendsto wseq atTop (𝓝 w) := by
    simpa [wseq] using
      tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ha_zero)
  have hF_lim : Tendsto (fun n ↦ F (wseq n)) atTop (𝓝 (F w)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop)
      (integrable_const 1) (fun n ↦ .of_forall fun ω ↦ by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have : (-wseq n * (L t ω : ℂ)).re = -(w.re + a n) * L t ω := by simp [wseq]
        rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ha_pos n]) (hLt_nn ω))
      (.of_forall fun ω ↦ ((Complex.continuous_exp.comp
        (continuous_id.neg.mul continuous_const)).continuousAt.tendsto).comp hwseq_lim)
  have hG_lim : Tendsto (fun n ↦ G (wseq n)) atTop (𝓝 (G w)) :=
    ((continuous_const.mul continuous_id).cexp.continuousAt.tendsto).comp
      (tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ max 2 (‖w‖ + 1) * min (1 : ℝ) x)
        (fun _ ↦ by fun_prop) (hmin_int.const_mul (max 2 (‖w‖ + 1)))
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
          have ha_le1 : a n ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          exact (norm_one_sub_cexp_neg_mul_le (by simp [wseq]; linarith [ha_pos n]) hx.le).trans
            (mul_le_mul_of_nonneg_right (max_le_max_left 2
              ((norm_add_le w (a n : ℂ)).trans (by simp [abs_of_pos (ha_pos n), ha_le1])))
              (le_min zero_le_one hx.le)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          exact ((continuous_const.sub (Complex.continuous_exp.comp
            (continuous_id.neg.mul continuous_const))).continuousAt.tendsto).comp hwseq_lim))
  exact tendsto_nhds_unique hF_lim (Tendsto.congr' (Eventually.of_forall fun n ↦
    (heqU (by change 0 < (w + (a n : ℂ)).re; simp; linarith [ha_pos n])).symm) hG_lim)

/-- **Characteristic function of subordinated Brownian motion**: for a Brownian motion $W$ and
an independent zero-drift subordinator $L$ with Lévy measure $Q$, at any $t \ge 0$ and
$u \in \mathbb{R}$,
$\mathbb{E}[\exp(i u Y(t))] =
\exp(-t \int_{(0, \infty)} (1 - \exp(i (\theta u + i \sigma^2 u^2 / 2) x))\,Q(dx))$. -/
theorem charFun_subordinatedBrownianMotion {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} {Q : Measure ℝ}
    (hW : IsBrownianReal W P₁) (hWm : ∀ s : ℝ≥0, Measurable (W s))
    (hL : HasZeroDriftSubordinatorLaw P₂ L Q) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) *
        (subordinatedBrownianMotion θ σ W L
          (hasZeroDriftSubordinatorLaw_iff.mp hL).1.nonneg t ω : ℂ)) ∂(P₁.prod P₂) =
      Complex.exp (-(t : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        (1 - Complex.exp (Complex.I *
          ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (x : ℂ))) ∂Q) := by
  have hsub : IsSubordinator P₂ L := (hasZeroDriftSubordinatorLaw_iff.mp hL).1
  have : IsProbabilityMeasure P₁ := isProb_of_hasLaw_gaussian (hW.hasLaw_eval 0)
  have : IsProbabilityMeasure P₂ := hsub.1.isProbabilityMeasure
  let Y := subordinatedBrownianMotion θ σ W L hsub.nonneg
  have hY_aemeas : AEMeasurable (Y t) (P₁.prod P₂) :=
    aemeasurable_eval_subordinatedBrownianMotion θ σ hWm hW.cont hsub ht
  have hint : Integrable
      (fun ω : Ω₁ × Ω₂ ↦ Complex.exp (Complex.I * (u : ℂ) * (Y t ω : ℂ))) (P₁.prod P₂) := by
    refine Integrable.of_bound ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).measurable.comp_aemeasurable
      hY_aemeas).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [show Complex.I * (u : ℂ) * (Y t ω : ℂ) = ((u * Y t ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod_symm _ hint]
  have hinner : ∀ ω₂ : Ω₂,
      (∫ ω₁, Complex.exp (Complex.I * (u : ℂ) * (Y t (ω₁, ω₂) : ℂ)) ∂P₁) =
        Complex.exp (Complex.I *
          ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (L t ω₂ : ℂ)) := by
    intro ω₂; have hnn : 0 ≤ L t ω₂ := hsub.nonneg ω₂ ht; let τ : ℝ≥0 := ⟨L t ω₂, hnn⟩
    have hfun : (fun ω₁ : Ω₁ ↦ Y t (ω₁, ω₂)) = fun ω₁ ↦ θ * L t ω₂ + σ * W τ ω₁ :=
      funext fun ω₁ ↦ subordinatedBrownianMotion_of_nonneg θ σ W L hsub.nonneg ht _
    have hlaw := hasLaw_affine_centered_gaussian
      (hW.toIsPreBrownianReal.hasLaw_eval τ) (θ * L t ω₂) σ
    rw [← hfun] at hlaw
    simp_rw [show ∀ ω₁ : Ω₁, Complex.exp (Complex.I * (u : ℂ) * (Y t (ω₁, ω₂) : ℂ)) =
        Complex.exp (((u : ℂ) * (Y t (ω₁, ω₂) : ℂ)) * Complex.I) by intro ω₁; congr 1; ring]
    rw [← integral_map hlaw.aemeasurable (by fun_prop)
      (f := fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)),
      hlaw.map_eq, ← charFun_apply_real, charFun_gaussianReal]
    congr 1; have hτ_coe : (τ : ℝ) = L t ω₂ := rfl
    rw [hτ_coe, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hnn)]; push_cast
    linear_combination -(σ : ℂ) ^ 2 * (L t ω₂ : ℂ) * (u : ℂ) ^ 2 / 2 * Complex.I_sq
  rw [show (fun ω₂ : Ω₂ ↦ ∫ ω₁, Complex.exp (Complex.I * (u : ℂ) * (Y t (ω₁, ω₂) : ℂ)) ∂P₁) =
      fun ω₂ : Ω₂ ↦ Complex.exp (Complex.I *
        ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) *
        (L t ω₂ : ℂ)) from funext hinner]
  let w : ℂ := -Complex.I * ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2)
  have hw_def : w = ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) + ((-(θ * u) : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]; push_cast
    linear_combination -((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * Complex.I_sq
  have hw_re : 0 ≤ w.re := by
    rw [hw_def, Complex.add_re, Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]; positivity
  simp_rw [show ∀ z : ℂ,
    Complex.I * ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * z = -w * z by
      intro z; dsimp only [w]; ring]
  exact HasZeroDriftSubordinatorLaw.laplace_complex_eq hL ht hw_re

end SubordinatedBrownianMotion

end Papers.arxiv_2105_03071
