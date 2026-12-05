module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anni Sapountzi, Sandjai Bhulai, Ilja
   Cornelisz, Chris van Klaveren, "Personalized Stopping Rules in Bayesian Adaptive Mastery
   Assessment", arXiv:2103.03766v1, https://arxiv.org/abs/2103.03766v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03766.ScoreModel
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Optimal Stopping Bellman Equation, Uncertainty Separation, and Linear Ansatz Erratum

Formalization of the POMDP information-state transition kernel, the discounted Bellman optimality
equation, contraction fixed-point theory, structural monotonicity, uncertainty separation, and
affine-ansatz counterexamples from Section 3.1 and Section 4.3.

## Main declarations

- `Papers.«arxiv-2103.03766».InfoState`, `Papers.«arxiv-2103.03766».mkInfoState`,
  `Papers.«arxiv-2103.03766».stepCorrect`, `Papers.«arxiv-2103.03766».stepIncorrect`,
  `Papers.«arxiv-2103.03766».pomdpContinueKernel`.
- `Papers.«arxiv-2103.03766».continuationFun`, `Papers.«arxiv-2103.03766».continuationOp`,
  `Papers.«arxiv-2103.03766».bellmanFun`, `Papers.«arxiv-2103.03766».bellmanOp`,
  `Papers.«arxiv-2103.03766».optimalValue`, `Papers.«arxiv-2103.03766».optimalDecision`,
  `Papers.«arxiv-2103.03766».monotone_optimalValue_alpha`,
  `Papers.«arxiv-2103.03766».antitone_optimalValue_beta`,
  `Papers.«arxiv-2103.03766».antitone_optimalValue_gamma`.
- `Papers.«arxiv-2103.03766».expectScorePost_incorrect_lt`,
  `Papers.«arxiv-2103.03766».stateUnc`,
  `Papers.«arxiv-2103.03766».uncertainty_separation_witness`.
- `Papers.«arxiv-2103.03766».stateS1`, `Papers.«arxiv-2103.03766».stateS2`,
  `Papers.«arxiv-2103.03766».paperLinearAnsatz`,
  `Papers.«arxiv-2103.03766».no_nonconstant_affine_fixedPt_bellmanOp`.

## Source correspondence

- `paper.tex`:
  - Section 3.1: `InfoState`, `pomdpContinueKernel`, `continuationFun`, `bellmanOp`,
    `contractingWith_bellmanOp`, `optimalValue`, `optimalValue_eq_bellmanFun`, `optimalDecision`.
  - Section 4.3: `expectScorePost_incorrect_lt`, `stateUnc`, `uncertainty_separation_witness`,
    `stateS1`, `stateS2`, `paperLinearAnsatz`, `no_nonconstant_affine_fixedPt_bellmanOp`.

## Formalization Notes

1. Section 4.3 proposes $V(\alpha, \beta, n, \gamma) = \alpha + \beta - 0.71 n - 0.37 \gamma$ and
   claims $V(s_2) = 2.35$ and $V(s_1) = 2.5$ at $s_1 = (8, 2, 10, 12)$ and $s_2 = (6, 4, 10, 12)$.
   In fact `paperLinearAnsatz` equals $-1.54$ at both states (`paperLinearAnsatz_s1_eq_s2`),
   its continuation integral is negative at both states, and no nonconstant affine function
   satisfies the Bellman optimality equation everywhere.
-/

@[expose] public section

namespace Papers.arxiv_2103_03766

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Information state and POMDP transition kernel -/

section InfoStateAndKernel

/-- Bayesian information state $(\alpha, \beta, n, \gamma) \in (0, \infty)^4$. -/
abbrev InfoState := Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)

/-- Construct an `InfoState` from four strictly positive real parameters. -/
def mkInfoState (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) (hγ : 0 < γ) :
    InfoState := (⟨α, hα⟩, ⟨β, hβ⟩, ⟨n, hn⟩, ⟨γ, hγ⟩)

/-- Definitional equality for `mkInfoState`. -/
theorem mkInfoState_def (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) (hγ : 0 < γ) :
    mkInfoState α β n γ hα hβ hn hγ = (⟨α, hα⟩, ⟨β, hβ⟩, ⟨n, hn⟩, ⟨γ, hγ⟩) := rfl

/-- Beta success parameter $\alpha$. -/
def infoAlpha (s : InfoState) : ℝ := s.1.1
/-- Beta failure parameter $\beta$. -/
def infoBeta (s : InfoState) : ℝ := s.2.1.1
/-- Gamma shape parameter $n$. -/
def infoN (s : InfoState) : ℝ := s.2.2.1.1
/-- Gamma rate parameter $\gamma$. -/
def infoGamma (s : InfoState) : ℝ := s.2.2.2.1

/-- Definitional equality for `infoAlpha`. -/
theorem infoAlpha_def (s : InfoState) : infoAlpha s = s.1.1 := rfl
/-- Definitional equality for `infoBeta`. -/
theorem infoBeta_def (s : InfoState) : infoBeta s = s.2.1.1 := rfl
/-- Definitional equality for `infoN`. -/
theorem infoN_def (s : InfoState) : infoN s = s.2.2.1.1 := rfl
/-- Definitional equality for `infoGamma`. -/
theorem infoGamma_def (s : InfoState) : infoGamma s = s.2.2.2.1 := rfl

/-- Strict positivity of `infoAlpha s`. -/
theorem infoAlpha_pos (s : InfoState) : 0 < infoAlpha s := s.1.2
/-- Strict positivity of `infoBeta s`. -/
theorem infoBeta_pos (s : InfoState) : 0 < infoBeta s := s.2.1.2
/-- Strict positivity of `infoN s`. -/
theorem infoN_pos (s : InfoState) : 0 < infoN s := s.2.2.1.2
/-- Strict positivity of `infoGamma s`. -/
theorem infoGamma_pos (s : InfoState) : 0 < infoGamma s := s.2.2.2.2

/-- Alpha coordinate of `mkInfoState`. -/
@[simp, grind =] theorem infoAlpha_mkInfoState (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hγ : 0 < γ) : infoAlpha (mkInfoState α β n γ hα hβ hn hγ) = α := rfl
/-- Beta coordinate of `mkInfoState`. -/
@[simp, grind =] theorem infoBeta_mkInfoState (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hγ : 0 < γ) : infoBeta (mkInfoState α β n γ hα hβ hn hγ) = β := rfl
/-- Shape coordinate of `mkInfoState`. -/
@[simp, grind =] theorem infoN_mkInfoState (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hγ : 0 < γ) : infoN (mkInfoState α β n γ hα hβ hn hγ) = n := rfl
/-- Rate coordinate of `mkInfoState`. -/
@[simp, grind =] theorem infoGamma_mkInfoState (α β n γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hn : 0 < n) (hγ : 0 < γ) : infoGamma (mkInfoState α β n γ hα hβ hn hγ) = γ := rfl

private lemma infoState_ext {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂)
    (hβ : infoBeta s₁ = infoBeta s₂) (hn : infoN s₁ = infoN s₂)
    (hγ : infoGamma s₁ = infoGamma s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨n₁, _⟩, ⟨g₁, _⟩⟩
  rcases s₂ with ⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨n₂, _⟩, ⟨g₂, _⟩⟩
  simp only [infoAlpha_def, infoBeta_def, infoN_def, infoGamma_def] at hα hβ hn hγ
  subst hα hβ hn hγ; rfl

/-- Continuity of `infoAlpha`. -/
@[fun_prop] theorem continuous_infoAlpha : Continuous infoAlpha :=
  continuous_subtype_val.comp continuous_fst
/-- Continuity of `infoBeta`. -/
@[fun_prop] theorem continuous_infoBeta : Continuous infoBeta :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
/-- Continuity of `infoN`. -/
@[fun_prop] theorem continuous_infoN : Continuous infoN :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
/-- Continuity of `infoGamma`. -/
@[fun_prop] theorem continuous_infoGamma : Continuous infoGamma :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
/-- Measurability of `infoAlpha`. -/
@[fun_prop] theorem measurable_infoAlpha : Measurable infoAlpha := continuous_infoAlpha.measurable
/-- Measurability of `infoBeta`. -/
@[fun_prop] theorem measurable_infoBeta : Measurable infoBeta := continuous_infoBeta.measurable
/-- Measurability of `infoN`. -/
@[fun_prop] theorem measurable_infoN : Measurable infoN := continuous_infoN.measurable
/-- Measurability of `infoGamma`. -/
@[fun_prop] theorem measurable_infoGamma : Measurable infoGamma := continuous_infoGamma.measurable

/-- Information-state update after a correct response in time `t` (clamped at `0`). -/
noncomputable def stepCorrect (s : InfoState) (t : ℝ) : InfoState :=
  mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (infoGamma s + max t 0)
    (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
    (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _))

/-- Information-state update after an incorrect response in time `t` (clamped at `0`). -/
noncomputable def stepIncorrect (s : InfoState) (t : ℝ) : InfoState :=
  mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (infoGamma s + max t 0)
    (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
    (add_pos_of_pos_of_nonneg (infoGamma_pos s) (le_max_right _ _))

/-- Alpha projection of `stepCorrect`. -/
@[simp, grind =] theorem infoAlpha_stepCorrect (s : InfoState) (t : ℝ) :
    infoAlpha (stepCorrect s t) = infoAlpha s + 1 := rfl
/-- Beta projection of `stepCorrect`. -/
@[simp, grind =] theorem infoBeta_stepCorrect (s : InfoState) (t : ℝ) :
    infoBeta (stepCorrect s t) = infoBeta s := rfl
/-- Shape projection of `stepCorrect`. -/
@[simp, grind =] theorem infoN_stepCorrect (s : InfoState) (t : ℝ) :
    infoN (stepCorrect s t) = infoN s + 1 := rfl
/-- Rate projection of `stepCorrect`. -/
@[simp, grind =] theorem infoGamma_stepCorrect (s : InfoState) (t : ℝ) :
    infoGamma (stepCorrect s t) = infoGamma s + max t 0 := rfl
/-- Alpha projection of `stepIncorrect`. -/
@[simp, grind =] theorem infoAlpha_stepIncorrect (s : InfoState) (t : ℝ) :
    infoAlpha (stepIncorrect s t) = infoAlpha s := rfl
/-- Beta projection of `stepIncorrect`. -/
@[simp, grind =] theorem infoBeta_stepIncorrect (s : InfoState) (t : ℝ) :
    infoBeta (stepIncorrect s t) = infoBeta s + 1 := rfl
/-- Shape projection of `stepIncorrect`. -/
@[simp, grind =] theorem infoN_stepIncorrect (s : InfoState) (t : ℝ) :
    infoN (stepIncorrect s t) = infoN s + 1 := rfl
/-- Rate projection of `stepIncorrect`. -/
@[simp, grind =] theorem infoGamma_stepIncorrect (s : InfoState) (t : ℝ) :
    infoGamma (stepIncorrect s t) = infoGamma s + max t 0 := rfl

/-- On nonnegative response times, `stepCorrect` adds `t` directly to $\gamma$. -/
theorem stepCorrect_of_nonneg {s : InfoState} {t : ℝ} (ht : 0 ≤ t) :
    stepCorrect s t = mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (infoGamma s + t)
      (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
      (add_pos_of_pos_of_nonneg (infoGamma_pos s) ht) :=
  infoState_ext rfl rfl rfl (by simp [max_eq_left ht])

/-- On nonnegative response times, `stepIncorrect` adds `t` directly to $\gamma$. -/
theorem stepIncorrect_of_nonneg {s : InfoState} {t : ℝ} (ht : 0 ≤ t) :
    stepIncorrect s t = mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (infoGamma s + t)
      (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
      (add_pos_of_pos_of_nonneg (infoGamma_pos s) ht) :=
  infoState_ext rfl rfl rfl (by simp [max_eq_left ht])

/-- Joint continuity of `stepCorrect` on `InfoState × ℝ`. -/
@[fun_prop] theorem continuous_stepCorrect :
    Continuous fun p : InfoState × ℝ ↦ stepCorrect p.1 p.2 :=
  (((continuous_infoAlpha.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
    ((continuous_infoBeta.comp continuous_fst |>.subtype_mk _).prodMk
      ((((continuous_infoN.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
        (((continuous_infoGamma.comp continuous_fst).add
          (continuous_snd.max continuous_const)).subtype_mk _)))

/-- Joint continuity of `stepIncorrect` on `InfoState × ℝ`. -/
@[fun_prop] theorem continuous_stepIncorrect :
    Continuous fun p : InfoState × ℝ ↦ stepIncorrect p.1 p.2 :=
  (continuous_infoAlpha.comp continuous_fst |>.subtype_mk _).prodMk
    ((((continuous_infoBeta.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
      ((((continuous_infoN.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
        (((continuous_infoGamma.comp continuous_fst).add
          (continuous_snd.max continuous_const)).subtype_mk _)))

/-- Joint measurability of `stepCorrect` on `InfoState × ℝ`. -/
@[fun_prop] theorem measurable_stepCorrect :
    Measurable fun p : InfoState × ℝ ↦ stepCorrect p.1 p.2 := continuous_stepCorrect.measurable

/-- Joint measurability of `stepIncorrect` on `InfoState × ℝ`. -/
@[fun_prop] theorem measurable_stepIncorrect :
    Measurable fun p : InfoState × ℝ ↦ stepIncorrect p.1 p.2 := continuous_stepIncorrect.measurable

private lemma measurable_pomdpTimeMeasure_map {f : InfoState → ℝ → InfoState}
    (hf : Measurable fun p : InfoState × ℝ ↦ f p.1 p.2) :
    Measurable fun s : InfoState ↦
      (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
        (f s) := by
  have heq : (fun s : InfoState ↦
      (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
        (f s)) = fun s ↦ (expMeasure 1).map fun e ↦ f s
          (TauCeti.Probability.generalizedParetoMap (infoGamma s / infoN s) (1 / infoN s) e) := by
    funext s
    have hfs : Measurable (f s) := hf.comp measurable_prodMk_left
    rw [TauCeti.Probability.generalizedParetoMeasure_of_pos
        (div_pos (infoGamma_pos s) (infoN_pos s)),
      Measure.map_map hfs (TauCeti.Probability.measurable_generalizedParetoMap _ _)]
    rfl
  rw [heq]; let _ := isProbabilityMeasure_expMeasure one_pos
  refine TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (ν := expMeasure 1) ?_
  exact hf.comp (measurable_fst.prodMk
    (TauCeti.Probability.measurable_uncurry_generalizedParetoMap.comp
      ((((measurable_infoGamma.comp measurable_fst).div
        (measurable_infoN.comp measurable_fst)).prodMk
        (measurable_const.div (measurable_infoN.comp measurable_fst))).prodMk measurable_snd)))

/-- POMDP one-step continuation transition kernel on information states. -/
noncomputable def pomdpContinueKernel : Kernel InfoState InfoState where
  toFun s :=
    ENNReal.ofReal (infoAlpha s / (infoAlpha s + infoBeta s)) •
        (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
          (stepCorrect s) +
      ENNReal.ofReal (infoBeta s / (infoAlpha s + infoBeta s)) •
        (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
          (stepIncorrect s)
  measurable' := by
    refine Measure.measurable_measure.2 fun A hA ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((measurable_infoAlpha.div
      (measurable_infoAlpha.add measurable_infoBeta)).ennreal_ofReal.mul
        ((Measure.measurable_coe hA).comp
          (measurable_pomdpTimeMeasure_map measurable_stepCorrect))).add
      ((measurable_infoBeta.div (measurable_infoAlpha.add measurable_infoBeta)).ennreal_ofReal.mul
        ((Measure.measurable_coe hA).comp
          (measurable_pomdpTimeMeasure_map measurable_stepIncorrect)))

/-- Definitional equality for `pomdpContinueKernel`. -/
theorem pomdpContinueKernel_def :
    pomdpContinueKernel.toFun = fun s ↦
      ENNReal.ofReal (infoAlpha s / (infoAlpha s + infoBeta s)) •
          (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
            (stepCorrect s) +
        ENNReal.ofReal (infoBeta s / (infoAlpha s + infoBeta s)) •
          (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
            (stepIncorrect s) := rfl

/-- Pointwise evaluation of `pomdpContinueKernel`. -/
theorem pomdpContinueKernel_apply (s : InfoState) :
    pomdpContinueKernel s =
      ENNReal.ofReal (infoAlpha s / (infoAlpha s + infoBeta s)) •
          (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
            (stepCorrect s) +
        ENNReal.ofReal (infoBeta s / (infoAlpha s + infoBeta s)) •
          (TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)).map
            (stepIncorrect s) := rfl

/-- `pomdpContinueKernel` is a Markov kernel. -/
instance instIsMarkovKernelPomdpContinueKernel : IsMarkovKernel pomdpContinueKernel where
  isProbabilityMeasure s := by
    let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
    let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
      (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
    have hcm : Measurable (stepCorrect s) := measurable_stepCorrect.comp measurable_prodMk_left
    have him : Measurable (stepIncorrect s) := measurable_stepIncorrect.comp measurable_prodMk_left
    constructor; rw [pomdpContinueKernel_apply]
    change ENNReal.ofReal (infoAlpha s / (infoAlpha s + infoBeta s)) *
        (ν.map (stepCorrect s)) univ +
      ENNReal.ofReal (infoBeta s / (infoAlpha s + infoBeta s)) *
        (ν.map (stepIncorrect s)) univ = 1
    rw [Measure.map_apply hcm MeasurableSet.univ, Measure.map_apply him MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add
        (div_nonneg (infoAlpha_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le)
        (div_nonneg (infoBeta_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le),
      ← add_div, div_self (add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne', ENNReal.ofReal_one]

/-- Expectation of a bounded measurable observable under `pomdpContinueKernel s`. -/
theorem integral_pomdpContinueKernel {V : InfoState → ℝ} (hVm : Measurable V)
    (hVb : ∃ C, ∀ s, |V s| ≤ C) (s : InfoState) :
    ∫ s', V s' ∂pomdpContinueKernel s =
      (infoAlpha s / (infoAlpha s + infoBeta s)) * (∫ t, V (stepCorrect s t)
          ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)) +
        (infoBeta s / (infoAlpha s + infoBeta s)) * (∫ t, V (stepIncorrect s t)
          ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)) := by
  obtain ⟨C, hC⟩ := hVb
  let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
  have hcm : Measurable (stepCorrect s) := measurable_stepCorrect.comp measurable_prodMk_left
  have him : Measurable (stepIncorrect s) := measurable_stepIncorrect.comp measurable_prodMk_left
  let _ : IsFiniteMeasure (ν.map (stepCorrect s)) :=
    ⟨by rw [Measure.map_apply hcm MeasurableSet.univ, preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (ν.map (stepIncorrect s)) :=
    ⟨by rw [Measure.map_apply him MeasurableSet.univ, preimage_univ, measure_univ]
        exact ENNReal.one_lt_top⟩
  have hic : Integrable V (ν.map (stepCorrect s)) := Integrable.of_bound
    (hVm.aestronglyMeasurable : AEStronglyMeasurable V (ν.map (stepCorrect s))) C
    (ae_of_all (ν.map (stepCorrect s)) fun x ↦ by simpa using hC x)
  have hii : Integrable V (ν.map (stepIncorrect s)) := Integrable.of_bound
    (hVm.aestronglyMeasurable : AEStronglyMeasurable V (ν.map (stepIncorrect s))) C
    (ae_of_all (ν.map (stepIncorrect s)) fun x ↦ by simpa using hC x)
  rw [pomdpContinueKernel_apply]
  change ∫ s', V s' ∂(ENNReal.ofReal (infoAlpha s / (infoAlpha s + infoBeta s)) •
      (ν.map (stepCorrect s)) +
    ENNReal.ofReal (infoBeta s / (infoAlpha s + infoBeta s)) • (ν.map (stepIncorrect s))) = _
  rw [integral_add_measure (hic.smul_measure ENNReal.ofReal_ne_top)
      (hii.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal
      (div_nonneg (infoAlpha_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le),
    ENNReal.toReal_ofReal
      (div_nonneg (infoBeta_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le),
    smul_eq_mul, smul_eq_mul, integral_map hcm.aemeasurable hVm.aestronglyMeasurable,
    integral_map him.aemeasurable hVm.aestronglyMeasurable]

end InfoStateAndKernel

/-! ### Bellman equation and fixed-point theory -/

section BellmanAndFixedPoint

/-- One-step Bellman continuation value functional $Q(V)(s)$. -/
noncomputable def continuationFun (d η : ℝ) (V : InfoState → ℝ) (s : InfoState) : ℝ :=
  ∫ t, (infoAlpha s / (infoAlpha s + infoBeta s)) * (max (1 - t / d) 0 + η * V (stepCorrect s t)) +
      (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (stepIncorrect s t))
    ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)

/-- Definitional equality for `continuationFun`. -/
theorem continuationFun_def (d η : ℝ) (V : InfoState → ℝ) (s : InfoState) :
    continuationFun d η V s =
      ∫ t, (infoAlpha s / (infoAlpha s + infoBeta s)) *
          (max (1 - t / d) 0 + η * V (stepCorrect s t)) +
        (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (stepIncorrect s t))
      ∂TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s) := rfl

/-- Explicit $(0, \infty)$ Lomax integral representation of `continuationFun`. -/
theorem continuationFun_eq_integral_Ioi (d η : ℝ) (V : InfoState → ℝ) (s : InfoState) :
    continuationFun d η V s =
      ∫ t in Ioi 0,
        ((infoAlpha s / (infoAlpha s + infoBeta s)) *
            (max (1 - t / d) 0 + η * V (stepCorrect s t)) +
          (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (stepIncorrect s t))) *
          ((infoN s / (infoGamma s + t)) * (infoGamma s / (infoGamma s + t)) ^ infoN s) := by
  rw [continuationFun_def, TauCeti.Probability.integral_generalizedParetoMeasure_eq]
  simp_rw [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun (t : ℝ) (ht : t ∉ Ioi (0 : ℝ)) ↦ by
    rw [TauCeti.Probability.generalizedParetoPDFReal_of_nonpos (not_lt.mp fun hlt ↦ ht hlt),
      zero_mul])]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [generalizedParetoPDFReal_div_inv_eq (infoN_pos s) (infoGamma_pos s) ht, mul_comm]

private noncomputable def expNextC (s : InfoState) (e : ℝ) : InfoState :=
  mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1) (infoGamma s * Real.exp (e / infoN s))
    (add_pos (infoAlpha_pos s) one_pos) (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
    (mul_pos (infoGamma_pos s) (Real.exp_pos _))

private noncomputable def expNextI (s : InfoState) (e : ℝ) : InfoState :=
  mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1) (infoGamma s * Real.exp (e / infoN s))
    (infoAlpha_pos s) (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
    (mul_pos (infoGamma_pos s) (Real.exp_pos _))

private noncomputable def expOneIntegrand (d η : ℝ) (V : InfoState → ℝ) (s : InfoState)
    (e : ℝ) : ℝ :=
  (infoAlpha s / (infoAlpha s + infoBeta s)) *
      (max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0 + η * V (expNextC s e)) +
    (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (expNextI s e))

/-- Exponential-variable representation of `continuationFun` under `expMeasure 1`. -/
theorem continuationFun_eq_expOne (d η : ℝ) {V : InfoState → ℝ} (hVm : Measurable V)
    (s : InfoState) :
    continuationFun d η V s =
      ∫ e,
        (infoAlpha s / (infoAlpha s + infoBeta s)) *
            (max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0 +
              η * V (mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1)
                (infoGamma s * Real.exp (e / infoN s)) (add_pos (infoAlpha_pos s) one_pos)
                (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
                (mul_pos (infoGamma_pos s) (Real.exp_pos _)))) +
          (infoBeta s / (infoAlpha s + infoBeta s)) *
            (η * V (mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1)
              (infoGamma s * Real.exp (e / infoN s)) (infoAlpha_pos s)
              (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
              (mul_pos (infoGamma_pos s) (Real.exp_pos _))))
        ∂expMeasure 1 := by
  have hmeas : Measurable fun t : ℝ ↦
      (infoAlpha s / (infoAlpha s + infoBeta s)) * (max (1 - t / d) 0 + η * V (stepCorrect s t)) +
        (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (stepIncorrect s t)) :=
    (measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ max (1 - t / d) 0).add
      (measurable_const.mul (hVm.comp (measurable_stepCorrect.comp measurable_prodMk_left))))).add
      (measurable_const.mul (measurable_const.mul
        (hVm.comp (measurable_stepIncorrect.comp measurable_prodMk_left))))
  rw [continuationFun_def, TauCeti.Probability.generalizedParetoMeasure_of_pos
      (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s),
    integral_map (TauCeti.Probability.measurable_generalizedParetoMap _ _).aemeasurable
      hmeas.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
  have hgp : TauCeti.Probability.generalizedParetoMap (infoGamma s / infoN s) (1 / infoN s) e =
      infoGamma s * (Real.exp (e / infoN s) - 1) := by
    rw [TauCeti.Probability.generalizedParetoMap_of_shape_ne_zero
      (one_div_pos.mpr (infoN_pos s)).ne']
    field_simp [(infoN_pos s).ne']
  have hgp_nn : 0 ≤ infoGamma s * (Real.exp (e / infoN s) - 1) := mul_nonneg (infoGamma_pos s).le
    (sub_nonneg.mpr (Real.one_le_exp (div_pos he (infoN_pos s)).le))
  have hgam : infoGamma s + infoGamma s * (Real.exp (e / infoN s) - 1) =
      infoGamma s * Real.exp (e / infoN s) := by ring
  rw [hgp, stepCorrect_of_nonneg hgp_nn, stepIncorrect_of_nonneg hgp_nn]; simp only [hgam]

/-- Decomposition of `continuationFun` into `expectScorePost` and discounted expected value. -/
theorem continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel
    {d : ℝ} (hd : 0 < d) (η : ℝ) {V : InfoState → ℝ} (hVm : Measurable V)
    (hVb : ∃ C, ∀ s, |V s| ≤ C) (s : InfoState) :
    continuationFun d η V s =
      expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * ∫ s', V s' ∂pomdpContinueKernel s := by
  obtain ⟨C, hC⟩ := hVb
  let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
  have hint_rew := integrable_max_one_sub_div_generalizedParetoMeasure (infoN_pos s)
    (infoGamma_pos s) hd
  have hcm : Measurable (stepCorrect s) := measurable_stepCorrect.comp measurable_prodMk_left
  have him : Measurable (stepIncorrect s) := measurable_stepIncorrect.comp measurable_prodMk_left
  have hint_vc : Integrable (fun t ↦ V (stepCorrect s t)) ν :=
    Integrable.of_bound (hVm.comp hcm).aestronglyMeasurable C
      (ae_of_all _ fun t ↦ by simpa using hC (stepCorrect s t))
  have hint_vi : Integrable (fun t ↦ V (stepIncorrect s t)) ν :=
    Integrable.of_bound (hVm.comp him).aestronglyMeasurable C
      (ae_of_all _ fun t ↦ by simpa using hC (stepIncorrect s t))
  have h1 : Integrable (fun t ↦ (infoAlpha s / (infoAlpha s + infoBeta s)) *
      (max (1 - t / d) 0 + η * V (stepCorrect s t))) ν :=
    (hint_rew.add (hint_vc.const_mul η)).const_mul _
  have h2 : Integrable (fun t ↦ (infoBeta s / (infoAlpha s + infoBeta s)) *
      (η * V (stepIncorrect s t))) ν := (hint_vi.const_mul η).const_mul _
  rw [continuationFun_def]
  change ∫ t, (infoAlpha s / (infoAlpha s + infoBeta s)) *
      (max (1 - t / d) 0 + η * V (stepCorrect s t)) +
    (infoBeta s / (infoAlpha s + infoBeta s)) * (η * V (stepIncorrect s t)) ∂ν = _
  rw [integral_add h1 h2, integral_const_mul, integral_add hint_rew (hint_vc.const_mul η),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pomdpContinueKernel hVm ⟨C, hC⟩ s, expectScorePost_def, expectResponseDecay_def]
  change (infoAlpha s / (infoAlpha s + infoBeta s)) *
        (∫ t, max (1 - t / d) 0 ∂ν + η * ∫ t, V (stepCorrect s t) ∂ν) +
      (infoBeta s / (infoAlpha s + infoBeta s)) * (η * ∫ t, V (stepIncorrect s t) ∂ν) = _
  ring

private lemma continuous_expOneIntegrand_e (d η : ℝ) (V : InfoState →ᵇ ℝ) (s : InfoState) :
    Continuous (expOneIntegrand d η V s) := by
  have hexp : Continuous fun e : ℝ ↦ infoGamma s * Real.exp (e / infoN s) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _))
  have hc : Continuous (expNextC s) := Continuous.prodMk continuous_const
    (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const (hexp.subtype_mk _)))
  have hi : Continuous (expNextI s) := Continuous.prodMk continuous_const
    (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const (hexp.subtype_mk _)))
  exact (continuous_const.mul ((((continuous_const.sub ((continuous_const.mul
    ((Real.continuous_exp.comp (continuous_id.div_const _)).sub continuous_const)).div_const
    d)).max continuous_const).add (continuous_const.mul (V.continuous.comp hc))))).add
    (continuous_const.mul (continuous_const.mul (V.continuous.comp hi)))

private lemma norm_expOneIntegrand_le {d : ℝ} (hd : 0 < d) (η : ℝ) (V : InfoState →ᵇ ℝ)
    (s : InfoState) {e : ℝ} (he : 0 < e) : ‖expOneIntegrand d η V s e‖ ≤ 1 + |η| * ‖V‖ := by
  have hp1 : 0 ≤ infoAlpha s / (infoAlpha s + infoBeta s) :=
    div_nonneg (infoAlpha_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le
  have hp2 : 0 ≤ infoBeta s / (infoAlpha s + infoBeta s) :=
    div_nonneg (infoBeta_pos s).le (add_pos (infoAlpha_pos s) (infoBeta_pos s)).le
  have hps : infoAlpha s / (infoAlpha s + infoBeta s) +
      infoBeta s / (infoAlpha s + infoBeta s) = 1 := by
    rw [← add_div, div_self (add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne']
  have hmax_le : |max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0| ≤ 1 := by
    have hpos : 0 ≤ infoGamma s * (Real.exp (e / infoN s) - 1) / d := div_nonneg
      (mul_nonneg (infoGamma_pos s).le
        (sub_nonneg.mpr (Real.one_le_exp (div_pos he (infoN_pos s)).le))) hd.le
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) zero_le_one
  rw [Real.norm_eq_abs]; dsimp only [expOneIntegrand]
  calc |infoAlpha s / (infoAlpha s + infoBeta s) *
          (max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0 + η * V (expNextC s e)) +
        infoBeta s / (infoAlpha s + infoBeta s) * (η * V (expNextI s e))|
      ≤ |infoAlpha s / (infoAlpha s + infoBeta s) *
            (max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0 + η * V (expNextC s e))| +
          |infoBeta s / (infoAlpha s + infoBeta s) * (η * V (expNextI s e))| := abs_add_le _ _
    _ ≤ infoAlpha s / (infoAlpha s + infoBeta s) * (1 + |η| * ‖V‖) +
          infoBeta s / (infoAlpha s + infoBeta s) * (1 + |η| * ‖V‖) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg hp1]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hmax_le (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm _) (abs_nonneg _)))) hp1
        · rw [abs_mul, abs_of_nonneg hp2, abs_mul]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (V.norm_coe_le_norm _) (abs_nonneg _)).trans (by linarith)) hp2
    _ = 1 + |η| * ‖V‖ := by rw [← add_mul, hps, one_mul]

private lemma integrable_expOneIntegrand {d : ℝ} (hd : 0 < d) (η : ℝ) (V : InfoState →ᵇ ℝ)
    (s : InfoState) : Integrable (expOneIntegrand d η V s) (expMeasure 1) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  exact Integrable.mono' (integrable_const (1 + |η| * ‖V‖))
    (continuous_expOneIntegrand_e d η V s).aestronglyMeasurable
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun e he ↦ norm_expOneIntegrand_le hd η V s he)

/-- Continuity of `continuationFun d η V` on `InfoState` for `0 < d` and `V : InfoState →ᵇ ℝ`. -/
theorem continuous_continuationFun {d : ℝ} (hd : 0 < d) (η : ℝ) (V : InfoState →ᵇ ℝ) :
    Continuous (continuationFun d η V) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have heq : continuationFun d η V = fun s ↦ ∫ e, expOneIntegrand d η V s e ∂expMeasure 1 :=
    funext fun s ↦ continuationFun_eq_expOne d η V.continuous.measurable s
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ 1 + |η| * ‖V‖)
    (fun s ↦ (continuous_expOneIntegrand_e d η V s).aestronglyMeasurable)
    (fun s ↦ (TauCeti.Probability.ae_pos_expMeasure 1).mono
      fun e he ↦ norm_expOneIntegrand_le hd η V s he)
    (integrable_const _) (ae_of_all _ fun e ↦ ?_)
  dsimp only [expOneIntegrand, expNextC, expNextI]
  have hexp_s : Continuous fun s : InfoState ↦ infoGamma s * Real.exp (e / infoN s) :=
    continuous_infoGamma.mul (Real.continuous_exp.comp
      (continuous_const.div continuous_infoN fun s ↦ (infoN_pos s).ne'))
  have hc_next : Continuous fun s : InfoState ↦
      mkInfoState (infoAlpha s + 1) (infoBeta s) (infoN s + 1)
        (infoGamma s * Real.exp (e / infoN s)) (add_pos (infoAlpha_pos s) one_pos)
        (infoBeta_pos s) (add_pos (infoN_pos s) one_pos)
        (mul_pos (infoGamma_pos s) (Real.exp_pos _)) :=
    ((continuous_infoAlpha.add continuous_const).subtype_mk _).prodMk
      ((continuous_infoBeta.subtype_mk _).prodMk
        (((continuous_infoN.add continuous_const).subtype_mk _).prodMk (hexp_s.subtype_mk _)))
  have hi_next : Continuous fun s : InfoState ↦
      mkInfoState (infoAlpha s) (infoBeta s + 1) (infoN s + 1)
        (infoGamma s * Real.exp (e / infoN s)) (infoAlpha_pos s)
        (add_pos (infoBeta_pos s) one_pos) (add_pos (infoN_pos s) one_pos)
        (mul_pos (infoGamma_pos s) (Real.exp_pos _)) :=
    (continuous_infoAlpha.subtype_mk _).prodMk
      (((continuous_infoBeta.add continuous_const).subtype_mk _).prodMk
        (((continuous_infoN.add continuous_const).subtype_mk _).prodMk (hexp_s.subtype_mk _)))
  have hp1 : Continuous fun s : InfoState ↦ infoAlpha s / (infoAlpha s + infoBeta s) :=
    continuous_infoAlpha.div (continuous_infoAlpha.add continuous_infoBeta)
      (fun s ↦ (add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne')
  have hp2 : Continuous fun s : InfoState ↦ infoBeta s / (infoAlpha s + infoBeta s) :=
    continuous_infoBeta.div (continuous_infoAlpha.add continuous_infoBeta)
      (fun s ↦ (add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne')
  have hexp : Continuous fun s : InfoState ↦
      max (1 - infoGamma s * (Real.exp (e / infoN s) - 1) / d) 0 :=
    (continuous_const.sub ((continuous_infoGamma.mul ((Real.continuous_exp.comp
      (continuous_const.div continuous_infoN fun s ↦ (infoN_pos s).ne')).sub
      continuous_const)).div_const d)).max continuous_const
  exact (hp1.mul (hexp.add (continuous_const.mul (V.continuous.comp hc_next)))).add
    (hp2.mul (continuous_const.mul (V.continuous.comp hi_next)))

/-- Uniform bound on `continuationFun d η V` for `0 < d` and `V : InfoState →ᵇ ℝ`. -/
theorem norm_continuationFun_le {d : ℝ} (hd : 0 < d) (η : ℝ) (V : InfoState →ᵇ ℝ)
    (s : InfoState) : ‖continuationFun d η V s‖ ≤ 1 + |η| * ‖V‖ := by
  rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
    V.continuous.measurable ⟨‖V‖, fun s' ↦ V.norm_coe_le_norm s'⟩ s]
  have he_pos := expectScorePost_pos hd (infoAlpha_pos s) (infoBeta_pos s)
    (infoN_pos s) (infoGamma_pos s)
  have he_lt := expectScorePost_lt_one hd (infoAlpha_pos s) (infoBeta_pos s)
    (infoN_pos s) (infoGamma_pos s)
  have hint_le : |∫ s', V s' ∂pomdpContinueKernel s| ≤ ‖V‖ := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ s', ‖V s'‖ ∂pomdpContinueKernel s ≤ ∫ _ : InfoState, ‖V‖ ∂pomdpContinueKernel s :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const ‖V‖)
          (ae_of_all _ fun s' ↦ V.norm_coe_le_norm s')
      _ = ‖V‖ := by simp
  rw [Real.norm_eq_abs]
  calc |expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * ∫ s', V s' ∂pomdpContinueKernel s|
      ≤ |expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s)| +
          |η * ∫ s', V s' ∂pomdpContinueKernel s| := abs_add_le _ _
    _ = expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
          |η| * |∫ s', V s' ∂pomdpContinueKernel s| := by rw [abs_of_pos he_pos, abs_mul]
    _ ≤ 1 + |η| * ‖V‖ := by gcongr

/-- Bounded continuous continuation operator on `InfoState →ᵇ ℝ` (clamped to `0` for `d ≤ 0`). -/
noncomputable def continuationOp (d η : ℝ) (V : InfoState →ᵇ ℝ) : InfoState →ᵇ ℝ :=
  if hd : 0 < d then BoundedContinuousFunction.ofNormedAddCommGroup (continuationFun d η V)
    (continuous_continuationFun hd η V) (1 + |η| * ‖V‖) (norm_continuationFun_le hd η V)
  else 0

/-- Evaluation of `continuationOp` when `0 < d`. -/
theorem continuationOp_apply {d : ℝ} (hd : 0 < d) (η : ℝ) (V : InfoState →ᵇ ℝ) (s : InfoState) :
    continuationOp d η V s = continuationFun d η V s := by rw [continuationOp, dite_eq_left hd]; rfl

/-- Raw Bellman optimality functional $\min(Q(V)(s), \xi / (1 - \eta))$. -/
noncomputable def bellmanFun (d η ξ : ℝ) (V : InfoState → ℝ) (s : InfoState) : ℝ :=
  min (continuationFun d η V s) (ξ / (1 - η))

/-- Definitional equality for `bellmanFun`. -/
theorem bellmanFun_def (d η ξ : ℝ) (V : InfoState → ℝ) (s : InfoState) :
    bellmanFun d η ξ V s = min (continuationFun d η V s) (ξ / (1 - η)) := rfl

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · simp only [min_eq_left ha, min_eq_left hb, le_refl]
  · simp only [min_eq_left ha, min_eq_right hb]; rw [abs_le]; constructor <;>
      linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · simp only [min_eq_right ha, min_eq_left hb]; rw [abs_le]; constructor <;>
      linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · simp only [min_eq_right ha, min_eq_right hb, sub_self, abs_zero, abs_nonneg]

/-- Bounded continuous Bellman optimality operator on `InfoState →ᵇ ℝ`. -/
noncomputable def bellmanOp (d η ξ : ℝ) (V : InfoState →ᵇ ℝ) : InfoState →ᵇ ℝ :=
  (continuationOp d η V).comp (fun x ↦ min x (ξ / (1 - η)))
    (LipschitzWith.mk_one fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact abs_min_sub_min_le x y _)

/-- Definitional equality for `bellmanOp`. -/
theorem bellmanOp_def (d η ξ : ℝ) (V : InfoState →ᵇ ℝ) (s : InfoState) :
    bellmanOp d η ξ V s = min (continuationOp d η V s) (ξ / (1 - η)) := rfl

/-- Pointwise evaluation of `bellmanOp` when `0 < d`. -/
theorem bellmanOp_apply {d : ℝ} (hd : 0 < d) (η ξ : ℝ) (V : InfoState →ᵇ ℝ) (s : InfoState) :
    bellmanOp d η ξ V s = bellmanFun d η ξ V s := by
  rw [bellmanOp_def, continuationOp_apply hd, bellmanFun_def]

/-- `bellmanOp d η ξ` is an $\eta$-contraction on `InfoState →ᵇ ℝ` for $d > 0$ and
$\eta \in [0, 1)$. -/
theorem contractingWith_bellmanOp {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ) :
    ContractingWith ⟨η, hη0⟩ (bellmanOp d η ξ) := by
  refine ⟨by exact_mod_cast hη1, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hη0 dist_nonneg)).2 fun s ↦ ?_
  rw [bellmanOp_apply hd, bellmanOp_apply hd, bellmanFun_def, bellmanFun_def, Real.dist_eq]
  refine (abs_min_sub_min_le _ _ _).trans ?_
  rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
      V₁.continuous.measurable ⟨‖V₁‖, fun s' ↦ V₁.norm_coe_le_norm s'⟩ s,
    continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
      V₂.continuous.measurable ⟨‖V₂‖, fun s' ↦ V₂.norm_coe_le_norm s'⟩ s]
  have hi₁ : Integrable V₁ (pomdpContinueKernel s) := Integrable.of_bound
    (V₁.continuous.aestronglyMeasurable : AEStronglyMeasurable V₁ (pomdpContinueKernel s)) ‖V₁‖
    (ae_of_all (pomdpContinueKernel s) fun s' ↦ V₁.norm_coe_le_norm s')
  have hi₂ : Integrable V₂ (pomdpContinueKernel s) := Integrable.of_bound
    (V₂.continuous.aestronglyMeasurable : AEStronglyMeasurable V₂ (pomdpContinueKernel s)) ‖V₂‖
    (ae_of_all (pomdpContinueKernel s) fun s' ↦ V₂.norm_coe_le_norm s')
  have hsub : (expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * ∫ s', V₁ s' ∂pomdpContinueKernel s) -
      (expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * ∫ s', V₂ s' ∂pomdpContinueKernel s) =
      η * ∫ s', (V₁ s' - V₂ s') ∂pomdpContinueKernel s := by rw [integral_sub hi₁ hi₂]; ring
  rw [hsub, abs_mul, abs_of_nonneg hη0]
  refine mul_le_mul_of_nonneg_left ?_ hη0
  rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ s', ‖V₁ s' - V₂ s'‖ ∂pomdpContinueKernel s
      ≤ ∫ _ : InfoState, dist V₁ V₂ ∂pomdpContinueKernel s :=
        integral_mono_of_nonneg (ae_of_all (pomdpContinueKernel s) fun _ ↦ norm_nonneg _)
          (integrable_const (dist V₁ V₂) : Integrable (fun _ ↦ dist V₁ V₂)
            (pomdpContinueKernel s))
          (ae_of_all (pomdpContinueKernel s) fun s' ↦ by
            simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := V₁)
              (g := V₂) s')
    _ = dist V₁ V₂ := by simp

/-- Unique Bellman optimal value function $V^\ast$ for $d > 0$ and $\eta \in [0, 1)$. -/
noncomputable def optimalValue (d η ξ : ℝ) : InfoState →ᵇ ℝ :=
  if h : 0 < d ∧ 0 ≤ η ∧ η < 1 then
    let _ : Nonempty InfoState := ⟨mkInfoState 1 1 1 1 one_pos one_pos one_pos one_pos⟩
    (contractingWith_bellmanOp h.1 h.2.1 h.2.2 ξ).fixedPoint (bellmanOp d η ξ)
  else 0

/-- Definitional equality for `optimalValue` on the valid parameter domain. -/
theorem optimalValue_def {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ) :
    optimalValue d η ξ =
      let _ : Nonempty InfoState := ⟨mkInfoState 1 1 1 1 one_pos one_pos one_pos one_pos⟩
      (contractingWith_bellmanOp hd hη0 hη1 ξ).fixedPoint (bellmanOp d η ξ) := by
  rw [optimalValue, dite_eq_left ⟨hd, hη0, hη1⟩]

/-- `optimalValue` is a fixed point of `bellmanOp`. -/
theorem bellmanOp_optimalValue {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ) :
    bellmanOp d η ξ (optimalValue d η ξ) = optimalValue d η ξ := by
  let _ : Nonempty InfoState := ⟨mkInfoState 1 1 1 1 one_pos one_pos one_pos one_pos⟩
  rw [optimalValue_def hd hη0 hη1 ξ]
  exact (contractingWith_bellmanOp hd hη0 hη1 ξ).fixedPoint_isFixedPt

/-- Pointwise Bellman optimality equation satisfied by `optimalValue`. -/
theorem optimalValue_eq_bellmanFun {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    (s : InfoState) : optimalValue d η ξ s = bellmanFun d η ξ (optimalValue d η ξ) s := by
  conv_lhs => rw [← bellmanOp_optimalValue hd hη0 hη1 ξ]
  exact bellmanOp_apply hd η ξ (optimalValue d η ξ) s

/-- Uniqueness of bounded continuous fixed points of `bellmanOp`. -/
theorem eq_optimalValue_of_fixedPt {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    {V : InfoState →ᵇ ℝ} (hV : bellmanOp d η ξ V = V) : V = optimalValue d η ξ := by
  let _ : Nonempty InfoState := ⟨mkInfoState 1 1 1 1 one_pos one_pos one_pos one_pos⟩
  rw [optimalValue_def hd hη0 hη1 ξ]
  exact (contractingWith_bellmanOp hd hη0 hη1 ξ).fixedPoint_unique hV

/-- Uniqueness among all bounded measurable fixed points of `bellmanFun`. -/
theorem eq_optimalValue_of_bounded_fixedPt {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) {W : InfoState → ℝ} (hWm : Measurable W) (hWb : ∃ C, ∀ s, |W s| ≤ C)
    (hW : ∀ s, bellmanFun d η ξ W s = W s) (s : InfoState) : W s = optimalValue d η ξ s := by
  obtain ⟨C, hC⟩ := hWb
  let S : Set ℝ := Set.range fun x : InfoState ↦ |W x - optimalValue d η ξ x|
  have hne : S.Nonempty := ⟨|W s - optimalValue d η ξ s|, s, rfl⟩
  have hbdd : BddAbove S := ⟨C + ‖optimalValue d η ξ‖, by
    rintro _ ⟨x, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hC x) ((optimalValue d η ξ).norm_coe_le_norm x))⟩
  let M : ℝ := sSup S
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_csSup hbdd ⟨s, rfl⟩)
  have hle_M : ∀ x, |W x - optimalValue d η ξ x| ≤ M := fun x ↦ le_csSup hbdd ⟨x, rfl⟩
  have hstep : ∀ x, |W x - optimalValue d η ξ x| ≤ η * M := fun x ↦ by
    let _ : IsFiniteMeasure (pomdpContinueKernel x) := inferInstance
    rw [← hW x, optimalValue_eq_bellmanFun hd hη0 hη1 ξ x, bellmanFun_def, bellmanFun_def]
    refine (abs_min_sub_min_le _ _ _).trans ?_
    rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η hWm ⟨C, hC⟩ x,
      continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
        (optimalValue d η ξ).continuous.measurable
        ⟨‖optimalValue d η ξ‖, fun y ↦ (optimalValue d η ξ).norm_coe_le_norm y⟩ x]
    have hi1 : Integrable W (pomdpContinueKernel x) := Integrable.of_bound
      (hWm.aestronglyMeasurable : AEStronglyMeasurable W (pomdpContinueKernel x))
      C (ae_of_all (pomdpContinueKernel x) fun y ↦ by simpa using hC y)
    have hi2 : Integrable (optimalValue d η ξ) (pomdpContinueKernel x) :=
      Integrable.of_bound ((optimalValue d η ξ).continuous.aestronglyMeasurable :
          AEStronglyMeasurable (optimalValue d η ξ) (pomdpContinueKernel x))
        ‖optimalValue d η ξ‖
        (ae_of_all (pomdpContinueKernel x) fun y ↦ (optimalValue d η ξ).norm_coe_le_norm y)
    have hdiff : (expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x) +
          η * ∫ y, W y ∂pomdpContinueKernel x) -
        (expectScorePost d (infoAlpha x) (infoBeta x) (infoN x) (infoGamma x) +
          η * ∫ y, optimalValue d η ξ y ∂pomdpContinueKernel x) =
        η * ∫ y, (W y - optimalValue d η ξ y) ∂pomdpContinueKernel x := by
      rw [integral_sub hi1 hi2]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hη0]
    refine mul_le_mul_of_nonneg_left ?_ hη0
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y, ‖W y - optimalValue d η ξ y‖ ∂pomdpContinueKernel x
        ≤ ∫ _ : InfoState, M ∂pomdpContinueKernel x :=
          integral_mono_of_nonneg (ae_of_all (pomdpContinueKernel x) fun _ ↦ norm_nonneg _)
            (integrable_const M : Integrable (fun _ ↦ M) (pomdpContinueKernel x))
            (ae_of_all (pomdpContinueKernel x) hle_M)
      _ = M := by simp
  have hM_le : M ≤ η * M := csSup_le hne (by rintro _ ⟨x, rfl⟩; exact hstep x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hle_M s).trans_eq (le_antisymm (by nlinarith) hM_nn)))

/-- Value iteration converges in `InfoState →ᵇ ℝ` to `optimalValue`. -/
theorem tendsto_iterate_bellmanOp {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    (V₀ : InfoState →ᵇ ℝ) :
    Tendsto (fun k : ℕ ↦ (bellmanOp d η ξ)^[k] V₀) atTop (𝓝 (optimalValue d η ξ)) := by
  let _ : Nonempty InfoState := ⟨mkInfoState 1 1 1 1 one_pos one_pos one_pos one_pos⟩
  rw [optimalValue_def hd hη0 hη1 ξ]
  exact (contractingWith_bellmanOp hd hη0 hη1 ξ).tendsto_iterate_fixedPoint V₀

private lemma tendsto_eval_iterate_bellmanOp {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) (V₀ : InfoState →ᵇ ℝ) (s : InfoState) :
    Tendsto (fun k : ℕ ↦ ((bellmanOp d η ξ)^[k] V₀) s) atTop (𝓝 (optimalValue d η ξ s)) :=
  ((BoundedContinuousFunction.lipschitz_eval_const s).continuous.tendsto _).comp
    (tendsto_iterate_bellmanOp hd hη0 hη1 ξ V₀)

/-- Nonnegativity of `optimalValue` when $d > 0$, $\eta \in [0, 1)$, and $\xi \ge 0$. -/
theorem optimalValue_nonneg {d η ξ : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (hξ : 0 ≤ ξ)
    (s : InfoState) : 0 ≤ optimalValue d η ξ s := by
  have hiter : ∀ k : ℕ, ∀ x : InfoState, 0 ≤ ((bellmanOp d η ξ)^[k] 0) x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', bellmanOp_apply hd, bellmanFun_def]
      refine le_min ?_ (div_nonneg hξ (sub_pos.mpr hη1).le)
      rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd η
        ((bellmanOp d η ξ)^[k] 0).continuous.measurable
        ⟨‖(bellmanOp d η ξ)^[k] 0‖, fun y ↦ ((bellmanOp d η ξ)^[k] 0).norm_coe_le_norm y⟩ x]
      exact add_nonneg (expectScorePost_pos hd (infoAlpha_pos x) (infoBeta_pos x) (infoN_pos x)
        (infoGamma_pos x)).le (mul_nonneg hη0 (integral_nonneg ih))
  exact ge_of_tendsto (tendsto_eval_iterate_bellmanOp hd hη0 hη1 ξ 0 s)
    (Eventually.of_forall fun k ↦ hiter k s)

/-- Upper bound `optimalValue d η ξ s ≤ ξ / (1 - η)` when $d > 0$ and $\eta \in [0, 1)$. -/
theorem optimalValue_le {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    (s : InfoState) : optimalValue d η ξ s ≤ ξ / (1 - η) := by
  rw [optimalValue_eq_bellmanFun hd hη0 hη1 ξ s, bellmanFun_def]; exact min_le_right _ _

private def IsMonoState (V : InfoState → ℝ) : Prop :=
  ∀ ⦃s₁ s₂ : InfoState⦄, infoAlpha s₁ ≤ infoAlpha s₂ → infoBeta s₂ ≤ infoBeta s₁ →
    infoN s₁ = infoN s₂ → infoGamma s₂ ≤ infoGamma s₁ → V s₁ ≤ V s₂

private lemma isMonoState_continuationOp {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    {V : InfoState →ᵇ ℝ} (hV : IsMonoState V) : IsMonoState (continuationOp d η V) := by
  intro s₁ s₂ hα hβ hn hγ
  rw [continuationOp_apply hd, continuationOp_apply hd,
    continuationFun_eq_expOne d η V.continuous.measurable s₁,
    continuationFun_eq_expOne d η V.continuous.measurable s₂]
  change ∫ e, expOneIntegrand d η V s₁ e ∂expMeasure 1 ≤
    ∫ e, expOneIntegrand d η V s₂ e ∂expMeasure 1
  refine integral_mono_ae (integrable_expOneIntegrand hd η V s₁)
    (integrable_expOneIntegrand hd η V s₂) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
  have hgam_le : infoGamma s₂ * Real.exp (e / infoN s₂) ≤
      infoGamma s₁ * Real.exp (e / infoN s₁) := by
    rw [hn]; exact mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le
  have hmax_le : max (1 - infoGamma s₁ * (Real.exp (e / infoN s₁) - 1) / d) 0 ≤
      max (1 - infoGamma s₂ * (Real.exp (e / infoN s₂) - 1) / d) 0 := by
    rw [← hn]; exact max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hγ
        (sub_nonneg.mpr (Real.one_le_exp (div_pos he (infoN_pos s₁)).le))) hd.le) 1)
  have hc_le : V (expNextC s₁ e) ≤ V (expNextC s₂ e) :=
    hV (by simp only [expNextC, infoAlpha_mkInfoState]; linarith)
      (by simp only [expNextC, infoBeta_mkInfoState]; exact hβ)
      (by simp only [expNextC, infoN_mkInfoState, hn])
      (by simp only [expNextC, infoGamma_mkInfoState]; exact hgam_le)
  have hi_le : V (expNextI s₁ e) ≤ V (expNextI s₂ e) :=
    hV (by simp only [expNextI, infoAlpha_mkInfoState]; exact hα)
      (by simp only [expNextI, infoBeta_mkInfoState]; linarith)
      (by simp only [expNextI, infoN_mkInfoState, hn])
      (by simp only [expNextI, infoGamma_mkInfoState]; exact hgam_le)
  have hcross : V (expNextI s₂ e) ≤ V (expNextC s₂ e) :=
    hV (by simp only [expNextI, expNextC, infoAlpha_mkInfoState]; linarith)
      (by simp only [expNextI, expNextC, infoBeta_mkInfoState]; linarith) rfl le_rfl
  let p₁ := infoAlpha s₁ / (infoAlpha s₁ + infoBeta s₁)
  let p₂ := infoAlpha s₂ / (infoAlpha s₂ + infoBeta s₂)
  have hp1_nn : 0 ≤ p₁ :=
    div_nonneg (infoAlpha_pos s₁).le (add_pos (infoAlpha_pos s₁) (infoBeta_pos s₁)).le
  have hp12 : p₁ ≤ p₂ := by
    rw [div_le_div_iff₀ (add_pos (infoAlpha_pos s₁) (infoBeta_pos s₁))
      (add_pos (infoAlpha_pos s₂) (infoBeta_pos s₂))]
    nlinarith [(infoAlpha_pos s₁).le, (infoBeta_pos s₂).le]
  have h1p1 : infoBeta s₁ / (infoAlpha s₁ + infoBeta s₁) = 1 - p₁ := by
    dsimp [p₁]; field_simp [(add_pos (infoAlpha_pos s₁) (infoBeta_pos s₁)).ne']; ring
  have h1p2 : infoBeta s₂ / (infoAlpha s₂ + infoBeta s₂) = 1 - p₂ := by
    dsimp [p₂]; field_simp [(add_pos (infoAlpha_pos s₂) (infoBeta_pos s₂)).ne']; ring
  have h1p1_nn : 0 ≤ 1 - p₁ := by
    rw [← h1p1]
    exact div_nonneg (infoBeta_pos s₁).le (add_pos (infoAlpha_pos s₁) (infoBeta_pos s₁)).le
  have hcomb : ∀ A₁ A₂ B₁ B₂ : ℝ, A₁ ≤ A₂ → B₁ ≤ B₂ → B₂ ≤ A₂ →
      p₁ * A₁ + (1 - p₁) * B₁ ≤ p₂ * A₂ + (1 - p₂) * B₂ := fun A₁ A₂ B₁ B₂ hA hB hBA ↦ by
    have h1 : p₁ * A₁ + (1 - p₁) * B₁ ≤ p₁ * A₂ + (1 - p₁) * B₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hA hp1_nn) (mul_le_mul_of_nonneg_left hB h1p1_nn)
    nlinarith
  dsimp only [expOneIntegrand]
  rw [show infoBeta s₁ / (infoAlpha s₁ + infoBeta s₁) = 1 - p₁ from h1p1,
    show infoBeta s₂ / (infoAlpha s₂ + infoBeta s₂) = 1 - p₂ from h1p2]
  exact hcomb _ _ _ _ (add_le_add hmax_le (mul_le_mul_of_nonneg_left hc_le hη))
    (mul_le_mul_of_nonneg_left hi_le hη)
    (le_add_of_nonneg_of_le (le_max_right _ _) (mul_le_mul_of_nonneg_left hcross hη))

private lemma isMonoState_optimalValue {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ξ : ℝ) : IsMonoState (optimalValue d η ξ) := by
  have hiter : ∀ k : ℕ, IsMonoState ((bellmanOp d η ξ)^[k] 0) := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _; simp
    | succ k ih =>
      intro s₁ s₂ hα hβ hn hγ; rw [Function.iterate_succ_apply', bellmanOp_def, bellmanOp_def]
      exact min_le_min (isMonoState_continuationOp hd hη0 ih hα hβ hn hγ) le_rfl
  intro s₁ s₂ hα hβ hn hγ
  exact le_of_tendsto_of_tendsto (tendsto_eval_iterate_bellmanOp hd hη0 hη1 ξ 0 s₁)
    (tendsto_eval_iterate_bellmanOp hd hη0 hη1 ξ 0 s₂)
    (Eventually.of_forall fun k ↦ hiter k hα hβ hn hγ)

/-- `optimalValue` is monotone in the Beta success parameter $\alpha$. -/
theorem monotone_optimalValue_alpha {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    {s₁ s₂ : InfoState} (hα : infoAlpha s₁ ≤ infoAlpha s₂) (hβ : infoBeta s₁ = infoBeta s₂)
    (hn : infoN s₁ = infoN s₂) (hγ : infoGamma s₁ = infoGamma s₂) :
    optimalValue d η ξ s₁ ≤ optimalValue d η ξ s₂ :=
  isMonoState_optimalValue hd hη0 hη1 ξ hα hβ.symm.le hn hγ.symm.le

/-- `optimalValue` is antitone in the Beta failure parameter $\beta$. -/
theorem antitone_optimalValue_beta {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂) (hβ : infoBeta s₁ ≤ infoBeta s₂)
    (hn : infoN s₁ = infoN s₂) (hγ : infoGamma s₁ = infoGamma s₂) :
    optimalValue d η ξ s₂ ≤ optimalValue d η ξ s₁ :=
  isMonoState_optimalValue hd hη0 hη1 ξ hα.symm.le hβ hn.symm hγ.le

/-- `optimalValue` is antitone in the Gamma rate parameter $\gamma$. -/
theorem antitone_optimalValue_gamma {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η) (hη1 : η < 1) (ξ : ℝ)
    {s₁ s₂ : InfoState} (hα : infoAlpha s₁ = infoAlpha s₂) (hβ : infoBeta s₁ = infoBeta s₂)
    (hn : infoN s₁ = infoN s₂) (hγ : infoGamma s₁ ≤ infoGamma s₂) :
    optimalValue d η ξ s₂ ≤ optimalValue d η ξ s₁ :=
  isMonoState_optimalValue hd hη0 hη1 ξ hα.symm.le hβ.le hn.symm hγ

/-- `continuationOp` at `optimalValue` is monotone in $\alpha$ and antitone in $\beta$. -/
theorem continuationOp_optimalValue_mono_alpha_beta {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (ξ : ℝ) {s₁ s₂ : InfoState} (hα : infoAlpha s₁ ≤ infoAlpha s₂)
    (hβ : infoBeta s₂ ≤ infoBeta s₁) (hn : infoN s₁ = infoN s₂) (hγ : infoGamma s₂ ≤ infoGamma s₁) :
    continuationOp d η (optimalValue d η ξ) s₁ ≤ continuationOp d η (optimalValue d η ξ) s₂ :=
  isMonoState_continuationOp hd hη0 (isMonoState_optimalValue hd hη0 hη1 ξ) hα hβ hn hγ

/-- Optimal POMDP stopping decision (`false` = stop $a = 0$, `true` = continue $a = 1$). -/
noncomputable def optimalDecision (d η ξ : ℝ) (s : InfoState) : Bool :=
  decide (continuationOp d η (optimalValue d η ξ) s < ξ / (1 - η))

/-- Definitional equality for `optimalDecision`. -/
theorem optimalDecision_def (d η ξ : ℝ) (s : InfoState) :
    optimalDecision d η ξ s =
      decide (continuationOp d η (optimalValue d η ξ) s < ξ / (1 - η)) := rfl

/-- Characterization of the stop decision (`false`). -/
theorem optimalDecision_eq_false_iff (d η ξ : ℝ) (s : InfoState) :
    optimalDecision d η ξ s = false ↔ ξ / (1 - η) ≤ continuationOp d η (optimalValue d η ξ) s := by
  rw [optimalDecision_def, decide_eq_false_iff_not, not_lt]

/-- Stop decision (`false`) holds iff the optimal value equals $\xi / (1 - \eta)$. -/
theorem optimalDecision_eq_false_iff_optimalValue_eq {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (ξ : ℝ) (s : InfoState) :
    optimalDecision d η ξ s = false ↔ optimalValue d η ξ s = ξ / (1 - η) := by
  rw [optimalDecision_eq_false_iff]
  have heq : optimalValue d η ξ s =
      min (continuationOp d η (optimalValue d η ξ) s) (ξ / (1 - η)) := by
    conv_lhs => rw [← bellmanOp_optimalValue hd hη0 hη1 ξ]
    exact bellmanOp_def d η ξ (optimalValue d η ξ) s
  rw [heq, min_eq_right_iff]

/-- Characterization of the continue decision (`true`). -/
theorem optimalDecision_eq_true_iff (d η ξ : ℝ) (s : InfoState) :
    optimalDecision d η ξ s = true ↔ continuationOp d η (optimalValue d η ξ) s < ξ / (1 - η) := by
  rw [optimalDecision_def, decide_eq_true_eq]

end BellmanAndFixedPoint

/-! ### Section 4.3: Score monotonicity and valid uncertainty separation -/

section UncertaintySeparation

private lemma expectResponseDecay_eq_intervalIntegral_one_sub {d n g : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hg : 0 < g) :
    expectResponseDecay d n g = (1 / d) * ∫ t in (0 : ℝ)..d, (1 - (g / (g + t)) ^ n) := by
  rw [expectResponseDecay_eq_integral_Ioi hn hg]
  have hIoc : ∫ t in Ioi 0, max (1 - t / d) 0 * ((n / (g + t)) * (g / (g + t)) ^ n) =
      ∫ t in (0 : ℝ)..d, (1 - t / d) * ((n / (g + t)) * (g / (g + t)) ^ n) := by
    have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ max (1 - t / d) 0 *
          ((n / (g + t)) * (g / (g + t)) ^ n)) =
        (Ioc (0 : ℝ) d).indicator (fun t ↦ (1 - t / d) *
          ((n / (g + t)) * (g / (g + t)) ^ n)) := by
      ext t; by_cases ht : t ∈ Ioc (0 : ℝ) d
      · rw [indicator_of_mem ht.1, indicator_of_mem ht,
          max_eq_left (sub_nonneg.mpr ((div_le_one hd).mpr ht.2))]
      · rw [indicator_of_notMem ht]; by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem ht0]
          have hdt : d ≤ t := not_lt.mp fun hlt ↦ ht ⟨ht0, hlt.le⟩
          rw [max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr hdt)), zero_mul]
        · rw [indicator_of_notMem ht0]
    rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hd.le]
  rw [hIoc]
  let H : ℝ → ℝ := fun t ↦ (1 - t / d) * (1 - (g / (g + t)) ^ n)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) d,
      HasDerivAt H ((1 - t / d) * ((n / (g + t)) * (g / (g + t)) ^ n) -
        (1 / d) * (1 - (g / (g + t)) ^ n)) t := fun t ht ↦ by
    rw [uIcc_of_le hd.le] at ht; have hgt : 0 < g + t := add_pos_of_pos_of_nonneg hg ht.1
    have hu : HasDerivAt (fun x ↦ 1 - x / d) (-1 / d) t := by
      convert ((hasDerivAt_id' t).div_const d).const_sub 1 using 1; ring
    have hg_div : HasDerivAt (fun x ↦ g / (g + x)) (-g / (g + t) ^ 2) t := by
      convert (hasDerivAt_const t g).div (by simpa using (hasDerivAt_id' t).const_add g)
        hgt.ne' using 1; ring
    have hp : HasDerivAt (fun x ↦ (g / (g + x)) ^ n)
        ((g / (g + t)) ^ (n - 1) * (-g / (g + t) ^ 2) * n) t := by
      convert hg_div.rpow_const (p := n) (Or.inl (div_pos hg hgt).ne') using 1; ring
    convert hu.mul (hp.const_sub 1) using 1
    have hpow : (g / (g + t)) ^ n = (g / (g + t)) ^ (n - 1) * (g / (g + t)) := by
      calc (g / (g + t)) ^ n = (g / (g + t)) ^ ((n - 1) + 1) := by ring_nf
        _ = (g / (g + t)) ^ (n - 1) * (g / (g + t)) := by
            rw [Real.rpow_add (div_pos hg hgt), Real.rpow_one]
    rw [hpow]; field_simp [hd.ne', hgt.ne']; ring
  have hc_pow : ContinuousOn (fun t : ℝ ↦ (g / (g + t)) ^ n) (Icc 0 d) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ (ht : _ ∈ Icc 0 d) ↦ (add_pos_of_pos_of_nonneg hg ht.1).ne')).rpow_const
      (fun _ (ht : _ ∈ Icc 0 d) ↦ Or.inl (div_pos hg (add_pos_of_pos_of_nonneg hg ht.1)).ne')
  have hint1 : IntervalIntegrable
      (fun t ↦ (1 - t / d) * ((n / (g + t)) * (g / (g + t)) ^ n)) volume 0 d :=
    ContinuousOn.intervalIntegrable_of_Icc hd.le <|
      (continuousOn_const.sub (continuousOn_id.div_const d)).mul <|
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun _ (ht : _ ∈ Icc 0 d) ↦ (add_pos_of_pos_of_nonneg hg ht.1).ne')).mul hc_pow
  have hint2 : IntervalIntegrable (fun t ↦ (1 / d) * (1 - (g / (g + t)) ^ n)) volume 0 d :=
    ContinuousOn.intervalIntegrable_of_Icc hd.le
      (continuousOn_const.mul (continuousOn_const.sub hc_pow))
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hH0 : H 0 = 0 := by simp [H, div_self hg.ne']
  have hHd : H d = 0 := by simp [H, div_self hd.ne']
  rw [hHd, hH0, sub_zero, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul] at hzero
  linarith

private lemma rpow_succ_ratio_lt {n u : ℝ} (hn : 0 < n) (hu0 : 0 < u) (hu1 : u < 1) :
    n * (1 - u ^ (n + 1)) < (n + 1) * (1 - u ^ n) := by
  let φ : ℝ → ℝ := fun x ↦ 1 + n * x ^ (n + 1) - (n + 1) * x ^ n
  have hcont : ContinuousOn φ (Icc u 1) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.rpow_const
      fun _ (hx : _ ∈ Icc u 1) ↦ Or.inl (hu0.trans_le hx.1).ne'))).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ (hx : _ ∈ Icc u 1) ↦ Or.inl (hu0.trans_le hx.1).ne'))
  have hderiv : ∀ x ∈ interior (Icc u 1),
      HasDerivWithinAt φ (n * (n + 1) * x ^ (n - 1) * (x - 1)) (interior (Icc u 1)) x := by
    intro x hx; rw [interior_Icc] at hx; have hx0 : 0 < x := hu0.trans hx.1
    have hpow : x ^ n = x ^ (n - 1) * x := by
      calc x ^ n = x ^ ((n - 1) + 1) := by ring_nf
        _ = x ^ (n - 1) * x := by rw [Real.rpow_add hx0, Real.rpow_one]
    exact ((((hasDerivAt_id x).rpow_const (p := n + 1) (Or.inl hx0.ne')).const_mul n |>.const_add
      1).sub (((hasDerivAt_id x).rpow_const (p := n) (Or.inl hx0.ne')).const_mul
      (n + 1)) |>.congr_deriv (by
        simp only [id_eq, add_sub_cancel_right, hpow]; ring)).hasDerivWithinAt
  have hneg : ∀ x ∈ interior (Icc u 1), n * (n + 1) * x ^ (n - 1) * (x - 1) < 0 := fun x hx ↦ by
    rw [interior_Icc] at hx; have hpos : 0 < n * (n + 1) * x ^ (n - 1) := by
      have : 0 < x := hu0.trans hx.1; positivity
    nlinarith [hx.2]
  have hphi := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc u 1) hcont hderiv hneg)
    ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1
  have hphi1 : φ 1 = 0 := by simp [φ]; ring
  rw [hphi1] at hphi; dsimp [φ] at hphi; linarith

/-- An incorrect answer with nonnegative response time strictly reduces the posterior expected
mastery score whenever $a + b \le n$. -/
theorem expectScorePost_incorrect_lt {d a b n g t : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (hg : 0 < g) (ht : 0 ≤ t) (habn : a + b ≤ n) :
    expectScorePost d a (b + 1) (n + 1) (g + t) < expectScorePost d a b n g := by
  have hg' : 0 < g + t := add_pos_of_pos_of_nonneg hg ht
  have hdec_g : expectResponseDecay d (n + 1) (g + t) ≤ expectResponseDecay d (n + 1) g := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · exact (strictAntiOn_expectResponseDecay_g hd (add_pos hn one_pos) hg hg'
        (lt_add_of_pos_right g ht_pos)).le
  have hdec_n : n * expectResponseDecay d (n + 1) g < (n + 1) * expectResponseDecay d n g := by
    rw [expectResponseDecay_eq_intervalIntegral_one_sub hd (add_pos hn one_pos) hg,
      expectResponseDecay_eq_intervalIntegral_one_sub hd hn hg,
      intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hd.le]
    let diff : ℝ → ℝ := fun x ↦
      (n + 1) * (1 - (g / (g + x)) ^ n) - n * (1 - (g / (g + x)) ^ (n + 1))
    have hc : ∀ m : ℝ, ContinuousOn (fun x : ℝ ↦ 1 - (g / (g + x)) ^ m) (Icc 0 d) := fun m ↦
      continuousOn_const.sub ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun _ (hx : _ ∈ Icc 0 d) ↦ (add_pos_of_pos_of_nonneg hg hx.1).ne')).rpow_const
        (fun _ (hx : _ ∈ Icc 0 d) ↦ Or.inl (div_pos hg (add_pos_of_pos_of_nonneg hg hx.1)).ne'))
    have hint1 : IntegrableOn (fun x : ℝ ↦ 1 - (g / (g + x)) ^ (n + 1)) (Ioc 0 d) :=
      (hc (n + 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun x : ℝ ↦ 1 - (g / (g + x)) ^ n) (Ioc 0 d) :=
      (hc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hpos_int : 0 < ∫ x in Ioc (0 : ℝ) d, diff x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          sub_nonneg.mpr (rpow_succ_ratio_lt hn (div_pos hg (add_pos hg hx.1))
            ((div_lt_one (add_pos hg hx.1)).mpr (lt_add_of_pos_right g hx.1))).le)
        ((hint2.const_mul (n + 1)).sub (hint1.const_mul n))]
      exact (by simpa [Real.volume_Ioo] using hd : (0 : ℝ≥0∞) < volume (Ioo 0 d)).trans_le
        (measure_mono fun x hx ↦ ⟨ne_of_gt (sub_pos.mpr (rpow_succ_ratio_lt hn
          (div_pos hg (add_pos hg hx.1))
          ((div_lt_one (add_pos hg hx.1)).mpr (lt_add_of_pos_right g hx.1)))), ⟨hx.1, hx.2.le⟩⟩)
    rw [integral_sub (hint2.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul] at hpos_int
    linarith [mul_pos (one_div_pos.mpr hd) hpos_int]
  have hab_ratio : (n + 1) / n ≤ (a + b + 1) / (a + b) := by
    rw [div_le_div_iff₀ hn (add_pos ha hb)]; nlinarith
  have hdec_step : expectResponseDecay d (n + 1) g < ((a + b + 1) / (a + b)) *
      expectResponseDecay d n g := by
    have h1 : expectResponseDecay d (n + 1) g < ((n + 1) / n) * expectResponseDecay d n g := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hn]; linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_right hab_ratio (expectResponseDecay_pos hd hn hg).le)
  rw [expectScorePost_def, expectScorePost_def]
  calc (a / (a + (b + 1))) * expectResponseDecay d (n + 1) (g + t)
      ≤ (a / (a + b + 1)) * expectResponseDecay d (n + 1) g := by
        rw [add_assoc a b 1]; exact mul_le_mul_of_nonneg_left hdec_g (div_pos ha (by linarith)).le
    _ < (a / (a + b + 1)) * (((a + b + 1) / (a + b)) * expectResponseDecay d n g) :=
        mul_lt_mul_of_pos_left hdec_step (div_pos ha (by linarith))
    _ = (a / (a + b)) * expectResponseDecay d n g := by
        have hab0 : a + b ≠ 0 := (add_pos ha hb).ne'
        have hab1 : a + b + 1 ≠ 0 := by linarith
        field_simp [hab0, hab1]

/-- Uncertain student state $(0.55, 0.45, 2, 0.5)$ with $\mathbb{E}[Z] > 0.5$ whose optimal
Bellman decision is to continue. -/
noncomputable def stateUnc : InfoState :=
  mkInfoState (55 / 100) (45 / 100) 2 (5 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equality for `stateUnc`. -/
theorem stateUnc_def :
    stateUnc = mkInfoState (55 / 100) (45 / 100) 2 (5 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Witness of genuine uncertainty separation at `stateUnc` with $d = 20$, $\eta = 0.8$,
$\xi = 0.5$. -/
theorem uncertainty_separation_witness :
    1 / 2 < expectScorePost 20 (55 / 100) (45 / 100) 2 (5 / 10) ∧
      optimalValue 20 (4 / 5) (1 / 2) stateUnc ≤ 2469 / 1000 ∧
      optimalValue 20 (4 / 5) (1 / 2) stateUnc < (1 / 2) / (1 - 4 / 5) ∧
      optimalDecision 20 (4 / 5) (1 / 2) stateUnc = true := by
  have hd : (0 : ℝ) < 20 := by norm_num
  have hη0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hη1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hle_top : ∀ s : InfoState, optimalValue 20 (4 / 5) (1 / 2) s ≤ 5 / 2 := fun s ↦ by
    have h := optimalValue_le hd hη0 hη1 (1 / 2) s; norm_num at h; exact h
  have h_inc : ∀ t : ℝ, 0 < t →
      optimalValue 20 (4 / 5) (1 / 2) (stepIncorrect stateUnc t) ≤ 2275 / 1000 := fun t ht ↦ by
    let s' := stepIncorrect stateUnc t
    have hbell : optimalValue 20 (4 / 5) (1 / 2) s' ≤
        continuationFun 20 (4 / 5) (optimalValue 20 (4 / 5) (1 / 2)) s' := by
      rw [optimalValue_eq_bellmanFun hd hη0 hη1 (1 / 2) s', bellmanFun_def]; exact min_le_left _ _
    rw [continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd (4 / 5)
      (optimalValue 20 (4 / 5) (1 / 2)).continuous.measurable
      ⟨‖optimalValue 20 (4 / 5) (1 / 2)‖,
        fun y ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm y⟩ s'] at hbell
    have hprob :
        expectScorePost 20 (infoAlpha s') (infoBeta s') (infoN s') (infoGamma s') < 275 / 1000 := by
      have hlt := expectScorePost_lt_prob hd (infoAlpha_pos s') (infoBeta_pos s')
        (infoN_pos s') (infoGamma_pos s')
      have ha : infoAlpha s' = 55 / 100 := rfl
      have hb : infoBeta s' = 145 / 100 := by simp [s', stateUnc]; norm_num
      rw [ha, hb] at hlt ⊢; norm_num at hlt ⊢; exact hlt
    have hint_le : ∫ y, optimalValue 20 (4 / 5) (1 / 2) y ∂pomdpContinueKernel s' ≤ 5 / 2 := by
      calc ∫ y, optimalValue 20 (4 / 5) (1 / 2) y ∂pomdpContinueKernel s'
          ≤ ∫ _ : InfoState, (5 / 2 : ℝ) ∂pomdpContinueKernel s' :=
            integral_mono (Integrable.of_bound
              (optimalValue 20 (4 / 5) (1 / 2)).continuous.aestronglyMeasurable
              ‖optimalValue 20 (4 / 5) (1 / 2)‖
              (ae_of_all _ fun y ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm y))
              (integrable_const (5 / 2 : ℝ)) hle_top
        _ = 5 / 2 := by simp
    linarith
  have hcont_unc :
      continuationOp 20 (4 / 5) (optimalValue 20 (4 / 5) (1 / 2)) stateUnc < 2469 / 1000 := by
    rw [continuationOp_apply hd,
      continuationFun_eq_expectScorePost_add_integral_pomdpContinueKernel hd (4 / 5)
        (optimalValue 20 (4 / 5) (1 / 2)).continuous.measurable
        ⟨‖optimalValue 20 (4 / 5) (1 / 2)‖,
          fun y ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm y⟩ stateUnc,
      integral_pomdpContinueKernel (optimalValue 20 (4 / 5) (1 / 2)).continuous.measurable
        ⟨‖optimalValue 20 (4 / 5) (1 / 2)‖,
          fun y ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm y⟩ stateUnc]
    let ν := TauCeti.Probability.generalizedParetoMeasure
      (infoGamma stateUnc / infoN stateUnc) (1 / infoN stateUnc)
    let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
      (div_pos (infoGamma_pos stateUnc) (infoN_pos stateUnc)) (1 / infoN stateUnc)
    have hc_int : ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepCorrect stateUnc t) ∂ν ≤ 5 / 2 := by
      calc ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepCorrect stateUnc t) ∂ν
          ≤ ∫ _ : ℝ, (5 / 2 : ℝ) ∂ν :=
            integral_mono (Integrable.of_bound ((optimalValue 20 (4 / 5) (1 / 2)).continuous.comp
              (continuous_stepCorrect.comp
                (continuous_const.prodMk continuous_id))).aestronglyMeasurable
              ‖optimalValue 20 (4 / 5) (1 / 2)‖
              (ae_of_all _ fun t ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm _))
              (integrable_const (5 / 2 : ℝ)) (fun _ ↦ hle_top _)
        _ = 5 / 2 := by simp
    have hi_int :
        ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepIncorrect stateUnc t) ∂ν ≤ 2275 / 1000 := by
      calc ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepIncorrect stateUnc t) ∂ν
          ≤ ∫ _ : ℝ, (2275 / 1000 : ℝ) ∂ν :=
            integral_mono_ae (Integrable.of_bound
              ((optimalValue 20 (4 / 5) (1 / 2)).continuous.comp
                (continuous_stepIncorrect.comp
                  (continuous_const.prodMk continuous_id))).aestronglyMeasurable
              ‖optimalValue 20 (4 / 5) (1 / 2)‖
              (ae_of_all _ fun t ↦ (optimalValue 20 (4 / 5) (1 / 2)).norm_coe_le_norm _))
              (integrable_const (2275 / 1000 : ℝ))
              ((TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
                (infoGamma stateUnc / infoN stateUnc) (1 / infoN stateUnc)).mono
                fun t ht ↦ h_inc t ht.1)
        _ = 2275 / 1000 := by simp
    change expectScorePost 20 (infoAlpha stateUnc) (infoBeta stateUnc) (infoN stateUnc)
          (infoGamma stateUnc) +
        (4 / 5) * ((infoAlpha stateUnc / (infoAlpha stateUnc + infoBeta stateUnc)) *
            ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepCorrect stateUnc t) ∂ν +
          (infoBeta stateUnc / (infoAlpha stateUnc + infoBeta stateUnc)) *
            ∫ t, optimalValue 20 (4 / 5) (1 / 2) (stepIncorrect stateUnc t) ∂ν) < 2469 / 1000
    have hα : infoAlpha stateUnc = 55 / 100 := rfl; have hβ : infoBeta stateUnc = 45 / 100 := rfl
    have hn : infoN stateUnc = 2 := rfl; have hγ : infoGamma stateUnc = 5 / 10 := rfl
    rw [hα, hβ, hn, hγ]; linarith [expectScorePost_uncertainty_bounds.2]
  have hval_eq : optimalValue 20 (4 / 5) (1 / 2) stateUnc =
      continuationOp 20 (4 / 5) (optimalValue 20 (4 / 5) (1 / 2)) stateUnc := by
    conv_lhs => rw [← bellmanOp_optimalValue hd hη0 hη1 (1 / 2)]
    rw [bellmanOp_def]; exact min_eq_left (by linarith)
  exact ⟨by linarith [expectScorePost_uncertainty_bounds.1],
    by linarith, by linarith, (optimalDecision_eq_true_iff _ _ _ _).mpr (by linarith)⟩

end UncertaintySeparation

/-! ### Section 4.3 Erratum 1: Linear value-function ansatz -/

section LinearAnsatzErratum

/-- Student state $s_1 = (8, 2, 10, 12)$. -/
noncomputable def stateS1 : InfoState :=
  mkInfoState 8 2 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Student state $s_2 = (6, 4, 10, 12)$. -/
noncomputable def stateS2 : InfoState :=
  mkInfoState 6 4 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Linear ansatz $V(\alpha, \beta, n, \gamma) = \alpha + \beta - 0.71 n - 0.37 \gamma$. -/
noncomputable def paperLinearAnsatz (s : InfoState) : ℝ :=
  infoAlpha s + infoBeta s - (71 / 100) * infoN s - (37 / 100) * infoGamma s

/-- Definitional equality for `paperLinearAnsatz`. -/
theorem paperLinearAnsatz_def (s : InfoState) :
    paperLinearAnsatz s =
      infoAlpha s + infoBeta s - (71 / 100) * infoN s - (37 / 100) * infoGamma s := rfl

/-- Evaluation of `paperLinearAnsatz` at $s_1 = (8, 2, 10, 12)$. -/
theorem paperLinearAnsatz_stateS1 : paperLinearAnsatz stateS1 = -154 / 100 := by
  simp [paperLinearAnsatz_def, stateS1]; norm_num

/-- Evaluation of `paperLinearAnsatz` at $s_2 = (6, 4, 10, 12)$. -/
theorem paperLinearAnsatz_stateS2 : paperLinearAnsatz stateS2 = -154 / 100 := by
  simp [paperLinearAnsatz_def, stateS2]; norm_num

/-- `paperLinearAnsatz` assigns the exact same value $-1.54$ to $s_1$ and $s_2$. -/
theorem paperLinearAnsatz_s1_eq_s2 :
    paperLinearAnsatz stateS1 = paperLinearAnsatz stateS2 := by
  rw [paperLinearAnsatz_stateS1, paperLinearAnsatz_stateS2]

private lemma continuationFun_affine_eq {d η : ℝ} (hd : 0 < d) (c₀ k₁ k₂ k₃ k₄ : ℝ)
    {s : InfoState} (hn : 1 < infoN s) :
    let A : InfoState → ℝ := fun x ↦
      c₀ + k₁ * infoAlpha x + k₂ * infoBeta x + k₃ * infoN x + k₄ * infoGamma x
    continuationFun d η A s =
      expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * (A s + (infoAlpha s * k₁ + infoBeta s * k₂) / (infoAlpha s + infoBeta s) +
          k₃ + k₄ * (infoGamma s / (infoN s - 1))) := by
  intro A
  let ν := TauCeti.Probability.generalizedParetoMeasure (infoGamma s / infoN s) (1 / infoN s)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos (infoGamma_pos s) (infoN_pos s)) (1 / infoN s)
  have hint_id := (integrable_id_generalizedParetoMeasure_div_inv_iff (infoN_pos s)
    (infoGamma_pos s)).mpr hn
  have hmean := integral_id_generalizedParetoMeasure_div_inv hn (infoGamma_pos s)
  have hint_rew := integrable_max_one_sub_div_generalizedParetoMeasure (infoN_pos s)
    (infoGamma_pos s) hd
  let p₁ : ℝ := infoAlpha s / (infoAlpha s + infoBeta s)
  let c₁ : ℝ := p₁ * (η * (A s + k₁ + k₃)) +
    (infoBeta s / (infoAlpha s + infoBeta s)) * (η * (A s + k₂ + k₃))
  have hcongr : (fun t ↦ p₁ * (max (1 - t / d) 0 + η * A (stepCorrect s t)) +
      (infoBeta s / (infoAlpha s + infoBeta s)) * (η * A (stepIncorrect s t))) =ᵐ[ν]
      (fun t ↦ (p₁ * max (1 - t / d) 0 + c₁) + (η * k₄) * t) := by
    filter_upwards [TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
      (infoGamma s / infoN s) (1 / infoN s)] with t ht
    have hps : p₁ + infoBeta s / (infoAlpha s + infoBeta s) = 1 := by
      dsimp [p₁]; rw [← add_div, div_self (add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne']
    have hAc : A (stepCorrect s t) = A s + k₁ + k₃ + k₄ * t := by
      simp only [A, infoAlpha_stepCorrect, infoBeta_stepCorrect, infoN_stepCorrect,
        infoGamma_stepCorrect, max_eq_left ht.1.le]; ring
    have hAi : A (stepIncorrect s t) = A s + k₂ + k₃ + k₄ * t := by
      simp only [A, infoAlpha_stepIncorrect, infoBeta_stepIncorrect, infoN_stepIncorrect,
        infoGamma_stepIncorrect, max_eq_left ht.1.le]; ring
    rw [hAc, hAi]; dsimp [c₁]
    calc p₁ * (max (1 - t / d) 0 + η * (A s + k₁ + k₃ + k₄ * t)) +
          (infoBeta s / (infoAlpha s + infoBeta s)) * (η * (A s + k₂ + k₃ + k₄ * t))
        = (p₁ * max (1 - t / d) 0 + (p₁ * (η * (A s + k₁ + k₃)) +
            (infoBeta s / (infoAlpha s + infoBeta s)) * (η * (A s + k₂ + k₃)))) +
          (p₁ + infoBeta s / (infoAlpha s + infoBeta s)) * (η * k₄) * t := by ring
      _ = _ := by rw [hps, one_mul]
  have hi1 : Integrable (fun t ↦ p₁ * max (1 - t / d) 0 + c₁) ν :=
    (hint_rew.const_mul p₁).add (integrable_const c₁)
  have hi2 : Integrable (fun t ↦ (η * k₄) * t) ν := hint_id.const_mul (η * k₄)
  rw [continuationFun_def]; change ∫ t, _ ∂ν = _
  rw [integral_congr_ae hcongr, integral_add hi1 hi2,
    integral_add (hint_rew.const_mul p₁) (integrable_const c₁),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hmean]
  change p₁ * expectResponseDecay d (infoN s) (infoGamma s) + c₁ +
      (η * k₄) * (infoGamma s / (infoN s - 1)) = _
  rw [← expectScorePost_def]; dsimp [p₁, c₁]
  field_simp [(add_pos (infoAlpha_pos s) (infoBeta_pos s)).ne']; ring

/-- The Bellman continuation integral of `paperLinearAnsatz` at $s_1$ is strictly negative. -/
theorem continuationFun_paperLinearAnsatz_stateS1_neg :
    continuationFun 20 (4 / 5) paperLinearAnsatz stateS1 < 0 := by
  have heq : paperLinearAnsatz = fun x ↦ 0 + 1 * infoAlpha x + 1 * infoBeta x +
      (-71 / 100) * infoN x + (-37 / 100) * infoGamma x := by
    ext x; rw [paperLinearAnsatz_def]; ring
  rw [heq, continuationFun_affine_eq (by norm_num) 0 1 1 (-71 / 100) (-37 / 100)
    (by simp [stateS1])]
  simp only [stateS1, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
    infoGamma_mkInfoState]
  linarith [expectScorePost_s1_bounds.2]

/-- The Bellman continuation integral of `paperLinearAnsatz` at $s_2$ is strictly negative. -/
theorem continuationFun_paperLinearAnsatz_stateS2_neg :
    continuationFun 20 (4 / 5) paperLinearAnsatz stateS2 < 0 := by
  have heq : paperLinearAnsatz = fun x ↦ 0 + 1 * infoAlpha x + 1 * infoBeta x +
      (-71 / 100) * infoN x + (-37 / 100) * infoGamma x := by
    ext x; rw [paperLinearAnsatz_def]; ring
  rw [heq, continuationFun_affine_eq (by norm_num) 0 1 1 (-71 / 100) (-37 / 100)
    (by simp [stateS2])]
  simp only [stateS2, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
    infoGamma_mkInfoState]
  linarith [expectScorePost_s2_bounds.2]

/-- No nonconstant affine function of $(\alpha, \beta, n, \gamma)$ is a fixed point of the
Bellman optimality equation for any $d > 0$, $\eta \in [0, 1)$, and $\xi \in \mathbb{R}$. -/
theorem no_nonconstant_affine_fixedPt_bellmanOp {d η : ℝ} (hd : 0 < d) (hη0 : 0 ≤ η)
    (hη1 : η < 1) (ξ c₀ k₁ k₂ k₃ k₄ : ℝ) :
    let A : InfoState → ℝ := fun s ↦
      c₀ + k₁ * infoAlpha s + k₂ * infoBeta s + k₃ * infoN s + k₄ * infoGamma s
    (∀ s, bellmanFun d η ξ A s = A s) → k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 ∧ k₄ = 0 := by
  intro A hfix; let C : ℝ := ξ / (1 - η); have h1mη : 0 < 1 - η := sub_pos.mpr hη1
  have hle_C : ∀ s, A s ≤ C := fun s ↦ by rw [← hfix s, bellmanFun_def]; exact min_le_right _ _
  have hlin_le : ∀ {k r : ℝ}, (∀ x : ℝ, 0 < x → r + k * x ≤ C) → k ≤ 0 := by
    intro k r hr; by_contra hk; push Not at hk
    have h1 := (div_le_iff₀ hk).mp (le_max_right (1 : ℝ) ((C - r + 1) / k))
    linarith [hr (max 1 ((C - r + 1) / k)) (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have hk₁_le : k₁ ≤ 0 := hlin_le (r := c₀ + k₂ + k₃ + k₄) fun α hα ↦ by
    have h := hle_C (mkInfoState α 1 1 1 hα one_pos one_pos one_pos)
    simp only [A, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, mul_one] at h; linarith
  have hk₂_le : k₂ ≤ 0 := hlin_le (r := c₀ + k₁ + k₃ + k₄) fun β hβ ↦ by
    have h := hle_C (mkInfoState 1 β 1 1 one_pos hβ one_pos one_pos)
    simp only [A, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, mul_one] at h; linarith
  have hk₃_le : k₃ ≤ 0 := hlin_le (r := c₀ + k₁ + k₂ + k₄) fun n hn ↦ by
    have h := hle_C (mkInfoState 1 1 n 1 one_pos one_pos hn one_pos)
    simp only [A, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, mul_one] at h; linarith
  have hk₄_le : k₄ ≤ 0 := hlin_le (r := c₀ + k₁ + k₂ + k₃) fun γ hγ ↦ by
    have h := hle_C (mkInfoState 1 1 1 γ one_pos one_pos one_pos hγ)
    simp only [A, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, mul_one] at h; linarith
  have hcont_eq : ∀ {s : InfoState}, 1 < infoN s → A s < C →
      (1 - η) * A s = expectScorePost d (infoAlpha s) (infoBeta s) (infoN s) (infoGamma s) +
        η * ((infoAlpha s * k₁ + infoBeta s * k₂) / (infoAlpha s + infoBeta s) +
          k₃ + k₄ * (infoGamma s / (infoN s - 1))) := by
    intro s hn hlt
    have hc_eq : continuationFun d η A s = A s := by
      have hbell : min (continuationFun d η A s) C = A s := hfix s
      rcases le_total (continuationFun d η A s) C with h | h
      · rwa [min_eq_left h] at hbell
      · rw [min_eq_right h] at hbell; linarith
    rw [continuationFun_affine_eq hd c₀ k₁ k₂ k₃ k₄ hn] at hc_eq; linarith
  let B : ℝ := |η * (k₁ + k₂ + k₃ + k₄)| + 1
  let T : ℝ := min (C - 1) (-B / (1 - η))
  have hTC : T < C := (min_le_left _ _).trans_lt (by linarith)
  have hTB : (1 - η) * T ≤ -B := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (C - 1) (-B / (1 - η))) h1mη.le
    rwa [mul_div_cancel₀ _ h1mη.ne'] at h
  have hB_lt : -B < η * (k₁ + k₂ + k₃ + k₄) := by
    dsimp [B]; linarith [neg_abs_le (η * (k₁ + k₂ + k₃ + k₄))]
  have hneg_zero : ∀ (r : ℝ) {k : ℝ}, k ≤ 0 →
      (∀ x : ℝ, 1 ≤ x → r + k * x < C → -B < (1 - η) * (r + k * x)) → k = 0 := by
    intro r k hk_le hcond
    refine le_antisymm hk_le (not_lt.mp fun hk ↦ ?_)
    let x := max 1 ((T - r) / k)
    have hrx : r + k * x ≤ T := by
      have := (div_le_iff_of_neg hk).mp (le_max_right (1 : ℝ) ((T - r) / k)); linarith
    linarith [hcond x (le_max_left _ _) (hrx.trans_lt hTC), mul_le_mul_of_nonneg_left hrx h1mη.le]
  have hk₁ : k₁ = 0 := hneg_zero (c₀ + k₂ + 2 * k₃ + k₄) hk₁_le fun α hα hlt ↦ by
    let s := mkInfoState α 1 2 1 (by linarith) one_pos (by norm_num) one_pos
    have hAs : A s = c₀ + k₂ + 2 * k₃ + k₄ + k₁ * α := by
      simp only [A, s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
        infoGamma_mkInfoState]; ring
    have heq := hcont_eq (s := s) (by simp only [s, infoN_mkInfoState]; norm_num) (by linarith)
    have hfrac : k₁ + k₂ ≤ (α * k₁ + 1 * k₂) / (α + 1) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hesp := (expectScorePost_pos hd (infoAlpha_pos s) (infoBeta_pos s) (infoN_pos s)
      (infoGamma_pos s)).le
    rw [hAs] at heq; simp only [s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState] at heq hesp
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, mul_one] at heq
    have h1 := mul_le_mul_of_nonneg_left (by linarith : k₁ + k₂ + k₃ + k₄ ≤
      (α * k₁ + 1 * k₂) / (α + 1) + k₃ + k₄) hη0
    linarith
  have hk₂ : k₂ = 0 := hneg_zero (c₀ + k₁ + 2 * k₃ + k₄) hk₂_le fun β hβ hlt ↦ by
    let s := mkInfoState 1 β 2 1 one_pos (by linarith) (by norm_num) one_pos
    have hAs : A s = c₀ + k₁ + 2 * k₃ + k₄ + k₂ * β := by
      simp only [A, s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
        infoGamma_mkInfoState]; ring
    have heq := hcont_eq (s := s) (by simp only [s, infoN_mkInfoState]; norm_num) (by linarith)
    have hfrac : k₁ + k₂ ≤ (1 * k₁ + β * k₂) / (1 + β) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hesp := (expectScorePost_pos hd (infoAlpha_pos s) (infoBeta_pos s) (infoN_pos s)
      (infoGamma_pos s)).le
    rw [hAs] at heq; simp only [s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState] at heq hesp
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, mul_one] at heq
    have h1 := mul_le_mul_of_nonneg_left (by linarith : k₁ + k₂ + k₃ + k₄ ≤
      (1 * k₁ + β * k₂) / (1 + β) + k₃ + k₄) hη0
    linarith
  have hk₃ : k₃ = 0 := hneg_zero (c₀ + k₁ + k₂ + k₃ + k₄) hk₃_le fun n hn hlt ↦ by
    let s := mkInfoState 1 1 (n + 1) 1 one_pos one_pos (by linarith) one_pos
    have hAs : A s = c₀ + k₁ + k₂ + k₃ + k₄ + k₃ * n := by
      simp only [A, s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
        infoGamma_mkInfoState]; ring
    have heq := hcont_eq (s := s) (by simp only [s, infoN_mkInfoState]; linarith) (by linarith)
    have hfrac1 : (1 : ℝ) / (n + 1 - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hfrac_k4 : k₄ ≤ k₄ * (1 / (n + 1 - 1)) := by
      simpa using mul_le_mul_of_nonpos_left hfrac1 hk₄_le
    have hesp := (expectScorePost_pos hd (infoAlpha_pos s) (infoBeta_pos s) (infoN_pos s)
      (infoGamma_pos s)).le
    rw [hAs] at heq; simp only [s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, one_mul] at heq hesp
    have h1 := mul_le_mul_of_nonneg_left (by linarith : k₁ + k₂ + k₃ + k₄ ≤
      (k₁ + k₂) / (1 + 1) + k₃ + k₄ * (1 / (n + 1 - 1))) hη0
    linarith
  have hk₄ : k₄ = 0 := by
    refine le_antisymm hk₄_le (not_lt.mp fun hk ↦ ?_)
    let n : ℝ := max 2 (1 / (1 - η) + 2)
    have hn1 : 1 < n := by linarith [le_max_left (2 : ℝ) (1 / (1 - η) + 2)]
    have hn_inv : 1 / (1 - η) < n - 1 := by linarith [le_max_right (2 : ℝ) (1 / (1 - η) + 2)]
    have hδ : 0 < (1 - η) - η / (n - 1) := by
      have hlt : η / (n - 1) < 1 - η := by
        rw [div_lt_iff₀ (by linarith)]
        have hmul := mul_lt_mul_of_pos_left hn_inv h1mη
        rw [mul_div_cancel₀ _ h1mη.ne'] at hmul; linarith
      linarith
    let rhsConst : ℝ := (1 - η) * (c₀ + k₃ * n) - η * k₃
    let γ : ℝ := max 1 (max ((C - 1 - c₀ - k₃ * n) / k₄)
      ((-rhsConst - 1) / ((1 - η) * k₄ - η * k₄ / (n - 1))))
    let s := mkInfoState 1 1 n γ one_pos one_pos (by linarith)
      (lt_of_lt_of_le one_pos (le_max_left _ _))
    have hAC : A s ≤ C - 1 := by
      have h1 : (C - 1 - c₀ - k₃ * n) / k₄ ≤ γ := (le_max_left _ _).trans (le_max_right 1 _)
      have h2 := (div_le_iff_of_neg hk).mp h1
      simp only [A, s, infoN_mkInfoState, infoGamma_mkInfoState, hk₁, hk₂, zero_mul, add_zero]
      linarith
    have heq := hcont_eq (s := s) (by simp only [s, infoN_mkInfoState]; exact hn1) (by linarith)
    have hesp := (expectScorePost_pos hd (infoAlpha_pos s) (infoBeta_pos s) (infoN_pos s)
      (infoGamma_pos s)).le
    simp only [A, s, infoAlpha_mkInfoState, infoBeta_mkInfoState, infoN_mkInfoState,
      infoGamma_mkInfoState, hk₁, hk₂, zero_mul, mul_zero, add_zero, zero_div, zero_add] at heq hesp
    have hcoeff_neg : (1 - η) * k₄ - η * k₄ / (n - 1) < 0 := by
      rw [show (1 - η) * k₄ - η * k₄ / (n - 1) = ((1 - η) - η / (n - 1)) * k₄ by ring]
      exact mul_neg_of_pos_of_neg hδ hk
    have hγ_ge : (-rhsConst - 1) / ((1 - η) * k₄ - η * k₄ / (n - 1)) ≤ γ :=
      (le_max_right _ _).trans (le_max_right 1 _)
    have hγ_bd := (div_le_iff_of_neg hcoeff_neg).mp hγ_ge
    have hdiv_eq : η * (k₃ + k₄ * (γ / (n - 1))) = η * k₃ + (η * k₄ / (n - 1)) * γ := by ring
    have hA_eq : (1 - η) * (c₀ + k₃ * n + k₄ * γ) =
        (1 - η) * (c₀ + k₃ * n) + (1 - η) * k₄ * γ := by ring
    dsimp [rhsConst] at hγ_bd
    have hmul_eq : γ * ((1 - η) * k₄ - η * k₄ / (n - 1)) =
        (1 - η) * k₄ * γ - (η * k₄ / (n - 1)) * γ := by ring
    linarith
  exact ⟨hk₁, hk₂, hk₃, hk₄⟩

end LinearAnsatzErratum

end Papers.arxiv_2103_03766
