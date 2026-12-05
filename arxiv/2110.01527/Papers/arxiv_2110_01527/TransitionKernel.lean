module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2110_01527.BellmanOperator
public import Papers.arxiv_2110_01527.ExecutionError

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Shot Generative Transition Kernels and Empirical Transition Estimators

Population two-shot Gaussian execution-error transition kernels, serve-fault resolution,
out-of-bounds absorption criteria, high-error asymptotic limits, and finite-sample Algorithm 1
empirical transition and intention estimators formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.serveFaultPMF`,
  `Papers.arxiv_2110_01527.defaultFirstServeFaultProb`,
  `Papers.arxiv_2110_01527.shotOutcomeResolveMeasure`,
  `Papers.arxiv_2110_01527.shotOutcomeResolveKernel`: calibrated serve-fault resolution (`0.91`
  self-transition, `0.09` point loss) and intermediate shot-outcome Markov resolution kernel.
- `Papers.arxiv_2110_01527.twoShotLandingOutcomeMeasure`,
  `Papers.arxiv_2110_01527.twoShotNextStateMeasure`,
  `Papers.arxiv_2110_01527.twoShotTransitionPMF`,
  `Papers.arxiv_2110_01527.isAbsorbingMDP_twoShot_of_oob`,
  `Papers.arxiv_2110_01527.tendsto_twoShotTransitionPMF_lose_one_of_oob`: population two-shot
  execution-error transition kernel composing bivariate Gaussian ball landing with Player A's shot
  generator and Player B's return-shot generator, nondegenerate Gaussian exterior positivity,
  unconditional `IsAbsorbingMDP` from out-of-bounds court regions, and high-error limits as
  `ε → ∞`.
- `Papers.arxiv_2110_01527.empiricalActionSampleCount`,
  `Papers.arxiv_2110_01527.empiricalTransitionPairCount`,
  `Papers.arxiv_2110_01527.empiricalStateActionPMF`,
  `Papers.arxiv_2110_01527.empiricalTransitionPMF`,
  `Papers.arxiv_2110_01527.isPermissibleIntentionDist_empiricalIntentionPMF`: finite-sample
  Algorithm 1 conditional-frequency transition estimator and admissibility of empirical intention
  distributions.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Section 4.1.3 and Algorithm 1 (`algo:TransProbs`):
- Serve-fault resolution (`0.91` / `0.09`): `serveFaultPMF`, `defaultFirstServeFaultProb`.
- Population two-shot transition dynamics: `twoShotTransitionPMF`,
  `toReal_twoShotTransitionPMF_transient`, `isAbsorbingMDP_twoShot_of_oob`,
  `tendsto_twoShotTransitionPMF_lose_one_of_oob`, `tendsto_twoShotTransitionPMF_win_zero_of_oob`.
- Finite-sample simulation estimator (Algorithm 1): `empiricalTransitionPMF`,
  `isPermissibleIntentionDist_empiricalIntentionPMF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators ENNReal NNReal Real Topology unitInterval MatrixOrder

namespace Papers.arxiv_2110_01527

/-! ### 1. Serve-Fault Resolution Distribution -/

private lemma sum_serveFault_weights_eq_one {T : Type*} [DecidableEq T]
    (pFirst : unitInterval) (t : T) :
    ∑ s' ∈ ({PointState.transient t, PointState.lose} : Finset (PointState T)),
      (if s' = .transient t then ENNReal.ofReal pFirst.1
       else if s' = .lose then ENNReal.ofReal (1 - pFirst.1)
       else 0) = 1 := by
  have hne : (PointState.transient t : PointState T) ≠ .lose := by simp
  rw [Finset.sum_pair hne]
  simp only [↓reduceIte, hne.symm,
    ← ENNReal.ofReal_add pFirst.2.1 (unitInterval.one_sub_nonneg pFirst),
    add_sub_cancel, ENNReal.ofReal_one]

private lemma serveFault_weight_of_notMem {T : Type*} [DecidableEq T]
    (pFirst : unitInterval) (t : T) (s' : PointState T)
    (hs' : s' ∉ ({PointState.transient t, PointState.lose} : Finset (PointState T))) :
    (if s' = .transient t then ENNReal.ofReal pFirst.1
     else if s' = .lose then ENNReal.ofReal (1 - pFirst.1)
     else 0) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
  simp [hs'.1, hs'.2]

/-- Serve-fault resolution probability mass function in serving state `t`: repeats state
`.transient t` (first-serve fault) with probability `pFirst` and transitions directly to `.lose`
(double fault) with complementary probability `1 - pFirst`. -/
def serveFaultPMF {T : Type*} (pFirst : unitInterval) (t : T) : PMF (PointState T) := by
  classical
  exact PMF.ofFinset
    (fun s' ↦
      if s' = .transient t then ENNReal.ofReal pFirst.1
      else if s' = .lose then ENNReal.ofReal (1 - pFirst.1)
      else 0)
    {PointState.transient t, PointState.lose}
    (sum_serveFault_weights_eq_one pFirst t)
    (serveFault_weight_of_notMem pFirst t)

lemma serveFaultPMF_def {T : Type*} (pFirst : unitInterval) (t : T) (s' : PointState T) :
    serveFaultPMF pFirst t s' = by
      classical
      exact if s' = .transient t then ENNReal.ofReal pFirst.1
        else if s' = .lose then ENNReal.ofReal (1 - pFirst.1)
        else 0 := by
  classical
  simp only [serveFaultPMF]; congr

lemma serveFaultPMF_apply {T : Type*} [DecidableEq T] (pFirst : unitInterval) (t : T)
    (s' : PointState T) :
    serveFaultPMF pFirst t s' =
      if s' = .transient t then ENNReal.ofReal pFirst.1
      else if s' = .lose then ENNReal.ofReal (1 - pFirst.1)
      else 0 := by
  rw [serveFaultPMF_def]; congr

@[simp, grind =] lemma serveFaultPMF_transient_self {T : Type*} (pFirst : unitInterval) (t : T) :
    serveFaultPMF pFirst t (.transient t) = ENNReal.ofReal pFirst.1 := by
  classical rw [serveFaultPMF_apply]; simp

@[simp, grind =] lemma serveFaultPMF_transient_of_ne {T : Type*} (pFirst : unitInterval) {t t' : T}
    (hne : t' ≠ t) : serveFaultPMF pFirst t (.transient t') = 0 := by
  classical rw [serveFaultPMF_apply]; simp [hne]

@[simp, grind =] lemma serveFaultPMF_win {T : Type*} (pFirst : unitInterval) (t : T) :
    serveFaultPMF pFirst t .win = 0 := by
  classical rw [serveFaultPMF_apply]; simp

@[simp, grind =] lemma serveFaultPMF_lose {T : Type*} (pFirst : unitInterval) (t : T) :
    serveFaultPMF pFirst t .lose = ENNReal.ofReal (1 - pFirst.1) := by
  classical rw [serveFaultPMF_apply]; simp

@[grind =] lemma toReal_serveFaultPMF_transient_self {T : Type*} (pFirst : unitInterval)
    (t : T) : (serveFaultPMF pFirst t (.transient t)).toReal = pFirst.1 := by
  rw [serveFaultPMF_transient_self, ENNReal.toReal_ofReal pFirst.2.1]

@[grind =] lemma toReal_serveFaultPMF_lose {T : Type*} (pFirst : unitInterval) (t : T) :
    (serveFaultPMF pFirst t .lose).toReal = 1 - pFirst.1 := by
  rw [serveFaultPMF_lose, ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg pFirst)]

/-- Calibrated conditional probability `0.91` (`91 / 100`) that a simulated serve fault occurred
on a first serve rather than a second serve. -/
def defaultFirstServeFaultProb : unitInterval :=
  ⟨91 / 100, by norm_num, by norm_num⟩

lemma defaultFirstServeFaultProb_def :
    defaultFirstServeFaultProb = ⟨91 / 100, by norm_num, by norm_num⟩ := (rfl)

@[simp, grind =] lemma coe_defaultFirstServeFaultProb :
    (defaultFirstServeFaultProb : ℝ) = 91 / 100 := (rfl)

/-- Under `defaultFirstServeFaultProb`, a serve fault self-transitions to the serving state with
probability `0.91`. -/
theorem toReal_serveFaultPMF_default_self {T : Type*} (t : T) :
    (serveFaultPMF defaultFirstServeFaultProb t (.transient t)).toReal = 0.91 := by
  rw [toReal_serveFaultPMF_transient_self, coe_defaultFirstServeFaultProb]; norm_num

/-- Under `defaultFirstServeFaultProb`, a serve fault transitions to `.lose` with probability
`0.09`. -/
theorem toReal_serveFaultPMF_default_lose {T : Type*} (t : T) :
    (serveFaultPMF defaultFirstServeFaultProb t .lose).toReal = 0.09 := by
  rw [toReal_serveFaultPMF_lose, coe_defaultFirstServeFaultProb]; norm_num

/-! ### 2. Population Two-Shot Execution-Error Transition Kernel -/

section TwoShotTransition

variable {T A Aux : Type*} [MeasurableSpace Aux]

/-- Probability measure on `PointState T` resolving an intermediate outcome `o : ShotOutcome Aux`
from transient state `t : T`, given first-serve fault probability `pFirst` and Player B's
conditional return-shot generator `G_B : Kernel Aux (PointState T)`. -/
def shotOutcomeResolveMeasure (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (t : T) (o : ShotOutcome Aux) : Measure (PointState T) :=
  match o with
  | .opponentTurn sBar => G_B sBar
  | .serveFault => (serveFaultPMF pFirst t).toMeasure
  | .win => Measure.dirac .win
  | .lose => Measure.dirac .lose

lemma shotOutcomeResolveMeasure_def (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (t : T) (o : ShotOutcome Aux) :
    shotOutcomeResolveMeasure G_B pFirst t o =
      match o with
      | .opponentTurn sBar => G_B sBar
      | .serveFault => (serveFaultPMF pFirst t).toMeasure
      | .win => Measure.dirac .win
      | .lose => Measure.dirac .lose := by
  cases o <;> rfl

@[simp, grind =] lemma shotOutcomeResolveMeasure_opponentTurn (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) (sBar : Aux) :
    shotOutcomeResolveMeasure G_B pFirst t (.opponentTurn sBar) = G_B sBar := (rfl)

@[simp, grind =] lemma shotOutcomeResolveMeasure_serveFault (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) :
    shotOutcomeResolveMeasure G_B pFirst t .serveFault = (serveFaultPMF pFirst t).toMeasure :=
  (rfl)

@[simp, grind =] lemma shotOutcomeResolveMeasure_win (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) :
    shotOutcomeResolveMeasure G_B pFirst t .win = Measure.dirac .win := (rfl)

@[simp, grind =] lemma shotOutcomeResolveMeasure_lose (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) :
    shotOutcomeResolveMeasure G_B pFirst t .lose = Measure.dirac .lose := (rfl)

lemma measurable_shotOutcomeResolveMeasure (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) :
    Measurable (shotOutcomeResolveMeasure G_B pFirst t) :=
  measurable_shotOutcome_elim G_B.measurable
    (serveFaultPMF pFirst t).toMeasure (Measure.dirac .win) (Measure.dirac .lose)

instance instIsProbabilityMeasureShotOutcomeResolve (G_B : Kernel Aux (PointState T))
    [IsMarkovKernel G_B] (pFirst : unitInterval) (t : T) (o : ShotOutcome Aux) :
    IsProbabilityMeasure (shotOutcomeResolveMeasure G_B pFirst t o) := by
  cases o
  · exact IsMarkovKernel.isProbabilityMeasure _
  · exact PMF.toMeasure.isProbabilityMeasure _
  · exact Measure.dirac.isProbabilityMeasure
  · exact Measure.dirac.isProbabilityMeasure

/-- Markov kernel from `ShotOutcome Aux` to `PointState T` resolving intermediate outcomes via
`shotOutcomeResolveMeasure`. -/
def shotOutcomeResolveKernel (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (t : T) : Kernel (ShotOutcome Aux) (PointState T) :=
  ⟨shotOutcomeResolveMeasure G_B pFirst t, measurable_shotOutcomeResolveMeasure G_B pFirst t⟩

lemma shotOutcomeResolveKernel_def (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (t : T) :
    shotOutcomeResolveKernel G_B pFirst t =
      ⟨shotOutcomeResolveMeasure G_B pFirst t,
        measurable_shotOutcomeResolveMeasure G_B pFirst t⟩ := (rfl)

@[simp, grind =] lemma shotOutcomeResolveKernel_apply (G_B : Kernel Aux (PointState T))
    (pFirst : unitInterval) (t : T) (o : ShotOutcome Aux) :
    shotOutcomeResolveKernel G_B pFirst t o = shotOutcomeResolveMeasure G_B pFirst t o := (rfl)

instance instIsMarkovKernelShotOutcomeResolve (G_B : Kernel Aux (PointState T))
    [IsMarkovKernel G_B] (pFirst : unitInterval) (t : T) :
    IsMarkovKernel (shotOutcomeResolveKernel G_B pFirst t) :=
  ⟨fun o ↦ by rw [shotOutcomeResolveKernel_apply]; infer_instance⟩

/-- Next-state probability measure on `PointState T` conditioned on transient state `t : T` and
realized ball landing point `x : CourtPoint`, obtained by binding Player A's shot generator
`G_A (t, x)` with `shotOutcomeResolveKernel G_B pFirst t`. -/
def twoShotLandingOutcomeMeasure [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval) (t : T) (x : CourtPoint) :
    Measure (PointState T) :=
  (G_A (t, x)).bind (shotOutcomeResolveKernel G_B pFirst t)

lemma twoShotLandingOutcomeMeasure_def [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval) (t : T) (x : CourtPoint) :
    twoShotLandingOutcomeMeasure G_A G_B pFirst t x =
      (G_A (t, x)).bind (shotOutcomeResolveKernel G_B pFirst t) := (rfl)

lemma measurable_twoShotLandingOutcomeMeasure [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval) (t : T) :
    Measurable (twoShotLandingOutcomeMeasure G_A G_B pFirst t) :=
  (Measure.measurable_bind' (shotOutcomeResolveKernel G_B pFirst t).measurable).comp
    (G_A.measurable.comp measurable_prodMk_left)

@[simp, grind =] lemma twoShotLandingOutcomeMeasure_apply [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval) (t : T) (x : CourtPoint)
    (S : Set (PointState T)) :
    twoShotLandingOutcomeMeasure G_A G_B pFirst t x S =
      ∫⁻ o, shotOutcomeResolveMeasure G_B pFirst t o S ∂G_A (t, x) := by
  rw [twoShotLandingOutcomeMeasure_def,
    Measure.bind_apply MeasurableSet.of_discrete (Kernel.aemeasurable _)]
  simp only [shotOutcomeResolveKernel_apply]

instance instIsProbabilityMeasureTwoShotLandingOutcome [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B]
    (pFirst : unitInterval) (t : T) (x : CourtPoint) :
    IsProbabilityMeasure (twoShotLandingOutcomeMeasure G_A G_B pFirst t x) :=
  ⟨by
    rw [twoShotLandingOutcomeMeasure_apply]
    exact lintegral_eq_const (ae_of_all _ fun _ ↦ measure_univ)⟩

/-- Population two-shot next-state distribution on `PointState T` from transient state `t` under
action `a` and execution-error scale `ε`, integrating `twoShotLandingOutcomeMeasure` against
`executionGaussian μ cov ε t a`. -/
def twoShotNextStateMeasure [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) : Measure (PointState T) :=
  (executionGaussian μ cov ε t a).bind (twoShotLandingOutcomeMeasure G_A G_B pFirst t)

lemma twoShotNextStateMeasure_def [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) :
    twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a =
      (executionGaussian μ cov ε t a).bind
        (twoShotLandingOutcomeMeasure G_A G_B pFirst t) := (rfl)

@[simp, grind =] lemma twoShotNextStateMeasure_apply [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) (S : Set (PointState T)) :
    twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a S =
      ∫⁻ x, twoShotLandingOutcomeMeasure G_A G_B pFirst t x S ∂executionGaussian μ cov ε t a := by
  rw [twoShotNextStateMeasure_def,
    Measure.bind_apply MeasurableSet.of_discrete
      (measurable_twoShotLandingOutcomeMeasure G_A G_B pFirst t).aemeasurable]

instance instIsProbabilityMeasureTwoShotNextState [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) :
    IsProbabilityMeasure (twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a) :=
  ⟨by
    rw [twoShotNextStateMeasure_apply]
    exact lintegral_eq_const (ae_of_all _ fun _ ↦ measure_univ)⟩

/-- Population two-shot execution-error transition probability mass function
$P_\varepsilon(s' \mid s, a)$ on `PointState T`, composing bivariate Gaussian landing error
`executionGaussian μ cov ε t a` with Player A's conditional shot generator `G_A`, serve-fault
resolution `serveFaultPMF pFirst t`, and Player B's return-shot generator `G_B` on transient
states while keeping `win` and `lose` absorbing. -/
def twoShotTransitionPMF [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (s : PointState T) (a : A) : PMF (PointState T) :=
  have : Countable (PointState T) := (pointStateEquiv T).countable_iff.mpr inferInstance
  match s with
  | .transient t => (twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a).toPMF
  | .win => PMF.pure .win
  | .lose => PMF.pure .lose

lemma twoShotTransitionPMF_def [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (s : PointState T) (a : A) :
    twoShotTransitionPMF μ cov G_A G_B pFirst ε s a =
      have : Countable (PointState T) := (pointStateEquiv T).countable_iff.mpr inferInstance
      match s with
      | .transient t => (twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a).toPMF
      | .win => PMF.pure .win
      | .lose => PMF.pure .lose := by
  cases s <;> rfl

@[simp, grind =] lemma twoShotTransitionPMF_win [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (a : A) :
    twoShotTransitionPMF μ cov G_A G_B pFirst ε .win a = PMF.pure .win := (rfl)

@[simp, grind =] lemma twoShotTransitionPMF_lose [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (a : A) :
    twoShotTransitionPMF μ cov G_A G_B pFirst ε .lose a = PMF.pure .lose := (rfl)

@[simp, grind =] lemma twoShotTransitionPMF_transient_apply [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) (s' : PointState T) :
    twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a s' =
      ∫⁻ x, twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}
        ∂executionGaussian μ cov ε t a := by
  have : Countable (PointState T) := (pointStateEquiv T).countable_iff.mpr inferInstance
  change (twoShotNextStateMeasure μ cov G_A G_B pFirst ε t a).toPMF s' = _
  rw [Measure.toPMF_apply, twoShotNextStateMeasure_apply]

/-- `twoShotTransitionPMF` satisfies `IsAbsorbingTransition` for every error scale `ε`. -/
theorem isAbsorbingTransition_twoShotTransitionPMF [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval) (ε : ℝ) :
    IsAbsorbingTransition (twoShotTransitionPMF μ cov G_A G_B pFirst ε) := by
  rw [isAbsorbingTransition_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Integrability of the conditional next-state probability
`x ↦ (twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}).toReal` under any finite measure on
`CourtPoint`. -/
lemma integrable_toReal_twoShotLandingOutcomeMeasure [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (t : T) (s' : PointState T) (ν : Measure CourtPoint) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}).toReal) ν := by
  have hmeas : Measurable
      (fun x ↦ (twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}).toReal) :=
    ((Measure.measurable_coe MeasurableSet.of_discrete).comp
      (measurable_twoShotLandingOutcomeMeasure G_A G_B pFirst t)).ennreal_toReal
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hprob : twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'} ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hprob)

/-- Bochner integral representation of the real transition probability
`(twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a s').toReal` against the bivariate
Gaussian landing distribution `executionGaussian μ cov ε t a`. -/
theorem toReal_twoShotTransitionPMF_transient [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    (ε : ℝ) (t : T) (a : A) (s' : PointState T) :
    (twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a s').toReal =
      ∫ x, (twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}).toReal
        ∂executionGaussian μ cov ε t a := by
  have hmeas : Measurable (fun x ↦ twoShotLandingOutcomeMeasure G_A G_B pFirst t x {s'}) :=
    (Measure.measurable_coe MeasurableSet.of_discrete).comp
      (measurable_twoShotLandingOutcomeMeasure G_A G_B pFirst t)
  rw [twoShotTransitionPMF_transient_apply,
    integral_toReal hmeas.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]

/-! ### 3. Gaussian Exterior Positivity, OOB Absorption, and High-Error Limits -/

/-- Every nondegenerate scaled bivariate Gaussian `executionGaussian μ cov ε s a` (`0 < ε`,
`(cov s a).PosDef`) assigns strictly positive probability mass to the complement of any bounded
court region `R ⊆ CourtPoint`. -/
theorem executionGaussian_compl_ne_zero_of_isBounded {S A : Type*}
    (μ : S → A → CourtPoint) (cov : S → A → CovMatrix2)
    {ε : ℝ} {s : S} {a : A} {R : Set CourtPoint}
    (hcov : (cov s a).PosDef) (hε : 0 < ε) (hR_bdd : Bornology.IsBounded R) :
    executionGaussian μ cov ε s a Rᶜ ≠ 0 := by
  obtain ⟨r₀, hr₀⟩ := hR_bdd.subset_closedBall (μ s a)
  let r : ℝ := max r₀ 0 + 1
  have hr_pos : 0 < r := by positivity
  have hR_sub : R ⊆ Metric.closedBall (μ s a) r :=
    hr₀.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left r₀ 0]))
  have hcompl_sub : (Metric.closedBall (μ s a) r)ᶜ ⊆ Rᶜ := Set.compl_subset_compl.mpr hR_sub
  let v : NNReal := ((ε • cov s a) 0 0).toNNReal
  have hdiag_pos : 0 < (cov s a) 0 0 := by
    let e₀ : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
    have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by simpa [e₀] using congr_fun h 0)
    simpa [e₀] using hcov.re_dotProduct_pos he₀
  have hv_pos : 0 < (v : ℝ) := by
    have hsmul_pos : 0 < (ε • cov s a) 0 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_pos hε hdiag_pos
    simpa [v, Real.toNNReal_of_nonneg hsmul_pos.le] using hsmul_pos
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := μ s a) (S := ε • cov s a) (hcov.posSemidef.smul hε.le) (i := (0 : Fin 2))
  let slab : Set CourtPoint :=
    (fun x : CourtPoint ↦ x 0) ⁻¹' Set.Icc (μ s a 0 + r + 1) (μ s a 0 + r + 2)
  have hslab_sub : slab ⊆ (Metric.closedBall (μ s a) r)ᶜ := by
    intro x hx hball
    simp only [slab, Set.mem_preimage, Set.mem_Icc] at hx
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hball
    have hle : dist (x 0) (μ s a 0) ≤ √(dist (x 0) (μ s a 0) ^ 2 + dist (x 1) (μ s a 1) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg (dist (x 1) (μ s a 1))))
    rw [Real.dist_eq] at hle
    linarith [le_abs_self (x 0 - μ s a 0), le_trans hle hball, hx.1]
  have hslab_pos : 0 < executionGaussian μ cov ε s a slab := by
    rw [executionGaussian_def, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    change 0 < ProbabilityTheory.gaussianReal (μ s a 0) v
      (Set.Icc (μ s a 0 + r + 1) (μ s a 0 + r + 2))
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral (μ s a 0) hv_ne _,
      ENNReal.ofReal_pos, MeasureTheory.integral_Icc_eq_integral_Ioc' Real.volume_singleton,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hpdf_cont : Continuous (ProbabilityTheory.gaussianPDFReal (μ s a 0) v) := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      fun_prop
    exact intervalIntegral.integral_pos (by linarith) hpdf_cont.continuousOn
      (fun u _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg (μ s a 0) v u)
      ⟨μ s a 0 + r + 1, Set.left_mem_Icc.mpr (by linarith),
        ProbabilityTheory.gaussianPDFReal_pos (μ s a 0) v _ hv_ne⟩
  intro hR_zero
  exact hslab_pos.ne' (measure_mono_null (hslab_sub.trans hcompl_sub) hR_zero)

/-- Whenever `G_A (t, x)` puts positive mass on `{.lose}` or (with `pFirst < 1`) on
`{.serveFault}`, `twoShotLandingOutcomeMeasure` assigns strictly positive probability to `.lose`. -/
lemma twoShotLandingOutcomeMeasure_lose_pos_of_lose_or_fault [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux))
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    {t : T} {x : CourtPoint} (hp : (pFirst : ℝ) < 1)
    (hoob : G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0) :
    0 < twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose} := by
  rw [twoShotLandingOutcomeMeasure_apply]
  rcases hoob with hlose | hfault
  · have hle : ∫⁻ o, ({ShotOutcome.lose} : Set (ShotOutcome Aux)).indicator 1 o
        ∂G_A (t, x) ≤
        ∫⁻ o, shotOutcomeResolveMeasure G_B pFirst t o {PointState.lose} ∂G_A (t, x) := by
      refine lintegral_mono fun o ↦ ?_
      by_cases ho : o ∈ ({ShotOutcome.lose} : Set (ShotOutcome Aux))
      · rw [Set.mem_singleton_iff] at ho; subst ho; simp
      · simp [ho]
    rw [lintegral_indicator_one measurableSet_singleton_lose] at hle
    exact (pos_iff_ne_zero.mpr hlose).trans_le hle
  · have h1m_pos : 0 < ENNReal.ofReal (1 - (pFirst : ℝ)) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)
    have hle : ∫⁻ o, ({ShotOutcome.serveFault} : Set (ShotOutcome Aux)).indicator
          (fun _ ↦ ENNReal.ofReal (1 - (pFirst : ℝ))) o ∂G_A (t, x) ≤
        ∫⁻ o, shotOutcomeResolveMeasure G_B pFirst t o {PointState.lose} ∂G_A (t, x) := by
      refine lintegral_mono fun o ↦ ?_
      by_cases ho : o ∈ ({ShotOutcome.serveFault} : Set (ShotOutcome Aux))
      · rw [Set.mem_singleton_iff] at ho
        subst ho
        rw [Set.indicator_of_mem (Set.mem_singleton _), shotOutcomeResolveMeasure_serveFault,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), serveFaultPMF_lose]
      · simp [ho]
    rw [lintegral_indicator measurableSet_singleton_serveFault, lintegral_const,
      Measure.restrict_apply_univ] at hle
    exact (ENNReal.mul_pos h1m_pos.ne' hfault).trans_le hle

/-- Concrete Gaussian-driven `IsAbsorbingMDP` theorem: if `inboundCourt` is a bounded region of
`CourtPoint`, every base covariance `cov t a` is positive definite, `pFirst < 1`, and
out-of-bounds landings `x ∈ inboundCourtᶜ` have positive conditional probability of either an
immediate point-losing error (`ShotOutcome.lose`, e.g., rally/return OOB) or a serve fault
(`ShotOutcome.serveFault`, which transitions to `.lose` with positive probability `1 - pFirst`),
then `twoShotTransitionPMF` forms an absorbing MDP for every execution-error scale `ε > 0`. -/
theorem isAbsorbingMDP_twoShot_of_oob [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B]
    {pFirst : unitInterval} (hp : (pFirst : ℝ) < 1)
    {inboundCourt : Set CourtPoint} (hbdd : Bornology.IsBounded inboundCourt)
    {A_s : PointState T → Finset A} (hA : ∀ s, (A_s s).Nonempty)
    (hcov : ∀ t a, a ∈ A_s (.transient t) → (cov t a).PosDef)
    (hoob : ∀ t x, x ∈ inboundCourtᶜ →
      G_A (t, x) {ShotOutcome.lose} ≠ 0 ∨ G_A (t, x) {ShotOutcome.serveFault} ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    IsAbsorbingMDP (twoShotTransitionPMF μ cov G_A G_B pFirst ε) A_s := by
  refine isAbsorbingMDP_of_pos_terminal hA
    (isAbsorbingTransition_twoShotTransitionPMF μ cov G_A G_B pFirst ε) fun t a ha ↦ Or.inr ?_
  rw [twoShotTransitionPMF_transient_apply]
  have hf_meas : Measurable
      (fun x ↦ twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose}) :=
    (Measure.measurable_coe MeasurableSet.of_discrete).comp
      (measurable_twoShotLandingOutcomeMeasure G_A G_B pFirst t)
  intro hzero
  rw [lintegral_eq_zero_iff hf_meas] at hzero
  have hsub : inboundCourtᶜ ⊆
      {x | twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose} ≠ 0} :=
    fun x hx ↦
      (twoShotLandingOutcomeMeasure_lose_pos_of_lose_or_fault G_A G_B pFirst hp (hoob t x hx)).ne'
  have hae_zero : executionGaussian μ cov ε t a
      {x | twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose} ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hzero
  exact executionGaussian_compl_ne_zero_of_isBounded μ cov (hcov t a ha) hε hbdd
    (measure_mono_null hsub hae_zero)

/-- When an out-of-bounds shot at `x` places full `G_A (t, x)` probability `1` on
`{ShotOutcome.lose}`, `twoShotLandingOutcomeMeasure` places full probability `1` on
`{PointState.lose}` and `0` on `{PointState.win}`. -/
lemma twoShotLandingOutcomeMeasure_of_lose_eq_one [MeasurableSpace T]
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) (pFirst : unitInterval)
    {t : T} {x : CourtPoint} (hx : G_A (t, x) {ShotOutcome.lose} = 1) :
    twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose} = 1 ∧
      twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.win} = 0 := by
  have hae : ∀ᵐ o ∂G_A (t, x), o = ShotOutcome.lose := by
    rw [ae_iff]
    change G_A (t, x) ({ShotOutcome.lose} : Set (ShotOutcome Aux))ᶜ = 0
    rw [prob_compl_eq_one_sub measurableSet_singleton_lose, hx, tsub_self]
  constructor
  · rw [twoShotLandingOutcomeMeasure_apply]
    exact lintegral_eq_const (hae.mono fun o ho ↦ by subst ho; simp)
  · rw [twoShotLandingOutcomeMeasure_apply]
    have hae0 : (fun o ↦ shotOutcomeResolveMeasure G_B pFirst t o {PointState.win}) =ᵐ[G_A (t, x)]
        0 := hae.mono fun o ho ↦ by subst ho; simp
    rw [lintegral_congr_ae hae0]; simp

/-- High-error asymptotic limit for two-shot transitions: if `inboundCourt` is bounded and
measurable, `(cov t a).PosDef`, and out-of-bounds rally/return landings `x ∈ inboundCourtᶜ` result
in `ShotOutcome.lose` with probability `1`, then the one-step point-loss transition probability
`(twoShotTransitionPMF ... ε (.transient t) a .lose).toReal` converges to `1` as `ε → ∞`. -/
theorem tendsto_twoShotTransitionPMF_lose_one_of_oob [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    {t : T} {a : A} {inboundCourt : Set CourtPoint}
    (hcov : (cov t a).PosDef) (hbdd : Bornology.IsBounded inboundCourt)
    (hmeas : MeasurableSet inboundCourt)
    (hoob : ∀ x ∈ inboundCourtᶜ, G_A (t, x) {ShotOutcome.lose} = 1) :
    Tendsto (fun ε : ℝ ↦
      (twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a .lose).toReal)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_toReal_executionGaussian_compl_one_of_isBounded μ cov hcov hbdd hmeas)
    tendsto_const_nhds
    (Eventually.of_forall fun ε ↦ ?_)
    (Eventually.of_forall fun ε ↦ ?_)
  · refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [twoShotTransitionPMF_transient_apply]
    calc
      executionGaussian μ cov ε t a inboundCourtᶜ
        = ∫⁻ x, inboundCourtᶜ.indicator 1 x ∂executionGaussian μ cov ε t a :=
            (lintegral_indicator_one hmeas.compl).symm
      _ ≤ ∫⁻ x, twoShotLandingOutcomeMeasure G_A G_B pFirst t x {PointState.lose}
            ∂executionGaussian μ cov ε t a := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ inboundCourtᶜ
            · rw [Set.indicator_of_mem hx, Pi.one_apply,
                (twoShotLandingOutcomeMeasure_of_lose_eq_one G_A G_B pFirst (hoob x hx)).1]
            · simp [hx]
  · have hle := (twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a).coe_le_one .lose
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- High-error asymptotic corollary: under the hypotheses of
`tendsto_twoShotTransitionPMF_lose_one_of_oob`, the one-step point-win probability
`(twoShotTransitionPMF ... ε (.transient t) a .win).toReal` converges to `0` as `ε → ∞`. -/
theorem tendsto_twoShotTransitionPMF_win_zero_of_oob [Countable T] [MeasurableSpace T]
    (μ : T → A → CourtPoint) (cov : T → A → CovMatrix2)
    (G_A : Kernel (T × CourtPoint) (ShotOutcome Aux)) [IsMarkovKernel G_A]
    (G_B : Kernel Aux (PointState T)) [IsMarkovKernel G_B] (pFirst : unitInterval)
    {t : T} {a : A} {inboundCourt : Set CourtPoint}
    (hcov : (cov t a).PosDef) (hbdd : Bornology.IsBounded inboundCourt)
    (hmeas : MeasurableSet inboundCourt)
    (hoob : ∀ x ∈ inboundCourtᶜ, G_A (t, x) {ShotOutcome.lose} = 1) :
    Tendsto (fun ε : ℝ ↦
      (twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a .win).toReal)
      atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun ε : ℝ ↦ 1 -
        (twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a .lose).toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_twoShotTransitionPMF_lose_one_of_oob μ cov G_A G_B pFirst hcov hbdd hmeas hoob)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Eventually.of_forall fun ε ↦ ?_)
  let p := twoShotTransitionPMF μ cov G_A G_B pFirst ε (.transient t) a
  have hne : (PointState.win : PointState T) ≠ PointState.lose := by simp
  have hpair : p .win + p .lose ≤ 1 := by
    classical
    calc
      p .win + p .lose
        = ∑ s' ∈ ({PointState.win, PointState.lose} : Finset (PointState T)), p s' :=
            (Finset.sum_pair hne).symm
      _ ≤ ∑' s' : PointState T, p s' := sum_le_tsum {PointState.win, PointState.lose}
      _ = 1 := p.tsum_coe
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hpair
  rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at hreal
  linarith

end TwoShotTransition

/-! ### 4. Finite-Sample Empirical Transition Estimator -/

section EmpiricalTransition

/-- Count of simulated samples `i : Fin N` in which action `a` was drawn. -/
def empiricalActionSampleCount {T A : Type*} [DecidableEq A] {N : ℕ}
    (samples : Fin N → A × PointState T) (a : A) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a).card

lemma empiricalActionSampleCount_def {T A : Type*} [DecidableEq A] {N : ℕ}
    (samples : Fin N → A × PointState T) (a : A) :
    empiricalActionSampleCount samples a =
      (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a).card := (rfl)

@[simp, grind =] lemma empiricalActionSampleCount_apply {T A : Type*} [DecidableEq A] {N : ℕ}
    (samples : Fin N → A × PointState T) (a : A) :
    empiricalActionSampleCount samples a =
      (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a).card := (rfl)

/-- Count of simulated samples `i : Fin N` realizing action `a` followed by next state `s'`. -/
def empiricalTransitionPairCount {T A : Type*} [DecidableEq T] [DecidableEq A] {N : ℕ}
    (samples : Fin N → A × PointState T) (a : A) (s' : PointState T) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a ∧ (samples i).2 = s').card

lemma empiricalTransitionPairCount_def {T A : Type*} [DecidableEq T] [DecidableEq A] {N : ℕ}
    (samples : Fin N → A × PointState T) (a : A) (s' : PointState T) :
    empiricalTransitionPairCount samples a s' =
      (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a ∧ (samples i).2 = s').card := (rfl)

@[simp, grind =] lemma empiricalTransitionPairCount_apply {T A : Type*} [DecidableEq T]
    [DecidableEq A] {N : ℕ} (samples : Fin N → A × PointState T) (a : A) (s' : PointState T) :
    empiricalTransitionPairCount samples a s' =
      (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a ∧ (samples i).2 = s').card := (rfl)

variable {T A : Type*} [Fintype T] [DecidableEq T] [DecidableEq A] {N : ℕ}

/-- Summing `empiricalTransitionPairCount samples a s'` over all `s' : PointState T` recovers the
action sample count `empiricalActionSampleCount samples a`. -/
lemma sum_empiricalTransitionPairCount (samples : Fin N → A × PointState T) (a : A) :
    ∑ s' : PointState T, empiricalTransitionPairCount samples a s' =
      empiricalActionSampleCount samples a := by
  simp only [empiricalTransitionPairCount_apply, empiricalActionSampleCount_apply]
  have hpart : (Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a) =
      Finset.univ.biUnion (fun s' : PointState T ↦
        Finset.univ.filter fun i : Fin N ↦ (samples i).1 = a ∧ (samples i).2 = s') := by
    ext i; simp
  rw [hpart, Finset.card_biUnion]
  intro s₁ _ s₂ _ hne
  exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

lemma sum_empiricalTransition_weights_eq_one (samples : Fin N → A × PointState T)
    {a : A} (hpos : 0 < empiricalActionSampleCount samples a) :
    ∑ s' : PointState T,
      (empiricalTransitionPairCount samples a s' : ℝ≥0∞) /
        (empiricalActionSampleCount samples a : ℝ≥0∞) = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_empiricalTransitionPairCount]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Empirical conditional next-state PMF for a fixed state-action pair `(s, a)` with positive
action sample count `0 < empiricalActionSampleCount samples a`. -/
def empiricalStateActionPMF (samples : Fin N → A × PointState T) (a : A)
    (hpos : 0 < empiricalActionSampleCount samples a) : PMF (PointState T) :=
  PMF.ofFintype
    (fun s' ↦ (empiricalTransitionPairCount samples a s' : ℝ≥0∞) /
      (empiricalActionSampleCount samples a : ℝ≥0∞))
    (sum_empiricalTransition_weights_eq_one samples hpos)

lemma empiricalStateActionPMF_def (samples : Fin N → A × PointState T) (a : A)
    (hpos : 0 < empiricalActionSampleCount samples a) :
    empiricalStateActionPMF samples a hpos =
      PMF.ofFintype
        (fun s' ↦ (empiricalTransitionPairCount samples a s' : ℝ≥0∞) /
          (empiricalActionSampleCount samples a : ℝ≥0∞))
        (sum_empiricalTransition_weights_eq_one samples hpos) := (rfl)

@[simp, grind =] lemma empiricalStateActionPMF_apply (samples : Fin N → A × PointState T) (a : A)
    (hpos : 0 < empiricalActionSampleCount samples a) (s' : PointState T) :
    empiricalStateActionPMF samples a hpos s' =
      (empiricalTransitionPairCount samples a s' : ℝ≥0∞) /
        (empiricalActionSampleCount samples a : ℝ≥0∞) := (rfl)

/-- Full empirical transition kernel on `PointState T` built from statewise simulated trajectories
`samples : T → Fin N → A × PointState T` whenever a transient state-action pair has positive sample
count (falling back to `fallback t a` when `empiricalActionSampleCount (samples t) a = 0`), with
absorbing self-transitions at `win` and `lose`. -/
def empiricalTransitionPMF (samples : T → Fin N → A × PointState T)
    (fallback : T → A → PMF (PointState T)) (s : PointState T) (a : A) : PMF (PointState T) :=
  match s with
  | .transient t =>
    if hpos : 0 < empiricalActionSampleCount (samples t) a then
      empiricalStateActionPMF (samples t) a hpos
    else fallback t a
  | .win => PMF.pure .win
  | .lose => PMF.pure .lose

lemma empiricalTransitionPMF_def (samples : T → Fin N → A × PointState T)
    (fallback : T → A → PMF (PointState T)) (s : PointState T) (a : A) :
    empiricalTransitionPMF samples fallback s a =
      match s with
      | .transient t =>
        if hpos : 0 < empiricalActionSampleCount (samples t) a then
          empiricalStateActionPMF (samples t) a hpos
        else fallback t a
      | .win => PMF.pure .win
      | .lose => PMF.pure .lose := by cases s <;> rfl

@[simp, grind =] lemma empiricalTransitionPMF_win (samples : T → Fin N → A × PointState T)
    (fallback : T → A → PMF (PointState T)) (a : A) :
    empiricalTransitionPMF samples fallback .win a = PMF.pure .win := (rfl)

@[simp, grind =] lemma empiricalTransitionPMF_lose (samples : T → Fin N → A × PointState T)
    (fallback : T → A → PMF (PointState T)) (a : A) :
    empiricalTransitionPMF samples fallback .lose a = PMF.pure .lose := (rfl)

@[grind =] lemma toReal_empiricalTransitionPMF_transient_of_pos
    (samples : T → Fin N → A × PointState T) (fallback : T → A → PMF (PointState T))
    {t : T} {a : A} (hpos : 0 < empiricalActionSampleCount (samples t) a) (s' : PointState T) :
    (empiricalTransitionPMF samples fallback (.transient t) a s').toReal =
      (empiricalTransitionPairCount (samples t) a s' : ℝ) /
        (empiricalActionSampleCount (samples t) a : ℝ) := by
  rw [empiricalTransitionPMF_def]
  simp only [hpos, ↓reduceDIte, empiricalStateActionPMF_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

/-- `empiricalTransitionPMF` satisfies `IsAbsorbingTransition`. -/
theorem isAbsorbingTransition_empiricalTransitionPMF (samples : T → Fin N → A × PointState T)
    (fallback : T → A → PMF (PointState T)) :
    IsAbsorbingTransition (empiricalTransitionPMF samples fallback) := by
  rw [isAbsorbingTransition_iff]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end EmpiricalTransition
/-- Statewise `empiricalIntentionPMF` constructed from simulated shot landings over `A_s s`
satisfies `IsPermissibleIntentionDist A_s`. -/
theorem isPermissibleIntentionDist_empiricalIntentionPMF {T A : Type*} [DecidableEq A] {N : ℕ}
    (A_s : PointState T → Finset A) (R : A → Set CourtPoint)
    (w : PointState T → Fin N → CourtPoint)
    (h_pos : ∀ s, 0 < inboundHitCount (A_s s) R (w s)) :
    IsPermissibleIntentionDist A_s
      (fun s ↦ empiricalIntentionPMF (A_s s) R (w s) (h_pos s)) := by
  rw [isPermissibleIntentionDist_iff]
  intro s a ha
  exact empiricalIntentionPMF_apply_of_notMem (A_s s) R (w s) (h_pos s) ha

end Papers.arxiv_2110_01527
