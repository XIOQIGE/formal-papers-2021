module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, Jeffrey W. Banks, William D.
   Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman,
   "High-order accurate schemes for Maxwell's equations with nonlinear active media and material
   interfaces", arXiv:2108.09519, https://arxiv.org/abs/2108.09519, DOI:
   https://doi.org/10.1016/j.jcp.2022.111051. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09519.EnergyStability
public import Papers.arxiv_2108_09519.InterfaceConditions
public import Papers.arxiv_2108_09519.TimeSteppingSchemes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Four-Level Active Medium Solutions, Non-Vacuity Witnesses, and Counterexamples

Constructs an explicit, strictly positive-energy solution of the four-level active-medium
Maxwell–MLA system on the three-dimensional unit ball $\Omega = B_1(0) \subset \mathbb{R}^3$
(`arXiv:2108.09519v1`, Sections 2, 3, and Appendix B), establishing:

1. Joint non-vacuity of `IsPairedMaxwellMLASolution` and `maxwellMLA_longTime_energy_stability`
   with strictly positive initial energy $\mathcal{E}(0) = 2\,\mathrm{vol}(B_1(0)) > 0$.
2. Joint non-vacuity of `IsMaxwellMLASolution` and
   `FourLevelActiveParams.totalPopulation_deriv_zero` for the second-order PDE–ODE system.
3. Counterexamples (`paper_eq_PtvBound_false`, `paper_eqn_Ptt2_false`, and
   `paper_eqn_add_ic_2_false`) witnessing the algebraic discrepancies in the Appendix B
   polarization-rate estimate (`tex/stability.tex`, lines 295–296), the Section 3.3.1
   fictitious-step formula (`tex/interface.tex`, lines 55–59), and the Section 3.3.2 fourth-order
   normal compatibility condition (`tex/interface.tex`, line 97).

## Main declarations

* `Papers.arxiv_2108_09519.fourLevelSampleParams`,
  `Papers.arxiv_2108_09519.pairedFourLevelSampleParams`: concrete four-level active medium
  parameters with unit physical scales ($\varepsilon_0 = \mu_0 = c = \hbar = \omega_{30} =
  \omega_{21} = \kappa_{30} = \kappa_{21} = 1$, $\gamma_{30} = \gamma_{21} = 0$).
* `Papers.arxiv_2108_09519.exampleDomain`: the open unit ball $B_1(0) \subset \mathbb{R}^3$.
* `Papers.arxiv_2108_09519.exampleWave_isPairedSolution`,
  `Papers.arxiv_2108_09519.maxwellMLA_longTime_energy_stability_nonvacuous`: genuine
  positive-energy solution of the paired-transition Maxwell–MLA system on $B_1(0)$.
* `Papers.arxiv_2108_09519.exampleWave_isMaxwellMLASolution`: genuine solution of the
  second-order Maxwell–MLA system on $B_1(0)$.
* `Papers.arxiv_2108_09519.paper_eq_PtvBound_false`: counterexample to the literal Appendix B
  polarization-rate inequality (`tex/stability.tex`, lines 295–296).
* `Papers.arxiv_2108_09519.paper_eqn_Ptt2_false`: counterexample to the literal Section 3.3.1
  fictitious-step formula (`tex/interface.tex`, lines 55–59).
* `Papers.arxiv_2108_09519.paper_eqn_add_ic_2_false`: counterexample to the literal Section 3.3.2
  fourth-order normal compatibility equation (`tex/interface.tex`, line 97).

## Source correspondence

* Section 2 (`tex/eqns.tex`, Equations (2.1a)–(2.1c), lines 59–98)
* Section 3.3 (`tex/interface.tex`, lines 55–59 and line 97)
* Appendix B (`tex/stability.tex`, Theorem 1 at lines 348–362)

## Formalization notes

* Appendix B polarization-rate estimate (`tex/stability.tex`, lines 295–296): witnessed by
  `paper_eq_PtvBound_false` on $B_1(0)$ with `pairedFourLevelSampleParams` at $t = \pi/2$, where
  $\sum_{(j,i) \in \mathcal{T}} \|\partial_t \mathbf{P}_{ji}\|_{L^2}^2 = 2\,\mathrm{vol}(B_1(0)) >
  \mathrm{vol}(B_1(0)) = (\min \delta_{ji}^{-1}) \mathcal{E}_{PN}$.
* Section 3.3.1 fictitious-step formula (`tex/interface.tex`, lines 55–59): witnessed by
  `paper_eqn_Ptt2_false` (omits the $\Delta t^{-4}$ prefactor before the sum over $m$).
* Section 3.3.2 fourth-order normal compatibility condition (`tex/interface.tex`, line 97):
  witnessed by `paper_eqn_add_ic_2_false` (spurious factor of $\varepsilon_0$ multiplying
  $c^2 \Delta \partial_t^2 \mathbf{P}$).
-/

public section

namespace Papers.arxiv_2108_09519

open MeasureTheory Set

/-- Concrete four-level active medium parameters with unit vacuum constants, unit transition
frequencies and couplings, unit relaxation times, and zero damping
($\gamma_{30} = \gamma_{21} = 0$). -/
noncomputable def fourLevelSampleParams : FourLevelActiveParams where
  eps0 := 1
  mu0 := 1
  c := 1
  hbar := 1
  omega30 := 1
  omega21 := 1
  tau10 := 1
  tau30 := 1
  tau21 := 1
  tau32 := 1
  gamma30 := 0
  gamma21 := 0
  kappa30 := 1
  kappa21 := 1
  eps0_pos := zero_lt_one
  mu0_pos := zero_lt_one
  c_pos := zero_lt_one
  c_sq_eq := by norm_num
  hbar_pos := zero_lt_one
  omega30_pos := zero_lt_one
  omega21_pos := zero_lt_one
  tau10_pos := zero_lt_one
  tau30_pos := zero_lt_one
  tau21_pos := zero_lt_one
  tau32_pos := zero_lt_one
  gamma30_nonneg := le_rfl
  gamma21_nonneg := le_rfl
  kappa30_pos := zero_lt_one
  kappa21_pos := zero_lt_one

/-- Paired-transition parameters associated with `fourLevelSampleParams`. -/
noncomputable def pairedFourLevelSampleParams : PairedMaxwellMLAParams 4 :=
  fourLevelSampleParams.toPairedParams

/-- Upper transition $(3, 0)$ in the four-level medium. -/
def pair30 : TransitionPair 4 := ⟨3, 0, by decide⟩

/-- Lower transition $(2, 1)$ in the four-level medium. -/
def pair21 : TransitionPair 4 := ⟨2, 1, by decide⟩

lemma pair30_ne_pair21 : pair30 ≠ pair21 := by
  intro h
  have hu : pair30.upper = pair21.upper := congrArg TransitionPair.upper h
  simp [pair30, pair21] at hu

lemma pairedFourLevelSampleParams_transitions :
    pairedFourLevelSampleParams.transitions = {pair30, pair21} := by
  rw [pairedFourLevelSampleParams, FourLevelActiveParams.toPairedParams_transitions]
  rfl

lemma kappaOmegaSum_sample : kappaOmegaSum pairedFourLevelSampleParams = 2 := by
  rw [kappaOmegaSum_def, pairedFourLevelSampleParams_transitions,
    Finset.sum_pair pair30_ne_pair21]
  have hk30 : pairedFourLevelSampleParams.kappa pair30 = 1 :=
    (FourLevelActiveParams.toPairedParams_kappa fourLevelSampleParams pair30).trans (by
      simp [pair30, fourLevelSampleParams])
  have hk21 : pairedFourLevelSampleParams.kappa pair21 = 1 :=
    (FourLevelActiveParams.toPairedParams_kappa fourLevelSampleParams pair21).trans (by
      simp [pair21, fourLevelSampleParams])
  have ho30 : pairedFourLevelSampleParams.omega pair30 = 1 :=
    (FourLevelActiveParams.toPairedParams_omega fourLevelSampleParams pair30).trans (by
      simp [pair30, fourLevelSampleParams])
  have ho21 : pairedFourLevelSampleParams.omega pair21 = 1 :=
    (FourLevelActiveParams.toPairedParams_omega fourLevelSampleParams pair21).trans (by
      simp [pair21, fourLevelSampleParams])
  have hh : pairedFourLevelSampleParams.hbar = 1 := rfl
  rw [hk30, hk21, ho30, ho21, hh]
  norm_num

lemma energyScaleDelta_sample_pair30 :
    energyScaleDelta pairedFourLevelSampleParams pair30 = 2 := by
  rw [energyScaleDelta_def, kappaOmegaSum_sample]
  have hk30 : pairedFourLevelSampleParams.kappa pair30 = 1 :=
    (FourLevelActiveParams.toPairedParams_kappa fourLevelSampleParams pair30).trans (by
      simp [pair30, fourLevelSampleParams])
  have ho30 : pairedFourLevelSampleParams.omega pair30 = 1 :=
    (FourLevelActiveParams.toPairedParams_omega fourLevelSampleParams pair30).trans (by
      simp [pair30, fourLevelSampleParams])
  have hh : pairedFourLevelSampleParams.hbar = 1 := rfl
  rw [hk30, ho30, hh]
  norm_num

lemma energyScaleDelta_sample_pair21 :
    energyScaleDelta pairedFourLevelSampleParams pair21 = 2 := by
  rw [energyScaleDelta_def, kappaOmegaSum_sample]
  have hk21 : pairedFourLevelSampleParams.kappa pair21 = 1 :=
    (FourLevelActiveParams.toPairedParams_kappa fourLevelSampleParams pair21).trans (by
      simp [pair21, fourLevelSampleParams])
  have ho21 : pairedFourLevelSampleParams.omega pair21 = 1 :=
    (FourLevelActiveParams.toPairedParams_omega fourLevelSampleParams pair21).trans (by
      simp [pair21, fourLevelSampleParams])
  have hh : pairedFourLevelSampleParams.hbar = 1 := rfl
  rw [hk21, ho21, hh]
  norm_num

/-- Spatial domain $\Omega = B_1(0) \subset \mathbb{R}^3$ (open unit ball). -/
noncomputable def exampleDomain : Set Euclid3 := Metric.ball (0 : Euclid3) 1

lemma measurableSet_exampleDomain : MeasurableSet exampleDomain := measurableSet_ball

lemma exampleDomain_volume_pos : 0 < (volume exampleDomain).toReal := by
  have hpos : 0 < volume exampleDomain :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hlt : volume exampleDomain < ⊤ := by
    calc
      volume exampleDomain ≤ volume (Metric.closedBall (0 : Euclid3) 1) :=
        measure_mono Metric.ball_subset_closedBall
      _ < ⊤ := (isCompact_closedBall (0 : Euclid3) 1).measure_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hlt)

/-- Unit basis vector $\mathbf{e}_1 \in \mathbb{R}^3$ along the $y$-axis. -/
noncomputable def basisE1 : Euclid3 := EuclideanSpace.single 1 1

lemma norm_basisE1 : ‖basisE1‖ = 1 := by
  simp [basisE1]

lemma inner_basisE1 : inner ℝ basisE1 basisE1 = 1 := by
  simp [basisE1]

/-- Oscillatory polarization $\mathbf{P}_{30}(\mathbf{x}, t) = (\cos t)\,\mathbf{e}_1$ and
$\mathbf{P}_{21}(\mathbf{x}, t) = (-\cos t)\,\mathbf{e}_1$ for the counter-phased four-level
mode. -/
noncomputable def examplePairedP (pair : TransitionPair 4) (_ : Euclid3) (t : ℝ) : Euclid3 :=
  if pair.upper = 3 then (Real.cos t) • basisE1 else (-Real.cos t) • basisE1

/-- First time derivative $\partial_t \mathbf{P}_{ji}$ of `examplePairedP`. -/
noncomputable def examplePairedDP (pair : TransitionPair 4) (_ : Euclid3) (t : ℝ) : Euclid3 :=
  if pair.upper = 3 then (-Real.sin t) • basisE1 else (Real.sin t) • basisE1

/-- Second time derivative $\partial_t^2 \mathbf{P}_{ji}$ of `examplePairedP`. -/
noncomputable def examplePairedDDP (pair : TransitionPair 4) (_ : Euclid3) (t : ℝ) : Euclid3 :=
  if pair.upper = 3 then (-Real.cos t) • basisE1 else (Real.cos t) • basisE1

section ExampleHelpers

private lemma domainNormSqVec_const_smul_basisE1 (a : ℝ) :
    domainNormSqVec exampleDomain (fun _ ↦ a • basisE1) =
      a ^ 2 * (volume exampleDomain).toReal := by
  rw [domainNormSqVec_def]
  have hnorm : ‖a • basisE1‖ ^ 2 = a ^ 2 := by
    rw [norm_smul, norm_basisE1, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private lemma domainInnerVec_const_smul_basisE1 (a b : ℝ) :
    domainInnerVec exampleDomain (fun _ ↦ a • basisE1) (fun _ ↦ b • basisE1) =
      (a * b) * (volume exampleDomain).toReal := by
  rw [domainInnerVec_def]
  have hinner : inner ℝ (a • basisE1) (b • basisE1) = a * b := by
    rw [inner_smul_left, inner_smul_right, inner_basisE1]
    simp
  rw [hinner, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  rfl

private lemma domainNormSqVec_zero :
    domainNormSqVec exampleDomain (fun _ ↦ (0 : Euclid3)) = 0 := by
  rw [domainNormSqVec_def]
  simp

private lemma domainNormSqScalar_zero :
    domainNormSqScalar exampleDomain (fun _ ↦ (0 : ℝ)) = 0 := by
  rw [domainNormSqScalar_def]
  simp

private lemma domainInnerVec_zero_left (g : Euclid3 → Euclid3) :
    domainInnerVec exampleDomain (fun _ ↦ (0 : Euclid3)) g = 0 := by
  rw [domainInnerVec_def]
  simp

private lemma domainInnerScalar_zero_left (g : Euclid3 → ℝ) :
    domainInnerScalar exampleDomain (fun _ ↦ (0 : ℝ)) g = 0 := by
  rw [domainInnerScalar_def]
  simp

private lemma hasDerivAt_domainNormSqVec_smul {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ domainNormSqVec exampleDomain (fun _ ↦ f s • basisE1))
      (2 * domainInnerVec exampleDomain (fun _ ↦ f t • basisE1) (fun _ ↦ f' • basisE1)) t := by
  have heq : (fun s ↦ domainNormSqVec exampleDomain (fun _ ↦ f s • basisE1)) =
      fun s ↦ (f s) ^ 2 * (volume exampleDomain).toReal := by
    ext s
    exact domainNormSqVec_const_smul_basisE1 (f s)
  rw [heq, domainInnerVec_const_smul_basisE1]
  have hd : HasDerivAt (fun s ↦ (f s) ^ 2 * (volume exampleDomain).toReal)
      (2 * f t ^ (2 - 1) * f' * (volume exampleDomain).toReal) t :=
    (hf.pow 2).mul_const _
  convert hd using 1
  ring

private lemma exampleDomain_measure_lt_top : volume exampleDomain < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (isCompact_closedBall (0 : Euclid3) 1).measure_lt_top

private lemma exampleDomain_isFiniteMeasure : IsFiniteMeasure (volume.restrict exampleDomain) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact exampleDomain_measure_lt_top⟩

private lemma curlReal_zero (x : Euclid3) :
    curlReal (fun _ : Euclid3 ↦ (0 : Euclid3)) x = 0 :=
  curlReal_const 0 x

end ExampleHelpers

/-- The counter-phased polarization mode `examplePairedP` with $\mathbf{E} = 0$, $\mathbf{H} = 0$,
$N_\ell = 0$, and $BT.s(t) = 0$ is a global classical $L^2(\Omega)$ solution of the paired
four-level Maxwell–MLA system on $\Omega = B_1(0)$ (`tex/stability.tex`,
`\eqref{eqn:paired-system}`). -/
theorem exampleWave_isPairedSolution :
    IsPairedMaxwellMLASolution pairedFourLevelSampleParams exampleDomain
      (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      examplePairedP examplePairedDP examplePairedDDP
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ ↦ 0) where
  measurableSet_Ω := measurableSet_exampleDomain
  eq_E := fun x _ t _ ↦ by
    rw [pairedFourLevelSampleParams_transitions, Finset.sum_pair pair30_ne_pair21, curlReal_zero]
    simp [examplePairedDP, pair30, pair21]
  eq_H := fun x _ t _ ↦ by
    simp
  eq_P := fun pair hpair x _ t _ ↦ by
    simp only [pairedFourLevelSampleParams_transitions, Finset.mem_insert,
      Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · have hg : pairedFourLevelSampleParams.gamma pair30 = 0 := rfl
      have ho : pairedFourLevelSampleParams.omega pair30 = 1 := rfl
      rw [hg, ho]
      simp [examplePairedP, examplePairedDP, examplePairedDDP, pair30]
    · have hg : pairedFourLevelSampleParams.gamma pair21 = 0 := rfl
      have ho : pairedFourLevelSampleParams.omega pair21 = 1 := rfl
      rw [hg, ho]
      simp [examplePairedP, examplePairedDP, examplePairedDDP, pair21]
  eq_N := fun ℓ x _ t _ ↦ by
    simp
  poynting_flux_eq := fun t _ ↦ by
    rw [domainInnerVec_zero_left]
    ring
  boundaryFlux_nonpos := fun _ _ ↦ le_rfl
  memLp_E := fun _ _ ↦ MeasureTheory.MemLp.zero
  memLp_H := fun _ _ ↦ MeasureTheory.MemLp.zero
  memLp_dP := fun _ _ _ _ ↦ by
    have : IsFiniteMeasure (volume.restrict exampleDomain) := exampleDomain_isFiniteMeasure
    dsimp only [examplePairedDP]
    exact MeasureTheory.memLp_const _
  memLp_N := fun _ _ _ ↦ MeasureTheory.MemLp.zero
  integrable_E_curlH := fun _ _ ↦ by simp [IntegrableOn]
  integrable_E_dP := fun _ _ _ _ ↦ by simp [IntegrableOn]
  integrable_dP_ddP := fun _ _ _ _ ↦ by
    have : IsFiniteMeasure (volume.restrict exampleDomain) := exampleDomain_isFiniteMeasure
    dsimp only [examplePairedDP, examplePairedDDP]
    exact MeasureTheory.integrable_const _
  integrable_P_dP := fun _ _ _ _ ↦ by
    have : IsFiniteMeasure (volume.restrict exampleDomain) := exampleDomain_isFiniteMeasure
    dsimp only [examplePairedP, examplePairedDP]
    exact MeasureTheory.integrable_const _
  integrable_N_mul := fun _ _ _ _ ↦ by simp [IntegrableOn]
  integrable_N_E_dP := fun _ _ _ _ _ ↦ by simp [IntegrableOn]
  hasDerivAt_normSq_E := fun t _ ↦ by
    simp only [domainNormSqVec_zero, domainInnerVec_zero_left, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  hasDerivAt_normSq_H := fun t _ ↦ by
    simp only [domainNormSqVec_zero, domainInnerVec_zero_left, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  hasDerivAt_normSq_P := fun pair hpair t _ ↦ by
    simp only [pairedFourLevelSampleParams_transitions, Finset.mem_insert,
      Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · simpa [examplePairedP, examplePairedDP, pair30] using
        hasDerivAt_domainNormSqVec_smul (Real.hasDerivAt_cos t)
    · simpa [examplePairedP, examplePairedDP, pair21] using
        hasDerivAt_domainNormSqVec_smul (Real.hasDerivAt_cos t).neg
  hasDerivAt_normSq_dP := fun pair hpair t _ ↦ by
    simp only [pairedFourLevelSampleParams_transitions, Finset.mem_insert,
      Finset.mem_singleton] at hpair
    rcases hpair with rfl | rfl
    · simpa [examplePairedDP, examplePairedDDP, pair30] using
        hasDerivAt_domainNormSqVec_smul (Real.hasDerivAt_sin t).neg
    · simpa [examplePairedDP, examplePairedDDP, pair21] using
        hasDerivAt_domainNormSqVec_smul (Real.hasDerivAt_sin t)
  hasDerivAt_normSq_N := fun _ t _ ↦ by
    simp only [domainNormSqScalar_zero, domainInnerScalar_zero_left, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)

/-- Exact closed-form evaluation $\mathcal{E}_{PN}(t) = 2\,\mathrm{vol}(B_1(0)) > 0$ at all
times $t \in \mathbb{R}$. -/
lemma exampleWave_pnEnergy_eq (t : ℝ) :
    pnEnergy pairedFourLevelSampleParams exampleDomain examplePairedP examplePairedDP
      (fun _ _ _ ↦ 0) t = 2 * (volume exampleDomain).toReal := by
  rw [pnEnergy_def, pairedFourLevelSampleParams_transitions, Finset.sum_pair pair30_ne_pair21,
    energyScaleDelta_sample_pair30, energyScaleDelta_sample_pair21]
  have h1 : domainNormSqVec exampleDomain (fun x ↦ examplePairedDP pair30 x t) =
      (-Real.sin t) ^ 2 * (volume exampleDomain).toReal :=
    domainNormSqVec_const_smul_basisE1 (-Real.sin t)
  have h2 : domainNormSqVec exampleDomain (fun x ↦ examplePairedP pair30 x t) =
      (Real.cos t) ^ 2 * (volume exampleDomain).toReal :=
    domainNormSqVec_const_smul_basisE1 (Real.cos t)
  have h3 : domainNormSqVec exampleDomain (fun x ↦ examplePairedDP pair21 x t) =
      (Real.sin t) ^ 2 * (volume exampleDomain).toReal :=
    domainNormSqVec_const_smul_basisE1 (Real.sin t)
  have h4 : domainNormSqVec exampleDomain (fun x ↦ examplePairedP pair21 x t) =
      (-Real.cos t) ^ 2 * (volume exampleDomain).toReal :=
    domainNormSqVec_const_smul_basisE1 (-Real.cos t)
  have ho30 : pairedFourLevelSampleParams.omega pair30 = 1 := rfl
  have ho21 : pairedFourLevelSampleParams.omega pair21 = 1 := rfl
  rw [ho30, ho21, h1, h2, h3, h4]
  simp only [domainNormSqScalar_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  calc
    2 * ((1 / 2) * ((-Real.sin t) ^ 2 * (volume exampleDomain).toReal) +
          1 ^ 2 / 2 * ((Real.cos t) ^ 2 * (volume exampleDomain).toReal)) +
        2 * ((1 / 2) * ((Real.sin t) ^ 2 * (volume exampleDomain).toReal) +
          1 ^ 2 / 2 * ((-Real.cos t) ^ 2 * (volume exampleDomain).toReal))
      = 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) * (volume exampleDomain).toReal := by ring
    _ = 2 * (volume exampleDomain).toReal := by rw [htrig]; ring

/-- Joint non-vacuity witness for `maxwellMLA_longTime_energy_stability`: the theorem applies to a
genuine positive-energy solution on $B_1(0)$ ($\mathcal{E}(0) = 2\,\mathrm{vol}(B_1(0)) > 0$) and
yields exponential growth constants $K_1, K_2 > 0$. -/
theorem maxwellMLA_longTime_energy_stability_nonvacuous :
    0 < totalEnergy pairedFourLevelSampleParams exampleDomain
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) examplePairedP examplePairedDP (fun _ _ _ ↦ 0) 0 ∧
    ∃ K1 > 0, ∃ K2 > 0, ∀ t ≥ (0 : ℝ),
      totalEnergy pairedFourLevelSampleParams exampleDomain
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) examplePairedP examplePairedDP (fun _ _ _ ↦ 0) t ≤
        K1 * Real.exp (K2 * t) := by
  refine ⟨?_, maxwellMLA_longTime_energy_stability exampleWave_isPairedSolution⟩
  rw [totalEnergy_def, emEnergy_def, domainNormSqVec_zero, exampleWave_pnEnergy_eq]
  have hv := exampleDomain_volume_pos
  linarith

/-- **Counterexample to `\eqref{eq:PtvBound}`** (`tex/stability.tex`, lines 295–296):
The paper writes $\|\partial_t \mathbf{P}\|^2 = \sum_{(j,i) \in \mathcal{T}}
\|\partial_t \mathbf{P}_{ji}\|^2 \le (\min_{(j,i) \in \mathcal{T}} \delta_{ji}^{-1})
\mathcal{E}_{PN}$. For the four-level active medium `pairedFourLevelSampleParams` on
$\Omega = B_1(0)$ with `exampleWave_isPairedSolution` at $t = \pi/2$, every transition weight
satisfies $\delta_{ji} = 2$ (so $\min \delta_{ji}^{-1} = 1/2$) and $\mathcal{E}_{PN}(\pi/2) =
2\,\mathrm{vol}(B_1(0))$, whereas $\sum_{(j,i) \in \mathcal{T}}
\|\partial_t \mathbf{P}_{ji}(\pi/2)\|_{L^2(\Omega)}^2 = 2\,\mathrm{vol}(B_1(0)) >
\mathrm{vol}(B_1(0)) = (\min \delta_{ji}^{-1})\,\mathcal{E}_{PN}(\pi/2)$. -/
theorem paper_eq_PtvBound_false :
    ¬ (∀ (p : PairedMaxwellMLAParams 4) (Ω : Set Euclid3)
        (E dE H dH : Euclid3 → ℝ → Euclid3)
        (P dP ddP : TransitionPair 4 → Euclid3 → ℝ → Euclid3)
        (N dN : Fin 4 → Euclid3 → ℝ → ℝ)
        (boundaryFlux : ℝ → ℝ),
        IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux →
        ∀ t ≥ (0 : ℝ),
          (∑ pair ∈ p.transitions, domainNormSqVec Ω (fun x ↦ dP pair x t)) ≤
            (p.transitions.inf' p.transitions_nonempty fun pair ↦ (energyScaleDelta p pair)⁻¹) *
              pnEnergy p Ω P dP N t) := by
  intro hclaim
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hinst := hclaim pairedFourLevelSampleParams exampleDomain
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    examplePairedP examplePairedDP examplePairedDDP
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0)
    exampleWave_isPairedSolution (Real.pi / 2) hpi2
  have hlhs : (∑ pair ∈ pairedFourLevelSampleParams.transitions,
      domainNormSqVec exampleDomain (fun x ↦ examplePairedDP pair x (Real.pi / 2))) =
      2 * (volume exampleDomain).toReal := by
    rw [pairedFourLevelSampleParams_transitions, Finset.sum_pair pair30_ne_pair21]
    have h1 : domainNormSqVec exampleDomain (fun x ↦ examplePairedDP pair30 x (Real.pi / 2)) =
        (-Real.sin (Real.pi / 2)) ^ 2 * (volume exampleDomain).toReal :=
      domainNormSqVec_const_smul_basisE1 (-Real.sin (Real.pi / 2))
    have h2 : domainNormSqVec exampleDomain (fun x ↦ examplePairedDP pair21 x (Real.pi / 2)) =
        (Real.sin (Real.pi / 2)) ^ 2 * (volume exampleDomain).toReal :=
      domainNormSqVec_const_smul_basisE1 (Real.sin (Real.pi / 2))
    rw [h1, h2, Real.sin_pi_div_two]
    ring
  have hmin : (pairedFourLevelSampleParams.transitions.inf'
      pairedFourLevelSampleParams.transitions_nonempty
      fun pair ↦ (energyScaleDelta pairedFourLevelSampleParams pair)⁻¹) = 1 / 2 := by
    simp only [pairedFourLevelSampleParams_transitions]
    rw [Finset.inf'_insert (H := Finset.singleton_nonempty pair21), Finset.inf'_singleton,
      energyScaleDelta_sample_pair30, energyScaleDelta_sample_pair21]
    norm_num
  rw [hlhs, hmin, exampleWave_pnEnergy_eq] at hinst
  have hv := exampleDomain_volume_pos
  linarith

/-- Non-vacuity witness for the second-order four-level Maxwell–MLA system (`IsMaxwellMLASolution`
and `FourLevelActiveParams.totalPopulation_deriv_zero`) on $\Omega = B_1(0) \times \mathbb{R}$. -/
theorem exampleWave_isMaxwellMLASolution :
    IsMaxwellMLASolution fourLevelSampleParams.toMaxwellMLAParams exampleDomain univ
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun m _ t ↦ if m = 0 then (Real.cos t) • basisE1 else (-Real.cos t) • basisE1)
      (fun m _ t ↦ if m = 0 then (-Real.sin t) • basisE1 else (Real.sin t) • basisE1)
      (fun m _ t ↦ if m = 0 then (-Real.cos t) • basisE1 else (Real.cos t) • basisE1)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) where
  hasDerivAt_E := fun _ _ t _ ↦ hasDerivAt_const t (0 : Euclid3)
  hasDerivAt_dE := fun _ _ t _ ↦ hasDerivAt_const t (0 : Euclid3)
  hasDerivAt_P := fun m _ _ t _ ↦ by
    fin_cases m
    · simpa using (Real.hasDerivAt_cos t).smul_const basisE1
    · simpa using (Real.hasDerivAt_cos t).neg.smul_const basisE1
  hasDerivAt_dP := fun m _ _ t _ ↦ by
    fin_cases m
    · simpa using (Real.hasDerivAt_sin t).neg.smul_const basisE1
    · simpa using (Real.hasDerivAt_sin t).smul_const basisE1
  hasDerivAt_N := fun _ _ _ t _ ↦ hasDerivAt_const t (0 : ℝ)
  maxwell_eq := fun _ _ _ _ ↦ by
    simp [Fin.sum_univ_two]
  polarization_eq := fun m _ _ _ _ ↦ by
    fin_cases m <;> simp [fourLevelSampleParams]
  population_eq := fun _ _ _ _ _ ↦ by
    simp

/-- **Counterexample to `\eqref{eqn:Ptt2}`** (`tex/interface.tex`, lines 55–59):
the displayed fictitious-step `EP-decoupling` identity omits the $\Delta t^{-4}$ prefactor before
the sum over $m = 1, \dots, \mathcal{N}_p$. For `fourLevelSampleParams.toMaxwellMLAParams`
($b_{1,0} = 0$, $b_{0,0} = 1$), $\Delta t = 2$, $\mathbf{E}^n = 0$, $N_\ell^n = 0$,
$\mathbf{P}^n_0 = \mathbf{P}^{n-1}_0 = \mathbf{e}_1$, and $\mathbf{P}^n_1 = \mathbf{P}^{n-1}_1 = 0$,
the true second difference $D_{+t}D_{-t}\mathbf{P}^n$ evaluates to $-\mathbf{e}_1$, whereas the
literal `\eqref{eqn:Ptt2}` formula evaluates to $-\frac{49}{4}\mathbf{e}_1 \ne -\mathbf{e}_1$. -/
theorem paper_eqn_Ptt2_false :
    ¬ (∀ (Np Nn : ℕ) (p : MaxwellMLAParams Np Nn) (dt : ℝ), dt ≠ 0 →
        (∀ m : Fin Np, 1 + p.b1 m * (dt / 2) ≠ 0) →
        ∀ (En : Euclid3) (Pnm1 Pn : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ),
          (dt ^ 2)⁻¹ • ∑ m : Fin Np,
            (explicitPUpdate2 p dt En Pnm1 Pn NnVec m - (2 : ℝ) • Pn m + Pnm1 m) =
          (∑ m : Fin Np, ((dt ^ 2)⁻¹ + p.b1 m * (2 * dt)⁻¹)⁻¹ •
            ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
              (dt ^ 2 * p.b0 m) • Pn m + (dt ^ 2 * ∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En)) -
            (2 * (dt ^ 2)⁻¹) • (∑ m : Fin Np, Pn m) +
            (dt ^ 2)⁻¹ • (∑ m : Fin Np, Pnm1 m)) := by
  intro hclaim
  have hinst := hclaim 2 4 fourLevelSampleParams.toMaxwellMLAParams 2 (by norm_num)
    (fun m ↦ by
      fin_cases m <;> simp [FourLevelActiveParams.toMaxwellMLAParams_b1, fourLevelSampleParams])
    0 (fun m ↦ if m = 0 then basisE1 else 0) (fun m ↦ if m = 0 then basisE1 else 0)
    (fun _ ↦ 0)
  have hcoord := congr_arg (fun v : Euclid3 ↦ v 1) hinst
  have hb1 : basisE1 1 = 1 := by simp [basisE1]
  simp_rw [explicitPUpdate2_def, Fin.sum_univ_two, FourLevelActiveParams.toMaxwellMLAParams_b1,
    FourLevelActiveParams.toMaxwellMLAParams_b0] at hcoord
  simp [fourLevelSampleParams, hb1] at hcoord
  norm_num at hcoord

/-- **Counterexample to `\eqref{eqn:add-ic-2}`** (`tex/interface.tex`, line 97):
differentiating the primary normal displacement jump
$[\mathbf{n} \cdot (\varepsilon_0 \partial_t^4 \mathbf{E} + \partial_t^4 \mathbf{P})]_I = 0$
together with the fourth-order wave relation
$\partial_t^4 \mathbf{E} = c^4 \Delta^2 \mathbf{E} - c^2 \varepsilon_0^{-1}
\Delta \partial_t^2 \mathbf{P} - \varepsilon_0^{-1} \partial_t^4 \mathbf{P}$
yields $[\mathbf{n} \cdot (\varepsilon_0 c^4 \Delta^2 \mathbf{E} - c^2 \Delta
\partial_t^2 \mathbf{P})]_I = 0$, whereas the displayed formula `\eqref{eqn:add-ic-2}` writes
$[\mathbf{n} \cdot \varepsilon_0(c^4 \Delta^2 \mathbf{E} - c^2 \Delta \partial_t^2 \mathbf{P})]_I
= 0$. For an interface between media with $\varepsilon_L = 2, \varepsilon_R = 1, c_L = c_R = 1$,
$\Delta \partial_t^2 \mathbf{P}_L = \Delta \partial_t^2 \mathbf{P}_R = \mathbf{e}_1$, and
$\Delta^2 \mathbf{E}_L = \Delta^2 \mathbf{E}_R = 0$, the exact compatibility condition holds
(jump $= 0$), whereas literal `\eqref{eqn:add-ic-2}` evaluates to $-1 \ne 0$. -/
theorem paper_eqn_add_ic_2_false :
    ¬ (∀ (n : Euclid3) (epsL epsR cL cR : ℝ), epsL ≠ 0 → epsR ≠ 0 →
        ∀ (dttttEL dttttER lap2EL lap2ER lapDttPL lapDttPR dttttPL dttttPR :
            Euclid3),
          dttttEL = cL ^ 4 • lap2EL - (cL ^ 2 * epsL⁻¹) • lapDttPL - epsL⁻¹ • dttttPL →
          dttttER = cR ^ 4 • lap2ER - (cR ^ 2 * epsR⁻¹) • lapDttPR - epsR⁻¹ • dttttPR →
          interfaceJump
            (inner ℝ n (epsL • dttttEL + dttttPL))
            (inner ℝ n (epsR • dttttER + dttttPR)) = 0 →
          interfaceJump
            (inner ℝ n (epsL • (cL ^ 4 • lap2EL - cL ^ 2 • lapDttPL)))
            (inner ℝ n (epsR • (cR ^ 4 • lap2ER - cR ^ 2 • lapDttPR))) = 0) := by
  intro hclaim
  have hinst := hclaim basisE1 2 1 1 1 (by norm_num) (by norm_num)
    ((-(2 : ℝ)⁻¹) • basisE1) (-basisE1) 0 0 basisE1 basisE1 0 0
    (by simp)
    (by simp)
    (by
      rw [interfaceJump_def, add_zero, add_zero, smul_smul, one_smul]
      have h2 : (2 : ℝ) * -(2 : ℝ)⁻¹ = -1 := by norm_num
      rw [h2, neg_one_smul, sub_self])
  rw [interfaceJump_def] at hinst
  simp only [one_pow, one_smul, zero_sub, smul_neg, inner_neg_right, inner_smul_right,
    inner_basisE1] at hinst
  norm_num at hinst

end Papers.arxiv_2108_09519
