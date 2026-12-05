module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2104_01141.TransportModel

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-!
# Benchmark Problems, Double-$S_N$ Quadrature, and Iterative Convergence Analysis

Formalization of Section 4 (and the atomic-mix limit scaling of Section 5) of Dmitriy Y.
Anistratov, *Multilevel Iteration Method for Binary Stochastic Transport Problems*,
arXiv:2104.01141, under standard Lean axioms. Rather than encoding empirical spectral-radius
tables as axioms or lookup tables, this module formalizes the mathematical test suite, uniform
spatial mesh, symmetric half-range double-$S_N$ Gauss–Legendre angular quadrature and its discrete
moment/closure theory, and the functional calculus of the $L^\infty$ convergence rate and stopping
criterion.

## Main declarations

* `Papers.arxiv_2104_01141.BenchmarkGroup`, `ScatteringCase`, `benchmarkMedium`,
  `benchmarkSource`, `benchmarkBC`: the twelve Adams–Larsen–Pomraning binary stochastic
  benchmark problems ($A_1$–$A_3$, $B_1$–$B_3$, $C_1$–$C_3$, $D_1$–$D_3$) on $[0, 100]$ with
  vacuum boundary conditions and unit distributed sources.
* `Papers.arxiv_2104_01141.opticalChordThickness`, `scatteringRatio`, and exact rational
  verification theorems for $\lambda_\ell \sigma_{t,\ell}$, Markov probabilities $p_\ell$,
  scattering ratios, absorption cross sections, and ensemble-averaged total cross sections.
* `Papers.arxiv_2104_01141.BinaryStochasticMedium.scaleChords`,
  `tendsto_scaleChords_opticalChordThickness`: atomic-mix chord-length scaling
  $\lambda_\ell \mapsto \varepsilon \lambda_\ell$ ($\varepsilon \to 0^+$), preserving Markov
  probabilities and ensemble averages while driving optical chord thicknesses to $0$.
* `Papers.arxiv_2104_01141.uniformCellWidth`, `uniformCellLeft`, `uniformCellRight`,
  `uniformCellMidpoint`, `iUnion_uniformCell_eq_Icc`, `benchmarkMeshCells`: uniform spatial cell
  partition of $[0, X]$ and specialization to $100$ unit cells on $[0, 100]$.
* `Papers.arxiv_2104_01141.halfQuadPos`, `halfQuadNeg`, `doubleQuadEval`, `doubleNodes`,
  `doubleWeights`, `doubleS4HalfRule`, `doubleS2HalfRule`: symmetric double-range angular
  quadrature lifting unit-interval rules on $[0, 1]$ to $[-1, 0] \cup [0, 1]$, discrete splitting
  identities (`discreteAbsFirstMoment_eq_sub_partialCurrents`), piecewise polynomial exactness on
  $|\mu|$-weighted moments (`discreteAbsFirstMoment_eq_absFirstMoment_of_piecewise_poly`),
  separation from full-range Gauss–Legendre (`fullRangeGL2_abs_moment_ne`), discrete
  linear-fractional closure factors (`discreteFactorCPlus`, `discreteFactorCNeg`,
  `discreteFactorEPlus`, `discreteFactorENeg`), and explicit closed-form nodes and weights for
  the 4-point-per-half-range double-$S_4$ Gauss–Legendre rule.
* `Papers.arxiv_2104_01141.slabSupNorm`, `iterIncrement`, `empiricalConvRate`,
  `meetsStoppingCriterion`: guarded uniform norm on $[0, X]$, iteration increments, empirical
  convergence rate $\rho^{(s)}$, stopping criterion, Banach-space uniform convergence with explicit
  a posteriori error bound (`uniform_converge_of_contraction`), finite-step termination
  (`meetsStoppingCriterion_eventually`), and the ensemble-to-material increment bound
  (`slabSupNorm_ensembleAvg_iterIncrement_le`).

## Source correspondence

* Section 4 (Table 1; column 9 header prints `$q_1$` in place of `$q_2$` while all
  rows specify unit material sources `1`): `BenchmarkGroup`, `ScatteringCase`, `benchmarkMedium`,
  `benchmarkSource`, `benchmarkBC`, `opticalChordThickness`, `scatteringRatio`,
  `benchmarkMedium_opticalChordThickness`, `benchmarkMedium_prob`,
  `benchmarkMedium_scatteringRatio`, `benchmarkMedium_ensembleAvg_sigmaT`.
* Section 3 & Section 4 (spatial mesh & double-$S_4$ Gauss–Legendre):
  `uniformCellWidth`, `uniformCellLeft`, `uniformCellRight`, `benchmarkMeshCells`,
  `halfQuadPos`, `halfQuadNeg`, `doubleQuadEval`, `doubleNodes`, `doubleWeights`,
  `doubleS4HalfRule`, `doubleS2HalfRule`, `discreteAbsFirstMoment_eq_sub_partialCurrents`,
  `discreteAbsFirstMoment_eq_absFirstMoment_of_piecewise_poly`, `discreteFactorCPlus`,
  `discreteFactorCNeg`, `discreteFactorEPlus`, `discreteFactorENeg`.
* Section 3 & Section 4 (Algorithm 1 while-guard, Eq. (28) convergence rate, increment curves):
  `slabSupNorm`, `iterIncrement`, `empiricalConvRate`, `meetsStoppingCriterion`,
  `uniform_converge_of_contraction`, `uniform_converge_of_empiricalConvRate`,
  `meetsStoppingCriterion_eventually`, `slabSupNorm_ensembleAvg_iterIncrement_le`.
* Section 5 (atomic-mix limit $\lambda_\ell \sigma_{t,\ell} \to 0$):
  `BinaryStochasticMedium.scaleChords`, `scaleChords_prob`, `scaleChords_ensembleAvg`,
  `tendsto_scaleChords_opticalChordThickness`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology Polynomial BoundedContinuousFunction

/-! ### Adams–Larsen–Pomraning Benchmark Suite (Table 1) -/

/-- Optical-thickness test groups $A$, $B$, $C$, and $D$ of the Adams–Larsen–Pomraning binary
stochastic transport benchmark suite. -/
inductive BenchmarkGroup : Type
  | groupA | groupB | groupC | groupD
  deriving DecidableEq, Repr

namespace BenchmarkGroup
/-- Enumeration of all four benchmark optical-thickness groups. -/
instance : Fintype BenchmarkGroup where
  elems := {.groupA, .groupB, .groupC, .groupD}
  complete x := by cases x <;> simp

lemma univ_eq :
    (Finset.univ : Finset BenchmarkGroup) = {.groupA, .groupB, .groupC, .groupD} := rfl
end BenchmarkGroup

/-- Scattering-ratio variants $1$, $2$, and $3$ within each benchmark group:
$(c_1, c_2) = (0, 1)$, $(1, 0)$, and $(9/10, 9/10)$. -/
inductive ScatteringCase : Type
  | case1 | case2 | case3
  deriving DecidableEq, Repr

namespace ScatteringCase
/-- Enumeration of all three benchmark scattering-ratio cases. -/
instance : Fintype ScatteringCase where
  elems := {.case1, .case2, .case3}
  complete x := by cases x <;> simp

lemma univ_eq : (Finset.univ : Finset ScatteringCase) = {.case1, .case2, .case3} := rfl
end ScatteringCase

/-- Benchmark slab width $X = 100$. -/
def benchmarkSlabWidth : ℝ := 100
lemma benchmarkSlabWidth_def : benchmarkSlabWidth = 100 := rfl
lemma benchmarkSlabWidth_pos : 0 < benchmarkSlabWidth := by norm_num [benchmarkSlabWidth_def]

/-- Material total cross section $\sigma_{t,\ell}$ for benchmark group `g`. -/
noncomputable def benchmarkTotalCS : BenchmarkGroup → BinaryMaterial → ℝ
  | .groupA, .mat1 => 10 / 99 | .groupA, .mat2 => 100 / 11
  | .groupB, .mat1 => 10 / 99 | .groupB, .mat2 => 100 / 11
  | .groupC, .mat1 => 2 / 101 | .groupC, .mat2 => 200 / 101
  | .groupD, .mat1 => 1 / 99 | .groupD, .mat2 => 10 / 11

/-- Material mean chord length $\lambda_\ell$ for benchmark group `g`. -/
noncomputable def benchmarkChordLength : BenchmarkGroup → BinaryMaterial → ℝ
  | .groupA, .mat1 => 99 / 100 | .groupA, .mat2 => 11 / 100
  | .groupB, .mat1 => 99 / 10 | .groupB, .mat2 => 11 / 10
  | .groupC, .mat1 => 101 / 20 | .groupC, .mat2 => 101 / 20
  | .groupD, .mat1 => 99 / 100 | .groupD, .mat2 => 11 / 10

/-- Prescribed scattering ratio $c_\ell = \sigma_{s,\ell} / \sigma_{t,\ell}$ for case `s`. -/
noncomputable def scatteringRatioVal : ScatteringCase → BinaryMaterial → ℝ
  | .case1, .mat1 => 0 | .case1, .mat2 => 1
  | .case2, .mat1 => 1 | .case2, .mat2 => 0
  | .case3, .mat1 => 9 / 10 | .case3, .mat2 => 9 / 10

lemma benchmarkTotalCS_pos (g : BenchmarkGroup) (ℓ : BinaryMaterial) :
    0 < benchmarkTotalCS g ℓ := by cases g <;> cases ℓ <;> norm_num [benchmarkTotalCS]
lemma benchmarkChordLength_pos (g : BenchmarkGroup) (ℓ : BinaryMaterial) :
    0 < benchmarkChordLength g ℓ := by cases g <;> cases ℓ <;> norm_num [benchmarkChordLength]
lemma scatteringRatioVal_nonneg (s : ScatteringCase) (ℓ : BinaryMaterial) :
    0 ≤ scatteringRatioVal s ℓ := by cases s <;> cases ℓ <;> norm_num [scatteringRatioVal]
lemma scatteringRatioVal_le_one (s : ScatteringCase) (ℓ : BinaryMaterial) :
    scatteringRatioVal s ℓ ≤ 1 := by cases s <;> cases ℓ <;> norm_num [scatteringRatioVal]

/-- Binary stochastic medium for benchmark test `(g, s)` on slab $[0, 100]$. -/
noncomputable def benchmarkMedium (g : BenchmarkGroup) (s : ScatteringCase) :
    BinaryStochasticMedium where
  slabWidth := benchmarkSlabWidth
  slabWidth_pos := benchmarkSlabWidth_pos
  chordLength := benchmarkChordLength g
  chordLength_pos := benchmarkChordLength_pos g
  sigmaT := benchmarkTotalCS g
  sigmaT_nonneg ℓ := (benchmarkTotalCS_pos g ℓ).le
  sigmaS ℓ := scatteringRatioVal s ℓ * benchmarkTotalCS g ℓ
  sigmaS_nonneg ℓ := mul_nonneg (scatteringRatioVal_nonneg s ℓ) (benchmarkTotalCS_pos g ℓ).le
  sigmaS_le_sigmaT ℓ :=
    mul_le_of_le_one_left (benchmarkTotalCS_pos g ℓ).le (scatteringRatioVal_le_one s ℓ)

@[simp] lemma benchmarkMedium_slabWidth (g : BenchmarkGroup) (s : ScatteringCase) :
    (benchmarkMedium g s).slabWidth = 100 := rfl
@[simp] lemma benchmarkMedium_chordLength (g : BenchmarkGroup) (s : ScatteringCase)
    (ℓ : BinaryMaterial) : (benchmarkMedium g s).chordLength ℓ = benchmarkChordLength g ℓ := rfl
@[simp] lemma benchmarkMedium_sigmaT (g : BenchmarkGroup) (s : ScatteringCase)
    (ℓ : BinaryMaterial) : (benchmarkMedium g s).sigmaT ℓ = benchmarkTotalCS g ℓ := rfl
@[simp] lemma benchmarkMedium_sigmaS (g : BenchmarkGroup) (s : ScatteringCase)
    (ℓ : BinaryMaterial) :
    (benchmarkMedium g s).sigmaS ℓ = scatteringRatioVal s ℓ * benchmarkTotalCS g ℓ := rfl

/-- Unit isotropic distributed source $q_\ell(x) = 1$ for all benchmark tests. -/
def benchmarkSource : BinaryMaterial → ℝ → ℝ := fun _ _ ↦ 1
lemma benchmarkSource_def : benchmarkSource = fun _ _ ↦ (1 : ℝ) := rfl
@[simp] lemma benchmarkSource_apply (ℓ : BinaryMaterial) (x : ℝ) : benchmarkSource ℓ x = 1 := rfl

/-- Vacuum incoming boundary conditions for all benchmark tests. -/
def benchmarkBC : SlabBoundaryCond := SlabBoundaryCond.vacuum
lemma benchmarkBC_def : benchmarkBC = SlabBoundaryCond.vacuum := rfl
@[simp] lemma benchmarkBC_psiInPos (ℓ : BinaryMaterial) (μ : ℝ) :
    benchmarkBC.psiInPos ℓ μ = 0 := SlabBoundaryCond.vacuum_psiInPos ℓ μ
@[simp] lemma benchmarkBC_psiInNeg (ℓ : BinaryMaterial) (μ : ℝ) :
    benchmarkBC.psiInNeg ℓ μ = 0 := SlabBoundaryCond.vacuum_psiInNeg ℓ μ

/-- Optical mean chord thickness $\tau_\ell = \lambda_\ell \sigma_{t,\ell}$ of material $\ell$. -/
def opticalChordThickness (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) : ℝ :=
  M.chordLength ℓ * M.sigmaT ℓ
lemma opticalChordThickness_def (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    opticalChordThickness M ℓ = M.chordLength ℓ * M.sigmaT ℓ := rfl
lemma opticalChordThickness_nonneg (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    0 ≤ opticalChordThickness M ℓ := mul_nonneg (M.chordLength_pos ℓ).le (M.sigmaT_nonneg ℓ)

/-- Scattering ratio $c_\ell = \sigma_{s,\ell} / \sigma_{t,\ell}$ of material $\ell$. -/
noncomputable def scatteringRatio (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) : ℝ :=
  M.sigmaS ℓ / M.sigmaT ℓ
lemma scatteringRatio_def (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    scatteringRatio M ℓ = M.sigmaS ℓ / M.sigmaT ℓ := rfl
lemma scatteringRatio_nonneg (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    0 ≤ scatteringRatio M ℓ := div_nonneg (M.sigmaS_nonneg ℓ) (M.sigmaT_nonneg ℓ)
lemma scatteringRatio_le_one (M : BinaryStochasticMedium) (ℓ : BinaryMaterial) :
    scatteringRatio M ℓ ≤ 1 := by
  rw [scatteringRatio_def]
  rcases eq_or_lt_of_le (M.sigmaT_nonneg ℓ) with h0 | hpos
  · simp [← h0]
  · exact (div_le_one hpos).mpr (M.sigmaS_le_sigmaT ℓ)
lemma sigmaA_eq_one_sub_scatteringRatio_mul {M : BinaryStochasticMedium} {ℓ : BinaryMaterial}
    (hσ : 0 < M.sigmaT ℓ) : M.sigmaA ℓ = (1 - scatteringRatio M ℓ) * M.sigmaT ℓ := by
  rw [M.sigmaA_def, sub_mul, one_mul, scatteringRatio_def, div_mul_cancel₀ _ hσ.ne']

/-- Exact optical chord thicknesses $\lambda_\ell \sigma_{t,\ell}$ for all benchmark groups
$A$–$D$ across every scattering-ratio case. -/
theorem benchmarkMedium_opticalChordThickness (g : BenchmarkGroup) (s : ScatteringCase)
    (ℓ : BinaryMaterial) :
    opticalChordThickness (benchmarkMedium g s) ℓ =
      match g, ℓ with
      | .groupA, .mat1 => 1 / 10 | .groupA, .mat2 => 1
      | .groupB, .mat1 => 1 | .groupB, .mat2 => 10
      | .groupC, .mat1 => 1 / 10 | .groupC, .mat2 => 10
      | .groupD, .mat1 => 1 / 100 | .groupD, .mat2 => 1 := by
  rw [opticalChordThickness_def]
  cases g <;> cases ℓ <;>
    simp only [benchmarkMedium_chordLength, benchmarkMedium_sigmaT,
      benchmarkChordLength, benchmarkTotalCS] <;> norm_num

/-- Exact Markov volume probabilities $p_\ell = \lambda_\ell / (\lambda_1 + \lambda_2)$ for all
benchmark groups $A$–$D$. -/
theorem benchmarkMedium_prob (g : BenchmarkGroup) (s : ScatteringCase) (ℓ : BinaryMaterial) :
    (benchmarkMedium g s).prob ℓ =
      match g, ℓ with
      | .groupA, .mat1 => 9 / 10 | .groupA, .mat2 => 1 / 10
      | .groupB, .mat1 => 9 / 10 | .groupB, .mat2 => 1 / 10
      | .groupC, .mat1 => 1 / 2 | .groupC, .mat2 => 1 / 2
      | .groupD, .mat1 => 9 / 19 | .groupD, .mat2 => 10 / 19 := by
  rw [BinaryStochasticMedium.prob_def]
  cases g <;> cases ℓ <;>
    simp only [benchmarkMedium_chordLength, benchmarkChordLength] <;> norm_num

/-- Exact scattering ratios $\sigma_{s,\ell} / \sigma_{t,\ell}$ for all benchmark tests. -/
theorem benchmarkMedium_scatteringRatio (g : BenchmarkGroup) (s : ScatteringCase)
    (ℓ : BinaryMaterial) : scatteringRatio (benchmarkMedium g s) ℓ = scatteringRatioVal s ℓ := by
  rw [scatteringRatio_def, benchmarkMedium_sigmaS, benchmarkMedium_sigmaT]
  exact mul_div_cancel_right₀ _ (benchmarkTotalCS_pos g ℓ).ne'

/-- Absorption cross sections $\sigma_{a,\ell}$ for all benchmark tests. -/
theorem benchmarkMedium_sigmaA (g : BenchmarkGroup) (s : ScatteringCase) (ℓ : BinaryMaterial) :
    (benchmarkMedium g s).sigmaA ℓ = (1 - scatteringRatioVal s ℓ) * benchmarkTotalCS g ℓ := by
  rw [BinaryStochasticMedium.sigmaA_def, benchmarkMedium_sigmaT, benchmarkMedium_sigmaS]; ring

/-- Pure-absorber / pure-scatterer regimes for `case1` and `case2`, and strictly absorbing and
scattering regimes for `case3`. -/
theorem benchmarkMedium_case_absorption_scattering (g : BenchmarkGroup) :
    ((benchmarkMedium g .case1).sigmaS .mat1 = 0 ∧
      (benchmarkMedium g .case1).sigmaA .mat2 = 0) ∧
    ((benchmarkMedium g .case2).sigmaA .mat1 = 0 ∧
      (benchmarkMedium g .case2).sigmaS .mat2 = 0) ∧
    (∀ ℓ, 0 < (benchmarkMedium g .case3).sigmaA ℓ ∧
      0 < (benchmarkMedium g .case3).sigmaS ℓ) := by
  refine ⟨⟨by simp [scatteringRatioVal], by simp [benchmarkMedium_sigmaA, scatteringRatioVal]⟩,
    ⟨by simp [benchmarkMedium_sigmaA, scatteringRatioVal], by simp [scatteringRatioVal]⟩,
    fun ℓ ↦ ⟨?_, ?_⟩⟩
  · rw [benchmarkMedium_sigmaA]
    exact mul_pos (by cases ℓ <;> norm_num [scatteringRatioVal]) (benchmarkTotalCS_pos g ℓ)
  · rw [benchmarkMedium_sigmaS]
    exact mul_pos (by cases ℓ <;> norm_num [scatteringRatioVal]) (benchmarkTotalCS_pos g ℓ)

/-- Ensemble-averaged total cross section $\langle \sigma_t \rangle = p_1 \sigma_{t,1} +
p_2 \sigma_{t,2}$ across the four benchmark groups ($1$ in groups $A$–$C$ and $101/209$ in group
$D$). -/
theorem benchmarkMedium_ensembleAvg_sigmaT (g : BenchmarkGroup) (s : ScatteringCase) :
    (benchmarkMedium g s).ensembleAvg (benchmarkMedium g s).sigmaT =
      match g with | .groupA => 1 | .groupB => 1 | .groupC => 1 | .groupD => 101 / 209 := by
  rw [BinaryStochasticMedium.ensembleAvg_def,
    benchmarkMedium_prob g s .mat1, benchmarkMedium_prob g s .mat2]
  cases g <;> simp only [benchmarkMedium_sigmaT, benchmarkTotalCS] <;> norm_num

/-! ### Atomic-Mix Limit Chord Scaling -/

namespace BinaryStochasticMedium

/-- Rescaled binary stochastic medium obtained by multiplying both mean chord lengths by
$\varepsilon > 0$ ($\lambda_\ell \mapsto \varepsilon \lambda_\ell$) while preserving slab width
and cross sections. -/
def scaleChords (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε) : BinaryStochasticMedium :=
  ⟨M.slabWidth, M.slabWidth_pos, fun ℓ ↦ ε * M.chordLength ℓ,
    fun ℓ ↦ mul_pos hε (M.chordLength_pos ℓ), M.sigmaT, M.sigmaT_nonneg,
    M.sigmaS, M.sigmaS_nonneg, M.sigmaS_le_sigmaT⟩

@[simp] lemma scaleChords_slabWidth (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε) :
    (M.scaleChords ε hε).slabWidth = M.slabWidth := rfl
@[simp] lemma scaleChords_chordLength (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) : (M.scaleChords ε hε).chordLength ℓ = ε * M.chordLength ℓ := rfl
@[simp] lemma scaleChords_sigmaT (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) : (M.scaleChords ε hε).sigmaT ℓ = M.sigmaT ℓ := rfl
@[simp] lemma scaleChords_sigmaS (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) : (M.scaleChords ε hε).sigmaS ℓ = M.sigmaS ℓ := rfl
@[simp] lemma scaleChords_sigmaA (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) : (M.scaleChords ε hε).sigmaA ℓ = M.sigmaA ℓ := rfl

/-- Markov volume probabilities $p_\ell$ are invariant under uniform chord-length scaling. -/
@[simp] lemma scaleChords_prob (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) : (M.scaleChords ε hε).prob ℓ = M.prob ℓ := by
  simp only [prob_def, scaleChords_chordLength, ← mul_add]; exact mul_div_mul_left _ _ hε.ne'

/-- Ensemble averages of material quantities are invariant under uniform chord-length scaling. -/
@[simp] lemma scaleChords_ensembleAvg (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (f : BinaryMaterial → ℝ) : (M.scaleChords ε hε).ensembleAvg f = M.ensembleAvg f := by
  simp only [ensembleAvg_def, scaleChords_prob]

/-- Optical chord thicknesses scale linearly: $\tau_\ell(\varepsilon) = \varepsilon \tau_\ell$. -/
lemma scaleChords_opticalChordThickness (M : BinaryStochasticMedium) (ε : ℝ) (hε : 0 < ε)
    (ℓ : BinaryMaterial) :
    opticalChordThickness (M.scaleChords ε hε) ℓ = ε * opticalChordThickness M ℓ := by
  simp only [opticalChordThickness_def, scaleChords_chordLength, scaleChords_sigmaT, mul_assoc]

/-- Quantitative atomic-mix limit: for every tolerance $\delta > 0$, sufficiently small scaling
$\varepsilon \in (0, \eta)$ forces $\lambda_\ell(\varepsilon)\sigma_{t,\ell} < \delta$. -/
theorem scaleChords_opticalChordThickness_lt (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < η →
      opticalChordThickness (M.scaleChords ε hε) ℓ < δ := by
  have hpos : 0 < opticalChordThickness M ℓ + 1 :=
    add_pos_of_nonneg_of_pos (opticalChordThickness_nonneg M ℓ) zero_lt_one
  refine ⟨δ / (opticalChordThickness M ℓ + 1), div_pos hδ hpos, fun ε hε hlt ↦ ?_⟩
  rw [scaleChords_opticalChordThickness]
  calc ε * opticalChordThickness M ℓ ≤ ε * (opticalChordThickness M ℓ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    _ < (δ / (opticalChordThickness M ℓ + 1)) * (opticalChordThickness M ℓ + 1) :=
        mul_lt_mul_of_pos_right hlt hpos
    _ = δ := div_mul_cancel₀ _ hpos.ne'

/-- Filter formulation of the atomic-mix limit $\lambda_\ell \sigma_{t,\ell} \to 0$ as the chord
scale factor $\varepsilon \to 0^+$. -/
theorem tendsto_scaleChords_opticalChordThickness (M : BinaryStochasticMedium)
    (ℓ : BinaryMaterial) :
    Tendsto (fun ε : {x : ℝ // 0 < x} ↦ opticalChordThickness (M.scaleChords ε.1 ε.2) ℓ)
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
  have hfun : (fun ε : {x : ℝ // 0 < x} ↦ opticalChordThickness (M.scaleChords ε.1 ε.2) ℓ) =
      fun ε ↦ ε.1 * opticalChordThickness M ℓ :=
    funext fun ε ↦ scaleChords_opticalChordThickness M ε.1 ε.2 ℓ
  rw [hfun]
  have hc : Tendsto (Subtype.val : {x : ℝ // 0 < x} → ℝ) (comap Subtype.val (𝓝 0)) (𝓝 0) :=
    tendsto_comap
  simpa using hc.mul_const (opticalChordThickness M ℓ)

end BinaryStochasticMedium

/-! ### Uniform Spatial Mesh on $[0, X]$ -/

/-- Cell width $\Delta x = X / N$ of a uniform $N$-cell mesh on $[0, X]$. -/
noncomputable def uniformCellWidth (X : ℝ) (N : ℕ) : ℝ := X / N
/-- Left endpoint $x_{i-1/2} = i \Delta x$ of cell $i$ in a uniform $N$-cell mesh on $[0, X]$. -/
noncomputable def uniformCellLeft (X : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) * uniformCellWidth X N
/-- Right endpoint $x_{i+1/2} = (i + 1)\Delta x$ of cell $i$ in a uniform $N$-cell mesh. -/
noncomputable def uniformCellRight (X : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ((i : ℝ) + 1) * uniformCellWidth X N
/-- Cell center $x_i = (i + 1/2) \Delta x$ of cell $i$ in a uniform $N$-cell mesh on $[0, X]$. -/
noncomputable def uniformCellMidpoint (X : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ((i : ℝ) + 1 / 2) * uniformCellWidth X N

lemma uniformCellWidth_def (X : ℝ) (N : ℕ) : uniformCellWidth X N = X / N := rfl
lemma uniformCellLeft_def (X : ℝ) (N : ℕ) (i : Fin N) :
    uniformCellLeft X N i = (i : ℝ) * uniformCellWidth X N := rfl
lemma uniformCellRight_def (X : ℝ) (N : ℕ) (i : Fin N) :
    uniformCellRight X N i = ((i : ℝ) + 1) * uniformCellWidth X N := rfl
lemma uniformCellMidpoint_def (X : ℝ) (N : ℕ) (i : Fin N) :
    uniformCellMidpoint X N i = ((i : ℝ) + 1 / 2) * uniformCellWidth X N := rfl
lemma uniformCellWidth_pos {X : ℝ} {N : ℕ} (hX : 0 < X) (hN : 0 < N) :
    0 < uniformCellWidth X N := div_pos hX (Nat.cast_pos.mpr hN)
lemma uniformCellRight_sub_left (X : ℝ) (N : ℕ) (i : Fin N) :
    uniformCellRight X N i - uniformCellLeft X N i = uniformCellWidth X N := by
  rw [uniformCellRight_def, uniformCellLeft_def]; ring
lemma uniformCellLeft_lt_right {X : ℝ} {N : ℕ} (hX : 0 < X) (hN : 0 < N) (i : Fin N) :
    uniformCellLeft X N i < uniformCellRight X N i := by
  rw [← sub_pos, uniformCellRight_sub_left]; exact uniformCellWidth_pos hX hN
lemma uniformCellLeft_nonneg {X : ℝ} {N : ℕ} (hX : 0 ≤ X) (i : Fin N) :
    0 ≤ uniformCellLeft X N i :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg hX (Nat.cast_nonneg _))
lemma uniformCellRight_le {X : ℝ} {N : ℕ} (hX : 0 ≤ X) (hN : 0 < N) (i : Fin N) :
    uniformCellRight X N i ≤ X := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [uniformCellRight_def, uniformCellWidth_def, mul_div_assoc', div_le_iff₀ hNpos, mul_comm X]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hX
lemma uniformCellRight_last {X : ℝ} {N : ℕ} (hN : 0 < N) :
    uniformCellRight X N ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = X := by
  rw [uniformCellRight_def, uniformCellWidth_def, Fin.val_mk,
    show ((N - 1 : ℕ) : ℝ) + 1 = N by rw [Nat.cast_sub hN, Nat.cast_one]; ring]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
lemma uniformCellRight_eq_left_succ {X : ℝ} {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) :
    uniformCellRight X N i = uniformCellLeft X N ⟨i.val + 1, hi⟩ := by
  simp [uniformCellRight_def, uniformCellLeft_def, Nat.cast_add]

/-- The uniform cells cover $[0, X]$ exactly when $0 < X$ and $0 < N$. -/
theorem iUnion_uniformCell_eq_Icc {X : ℝ} {N : ℕ} (hX : 0 < X) (hN : 0 < N) :
    (⋃ i : Fin N, Icc (uniformCellLeft X N i) (uniformCellRight X N i)) = Icc 0 X := by
  ext x; simp only [mem_iUnion, mem_Icc]
  refine ⟨fun ⟨i, hli, hri⟩ ↦ ⟨(uniformCellLeft_nonneg hX.le i).trans hli,
      hri.trans (uniformCellRight_le hX.le hN i)⟩, fun ⟨hx0, hxX⟩ ↦ ?_⟩
  have hw := uniformCellWidth_pos hX hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hxX with rfl | hxlt
  · exact ⟨⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩,
      (uniformCellLeft_lt_right hX hN ⟨N - 1, _⟩).le.trans_eq (uniformCellRight_last hN),
      (uniformCellRight_last hN).symm.le⟩
  · have hklt : x / uniformCellWidth X N < N := by
      rw [uniformCellWidth_def, div_div_eq_mul_div, div_lt_iff₀ hX, mul_comm (N : ℝ) X]
      exact mul_lt_mul_of_pos_right hxlt hNpos
    set k : ℕ := Nat.floor (x / uniformCellWidth X N)
    have hk_le : (k : ℝ) ≤ x / uniformCellWidth X N := Nat.floor_le (div_nonneg hx0 hw.le)
    have hkN : k < N := by exact_mod_cast hk_le.trans_lt hklt
    exact ⟨⟨k, hkN⟩, (le_div_iff₀ hw).mp hk_le,
      ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le⟩

/-- Distinct uniform cells have disjoint interiors. -/
theorem uniformCell_Ioo_disjoint {X : ℝ} {N : ℕ} (hX : 0 < X) (hN : 0 < N)
    {i j : Fin N} (hij : i ≠ j) :
    Disjoint (Ioo (uniformCellLeft X N i) (uniformCellRight X N i))
      (Ioo (uniformCellLeft X N j) (uniformCellRight X N j)) := by
  have hw := uniformCellWidth_pos hX hN
  rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have his : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have hle : uniformCellRight X N i ≤ uniformCellLeft X N j :=
      mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add] using his) hw.le
    linarith [hxi.2, hxj.1]
  · have hjs : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hlt
    have hle : uniformCellRight X N j ≤ uniformCellLeft X N i :=
      mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add] using hjs) hw.le
    linarith [hxj.2, hxi.1]

/-- Sum of uniform cell widths equals total slab thickness $X$. -/
theorem sum_uniformCellWidth {X : ℝ} {N : ℕ} (hN : 0 < N) :
    ∑ i : Fin N, (uniformCellRight X N i - uniformCellLeft X N i) = X := by
  simp only [uniformCellRight_sub_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, uniformCellWidth_def]
  exact mul_div_cancel₀ X (Nat.cast_ne_zero.mpr hN.ne')

/-- Number of uniform spatial cells ($100$) used for the Adams–Larsen–Pomraning benchmarks. -/
def benchmarkMeshCells : ℕ := 100
lemma benchmarkMeshCells_def : benchmarkMeshCells = 100 := rfl
lemma benchmarkMesh_cellWidth : uniformCellWidth benchmarkSlabWidth benchmarkMeshCells = 1 := by
  rw [uniformCellWidth_def, benchmarkSlabWidth_def, benchmarkMeshCells_def]; norm_num

/-! ### Symmetric Half-Range and Double-$S_N$ Gauss–Legendre Quadrature -/

section DoubleQuadrature

/-- Positive half-range quadrature approximation $\int_0^1 g(\mu)\,d\mu \approx Q(g)$. -/
def halfQuadPos {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ := Q.eval g
/-- Negative half-range quadrature approximation $\int_{-1}^0 g(\mu)\,d\mu \approx
Q(\mu \mapsto g(-\mu))$. -/
def halfQuadNeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ := Q.eval (fun μ ↦ g (-μ))
/-- Symmetric double-range quadrature approximation $\int_{-1}^1 g(\mu)\,d\mu$. -/
def doubleQuadEval {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  halfQuadPos Q g + halfQuadNeg Q g

lemma halfQuadPos_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    halfQuadPos Q g = Q.eval g := rfl
lemma halfQuadNeg_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    halfQuadNeg Q g = Q.eval (fun μ ↦ g (-μ)) := rfl
lemma doubleQuadEval_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    doubleQuadEval Q g = halfQuadPos Q g + halfQuadNeg Q g := rfl

/-- Ordered $2n$-point angular nodes on $[-1, 1]$ induced by `Q`. -/
def doubleNodes {n : ℕ} (Q : Quadrature.UnitRule n) (j : Fin (n + n)) : ℝ :=
  if hj : j.val < n then -Q.nodes ⟨n - 1 - j.val, by omega⟩ else Q.nodes ⟨j.val - n, by omega⟩

/-- Symmetric $2n$-point quadrature weights associated with `doubleNodes Q`. -/
def doubleWeights {n : ℕ} (Q : Quadrature.UnitRule n) (j : Fin (n + n)) : ℝ :=
  if hj : j.val < n then Q.weights ⟨n - 1 - j.val, by omega⟩ else Q.weights ⟨j.val - n, by omega⟩

lemma doubleNodes_neg_side {n : ℕ} (Q : Quadrature.UnitRule n) (k : Fin n) :
    doubleNodes Q ⟨n - 1 - k.val, by omega⟩ = -Q.nodes k := by
  have hk : n - 1 - k.val < n := by omega
  have := k.isLt; simp only [doubleNodes, hk, ↓reduceDIte]
  exact congrArg (fun i ↦ -Q.nodes i) (Fin.ext (by dsimp; omega))
lemma doubleNodes_pos_side {n : ℕ} (Q : Quadrature.UnitRule n) (k : Fin n) :
    doubleNodes Q ⟨n + k.val, by omega⟩ = Q.nodes k := by
  have hk : ¬ (n + k.val < n) := by omega
  have := k.isLt; simp only [doubleNodes, hk, ↓reduceDIte]
  exact congrArg Q.nodes (Fin.ext (by dsimp; omega))
lemma doubleWeights_neg_side {n : ℕ} (Q : Quadrature.UnitRule n) (k : Fin n) :
    doubleWeights Q ⟨n - 1 - k.val, by omega⟩ = Q.weights k := by
  have hk : n - 1 - k.val < n := by omega
  have := k.isLt; simp only [doubleWeights, hk, ↓reduceDIte]
  exact congrArg Q.weights (Fin.ext (by dsimp; omega))
lemma doubleWeights_pos_side {n : ℕ} (Q : Quadrature.UnitRule n) (k : Fin n) :
    doubleWeights Q ⟨n + k.val, by omega⟩ = Q.weights k := by
  have hk : ¬ (n + k.val < n) := by omega
  have := k.isLt; simp only [doubleWeights, hk, ↓reduceDIte]
  exact congrArg Q.weights (Fin.ext (by dsimp; omega))
/-- Reflection symmetry of `doubleNodes`: `doubleNodes Q j.rev = -doubleNodes Q j`. -/
lemma doubleNodes_rev {n : ℕ} (Q : Quadrature.UnitRule n) (j : Fin (n + n)) :
    doubleNodes Q j.rev = -doubleNodes Q j := by
  have := j.isLt
  by_cases hj : j.val < n
  · have hrev : ¬ (j.rev.val < n) := by simp only [Fin.val_rev]; omega
    simp only [doubleNodes, hj, hrev, ↓reduceDIte, neg_neg]
    exact congrArg Q.nodes (Fin.ext (by simp only [Fin.val_rev]; omega))
  · have hrev : j.rev.val < n := by simp only [Fin.val_rev]; omega
    simp only [doubleNodes, hj, hrev, ↓reduceDIte]
    exact congrArg (fun i ↦ -Q.nodes i) (Fin.ext (by simp only [Fin.val_rev]; omega))
/-- Reflection symmetry of `doubleWeights`: `doubleWeights Q j.rev = doubleWeights Q j`. -/
lemma doubleWeights_rev {n : ℕ} (Q : Quadrature.UnitRule n) (j : Fin (n + n)) :
    doubleWeights Q j.rev = doubleWeights Q j := by
  have := j.isLt
  by_cases hj : j.val < n
  · have hrev : ¬ (j.rev.val < n) := by simp only [Fin.val_rev]; omega
    simp only [doubleWeights, hj, hrev, ↓reduceDIte]
    exact congrArg Q.weights (Fin.ext (by simp only [Fin.val_rev]; omega))
  · have hrev : j.rev.val < n := by simp only [Fin.val_rev]; omega
    simp only [doubleWeights, hj, hrev, ↓reduceDIte]
    exact congrArg Q.weights (Fin.ext (by simp only [Fin.val_rev]; omega))
/-- If `Q.nodes` are strictly increasing in `(0, 1)`, then `doubleNodes Q` are strictly
increasing across `(-1, 1)`. -/
theorem strictMono_doubleNodes {n : ℕ} {Q : Quadrature.UnitRule n}
    (hmono : StrictMono Q.nodes) (hpos : ∀ k, 0 < Q.nodes k) :
    StrictMono (doubleNodes Q) := by
  intro i j hij; have hij_val : i.val < j.val := hij
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [doubleNodes, hi, hj, ↓reduceDIte, neg_lt_neg_iff]
    exact hmono (by simp only [Fin.lt_def]; omega)
  · simp only [doubleNodes, hi, hj, ↓reduceDIte]; exact (neg_lt_zero.mpr (hpos _)).trans (hpos _)
  · omega
  · simp only [doubleNodes, hi, hj, ↓reduceDIte]; exact hmono (by simp only [Fin.lt_def]; omega)
lemma doubleNodes_mem_Ioo {n : ℕ} {Q : Quadrature.UnitRule n}
    (hIoo : ∀ k, Q.nodes k ∈ Ioo (0 : ℝ) 1) (j : Fin (n + n)) :
    doubleNodes Q j ∈ Ioo (-1 : ℝ) 1 := by
  by_cases hj : j.val < n
  · simp only [doubleNodes, hj, ↓reduceDIte, mem_Ioo]
    have hk := hIoo ⟨n - 1 - j.val, by omega⟩; exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  · simp only [doubleNodes, hj, ↓reduceDIte, mem_Ioo]
    have hk := hIoo ⟨j.val - n, by omega⟩; exact ⟨by linarith [hk.1], hk.2⟩
lemma doubleNodes_ne_zero {n : ℕ} {Q : Quadrature.UnitRule n}
    (hpos : ∀ k, 0 < Q.nodes k) (j : Fin (n + n)) : doubleNodes Q j ≠ 0 := by
  by_cases hj : j.val < n <;> simp only [doubleNodes, hj, ↓reduceDIte]
  · exact neg_ne_zero.mpr (hpos _).ne'
  · exact (hpos _).ne'
lemma doubleWeights_pos {n : ℕ} {Q : Quadrature.UnitRule n} (hpos : Q.IsPositive)
    (j : Fin (n + n)) : 0 < doubleWeights Q j := by
  rw [Quadrature.UnitRule.isPositive_iff] at hpos
  by_cases hj : j.val < n <;> simp only [doubleWeights, hj, ↓reduceDIte] <;> exact hpos _
/-- Explicit equivalence between `doubleQuadEval Q g` and the $2n$-point sum over `doubleNodes Q`
and `doubleWeights Q`. -/
theorem doubleQuadEval_eq_sum_doubleNodes {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    doubleQuadEval Q g = ∑ j : Fin (n + n), doubleWeights Q j * g (doubleNodes Q j) := by
  rw [doubleQuadEval_def, halfQuadPos_def, halfQuadNeg_def,
    Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply]
  simp only [smul_eq_mul]
  let φ : Fin n ⊕ Fin n ≃ Fin (n + n) :=
    { toFun := fun | Sum.inl k => ⟨n + k.val, by omega⟩ | Sum.inr k => ⟨n - 1 - k.val, by omega⟩
      invFun := fun j ↦
        if hj : j.val < n then Sum.inr ⟨n - 1 - j.val, by omega⟩ else Sum.inl ⟨j.val - n, by omega⟩
      left_inv := fun
        | Sum.inl k => by
          have := k.isLt; have hk : ¬ (n + k.val < n) := by omega
          simp only [hk, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | Sum.inr k => by
          have := k.isLt; have hk : n - 1 - k.val < n := by omega
          simp only [hk, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ by
        have := j.isLt; by_cases hj : j.val < n <;> simp only [hj, ↓reduceDIte] <;>
          exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp φ, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Q.weights k * g (Q.nodes k) =
      doubleWeights Q ⟨n + k.val, _⟩ * g (doubleNodes Q ⟨n + k.val, _⟩)
    rw [doubleWeights_pos_side, doubleNodes_pos_side]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Q.weights k * g (-Q.nodes k) =
      doubleWeights Q ⟨n - 1 - k.val, _⟩ * g (doubleNodes Q ⟨n - 1 - k.val, _⟩)
    rw [doubleWeights_neg_side, doubleNodes_neg_side]
/-- Total weight of any degree-$0$ exact double-range quadrature rule on $[-1, 1]$ equals $2$. -/
theorem sum_doubleWeights_eq_two {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) : ∑ j : Fin (n + n), doubleWeights Q j = 2 := by
  have h1 := doubleQuadEval_eq_sum_doubleNodes Q (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [← h1, doubleQuadEval_def, halfQuadPos_def, halfQuadNeg_def,
    Quadrature.UnitRule.eval_const, smul_eq_mul, mul_one, hQ.sum_weights]
  norm_num

/-! ### Discrete Angular Moments and Exact Half-Range Splitting -/

/-- Discrete positive partial scalar flux $\sum_j w_j g(\mu_j)$. -/
def discretePartialFluxPos {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ := halfQuadPos Q g
/-- Discrete negative partial scalar flux $\sum_j w_j g(-\mu_j)$. -/
def discretePartialFluxNeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ := halfQuadNeg Q g
/-- Discrete positive partial current $\sum_j w_j \mu_j g(\mu_j)$. -/
def discretePartialCurrentPos {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  halfQuadPos Q (fun μ ↦ μ * g μ)
/-- Discrete negative partial current $\sum_j w_j (-\mu_j) g(-\mu_j)$. -/
def discretePartialCurrentNeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  halfQuadNeg Q (fun μ ↦ μ * g μ)
/-- Discrete positive partial second moment $\sum_j w_j \mu_j^2 g(\mu_j)$. -/
def discretePartialSecondMomentPos {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  halfQuadPos Q (fun μ ↦ μ ^ 2 * g μ)
/-- Discrete negative partial second moment $\sum_j w_j (-\mu_j)^2 g(-\mu_j)$. -/
def discretePartialSecondMomentNeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  halfQuadNeg Q (fun μ ↦ μ ^ 2 * g μ)
/-- Discrete full-range scalar flux moment. -/
def discreteScalarFlux {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ := doubleQuadEval Q g
/-- Discrete full-range current moment. -/
def discreteCurrent {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  doubleQuadEval Q (fun μ ↦ μ * g μ)
/-- Discrete full-range second angular moment. -/
def discreteSecondMoment {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  doubleQuadEval Q (fun μ ↦ μ ^ 2 * g μ)
/-- Discrete $|\mu|$-weighted first angular moment. -/
def discreteAbsFirstMoment {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  doubleQuadEval Q (fun μ ↦ |μ| * g μ)
/-- Discrete $\mu |\mu|$-weighted second angular moment. -/
def discreteAbsSecondMoment {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  doubleQuadEval Q (fun μ ↦ μ * |μ| * g μ)

lemma discreteScalarFlux_eq_add_partials {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteScalarFlux Q g = discretePartialFluxPos Q g + discretePartialFluxNeg Q g := rfl
lemma discreteCurrent_eq_add_partials {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteCurrent Q g = discretePartialCurrentPos Q g + discretePartialCurrentNeg Q g := rfl
lemma discreteSecondMoment_eq_add_partials {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteSecondMoment Q g =
      discretePartialSecondMomentPos Q g + discretePartialSecondMomentNeg Q g := rfl

/-- Exact discrete splitting identity $\sum w_m |\mu_m| g(\mu_m) = J_{\mathrm{disc}}^+ -
J_{\mathrm{disc}}^-$ for any symmetric double-range rule built from nodes in $[0, 1]$. -/
theorem discreteAbsFirstMoment_eq_sub_partialCurrents {n : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsInUnitInterval) (g : ℝ → ℝ) :
    discreteAbsFirstMoment Q g =
      discretePartialCurrentPos Q g - discretePartialCurrentNeg Q g := by
  rw [Quadrature.UnitRule.isInUnitInterval_iff] at hQ
  rw [discreteAbsFirstMoment, doubleQuadEval_def, halfQuadPos_def, halfQuadNeg_def,
    discretePartialCurrentPos, discretePartialCurrentNeg, halfQuadPos_def, halfQuadNeg_def,
    sub_eq_add_neg]
  congr 1
  · exact Q.eval_congr fun j ↦ by rw [abs_of_nonneg (hQ j).1]
  · rw [Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_nonneg (hQ j).1]; ring

/-- Exact discrete splitting identity $\sum w_m \mu_m |\mu_m| g(\mu_m) = K_{\mathrm{disc}}^+ -
K_{\mathrm{disc}}^-$ for any symmetric double-range rule built from nodes in $[0, 1]$. -/
theorem discreteAbsSecondMoment_eq_sub_partialSecondMoments {n : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsInUnitInterval) (g : ℝ → ℝ) :
    discreteAbsSecondMoment Q g =
      discretePartialSecondMomentPos Q g - discretePartialSecondMomentNeg Q g := by
  rw [Quadrature.UnitRule.isInUnitInterval_iff] at hQ
  rw [discreteAbsSecondMoment, doubleQuadEval_def, halfQuadPos_def, halfQuadNeg_def,
    discretePartialSecondMomentPos, discretePartialSecondMomentNeg,
    halfQuadPos_def, halfQuadNeg_def, sub_eq_add_neg]
  congr 1
  · exact Q.eval_congr fun j ↦ by rw [abs_of_nonneg (hQ j).1]; ring
  · rw [Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_nonneg (hQ j).1]; ring

/-! ### Half-Range Polynomial Exactness and $|\mu|$-Moment Integration -/

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous (fun μ : ℝ ↦ p.eval μ) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i)

/-- Positive half-range exactness: if `Q` is exact of degree `d`, has interior nodes in `(0, 1)`,
and `g` agrees on `(0, 1]` with a polynomial `p` of degree at most `d`, then `halfQuadPos Q g =
partialFluxPos g`. -/
theorem halfQuadPos_eq_partialFluxPos_of_poly {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {g : ℝ → ℝ} (hg : ∀ μ ∈ Ioc (0 : ℝ) 1, g μ = p.eval μ) :
    halfQuadPos Q g = partialFluxPos g := by
  have hcongr_eval : Q.eval g = Q.eval (fun μ ↦ p.eval μ) :=
    Q.eval_congr fun j ↦ hg (Q.nodes j) (Ioo_subset_Ioc_self (hIoo j))
  have hcongr_int : partialFluxPos g = ∫ μ in (0 : ℝ)..1, p.eval μ := by
    rw [partialFluxPos_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hg
  rw [halfQuadPos_def, hcongr_eval, hQ p hp, hcongr_int]

/-- Negative half-range exactness: if `Q` is exact of degree `d`, has interior nodes in `(0, 1)`,
and `g` agrees on `[-1, 0)` with a polynomial `p` of degree at most `d`, then `halfQuadNeg Q g =
partialFluxNeg g`. -/
theorem halfQuadNeg_eq_partialFluxNeg_of_poly {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {g : ℝ → ℝ} (hg : ∀ μ ∈ Ico (-1 : ℝ) 0, g μ = p.eval μ) :
    halfQuadNeg Q g = partialFluxNeg g := by
  let q : ℝ[X] := p.comp (-Polynomial.X)
  have hq_deg : q.natDegree ≤ d := by
    have hneg_deg : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hneg_deg)).trans
      (by simpa using hp)
  have hq_eval : ∀ μ : ℝ, q.eval μ = p.eval (-μ) := fun μ ↦ by simp [q]
  have hcongr_eval : Q.eval (fun μ ↦ g (-μ)) = Q.eval (fun μ ↦ q.eval μ) :=
    Q.eval_congr fun j ↦ by
      have hμ := hIoo j
      rw [hq_eval, hg (-Q.nodes j) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩]
  have hcongr_int : partialFluxNeg g = ∫ μ in (0 : ℝ)..1, q.eval μ := by
    rw [partialFluxNeg_def, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hpe : (∫ μ in Ioo (-1 : ℝ) 0, g μ) = ∫ μ in Ioo (-1 : ℝ) 0, p.eval μ :=
      setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ hg μ (Ioo_subset_Ico_self hμ)
    rw [hpe, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    symm
    calc ∫ μ in (0 : ℝ)..1, q.eval μ
        = ∫ μ in (0 : ℝ)..1, p.eval (-μ) := by simp_rw [hq_eval]
      _ = ∫ μ in (-1 : ℝ)..(-0 : ℝ), p.eval μ :=
          intervalIntegral.integral_comp_neg (fun μ ↦ p.eval μ)
      _ = ∫ μ in (-1 : ℝ)..0, p.eval μ := by rw [neg_zero]
  rw [halfQuadNeg_def, hcongr_eval, hQ q hq_deg, hcongr_int]

/-- Full-range piecewise polynomial exactness of symmetric double-range quadrature: whenever `g`
equals a polynomial of degree at most `d` on `(0, 1]` and another (possibly different) polynomial of
degree at most `d` on `[-1, 0)`, `doubleQuadEval Q g = scalarFluxMoment g`. -/
theorem doubleQuadEval_eq_scalarFluxMoment_of_piecewise_poly {n d : ℕ}
    {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {pPlus pNeg : ℝ[X]}
    (hpPlus : pPlus.natDegree ≤ d) (hpNeg : pNeg.natDegree ≤ d) {g : ℝ → ℝ}
    (hgPlus : ∀ μ ∈ Ioc (0 : ℝ) 1, g μ = pPlus.eval μ)
    (hgNeg : ∀ μ ∈ Ico (-1 : ℝ) 0, g μ = pNeg.eval μ) :
    doubleQuadEval Q g = scalarFluxMoment g := by
  have hint_pos : IntervalIntegrable g volume 0 1 :=
    ((continuous_poly_eval pPlus).continuousOn.intervalIntegrable_of_Icc zero_le_one).congr
      fun μ hμ ↦ (hgPlus μ (by simpa [uIoc_of_le zero_le_one] using hμ)).symm
  have hint_neg : IntervalIntegrable g volume (-1) 0 := by
    have hbase : IntervalIntegrable (fun μ ↦ pNeg.eval μ) volume (-1) 0 :=
      (continuous_poly_eval pNeg).continuousOn.intervalIntegrable_of_Icc (by norm_num)
    refine hbase.congr_ae ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    have hne : ∀ᵐ μ : ℝ ∂volume, μ ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono Measure.restrict_le_self hne]
      with μ hμ h0
    exact (hgNeg μ ⟨hμ.1.le, lt_of_le_of_ne hμ.2 h0⟩).symm
  rw [doubleQuadEval_def, halfQuadPos_eq_partialFluxPos_of_poly hQ hIoo hpPlus hgPlus,
    halfQuadNeg_eq_partialFluxNeg_of_poly hQ hIoo hpNeg hgNeg,
    scalarFluxMoment_eq_add_partials (hint_neg.trans hint_pos)]

/-- Exact integration of $|\mu|$-weighted moments $\int_{-1}^1 |\mu| g(\mu)\,d\mu$ for piecewise
polynomials of degree at most `d - 1` on each half-range, despite the non-smooth kink in $|\mu|$ at
$\mu = 0$. -/
theorem discreteAbsFirstMoment_eq_absFirstMoment_of_piecewise_poly {n d : ℕ}
    {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {pPlus pNeg : ℝ[X]}
    (hpPlus : pPlus.natDegree + 1 ≤ d) (hpNeg : pNeg.natDegree + 1 ≤ d) {g : ℝ → ℝ}
    (hgPlus : ∀ μ ∈ Ioc (0 : ℝ) 1, g μ = pPlus.eval μ)
    (hgNeg : ∀ μ ∈ Ico (-1 : ℝ) 0, g μ = pNeg.eval μ) :
    discreteAbsFirstMoment Q g = absFirstMoment g := by
  have hdegPos : (Polynomial.X * pPlus).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le le_rfl)).trans
      (by omega)
  have hdegNeg : (-Polynomial.X * pNeg).natDegree ≤ d := by
    have h1 : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 le_rfl)).trans (by omega)
  refine doubleQuadEval_eq_scalarFluxMoment_of_piecewise_poly hQ hIoo hdegPos hdegNeg
    (g := fun μ ↦ |μ| * g μ) (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
  · rw [abs_of_pos hμ.1, hgPlus μ hμ, Polynomial.eval_mul, Polynomial.eval_X]
  · rw [abs_of_neg hμ.2, hgNeg μ hμ, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X]

/-- Exact integration of $\mu |\mu|$-weighted moments $\int_{-1}^1 \mu |\mu| g(\mu)\,d\mu$ for
piecewise polynomials of degree at most `d - 2` on each half-range. -/
theorem discreteAbsSecondMoment_eq_absSecondMoment_of_piecewise_poly {n d : ℕ}
    {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {pPlus pNeg : ℝ[X]}
    (hpPlus : pPlus.natDegree + 2 ≤ d) (hpNeg : pNeg.natDegree + 2 ≤ d) {g : ℝ → ℝ}
    (hgPlus : ∀ μ ∈ Ioc (0 : ℝ) 1, g μ = pPlus.eval μ)
    (hgNeg : ∀ μ ∈ Ico (-1 : ℝ) 0, g μ = pNeg.eval μ) :
    discreteAbsSecondMoment Q g = absSecondMoment g := by
  have hX2 : (Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by simp
  have hdegPos : (Polynomial.X ^ 2 * pPlus).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hX2 le_rfl)).trans (by omega)
  have hdegNeg : (-(Polynomial.X ^ 2) * pNeg).natDegree ≤ d := by
    have h1 : (-(Polynomial.X ^ 2) : ℝ[X]).natDegree ≤ 2 := by simp
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 le_rfl)).trans (by omega)
  refine doubleQuadEval_eq_scalarFluxMoment_of_piecewise_poly hQ hIoo hdegPos hdegNeg
    (g := fun μ ↦ μ * |μ| * g μ) (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
  · rw [abs_of_pos hμ.1, hgPlus μ hμ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  · rw [abs_of_neg hμ.2, hgNeg μ hμ, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- Contrast with standard full-range Gauss–Legendre quadrature on $[-1, 1]$: the $2$-point
full-range Gauss–Legendre rule ($\mu = \pm 1 / \sqrt{3}$, $w = 1$) fails on $|\mu|$, yielding
$2 / \sqrt{3} \neq 1 = \int_{-1}^1 |\mu|\,d\mu$, whereas half-range Gauss–Legendre rules integrate
$|\mu| g(\mu)$ exactly. -/
theorem fullRangeGL2_abs_moment_ne :
    ((1 : ℝ) * |-(1 / Real.sqrt 3)| + (1 : ℝ) * |1 / Real.sqrt 3|) ≠
      absFirstMoment (fun _ ↦ 1) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsum : (1 : ℝ) * |-(1 / Real.sqrt 3)| + (1 : ℝ) * |1 / Real.sqrt 3| = 2 / Real.sqrt 3 := by
    rw [abs_neg, abs_of_pos (div_pos one_pos hs)]; ring
  have habs : absFirstMoment (fun _ ↦ 1) = 1 := by
    rw [absFirstMoment_eq_sub_partialCurrents continuousOn_const.intervalIntegrable,
      partialCurrentPos_const, partialCurrentNeg_const]; norm_num
  rw [hsum, habs]
  intro hEq
  have h2 : 2 = Real.sqrt 3 := by
    simpa [div_mul_cancel₀ _ hs.ne'] using congrArg (· * Real.sqrt 3) hEq
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 3) ^ 2 := congrArg (· ^ 2) h2
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### Discrete Linear-Fractional Closure Factors -/

/-- Discrete positive half-range current closure factor
$C_{\mathrm{disc}}^+(g) = J_{\mathrm{disc}}^+(g) / \phi_{\mathrm{disc}}^+(g)$. -/
noncomputable def discreteFactorCPlus {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  discretePartialCurrentPos Q g / discretePartialFluxPos Q g
/-- Discrete negative half-range current closure factor
$C_{\mathrm{disc}}^-(g) = J_{\mathrm{disc}}^-(g) / \phi_{\mathrm{disc}}^-(g)$. -/
noncomputable def discreteFactorCNeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  discretePartialCurrentNeg Q g / discretePartialFluxNeg Q g
/-- Discrete positive half-range Eddington closure factor
$E_{\mathrm{disc}}^+(g) = K_{\mathrm{disc}}^+(g) / \phi_{\mathrm{disc}}^+(g)$. -/
noncomputable def discreteFactorEPlus {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  discretePartialSecondMomentPos Q g / discretePartialFluxPos Q g
/-- Discrete negative half-range Eddington closure factor
$E_{\mathrm{disc}}^-(g) = K_{\mathrm{disc}}^-(g) / \phi_{\mathrm{disc}}^-(g)$. -/
noncomputable def discreteFactorENeg {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) : ℝ :=
  discretePartialSecondMomentNeg Q g / discretePartialFluxNeg Q g

lemma discreteFactorCPlus_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteFactorCPlus Q g = discretePartialCurrentPos Q g / discretePartialFluxPos Q g := rfl
lemma discreteFactorCNeg_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteFactorCNeg Q g = discretePartialCurrentNeg Q g / discretePartialFluxNeg Q g := rfl
lemma discreteFactorEPlus_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteFactorEPlus Q g =
      discretePartialSecondMomentPos Q g / discretePartialFluxPos Q g := rfl
lemma discreteFactorENeg_def {n : ℕ} (Q : Quadrature.UnitRule n) (g : ℝ → ℝ) :
    discreteFactorENeg Q g =
      discretePartialSecondMomentNeg Q g / discretePartialFluxNeg Q g := rfl

lemma discretePartialCurrentPos_eq_factor_mul {n : ℕ} (Q : Quadrature.UnitRule n) {g : ℝ → ℝ}
    (h : discretePartialFluxPos Q g ≠ 0) :
    discretePartialCurrentPos Q g = discreteFactorCPlus Q g * discretePartialFluxPos Q g := by
  rw [discreteFactorCPlus_def, div_mul_cancel₀ _ h]
lemma discretePartialCurrentNeg_eq_factor_mul {n : ℕ} (Q : Quadrature.UnitRule n) {g : ℝ → ℝ}
    (h : discretePartialFluxNeg Q g ≠ 0) :
    discretePartialCurrentNeg Q g = discreteFactorCNeg Q g * discretePartialFluxNeg Q g := by
  rw [discreteFactorCNeg_def, div_mul_cancel₀ _ h]

private lemma discrete_pos_weighted_lt_of_Ioo {n : ℕ} {Q : Quadrature.UnitRule n}
    (hpos : Q.IsPositive) {w g : ℝ → ℝ}
    (hw_pos : ∀ j, 0 < w (Q.nodes j)) (hw_lt : ∀ j, w (Q.nodes j) < 1)
    (hg : ∀ j, 0 ≤ g (Q.nodes j)) (hflux : 0 < Q.eval g) :
    0 < Q.eval (fun μ ↦ w μ * g μ) ∧ Q.eval (fun μ ↦ w μ * g μ) < Q.eval g := by
  rw [Quadrature.UnitRule.isPositive_iff] at hpos
  have hex : ∃ j : Fin n, 0 < g (Q.nodes j) := by
    by_contra hnone; push Not at hnone
    have hle : Q.eval g ≤ 0 := by
      rw [Quadrature.UnitRule.eval_apply]
      exact Finset.sum_nonpos fun j _ ↦ by
        rw [smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hpos j).le (hnone j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply]
  refine ⟨Finset.sum_pos' (fun j _ ↦ by
      rw [smul_eq_mul]; exact mul_nonneg (hpos j).le (mul_nonneg (hw_pos j).le (hg j)))
      ⟨j₀, Finset.mem_univ j₀, by
        rw [smul_eq_mul]; exact mul_pos (hpos j₀) (mul_pos (hw_pos j₀) hj₀)⟩,
    Finset.sum_lt_sum (fun j _ ↦ by
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hg j) (hw_lt j).le) (hpos j).le)
      ⟨j₀, Finset.mem_univ j₀, by
        simp only [smul_eq_mul]
        exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hj₀ (hw_lt j₀)) (hpos j₀)⟩⟩

/-- Strict physical bounds $0 < C_{\mathrm{disc}}^+ < 1$, $-1 < C_{\mathrm{disc}}^- < 0$,
$0 < E_{\mathrm{disc}}^\pm < 1$, and $0 < C_{\mathrm{disc}}^+ - C_{\mathrm{disc}}^-$ for nonnegative
nodal angular fluxes with positive partial scalar fluxes. -/
theorem discreteFactor_bounds {n : ℕ} {Q : Quadrature.UnitRule n} (hpos : Q.IsPositive)
    (hIoo : ∀ j, Q.nodes j ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hgPos : ∀ j, 0 ≤ g (Q.nodes j)) (hgNeg : ∀ j, 0 ≤ g (-Q.nodes j))
    (hfluxPos : 0 < discretePartialFluxPos Q g) (hfluxNeg : 0 < discretePartialFluxNeg Q g) :
    (0 < discreteFactorCPlus Q g ∧ discreteFactorCPlus Q g < 1) ∧
    (-1 < discreteFactorCNeg Q g ∧ discreteFactorCNeg Q g < 0) ∧
    (0 < discreteFactorEPlus Q g ∧ discreteFactorEPlus Q g < 1) ∧
    (0 < discreteFactorENeg Q g ∧ discreteFactorENeg Q g < 1) ∧
    0 < discreteFactorCPlus Q g - discreteFactorCNeg Q g := by
  have hcP := discrete_pos_weighted_lt_of_Ioo hpos (w := id) (g := g)
    (fun j ↦ (hIoo j).1) (fun j ↦ (hIoo j).2) hgPos hfluxPos
  have heP := discrete_pos_weighted_lt_of_Ioo hpos (w := fun μ ↦ μ ^ 2) (g := g)
    (fun j ↦ sq_pos_of_pos (hIoo j).1)
    (fun j ↦ by nlinarith [(hIoo j).1, (hIoo j).2]) hgPos hfluxPos
  have hcN := discrete_pos_weighted_lt_of_Ioo hpos (w := id) (g := fun μ ↦ g (-μ))
    (fun j ↦ (hIoo j).1) (fun j ↦ (hIoo j).2) hgNeg hfluxNeg
  have heN := discrete_pos_weighted_lt_of_Ioo hpos (w := fun μ ↦ μ ^ 2) (g := fun μ ↦ g (-μ))
    (fun j ↦ sq_pos_of_pos (hIoo j).1)
    (fun j ↦ by nlinarith [(hIoo j).1, (hIoo j).2]) hgNeg hfluxNeg
  have hcNeg_eq : discretePartialCurrentNeg Q g = -Q.eval (fun μ ↦ μ * g (-μ)) := by
    rw [discretePartialCurrentNeg, halfQuadNeg_def,
      Quadrature.UnitRule.eval_apply, Quadrature.UnitRule.eval_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring
  have heNeg_eq : discretePartialSecondMomentNeg Q g = Q.eval (fun μ ↦ μ ^ 2 * g (-μ)) := by
    rw [discretePartialSecondMomentNeg, halfQuadNeg_def]; exact Q.eval_congr fun j ↦ by ring
  have hCP : 0 < discreteFactorCPlus Q g ∧ discreteFactorCPlus Q g < 1 :=
    ⟨div_pos hcP.1 hfluxPos, (div_lt_one hfluxPos).mpr hcP.2⟩
  have hCN : -1 < discreteFactorCNeg Q g ∧ discreteFactorCNeg Q g < 0 := by
    rw [discreteFactorCNeg_def, hcNeg_eq, neg_div]
    exact ⟨neg_lt_neg ((div_lt_one hfluxNeg).mpr hcN.2), neg_lt_zero.mpr (div_pos hcN.1 hfluxNeg)⟩
  refine ⟨hCP, hCN, ⟨div_pos heP.1 hfluxPos, (div_lt_one hfluxPos).mpr heP.2⟩, ?_,
    by linarith [hCP.1, hCN.2]⟩
  rw [discreteFactorENeg_def, heNeg_eq]
  exact ⟨div_pos heN.1 hfluxNeg, (div_lt_one hfluxNeg).mpr heN.2⟩

/-- For any unit rule exact of degree at least $2$, constant isotropic fluxes yield the exact
continuous closure factors $C_{\mathrm{disc}}^\pm = \pm 1 / 2$ and $E_{\mathrm{disc}}^\pm =
1 / 3$. -/
theorem discreteFactor_const {n d : ℕ} {Q : Quadrature.UnitRule n} (hd : 2 ≤ d)
    (hQ : Q.IsExactOfDegree d) {c : ℝ} (hc : c ≠ 0) :
    discreteFactorCPlus Q (fun _ ↦ c) = 1 / 2 ∧
    discreteFactorCNeg Q (fun _ ↦ c) = -(1 / 2) ∧
    discreteFactorEPlus Q (fun _ ↦ c) = 1 / 3 ∧
    discreteFactorENeg Q (fun _ ↦ c) = 1 / 3 := by
  have h0 : Q.eval (fun _ ↦ (1 : ℝ)) = 1 := by
    simpa [pow_zero] using hQ.eval_pow (k := 0) (by omega)
  have h1 : Q.eval (fun μ ↦ μ) = 1 / 2 := by
    have h := hQ.eval_pow (k := 1) (by omega)
    simp only [pow_one, Nat.cast_one] at h; norm_num at h; exact h
  have h2 : Q.eval (fun μ ↦ μ ^ 2) = 1 / 3 := by
    have h := hQ.eval_pow (k := 2) hd
    simp only [Nat.cast_ofNat] at h; norm_num at h; exact h
  have hev : ∀ (a : ℝ) (f : ℝ → ℝ), Q.eval (fun μ ↦ a * f μ) = a * Q.eval f := fun a f ↦ by
    simpa [smul_eq_mul] using Q.eval_smul a f
  have hfp : discretePartialFluxPos Q (fun _ ↦ c) = c := by
    rw [discretePartialFluxPos, halfQuadPos_def,
      show (fun _ : ℝ ↦ c) = fun μ ↦ c * (1 : ℝ) by ext; ring, hev, h0, mul_one]
  have hfn : discretePartialFluxNeg Q (fun _ ↦ c) = c := by
    rw [discretePartialFluxNeg, halfQuadNeg_def,
      show (fun _ : ℝ ↦ c) = fun μ ↦ c * (1 : ℝ) by ext; ring, hev, h0, mul_one]
  have hjp : discretePartialCurrentPos Q (fun _ ↦ c) = c / 2 := by
    rw [discretePartialCurrentPos, halfQuadPos_def,
      show (fun μ : ℝ ↦ μ * c) = fun μ ↦ c * μ by ext; ring, hev, h1]; ring
  have hjn : discretePartialCurrentNeg Q (fun _ ↦ c) = -(c / 2) := by
    rw [discretePartialCurrentNeg, halfQuadNeg_def,
      show (fun μ : ℝ ↦ (-μ) * c) = fun μ ↦ (-c) * μ by ext; ring, hev, h1]; ring
  have hkp : discretePartialSecondMomentPos Q (fun _ ↦ c) = c / 3 := by
    rw [discretePartialSecondMomentPos, halfQuadPos_def,
      show (fun μ : ℝ ↦ μ ^ 2 * c) = fun μ ↦ c * μ ^ 2 by ext; ring, hev, h2]; ring
  have hkn : discretePartialSecondMomentNeg Q (fun _ ↦ c) = c / 3 := by
    rw [discretePartialSecondMomentNeg, halfQuadNeg_def,
      show (fun μ : ℝ ↦ (-μ) ^ 2 * c) = fun μ ↦ c * μ ^ 2 by ext; ring, hev, h2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    [rw [discreteFactorCPlus_def, hjp, hfp]; rw [discreteFactorCNeg_def, hjn, hfn];
     rw [discreteFactorEPlus_def, hkp, hfp]; rw [discreteFactorENeg_def, hkn, hfn]] <;>
    field_simp [hc]

end DoubleQuadrature

/-! ### Double-$S_4$ and Double-$S_2$ Gauss–Legendre Quadrature Sets -/

section DoubleGaussLegendre

/-- Half-range $4$-point Gauss–Legendre unit rule on $[0, 1]$, generating the $8$-angle double-$S_4$
Gauss–Legendre quadrature set on $[-1, 0] \cup [0, 1]$ for the benchmark calculations. -/
noncomputable def doubleS4HalfRule : Quadrature.UnitRule 4 := Quadrature.gaussLegendreUnitRule 3

/-- Half-range $2$-point Gauss–Legendre unit rule on $[0, 1]$, generating the $4$-angle double-$S_2$
Gauss–Legendre quadrature set on $[-1, 0] \cup [0, 1]$. -/
noncomputable def doubleS2HalfRule : Quadrature.UnitRule 2 := Quadrature.gaussLegendreUnitRule 1

lemma doubleS4HalfRule_def : doubleS4HalfRule = Quadrature.gaussLegendreUnitRule 3 := rfl
lemma doubleS2HalfRule_def : doubleS2HalfRule = Quadrature.gaussLegendreUnitRule 1 := rfl
lemma doubleS4HalfRule_isExact : doubleS4HalfRule.IsExactOfDegree 7 := by
  simpa [doubleS4HalfRule_def] using Quadrature.isExactOfDegree_gaussLegendreUnitRule 3
lemma doubleS4HalfRule_isPositive : doubleS4HalfRule.IsPositive :=
  Quadrature.isPositive_gaussLegendreUnitRule 3
lemma doubleS4HalfRule_nodes_mem_Ioo (j : Fin 4) : doubleS4HalfRule.nodes j ∈ Ioo (0 : ℝ) 1 := by
  rw [doubleS4HalfRule_def, Quadrature.gaussLegendreUnitRule_nodes]
  exact Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 j
lemma doubleS2HalfRule_isExact : doubleS2HalfRule.IsExactOfDegree 3 := by
  simpa [doubleS2HalfRule_def] using Quadrature.isExactOfDegree_gaussLegendreUnitRule 1
lemma doubleS2HalfRule_isPositive : doubleS2HalfRule.IsPositive :=
  Quadrature.isPositive_gaussLegendreUnitRule 1
lemma doubleS2HalfRule_nodes_mem_Ioo (j : Fin 2) : doubleS2HalfRule.nodes j ∈ Ioo (0 : ℝ) 1 := by
  rw [doubleS2HalfRule_def, Quadrature.gaussLegendreUnitRule_nodes]
  exact Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 j

/-- The $8$ nodes of the double-$S_4$ Gauss–Legendre quadrature set are strictly increasing in
$(-1, 1)$, symmetric, nonzero, and paired with strictly positive weights summing to $2$. -/
theorem doubleS4_quadrature_properties :
    StrictMono (doubleNodes doubleS4HalfRule) ∧
    (∀ j : Fin 8, doubleNodes doubleS4HalfRule j ∈ Ioo (-1 : ℝ) 1 ∧
      doubleNodes doubleS4HalfRule j ≠ 0 ∧
      0 < doubleWeights doubleS4HalfRule j) ∧
    (∑ j : Fin 8, doubleWeights doubleS4HalfRule j = 2) :=
  ⟨strictMono_doubleNodes (by
      rw [doubleS4HalfRule_def, Quadrature.gaussLegendreUnitRule_nodes]
      exact Quadrature.strictMono_gaussLegendreUnitNodes 3)
      fun k ↦ (doubleS4HalfRule_nodes_mem_Ioo k).1,
    fun j ↦ ⟨doubleNodes_mem_Ioo doubleS4HalfRule_nodes_mem_Ioo j,
      doubleNodes_ne_zero (fun k ↦ (doubleS4HalfRule_nodes_mem_Ioo k).1) j,
      doubleWeights_pos doubleS4HalfRule_isPositive j⟩,
    sum_doubleWeights_eq_two doubleS4HalfRule_isExact⟩

private lemma shiftedLegendreReal_four_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 4).eval x =
      1 - 20 * x + 90 * x ^ 2 - 140 * x ^ 3 + 70 * x ^ 4 := by
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide, show Nat.choose 5 1 = 5 by decide,
    show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 4 = 15 by decide,
    show Nat.choose 7 3 = 35 by decide, show Nat.choose 7 4 = 35 by decide,
    show Nat.choose 8 4 = 70 by decide]
  ring

/-- Outer symmetric root offset $\sqrt{(15 + 2\sqrt{30}) / 35}$ of the $4$-point Gauss–Legendre
quadrature on $[-1, 1]$. -/
noncomputable def doubleS4OuterOffset : ℝ := Real.sqrt ((15 + 2 * Real.sqrt 30) / 35)
/-- Inner symmetric root offset $\sqrt{(15 - 2\sqrt{30}) / 35}$ of the $4$-point Gauss–Legendre
quadrature on $[-1, 1]$. -/
noncomputable def doubleS4InnerOffset : ℝ := Real.sqrt ((15 - 2 * Real.sqrt 30) / 35)

private lemma sqrt30_bounds : 0 < Real.sqrt 30 ∧ 2 * Real.sqrt 30 < 15 :=
  ⟨Real.sqrt_pos.mpr (by norm_num),
    by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30), Real.sqrt_nonneg 30]⟩

private lemma doubleS4_offsets_order :
    0 < doubleS4InnerOffset ∧ doubleS4InnerOffset < doubleS4OuterOffset ∧
      doubleS4OuterOffset < 1 := by
  obtain ⟨_, _⟩ := sqrt30_bounds
  refine ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_⟩
  rw [doubleS4OuterOffset, Real.sqrt_lt' zero_lt_one]; linarith

private lemma doubleS4_offset_poly_zero {s : ℝ}
    (hs : s ^ 2 = (15 + 2 * Real.sqrt 30) / 35 ∨ s ^ 2 = (15 - 2 * Real.sqrt 30) / 35) :
    (Quadrature.shiftedLegendreReal 4).eval ((1 + s) / 2) = 0 := by
  rw [shiftedLegendreReal_four_eval]
  have ha2 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have h1 : (35 * s ^ 2 - 15) ^ 2 = (2 * Real.sqrt 30) ^ 2 := by
    rcases hs with h | h <;> { rw [h]; ring }
  have hrel : 35 * s ^ 4 - 30 * s ^ 2 + 3 = 0 := by nlinarith [ha2]
  calc 1 - 20 * ((1 + s) / 2) + 90 * ((1 + s) / 2) ^ 2 - 140 * ((1 + s) / 2) ^ 3 +
          70 * ((1 + s) / 2) ^ 4
      = (35 * s ^ 4 - 30 * s ^ 2 + 3) / 8 := by ring
    _ = 0 := by rw [hrel, zero_div]

/-- Exact closed-form algebraic nodes of the half-range $4$-point Gauss–Legendre quadrature
`doubleS4HalfRule` on $[0, 1]$. -/
theorem doubleS4HalfRule_nodes_eq :
    doubleS4HalfRule.nodes =
      ![(1 - doubleS4OuterOffset) / 2, (1 - doubleS4InnerOffset) / 2,
        (1 + doubleS4InnerOffset) / 2, (1 + doubleS4OuterOffset) / 2] := by
  let ξ : Fin 4 → ℝ :=
    ![(1 - doubleS4OuterOffset) / 2, (1 - doubleS4InnerOffset) / 2,
      (1 + doubleS4InnerOffset) / 2, (1 + doubleS4OuterOffset) / 2]
  obtain ⟨hI_pos, hIO, _⟩ := doubleS4_offsets_order
  have hmono : StrictMono ξ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (1 - doubleS4OuterOffset) / 2 < (1 - doubleS4InnerOffset) / 2; linarith
    · change (1 - doubleS4InnerOffset) / 2 < (1 + doubleS4InnerOffset) / 2; linarith
    · change (1 + doubleS4InnerOffset) / 2 < (1 + doubleS4OuterOffset) / 2; linarith
  have hro : doubleS4OuterOffset ^ 2 = (15 + 2 * Real.sqrt 30) / 35 :=
    Real.sq_sqrt (by linarith [sqrt30_bounds.1])
  have hri : doubleS4InnerOffset ^ 2 = (15 - 2 * Real.sqrt 30) / 35 :=
    Real.sq_sqrt (by linarith [sqrt30_bounds.2])
  have hroot : ∀ j : Fin 4, (Quadrature.shiftedLegendreReal 4).eval (ξ j) = 0 := fun j ↦ by
    fin_cases j <;>
      first
      | exact doubleS4_offset_poly_zero (s := -doubleS4OuterOffset) (Or.inl (by simpa using hro))
      | exact doubleS4_offset_poly_zero (s := -doubleS4InnerOffset) (Or.inr (by simpa using hri))
      | exact doubleS4_offset_poly_zero (s := doubleS4InnerOffset) (Or.inr hri)
      | exact doubleS4_offset_poly_zero (s := doubleS4OuterOffset) (Or.inl hro)
  rw [doubleS4HalfRule_def, Quadrature.gaussLegendreUnitRule_nodes]
  exact (Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot).symm

/-- Exact closed-form algebraic weights of `doubleS4HalfRule` on $[0, 1]$:
$(18 \mp \sqrt{30}) / 72$. -/
theorem doubleS4HalfRule_weights_eq :
    doubleS4HalfRule.weights =
      ![(18 - Real.sqrt 30) / 72, (18 + Real.sqrt 30) / 72,
        (18 + Real.sqrt 30) / 72, (18 - Real.sqrt 30) / 72] := by
  let w : Fin 4 → ℝ :=
    ![(18 - Real.sqrt 30) / 72, (18 + Real.sqrt 30) / 72,
      (18 + Real.sqrt 30) / 72, (18 - Real.sqrt 30) / 72]
  let Q : Quadrature.UnitRule 4 := ⟨doubleS4HalfRule.nodes, w⟩
  have hro : doubleS4OuterOffset ^ 2 = (15 + 2 * Real.sqrt 30) / 35 :=
    Real.sq_sqrt (by linarith [sqrt30_bounds.1])
  have hri : doubleS4InnerOffset ^ 2 = (15 - 2 * Real.sqrt 30) / 35 :=
    Real.sq_sqrt (by linarith [sqrt30_bounds.2])
  have ha2 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hquad :
      ((18 - Real.sqrt 30) / 72) * doubleS4OuterOffset ^ 2 +
        ((18 + Real.sqrt 30) / 72) * doubleS4InnerOffset ^ 2 = 1 / 6 := by
    rw [hro, hri]; nlinarith [ha2]
  have hQ : Q.IsExactOfDegree 3 := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    simp only [Q, doubleS4HalfRule_nodes_eq, w, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    rcases hcases with rfl | rfl | rfl | rfl
    · ring
    · norm_num; ring
    · norm_num; linarith
    · norm_num; linarith
  have hinj : Function.Injective doubleS4HalfRule.nodes := by
    rw [doubleS4HalfRule_def, Quadrature.gaussLegendreUnitRule_nodes]
    exact Quadrature.injective_gaussLegendreUnitNodes 3
  have hEq : Q = doubleS4HalfRule := by
    rw [doubleS4HalfRule_def, Quadrature.gaussLegendreUnitRule_def]
    exact Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree hinj hQ
  exact (congrArg Quadrature.UnitRule.weights hEq).symm

end DoubleGaussLegendre

/-! ### Uniform Slab Norm, Convergence Rate (Eq. 28), and Contraction Analysis -/

section ConvergenceFunctionalCalculus

/-- Uniform supremum norm $\|f\|_\infty = \sup_{x \in [0, X]} |f(x)|$ on the slab $[0, X]$. -/
noncomputable def slabSupNorm (X : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |f x|) '' Icc 0 X)
lemma slabSupNorm_def (X : ℝ) (f : ℝ → ℝ) :
    slabSupNorm X f = sSup ((fun x ↦ |f x|) '' Icc 0 X) := rfl

private lemma bddAbove_abs_image_of_continuousOn {X : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) : BddAbove ((fun x ↦ |f x|) '' Icc 0 X) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

lemma slabSupNorm_nonneg {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X)) :
    0 ≤ slabSupNorm X f :=
  (abs_nonneg (f 0)).trans (le_csSup (bddAbove_abs_image_of_continuousOn hf)
    ⟨0, left_mem_Icc.mpr hX, rfl⟩)
lemma abs_le_slabSupNorm {X : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X))
    {x : ℝ} (hx : x ∈ Icc 0 X) : |f x| ≤ slabSupNorm X f :=
  le_csSup (bddAbove_abs_image_of_continuousOn hf) ⟨x, hx, rfl⟩
lemma slabSupNorm_le {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Icc 0 X, |f x| ≤ C) : slabSupNorm X f ≤ C := by
  refine csSup_le ⟨|f 0|, 0, left_mem_Icc.mpr hX, rfl⟩ ?_
  rintro y ⟨x, hx, rfl⟩; exact hf x hx
lemma slabSupNorm_eq_zero_iff {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X)) :
    slabSupNorm X f = 0 ↔ ∀ x ∈ Icc 0 X, f x = 0 :=
  ⟨fun h0 x hx ↦ abs_nonpos_iff.mp ((abs_le_slabSupNorm hf hx).trans_eq h0),
   fun hz ↦ le_antisymm (slabSupNorm_le hX fun x hx ↦ by simp [hz x hx])
     (slabSupNorm_nonneg hX hf)⟩
lemma slabSupNorm_pos_of_ne_zero {X : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X))
    {x : ℝ} (hx : x ∈ Icc 0 X) (hfx : f x ≠ 0) : 0 < slabSupNorm X f :=
  lt_of_lt_of_le (abs_pos.mpr hfx) (abs_le_slabSupNorm hf hx)
lemma slabSupNorm_neg (X : ℝ) (f : ℝ → ℝ) :
    slabSupNorm X (fun x ↦ -f x) = slabSupNorm X f := by simp [slabSupNorm_def]
lemma slabSupNorm_add_le {X : ℝ} (hX : 0 ≤ X) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X)) :
    slabSupNorm X (fun x ↦ f x + g x) ≤ slabSupNorm X f + slabSupNorm X g :=
  slabSupNorm_le hX fun x hx ↦ (abs_add_le (f x) (g x)).trans
    (add_le_add (abs_le_slabSupNorm hf hx) (abs_le_slabSupNorm hg hx))
lemma slabSupNorm_sub_le {X : ℝ} (hX : 0 ≤ X) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X)) :
    slabSupNorm X (fun x ↦ f x - g x) ≤ slabSupNorm X f + slabSupNorm X g := by
  have hgn : ContinuousOn (fun x ↦ -g x) (Icc 0 X) := hg.neg
  simpa only [sub_eq_add_neg, slabSupNorm_neg] using slabSupNorm_add_le hX hf hgn
lemma slabSupNorm_smul {X : ℝ} (hX : 0 ≤ X) (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X)) :
    slabSupNorm X (fun x ↦ c * f x) = |c| * slabSupNorm X f := by
  refine le_antisymm (slabSupNorm_le hX fun x hx ↦ ?_) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_slabSupNorm hf hx) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_mul, abs_zero]
      exact slabSupNorm_nonneg hX (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine slabSupNorm_le hX fun x hx ↦ ?_
      rw [le_div_iff₀' hcpos, ← abs_mul]
      exact abs_le_slabSupNorm (continuousOn_const.mul hf) hx

/-- Iteration increment $\Delta f^{(s)} = f^{(s)} - f^{(s - 1)}$ at step $s \ge 1$. -/
def iterIncrement (seq : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) : ℝ := seq s x - seq (s - 1) x
lemma iterIncrement_def (seq : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) :
    iterIncrement seq s x = seq s x - seq (s - 1) x := rfl
@[simp] lemma iterIncrement_succ (seq : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) :
    iterIncrement seq (s + 1) x = seq (s + 1) x - seq s x := rfl
lemma continuousOn_iterIncrement {X : ℝ} {seq : ℕ → ℝ → ℝ}
    (hcont : ∀ s, ContinuousOn (seq s) (Icc 0 X)) (s : ℕ) :
    ContinuousOn (iterIncrement seq s) (Icc 0 X) := (hcont s).sub (hcont (s - 1))

/-- Empirical convergence rate
$\rho^{(s)} = \|\Delta f^{(s)}\|_\infty / \|\Delta f^{(s-1)}\|_\infty$ for $s \ge 2$. -/
noncomputable def empiricalConvRate (X : ℝ) (seq : ℕ → ℝ → ℝ) (s : ℕ) : ℝ :=
  slabSupNorm X (iterIncrement seq s) / slabSupNorm X (iterIncrement seq (s - 1))
lemma empiricalConvRate_def (X : ℝ) (seq : ℕ → ℝ → ℝ) (s : ℕ) :
    empiricalConvRate X seq s =
      slabSupNorm X (iterIncrement seq s) / slabSupNorm X (iterIncrement seq (s - 1)) := rfl

/-- Relative $L^\infty$ stopping criterion
$\|f^{(s)} - f^{(s - 1)}\|_\infty \le \varepsilon \|f^{(s)}\|_\infty$ ($s \ge 1$, $\varepsilon > 0$)
terminating the outer multilevel iteration loop. -/
def meetsStoppingCriterion (X ε : ℝ) (seq : ℕ → ℝ → ℝ) (s : ℕ) : Prop :=
  slabSupNorm X (iterIncrement seq s) ≤ ε * slabSupNorm X (seq s)
lemma meetsStoppingCriterion_def (X ε : ℝ) (seq : ℕ → ℝ → ℝ) (s : ℕ) :
    meetsStoppingCriterion X ε seq s =
      (slabSupNorm X (iterIncrement seq s) ≤ ε * slabSupNorm X (seq s)) := rfl
lemma empiricalConvRate_le_iff {X : ℝ} {seq : ℕ → ℝ → ℝ} {s : ℕ} {ρ : ℝ}
    (hpos : 0 < slabSupNorm X (iterIncrement seq (s - 1))) :
    empiricalConvRate X seq s ≤ ρ ↔
      slabSupNorm X (iterIncrement seq s) ≤ ρ * slabSupNorm X (iterIncrement seq (s - 1)) := by
  rw [empiricalConvRate_def, div_le_iff₀ hpos]

/-- Geometric decay of successive increments under step-wise contraction factor $\rho \ge 0$. -/
theorem slabSupNorm_iterIncrement_le_pow {X ρ : ℝ} {seq : ℕ → ℝ → ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ s ≥ 1,
      slabSupNorm X (iterIncrement seq (s + 1)) ≤ ρ * slabSupNorm X (iterIncrement seq s))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    slabSupNorm X (iterIncrement seq (k + m)) ≤
      ρ ^ m * slabSupNorm X (iterIncrement seq k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc slabSupNorm X (iterIncrement seq (k + (m + 1)))
        = slabSupNorm X (iterIncrement seq ((k + m) + 1)) := by rw [add_assoc]
      _ ≤ ρ * slabSupNorm X (iterIncrement seq (k + m)) := hstep (k + m) (by omega)
      _ ≤ ρ * (ρ ^ m * slabSupNorm X (iterIncrement seq k)) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (m + 1) * slabSupNorm X (iterIncrement seq k) := by rw [pow_succ']; ring

/-- Telescoping bound on the difference between iterates $f^{(k+m)}$ and $f^{(k)}$ ($k \ge 1$)
under contraction factor $\rho \in [0, 1)$. -/
theorem slabSupNorm_sub_le_partial_geometric {X ρ : ℝ} (hX : 0 ≤ X) {seq : ℕ → ℝ → ℝ}
    (hcont : ∀ s, ContinuousOn (seq s) (Icc 0 X)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ s ≥ 1,
      slabSupNorm X (iterIncrement seq (s + 1)) ≤ ρ * slabSupNorm X (iterIncrement seq s))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    slabSupNorm X (fun x ↦ seq (k + m) x - seq k x) ≤
      (ρ / (1 - ρ)) * slabSupNorm X (iterIncrement seq k) := by
  have hsum_id : ∀ (n : ℕ) (x : ℝ), seq (k + n) x - seq k x =
      ∑ i ∈ Finset.range n, iterIncrement seq (k + i + 1) x := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]; simp only [← add_assoc, iterIncrement_succ]; ring
  have hnorm_sum :
      slabSupNorm X (fun x ↦ ∑ i ∈ Finset.range m, iterIncrement seq (k + i + 1) x) ≤
        ∑ i ∈ Finset.range m, slabSupNorm X (iterIncrement seq (k + i + 1)) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (slabSupNorm_eq_zero_iff hX continuousOn_const).mpr (fun _ _ ↦ rfl) |>.le
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have hcd : ContinuousOn (fun x ↦ ∑ i ∈ Finset.range m, iterIncrement seq (k + i + 1) x)
          (Icc 0 X) :=
        continuousOn_finsetSum _ fun i _ ↦ continuousOn_iterIncrement hcont (k + i + 1)
      exact (slabSupNorm_add_le hX hcd (continuousOn_iterIncrement hcont (k + m + 1))).trans
        (add_le_add ih le_rfl)
  have hterm : ∀ i ∈ Finset.range m, slabSupNorm X (iterIncrement seq (k + i + 1)) ≤
      ρ ^ (i + 1) * slabSupNorm X (iterIncrement seq k) := fun i _ ↦ by
    rw [add_assoc]; exact slabSupNorm_iterIncrement_le_pow hρ0 hstep hk (i + 1)
  have hgeom : (∑ i ∈ Finset.range m, ρ ^ (i + 1)) ≤ ρ / (1 - ρ) := by
    have h1 : ∑ i ∈ Finset.range m, ρ ^ (i + 1) = ρ * ∑ i ∈ Finset.range m, ρ ^ i := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    have h2 : ∑ i ∈ Finset.range m, ρ ^ i ≤ (1 - ρ)⁻¹ := by
      have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
      rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos]
      calc 1 - ρ ^ m ≤ 1 := sub_le_self _ (pow_nonneg hρ0 m)
        _ = (1 - ρ)⁻¹ * (1 - ρ) := (inv_mul_cancel₀ hpos.ne').symm
    rw [h1, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 hρ0
  calc slabSupNorm X (fun x ↦ seq (k + m) x - seq k x)
      = slabSupNorm X (fun x ↦ ∑ i ∈ Finset.range m, iterIncrement seq (k + i + 1) x) := by
        rw [funext (hsum_id m)]
    _ ≤ ∑ i ∈ Finset.range m, slabSupNorm X (iterIncrement seq (k + i + 1)) := hnorm_sum
    _ ≤ ∑ i ∈ Finset.range m, ρ ^ (i + 1) * slabSupNorm X (iterIncrement seq k) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range m, ρ ^ (i + 1)) * slabSupNorm X (iterIncrement seq k) := by
        rw [← Finset.sum_mul]
    _ ≤ (ρ / (1 - ρ)) * slabSupNorm X (iterIncrement seq k) :=
        mul_le_mul_of_nonneg_right hgeom
          (slabSupNorm_nonneg hX (continuousOn_iterIncrement hcont k))

private noncomputable def toBoundedSlab {X : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) : (Icc (0 : ℝ) X) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ f x.1, continuousOn_iff_continuous_domRestrict.mp hf⟩
private lemma toBoundedSlab_apply {X : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 X))
    (x : Icc (0 : ℝ) X) : toBoundedSlab hf x = f x.1 := rfl
private lemma norm_toBoundedSlab {X : ℝ} (hX : 0 ≤ X) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) : ‖toBoundedSlab hf‖ = slabSupNorm X f := by
  refine le_antisymm ?_ (slabSupNorm_le hX fun x hx ↦ ?_)
  · rw [BoundedContinuousFunction.norm_le (slabSupNorm_nonneg hX hf)]
    intro x; rw [toBoundedSlab_apply, Real.norm_eq_abs]; exact abs_le_slabSupNorm hf x.2
  · simpa [toBoundedSlab_apply, Real.norm_eq_abs] using (toBoundedSlab hf).norm_coe_le_norm ⟨x, hx⟩
private lemma dist_toBoundedSlab {X : ℝ} (hX : 0 ≤ X) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X)) :
    dist (toBoundedSlab hf) (toBoundedSlab hg) = slabSupNorm X (fun x ↦ f x - g x) := by
  rw [dist_eq_norm]
  have hsub : toBoundedSlab hf - toBoundedSlab hg = toBoundedSlab (hf.sub hg) := by
    ext x; simp [toBoundedSlab_apply]
  rw [hsub]; exact norm_toBoundedSlab hX (hf.sub hg)

/-- **Banach-space uniform convergence under contraction**: if $f^{(s)} \in C([0, X])$ satisfies
$\|\Delta f^{(s+1)}\|_\infty \le \rho \|\Delta f^{(s)}\|_\infty$ for all $s \ge 1$ with
$0 \le \rho < 1$, then $f^{(s)}$ converges uniformly on $[0, X]$ to a unique continuous limit
$f_{\lim}$ satisfying the a posteriori error bound
$\|f^{(k)} - f_{\lim}\|_\infty \le \frac{\rho}{1 - \rho} \|\Delta f^{(k)}\|_\infty$ for all
$k \ge 1$. -/
theorem uniform_converge_of_contraction {X ρ : ℝ} (hX : 0 ≤ X) {seq : ℕ → ℝ → ℝ}
    (hcont : ∀ s, ContinuousOn (seq s) (Icc 0 X)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ s ≥ 1,
      slabSupNorm X (iterIncrement seq (s + 1)) ≤ ρ * slabSupNorm X (iterIncrement seq s)) :
    ∃ f_lim : ℝ → ℝ, ContinuousOn f_lim (Icc 0 X) ∧
      TendstoUniformlyOn seq f_lim atTop (Icc 0 X) ∧
      Tendsto (fun s ↦ slabSupNorm X (fun x ↦ seq s x - f_lim x)) atTop (𝓝 0) ∧
      (∀ k ≥ 1, slabSupNorm X (fun x ↦ seq k x - f_lim x) ≤
        (ρ / (1 - ρ)) * slabSupNorm X (iterIncrement seq k)) ∧
      (∀ g_lim : ℝ → ℝ, TendstoUniformlyOn seq g_lim atTop (Icc 0 X) →
        ∀ x ∈ Icc 0 X, g_lim x = f_lim x) := by
  let F : ℕ → (Icc (0 : ℝ) X) →ᵇ ℝ := fun s ↦ toBoundedSlab (hcont s)
  let G : ℕ → (Icc (0 : ℝ) X) →ᵇ ℝ := fun m ↦ F (m + 1)
  have hG_step : ∀ m : ℕ,
      dist (G m) (G (m + 1)) ≤ (ρ * slabSupNorm X (iterIncrement seq 1)) * ρ ^ m := fun m ↦ by
    rw [dist_comm, dist_toBoundedSlab hX (hcont (m + 1 + 1)) (hcont (m + 1))]
    have hpow := slabSupNorm_iterIncrement_le_pow hρ0 hstep (k := 1) le_rfl (m + 1)
    have hpow_eq : ρ ^ (m + 1) * slabSupNorm X (iterIncrement seq 1) =
        (ρ * slabSupNorm X (iterIncrement seq 1)) * ρ ^ m := by rw [pow_succ]; ring
    have heq : (fun x ↦ seq (m + 1 + 1) x - seq (m + 1) x) =
        iterIncrement seq (1 + (m + 1)) := by
      ext x; rw [show 1 + (m + 1) = m + 1 + 1 by omega, iterIncrement_succ]
    rw [heq]; exact hpow.trans_eq hpow_eq
  obtain ⟨F_lim, hF_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ _ hρ1 hG_step)
  have hF_tendsto : Tendsto F atTop (𝓝 F_lim) := by
    simpa [G, Function.comp_def] using
      (tendsto_add_atTop_iff_nat (f := F) (l := 𝓝 F_lim) 1).mp hF_lim
  let f_lim : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc 0 X then F_lim ⟨x, hx⟩ else 0
  have hf_cont : ContinuousOn f_lim (Icc 0 X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Icc 0 X).domRestrict f_lim = fun x : Icc 0 X ↦ F_lim x := by
      ext x; simp only [Set.domRestrict_apply, f_lim, x.2, ↓reduceDIte]
    rw [hres]; exact F_lim.continuous
  have hf_b : toBoundedSlab hf_cont = F_lim := by
    ext x; simp only [toBoundedSlab_apply, f_lim, x.2, ↓reduceDIte]
  have hnorm_tendsto :
      Tendsto (fun s ↦ slabSupNorm X (fun x ↦ seq s x - f_lim x)) atTop (𝓝 0) := by
    have hdist : (fun s ↦ slabSupNorm X (fun x ↦ seq s x - f_lim x)) =
        fun s ↦ dist (F s) F_lim := by
      ext s; rw [← hf_b, dist_toBoundedSlab hX (hcont s) hf_cont]
    rw [hdist]; exact tendsto_iff_dist_tendsto_zero.mp hF_tendsto
  have h_unif : TendstoUniformlyOn seq f_lim atTop (Icc 0 X) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_tendsto ε hε
    refine eventually_atTop.mpr ⟨N, fun s hs x hx ↦ ?_⟩
    have h1 := abs_le_slabSupNorm ((hcont s).sub hf_cont) hx
    have hnonneg : 0 ≤ slabSupNorm X (fun y ↦ seq s y - f_lim y) :=
      slabSupNorm_nonneg hX ((hcont s).sub hf_cont)
    have h2 : slabSupNorm X (fun y ↦ seq s y - f_lim y) < ε := by
      have hN' := hN s hs
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hN'
    simpa [Real.dist_eq, dist_comm] using h1.trans_lt h2
  have hapost : ∀ k ≥ 1, slabSupNorm X (fun x ↦ seq k x - f_lim x) ≤
      (ρ / (1 - ρ)) * slabSupNorm X (iterIncrement seq k) := fun k hk ↦ by
    let H : ℕ → (Icc (0 : ℝ) X) →ᵇ ℝ := fun m ↦ F (k + m)
    have hH_tendsto : Tendsto H atTop (𝓝 F_lim) := by
      simpa only [H, add_comm k] using
        (tendsto_add_atTop_iff_nat (f := F) (l := 𝓝 F_lim) k).mpr hF_tendsto
    have hH_step : ∀ m : ℕ,
        dist (H m) (H (m + 1)) ≤ (ρ * slabSupNorm X (iterIncrement seq k)) * ρ ^ m := fun m ↦ by
      rw [dist_comm, dist_toBoundedSlab hX (hcont (k + (m + 1))) (hcont (k + m))]
      have hpow := slabSupNorm_iterIncrement_le_pow hρ0 hstep hk (m + 1)
      have hpow_eq : ρ ^ (m + 1) * slabSupNorm X (iterIncrement seq k) =
          (ρ * slabSupNorm X (iterIncrement seq k)) * ρ ^ m := by rw [pow_succ]; ring
      have heq : (fun x ↦ seq (k + (m + 1)) x - seq (k + m) x) =
          iterIncrement seq (k + (m + 1)) := by
        ext x; rw [show k + (m + 1) = (k + m) + 1 by omega, iterIncrement_succ]
      rw [heq]; exact hpow.trans_eq hpow_eq
    have hdist0 :=
      dist_le_of_le_geometric_of_tendsto₀ ρ (ρ * slabSupNorm X (iterIncrement seq k)) hρ1 hH_step
        hH_tendsto
    have hdist_eq : dist (H 0) F_lim = slabSupNorm X (fun x ↦ seq k x - f_lim x) := by
      simp only [H, add_zero, ← hf_b]; exact dist_toBoundedSlab hX (hcont k) hf_cont
    rw [hdist_eq, mul_div_right_comm] at hdist0; exact hdist0
  exact ⟨f_lim, hf_cont, h_unif, hnorm_tendsto, hapost, fun g_lim hg_unif x hx ↦
    tendsto_nhds_unique (hg_unif.tendsto_at hx) (h_unif.tendsto_at hx)⟩

/-- Uniform convergence and a posteriori error estimate directly from the empirical convergence
rate $\rho^{(s)}$ when increments stay nonzero and $\rho^{(s)} \le \rho < 1$. -/
theorem uniform_converge_of_empiricalConvRate {X ρ : ℝ} (hX : 0 ≤ X) {seq : ℕ → ℝ → ℝ}
    (hcont : ∀ s, ContinuousOn (seq s) (Icc 0 X)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hinc_pos : ∀ s ≥ 1, 0 < slabSupNorm X (iterIncrement seq s))
    (hrate : ∀ s ≥ 2, empiricalConvRate X seq s ≤ ρ) :
    ∃ f_lim : ℝ → ℝ, ContinuousOn f_lim (Icc 0 X) ∧
      TendstoUniformlyOn seq f_lim atTop (Icc 0 X) ∧
      (∀ k ≥ 1, slabSupNorm X (fun x ↦ seq k x - f_lim x) ≤
        (ρ / (1 - ρ)) * slabSupNorm X (iterIncrement seq k)) := by
  have hstep : ∀ s ≥ 1,
      slabSupNorm X (iterIncrement seq (s + 1)) ≤ ρ * slabSupNorm X (iterIncrement seq s) := by
    intro s hs
    have hr := hrate (s + 1) (by omega)
    rw [empiricalConvRate_def, show s + 1 - 1 = s by omega, div_le_iff₀ (hinc_pos s hs)] at hr
    exact hr
  obtain ⟨f_lim, hf_cont, h_unif, _, hapost, _⟩ :=
    uniform_converge_of_contraction hX hcont hρ0 hρ1 hstep
  exact ⟨f_lim, hf_cont, h_unif, hapost⟩

/-- **Finite-step termination of the multilevel stopping criterion**: under uniform contraction
$\rho \in [0, 1)$, for every relative tolerance $\varepsilon > 0$ and nonvanishing limit
$f_{\lim}$ on $[0, X]$, the stopping criterion
$\|f^{(s)} - f^{(s-1)}\|_\infty \le \varepsilon \|f^{(s)}\|_\infty$ holds for all sufficiently
large $s$. -/
theorem meetsStoppingCriterion_eventually {X ρ ε : ℝ} (hX : 0 ≤ X) {seq : ℕ → ℝ → ℝ}
    (hcont : ∀ s, ContinuousOn (seq s) (Icc 0 X)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ s ≥ 1,
      slabSupNorm X (iterIncrement seq (s + 1)) ≤ ρ * slabSupNorm X (iterIncrement seq s))
    (hε : 0 < ε)
    (hnontriv : ∀ f_lim : ℝ → ℝ, TendstoUniformlyOn seq f_lim atTop (Icc 0 X) →
      ∃ x ∈ Icc 0 X, f_lim x ≠ 0) :
    ∃ S ≥ 1, ∀ s ≥ S, meetsStoppingCriterion X ε seq s := by
  obtain ⟨f_lim, hf_cont, h_unif, hnorm_tendsto, _, _⟩ :=
    uniform_converge_of_contraction hX hcont hρ0 hρ1 hstep
  obtain ⟨x₀, hx₀, hfx₀⟩ := hnontriv f_lim h_unif
  have hlim_pos : 0 < slabSupNorm X f_lim := slabSupNorm_pos_of_ne_zero hf_cont hx₀ hfx₀
  have hnorm_lim : Tendsto (fun s ↦ slabSupNorm X (seq s)) atTop (𝓝 (slabSupNorm X f_lim)) := by
    have hF : Tendsto (fun s ↦ toBoundedSlab (hcont s)) atTop (𝓝 (toBoundedSlab hf_cont)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hd : (fun s ↦ dist (toBoundedSlab (hcont s)) (toBoundedSlab hf_cont)) =
          fun s ↦ slabSupNorm X (fun x ↦ seq s x - f_lim x) :=
        funext fun s ↦ dist_toBoundedSlab hX (hcont s) hf_cont
      rwa [hd]
    have hN := hF.norm
    rw [norm_toBoundedSlab hX hf_cont] at hN
    exact hN.congr fun s ↦ norm_toBoundedSlab hX (hcont s)
  have hinc_tendsto : Tendsto (fun s ↦ slabSupNorm X (iterIncrement seq s)) atTop (𝓝 0) := by
    have htri : ∀ s ≥ 1, slabSupNorm X (iterIncrement seq s) ≤
        slabSupNorm X (fun x ↦ seq s x - f_lim x) +
          slabSupNorm X (fun x ↦ seq (s - 1) x - f_lim x) := fun s _ ↦ by
      have hfun : iterIncrement seq s =
          fun x ↦ (seq s x - f_lim x) - (seq (s - 1) x - f_lim x) := by
        ext x; simp [iterIncrement_def]
      rw [hfun]; exact slabSupNorm_sub_le hX ((hcont s).sub hf_cont) ((hcont (s - 1)).sub hf_cont)
    have hprev : Tendsto (fun s ↦ slabSupNorm X (fun x ↦ seq (s - 1) x - f_lim x)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hnorm_tendsto ⊢
      intro δ hδ; obtain ⟨N, hN⟩ := hnorm_tendsto δ hδ
      exact ⟨N + 1, fun s hs ↦ hN (s - 1) (by omega)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hnorm_tendsto.add hprev)
      (Eventually.of_forall fun s ↦ slabSupNorm_nonneg hX (continuousOn_iterIncrement hcont s))
      (eventually_atTop.mpr ⟨1, htri⟩)
  have hdiff_tendsto :
      Tendsto (fun s ↦ ε * slabSupNorm X (seq s) - slabSupNorm X (iterIncrement seq s))
        atTop (𝓝 (ε * slabSupNorm X f_lim)) := by
    simpa using (tendsto_const_nhds.mul hnorm_lim).sub hinc_tendsto
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hdiff_tendsto.eventually (Ici_mem_nhds (mul_pos hε hlim_pos)))
  exact ⟨max S₀ 1, le_max_right _ _, fun s hs ↦
    sub_nonneg.mp (hS₀ s (le_trans (le_max_left _ _) hs))⟩

/-- **Ensemble-to-material increment bound**: at every iteration $s \ge 1$, the $L^\infty$ norm of
the total ensemble-averaged scalar flux increment $\Delta \langle \phi \rangle^{(s)}$ is bounded by
the Markov ensemble average
$p_1 \|\Delta \phi_1^{(s)}\|_\infty + p_2 \|\Delta \phi_2^{(s)}\|_\infty$ of the material scalar
flux increments. -/
theorem slabSupNorm_ensembleAvg_iterIncrement_le (M : BinaryStochasticMedium)
    (φSeq : ℕ → BinaryMaterial → ℝ → ℝ)
    (hcont : ∀ s ℓ, ContinuousOn (φSeq s ℓ) (Icc 0 M.slabWidth)) (s : ℕ) :
    slabSupNorm M.slabWidth (iterIncrement (fun k ↦ M.ensembleAvgSpatial (φSeq k)) s) ≤
      M.ensembleAvg (fun ℓ ↦ slabSupNorm M.slabWidth (iterIncrement (fun k ↦ φSeq k ℓ) s)) := by
  have hX : 0 ≤ M.slabWidth := M.slabWidth_pos.le
  have hinc : ∀ ℓ, ContinuousOn (iterIncrement (fun k ↦ φSeq k ℓ) s) (Icc 0 M.slabWidth) :=
    fun ℓ ↦ (hcont s ℓ).sub (hcont (s - 1) ℓ)
  refine slabSupNorm_le hX fun x hx ↦ ?_
  have hlin : iterIncrement (fun k ↦ M.ensembleAvgSpatial (φSeq k)) s x =
      M.prob .mat1 * iterIncrement (fun k ↦ φSeq k .mat1) s x +
        M.prob .mat2 * iterIncrement (fun k ↦ φSeq k .mat2) s x := by
    simp only [iterIncrement_def, BinaryStochasticMedium.ensembleAvgSpatial_def]; ring
  have hmat : ∀ ℓ, |M.prob ℓ * iterIncrement (fun k ↦ φSeq k ℓ) s x| ≤
      M.prob ℓ * slabSupNorm M.slabWidth (iterIncrement (fun k ↦ φSeq k ℓ) s) := fun ℓ ↦ by
    rw [abs_mul, abs_of_nonneg (M.prob_nonneg ℓ)]
    exact mul_le_mul_of_nonneg_left (abs_le_slabSupNorm (hinc ℓ) hx) (M.prob_nonneg ℓ)
  rw [hlin, M.ensembleAvg_def]
  exact (abs_add_le _ _).trans (add_le_add (hmat .mat1) (hmat .mat2))

end ConvergenceFunctionalCalculus

end Papers.arxiv_2104_01141
