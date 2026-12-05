module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.Defs

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Chemical reaction networks, tau-leap moments, and concrete model systems

This file proves the drift-noise decomposition, linear conservation laws, and independent
Poisson-product moment identities for one tau-leap step (Section 2, ``), the
drift, derivative, compensated-noise variance, detailed-balance identity, and stationary moment
identities for the reversible isomerization test system (Section 4, ``,
``), and defines the concrete chemical reaction networks and stoichiometric
conservation laws from Example 2.1 (``) and Section 5 of `arXiv:2106.09339v1`.

Shared core types and definitions (`ChemicalReactionNetwork`, `drift`, `compensatedNoise`,
`tauLeapStep`, `poissonCountsMeasure`, `reversibleIsomerizationNetwork`, `stationaryMeasure`, etc.)
live in `Papers.arxiv_2106_09339.Defs`. All results in this module are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_09339.ChemicalReactionNetwork.totalPropensity`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.totalPropensity_def`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.tauLeapStep_eq_drift_add_noise`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.sum_mul_drift_eq_zero`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.sum_mul_compensatedNoise_eq_zero`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.sum_mul_tauLeapStep_eq`: total propensity,
  drift-noise decomposition, and linear stoichiometric conservation laws for tau-leap steps.
* `Papers.arxiv_2106_09339.ChemicalReactionNetwork.integral_compensatedNoise_coord_eq_zero`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.variance_compensatedNoise_coord_eq`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.integral_tauLeapStep_coord_eq`,
  `Papers.arxiv_2106_09339.ChemicalReactionNetwork.variance_tauLeapStep_coord_eq`: exact mean
  and variance identities under the independent Poisson product measure.
* `Papers.arxiv_2106_09339.reversibleIsomerizationNetwork_drift_eq`,
  `Papers.arxiv_2106_09339.hasDerivAt_reversibleIsomerizationDrift`,
  `Papers.arxiv_2106_09339.reversibleIsomerizationNetwork_compensatedNoise_eq`,
  `Papers.arxiv_2106_09339.reversibleIsomerizationNetwork_variance_compensatedNoise_eq`,
  `Papers.arxiv_2106_09339.stationary_detailed_balance`,
  `Papers.arxiv_2106_09339.integral_id_stationaryMeasure`,
  `Papers.arxiv_2106_09339.variance_id_stationaryMeasure`: reversible isomerization dynamics,
  detailed balance, and stationary binomial moments.
* `Papers.arxiv_2106_09339.homodimerPropensity`, `Papers.arxiv_2106_09339.homotrimerPropensity`,
  `Papers.arxiv_2106_09339.michaelisMentenNetwork`, `Papers.arxiv_2106_09339.schloglNetwork`,
  `Papers.arxiv_2106_09339.nonlinearReversibleNetwork`,
  `Papers.arxiv_2106_09339.geneticFeedbackNetwork`: concrete networks and conservation laws.

## Source correspondence

* Section 2 (``, ``, ``,
  ``, ``): `totalPropensity`, `totalPropensity_def`,
  `tauLeapStep_eq_drift_add_noise`, `sum_mul_drift_eq_zero`, `sum_mul_compensatedNoise_eq_zero`,
  `sum_mul_tauLeapStep_eq`, `integral_compensatedNoise_coord_eq_zero`,
  `variance_compensatedNoise_coord_eq`, `integral_tauLeapStep_coord_eq`,
  `variance_tauLeapStep_coord_eq`.
* Example 2.1 (``, ``): `michaelisMentenNetwork`, `homodimerPropensity`,
  `homotrimerPropensity`, and enzyme/substrate conservation laws.
* Section 4 (``, ``, ``,
  ``): `reversibleIsomerizationNetwork_drift_eq`,
  `hasDerivAt_reversibleIsomerizationDrift`, `reversibleIsomerizationNetwork_compensatedNoise_eq`,
  `reversibleIsomerizationNetwork_variance_compensatedNoise_eq`, `stationary_detailed_balance`,
  `integral_id_stationaryMeasure`, `variance_id_stationaryMeasure`, `integral_of_hasLaw_stationary`,
  `variance_of_hasLaw_stationary`, `stationaryMean_c2_zero`, `stationaryVariance_c2_zero`.
* Section 5 (``, ``, ``):
  `schloglNetwork`, `nonlinearReversibleNetwork`, `geneticFeedbackNetwork`, and their
  stoichiometric conservation laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2106_09339

/-! ### General chemical reaction networks and one-step tau-leap -/

namespace ChemicalReactionNetwork

variable {N M : ℕ}

/-- Decomposition of the tau-leap step into drift and compensated noise:
`tauLeapStep x τ counts = x + τ • drift x + compensatedNoise x τ counts`. -/
theorem tauLeapStep_eq_drift_add_noise (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ)
    (τ : ℝ) (counts : Fin M → ℕ) :
    net.tauLeapStep x τ counts = x + τ • net.drift x + net.compensatedNoise x τ counts := by
  ext i
  simp only [tauLeapStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, drift_apply,
    compensatedNoise_apply, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A weight vector orthogonal to every stoichiometric vector is orthogonal to the drift. -/
theorem sum_mul_drift_eq_zero (net : ChemicalReactionNetwork N M) (w : Fin N → ℝ)
    (hw : ∀ j : Fin M, ∑ i : Fin N, w i * net.stoich j i = 0) (x : Fin N → ℝ) :
    ∑ i : Fin N, w i * net.drift x i = 0 := by
  calc
    ∑ i : Fin N, w i * net.drift x i
      = ∑ i : Fin N, ∑ j : Fin M, net.propensity j x * (w i * net.stoich j i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [drift_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin M, net.propensity j x * ∑ i : Fin N, w i * net.stoich j i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = 0 := by simp [hw]

/-- A weight vector orthogonal to every stoichiometric vector is orthogonal to the compensated
noise for any reaction counts. -/
theorem sum_mul_compensatedNoise_eq_zero (net : ChemicalReactionNetwork N M) (w : Fin N → ℝ)
    (hw : ∀ j : Fin M, ∑ i : Fin N, w i * net.stoich j i = 0) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) :
    ∑ i : Fin N, w i * net.compensatedNoise x τ counts i = 0 := by
  calc
    ∑ i : Fin N, w i * net.compensatedNoise x τ counts i
      = ∑ i : Fin N, ∑ j : Fin M,
          ((counts j : ℝ) - net.propensity j x * τ) * (w i * net.stoich j i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [compensatedNoise_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin M,
          ((counts j : ℝ) - net.propensity j x * τ) * ∑ i : Fin N, w i * net.stoich j i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = 0 := by simp [hw]

/-- A weight vector orthogonal to every stoichiometric vector defines a linear invariant conserved
by every tau-leap step. -/
theorem sum_mul_tauLeapStep_eq (net : ChemicalReactionNetwork N M) (w : Fin N → ℝ)
    (hw : ∀ j : Fin M, ∑ i : Fin N, w i * net.stoich j i = 0) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) :
    ∑ i : Fin N, w i * net.tauLeapStep x τ counts i = ∑ i : Fin N, w i * x i := by
  have hdecomp : ∀ i : Fin N, w i * net.tauLeapStep x τ counts i =
      w i * x i + τ * (w i * net.drift x i) + w i * net.compensatedNoise x τ counts i := fun i ↦ by
    rw [tauLeapStep_eq_drift_add_noise]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [net.sum_mul_drift_eq_zero w hw x, net.sum_mul_compensatedNoise_eq_zero w hw x τ counts]
  ring

private theorem memLp_natCast_eval_poissonCountsMeasure (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (j : Fin M) :
    MemLp (fun counts : Fin M → ℕ ↦ (counts j : ℝ)) 2 (net.poissonCountsMeasure x τ) := by
  let r : Fin M → ℝ≥0 := fun k ↦ Real.toNNReal (net.propensity k x * τ)
  have hmp : MeasurePreserving (Function.eval j) (net.poissonCountsMeasure x τ)
      (ProbabilityTheory.poissonMeasure (r j)) := by
    rw [poissonCountsMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun k ↦ ProbabilityTheory.poissonMeasure (r k)) j
  have hmemCast : MemLp id 2 ((ProbabilityTheory.poissonMeasure (r j)).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r j) 2
  have hmemNat : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (ProbabilityTheory.poissonMeasure (r j)) := by
    have hcomp := (memLp_map_measure_iff hmemCast.aestronglyMeasurable
      (Measurable.of_discrete.aemeasurable)).1 hmemCast
    simpa [Function.comp_def] using hcomp
  exact hmemNat.comp_measurePreserving hmp

private theorem hasLaw_natCast_eval_poissonCountsMeasure (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (j : Fin M) :
    HasLaw (fun counts : Fin M → ℕ ↦ (counts j : ℝ))
      ((ProbabilityTheory.poissonMeasure (Real.toNNReal (net.propensity j x * τ))).map
        (Nat.cast : ℕ → ℝ))
      (net.poissonCountsMeasure x τ) := by
  let r : Fin M → ℝ≥0 := fun k ↦ Real.toNNReal (net.propensity k x * τ)
  have hmp : MeasurePreserving (Function.eval j) (net.poissonCountsMeasure x τ)
      (ProbabilityTheory.poissonMeasure (r j)) := by
    rw [poissonCountsMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun k ↦ ProbabilityTheory.poissonMeasure (r k)) j
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.poissonMeasure (r j)).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.poissonMeasure (r j)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa [Function.comp_def] using hcast.comp hmp.hasLaw

private theorem integral_natCast_eval_poissonCountsMeasure (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (j : Fin M) :
    ∫ counts, (counts j : ℝ) ∂(net.poissonCountsMeasure x τ) =
      (Real.toNNReal (net.propensity j x * τ) : ℝ) := by
  rw [(net.hasLaw_natCast_eval_poissonCountsMeasure x τ j).integral_eq]
  exact TauCeti.Probability.integral_id_map_cast_poissonMeasure _

private theorem variance_natCast_eval_poissonCountsMeasure (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (j : Fin M) :
    ProbabilityTheory.variance (fun counts : Fin M → ℕ ↦ (counts j : ℝ))
      (net.poissonCountsMeasure x τ) =
      (Real.toNNReal (net.propensity j x * τ) : ℝ) := by
  rw [(net.hasLaw_natCast_eval_poissonCountsMeasure x τ j).variance_eq]
  exact TauCeti.Probability.variance_id_map_cast_poissonMeasure _

/-- Each coordinate of the compensated noise has expectation zero under the independent Poisson
product measure whenever all reaction rates `a_j(x) * τ` are nonnegative. -/
theorem integral_compensatedNoise_coord_eq_zero (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (hnonneg : ∀ j : Fin M, 0 ≤ net.propensity j x * τ) (i : Fin N) :
    ∫ counts, net.compensatedNoise x τ counts i ∂(net.poissonCountsMeasure x τ) = 0 := by
  simp_rw [compensatedNoise_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun counts : Fin M → ℕ ↦
        ((counts j : ℝ) - net.propensity j x * τ) * net.stoich j i)
        (net.poissonCountsMeasure x τ) := fun j _ ↦
    (((net.memLp_natCast_eval_poissonCountsMeasure x τ j).integrable one_le_two).sub
      (integrable_const _)).mul_const _
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_mul_const, integral_sub
    ((net.memLp_natCast_eval_poissonCountsMeasure x τ j).integrable one_le_two)
    (integrable_const _),
    net.integral_natCast_eval_poissonCountsMeasure x τ j,
    integral_const, probReal_univ, one_smul, Real.coe_toNNReal _ (hnonneg j), sub_self, zero_mul]

/-- Each coordinate of the compensated noise has variance `∑_j ν_{j,i}^2 * (a_j(x) * τ)` under the
independent Poisson product measure whenever all reaction rates `a_j(x) * τ` are nonnegative. -/
theorem variance_compensatedNoise_coord_eq (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (hnonneg : ∀ j : Fin M, 0 ≤ net.propensity j x * τ) (i : Fin N) :
    ProbabilityTheory.variance (fun counts ↦ net.compensatedNoise x τ counts i)
      (net.poissonCountsMeasure x τ) =
      ∑ j : Fin M, net.stoich j i ^ 2 * (net.propensity j x * τ) := by
  let c : ℝ := ∑ j : Fin M, net.propensity j x * τ * net.stoich j i
  have hshift : (fun counts : Fin M → ℕ ↦ net.compensatedNoise x τ counts i) =
      fun counts ↦ (∑ j : Fin M, net.stoich j i * (counts j : ℝ)) - c := by
    funext counts
    simp only [compensatedNoise_apply, c, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmeas :
      AEStronglyMeasurable (fun counts : Fin M → ℕ ↦ ∑ j : Fin M, net.stoich j i * (counts j : ℝ))
        (net.poissonCountsMeasure x τ) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((net.memLp_natCast_eval_poissonCountsMeasure x τ j).const_mul _).aestronglyMeasurable
  rw [hshift, ProbabilityTheory.variance_sub_const hmeas]
  have hindep :
      Pairwise fun j k : Fin M ↦
        IndepFun (fun counts : Fin M → ℕ ↦ (counts j : ℝ))
          (fun counts : Fin M → ℕ ↦ (counts k : ℝ)) (net.poissonCountsMeasure x τ) := by
    have hiIndep :
        iIndepFun (fun (j : Fin M) (counts : Fin M → ℕ) ↦ counts j)
          (net.poissonCountsMeasure x τ) := by
      rw [poissonCountsMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
    exact fun j k hjk ↦ (hiIndep.indepFun hjk).comp Measurable.of_discrete Measurable.of_discrete
  rw [TauCeti.Probability.variance_weighted_coordinate_sum (fun j ↦ net.stoich j i)
    (fun j ↦ net.memLp_natCast_eval_poissonCountsMeasure x τ j) hindep]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [net.variance_natCast_eval_poissonCountsMeasure x τ j, Real.coe_toNNReal _ (hnonneg j)]

/-- Each coordinate of one tau-leap step has expectation `x i + τ * drift x i` under the
independent Poisson product measure whenever all reaction rates `a_j(x) * τ` are nonnegative. -/
theorem integral_tauLeapStep_coord_eq (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (hnonneg : ∀ j : Fin M, 0 ≤ net.propensity j x * τ) (i : Fin N) :
    ∫ counts, net.tauLeapStep x τ counts i ∂(net.poissonCountsMeasure x τ) =
      x i + τ * net.drift x i := by
  have heq : (fun counts : Fin M → ℕ ↦ net.tauLeapStep x τ counts i) =
      fun counts ↦ (x i + τ * net.drift x i) + net.compensatedNoise x τ counts i := by
    funext counts
    rw [tauLeapStep_eq_drift_add_noise]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hintNoise :
      Integrable (fun counts : Fin M → ℕ ↦ net.compensatedNoise x τ counts i)
        (net.poissonCountsMeasure x τ) := by
    simp_rw [compensatedNoise_apply]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((net.memLp_natCast_eval_poissonCountsMeasure x τ j).integrable one_le_two).sub
      (integrable_const _)).mul_const _
  rw [heq, integral_add (integrable_const _) hintNoise, integral_const, probReal_univ, one_smul,
    net.integral_compensatedNoise_coord_eq_zero x τ hnonneg i, add_zero]

/-- Total propensity `a₀(x) = ∑_j a_j(x)` governing the SSA waiting-time rate. -/
def totalPropensity (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin M, net.propensity j x

theorem totalPropensity_def (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) :
    net.totalPropensity x = ∑ j : Fin M, net.propensity j x := by rfl

/-- Each coordinate of one tau-leap step has variance `∑_j ν_{j,i}^2 * (a_j(x) * τ)` under the
independent Poisson product measure whenever all reaction rates `a_j(x) * τ` are nonnegative. -/
theorem variance_tauLeapStep_coord_eq (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) (hnonneg : ∀ j : Fin M, 0 ≤ net.propensity j x * τ)
    (i : Fin N) :
    ProbabilityTheory.variance (fun counts ↦ net.tauLeapStep x τ counts i)
      (net.poissonCountsMeasure x τ) =
      ∑ j : Fin M, net.stoich j i ^ 2 * (net.propensity j x * τ) := by
  have heq : (fun counts ↦ net.tauLeapStep x τ counts i) =
      fun counts ↦ (x i + τ * net.drift x i) + net.compensatedNoise x τ counts i := by
    funext counts; rw [tauLeapStep_eq_drift_add_noise]; simp only [Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun counts ↦ net.compensatedNoise x τ counts i)
      (net.poissonCountsMeasure x τ) := by
    simp_rw [compensatedNoise_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((net.memLp_natCast_eval_poissonCountsMeasure x τ j).aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul_const _
  rw [heq, ProbabilityTheory.variance_const_add hmeas,
    net.variance_compensatedNoise_coord_eq x τ hnonneg i]

end ChemicalReactionNetwork

/-! ### Reversible isomerization test system and stationary binomial distribution -/

/-- The network drift of the reversible isomerization system agrees with its scalar drift
`-(c₁ + c₂) * x + c₂ * XT`. -/
theorem reversibleIsomerizationNetwork_drift_eq (c₁ c₂ XT x : ℝ) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).drift (fun _ ↦ x) 0 =
      reversibleIsomerizationDrift c₁ c₂ XT x := by
  simp only [ChemicalReactionNetwork.drift_apply, Fin.sum_univ_two,
    reversibleIsomerizationNetwork_propensity_zero, reversibleIsomerizationNetwork_propensity_one,
    reversibleIsomerizationNetwork_stoich_zero, reversibleIsomerizationNetwork_stoich_one,
    reversibleIsomerizationDrift_def]
  ring

/-- The derivative of the reversible isomerization drift is the stiffness eigenvalue
`λ = -(c₁ + c₂)`. -/
theorem hasDerivAt_reversibleIsomerizationDrift (c₁ c₂ XT x : ℝ) :
    HasDerivAt (reversibleIsomerizationDrift c₁ c₂ XT) (reversibleIsomerizationLambda c₁ c₂) x := by
  have hfun : reversibleIsomerizationDrift c₁ c₂ XT = fun y : ℝ ↦ -(c₁ + c₂) * y + c₂ * XT :=
    funext fun y ↦ reversibleIsomerizationDrift_def c₁ c₂ XT y
  rw [hfun, reversibleIsomerizationLambda_def]
  simpa only [id_eq, mul_one] using
    ((hasDerivAt_id x).const_mul (-(c₁ + c₂))).add_const (c₂ * XT)

/-- The compensated noise of the reversible isomerization network equals `N₂(x, τ) - N₁(x, τ)`,
where `N₁ = counts 0 - c₁ * x * τ` and `N₂ = counts 1 - c₂ * (XT - x) * τ`. -/
theorem reversibleIsomerizationNetwork_compensatedNoise_eq (c₁ c₂ XT x τ : ℝ)
    (counts : Fin 2 → ℕ) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).compensatedNoise (fun _ ↦ x) τ counts 0 =
      ((counts 1 : ℝ) - c₂ * (XT - x) * τ) - ((counts 0 : ℝ) - c₁ * x * τ) := by
  simp only [ChemicalReactionNetwork.compensatedNoise_apply, Fin.sum_univ_two,
    reversibleIsomerizationNetwork_propensity_zero, reversibleIsomerizationNetwork_propensity_one,
    reversibleIsomerizationNetwork_stoich_zero, reversibleIsomerizationNetwork_stoich_one]
  ring

/-- The variance of the compensated noise for the reversible isomerization network at state `x`
with step size `τ` equals `c₁ * x * τ + c₂ * (XT - x) * τ` when both rates are nonnegative. -/
theorem reversibleIsomerizationNetwork_variance_compensatedNoise_eq (c₁ c₂ XT x τ : ℝ)
    (h₁ : 0 ≤ c₁ * x * τ) (h₂ : 0 ≤ c₂ * (XT - x) * τ) :
    ProbabilityTheory.variance
      (fun counts ↦
        (reversibleIsomerizationNetwork c₁ c₂ XT).compensatedNoise (fun _ ↦ x) τ counts 0)
      ((reversibleIsomerizationNetwork c₁ c₂ XT).poissonCountsMeasure (fun _ ↦ x) τ) =
      c₁ * x * τ + c₂ * (XT - x) * τ := by
  have hnonneg : ∀ j : Fin 2,
      0 ≤ (reversibleIsomerizationNetwork c₁ c₂ XT).propensity j (fun _ ↦ x) * τ := fun j ↦ by
    rw [reversibleIsomerizationNetwork_def]
    fin_cases j
    · exact h₁
    · exact h₂
  rw [ChemicalReactionNetwork.variance_compensatedNoise_coord_eq _ _ _ hnonneg 0]
  simp only [Fin.sum_univ_two, reversibleIsomerizationNetwork_propensity_zero,
    reversibleIsomerizationNetwork_propensity_one, reversibleIsomerizationNetwork_stoich_zero,
    reversibleIsomerizationNetwork_stoich_one]
  ring

/-- Detailed balance of the chemical master equation for the reversible isomerization system:
for every `k < XT`, the forward flux from state `k` to `k + 1` equals the backward flux from
`k + 1` to `k` under `Bin(XT, c₂ / |λ|)`. -/
theorem stationary_detailed_balance (XT k : ℕ) (hk : k < XT) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂) :
    (ProbabilityTheory.binomial XT (stationaryProb hc₁ hc₂ hsum)).real {k} *
        (c₂ * ((XT : ℝ) - k)) =
      (ProbabilityTheory.binomial XT (stationaryProb hc₁ hc₂ hsum)).real {k + 1} *
        (c₁ * ((k : ℝ) + 1)) := by
  rw [ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton]
  have habs : |reversibleIsomerizationLambda c₁ c₂| = c₁ + c₂ := by
    rw [reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
  have hp : (stationaryProb hc₁ hc₂ hsum : ℝ) = c₂ / (c₁ + c₂) := by
    rw [stationaryProb_val, habs]
  have h1p : 1 - c₂ / (c₁ + c₂) = c₁ / (c₁ + c₂) := by
    have hne : c₁ + c₂ ≠ 0 := hsum.ne'
    field_simp
    ring
  have hsub : XT - k = (XT - (k + 1)) + 1 := by omega
  have hchoose : ((XT.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) =
      (XT.choose k : ℝ) * ((XT : ℝ) - k) := by
    have hnat : XT.choose (k + 1) * (k + 1) = XT.choose k * (XT - k) := by
      have h := Nat.choose_succ_right_eq XT k
      linarith
    simpa [Nat.cast_sub hk.le] using congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [hp, h1p, hsub, pow_succ, pow_succ]
  calc
    (XT.choose k : ℝ) * (c₂ / (c₁ + c₂)) ^ k *
        ((c₁ / (c₁ + c₂)) ^ (XT - (k + 1)) * (c₁ / (c₁ + c₂))) * (c₂ * ((XT : ℝ) - k))
      = ((XT.choose k : ℝ) * ((XT : ℝ) - k)) * (c₂ / (c₁ + c₂)) ^ k *
          (c₁ / (c₁ + c₂)) ^ (XT - (k + 1)) * (c₁ * c₂ / (c₁ + c₂)) := by ring
    _ = ((XT.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (c₂ / (c₁ + c₂)) ^ k *
          (c₁ / (c₁ + c₂)) ^ (XT - (k + 1)) * (c₁ * c₂ / (c₁ + c₂)) := by rw [hchoose]
    _ = (XT.choose (k + 1) : ℝ) * ((c₂ / (c₁ + c₂)) ^ k * (c₂ / (c₁ + c₂))) *
          (c₁ / (c₁ + c₂)) ^ (XT - (k + 1)) * (c₁ * ((k : ℝ) + 1)) := by ring

/-- The expectation of the stationary measure equals `stationaryMean c₁ c₂ XT`. -/
theorem integral_id_stationaryMeasure (XT : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) :
    ∫ x, x ∂(stationaryMeasure XT hc₁ hc₂ hsum) = stationaryMean c₁ c₂ XT := by
  have hlaw : HasLaw id
      ((ProbabilityTheory.binomial XT (stationaryProb hc₁ hc₂ hsum)).map (Nat.cast : ℕ → ℝ))
      (stationaryMeasure XT hc₁ hc₂ hsum) := by
    rw [← stationaryMeasure_def]
    exact HasLaw.id (μ := stationaryMeasure XT hc₁ hc₂ hsum)
  have h := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  simpa only [id_eq, stationaryProb_val, stationaryMean_def] using h

/-- The variance of the stationary measure equals `stationaryVariance c₁ c₂ XT`. -/
theorem variance_id_stationaryMeasure (XT : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) :
    ProbabilityTheory.variance id (stationaryMeasure XT hc₁ hc₂ hsum) =
      stationaryVariance c₁ c₂ XT := by
  have h := TauCeti.Probability.variance_id_map_cast_binomial XT (stationaryProb hc₁ hc₂ hsum)
  have habs : |reversibleIsomerizationLambda c₁ c₂| = c₁ + c₂ := by
    rw [reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
  have hne : c₁ + c₂ ≠ 0 := hsum.ne'
  rw [stationaryMeasure_def, h, stationaryProb_val, stationaryVariance_def, habs]
  field_simp
  ring

/-- Any random variable distributed according to `stationaryMeasure XT hc₁ hc₂ hsum` has expectation
`stationaryMean c₁ c₂ XT`. -/
theorem integral_of_hasLaw_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {XT : ℕ} {c₁ c₂ : ℝ} {hc₁ : 0 ≤ c₁} {hc₂ : 0 ≤ c₂} {hsum : 0 < c₁ + c₂}
    (hX : HasLaw X (stationaryMeasure XT hc₁ hc₂ hsum) P) :
    ∫ ω, X ω ∂P = stationaryMean c₁ c₂ XT := by
  rw [hX.integral_eq]
  exact integral_id_stationaryMeasure XT hc₁ hc₂ hsum

/-- Any random variable distributed according to `stationaryMeasure XT hc₁ hc₂ hsum` has variance
`stationaryVariance c₁ c₂ XT`. -/
theorem variance_of_hasLaw_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {XT : ℕ} {c₁ c₂ : ℝ} {hc₁ : 0 ≤ c₁} {hc₂ : 0 ≤ c₂} {hsum : 0 < c₁ + c₂}
    (hX : HasLaw X (stationaryMeasure XT hc₁ hc₂ hsum) P) :
    ProbabilityTheory.variance X P = stationaryVariance c₁ c₂ XT := by
  rw [hX.variance_eq]
  exact variance_id_stationaryMeasure XT hc₁ hc₂ hsum

/-- When `c₂ = 0` (the irreversible case), the stationary mean vanishes. -/
theorem stationaryMean_c2_zero (c₁ XT : ℝ) : stationaryMean c₁ 0 XT = 0 := by
  simp [stationaryMean_def]

/-- When `c₂ = 0` (the irreversible case), the stationary variance vanishes. -/
theorem stationaryVariance_c2_zero (c₁ XT : ℝ) : stationaryVariance c₁ 0 XT = 0 := by
  simp [stationaryVariance_def]

/-! ### Concrete chemical reaction systems from examples and numerical experiments -/

/-- Propensity function `c * x * (x - 1) / 2` for a homodimerization reaction `2S_n → S_m`. -/
noncomputable def homodimerPropensity (c x : ℝ) : ℝ := c * x * (x - 1) / 2

theorem homodimerPropensity_def (c x : ℝ) :
    homodimerPropensity c x = c * x * (x - 1) / 2 := by rfl

/-- Propensity function `c * x * (x - 1) * (x - 2) / 6` for a homotrimerization reaction
`3S_n → S_m`. -/
noncomputable def homotrimerPropensity (c x : ℝ) : ℝ := c * x * (x - 1) * (x - 2) / 6

theorem homotrimerPropensity_def (c x : ℝ) :
    homotrimerPropensity c x = c * x * (x - 1) * (x - 2) / 6 := by rfl

/-- The 4-species, 3-reaction Michaelis--Menten enzymatic catalysis network:
`S₁ + S₂ → S₃`, `S₃ → S₁ + S₂`, `S₃ → S₄ + S₂`. -/
def michaelisMentenNetwork (c₁ c₂ c₃ : ℝ) : ChemicalReactionNetwork 4 3 where
  propensity := ![fun x ↦ c₁ * x 0 * x 1, fun x ↦ c₂ * x 2, fun x ↦ c₃ * x 2]
  stoich j :=
    match j with
    | ⟨0, _⟩ => ![-1, -1, 1, 0]
    | ⟨1, _⟩ => ![1, 1, -1, 0]
    | ⟨2, _⟩ => ![0, 1, -1, 1]

theorem michaelisMentenNetwork_def (c₁ c₂ c₃ : ℝ) :
    michaelisMentenNetwork c₁ c₂ c₃ =
      { propensity := ![fun x ↦ c₁ * x 0 * x 1, fun x ↦ c₂ * x 2, fun x ↦ c₃ * x 2]
        stoich := fun j ↦
          match j with
          | ⟨0, _⟩ => ![-1, -1, 1, 0]
          | ⟨1, _⟩ => ![1, 1, -1, 0]
          | ⟨2, _⟩ => ![0, 1, -1, 1] } := by rfl

private def mmEnzymeWeight : Fin 4 → ℝ := ![0, 1, 1, 0]

private def mmSubstrateWeight : Fin 4 → ℝ := ![1, 0, 1, 1]

private theorem michaelisMentenNetwork_enzyme_ortho (c₁ c₂ c₃ : ℝ) (j : Fin 3) :
    ∑ i : Fin 4, mmEnzymeWeight i * (michaelisMentenNetwork c₁ c₂ c₃).stoich j i = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_four, mmEnzymeWeight, michaelisMentenNetwork]

private theorem michaelisMentenNetwork_substrate_ortho (c₁ c₂ c₃ : ℝ) (j : Fin 3) :
    ∑ i : Fin 4, mmSubstrateWeight i * (michaelisMentenNetwork c₁ c₂ c₃).stoich j i = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_four, mmSubstrateWeight, michaelisMentenNetwork]

/-- Total enzyme `x 1 + x 2` is annihilated by the Michaelis--Menten drift. -/
theorem michaelisMentenNetwork_drift_enzyme_conservation (c₁ c₂ c₃ : ℝ) (x : Fin 4 → ℝ) :
    (michaelisMentenNetwork c₁ c₂ c₃).drift x 1 +
      (michaelisMentenNetwork c₁ c₂ c₃).drift x 2 = 0 := by
  simpa [Fin.sum_univ_four, mmEnzymeWeight] using
    (michaelisMentenNetwork c₁ c₂ c₃).sum_mul_drift_eq_zero mmEnzymeWeight
      (michaelisMentenNetwork_enzyme_ortho c₁ c₂ c₃) x

/-- Total enzyme `x 1 + x 2` is conserved by every tau-leap step of the Michaelis--Menten
network. -/
theorem michaelisMentenNetwork_tauLeapStep_enzyme_conservation (c₁ c₂ c₃ : ℝ) (x : Fin 4 → ℝ)
    (τ : ℝ) (counts : Fin 3 → ℕ) :
    (michaelisMentenNetwork c₁ c₂ c₃).tauLeapStep x τ counts 1 +
      (michaelisMentenNetwork c₁ c₂ c₃).tauLeapStep x τ counts 2 = x 1 + x 2 := by
  simpa [Fin.sum_univ_four, mmEnzymeWeight] using
    (michaelisMentenNetwork c₁ c₂ c₃).sum_mul_tauLeapStep_eq mmEnzymeWeight
      (michaelisMentenNetwork_enzyme_ortho c₁ c₂ c₃) x τ counts

/-- Total substrate-complex-product `x 0 + x 2 + x 3` is annihilated by the Michaelis--Menten
drift. -/
theorem michaelisMentenNetwork_drift_substrate_conservation (c₁ c₂ c₃ : ℝ) (x : Fin 4 → ℝ) :
    (michaelisMentenNetwork c₁ c₂ c₃).drift x 0 +
      (michaelisMentenNetwork c₁ c₂ c₃).drift x 2 +
      (michaelisMentenNetwork c₁ c₂ c₃).drift x 3 = 0 := by
  simpa [Fin.sum_univ_four, mmSubstrateWeight, add_assoc] using
    (michaelisMentenNetwork c₁ c₂ c₃).sum_mul_drift_eq_zero mmSubstrateWeight
      (michaelisMentenNetwork_substrate_ortho c₁ c₂ c₃) x

/-- Total substrate-complex-product `x 0 + x 2 + x 3` is conserved by every tau-leap step of the
Michaelis--Menten network. -/
theorem michaelisMentenNetwork_tauLeapStep_substrate_conservation (c₁ c₂ c₃ : ℝ) (x : Fin 4 → ℝ)
    (τ : ℝ) (counts : Fin 3 → ℕ) :
    (michaelisMentenNetwork c₁ c₂ c₃).tauLeapStep x τ counts 0 +
      (michaelisMentenNetwork c₁ c₂ c₃).tauLeapStep x τ counts 2 +
      (michaelisMentenNetwork c₁ c₂ c₃).tauLeapStep x τ counts 3 = x 0 + x 2 + x 3 := by
  simpa [Fin.sum_univ_four, mmSubstrateWeight, add_assoc] using
    (michaelisMentenNetwork c₁ c₂ c₃).sum_mul_tauLeapStep_eq mmSubstrateWeight
      (michaelisMentenNetwork_substrate_ortho c₁ c₂ c₃) x τ counts

/-- The 1-species, 4-reaction nonstiff bistable Schlögl network
`B₁ + 2S ⇌ 3S`, `B₂ ⇌ S` with buffered populations `N₁`, `N₂` and rate constants
`c₁`, `c₂`, `c₃`, `c₄`. -/
noncomputable def schloglNetwork (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) : ChemicalReactionNetwork 1 4 where
  propensity :=
    ![fun x ↦ homodimerPropensity (c₁ * N₁) (x 0),
      fun x ↦ homotrimerPropensity c₂ (x 0),
      fun _ ↦ c₃ * N₂,
      fun x ↦ c₄ * x 0]
  stoich := ![fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ -1]

theorem schloglNetwork_def (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) :
    schloglNetwork c₁ c₂ c₃ c₄ N₁ N₂ =
      { propensity :=
          ![fun x ↦ homodimerPropensity (c₁ * N₁) (x 0),
            fun x ↦ homotrimerPropensity c₂ (x 0),
            fun _ ↦ c₃ * N₂,
            fun x ↦ c₄ * x 0]
        stoich := ![fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ -1] } := by rfl

@[simp, grind =]
theorem schloglNetwork_propensity_zero (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) (x : Fin 1 → ℝ) :
    (schloglNetwork c₁ c₂ c₃ c₄ N₁ N₂).propensity 0 x = c₁ * N₁ * x 0 * (x 0 - 1) / 2 := by rfl

@[simp, grind =]
theorem schloglNetwork_propensity_one (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) (x : Fin 1 → ℝ) :
    (schloglNetwork c₁ c₂ c₃ c₄ N₁ N₂).propensity 1 x =
      c₂ * x 0 * (x 0 - 1) * (x 0 - 2) / 6 := by rfl

@[simp, grind =]
theorem schloglNetwork_propensity_two (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) (x : Fin 1 → ℝ) :
    (schloglNetwork c₁ c₂ c₃ c₄ N₁ N₂).propensity 2 x = c₃ * N₂ := by rfl

@[simp, grind =]
theorem schloglNetwork_propensity_three (c₁ c₂ c₃ c₄ N₁ N₂ : ℝ) (x : Fin 1 → ℝ) :
    (schloglNetwork c₁ c₂ c₃ c₄ N₁ N₂).propensity 3 x = c₄ * x 0 := by rfl

/-- The 2-species, 2-reaction stiff nonlinear reversible dimerization network `2S₁ ⇌ S₂` with
rate constants `c₁`, `c₂`. -/
noncomputable def nonlinearReversibleNetwork (c₁ c₂ : ℝ) : ChemicalReactionNetwork 2 2 where
  propensity := ![fun x ↦ homodimerPropensity c₁ (x 0), fun x ↦ c₂ * x 1]
  stoich j :=
    match j with
    | ⟨0, _⟩ => ![-2, 1]
    | ⟨1, _⟩ => ![2, -1]

theorem nonlinearReversibleNetwork_def (c₁ c₂ : ℝ) :
    nonlinearReversibleNetwork c₁ c₂ =
      { propensity := ![fun x ↦ homodimerPropensity c₁ (x 0), fun x ↦ c₂ * x 1]
        stoich := fun j ↦
          match j with
          | ⟨0, _⟩ => ![-2, 1]
          | ⟨1, _⟩ => ![2, -1] } := by rfl

private def nlRevWeight : Fin 2 → ℝ := ![1, 2]

private theorem nonlinearReversibleNetwork_ortho (c₁ c₂ : ℝ) (j : Fin 2) :
    ∑ i : Fin 2, nlRevWeight i * (nonlinearReversibleNetwork c₁ c₂).stoich j i = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_two, nlRevWeight, nonlinearReversibleNetwork]

/-- Total monomer count `x 0 + 2 * x 1` is annihilated by the drift of the nonlinear reversible
reaction `2S₁ ⇌ S₂`. -/
theorem nonlinearReversibleNetwork_drift_conservation (c₁ c₂ : ℝ) (x : Fin 2 → ℝ) :
    (nonlinearReversibleNetwork c₁ c₂).drift x 0 +
      2 * (nonlinearReversibleNetwork c₁ c₂).drift x 1 = 0 := by
  simpa [Fin.sum_univ_two, nlRevWeight] using
    (nonlinearReversibleNetwork c₁ c₂).sum_mul_drift_eq_zero nlRevWeight
      (nonlinearReversibleNetwork_ortho c₁ c₂) x

/-- Total monomer count `x 0 + 2 * x 1` is conserved by every tau-leap step of the nonlinear
reversible reaction `2S₁ ⇌ S₂`. -/
theorem nonlinearReversibleNetwork_tauLeapStep_conservation (c₁ c₂ : ℝ) (x : Fin 2 → ℝ) (τ : ℝ)
    (counts : Fin 2 → ℕ) :
    (nonlinearReversibleNetwork c₁ c₂).tauLeapStep x τ counts 0 +
      2 * (nonlinearReversibleNetwork c₁ c₂).tauLeapStep x τ counts 1 = x 0 + 2 * x 1 := by
  simpa [Fin.sum_univ_two, nlRevWeight] using
    (nonlinearReversibleNetwork c₁ c₂).sum_mul_tauLeapStep_eq nlRevWeight
      (nonlinearReversibleNetwork_ortho c₁ c₂) x τ counts

/-- The 5-species, 9-reaction genetic positive feedback loop network:
`2S₁ ⇌ S₂`, `S₂ + S₃ ⇌ S₄`, `S₃ → S₃ + S₅`, `S₄ → S₄ + S₅`, `S₅ → S₅ + S₁`,
`S₁ → ∅`, `S₅ → ∅`. -/
noncomputable def geneticFeedbackNetwork (c : Fin 9 → ℝ) : ChemicalReactionNetwork 5 9 where
  propensity :=
    ![fun x ↦ homodimerPropensity (c 0) (x 0), fun x ↦ c 1 * x 1, fun x ↦ c 2 * x 1 * x 2,
      fun x ↦ c 3 * x 3, fun x ↦ c 4 * x 2, fun x ↦ c 5 * x 3,
      fun x ↦ c 6 * x 4, fun x ↦ c 7 * x 0, fun x ↦ c 8 * x 4]
  stoich j :=
    match j with
    | ⟨0, _⟩ => ![-2, 1, 0, 0, 0]
    | ⟨1, _⟩ => ![2, -1, 0, 0, 0]
    | ⟨2, _⟩ => ![0, -1, -1, 1, 0]
    | ⟨3, _⟩ => ![0, 1, 1, -1, 0]
    | ⟨4, _⟩ => ![0, 0, 0, 0, 1]
    | ⟨5, _⟩ => ![0, 0, 0, 0, 1]
    | ⟨6, _⟩ => ![1, 0, 0, 0, 0]
    | ⟨7, _⟩ => ![-1, 0, 0, 0, 0]
    | ⟨8, _⟩ => ![0, 0, 0, 0, -1]

theorem geneticFeedbackNetwork_def (c : Fin 9 → ℝ) :
    geneticFeedbackNetwork c =
      { propensity :=
          ![fun x ↦ homodimerPropensity (c 0) (x 0), fun x ↦ c 1 * x 1, fun x ↦ c 2 * x 1 * x 2,
            fun x ↦ c 3 * x 3, fun x ↦ c 4 * x 2, fun x ↦ c 5 * x 3,
            fun x ↦ c 6 * x 4, fun x ↦ c 7 * x 0, fun x ↦ c 8 * x 4]
        stoich := fun j ↦
          match j with
          | ⟨0, _⟩ => ![-2, 1, 0, 0, 0]
          | ⟨1, _⟩ => ![2, -1, 0, 0, 0]
          | ⟨2, _⟩ => ![0, -1, -1, 1, 0]
          | ⟨3, _⟩ => ![0, 1, 1, -1, 0]
          | ⟨4, _⟩ => ![0, 0, 0, 0, 1]
          | ⟨5, _⟩ => ![0, 0, 0, 0, 1]
          | ⟨6, _⟩ => ![1, 0, 0, 0, 0]
          | ⟨7, _⟩ => ![-1, 0, 0, 0, 0]
          | ⟨8, _⟩ => ![0, 0, 0, 0, -1] } := by rfl

private def geneticPromoterWeight : Fin 5 → ℝ := ![0, 0, 1, 1, 0]

private theorem geneticFeedbackNetwork_promoter_ortho (c : Fin 9 → ℝ) (j : Fin 9) :
    ∑ i : Fin 5, geneticPromoterWeight i * (geneticFeedbackNetwork c).stoich j i = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_five, geneticPromoterWeight, geneticFeedbackNetwork]

/-- Total gene promoter count `x 2 + x 3` is annihilated by the drift of the genetic positive
feedback loop. -/
theorem geneticFeedbackNetwork_drift_conservation (c : Fin 9 → ℝ) (x : Fin 5 → ℝ) :
    (geneticFeedbackNetwork c).drift x 2 + (geneticFeedbackNetwork c).drift x 3 = 0 := by
  simpa [Fin.sum_univ_five, geneticPromoterWeight] using
    (geneticFeedbackNetwork c).sum_mul_drift_eq_zero geneticPromoterWeight
      (geneticFeedbackNetwork_promoter_ortho c) x

/-- Total gene promoter count `x 2 + x 3` is conserved by every tau-leap step of the genetic
positive feedback loop. -/
theorem geneticFeedbackNetwork_tauLeapStep_conservation (c : Fin 9 → ℝ) (x : Fin 5 → ℝ)
    (τ : ℝ) (counts : Fin 9 → ℕ) :
    (geneticFeedbackNetwork c).tauLeapStep x τ counts 2 +
      (geneticFeedbackNetwork c).tauLeapStep x τ counts 3 = x 2 + x 3 := by
  simpa [Fin.sum_univ_five, geneticPromoterWeight] using
    (geneticFeedbackNetwork c).sum_mul_tauLeapStep_eq geneticPromoterWeight
      (geneticFeedbackNetwork_promoter_ortho c) x τ counts

end Papers.arxiv_2106_09339
