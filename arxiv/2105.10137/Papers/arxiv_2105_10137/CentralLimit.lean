module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2105_10137.BoatBijection
public import Papers.arxiv_2105_10137.CanonicalNetwork

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Central Limit Theorem for Boat Sequences and Ranked Tree-Child Networks

This module formalizes under standard Lean axioms the asymptotic Gaussian limit law for the
most-skilled return statistic $X_\ell$ on uniformly random river-crossing boat sequences and the
corresponding central limit theorem for branching events on uniformly random ranked tree-child
networks from Alessandra Caraceni, Michael Fuchs, and Guan-Ru Yu, *Bijections for Ranked Tree-Child
Networks*, `arXiv:2105.10137v2` (Discrete Mathematics 345(9), 112944, 2022), together with
Corollary 2.7 of Bienvenu, Lambert, and Steel (2021).

Under the relative-rank bijection `BoatSequence.rankArrayEquiv`, a uniformly chosen boat sequence
for $\ell \ge 2$ people maps to a uniformly chosen relative-rank array `BoatRankArray ℓ`, whose
second row has mutually independent coordinates in $\{1, \ldots, j + 2\}$ for $0 \le j < \ell - 2$.
Consequently, $X_\ell$ (`BoatSequence.mostSkilledReturns`) decomposes as a sum of $\ell - 2$
mutually independent $\{0, 1\}$-valued Bernoulli random variables `BoatSequence.returnMaxInd` with
harmonic success probabilities $1 / (j + 2)$. Elementary telescoping comparisons against
$\log \ell$ establish mean and variance asymptotics $\mathbb{E}[X_\ell] = \log \ell + O(1)$ and
$\mathrm{Var}(X_\ell) \sim \log \ell$, allowing Lyapunov's central limit theorem and metric Slutsky
perturbation to yield $(X_\ell - \log \ell) / \sqrt{\log \ell} \xrightarrow{d} \mathcal{N}(0, 1)$
as $\ell \to \infty$.

Transporting along `RtcnCoords.boatSequenceEquiv` and `canonicalBoatSequenceEquiv` (composed from
`measurePreserving_rtcnEquivCoords` and `RtcnCoords.measurePreserving_boatSequenceEquiv`) and using
$B_\ell = X_\ell + 1$ yields both the coordinate-level limit law on `RtcnCoords ℓ` and the canonical
Bienvenu–Lambert–Steel limit law $(B_\ell - \log \ell) / \sqrt{\log \ell} \xrightarrow{d}
\mathcal{N}(0, 1)$ for `canonicalNumBranchingEvents` on `PhylogeneticTree.RankedTreeChildNetwork ℓ`
under `PhylogeneticTree.rtcMeasure`.

## Main declarations

* `BoatSequence.uniformMeasure`, `BoatRankArray.uniformMeasure`, `RtcnCoords.uniformMeasure`:
  discrete measurable structures and uniform probability measures on `BoatSequence ℓ` (`2 ≤ ℓ`),
  `BoatRankArray ℓ` (`2 ≤ ℓ`), and `RtcnCoords ℓ` (`1 ≤ ℓ`).
* `BoatSequence.measurePreserving_rankArrayEquiv`, `RtcnCoords.measurePreserving_boatSequenceEquiv`,
  `measurePreserving_canonicalBoatSequenceEquiv`: measure-preserving properties of the
  relative-rank bijection, the coordinate-to-boat bijection, and the canonical network-to-boat
  bijection `canonicalBoatSequenceEquiv` under `PhylogeneticTree.rtcMeasure`.
* `BoatSequence.returnMaxInd`, `BoatSequence.cast_mostSkilledReturns_eq_sum_returnMaxInd`,
  `BoatSequence.iIndepFun_returnMaxInd`: indicator decomposition of
  `BoatSequence.mostSkilledReturns` into mutually independent return-step indicators.
* `BoatSequence.integral_returnMaxInd`, `BoatSequence.integral_mostSkilledReturns`,
  `BoatSequence.integral_returnMaxInd_sub_sq`, `BoatSequence.abs_returnMaxInd_sub_le_one`,
  `BoatSequence.rpow_two_add_one_abs_returnMaxInd_sub_le_sq`,
  `BoatSequence.abs_integral_mostSkilledReturns_sub_log_le`,
  `RtcnCoords.integral_numBranchingEvents`, `integral_canonicalNumBranchingEvents`: exact harmonic
  expectations, centered step variances, pointwise Lyapunov moment bounds, and logarithmic mean
  bounds.
* `BoatSequence.tendstoInDistribution_mostSkilledReturns`,
  `BoatSequence.tendstoInDistribution_mostSkilledReturns_of_hasLaw`,
  `BoatSequence.tendstoInDistribution_mostSkilledReturns_add_two`,
  `BoatSequence.tendstoInDistribution_mostSkilledReturns_add_two_of_hasLaw`: central limit theorem
  for $X_\ell$ on uniformly random boat sequences (Theorem 1).
* `RtcnCoords.tendstoInDistribution_numBranchingEvents`,
  `RtcnCoords.tendstoInDistribution_numBranchingEvents_of_hasLaw`,
  `RtcnCoords.tendstoInDistribution_numBranchingEvents_add_two`,
  `RtcnCoords.tendstoInDistribution_numBranchingEvents_add_two_hasLaw`: coordinate-level central
  limit theorem for branching events on `RtcnCoords ℓ`.
* `tendstoInDistribution_canonicalNumBranchingEvents`,
  `tendstoInDistribution_canonicalNumBranchingEvents_of_hasLaw`,
  `integral_canonicalNumBranchingEvents_three`: canonical Bienvenu–Lambert–Steel Corollary 2.7 for
  `canonicalNumBranchingEvents` on `PhylogeneticTree.RankedTreeChildNetwork` under
  `PhylogeneticTree.rtcMeasure`.

## Source correspondence

* `bijection-RTCN-rev.tex` (`arXiv:2105.10137v2`):
  * Section 1 (``, lines 85–93): central limit theorem for $X_\ell$
    (`BoatSequence.tendstoInDistribution_mostSkilledReturns`) and Bienvenu–Lambert–Steel
    Corollary 2.7 (`tendstoInDistribution_canonicalNumBranchingEvents`,
    `RtcnCoords.tendstoInDistribution_numBranchingEvents`).
  * Section 2 (lines 171–174, 211): uniform relative-rank decomposition
    (`BoatSequence.iIndepFun_returnMaxInd`,
    `BoatSequence.cast_mostSkilledReturns_eq_sum_returnMaxInd`) and correspondence between
    branching events and maximal-rank return steps
    (`measurePreserving_canonicalBoatSequenceEquiv`,
    `RtcnCoords.measurePreserving_boatSequenceEquiv`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open Filter MeasureTheory ProbabilityTheory Set PhylogeneticTree
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Discrete Measurable Spaces, Uniform Measures, and Measure-Preserving Bijections -/

section UniformMeasures

private lemma toMeasure_ofFintype_const_eq_uniformOn_univ {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hsum : ∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1) :
    (PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) hsum).toMeasure =
      uniformOn (Set.univ : Set α) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), PMF.ofFintype_apply,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

private lemma measurePreserving_of_eq_uniformOn_univ {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    {μα : Measure α} {μβ : Measure β} (e : α ≃ β)
    (hα : μα = uniformOn (Set.univ : Set α)) (hβ : μβ = uniformOn (Set.univ : Set β)) :
    MeasurePreserving e μα μβ :=
  ⟨Measurable.of_discrete, by rw [hα, hβ]; exact e.map_uniformOn_univ⟩

namespace BoatSequence

/-- Discrete measurable space structure (`⊤`) on `BoatSequence ℓ`. -/
instance instMeasurableSpace (ℓ : ℕ) : MeasurableSpace (BoatSequence ℓ) := ⊤

/-- Every subset of `BoatSequence ℓ` is measurable. -/
instance instDiscreteMeasurableSpace (ℓ : ℕ) : DiscreteMeasurableSpace (BoatSequence ℓ) :=
  ⟨fun _ ↦ trivial⟩

/-- Every singleton in `BoatSequence ℓ` is measurable. -/
instance instMeasurableSingletonClass (ℓ : ℕ) : MeasurableSingletonClass (BoatSequence ℓ) :=
  inferInstance

/-- For `2 ≤ ℓ`, `BoatSequence ℓ` has positive cardinality. -/
theorem card_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < Fintype.card (BoatSequence ℓ) :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have h := two_pow_mul_card hℓ; rw [h0, mul_zero] at h
    exact (by positivity : 0 < ℓ.factorial * (ℓ - 1).factorial ^ 2).ne h

/-- For `2 ≤ ℓ`, the type `BoatSequence ℓ` of river-crossing boat sequences is nonempty. -/
theorem nonempty_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Nonempty (BoatSequence ℓ) :=
  Fintype.card_pos_iff.mp (card_pos hℓ)

/-- Uniform probability measure on `BoatSequence ℓ` for `2 ≤ ℓ`, assigning mass
`(Fintype.card (BoatSequence ℓ))⁻¹` to each boat sequence. -/
noncomputable def uniformMeasure (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Measure (BoatSequence ℓ) :=
  (PMF.ofFintype (fun _ : BoatSequence ℓ ↦ (Fintype.card (BoatSequence ℓ) : ℝ≥0∞)⁻¹) (by
    have := nonempty_of_two_le hℓ
    simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure

/-- Definitional unfolding of `BoatSequence.uniformMeasure`. -/
theorem uniformMeasure_def (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    uniformMeasure ℓ hℓ =
      (PMF.ofFintype (fun _ : BoatSequence ℓ ↦ (Fintype.card (BoatSequence ℓ) : ℝ≥0∞)⁻¹) (by
        have := nonempty_of_two_le hℓ
        simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure := rfl

/-- `BoatSequence.uniformMeasure ℓ hℓ` is a probability measure for `2 ≤ ℓ`. -/
instance instIsProbabilityMeasureUniformMeasure (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    IsProbabilityMeasure (uniformMeasure ℓ hℓ) := by
  rw [uniformMeasure_def]; infer_instance

/-- Identification of `BoatSequence.uniformMeasure ℓ hℓ` with `ProbabilityTheory.uniformOn` on
`Set.univ`. -/
theorem uniformMeasure_eq_uniformOn_univ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    uniformMeasure ℓ hℓ = uniformOn (Set.univ : Set (BoatSequence ℓ)) := by
  have := nonempty_of_two_le hℓ; exact toMeasure_ofFintype_const_eq_uniformOn_univ _

@[simp, grind =]
theorem uniformMeasure_apply_singleton {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (S : BoatSequence ℓ) :
    uniformMeasure ℓ hℓ {S} = (Fintype.card (BoatSequence ℓ) : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_eq_uniformOn_univ, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]; simp

/-- Integration against `BoatSequence.uniformMeasure ℓ hℓ` is the uniform average over
`BoatSequence ℓ`. -/
theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (f : BoatSequence ℓ → E) :
    ∫ S, f S ∂(uniformMeasure ℓ hℓ) = (Fintype.card (BoatSequence ℓ) : ℝ)⁻¹ • ∑ S, f S := by
  rw [uniformMeasure_eq_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ]

end BoatSequence

namespace BoatRankArray

/-- Discrete measurable space structure (`⊤`) on `BoatRankArray ℓ`. -/
instance instMeasurableSpace (ℓ : ℕ) : MeasurableSpace (BoatRankArray ℓ) := ⊤

/-- Every subset of `BoatRankArray ℓ` is measurable. -/
instance instDiscreteMeasurableSpace (ℓ : ℕ) : DiscreteMeasurableSpace (BoatRankArray ℓ) :=
  ⟨fun _ ↦ trivial⟩

/-- Every singleton in `BoatRankArray ℓ` is measurable. -/
instance instMeasurableSingletonClass (ℓ : ℕ) : MeasurableSingletonClass (BoatRankArray ℓ) :=
  inferInstance

/-- For `2 ≤ ℓ`, `BoatRankArray ℓ` has positive cardinality. -/
theorem card_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < Fintype.card (BoatRankArray ℓ) :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have h := two_pow_mul_card hℓ; rw [h0, mul_zero] at h
    exact (by positivity : 0 < ℓ.factorial * (ℓ - 1).factorial ^ 2).ne h

/-- For `2 ≤ ℓ`, `BoatRankArray ℓ` is nonempty. -/
theorem nonempty_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Nonempty (BoatRankArray ℓ) :=
  Fintype.card_pos_iff.mp (card_pos hℓ)

/-- Uniform probability measure on `BoatRankArray ℓ` for `2 ≤ ℓ`. -/
noncomputable def uniformMeasure (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Measure (BoatRankArray ℓ) :=
  (PMF.ofFintype (fun _ : BoatRankArray ℓ ↦ (Fintype.card (BoatRankArray ℓ) : ℝ≥0∞)⁻¹) (by
    have := nonempty_of_two_le hℓ
    simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure

/-- Definitional unfolding of `BoatRankArray.uniformMeasure`. -/
theorem uniformMeasure_def (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    uniformMeasure ℓ hℓ =
      (PMF.ofFintype (fun _ : BoatRankArray ℓ ↦ (Fintype.card (BoatRankArray ℓ) : ℝ≥0∞)⁻¹) (by
        have := nonempty_of_two_le hℓ
        simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure := rfl

/-- `BoatRankArray.uniformMeasure ℓ hℓ` is a probability measure for `2 ≤ ℓ`. -/
instance instIsProbabilityMeasureUniformMeasure (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    IsProbabilityMeasure (uniformMeasure ℓ hℓ) := by
  rw [uniformMeasure_def]; infer_instance

/-- Identification of `BoatRankArray.uniformMeasure ℓ hℓ` with `ProbabilityTheory.uniformOn` on
`Set.univ`. -/
theorem uniformMeasure_eq_uniformOn_univ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    uniformMeasure ℓ hℓ = uniformOn (Set.univ : Set (BoatRankArray ℓ)) := by
  have := nonempty_of_two_le hℓ; exact toMeasure_ofFintype_const_eq_uniformOn_univ _

@[simp, grind =]
theorem uniformMeasure_apply_singleton {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (R : BoatRankArray ℓ) :
    uniformMeasure ℓ hℓ {R} = (Fintype.card (BoatRankArray ℓ) : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_eq_uniformOn_univ, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]; simp

/-- Integration against `BoatRankArray.uniformMeasure ℓ hℓ` is the uniform average over
`BoatRankArray ℓ`. -/
theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (f : BoatRankArray ℓ → E) :
    ∫ R, f R ∂(uniformMeasure ℓ hℓ) = (Fintype.card (BoatRankArray ℓ) : ℝ)⁻¹ • ∑ R, f R := by
  rw [uniformMeasure_eq_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ]

end BoatRankArray

namespace RtcnCoords

/-- For `1 ≤ ℓ`, `RtcnCoords ℓ` has positive cardinality. -/
theorem card_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < Fintype.card (RtcnCoords ℓ) :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have h := two_pow_mul_card hℓ; rw [h0, mul_zero] at h
    exact (by positivity : 0 < ℓ.factorial * (ℓ - 1).factorial ^ 2).ne h

/-- For `1 ≤ ℓ`, `RtcnCoords ℓ` is nonempty. -/
theorem nonempty_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Nonempty (RtcnCoords ℓ) :=
  Fintype.card_pos_iff.mp (card_pos hℓ)

/-- Uniform probability measure on `RtcnCoords ℓ` for `1 ≤ ℓ`. -/
noncomputable def uniformMeasure (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Measure (RtcnCoords ℓ) :=
  (PMF.ofFintype
    (fun _ : RtcnCoords ℓ ↦ (Fintype.card (RtcnCoords ℓ) : ℝ≥0∞)⁻¹) (by
      have := nonempty_of_one_le hℓ
      simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure

/-- Definitional unfolding of `RtcnCoords.uniformMeasure`. -/
theorem uniformMeasure_def (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    uniformMeasure ℓ hℓ =
      (PMF.ofFintype
        (fun _ : RtcnCoords ℓ ↦ (Fintype.card (RtcnCoords ℓ) : ℝ≥0∞)⁻¹) (by
          have := nonempty_of_one_le hℓ
          simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])).toMeasure := rfl

/-- `RtcnCoords.uniformMeasure ℓ hℓ` is a probability measure for `1 ≤ ℓ`. -/
instance instIsProbabilityMeasureUniformMeasure (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    IsProbabilityMeasure (uniformMeasure ℓ hℓ) := by
  rw [uniformMeasure_def]; infer_instance

/-- Identification of `RtcnCoords.uniformMeasure ℓ hℓ` with
`ProbabilityTheory.uniformOn` on `Set.univ`. -/
theorem uniformMeasure_eq_uniformOn_univ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    uniformMeasure ℓ hℓ = uniformOn (Set.univ : Set (RtcnCoords ℓ)) := by
  have := nonempty_of_one_le hℓ; exact toMeasure_ofFintype_const_eq_uniformOn_univ _

/-- Identification of `RtcnCoords.uniformMeasure n.1 (by omega)` with `rtcnCoordsMeasure n`. -/
theorem uniformMeasure_eq_rtcnCoordsMeasure (n : {m : ℕ // 2 ≤ m}) :
    uniformMeasure n.1 (by omega) = rtcnCoordsMeasure n := by
  rw [uniformMeasure_eq_uniformOn_univ, rtcnCoordsMeasure_def]

@[simp, grind =]
theorem uniformMeasure_apply_singleton {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : RtcnCoords ℓ) :
    uniformMeasure ℓ hℓ {N} = (Fintype.card (RtcnCoords ℓ) : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_eq_uniformOn_univ, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_apply_singleton]; simp

/-- Integration against `RtcnCoords.uniformMeasure ℓ hℓ` is the uniform average over
`RtcnCoords ℓ`. -/
theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : RtcnCoords ℓ → E) :
    ∫ N, f N ∂(uniformMeasure ℓ hℓ) =
      (Fintype.card (RtcnCoords ℓ) : ℝ)⁻¹ • ∑ N, f N := by
  rw [uniformMeasure_eq_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ]

end RtcnCoords

/-- The relative-rank bijection `BoatSequence.rankArrayEquiv ℓ` pushes the uniform probability
measure on `BoatSequence ℓ` forward to the uniform probability measure on `BoatRankArray ℓ`
(`2 ≤ ℓ`). -/
theorem BoatSequence.measurePreserving_rankArrayEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    MeasurePreserving (BoatSequence.rankArrayEquiv ℓ)
      (BoatSequence.uniformMeasure ℓ hℓ) (BoatRankArray.uniformMeasure ℓ hℓ) :=
  measurePreserving_of_eq_uniformOn_univ (BoatSequence.rankArrayEquiv ℓ)
    (BoatSequence.uniformMeasure_eq_uniformOn_univ ℓ hℓ)
    (BoatRankArray.uniformMeasure_eq_uniformOn_univ ℓ hℓ)

/-- The synchronized bijection `RtcnCoords.boatSequenceEquiv hℓ` pushes the uniform
probability measure on `RtcnCoords ℓ` forward to the uniform probability measure on
`BoatSequence ℓ` (`2 ≤ ℓ`). -/
theorem RtcnCoords.measurePreserving_boatSequenceEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    MeasurePreserving (RtcnCoords.boatSequenceEquiv hℓ)
      (RtcnCoords.uniformMeasure ℓ (by omega))
      (BoatSequence.uniformMeasure ℓ hℓ) :=
  measurePreserving_of_eq_uniformOn_univ (RtcnCoords.boatSequenceEquiv hℓ)
    (RtcnCoords.uniformMeasure_eq_uniformOn_univ ℓ (by omega))
    (BoatSequence.uniformMeasure_eq_uniformOn_univ ℓ hℓ)

/-- The canonical bijection `canonicalBoatSequenceEquiv n.2` is measure-preserving from the
canonical uniform measure `PhylogeneticTree.rtcMeasure n` on `RankedTreeChildNetwork n.1` to
`BoatSequence.uniformMeasure n.1 n.2`. -/
theorem measurePreserving_canonicalBoatSequenceEquiv (n : {m : ℕ // 2 ≤ m}) :
    MeasurePreserving (canonicalBoatSequenceEquiv n.2)
      (rtcMeasure n) (BoatSequence.uniformMeasure n.1 n.2) := by
  have h1 : MeasurePreserving (rtcnEquivCoords n.2)
      (rtcMeasure n) (RtcnCoords.uniformMeasure n.1 (by omega)) := by
    rw [RtcnCoords.uniformMeasure_eq_rtcnCoordsMeasure, rtcnCoordsMeasure_def]
    exact measurePreserving_rtcnEquivCoords n
  exact (RtcnCoords.measurePreserving_boatSequenceEquiv n.2).comp h1

end UniformMeasures

/-! ### 2. Independent Harmonic Bernoulli Decomposition of `mostSkilledReturns` -/

section BernoulliDecomposition

private lemma map_snd_uniformOn_univ {α β : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set (α × β))).map Prod.snd = uniformOn (Set.univ : Set β) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton b)]
  have hpre : (Prod.snd ⁻¹' ({b} : Set β) : Set (α × β)) =
      ((Finset.univ ×ˢ ({b} : Finset β) : Finset (α × β)) : Set (α × β)) := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [hpre, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_product,
    Finset.card_singleton, mul_one, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
  have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc (Fintype.card α : ℝ≥0∞) / ((Fintype.card α : ℝ≥0∞) * Fintype.card β)
      = ((Fintype.card α : ℝ≥0∞) * 1) / ((Fintype.card α : ℝ≥0∞) * Fintype.card β) := by
        rw [mul_one]
    _ = ((Fintype.card α : ℝ≥0∞) / Fintype.card α) * ((1 : ℝ≥0∞) / Fintype.card β) :=
        ENNReal.mul_div_mul_comm (by simp) (Or.inl (ENNReal.natCast_ne_top _))
    _ = (Fintype.card β : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.div_self hcard (ENNReal.natCast_ne_top _), one_mul, one_div]

private lemma uniformOn_univ_pi_eq {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)] :
    uniformOn (Set.univ : Set (∀ i, κ i)) =
      Measure.pi (fun i ↦ uniformOn (Set.univ : Set (κ i))) := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (κ i)
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  let tf : ∀ i, Finset (κ i) := fun i ↦ (t i).toFinite.toFinset
  have htf (i : ι) : (tf i : Set (κ i)) = t i := Set.Finite.coe_toFinset _
  have hpi : Set.univ.pi t = ((Fintype.piFinset tf : Finset (∀ i, κ i)) : Set (∀ i, κ i)) := by
    ext x; simp [tf]
  rw [hpi, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Fintype.card_piFinset,
    Finset.card_univ, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← ENNReal.prod_div_distrib_of_ne_top (by simp [ENNReal.natCast_ne_top])]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← htf i, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ]

namespace BoatSequence

/-- Under `BoatSequence.uniformMeasure ℓ hℓ`, the second row of `BoatSequence.rankArrayEquiv ℓ` has
the product law `Measure.pi` of uniform distributions on `Finset.Icc 1 (i.val + 2)` across
`i : Fin (ℓ - 2)`. -/
theorem map_row2_uniformMeasure {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (uniformMeasure ℓ hℓ).map (fun S ↦ (rankArrayEquiv ℓ S).row2) =
      Measure.pi (fun i : Fin (ℓ - 2) ↦ uniformOn (Set.univ : Set (Finset.Icc 1 (i.val + 2)))) := by
  have hne_arr : Nonempty (BoatRankArray ℓ) := BoatRankArray.nonempty_of_two_le hℓ
  have hne_row1 : Nonempty (∀ i : Fin (ℓ - 1),
      {s : Finset ℕ // s ⊆ Finset.Icc 1 (ℓ - i.val) ∧ #s = 2}) :=
    ⟨(BoatRankArray.piEquiv hℓ hne_arr.some).1⟩
  have hcomp : (fun S : BoatSequence ℓ ↦ (rankArrayEquiv ℓ S).row2) =
      Prod.snd ∘ BoatRankArray.piEquiv hℓ ∘ rankArrayEquiv ℓ := by ext S i; simp
  rw [hcomp, ← Measure.map_map measurable_snd Measurable.of_discrete,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    (measurePreserving_rankArrayEquiv hℓ).map_eq, BoatRankArray.uniformMeasure_eq_uniformOn_univ,
    (BoatRankArray.piEquiv hℓ).map_uniformOn_univ, map_snd_uniformOn_univ, uniformOn_univ_pi_eq]

/-- Under `BoatSequence.uniformMeasure ℓ hℓ`, the `i`-th return-step relative rank
`(BoatSequence.rankArrayEquiv ℓ S).row2 i` has uniform law on `Finset.Icc 1 (i.val + 2)`. -/
theorem map_row2_apply_uniformMeasure {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin (ℓ - 2)) :
    (uniformMeasure ℓ hℓ).map (fun S ↦ (rankArrayEquiv ℓ S).row2 i) =
      uniformOn (Set.univ : Set (Finset.Icc 1 (i.val + 2))) := by
  have hne (k : Fin (ℓ - 2)) : Nonempty (Finset.Icc 1 (k.val + 2)) :=
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hcomp : (fun S : BoatSequence ℓ ↦ (rankArrayEquiv ℓ S).row2 i) =
      (fun r : ∀ k : Fin (ℓ - 2), Finset.Icc 1 (k.val + 2) ↦ r i) ∘
        fun S ↦ (rankArrayEquiv ℓ S).row2 := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) Measurable.of_discrete,
    map_row2_uniformMeasure hℓ, (measurePreserving_eval
      (fun k : Fin (ℓ - 2) ↦ uniformOn (Set.univ : Set (Finset.Icc 1 (k.val + 2)))) i).map_eq]

/-- Under `BoatSequence.uniformMeasure ℓ hℓ`, the return-step relative-rank coordinates
`S ↦ (BoatSequence.rankArrayEquiv ℓ S).row2 i` (`i : Fin (ℓ - 2)`) are mutually independent. -/
theorem iIndepFun_row2 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    iIndepFun (fun (i : Fin (ℓ - 2)) (S : BoatSequence ℓ) ↦ (rankArrayEquiv ℓ S).row2 i)
      (uniformMeasure ℓ hℓ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable),
    map_row2_uniformMeasure hℓ]
  congr 1; ext i : 1; exact (map_row2_apply_uniformMeasure hℓ i).symm

/-- Real `{0, 1}`-valued indicator of whether return trip `j` (`j < ℓ - 2`) chooses the highest
relative rank `j + 2` (equivalently, the most skilled person currently on the opposite shore),
extended by `0` for `ℓ - 2 ≤ j`. -/
def returnMaxInd {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) : ℝ :=
  if hj : j < ℓ - 2 then if ((rankArrayEquiv ℓ S).row2 ⟨j, hj⟩).val = j + 2 then 1 else 0 else 0

/-- Definitional unfolding of `BoatSequence.returnMaxInd`. -/
theorem returnMaxInd_def {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) :
    returnMaxInd j S =
      if hj : j < ℓ - 2 then
        if ((rankArrayEquiv ℓ S).row2 ⟨j, hj⟩).val = j + 2 then 1 else 0 else 0 := rfl

@[simp, grind =]
theorem returnMaxInd_of_lt {ℓ : ℕ} {j : ℕ} (hj : j < ℓ - 2) (S : BoatSequence ℓ) :
    returnMaxInd j S = if ((rankArrayEquiv ℓ S).row2 ⟨j, hj⟩).val = j + 2 then 1 else 0 :=
  dite_eq_left hj

@[simp, grind =]
theorem returnMaxInd_of_ge {ℓ : ℕ} {j : ℕ} (hj : ℓ - 2 ≤ j) (S : BoatSequence ℓ) :
    returnMaxInd j S = 0 :=
  dite_eq_right (not_lt.mpr hj)

/-- Every return-step indicator `BoatSequence.returnMaxInd j S` is nonnegative. -/
theorem returnMaxInd_nonneg {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) : 0 ≤ returnMaxInd j S := by
  rw [returnMaxInd_def]; split_ifs <;> norm_num

/-- Every return-step indicator `BoatSequence.returnMaxInd j S` is at most `1`. -/
theorem returnMaxInd_le_one {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) : returnMaxInd j S ≤ 1 := by
  rw [returnMaxInd_def]; split_ifs <;> norm_num

@[simp, grind =]
theorem returnMaxInd_sq {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) :
    (returnMaxInd j S) ^ 2 = returnMaxInd j S := by
  rw [returnMaxInd_def]; split_ifs <;> norm_num

/-- Exact indicator decomposition of `S.mostSkilledReturns`: as a real number,
`(S.mostSkilledReturns : ℝ)` equals the sum of `BoatSequence.returnMaxInd j S` over
`j ∈ Finset.range (ℓ - 2)`. -/
theorem cast_mostSkilledReturns_eq_sum_returnMaxInd {ℓ : ℕ} (S : BoatSequence ℓ) :
    (S.mostSkilledReturns : ℝ) = ∑ j ∈ Finset.range (ℓ - 2), returnMaxInd j S := by
  rw [S.mostSkilledReturns_eq_card_row2, Finset.card_filter, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [returnMaxInd_of_lt i.isLt]
  split_ifs <;> simp

/-- Under `BoatSequence.uniformMeasure ℓ hℓ`, the active return-step indicators
`BoatSequence.returnMaxInd j` (`j ∈ Finset.range (ℓ - 2)`) are mutually independent. -/
theorem iIndepFun_returnMaxInd {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    iIndepFun ((Finset.range (ℓ - 2)).restrict (returnMaxInd (ℓ := ℓ))) (uniformMeasure ℓ hℓ) := by
  let g (i : Fin (ℓ - 2)) (r : Finset.Icc 1 (i.val + 2)) : ℝ := if r.val = i.val + 2 then 1 else 0
  have hind_fin := (iIndepFun_row2 hℓ).comp g fun _ ↦ Measurable.of_discrete
  let emb : Finset.range (ℓ - 2) → Fin (ℓ - 2) := fun j ↦ ⟨j.val, Finset.mem_range.mp j.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  refine (hind_fin.precomp hemb).congr fun j ↦ .of_forall fun S ↦ ?_
  simp [Finset.restrict, emb, g, returnMaxInd_of_lt (Finset.mem_range.mp j.2)]

/-- Exact expectation of the `j`-th return-step indicator (`j < ℓ - 2`) under
`BoatSequence.uniformMeasure ℓ hℓ`: probability `1 / (j + 2)` that the most skilled person on the
opposite shore returns. -/
theorem integral_returnMaxInd {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {j : ℕ} (hj : j < ℓ - 2) :
    ∫ S, returnMaxInd j S ∂(uniformMeasure ℓ hℓ) = (1 : ℝ) / (j + 2) := by
  let ind : Finset.Icc 1 (j + 2) → ℝ := fun r ↦ if r.val = j + 2 then 1 else 0
  have hrew : (fun S : BoatSequence ℓ ↦ returnMaxInd j S) =
      fun S ↦ ind ((rankArrayEquiv ℓ S).row2 ⟨j, hj⟩) := funext fun S ↦ returnMaxInd_of_lt hj S
  rw [hrew, ← integral_map (φ := fun S : BoatSequence ℓ ↦ (rankArrayEquiv ℓ S).row2 ⟨j, hj⟩)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    map_row2_apply_uniformMeasure hℓ ⟨j, hj⟩, TauCeti.Probability.integral_uniformOn_univ]
  have hcard : Fintype.card (Finset.Icc 1 (j + 2)) = j + 2 := by
    rw [Fintype.card_coe, Nat.card_Icc]; omega
  let rMax : Finset.Icc 1 (j + 2) := ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hsum : ∑ r : Finset.Icc 1 (j + 2), ind r = 1 := by
    have heq (r : Finset.Icc 1 (j + 2)) : ind r = if r = rMax then 1 else 0 := by
      dsimp [ind, rMax]; simp [Subtype.ext_iff]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcard, hsum, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_ofNat, one_div]

/-- Exact expectation of `S.mostSkilledReturns` under `BoatSequence.uniformMeasure ℓ hℓ`: the
shifted harmonic sum `∑ j ∈ Finset.range (ℓ - 2), 1 / (j + 2)`. -/
theorem integral_mostSkilledReturns {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∫ S, (S.mostSkilledReturns : ℝ) ∂(uniformMeasure ℓ hℓ) =
      ∑ j ∈ Finset.range (ℓ - 2), (1 : ℝ) / (j + 2) := by
  simp_rw [cast_mostSkilledReturns_eq_sum_returnMaxInd]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact Finset.sum_congr rfl fun j hj ↦ integral_returnMaxInd hℓ (Finset.mem_range.mp hj)

/-- Exact centered variance `(1 / (j + 2)) * (1 - 1 / (j + 2))` of `BoatSequence.returnMaxInd j`
for `j < ℓ - 2` under `BoatSequence.uniformMeasure ℓ hℓ`. -/
theorem integral_returnMaxInd_sub_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {j : ℕ} (hj : j < ℓ - 2) :
    ∫ S, (returnMaxInd j S - 1 / (j + 2 : ℝ)) ^ 2 ∂(uniformMeasure ℓ hℓ) =
      (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ)) := by
  set p : ℝ := 1 / (j + 2 : ℝ)
  have hexp (S : BoatSequence ℓ) :
      (returnMaxInd j S - p) ^ 2 = (1 - 2 * p) * returnMaxInd j S + p ^ 2 := by
    calc (returnMaxInd j S - p) ^ 2
        = (returnMaxInd j S) ^ 2 - 2 * p * returnMaxInd j S + p ^ 2 := by ring
      _ = (1 - 2 * p) * returnMaxInd j S + p ^ 2 := by rw [returnMaxInd_sq]; ring
  simp_rw [hexp]
  rw [integral_add (.of_finite) (integrable_const _), integral_const_mul,
    integral_returnMaxInd hℓ hj, integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp [p]; ring

/-- Pointwise bound `|BoatSequence.returnMaxInd j S - 1 / (j + 2)| ≤ 1` for all `j : ℕ` and
`S : BoatSequence ℓ`. -/
theorem abs_returnMaxInd_sub_le_one {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) :
    |returnMaxInd j S - 1 / (j + 2 : ℝ)| ≤ 1 := by
  have hp0 : 0 ≤ 1 / (j + 2 : ℝ) := by positivity
  have hp1 : 1 / (j + 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact abs_le.mpr ⟨by linarith [returnMaxInd_nonneg j S], by linarith [returnMaxInd_le_one j S]⟩

/-- Pointwise cubic Lyapunov bound on centered return-step indicators: since
`|returnMaxInd j S - 1 / (j + 2)| ≤ 1`, its `(2 + 1)`-th power is bounded by its square. -/
theorem rpow_two_add_one_abs_returnMaxInd_sub_le_sq {ℓ : ℕ} (j : ℕ) (S : BoatSequence ℓ) :
    |returnMaxInd j S - 1 / (j + 2 : ℝ)| ^ (2 + (1 : ℝ)) ≤
      (returnMaxInd j S - 1 / (j + 2 : ℝ)) ^ 2 := by
  set u : ℝ := returnMaxInd j S - 1 / (j + 2 : ℝ)
  have hcast : (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hcast, Real.rpow_natCast]
  calc |u| ^ 3 = |u| * u ^ 2 := by rw [← sq_abs]; ring
    _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right (abs_returnMaxInd_sub_le_one j S) (sq_nonneg u)
    _ = u ^ 2 := one_mul _

end BoatSequence

/-- Exact expectation of `N.numBranchingEvents` under `RtcnCoords.uniformMeasure ℓ`
(`2 ≤ ℓ`): `1 + ∑ j ∈ Finset.range (ℓ - 2), 1 / (j + 2)`. -/
theorem RtcnCoords.integral_numBranchingEvents {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∫ N, (N.numBranchingEvents : ℝ) ∂(RtcnCoords.uniformMeasure ℓ (by omega)) =
      1 + ∑ j ∈ Finset.range (ℓ - 2), (1 : ℝ) / (j + 2) := by
  have hmp := RtcnCoords.measurePreserving_boatSequenceEquiv hℓ
  have hrew : (fun N : RtcnCoords ℓ ↦ (N.numBranchingEvents : ℝ)) =
      fun N ↦ ((RtcnCoords.boatSequenceEquiv hℓ N).mostSkilledReturns : ℝ) + 1 := by
    ext N
    exact_mod_cast RtcnCoords.numBranchingEvents_eq_mostSkilledReturns_add_one hℓ N
  rw [hrew, integral_add (.of_finite) (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, add_comm]
  congr 1; rw [← BoatSequence.integral_mostSkilledReturns hℓ, ← hmp.map_eq,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Exact expectation of `canonicalNumBranchingEvents R` under the canonical uniform measure
`PhylogeneticTree.rtcMeasure n` on `PhylogeneticTree.RankedTreeChildNetwork n.1`:
`1 + ∑ j ∈ Finset.range (n.1 - 2), 1 / (j + 2)`. -/
theorem integral_canonicalNumBranchingEvents (n : {m : ℕ // 2 ≤ m}) :
    ∫ R, (canonicalNumBranchingEvents R : ℝ) ∂(rtcMeasure n) =
      1 + ∑ j ∈ Finset.range (n.1 - 2), (1 : ℝ) / (j + 2) := by
  have hmp := measurePreserving_canonicalBoatSequenceEquiv n
  have hrew : (fun R : RankedTreeChildNetwork n.1 ↦ (canonicalNumBranchingEvents R : ℝ)) =
      fun R ↦ ((canonicalBoatSequenceEquiv n.2 R).mostSkilledReturns : ℝ) + 1 := by
    ext R
    exact_mod_cast canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one n.2 R
  rw [hrew, integral_add (.of_finite) (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, add_comm]
  congr 1; rw [← BoatSequence.integral_mostSkilledReturns n.2, ← hmp.map_eq,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Concrete `ℓ = 3` benchmark: the expected number of most-skilled return trips over the `6`
river-crossing boat sequences for `3` people is `1 / 2`. -/
theorem BoatSequence.integral_mostSkilledReturns_three :
    ∫ S, (S.mostSkilledReturns : ℝ) ∂(BoatSequence.uniformMeasure 3 (by decide)) = 1 / 2 := by
  rw [BoatSequence.integral_mostSkilledReturns (by decide)]; norm_num

/-- Concrete `ℓ = 3` benchmark: the expected number of branching events over the `6` bottom-up
coordinates in `RtcnCoords 3` is `3 / 2`. -/
theorem RtcnCoords.integral_numBranchingEvents_three :
    ∫ N, (N.numBranchingEvents : ℝ) ∂(RtcnCoords.uniformMeasure 3 (by decide)) =
      3 / 2 := by
  rw [RtcnCoords.integral_numBranchingEvents (by decide)]; norm_num

/-- Concrete `ℓ = 3` benchmark: the expected number of branching events over the `6` canonical
ranked tree-child networks in `PhylogeneticTree.RankedTreeChildNetwork 3` under `rtcMeasure` is
`3 / 2`. -/
theorem integral_canonicalNumBranchingEvents_three :
    ∫ R, (canonicalNumBranchingEvents R : ℝ) ∂(rtcMeasure ⟨3, by decide⟩) = 3 / 2 := by
  rw [integral_canonicalNumBranchingEvents]; norm_num

end BernoulliDecomposition

/-! ### 3. Elementary Telescoping Harmonic Asymptotics -/

section HarmonicAsymptotics

private lemma one_div_add_one_le_log_sub_log {m : ℕ} (hm : 1 ≤ m) :
    1 / (m + 1 : ℝ) ≤ Real.log (m + 1) - Real.log m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hlog : Real.log m - Real.log (m + 1) ≤ (m : ℝ) / (m + 1) - 1 := by
    rw [← Real.log_div hm_pos.ne' hm1_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
  have hfrac : (m : ℝ) / (m + 1) - 1 = -(1 / (m + 1 : ℝ)) := by
    field_simp [hm1_pos.ne']; ring
  linarith

private lemma log_sub_log_le_one_div {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m + 1) - Real.log m ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hlog : Real.log (m + 1) - Real.log m ≤ ((m : ℝ) + 1) / m - 1 := by
    rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  have hfrac : ((m : ℝ) + 1) / m - 1 = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']; ring
  linarith

private lemma sum_range_one_div_add_two_le_log (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2) ≤ Real.log (n + 2 : ℝ) := by
  have hterm : ∀ j ∈ Finset.range n,
      (1 : ℝ) / (j + 2) ≤ Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) := fun j _ ↦ by
    have h := one_div_add_one_le_log_sub_log (m := j + 1) (by omega)
    have h1 : ((j + 1 : ℕ) + 1 : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    have h2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rwa [h1, h2] at h
  have htele : ∑ j ∈ Finset.range n, (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
      Real.log (n + 1 : ℝ) := by
    have h := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) n
    simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h
  exact (Finset.sum_le_sum hterm).trans (htele ▸ Real.log_le_log (by positivity) (by linarith))

private lemma log_sub_one_le_sum_range_one_div_add_two (n : ℕ) :
    Real.log (n + 2 : ℝ) - 1 ≤ ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2) := by
  have hterm : ∀ j ∈ Finset.range n,
      Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2) ≤ (1 : ℝ) / (j + 2) := fun j _ ↦ by
    have h := log_sub_log_le_one_div (m := j + 2) (by omega)
    simpa [Nat.cast_add, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using h
  have htele : ∑ j ∈ Finset.range n, (Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2)) =
      Real.log (n + 2 : ℝ) - Real.log 2 := by
    have h := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) n
    simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using h
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)]
  linarith [Finset.sum_le_sum hterm]

private lemma abs_sum_range_one_div_add_two_sub_log_le (n : ℕ) :
    |(∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2)) - Real.log (n + 2 : ℝ)| ≤ 2 :=
  abs_le.mpr ⟨by linarith [log_sub_one_le_sum_range_one_div_add_two n],
    by linarith [sum_range_one_div_add_two_le_log n]⟩

private lemma sum_range_sq_one_div_add_two_le_one (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) ^ 2 ≤ 1 := by
  have hterm : ∀ j ∈ Finset.range n,
      (1 / (j + 2 : ℝ)) ^ 2 ≤ 1 / (j + 1 : ℝ) - 1 / (j + 2 : ℝ) := fun j _ ↦ by
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hj2 : (0 : ℝ) < j + 2 := by positivity
    have hsub : 1 / (j + 1 : ℝ) - 1 / (j + 2 : ℝ) = 1 / ((j + 1 : ℝ) * (j + 2 : ℝ)) := by
      field_simp [hj1.ne', hj2.ne']; ring
    rw [hsub, one_div_pow]
    exact one_div_le_one_div_of_le (mul_pos hj1 hj2) (by nlinarith)
  have htele : ∑ j ∈ Finset.range n, (1 / (j + 1 : ℝ) - 1 / (j + 2 : ℝ)) =
      1 - 1 / (n + 1 : ℝ) := by
    have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) n
    simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hnn : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
  linarith [Finset.sum_le_sum hterm]

private lemma log_add_two_pos (n : ℕ) : 0 < Real.log (n + 2 : ℝ) := Real.log_pos (by linarith)

private lemma tendsto_log_add_two_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

private lemma tendsto_inv_log_add_two :
    Tendsto (fun n : ℕ ↦ (Real.log (n + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_log_add_two_atTop

private lemma tendsto_inv_sqrt_log_add_two :
    Tendsto (fun n : ℕ ↦ (√(Real.log (n + 2 : ℝ)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_log_add_two_atTop)

private lemma tendsto_sum_bernoulliVar_div_log :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))) /
      Real.log (n + 2 : ℝ)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using tendsto_inv_log_add_two.const_mul 3)
  rw [Real.norm_eq_abs]
  have hlog : 0 < Real.log (n + 2 : ℝ) := log_add_two_pos n
  have hsplit : ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ)) =
      (∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2)) - ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq_nn : 0 ≤ ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnum_abs : |(∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))) -
      Real.log (n + 2 : ℝ)| ≤ 3 := by
    rw [hsplit]
    have h1 := abs_sum_range_one_div_add_two_sub_log_le n
    have h2 := sum_range_sq_one_div_add_two_le_one n
    rw [abs_le] at h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hquot : (∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))) /
      Real.log (n + 2 : ℝ) - 1 =
      ((∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))) -
        Real.log (n + 2 : ℝ)) / Real.log (n + 2 : ℝ) := by field_simp [hlog.ne']
  rw [hquot, abs_div, abs_of_pos hlog, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum_abs (inv_nonneg.mpr hlog.le)

private lemma tendsto_sum_harmonic_sub_log_div_sqrt_log :
    Tendsto (fun n : ℕ ↦ ((∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2)) - Real.log (n + 2 : ℝ)) /
      √(Real.log (n + 2 : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using tendsto_inv_sqrt_log_add_two.const_mul 2)
  rw [Real.norm_eq_abs, abs_div]
  have hsqrt : 0 < √(Real.log (n + 2 : ℝ)) := Real.sqrt_pos.mpr (log_add_two_pos n)
  rw [abs_of_pos hsqrt, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (abs_sum_range_one_div_add_two_sub_log_le n)
    (inv_nonneg.mpr hsqrt.le)

private lemma tendsto_rpow_neg_three_halves_mul_sum_bernoulliVar :
    Tendsto (fun n : ℕ ↦ (Real.log (n + 2 : ℝ)) ^ (-(3 / 2 : ℝ)) *
      ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))) atTop (𝓝 0) := by
  have htend : Tendsto (fun n : ℕ ↦ (Real.log (n + 2 : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_inv_sqrt_log_add_two.congr fun n ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (log_add_two_pos n).le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun n ↦ ?_)
    (fun n ↦ ?_)
  · refine mul_nonneg (Real.rpow_nonneg (log_add_two_pos n).le _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) ?_)
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ j + 2) (by positivity)]
  · have hlog : 0 < Real.log (n + 2 : ℝ) := log_add_two_pos n
    have hsum_le : ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ)) ≤
        Real.log (n + 2 : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (1 / (j + 2 : ℝ))]).trans
        (sum_range_one_div_add_two_le_log n)
    calc (Real.log (n + 2 : ℝ)) ^ (-(3 / 2 : ℝ)) *
            ∑ j ∈ Finset.range n, (1 / (j + 2 : ℝ)) * (1 - 1 / (j + 2 : ℝ))
        ≤ (Real.log (n + 2 : ℝ)) ^ (-(3 / 2 : ℝ)) * Real.log (n + 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hlog.le _)
      _ = (Real.log (n + 2 : ℝ)) ^ (-(3 / 2 : ℝ)) * (Real.log (n + 2 : ℝ)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (Real.log (n + 2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hlog]; congr 1; ring

/-- Uniform logarithmic approximation for the expected number of most-skilled return trips:
for all `2 ≤ ℓ`, `|𝔼[X_ℓ] - log ℓ| ≤ 2`. -/
theorem BoatSequence.abs_integral_mostSkilledReturns_sub_log_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    |(∫ S, (S.mostSkilledReturns : ℝ) ∂(BoatSequence.uniformMeasure ℓ hℓ)) - Real.log (ℓ : ℝ)| ≤
      2 := by
  rw [BoatSequence.integral_mostSkilledReturns hℓ]
  have hcast : (ℓ : ℝ) = ((ℓ - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (Nat.sub_add_cancel hℓ).symm
  rw [hcast]; exact abs_sum_range_one_div_add_two_sub_log_le (ℓ - 2)

end HarmonicAsymptotics

/-! ### 4. Central Limit Theorem for Boat Sequences and Ranked Tree-Child Networks -/

section CentralLimitTheorem

private def natEquivTwoLe : ℕ ≃o {ℓ : ℕ // 2 ≤ ℓ} where
  toFun n := ⟨n + 2, Nat.le_add_left 2 n⟩
  invFun ℓ := ℓ.val - 2
  left_inv n := by dsimp; omega
  right_inv ℓ := Subtype.ext (by dsimp; have := ℓ.2; omega)
  map_rel_iff' := by intro a b; simp [Subtype.mk_le_mk]

private lemma tendsto_measureReal_dist_ge_of_deterministic {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    {f g : (i : ι) → Ω i → ℝ} {d : ι → ℝ} {l : Filter ι}
    (hd_le : ∀ i ω, dist (f i ω) (g i ω) ≤ d i) (hd_lim : Tendsto d l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (f i ω) (g i ω)}) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.mp hd_lim).2 ε hε] with i hi
  rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist (f i ω) (g i ω)})
    fun ω hge ↦ not_lt_of_ge hge ((hd_le i ω).trans_lt hi), measureReal_empty]

private lemma tendstoInDistribution_subtype_two_le_of_add_two
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] [∀ m, DiscreteMeasurableSpace (Ω m)]
    {P : (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) → Measure (Ω ℓ.val)} [∀ ℓ, IsProbabilityMeasure (P ℓ)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {F : (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) → Ω ℓ.val → ℝ} {Z : Ω' → ℝ}
    (h_nat : TendstoInDistribution (fun n ↦ F (natEquivTwoLe n)) atTop Z
      (fun n ↦ P (natEquivTwoLe n)) P') :
    TendstoInDistribution F atTop Z P P' := by
  let laws : {ℓ : ℕ // 2 ≤ ℓ} → ProbabilityMeasure ℝ :=
    fun ℓ ↦ ⟨(P ℓ).map (F ℓ), inferInstance⟩
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, h_nat.aemeasurable_limit, ?_⟩
  exact (h_nat.tendsto.comp natEquivTwoLe.symm.tendsto_atTop).congr fun ℓ ↦
    congrArg laws (natEquivTwoLe.apply_symm_apply ℓ)

private lemma tendstoInDistribution_harmonicCentered_mostSkilledReturns
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (S : BoatSequence (n + 2)) ↦
        ((S.mostSkilledReturns : ℝ) - ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2)) /
          √(Real.log (n + 2 : ℝ)))
      atTop Z
      (fun n ↦ BoatSequence.uniformMeasure (n + 2) (Nat.le_add_left 2 n))
      P' := by
  let P : (n : ℕ) → Measure (BoatSequence (n + 2)) :=
    fun n ↦ BoatSequence.uniformMeasure (n + 2) (Nat.le_add_left 2 n)
  let σ : ℕ → ℝ := fun n ↦ √(Real.log (n + 2 : ℝ))
  let X : (n : ℕ) → ℕ → BoatSequence (n + 2) → ℝ :=
    fun n j S ↦ (BoatSequence.returnMaxInd j S - 1 / (j + 2 : ℝ)) / σ n
  have hσ_pos (n : ℕ) : 0 < σ n := Real.sqrt_pos.mpr (log_add_two_pos n)
  have hX_lyap :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ S, |X n j S| ^ (2 + (1 : ℝ)) ∂(P n))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_rpow_neg_three_halves_mul_sum_bernoulliVar
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun n ↦ ?_
    have hlog_pos : 0 < Real.log (n + 2 : ℝ) := log_add_two_pos n
    have hσ_rpow : (σ n)⁻¹ ^ 3 = (Real.log (n + 2 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [σ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlog_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hlog_pos.le]
      congr 1; norm_num
    rw [← hσ_rpow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < (n + 2) - 2 := Finset.mem_range.mp hj
    have hpt (S : BoatSequence (n + 2)) :
        |X n j S| ^ (2 + (1 : ℝ)) ≤
          (σ n)⁻¹ ^ 3 * (BoatSequence.returnMaxInd j S - 1 / (j + 2 : ℝ)) ^ 2 := by
      have hcast : (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
      dsimp only [X]
      rw [hcast, Real.rpow_natCast, abs_div, abs_of_pos (hσ_pos n), div_eq_inv_mul, mul_pow,
        ← Real.rpow_natCast |BoatSequence.returnMaxInd j S - 1 / (j + 2 : ℝ)| 3, ← hcast]
      exact mul_le_mul_of_nonneg_left
        (BoatSequence.rpow_two_add_one_abs_returnMaxInd_sub_le_sq j S) (by positivity)
    refine (integral_mono (.of_finite) (.of_finite) hpt).trans_eq ?_
    rw [integral_const_mul, BoatSequence.integral_returnMaxInd_sub_sq (Nat.le_add_left 2 n) hjk]
  have hX_indep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (P n) := by
    have hind0 : iIndepFun ((Finset.range n).restrict (BoatSequence.returnMaxInd (ℓ := n + 2)))
        (P n) := BoatSequence.iIndepFun_returnMaxInd (ℓ := n + 2) (Nat.le_add_left 2 n)
    exact (hind0.comp (fun j y ↦ (y - 1 / ((j.val : ℝ) + 2)) / σ n)
      (fun _ ↦ by fun_prop)).congr fun _ ↦ .of_forall fun _ ↦ rfl
  have hX_mean (n : ℕ) {j : ℕ} (hj : j < n) : ∫ S, X n j S ∂(P n) = 0 := by
    dsimp only [X]
    rw [integral_div, integral_sub (.of_finite) (integrable_const _),
      BoatSequence.integral_returnMaxInd (Nat.le_add_left 2 n) (by omega),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hX_var :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ S, X n j S ^ 2 ∂(P n))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one]
    refine tendsto_sum_bernoulliVar_div_log.congr fun n ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsq : ∀ S : BoatSequence (n + 2),
        X n j S ^ 2 =
          (BoatSequence.returnMaxInd j S - 1 / (j + 2 : ℝ)) ^ 2 / Real.log (n + 2 : ℝ) :=
      fun S ↦ by
        dsimp only [X, σ]
        rw [div_pow, Real.sq_sqrt (log_add_two_pos n).le]
    simp_rw [hsq]
    rw [integral_div,
      BoatSequence.integral_returnMaxInd_sub_sq (Nat.le_add_left 2 n) (Finset.mem_range.mp hj)]
  have hclt := tendstoInDistribution_sum_of_lyapunov (v := 1) (δ := 1) zero_lt_one
    (fun _ _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (fun _ _ _ ↦ .of_finite) hX_lyap hX_indep (fun n j hj ↦ hX_mean n hj) hX_var hZ
  refine hclt.congr (fun n ↦ .of_forall fun S ↦ ?_) .rfl
  dsimp only [X, σ]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    BoatSequence.cast_mostSkilledReturns_eq_sum_returnMaxInd S, Nat.add_sub_cancel]

namespace BoatSequence

/-- **Central limit theorem for boat sequences (`n + 2` `HasLaw` form)**: for any target random
variable `Z` with standard normal law `gaussianReal 0 1`, the standardized most-skilled return count
`((S.mostSkilledReturns : ℝ) - log (n + 2)) / √(log (n + 2))` under
`BoatSequence.uniformMeasure (n + 2)` converges in distribution to `Z` as `n → ∞`. -/
theorem tendstoInDistribution_mostSkilledReturns_add_two_of_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (S : BoatSequence (n + 2)) ↦
        ((S.mostSkilledReturns : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)))
      atTop Z
      (fun n ↦ uniformMeasure (n + 2) (Nat.le_add_left 2 n))
      P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_harmonicCentered_mostSkilledReturns hZ)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  refine tendsto_measureReal_dist_ge_of_deterministic _
    (d := fun n : ℕ ↦
      |((∑ j ∈ Finset.range n, (1 : ℝ) / (j + 2)) - Real.log (n + 2 : ℝ)) /
        √(Real.log (n + 2 : ℝ))|)
    (fun n S ↦ ?_) (by simpa only [abs_zero] using tendsto_sum_harmonic_sub_log_div_sqrt_log.abs) hε
  rw [Real.dist_eq]; refine le_of_eq (congrArg abs ?_); ring

/-- **Central limit theorem for boat sequences (`n + 2` form)**: as `n → ∞`, the standardized
most-skilled return count `((S.mostSkilledReturns : ℝ) - log (n + 2)) / √(log (n + 2))` on
`BoatSequence (n + 2)` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_mostSkilledReturns_add_two :
    TendstoInDistribution
      (fun (n : ℕ) (S : BoatSequence (n + 2)) ↦
        ((S.mostSkilledReturns : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformMeasure (n + 2) (Nat.le_add_left 2 n))
      (gaussianReal 0 1) :=
  tendstoInDistribution_mostSkilledReturns_add_two_of_hasLaw HasLaw.id

/-- **Central limit theorem for boat sequences (`HasLaw` form)**: for a boat sequence of `ℓ` people
(`2 ≤ ℓ`) chosen uniformly at random, `(X_ℓ - log ℓ) / √(log ℓ)` converges in distribution along
`Filter.atTop` to any random variable `Z` with standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_mostSkilledReturns_of_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) (S : BoatSequence ℓ.val) ↦
        ((S.mostSkilledReturns : ℝ) - Real.log (ℓ.val : ℝ)) / √(Real.log (ℓ.val : ℝ)))
      atTop Z (fun ℓ ↦ uniformMeasure ℓ.val ℓ.property) P' := by
  refine tendstoInDistribution_subtype_two_le_of_add_two ?_
  refine (tendstoInDistribution_mostSkilledReturns_add_two_of_hasLaw hZ).congr
    (fun n ↦ .of_forall fun S ↦ ?_) .rfl
  dsimp [natEquivTwoLe]; push_cast; rfl

/-- **Central limit theorem for boat sequences**: for a boat sequence of `ℓ` people (`2 ≤ ℓ`)
chosen uniformly at random from `BoatSequence ℓ`, the standardized number
`(X_ℓ - log ℓ) / √(log ℓ)` of return trips in which the most skilled person on the opposite shore
takes the boat back converges in distribution to `gaussianReal 0 1` as `ℓ → ∞`. -/
theorem tendstoInDistribution_mostSkilledReturns :
    TendstoInDistribution
      (fun (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) (S : BoatSequence ℓ.val) ↦
        ((S.mostSkilledReturns : ℝ) - Real.log (ℓ.val : ℝ)) / √(Real.log (ℓ.val : ℝ)))
      atTop (id : ℝ → ℝ) (fun ℓ ↦ uniformMeasure ℓ.val ℓ.property) (gaussianReal 0 1) :=
  tendstoInDistribution_mostSkilledReturns_of_hasLaw HasLaw.id

end BoatSequence

namespace RtcnCoords

/-- **Bienvenu–Lambert–Steel central limit theorem on `RtcnCoords` (`n + 2` `HasLaw` form)**:
for a bottom-up coordinate `N : RtcnCoords (n + 2)` chosen uniformly at random, the standardized
number of branching events `((N.numBranchingEvents : ℝ) - log (n + 2)) / √(log (n + 2))` converges
in distribution to any `Z` with law `gaussianReal 0 1` as `n → ∞`. -/
theorem tendstoInDistribution_numBranchingEvents_add_two_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (N : RtcnCoords (n + 2)) ↦
        ((N.numBranchingEvents : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)))
      atTop Z (fun n ↦ uniformMeasure (n + 2) (Nat.le_add_left 1 (n + 1))) P' := by
  let P_rtcn : (n : ℕ) → Measure (RtcnCoords (n + 2)) :=
    fun n ↦ uniformMeasure (n + 2) (Nat.le_add_left 1 (n + 1))
  let F_boat (n : ℕ) (S : BoatSequence (n + 2)) : ℝ :=
    ((S.mostSkilledReturns : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ))
  let X_pull (n : ℕ) (N : RtcnCoords (n + 2)) : ℝ :=
    F_boat n (boatSequenceEquiv (Nat.le_add_left 2 n) N)
  have hboat := BoatSequence.tendstoInDistribution_mostSkilledReturns_add_two_of_hasLaw hZ
  have hpull : TendstoInDistribution X_pull atTop Z P_rtcn P' := by
    refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, hboat.aemeasurable_limit,
      hboat.tendsto.congr fun n ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    dsimp only [ProbabilityMeasure.coe_mk, X_pull, P_rtcn]
    have hmp := measurePreserving_boatSequenceEquiv (ℓ := n + 2) (Nat.le_add_left 2 n)
    have hcomp : (fun N ↦ F_boat n (boatSequenceEquiv (Nat.le_add_left 2 n) N)) =
        F_boat n ∘ boatSequenceEquiv (Nat.le_add_left 2 n) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp.map_eq]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hpull
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  refine tendsto_measureReal_dist_ge_of_deterministic _
    (d := fun n : ℕ ↦ (√(Real.log (n + 2 : ℝ)))⁻¹) (fun n N ↦ ?_) tendsto_inv_sqrt_log_add_two hε
  rw [Real.dist_eq]; dsimp only [X_pull, F_boat]
  have hb : (N.numBranchingEvents : ℝ) =
      ((boatSequenceEquiv (Nat.le_add_left 2 n) N).mostSkilledReturns : ℝ) + 1 := by
    exact_mod_cast numBranchingEvents_eq_mostSkilledReturns_add_one (Nat.le_add_left 2 n) N
  have hsqrt : 0 < √(Real.log (n + 2 : ℝ)) := Real.sqrt_pos.mpr (log_add_two_pos n)
  have hdiff :
      ((N.numBranchingEvents : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)) -
          (((boatSequenceEquiv (Nat.le_add_left 2 n) N).mostSkilledReturns : ℝ) -
            Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)) =
        (√(Real.log (n + 2 : ℝ)))⁻¹ := by rw [hb]; field_simp [hsqrt.ne']; ring
  rw [hdiff, abs_of_pos (inv_pos.mpr hsqrt)]

/-- **Bienvenu–Lambert–Steel central limit theorem on `RtcnCoords` (`n + 2` form)**: as
`n → ∞`, `((N.numBranchingEvents : ℝ) - log (n + 2)) / √(log (n + 2))` on
`RtcnCoords (n + 2)` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_numBranchingEvents_add_two :
    TendstoInDistribution
      (fun (n : ℕ) (N : RtcnCoords (n + 2)) ↦
        ((N.numBranchingEvents : ℝ) - Real.log (n + 2 : ℝ)) / √(Real.log (n + 2 : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformMeasure (n + 2) (Nat.le_add_left 1 (n + 1)))
      (gaussianReal 0 1) :=
  tendstoInDistribution_numBranchingEvents_add_two_hasLaw HasLaw.id

/-- **Bienvenu–Lambert–Steel central limit theorem on `RtcnCoords` (`HasLaw` form)**: for a
bottom-up coordinate on `ℓ` leaves (`2 ≤ ℓ`) chosen uniformly at random,
`((N.numBranchingEvents : ℝ) - log ℓ) / √(log ℓ)` converges in distribution along `Filter.atTop` to
any random variable `Z` with standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_numBranchingEvents_of_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) (N : RtcnCoords ℓ.val) ↦
        ((N.numBranchingEvents : ℝ) - Real.log (ℓ.val : ℝ)) / √(Real.log (ℓ.val : ℝ)))
      atTop Z (fun ℓ ↦ uniformMeasure ℓ.val (Nat.one_le_of_lt ℓ.property)) P' := by
  refine tendstoInDistribution_subtype_two_le_of_add_two ?_
  refine (tendstoInDistribution_numBranchingEvents_add_two_hasLaw hZ).congr
    (fun n ↦ .of_forall fun N ↦ ?_) .rfl
  dsimp [natEquivTwoLe]; push_cast; rfl

/-- **Bienvenu–Lambert–Steel central limit theorem on `RtcnCoords`**: for a bottom-up coordinate
on `ℓ` leaves (`2 ≤ ℓ`) chosen uniformly at random from `RtcnCoords ℓ`, the standardized number of
branching events `((N.numBranchingEvents : ℝ) - log ℓ) / √(log ℓ)` converges in distribution to
`gaussianReal 0 1` as `ℓ → ∞`. -/
theorem tendstoInDistribution_numBranchingEvents :
    TendstoInDistribution
      (fun (ℓ : {ℓ : ℕ // 2 ≤ ℓ}) (N : RtcnCoords ℓ.val) ↦
        ((N.numBranchingEvents : ℝ) - Real.log (ℓ.val : ℝ)) / √(Real.log (ℓ.val : ℝ)))
      atTop (id : ℝ → ℝ) (fun ℓ ↦ uniformMeasure ℓ.val (Nat.one_le_of_lt ℓ.property))
      (gaussianReal 0 1) :=
  tendstoInDistribution_numBranchingEvents_of_hasLaw HasLaw.id

end RtcnCoords

/-- **Canonical Bienvenu–Lambert–Steel central limit theorem (`HasLaw` form)**: for a canonical
ranked tree-child network `R : PhylogeneticTree.RankedTreeChildNetwork n.1` (`n : {m : ℕ // 2 ≤ m}`)
chosen uniformly under `PhylogeneticTree.rtcMeasure n`, the standardized branching-event count
`((canonicalNumBranchingEvents R : ℝ) - log n.1) / √(log n.1)` converges in distribution along
`Filter.atTop` to any random variable `Z` with standard normal law `gaussianReal 0 1`. -/
theorem tendstoInDistribution_canonicalNumBranchingEvents_of_hasLaw
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : {m : ℕ // 2 ≤ m}) (R : RankedTreeChildNetwork n.1) ↦
        ((canonicalNumBranchingEvents R : ℝ) - Real.log (n.1 : ℝ)) / √(Real.log (n.1 : ℝ)))
      atTop Z rtcMeasure P' := by
  let F_boat (n : {m : ℕ // 2 ≤ m}) (S : BoatSequence n.1) : ℝ :=
    ((S.mostSkilledReturns : ℝ) - Real.log (n.1 : ℝ)) / √(Real.log (n.1 : ℝ))
  let X_pull (n : {m : ℕ // 2 ≤ m}) (R : RankedTreeChildNetwork n.1) : ℝ :=
    F_boat n (canonicalBoatSequenceEquiv n.2 R)
  have hboat := BoatSequence.tendstoInDistribution_mostSkilledReturns_of_hasLaw hZ
  have hpull : TendstoInDistribution X_pull atTop Z rtcMeasure P' := by
    refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, hboat.aemeasurable_limit,
      hboat.tendsto.congr fun n ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    dsimp only [ProbabilityMeasure.coe_mk, X_pull]
    have hmp := measurePreserving_canonicalBoatSequenceEquiv n
    have hcomp : (fun R ↦ F_boat n (canonicalBoatSequenceEquiv n.2 R)) =
        F_boat n ∘ canonicalBoatSequenceEquiv n.2 := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp.map_eq]
  have hd_lim :
      Tendsto (fun n : {m : ℕ // 2 ≤ m} ↦ (√(Real.log (n.1 : ℝ)))⁻¹) atTop (𝓝 0) := by
    refine (tendsto_inv_sqrt_log_add_two.comp natEquivTwoLe.symm.tendsto_atTop).congr fun n ↦ ?_
    dsimp [natEquivTwoLe]
    have hcast : ((n.1 - 2 : ℕ) : ℝ) + 2 = (n.1 : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel n.2
    rw [hcast]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hpull
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  refine tendsto_measureReal_dist_ge_of_deterministic _
    (d := fun n : {m : ℕ // 2 ≤ m} ↦ (√(Real.log (n.1 : ℝ)))⁻¹) (fun n R ↦ ?_) hd_lim hε
  rw [Real.dist_eq]; dsimp only [X_pull, F_boat]
  have hb : (canonicalNumBranchingEvents R : ℝ) =
      ((canonicalBoatSequenceEquiv n.2 R).mostSkilledReturns : ℝ) + 1 := by
    exact_mod_cast canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one n.2 R
  have hlog_pos : 0 < Real.log (n.1 : ℝ) := by
    have h := log_add_two_pos (n.1 - 2)
    have hcast : ((n.1 - 2 : ℕ) : ℝ) + 2 = (n.1 : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel n.2
    rwa [hcast] at h
  have hsqrt : 0 < √(Real.log (n.1 : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hdiff :
      ((canonicalNumBranchingEvents R : ℝ) - Real.log (n.1 : ℝ)) / √(Real.log (n.1 : ℝ)) -
          (((canonicalBoatSequenceEquiv n.2 R).mostSkilledReturns : ℝ) -
            Real.log (n.1 : ℝ)) / √(Real.log (n.1 : ℝ)) =
        (√(Real.log (n.1 : ℝ)))⁻¹ := by rw [hb]; field_simp [hsqrt.ne']; ring
  rw [hdiff, abs_of_pos (inv_pos.mpr hsqrt)]

/-- **Canonical Bienvenu–Lambert–Steel central limit theorem (Corollary 2.7)**: for a canonical
ranked tree-child network `R : PhylogeneticTree.RankedTreeChildNetwork n.1` (`n : {m : ℕ // 2 ≤ m}`)
chosen uniformly at random under `PhylogeneticTree.rtcMeasure n`, the standardized number of
branching events `((canonicalNumBranchingEvents R : ℝ) - log n.1) / √(log n.1)` converges in
distribution to `gaussianReal 0 1` as `n → ∞`. -/
theorem tendstoInDistribution_canonicalNumBranchingEvents :
    TendstoInDistribution
      (fun (n : {m : ℕ // 2 ≤ m}) (R : RankedTreeChildNetwork n.1) ↦
        ((canonicalNumBranchingEvents R : ℝ) - Real.log (n.1 : ℝ)) / √(Real.log (n.1 : ℝ)))
      atTop (id : ℝ → ℝ) rtcMeasure (gaussianReal 0 1) :=
  tendstoInDistribution_canonicalNumBranchingEvents_of_hasLaw HasLaw.id

end CentralLimitTheorem

end Papers.arxiv_2105_10137

end
