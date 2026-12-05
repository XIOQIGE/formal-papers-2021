module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2101_02995.CycleBlowup

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform $m$-Arc Random Subgraph Model and Second-Moment Concentration

Defines the uniform $m$-arc random subgraph space `subgraphsWithEdges k ℓ m` of the directed cycle
blow-up $D_{k,\ell}$, the canonical uniform probability measure `randomSubgraphMeasure k ℓ m` via
`ProbabilityTheory.uniformOn`, the derangement and permutation count random variables
`derangementRV` and `permRV`, uniform expectation `unifExpect` (identified with the Bochner
integral via `TauCeti.Probability.Distributions.Uniform.Finite`), exact first- and second-moment
sum identities, and second-moment Chebyshev concentration for ratios of positive random variables
via `ProbabilityTheory.meas_ge_le_variance_div_sq` (`Mathlib.Probability.Moments.Variance`) from
Section 2.2 of `01_05_21.tex` (`arXiv:2101.02995v1`).

## Main declarations

- `Papers.«arxiv-2101.02995».subgraphsWithEdges`,
  `Papers.«arxiv-2101.02995».card_subgraphsWithEdges`,
  `Papers.«arxiv-2101.02995».subgraphsWithEdges_nonempty`,
  `Papers.«arxiv-2101.02995».card_subgraphsWithEdges_filter_subset`.
- `Papers.«arxiv-2101.02995».randomSubgraphMeasure`,
  `Papers.«arxiv-2101.02995».isProbabilityMeasure_randomSubgraphMeasure`,
  `Papers.«arxiv-2101.02995».randomSubgraphMeasure_real_apply`,
  `Papers.«arxiv-2101.02995».randomSubgraphMeasure_real_subset`.
- `Papers.«arxiv-2101.02995».derangementRV`, `Papers.«arxiv-2101.02995».permRV`,
  `Papers.«arxiv-2101.02995».unifExpect`,
  `Papers.«arxiv-2101.02995».integral_uniformOn_finset_eq`,
  `Papers.«arxiv-2101.02995».unifExpect_eq_integral`,
  `Papers.«arxiv-2101.02995».unifExpect_derangementRV_eq`,
  `Papers.«arxiv-2101.02995».unifExpect_permRV_eq`,
  `Papers.«arxiv-2101.02995».unifExpect_derangementRV_sq_eq_sum`,
  `Papers.«arxiv-2101.02995».unifExpect_permRV_sq_eq_sum`.
- `Papers.«arxiv-2101.02995».variance_uniformOn_finset_eq`,
  `Papers.«arxiv-2101.02995».uniformOn_real_ge_le_variance_div_sq`,
  `Papers.«arxiv-2101.02995».uniformOn_real_ge_lt_of_second_moment`,
  `Papers.«arxiv-2101.02995».uniformOn_ratio_close_ge_of_second_moment`,
  `Papers.«arxiv-2101.02995».randomSubgraphMeasure_ratio_close_ge`,
  `Papers.«arxiv-2101.02995».exists_mem_ratio_close_of_second_moment`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`), Section 2.2
  (lines 301–306, 332, 365–369, 415, 458): `subgraphsWithEdges`, `randomSubgraphMeasure`,
  `derangementRV`, `permRV`, `unifExpect`, `unifExpect_eq_integral`,
  `unifExpect_derangementRV_eq`, `unifExpect_permRV_eq`,
  `unifExpect_derangementRV_sq_eq_sum`, `unifExpect_permRV_sq_eq_sum`,
  `uniformOn_ratio_close_ge_of_second_moment`, `randomSubgraphMeasure_ratio_close_ge`,
  `exists_mem_ratio_close_of_second_moment`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section RandomSubgraphAndSecondMoment

/-- The finite set of all `m`-arc subgraphs of `cycleBlowup k ℓ`. -/
def subgraphsWithEdges (k ℓ m : ℕ) :
    Finset (Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) :=
  (cycleBlowupArcs k ℓ).powersetCard m

/-- Definitional unfolding of `subgraphsWithEdges`. -/
lemma subgraphsWithEdges_def (k ℓ m : ℕ) :
    subgraphsWithEdges k ℓ m = (cycleBlowupArcs k ℓ).powersetCard m := rfl

/-- Membership in `subgraphsWithEdges k ℓ m`. -/
@[simp]
theorem mem_subgraphsWithEdges_iff {k ℓ m : ℕ}
    {E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))} :
    E ∈ subgraphsWithEdges k ℓ m ↔ E ⊆ cycleBlowupArcs k ℓ ∧ E.card = m :=
  Finset.mem_powersetCard

/-- Number of `m`-arc subgraphs of `cycleBlowup k ℓ`. -/
theorem card_subgraphsWithEdges (k ℓ m : ℕ) :
    (subgraphsWithEdges k ℓ m).card = (k ^ 2 * ℓ).choose m := by
  rw [subgraphsWithEdges_def, Finset.card_powersetCard, card_cycleBlowupArcs]

/-- When `m ≤ k^2 * ℓ`, `subgraphsWithEdges k ℓ m` is nonempty. -/
theorem subgraphsWithEdges_nonempty {k ℓ m : ℕ} (hm : m ≤ k ^ 2 * ℓ) :
    (subgraphsWithEdges k ℓ m).Nonempty := by
  rw [← Finset.card_pos, card_subgraphsWithEdges]
  exact Nat.choose_pos hm

/-- Number of `m`-arc subgraphs of `cycleBlowup k ℓ` containing a given arc subset `A`. -/
theorem card_subgraphsWithEdges_filter_subset {k ℓ m : ℕ}
    (A : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)))
    (hA : A ⊆ cycleBlowupArcs k ℓ) (hAm : A.card ≤ m) :
    ((subgraphsWithEdges k ℓ m).filter fun E ↦ A ⊆ E).card =
      (k ^ 2 * ℓ - A.card).choose (m - A.card) := by
  rw [subgraphsWithEdges_def, Finset.card_filter_powersetCard_subset A _ m hA hAm,
    card_cycleBlowupArcs]

/-- Canonical uniform probability measure on `subgraphsWithEdges k ℓ m`, modeling `G_{k, ℓ}(m)`. -/
noncomputable def randomSubgraphMeasure (k ℓ m : ℕ) :
    MeasureTheory.Measure (Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) :=
  ProbabilityTheory.uniformOn (subgraphsWithEdges k ℓ m : Set _)

/-- Definitional unfolding of `randomSubgraphMeasure`. -/
lemma randomSubgraphMeasure_def (k ℓ m : ℕ) :
    randomSubgraphMeasure k ℓ m =
      ProbabilityTheory.uniformOn (subgraphsWithEdges k ℓ m : Set _) := rfl

/-- When `m ≤ k^2 * ℓ`, `randomSubgraphMeasure k ℓ m` is a probability measure. -/
theorem isProbabilityMeasure_randomSubgraphMeasure {k ℓ m : ℕ} (hm : m ≤ k ^ 2 * ℓ) :
    MeasureTheory.IsProbabilityMeasure (randomSubgraphMeasure k ℓ m) := by
  rw [randomSubgraphMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn
    (subgraphsWithEdges k ℓ m).finite_toSet (subgraphsWithEdges_nonempty hm)

/-- Real probability of a preimage event `f ⁻¹' t` under `ProbabilityTheory.uniformOn (Ω : Set α)`,
computed via `Finset.measureReal_map_uniformOn_finset_apply`. -/
theorem uniformOn_finset_real_map_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (Ω : Finset α) (f : α → β)
    {t : Set β} (ht : MeasurableSet t) [DecidablePred (fun ω ↦ f ω ∈ t)] :
    (ProbabilityTheory.uniformOn (Ω : Set α)).real (f ⁻¹' t) =
      ((Ω.filter fun ω ↦ f ω ∈ t).card : ℝ) / (Ω.card : ℝ) := by
  rw [← MeasureTheory.map_measureReal_apply_of_aemeasurable
    (Finset.aemeasurable_uniformOn_finset Ω f) ht,
    Finset.measureReal_map_uniformOn_finset_apply Ω f ht]
  congr 2
  exact congrArg Finset.card (by ext ω; simp)

/-- Real probability of an arbitrary event `t : Set α` under `ProbabilityTheory.uniformOn`. -/
theorem uniformOn_finset_real_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω : Finset α) (t : Set α) [DecidablePred (· ∈ t)] :
    (ProbabilityTheory.uniformOn (Ω : Set α)).real t =
      ((Ω.filter fun ω ↦ ω ∈ t).card : ℝ) / (Ω.card : ℝ) := by
  have hfin : ((Ω : Set α) ∩ t).Finite := Ω.finite_toSet.inter_of_left t
  have h1 : (ProbabilityTheory.uniformOn (Ω : Set α)).real t =
      (ProbabilityTheory.uniformOn (Ω : Set α)).real ((Ω : Set α) ∩ t) := by
    simp only [MeasureTheory.measureReal_def,
      ProbabilityTheory.uniformOn_inter_self Ω.finite_toSet]
  rw [h1]
  classical
  have h2 := uniformOn_finset_real_map_apply Ω id hfin.measurableSet
  simp only [Set.preimage_id, id_eq] at h2
  rw [h2]
  congr 2
  exact congrArg Finset.card (by
    ext ω
    simp only [Finset.mem_filter, Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩)

/-- Real probability of an event `t` under `randomSubgraphMeasure k ℓ m`. -/
theorem randomSubgraphMeasure_real_apply (k ℓ m : ℕ)
    (t : Set (Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)))) [DecidablePred (· ∈ t)] :
    (randomSubgraphMeasure k ℓ m).real t =
      (((subgraphsWithEdges k ℓ m).filter fun E ↦ E ∈ t).card : ℝ) /
        ((subgraphsWithEdges k ℓ m).card : ℝ) := by
  rw [randomSubgraphMeasure_def]
  exact uniformOn_finset_real_apply (subgraphsWithEdges k ℓ m) t

/-- Exact edge-containment probability `P[A ⊆ G_{k, ℓ}(m)]` under `randomSubgraphMeasure k ℓ m`. -/
theorem randomSubgraphMeasure_real_subset {k ℓ m : ℕ}
    (A : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)))
    (hA : A ⊆ cycleBlowupArcs k ℓ) (hAm : A.card ≤ m) :
    (randomSubgraphMeasure k ℓ m).real {E | A ⊆ E} =
      ((k ^ 2 * ℓ - A.card).choose (m - A.card) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ) := by
  rw [randomSubgraphMeasure_real_apply, card_subgraphsWithEdges]
  have hcard :
      ((subgraphsWithEdges k ℓ m).filter fun E ↦ E ∈ ({E | A ⊆ E} : Set _)).card =
        (k ^ 2 * ℓ - A.card).choose (m - A.card) := by
    simpa only [Set.mem_ofPred_eq] using card_subgraphsWithEdges_filter_subset A hA hAm
  rw [hcard]

/-- The derangement count of `ofArcFinset E` as a real random variable on arc subsets. -/
noncomputable def derangementRV (k ℓ : ℕ)
    (E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) : ℝ :=
  (derangementCount (ofArcFinset E) : ℝ)

/-- Definitional unfolding of `derangementRV`. -/
lemma derangementRV_def (k ℓ : ℕ) (E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) :
    derangementRV k ℓ E = (derangementCount (ofArcFinset E) : ℝ) := rfl

/-- The permutation count of `ofArcFinset E` as a real random variable on arc subsets. -/
noncomputable def permRV (k ℓ : ℕ) (E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) : ℝ :=
  (permCount (ofArcFinset E) : ℝ)

/-- Definitional unfolding of `permRV`. -/
lemma permRV_def (k ℓ : ℕ) (E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))) :
    permRV k ℓ E = (permCount (ofArcFinset E) : ℝ) := rfl

/-- Uniform expectation of a real-valued function `Z` over `subgraphsWithEdges k ℓ m`. -/
noncomputable def unifExpect (k ℓ m : ℕ)
    (Z : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) → ℝ) : ℝ :=
  (∑ E ∈ subgraphsWithEdges k ℓ m, Z E) / ((subgraphsWithEdges k ℓ m).card : ℝ)

/-- Definitional unfolding of `unifExpect`. -/
lemma unifExpect_def (k ℓ m : ℕ)
    (Z : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) → ℝ) :
    unifExpect k ℓ m Z =
      (∑ E ∈ subgraphsWithEdges k ℓ m, Z E) / ((subgraphsWithEdges k ℓ m).card : ℝ) := rfl

/-- Finite uniform average equals the Bochner integral against `ProbabilityTheory.uniformOn`,
via `Finset.integral_uniformOn_finset`. -/
theorem integral_uniformOn_finset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω : Finset α) (Z : α → ℝ) :
    (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ) =
      ∫ ω, Z ω ∂ProbabilityTheory.uniformOn (Ω : Set α) := by
  rw [Finset.integral_uniformOn_finset Ω Z, smul_eq_mul, inv_mul_eq_div]

/-- `unifExpect k ℓ m Z` equals the Bochner integral against `randomSubgraphMeasure k ℓ m`. -/
theorem unifExpect_eq_integral (k ℓ m : ℕ)
    (Z : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) → ℝ) :
    unifExpect k ℓ m Z = ∫ E, Z E ∂randomSubgraphMeasure k ℓ m := by
  rw [unifExpect_def, randomSubgraphMeasure_def, integral_uniformOn_finset_eq]

private theorem derangementRV_eq_sum {k ℓ : ℕ}
    {E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))} (hE : E ⊆ cycleBlowupArcs k ℓ) :
    derangementRV k ℓ E =
      ∑ D ∈ derangementFinset (cycleBlowup k ℓ),
        if permArcs D ⊆ E then (1 : ℝ) else 0 := by
  have hsub :
      ((derangementFinset (cycleBlowup k ℓ)).filter fun D ↦ permArcs D ⊆ E) =
        derangementFinset (ofArcFinset E) := by
    ext D
    simp only [Finset.mem_filter, mem_derangementFinset_iff, isDerangement_ofArcFinset_iff]
    exact ⟨fun ⟨hD, hDE⟩ ↦ ⟨hDE, hD.2⟩,
      fun ⟨hDE, hne⟩ ↦ ⟨⟨isPerm_cycleBlowup_iff_permArcs_subset.mpr (hDE.trans hE), hne⟩, hDE⟩⟩
  rw [derangementRV_def, derangementCount_eq_card_derangementFinset, ← hsub, Finset.card_filter]
  push_cast
  rfl

private theorem permRV_eq_sum {k ℓ : ℕ}
    {E : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ))} (hE : E ⊆ cycleBlowupArcs k ℓ) :
    permRV k ℓ E =
      ∑ P ∈ permFinset (cycleBlowup k ℓ), if permArcs P ⊆ E then (1 : ℝ) else 0 := by
  have hsub :
      ((permFinset (cycleBlowup k ℓ)).filter fun P ↦ permArcs P ⊆ E) =
        permFinset (ofArcFinset E) := by
    ext P
    simp only [Finset.mem_filter, mem_permFinset_iff, isPerm_ofArcFinset_iff]
    exact ⟨fun ⟨_, hPE⟩ ↦ hPE,
      fun hPE ↦ ⟨isPerm_cycleBlowup_iff_permArcs_subset.mpr (hPE.trans hE), hPE⟩⟩
  rw [permRV_def, permCount_eq_card_permFinset, ← hsub, Finset.card_filter]
  push_cast
  rfl

private theorem sum_subgraphsWithEdges_ite_subset {k ℓ m : ℕ}
    (A : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)))
    (hA : A ⊆ cycleBlowupArcs k ℓ) (hAm : A.card ≤ m) :
    (∑ E ∈ subgraphsWithEdges k ℓ m, if A ⊆ E then (1 : ℝ) else 0) =
      ((k ^ 2 * ℓ - A.card).choose (m - A.card) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_subgraphsWithEdges_filter_subset A hA hAm

/-- Exact first moment of `derangementRV k ℓ` under `G_{k, ℓ}(m)` when `k * ℓ ≤ m` and `2 ≤ ℓ`. -/
theorem unifExpect_derangementRV_eq {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : k * ℓ ≤ m) :
    unifExpect k ℓ m (derangementRV k ℓ) =
      ((k.factorial : ℝ) ^ ℓ) *
        (((k ^ 2 * ℓ - k * ℓ).choose (m - k * ℓ) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)) := by
  rw [unifExpect_def, card_subgraphsWithEdges]
  have hsum :
      ∑ E ∈ subgraphsWithEdges k ℓ m, derangementRV k ℓ E =
        ∑ E ∈ subgraphsWithEdges k ℓ m,
          ∑ D ∈ derangementFinset (cycleBlowup k ℓ),
            if permArcs D ⊆ E then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun E hE ↦ derangementRV_eq_sum (mem_subgraphsWithEdges_iff.mp hE).1
  rw [hsum, Finset.sum_comm]
  have hterm : ∀ D ∈ derangementFinset (cycleBlowup k ℓ),
      (∑ E ∈ subgraphsWithEdges k ℓ m, if permArcs D ⊆ E then (1 : ℝ) else 0) =
        ((k ^ 2 * ℓ - k * ℓ).choose (m - k * ℓ) : ℝ) := by
    intro D hD
    rw [mem_derangementFinset_iff, isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero hℓ] at hD
    have hcardD : (permArcs D).card = k * ℓ := by
      rw [card_permArcs_cycleBlowup hℓ hD.1, hD.2, Nat.sub_zero]
    simpa only [hcardD] using sum_subgraphsWithEdges_ite_subset (permArcs D)
      (isPerm_cycleBlowup_iff_permArcs_subset.mp hD.1) (hcardD ▸ hm)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← derangementCount_eq_card_derangementFinset, derangementCount_cycleBlowup k ℓ hℓ,
    mul_div_assoc]
  push_cast
  rfl

/-- Exact first moment of `permRV k ℓ` under `G_{k, ℓ}(m)` when `k * ℓ ≤ m` and `2 ≤ ℓ`. -/
theorem unifExpect_permRV_eq {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : k * ℓ ≤ m) :
    unifExpect k ℓ m (permRV k ℓ) =
      ∑ i ∈ Finset.range (k + 1),
        ((k.choose i * (k - i).factorial : ℝ) ^ ℓ) *
          (((k ^ 2 * ℓ - (k - i) * ℓ).choose (m - (k - i) * ℓ) : ℝ) /
            ((k ^ 2 * ℓ).choose m : ℝ)) := by
  rw [unifExpect_def, card_subgraphsWithEdges]
  have hsum :
      ∑ E ∈ subgraphsWithEdges k ℓ m, permRV k ℓ E =
        ∑ E ∈ subgraphsWithEdges k ℓ m,
          ∑ P ∈ permFinset (cycleBlowup k ℓ),
            if permArcs P ⊆ E then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun E hE ↦ permRV_eq_sum (mem_subgraphsWithEdges_iff.mp hE).1
  rw [hsum, Finset.sum_comm]
  have hterm : ∀ P ∈ permFinset (cycleBlowup k ℓ),
      (∑ E ∈ subgraphsWithEdges k ℓ m, if permArcs P ⊆ E then (1 : ℝ) else 0) =
        ((k ^ 2 * ℓ - (k - fixedPerPart k ℓ (by omega) P) * ℓ).choose
          (m - (k - fixedPerPart k ℓ (by omega) P) * ℓ) : ℝ) := by
    intro P hP
    rw [mem_permFinset_iff] at hP
    have hcardP : (permArcs P).card = (k - fixedPerPart k ℓ (by omega) P) * ℓ :=
      card_permArcs_cycleBlowup hℓ hP
    have hPm : (permArcs P).card ≤ m :=
      hcardP ▸ (Nat.mul_le_mul_right ℓ (Nat.sub_le k _)).trans hm
    simpa only [hcardP] using sum_subgraphsWithEdges_ite_subset (permArcs P)
      (isPerm_cycleBlowup_iff_permArcs_subset.mp hP) hPm
  rw [Finset.sum_congr rfl hterm]
  have hmaps :
      (permFinset (cycleBlowup k ℓ) : Set (Equiv.Perm (Fin k × Fin ℓ))).MapsTo
        (fun P ↦ fixedPerPart k ℓ (by omega) P) (Finset.range (k + 1)) := fun P _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact fixedPerPart_le (by omega) P
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range (k + 1),
      (∑ P ∈ permFinset (cycleBlowup k ℓ) with fixedPerPart k ℓ (by omega) P = i,
          ((k ^ 2 * ℓ - (k - fixedPerPart k ℓ (by omega) P) * ℓ).choose
            (m - (k - fixedPerPart k ℓ (by omega) P) * ℓ) : ℝ)) =
        ((k.choose i * (k - i).factorial : ℝ) ^ ℓ) *
          ((k ^ 2 * ℓ - (k - i) * ℓ).choose (m - (k - i) * ℓ) : ℝ) := by
    intro i _
    have hcongr :
        ∑ P ∈ permFinset (cycleBlowup k ℓ) with fixedPerPart k ℓ (by omega) P = i,
            ((k ^ 2 * ℓ - (k - fixedPerPart k ℓ (by omega) P) * ℓ).choose
              (m - (k - fixedPerPart k ℓ (by omega) P) * ℓ) : ℝ) =
          ∑ _P ∈ permFinset (cycleBlowup k ℓ) with fixedPerPart k ℓ (by omega) _P = i,
            ((k ^ 2 * ℓ - (k - i) * ℓ).choose (m - (k - i) * ℓ) : ℝ) :=
      Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_permFinset_fixedPerPart k ℓ i hℓ]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hfib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _

private theorem unifExpect_sq_eq_sum_helper {k ℓ m : ℕ}
    (S : Finset (Equiv.Perm (Fin k × Fin ℓ)))
    (Z : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) → ℝ)
    (hZ : ∀ E ∈ subgraphsWithEdges k ℓ m,
      Z E = ∑ f ∈ S, if permArcs f ⊆ E then (1 : ℝ) else 0)
    (hsub : ∀ f ∈ S, permArcs f ⊆ cycleBlowupArcs k ℓ)
    (hle : ∀ f ∈ S, ∀ g ∈ S, (permArcs f ∪ permArcs g).card ≤ m) :
    unifExpect k ℓ m (fun E ↦ (Z E) ^ 2) =
      ∑ f ∈ S, ∑ g ∈ S,
        (((k ^ 2 * ℓ - (permArcs f ∪ permArcs g).card).choose
          (m - (permArcs f ∪ permArcs g).card) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)) := by
  rw [unifExpect_def, card_subgraphsWithEdges]
  have hsum :
      ∑ E ∈ subgraphsWithEdges k ℓ m, (Z E) ^ 2 =
        ∑ E ∈ subgraphsWithEdges k ℓ m,
          ∑ f ∈ S, ∑ g ∈ S, if permArcs f ∪ permArcs g ⊆ E then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [hZ E hE, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hf : permArcs f ⊆ E <;> by_cases hg : permArcs g ⊆ E <;>
      simp [Finset.union_subset_iff, hf, hg]
  rw [hsum, Finset.sum_comm]
  have hswap :
      ∑ f ∈ S, ∑ E ∈ subgraphsWithEdges k ℓ m,
          ∑ g ∈ S, (if permArcs f ∪ permArcs g ⊆ E then (1 : ℝ) else 0) =
        ∑ f ∈ S, ∑ g ∈ S,
          ((k ^ 2 * ℓ - (permArcs f ∪ permArcs g).card).choose
            (m - (permArcs f ∪ permArcs g).card) : ℝ) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    exact sum_subgraphsWithEdges_ite_subset (permArcs f ∪ permArcs g)
      (Finset.union_subset (hsub f hf) (hsub g hg)) (hle f hf g hg)
  rw [hswap, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _

/-- Exact second moment formula for `derangementRV k ℓ` under `G_{k, ℓ}(m)` when
`2 * k * ℓ ≤ m` and `2 ≤ ℓ`. -/
theorem unifExpect_derangementRV_sq_eq_sum {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 * k * ℓ ≤ m) :
    unifExpect k ℓ m (fun E ↦ (derangementRV k ℓ E) ^ 2) =
      ∑ D ∈ derangementFinset (cycleBlowup k ℓ),
        ∑ D' ∈ derangementFinset (cycleBlowup k ℓ),
          (((k ^ 2 * ℓ - (permArcs D ∪ permArcs D').card).choose
            (m - (permArcs D ∪ permArcs D').card) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)) := by
  refine unifExpect_sq_eq_sum_helper _ _
    (fun E hE ↦ derangementRV_eq_sum (mem_subgraphsWithEdges_iff.mp hE).1)
    (fun D hD ↦ isPerm_cycleBlowup_iff_permArcs_subset.mp
      (mem_derangementFinset_iff.mp hD).isPerm) ?_
  intro D hD D' hD'
  rw [mem_derangementFinset_iff, isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero hℓ] at hD hD'
  have hcD : (permArcs D).card = k * ℓ := by
    rw [card_permArcs_cycleBlowup hℓ hD.1, hD.2, Nat.sub_zero]
  have hcD' : (permArcs D').card = k * ℓ := by
    rw [card_permArcs_cycleBlowup hℓ hD'.1, hD'.2, Nat.sub_zero]
  exact (Finset.card_union_le _ _).trans (by rw [hcD, hcD']; linarith)

/-- Exact second moment formula for `permRV k ℓ` under `G_{k, ℓ}(m)` when
`2 * k * ℓ ≤ m` and `2 ≤ ℓ`. -/
theorem unifExpect_permRV_sq_eq_sum {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 * k * ℓ ≤ m) :
    unifExpect k ℓ m (fun E ↦ (permRV k ℓ E) ^ 2) =
      ∑ P ∈ permFinset (cycleBlowup k ℓ),
        ∑ P' ∈ permFinset (cycleBlowup k ℓ),
          (((k ^ 2 * ℓ - (permArcs P ∪ permArcs P').card).choose
            (m - (permArcs P ∪ permArcs P').card) : ℝ) / ((k ^ 2 * ℓ).choose m : ℝ)) := by
  refine unifExpect_sq_eq_sum_helper _ _
    (fun E hE ↦ permRV_eq_sum (mem_subgraphsWithEdges_iff.mp hE).1)
    (fun P hP ↦ isPerm_cycleBlowup_iff_permArcs_subset.mp (mem_permFinset_iff.mp hP)) ?_
  intro P hP P' hP'
  rw [mem_permFinset_iff] at hP hP'
  have hcP : (permArcs P).card ≤ k * ℓ := by
    rw [card_permArcs_cycleBlowup hℓ hP]
    exact Nat.mul_le_mul_right ℓ (Nat.sub_le k _)
  have hcP' : (permArcs P').card ≤ k * ℓ := by
    rw [card_permArcs_cycleBlowup hℓ hP']
    exact Nat.mul_le_mul_right ℓ (Nat.sub_le k _)
  exact (Finset.card_union_le _ _).trans (by linarith)

/-- Every real-valued function on `α` is in `L^p` under `ProbabilityTheory.uniformOn (Ω : Set α)`
for any finite set `Ω : Finset α`. -/
theorem memLp_uniformOn_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Ω : Finset α) (Z : α → ℝ) (p : ENNReal) :
    MeasureTheory.MemLp Z p (ProbabilityTheory.uniformOn (Ω : Set α)) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  · have := ProbabilityTheory.isProbabilityMeasure_uniformOn Ω.finite_toSet hΩ
    have hZm : MeasureTheory.AEStronglyMeasurable Z
        (ProbabilityTheory.uniformOn (Ω : Set α)) :=
      (Finset.aemeasurable_uniformOn_finset Ω Z).aestronglyMeasurable
    refine MeasureTheory.MemLp.of_bound hZm (Ω.sup' hΩ fun ω ↦ |Z ω|) ?_
    rw [MeasureTheory.ae_iff, ProbabilityTheory.uniformOn_eq_zero_iff Ω.finite_toSet]
    ext ω
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, Real.norm_eq_abs, not_not]
    exact fun hω ↦ Finset.le_sup' (fun x ↦ |Z x|) hω

/-- Variance of `Z` under `ProbabilityTheory.uniformOn (Ω : Set α)` for nonempty finite `Ω`. -/
theorem variance_uniformOn_finset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω : Finset α} (hΩ : Ω.Nonempty) (Z : α → ℝ) :
    ProbabilityTheory.variance Z (ProbabilityTheory.uniformOn (Ω : Set α)) =
      ((∑ ω ∈ Ω, (Z ω) ^ 2) / (Ω.card : ℝ)) -
        ((∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)) ^ 2 := by
  have := ProbabilityTheory.isProbabilityMeasure_uniformOn Ω.finite_toSet hΩ
  rw [ProbabilityTheory.variance_eq_sub (memLp_uniformOn_finset Ω Z 2)]
  simp only [Pi.pow_apply, ← integral_uniformOn_finset_eq]

/-- Canonical Chebyshev inequality on `ProbabilityTheory.uniformOn (Ω : Set α)` in real measure
form, derived from `ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
theorem uniformOn_real_ge_le_variance_div_sq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω : Finset α} (hΩ : Ω.Nonempty) (Z : α → ℝ)
    {c : ℝ} (hc : 0 < c) :
    (ProbabilityTheory.uniformOn (Ω : Set α)).real
        {ω | c ≤ |Z ω - (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)|} ≤
      ProbabilityTheory.variance Z (ProbabilityTheory.uniformOn (Ω : Set α)) / c ^ 2 := by
  have := ProbabilityTheory.isProbabilityMeasure_uniformOn Ω.finite_toSet hΩ
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_uniformOn_finset Ω Z 2) hc
  rw [← integral_uniformOn_finset_eq] at hcheb
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg c)) hcheb

/-- Second-moment Chebyshev bound on `ProbabilityTheory.uniformOn (Ω : Set α)`: if
`E[Z ^ 2] / E[Z] ^ 2 < 1 + δ ^ 2 * η` with positive mean and `δ > 0`, the relative
deviation event `{δ * μ ≤ |Z - μ|}` has probability strictly less than `η`. -/
theorem uniformOn_real_ge_lt_of_second_moment {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω : Finset α} (hΩ : Ω.Nonempty) (Z : α → ℝ)
    {δ η : ℝ} (hδ₀ : 0 < δ)
    (hμ : 0 < (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ))
    (hZ2 : ((∑ ω ∈ Ω, (Z ω) ^ 2) / (Ω.card : ℝ)) /
        ((∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 * η) :
    (ProbabilityTheory.uniformOn (Ω : Set α)).real
        {ω | δ * ((∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)) ≤
          |Z ω - (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)|} < η := by
  set μ : ℝ := (∑ ω ∈ Ω, Z ω) / (Ω.card : ℝ)
  set μ2 : ℝ := (∑ ω ∈ Ω, (Z ω) ^ 2) / (Ω.card : ℝ)
  have hcheb := uniformOn_real_ge_le_variance_div_sq hΩ Z (mul_pos hδ₀ hμ)
  rw [variance_uniformOn_finset_eq hΩ Z] at hcheb
  have hμ2_lt : μ2 - μ ^ 2 < η * (δ * μ) ^ 2 := by
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hμ)).mp hZ2
    linarith [show (δ ^ 2 * η) * μ ^ 2 = η * (δ * μ) ^ 2 by ring]
  have hdiv_lt : (μ2 - μ ^ 2) / (δ * μ) ^ 2 < η :=
    (div_lt_iff₀ (sq_pos_of_pos (mul_pos hδ₀ hμ))).mpr hμ2_lt
  exact hcheb.trans_lt hdiv_lt

private lemma ratio_bounds_of_rel_error {x y μX μY δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hμX : 0 < μX) (hμY : 0 < μY) (hx : |x - μX| ≤ δ * μX) (hy : |y - μY| ≤ δ * μY) :
    0 < y ∧ ((1 - δ) / (1 + δ)) * (μX / μY) ≤ x / y ∧
      x / y ≤ ((1 + δ) / (1 - δ)) * (μX / μY) := by
  have hx_bounds := abs_sub_le_iff.mp hx
  have hy_bounds := abs_sub_le_iff.mp hy
  have hx_lo : (1 - δ) * μX ≤ x := by linarith
  have hx_hi : x ≤ (1 + δ) * μX := by linarith
  have hy_lo : (1 - δ) * μY ≤ y := by linarith
  have hy_hi : y ≤ (1 + δ) * μY := by linarith
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have h1pδ : 0 < 1 + δ := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos h1mδ hμY) hy_lo
  have hx_nonneg : 0 ≤ x := le_trans (mul_pos h1mδ hμX).le hx_lo
  refine ⟨hy_pos, ?_, ?_⟩
  · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1pδ hμY) hy_pos]
    exact mul_le_mul hx_lo hy_hi hy_pos.le hx_nonneg
  · rw [div_mul_div_comm, div_le_div_iff₀ hy_pos (mul_pos h1mδ hμY)]
    exact mul_le_mul hx_hi hy_lo (mul_pos h1mδ hμY).le (mul_pos h1pδ hμX).le

/-- Probabilistic second-moment ratio concentration on `ProbabilityTheory.uniformOn (Ω : Set α)`:
if the normalized second moments of `X` and `Y` are strictly below `1 + δ ^ 2 * (η / 2)` with
positive means and `0 < δ < 1`, then with probability strictly greater than `1 - η`, a sample
`ω ∈ Ω` satisfies relative error `≤ δ` for both `X` and `Y`, `0 < Y ω`, and ratio `X ω / Y ω`
within factor `(1 ± δ) / (1 ∓ δ)` of the ratio of means. -/
theorem uniformOn_ratio_close_ge_of_second_moment {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω : Finset α) (hΩ : Ω.Nonempty) (X Y : α → ℝ)
    {δ η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hμX : 0 < (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ))
    (hμY : 0 < (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ))
    (hX2 : ((∑ ω ∈ Ω, (X ω) ^ 2) / (Ω.card : ℝ)) /
        ((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 * (η / 2))
    (hY2 : ((∑ ω ∈ Ω, (Y ω) ^ 2) / (Ω.card : ℝ)) /
        ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 * (η / 2)) :
    1 - η < (ProbabilityTheory.uniformOn (Ω : Set α)).real
      {ω | ω ∈ Ω ∧
        |X ω - (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)| ≤ δ * ((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) ∧
        |Y ω - (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)| ≤ δ * ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)) ∧
        0 < Y ω ∧
        ((1 - δ) / (1 + δ)) *
            (((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) / ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ))) ≤
          X ω / Y ω ∧
        X ω / Y ω ≤
          ((1 + δ) / (1 - δ)) *
            (((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) / ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)))} := by
  have := ProbabilityTheory.isProbabilityMeasure_uniformOn Ω.finite_toSet hΩ
  set μ := ProbabilityTheory.uniformOn (Ω : Set α)
  set μX : ℝ := (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)
  set μY : ℝ := (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)
  set good : Set α := {ω | ω ∈ Ω ∧ |X ω - μX| ≤ δ * μX ∧ |Y ω - μY| ≤ δ * μY ∧ 0 < Y ω ∧
    ((1 - δ) / (1 + δ)) * (μX / μY) ≤ X ω / Y ω ∧
    X ω / Y ω ≤ ((1 + δ) / (1 - δ)) * (μX / μY)}
  set badX : Set α := {ω | δ * μX ≤ |X ω - μX|}
  set badY : Set α := {ω | δ * μY ≤ |Y ω - μY|}
  have hbadX : μ.real badX < η / 2 :=
    uniformOn_real_ge_lt_of_second_moment hΩ X hδ₀ hμX hX2
  have hbadY : μ.real badY < η / 2 :=
    uniformOn_real_ge_lt_of_second_moment hΩ Y hδ₀ hμY hY2
  have hsub : (Ω : Set α) ⊆ good ∪ (badX ∪ badY) := by
    intro ω hωΩ
    by_cases hX : δ * μX ≤ |X ω - μX|
    · exact Or.inr (Or.inl hX)
    by_cases hY : δ * μY ≤ |Y ω - μY|
    · exact Or.inr (Or.inr hY)
    push Not at hX hY
    obtain ⟨hY_pos, hlo, hhi⟩ := ratio_bounds_of_rel_error hδ₀ hδ₁ hμX hμY hX.le hY.le
    exact Or.inl ⟨Finset.mem_coe.mp hωΩ, hX.le, hY.le, hY_pos, hlo, hhi⟩
  have hΩ_one : μ.real (Ω : Set α) = 1 := by
    rw [MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_self Ω.finite_toSet hΩ,
      ENNReal.toReal_one]
  have hle1 : μ.real (Ω : Set α) ≤ μ.real (good ∪ (badX ∪ badY)) :=
    MeasureTheory.measureReal_mono hsub
  have hle2 : μ.real (good ∪ (badX ∪ badY)) ≤ μ.real good + (μ.real badX + μ.real badY) :=
    (MeasureTheory.measureReal_union_le good (badX ∪ badY)).trans
      (add_le_add_right (MeasureTheory.measureReal_union_le badX badY) _)
  linarith

/-- Probabilistic second-moment ratio concentration for `randomSubgraphMeasure k ℓ m`:
when `m ≤ k ^ 2 * ℓ`, if `X` and `Y` have positive expectations and normalized second moments
strictly below `1 + δ ^ 2 * (η / 2)` (`0 < δ < 1`), then the good ratio event has probability
strictly greater than `1 - η` under `randomSubgraphMeasure k ℓ m`. -/
theorem randomSubgraphMeasure_ratio_close_ge {k ℓ m : ℕ} (hm : m ≤ k ^ 2 * ℓ)
    (X Y : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) → ℝ)
    {δ η : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hμX : 0 < unifExpect k ℓ m X) (hμY : 0 < unifExpect k ℓ m Y)
    (hX2 : unifExpect k ℓ m (fun E ↦ (X E) ^ 2) / (unifExpect k ℓ m X) ^ 2 <
      1 + δ ^ 2 * (η / 2))
    (hY2 : unifExpect k ℓ m (fun E ↦ (Y E) ^ 2) / (unifExpect k ℓ m Y) ^ 2 <
      1 + δ ^ 2 * (η / 2)) :
    1 - η < (randomSubgraphMeasure k ℓ m).real
      {E | E ∈ subgraphsWithEdges k ℓ m ∧
        |X E - unifExpect k ℓ m X| ≤ δ * unifExpect k ℓ m X ∧
        |Y E - unifExpect k ℓ m Y| ≤ δ * unifExpect k ℓ m Y ∧
        0 < Y E ∧
        ((1 - δ) / (1 + δ)) * (unifExpect k ℓ m X / unifExpect k ℓ m Y) ≤ X E / Y E ∧
        X E / Y E ≤ ((1 + δ) / (1 - δ)) * (unifExpect k ℓ m X / unifExpect k ℓ m Y)} := by
  rw [randomSubgraphMeasure_def]
  simp only [unifExpect_def] at hμX hμY hX2 hY2 ⊢
  exact uniformOn_ratio_close_ge_of_second_moment (subgraphsWithEdges k ℓ m)
    (subgraphsWithEdges_nonempty hm) X Y hδ₀ hδ₁ hμX hμY hX2 hY2

/-- Finite second-moment concentration: if the normalized second moments of `X` and `Y` on a
nonempty finite sample space `Ω` are strictly below `1 + δ ^ 2 / 2` (`0 < δ < 1`) with positive
means, then some sample point `ω ∈ Ω` has both `X ω` and `Y ω` within relative error `δ` of their
means and ratio `X ω / Y ω` within factor `(1 ± δ) / (1 ∓ δ)` of the ratio of means. -/
theorem exists_mem_ratio_close_of_second_moment {α : Type*} (Ω : Finset α) (hΩ : Ω.Nonempty)
    (X Y : α → ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hμX : 0 < (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ))
    (hμY : 0 < (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ))
    (hX2 : ((∑ ω ∈ Ω, (X ω) ^ 2) / (Ω.card : ℝ)) /
      ((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 / 2)
    (hY2 : ((∑ ω ∈ Ω, (Y ω) ^ 2) / (Ω.card : ℝ)) /
      ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 / 2) :
    ∃ ω ∈ Ω,
      |X ω - (∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)| ≤ δ * ((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) ∧
      |Y ω - (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)| ≤ δ * ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)) ∧
      0 < Y ω ∧
      ((1 - δ) / (1 + δ)) *
          (((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) / ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ))) ≤
        X ω / Y ω ∧
      X ω / Y ω ≤
        ((1 + δ) / (1 - δ)) *
          (((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) / ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ))) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hX2' : ((∑ ω ∈ Ω, (X ω) ^ 2) / (Ω.card : ℝ)) /
      ((∑ ω ∈ Ω, X ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 * ((1 : ℝ) / 2) := by
    simpa [div_eq_mul_inv] using hX2
  have hY2' : ((∑ ω ∈ Ω, (Y ω) ^ 2) / (Ω.card : ℝ)) /
      ((∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ)) ^ 2 < 1 + δ ^ 2 * ((1 : ℝ) / 2) := by
    simpa [div_eq_mul_inv] using hY2
  have hprob := uniformOn_ratio_close_ge_of_second_moment Ω hΩ X Y hδ₀ hδ₁ hμX hμY hX2' hY2'
  rw [sub_self] at hprob
  exact MeasureTheory.nonempty_of_measureReal_ne_zero hprob.ne'

end RandomSubgraphAndSecondMoment

end Papers.arxiv_2101_02995
