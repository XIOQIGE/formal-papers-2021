/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2112_13348.Dynamics

/-!
# Nondeterministic Mixed Hegselmann–Krause Models, Measurability, and Specializations

This module formalizes the nondeterministic group-interaction and pair-interaction mixed
Hegselmann–Krause stochastic processes, measurability of opinion trajectories on
`EuclideanSpace ℝ (Fin d)`, and the three canonical specializations of Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`, Section 1, lines 109–146): synchronous
Hegselmann–Krause, asynchronous Hegselmann–Krause, and the Deffuant model.

## Main declarations

- **Active stubbornness and discrete support**:
  `Papers.arxiv_2112_13348.activeAgents`,
  `Papers.arxiv_2112_13348.maxActiveStubbornness`,
  `Papers.arxiv_2112_13348.discreteSupport`.
- **Group and pair interaction models and measurability**:
  `Papers.arxiv_2112_13348.groupUpdateGraph`,
  `Papers.arxiv_2112_13348.pairUpdateGraph`,
  `Papers.arxiv_2112_13348.IsGroupMixedHK`,
  `Papers.arxiv_2112_13348.IsPairMixedHK`,
  `Papers.arxiv_2112_13348.measurable_mixedHKTrajectory_apply`.
- **Canonical specializations**:
  `Papers.arxiv_2112_13348.syncHKStubbornness`,
  `Papers.arxiv_2112_13348.isGroupMixedHK_syncHK`,
  `Papers.arxiv_2112_13348.asyncHKMeasure`,
  `Papers.arxiv_2112_13348.asyncHKStubbornness`,
  `Papers.arxiv_2112_13348.isGroupMixedHK_asyncHK`,
  `Papers.arxiv_2112_13348.mixedHKStep_deffuant_left`,
  `Papers.arxiv_2112_13348.deffuantMeasure`,
  `Papers.arxiv_2112_13348.deffuantMatching`,
  `Papers.arxiv_2112_13348.deffuantStubbornness`,
  `Papers.arxiv_2112_13348.isPairMixedHK_deffuant`,
  `Papers.arxiv_2112_13348.isPairMixedHK_deffuant_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.13348`):
- Nondeterministic interaction assumptions (`main.tex`, lines 117–123, 152):
  `Papers.arxiv_2112_13348.activeAgents`, `Papers.arxiv_2112_13348.maxActiveStubbornness`,
  `Papers.arxiv_2112_13348.discreteSupport`, `Papers.arxiv_2112_13348.groupUpdateGraph`,
  `Papers.arxiv_2112_13348.pairUpdateGraph`, `Papers.arxiv_2112_13348.IsGroupMixedHK`,
  `Papers.arxiv_2112_13348.IsPairMixedHK`.
- Canonical HK and Deffuant specializations (`main.tex`, lines 109–113, 141–146):
  `Papers.arxiv_2112_13348.syncHKStubbornness`, `Papers.arxiv_2112_13348.asyncHKMeasure`,
  `Papers.arxiv_2112_13348.asyncHKStubbornness`, `Papers.arxiv_2112_13348.deffuantMeasure`,
  `Papers.arxiv_2112_13348.deffuantMatching`, `Papers.arxiv_2112_13348.deffuantStubbornness`.

## Formalization notes

In `main.tex` line 120 (`arXiv:2112.13348`), the pair-interaction bullet writes both
$U_t = \{(i, j) \in [n]^2 : \alpha_i(t) < 1 \text{ or } \alpha_j(t) < 1\}$ and
$S \subset \{\text{all matchings in } G(0)\}$; for $n \ge 3$, the set of pairs with at least one
non-stubborn endpoint is not a matching whenever any $\alpha_i(t) < 1$, and allowing a matched pair
with one stubborn endpoint refutes Corollary 6 (asymptotic $\delta$-triviality; see
`## Formalization Notes` in `Papers/arxiv_2112_13348/README.md`).
Accordingly, `Papers.arxiv_2112_13348.IsPairMixedHK` models $U_t$ as a random matching in
$G(0)$ whose vertex support equals $\{i : \alpha_i(t) < 1\}$, matching the Deffuant specialization
on line 144 and the prose on line 152.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2112_13348

/-! ### 1. Active Stubbornness -/

section ActiveStubbornness

variable {V : Type*} [Fintype V]

/-- The finite set of **active** (non-absolutely-stubborn) agents `{i : V | α i < 1}`. -/
noncomputable def activeAgents (α : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun i ↦ α i < 1

@[simp, grind =] theorem mem_activeAgents {α : V → ℝ} {i : V} : i ∈ activeAgents α ↔ α i < 1 := by
  classical change i ∈ Finset.univ.filter (fun j ↦ α j < 1) ↔ _; simp

/-- Measurability of `activeAgents` composed with a measurable vector `α`. -/
theorem measurable_activeAgents {Ω : Type*} [MeasurableSpace Ω] {α : Ω → V → ℝ}
    (hα : Measurable α) : Measurable fun ω ↦ activeAgents (α ω) := by
  rw [measurable_finset_iff]; intro i; simp_rw [mem_activeAgents]
  exact measurableSet_setOfPred.mp (measurableSet_lt ((measurable_pi_apply i).comp hα)
    measurable_const)

/-- Maximum stubbornness among active agents, coerced from
`(activeAgents α).sup (fun i ↦ Real.toNNReal (α i))` (`0` when all `α i ≥ 1`). -/
noncomputable def maxActiveStubbornness (α : V → ℝ) : ℝ :=
  (((activeAgents α).sup fun i ↦ Real.toNNReal (α i) : ℝ≥0) : ℝ)

theorem maxActiveStubbornness_def (α : V → ℝ) :
    maxActiveStubbornness α =
      (((activeAgents α).sup fun i ↦ Real.toNNReal (α i) : ℝ≥0) : ℝ) := rfl

theorem maxActiveStubbornness_nonneg (α : V → ℝ) : 0 ≤ maxActiveStubbornness α :=
  NNReal.coe_nonneg _

/-- `maxActiveStubbornness α` is strictly less than `1` on any finite agent set. -/
theorem maxActiveStubbornness_lt_one (α : V → ℝ) : maxActiveStubbornness α < 1 := by
  rw [maxActiveStubbornness_def]
  exact_mod_cast (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i hi ↦
    Real.toNNReal_lt_one.mpr (mem_activeAgents.mp hi)

theorem maxActiveStubbornness_le_one (α : V → ℝ) : maxActiveStubbornness α ≤ 1 :=
  (maxActiveStubbornness_lt_one α).le

/-- Every active agent's stubbornness `α i < 1` is bounded above by `maxActiveStubbornness α`. -/
theorem le_maxActiveStubbornness_of_lt_one {α : V → ℝ} {i : V} (hi : α i < 1) :
    α i ≤ maxActiveStubbornness α :=
  (Real.le_coe_toNNReal (α i)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ Real.toNNReal (α j))
      (mem_activeAgents.mpr hi)))

/-- When all `α i` are nonnegative, `maxActiveStubbornness α` coincides with
`sSup (α '' {i : V | α i < 1})`. -/
theorem maxActiveStubbornness_eq_sSup {α : V → ℝ} (hα : ∀ i : V, 0 ≤ α i) :
    maxActiveStubbornness α = sSup (α '' {i : V | α i < 1}) := by
  classical
  have himage : (↑((activeAgents α).image α) : Set ℝ) = α '' {i : V | α i < 1} := by ext r; simp
  rw [← himage]
  rcases (activeAgents α).eq_empty_or_nonempty with hempty | hne
  · simp [maxActiveStubbornness_def, hempty]
  · rw [csSup_eq_of_forall_le_of_forall_lt_exists_gt (Finset.coe_nonempty.mpr (hne.image α))]
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_image] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      exact le_maxActiveStubbornness_of_lt_one (mem_activeAgents.mp hi)
    · intro w hw
      obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ Real.toNNReal (α j)
      have hsup' : (activeAgents α).sup (fun j ↦ Real.toNNReal (α j)) = Real.toNNReal (α i) := by
        rw [← Finset.sup'_eq_sup hne]; exact hsup
      have hval : maxActiveStubbornness α = α i := by
        rw [maxActiveStubbornness_def, hsup', Real.coe_toNNReal _ (hα i)]
      exact ⟨α i, Finset.mem_coe.mpr (Finset.mem_image_of_mem α hi), hval ▸ hw⟩

private lemma measurable_finset_sup_nnreal {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ≥0} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup fun i ↦ f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih =>
    simp_rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s')).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Measurability of `maxActiveStubbornness` composed with a measurable `α`. -/
theorem measurable_maxActiveStubbornness {Ω : Type*} [MeasurableSpace Ω] {α : Ω → V → ℝ}
    (hα : Measurable α) : Measurable fun ω ↦ maxActiveStubbornness (α ω) := by
  classical
  have hpoint : ∀ ω : Ω, maxActiveStubbornness (α ω) =
      (((Finset.univ : Finset V).sup fun i ↦
        if α ω i < 1 then Real.toNNReal (α ω i) else 0 : ℝ≥0) : ℝ) := fun ω ↦ by
    rw [maxActiveStubbornness_def]; congr 1
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · have hi' : α ω i < 1 := mem_activeAgents.mp hi
      simpa [hi'] using Finset.le_sup (f := fun j ↦
        if α ω j < 1 then Real.toNNReal (α ω j) else (0 : ℝ≥0)) (Finset.mem_univ i)
    · by_cases hi' : α ω i < 1
      · simpa [hi'] using Finset.le_sup (f := fun j ↦ Real.toNNReal (α ω j))
          (mem_activeAgents.mpr hi')
      · simp [hi']
  simp_rw [hpoint]
  exact NNReal.continuous_coe.measurable.comp
    (measurable_finset_sup_nnreal Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_lt ((measurable_pi_apply i).comp hα) measurable_const)
        (continuous_real_toNNReal.measurable.comp ((measurable_pi_apply i).comp hα))
        measurable_const)

end ActiveStubbornness

/-! ### 2. Nondeterministic Group and Pair Interaction Processes -/

section StochasticProcesses

/-- The **discrete support** `{a : α | P (X ⁻¹' {a}) ≠ 0}` of a random variable `X` under `P`. -/
def discreteSupport {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α) : Set α :=
  {a : α | P (X ⁻¹' {a}) ≠ 0}

theorem discreteSupport_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → α) :
    discreteSupport P X = {a : α | P (X ⁻¹' {a}) ≠ 0} := rfl

@[simp, grind =] theorem mem_discreteSupport {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → α} {a : α} : a ∈ discreteSupport P X ↔ P (X ⁻¹' {a}) ≠ 0 := Iff.rfl

/-- Any random variable taking values in a countable type `α` almost surely lies in its discrete
support. -/
theorem ae_mem_discreteSupport {Ω α : Type*} [MeasurableSpace Ω] [Countable α] (P : Measure Ω)
    (X : Ω → α) : ∀ᵐ ω ∂P, X ω ∈ discreteSupport P X := by
  rw [ae_iff]
  have hcover : {ω : Ω | X ω ∉ discreteSupport P X} =
      ⋃ a : {b : α // b ∉ discreteSupport P X}, X ⁻¹' {(a : α)} := by ext ω; simp [Set.mem_iUnion]
  rw [hcover]; exact measure_iUnion_null fun a ↦ not_not.mp a.2

/-- In **group interaction**, the social graph for update equals the full social graph `G_t`. -/
def groupUpdateGraph {V : Type*} (G_t : SimpleGraph V) : SimpleGraph V := G_t

theorem groupUpdateGraph_def {V : Type*} (G_t : SimpleGraph V) : groupUpdateGraph G_t = G_t := rfl

@[simp, grind =] theorem groupUpdateGraph_eq {V : Type*} (G_t : SimpleGraph V) :
    groupUpdateGraph G_t = G_t := rfl

/-- In **pair interaction**, the social graph for update is `matchingGraph M ⊓ G_t`. -/
def pairUpdateGraph {V : Type*} (M : Finset (Sym2 V)) (G_t : SimpleGraph V) : SimpleGraph V :=
  matchingGraph M ⊓ G_t

theorem pairUpdateGraph_def {V : Type*} (M : Finset (Sym2 V)) (G_t : SimpleGraph V) :
    pairUpdateGraph M G_t = matchingGraph M ⊓ G_t := rfl

@[simp, grind =] theorem pairUpdateGraph_adj {V : Type*} {M : Finset (Sym2 V)}
    {G_t : SimpleGraph V} {i j : V} :
    (pairUpdateGraph M G_t).Adj i j ↔ s(i, j) ∈ M ∧ G_t.Adj i j :=
  ⟨fun h ↦ ⟨(matchingGraph_adj.mp h.1).1, h.2⟩,
    fun h ↦ ⟨matchingGraph_adj.mpr ⟨h.1, h.2.ne⟩, h.2⟩⟩

theorem pairUpdateGraph_le_matchingGraph {V : Type*} (M : Finset (Sym2 V)) (G_t : SimpleGraph V) :
    pairUpdateGraph M G_t ≤ matchingGraph M := inf_le_left

theorem pairUpdateGraph_le_right {V : Type*} (M : Finset (Sym2 V)) (G_t : SimpleGraph V) :
    pairUpdateGraph M G_t ≤ G_t := inf_le_right

/-- Standing assumptions for the **nondeterministic group-interaction mixed Hegselmann–Krause**
process on a finite agent set `V` and probability space `(Ω, P)`. -/
def IsGroupMixedHK {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℕ → Ω → V → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ t : ℕ, Measurable (α t)) ∧
    (∀ t : ℕ, ∀ ω : Ω, ∀ i : V, α t ω i ∈ Set.Icc 0 1) ∧
    iIndepFun α P ∧
    (∀ t : ℕ, IdentDistrib (α t) (α 0) P P) ∧
    ∀ i : V, ∃ a ∈ discreteSupport P (fun ω ↦ activeAgents (α 0 ω)), i ∈ a

theorem isGroupMixedHK_def {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℕ → Ω → V → ℝ) :
    IsGroupMixedHK P α ↔
      IsProbabilityMeasure P ∧
        (∀ t : ℕ, Measurable (α t)) ∧
        (∀ t : ℕ, ∀ ω : Ω, ∀ i : V, α t ω i ∈ Set.Icc 0 1) ∧
        iIndepFun α P ∧
        (∀ t : ℕ, IdentDistrib (α t) (α 0) P P) ∧
        ∀ i : V, ∃ a ∈ discreteSupport P (fun ω ↦ activeAgents (α 0 ω)), i ∈ a := Iff.rfl

/-- Under `IsGroupMixedHK`, every agent `i : V` has strictly positive probability of being active
(`α t ω i < 1`) at each time step `t`. -/
theorem IsGroupMixedHK.measure_lt_one_pos {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℕ → Ω → V → ℝ} (h : IsGroupMixedHK P α) (t : ℕ) (i : V) :
    0 < P {ω : Ω | α t ω i < 1} := by
  obtain ⟨a, ha, hia⟩ := h.2.2.2.2.2 i
  have hpos0 : 0 < P {ω : Ω | α 0 ω i < 1} := by
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) (measure_mono fun ω hω ↦ ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    exact mem_activeAgents.mp (hω.symm ▸ hia)
  have heq : P ((fun ω ↦ α t ω i) ⁻¹' Set.Iio 1) = P ((fun ω ↦ α 0 ω i) ⁻¹' Set.Iio 1) :=
    ((h.2.2.2.2.1 t).comp (measurable_pi_apply i)).measure_mem_eq measurableSet_Iio
  change 0 < P ((fun ω ↦ α t ω i) ⁻¹' Set.Iio 1)
  rwa [heq]

/-- Standing assumptions for the **nondeterministic pair-interaction mixed Hegselmann–Krause**
process on an agent type `V`, social graph sequence `G`, stubbornness `α`, and edge-set process `U`
whose vertex support equals `{i : V | α t ω i < 1}` and whose discrete support consists of edge
matchings in `G 0`. -/
def IsPairMixedHK {V Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : ℕ → SimpleGraph V)
    (α : ℕ → Ω → V → ℝ) (U : ℕ → Ω → Finset (Sym2 V)) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ t : ℕ, Measurable (α t)) ∧
    (∀ t : ℕ, Measurable (U t)) ∧
    (∀ t : ℕ, ∀ ω : Ω, ∀ i : V, α t ω i ∈ Set.Icc 0 1) ∧
    iIndepFun α P ∧
    (∀ t : ℕ, IdentDistrib (α t) (α 0) P P) ∧
    iIndepFun U P ∧
    (∀ t : ℕ, IdentDistrib (U t) (U 0) P P) ∧
    (∀ t : ℕ, ∀ ω : Ω, matchingVerts (U t ω) = {i : V | α t ω i < 1}) ∧
    discreteSupport P (U 0) ⊆ {M : Finset (Sym2 V) | (G 0).IsMatchingSet (↑M : Set (Sym2 V))}

theorem isPairMixedHK_def {V Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → SimpleGraph V) (α : ℕ → Ω → V → ℝ) (U : ℕ → Ω → Finset (Sym2 V)) :
    IsPairMixedHK P G α U ↔
      IsProbabilityMeasure P ∧
        (∀ t : ℕ, Measurable (α t)) ∧
        (∀ t : ℕ, Measurable (U t)) ∧
        (∀ t : ℕ, ∀ ω : Ω, ∀ i : V, α t ω i ∈ Set.Icc 0 1) ∧
        iIndepFun α P ∧
        (∀ t : ℕ, IdentDistrib (α t) (α 0) P P) ∧
        iIndepFun U P ∧
        (∀ t : ℕ, IdentDistrib (U t) (U 0) P P) ∧
        (∀ t : ℕ, ∀ ω : Ω, matchingVerts (U t ω) = {i : V | α t ω i < 1}) ∧
        discreteSupport P (U 0) ⊆
          {M : Finset (Sym2 V) | (G 0).IsMatchingSet (↑M : Set (Sym2 V))} := Iff.rfl

/-- On any countable agent type `V`, `IsPairMixedHK` implies that almost surely `U t ω` is a
matching set in `G 0` simultaneously for all `t : ℕ`. -/
theorem IsPairMixedHK.ae_forall_isMatchingSet {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℕ → SimpleGraph V} {α : ℕ → Ω → V → ℝ} {U : ℕ → Ω → Finset (Sym2 V)}
    (h : IsPairMixedHK P G α U) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, (G 0).IsMatchingSet (↑(U t ω) : Set (Sym2 V)) := by
  rw [ae_all_iff]; intro t
  filter_upwards [ae_mem_discreteSupport P (U t)] with ω hω
  have heq : P (U t ⁻¹' {U t ω}) = P (U 0 ⁻¹' {U t ω}) :=
    (h.2.2.2.2.2.2.2.1 t).measure_mem_eq (measurableSet_singleton (U t ω))
  exact h.2.2.2.2.2.2.2.2.2 (mem_discreteSupport.mpr (heq ▸ mem_discreteSupport.mp hω))

end StochasticProcesses

/-! ### 3. Measurability of Updates and Trajectories -/

section Measurability

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the adjacency event `{ω | (pairUpdateGraph (U ω) G_t).Adj i j}`. -/
theorem measurableSet_pairUpdateGraph_adj {U : Ω → Finset (Sym2 V)} (hU : Measurable U)
    (G_t : SimpleGraph V) (i j : V) :
    MeasurableSet {ω : Ω | (pairUpdateGraph (U ω) G_t).Adj i j} := by
  by_cases hadj : G_t.Adj i j
  · have heq : {ω : Ω | (pairUpdateGraph (U ω) G_t).Adj i j} =
        U ⁻¹' {M : Finset (Sym2 V) | s(i, j) ∈ M} := by ext ω; simp [hadj]
    rw [heq]; exact hU (measurableSet_mem_finset s(i, j))
  · have heq : {ω : Ω | (pairUpdateGraph (U ω) G_t).Adj i j} = ∅ := by ext ω; simp [hadj]
    rw [heq]; exact MeasurableSet.empty

variable [Fintype V] {d : ℕ}

/-- Measurability of `closedProfileNeighbors` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_closedProfileNeighbors (ε : ℝ) {G_tilde : Ω → SimpleGraph V}
    (hG : ∀ i j : V, MeasurableSet {ω : Ω | (G_tilde ω).Adj i j})
    {x : Ω → V → EuclideanSpace ℝ (Fin d)} (hx : ∀ j : V, Measurable fun ω ↦ x ω j) (i : V) :
    Measurable fun ω ↦ closedProfileNeighbors ε (G_tilde ω) (x ω) i := by
  rw [measurable_finset_iff]; intro j
  simp_rw [mem_closedProfileNeighbors, profileGraph_adj]
  exact measurableSet_setOfPred.mp ((MeasurableSet.const (j = i)).union
    ((hG i j).inter (measurableSet_le (((hx i).sub (hx j)).norm) measurable_const)))

/-- Entrywise measurability of `opinionAvgMatrix` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_opinionAvgMatrix_apply (ε : ℝ) {G_tilde : Ω → SimpleGraph V}
    (hG : ∀ i j : V, MeasurableSet {ω : Ω | (G_tilde ω).Adj i j})
    {x : Ω → V → EuclideanSpace ℝ (Fin d)} (hx : ∀ j : V, Measurable fun ω ↦ x ω j) (i j : V) :
    Measurable fun ω ↦ opinionAvgMatrix ε (G_tilde ω) (x ω) i j := by
  classical
  have : Countable (Finset V) := Finite.to_countable
  let f : Finset V → ℝ := fun N ↦ if j ∈ N then (N.card : ℝ)⁻¹ else 0
  have heq : (fun ω ↦ opinionAvgMatrix ε (G_tilde ω) (x ω) i j) =
      f ∘ fun ω ↦ closedProfileNeighbors ε (G_tilde ω) (x ω) i :=
    funext fun ω ↦ opinionAvgMatrix_apply ε (G_tilde ω) (x ω) i j
  rw [heq]; exact (measurable_of_countable f).comp (measurable_closedProfileNeighbors ε hG hx i)

/-- Entrywise measurability of `mixedHKMatrix` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_mixedHKMatrix_apply (ε : ℝ) {G_tilde : Ω → SimpleGraph V}
    (hG : ∀ i j : V, MeasurableSet {ω : Ω | (G_tilde ω).Adj i j})
    {α : Ω → V → ℝ} (hα : ∀ k : V, Measurable fun ω ↦ α ω k)
    {x : Ω → V → EuclideanSpace ℝ (Fin d)} (hx : ∀ k : V, Measurable fun ω ↦ x ω k) (i j : V) :
    Measurable fun ω ↦ mixedHKMatrix ε (G_tilde ω) (α ω) (x ω) i j := by
  by_cases hij : i = j
  · subst hij
    have heq : (fun ω ↦ mixedHKMatrix ε (G_tilde ω) (α ω) (x ω) i i) =
        fun ω ↦ α ω i + (1 - α ω i) * opinionAvgMatrix ε (G_tilde ω) (x ω) i i := by
      ext ω
      rw [mixedHKMatrix_apply_self,
        opinionAvgMatrix_apply_of_mem (self_mem_closedProfileNeighbors ε (G_tilde ω) (x ω) i)]
    rw [heq]
    exact (hα i).add ((measurable_const.sub (hα i)).mul
      (measurable_opinionAvgMatrix_apply ε hG hx i i))
  · have heq : (fun ω ↦ mixedHKMatrix ε (G_tilde ω) (α ω) (x ω) i j) =
        fun ω ↦ (1 - α ω i) * opinionAvgMatrix ε (G_tilde ω) (x ω) i j :=
      funext fun _ ↦ mixedHKMatrix_apply_ne hij
    rw [heq]
    exact (measurable_const.sub (hα i)).mul (measurable_opinionAvgMatrix_apply ε hG hx i j)

/-- Agentwise measurability of `mixedHKStep` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_mixedHKStep_apply (ε : ℝ) {G_tilde : Ω → SimpleGraph V}
    (hG : ∀ i j : V, MeasurableSet {ω : Ω | (G_tilde ω).Adj i j})
    {α : Ω → V → ℝ} (hα : ∀ k : V, Measurable fun ω ↦ α ω k)
    {x : Ω → V → EuclideanSpace ℝ (Fin d)} (hx : ∀ k : V, Measurable fun ω ↦ x ω k) (i : V) :
    Measurable fun ω ↦ mixedHKStep ε (G_tilde ω) (α ω) (x ω) i := by
  simp_rw [mixedHKStep_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_mixedHKMatrix_apply ε hG hα hx i j).smul (hx j)

/-- Agentwise measurability of `mixedHKTrajectory` at every time `t : ℕ` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_mixedHKTrajectory_apply (ε : ℝ) {G_tilde : ℕ → Ω → SimpleGraph V}
    (hG : ∀ t : ℕ, ∀ i j : V, MeasurableSet {ω : Ω | (G_tilde t ω).Adj i j})
    {α : ℕ → Ω → V → ℝ} (hα : ∀ t : ℕ, ∀ k : V, Measurable fun ω ↦ α t ω k)
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ k : V, Measurable fun ω ↦ x₀ ω k)
    (t : ℕ) (i : V) :
    Measurable fun ω ↦
      mixedHKTrajectory ε (fun s ↦ G_tilde s ω) (fun s ↦ α s ω) (x₀ ω) t i := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ s ih =>
    simp_rw [mixedHKTrajectory_succ]; exact measurable_mixedHKStep_apply ε (hG s) (hα s) ih i

end Measurability

/-! ### 4. Canonical Specializations: Synchronous HK, Asynchronous HK, and Deffuant -/

section SynchronousHK

private lemma iIndepFun_const_family {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : β) :
    iIndepFun (fun _ : ι ↦ fun _ : Ω ↦ c) P := by
  rw [iIndepFun_iff]; intro s f' hf'
  by_cases hempty : ∃ i ∈ s, f' i = ∅
  · obtain ⟨i₀, hi₀, hf₀⟩ := hempty
    have hinter : (⋂ i ∈ s, f' i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have hmem := Set.mem_iInter₂.mp hω i₀ hi₀; rwa [hf₀] at hmem
    rw [hinter, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by rw [hf₀, measure_empty])
  · push Not at hempty
    have huniv : ∀ i ∈ s, f' i = Set.univ := fun i hi ↦ by
      obtain ⟨u, _, hu⟩ := hf' i hi
      by_cases hc : c ∈ u
      · rw [← hu]; ext ω; simp [hc]
      · obtain ⟨ω, hω⟩ := hempty i hi; rw [← hu] at hω; exact (hc hω).elim
    have hinter : (⋂ i ∈ s, f' i) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦ by rw [huniv i hi]; trivial
    rw [hinter, measure_univ]; symm
    refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans Finset.prod_const_one
    rw [huniv i hi, measure_univ]

/-- Stubbornness profile `α ≡ 0` of the **synchronous Hegselmann–Krause** model. -/
def syncHKStubbornness {V Ω : Type*} : ℕ → Ω → V → ℝ := fun _ _ _ ↦ 0

theorem syncHKStubbornness_def {V Ω : Type*} :
    syncHKStubbornness (V := V) (Ω := Ω) = fun _ _ _ ↦ 0 := rfl

@[simp, grind =] theorem syncHKStubbornness_apply {V Ω : Type*} (t : ℕ) (ω : Ω) (i : V) :
    syncHKStubbornness t ω i = 0 := rfl

@[simp] theorem activeAgents_syncHKStubbornness {V Ω : Type*} [Fintype V] (t : ℕ) (ω : Ω) :
    activeAgents (syncHKStubbornness t ω : V → ℝ) = Finset.univ := by ext i; simp

@[simp] theorem maxActiveStubbornness_syncHKStubbornness {V Ω : Type*} [Fintype V] (t : ℕ)
    (ω : Ω) : maxActiveStubbornness (syncHKStubbornness t ω : V → ℝ) = 0 := by
  simp [maxActiveStubbornness_def]

/-- Synchronous Hegselmann–Krause satisfies `IsGroupMixedHK` on every probability space. -/
theorem isGroupMixedHK_syncHK {V Ω : Type*} [Fintype V] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsGroupMixedHK P (syncHKStubbornness (V := V) (Ω := Ω)) := by
  refine ⟨inferInstance, fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    iIndepFun_const_family P 0, fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable, fun i ↦ ?_⟩
  refine ⟨Finset.univ, ?_, Finset.mem_univ i⟩
  rw [mem_discreteSupport]
  have hpre : (fun ω : Ω ↦ activeAgents (syncHKStubbornness 0 ω : V → ℝ)) ⁻¹' {Finset.univ} =
      Set.univ := by ext ω; simp
  rw [hpre, measure_univ]; exact one_ne_zero

end SynchronousHK

section AsynchronousHK

private noncomputable def uniformFinMeasure (m : ℕ) : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (uniformFinMeasure m) where
  measure_univ := by
    simp [uniformFinMeasure, Measure.count_univ,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)]

private lemma identDistrib_infinitePi_eval_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {φ : α → β} (hφ : Measurable φ)
    (t : ℕ) :
    IdentDistrib (fun ω : ℕ → α ↦ φ (ω t)) (fun ω : ℕ → α ↦ φ (ω 0))
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  refine ⟨(hφ.comp (measurable_pi_apply t)).aemeasurable,
    (hφ.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  have ht : (fun ω : ℕ → α ↦ φ (ω t)) = φ ∘ fun ω : ℕ → α ↦ ω t := rfl
  have h0 : (fun ω : ℕ → α ↦ φ (ω 0)) = φ ∘ fun ω : ℕ → α ↦ ω 0 := rfl
  rw [ht, h0, ← Measure.map_map hφ (measurable_pi_apply t),
    ← Measure.map_map hφ (measurable_pi_apply 0),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Infinite-product uniform probability measure on `ℕ → Fin (n + 1)` driving the **asynchronous
Hegselmann–Krause** model, in which one uniformly chosen agent updates at each step. -/
noncomputable def asyncHKMeasure (n : ℕ) : Measure (ℕ → Fin (n + 1)) :=
  Measure.infinitePi fun _ : ℕ ↦ ((n + 1 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin (n + 1)))

theorem asyncHKMeasure_def (n : ℕ) :
    asyncHKMeasure n =
      Measure.infinitePi fun _ : ℕ ↦ ((n + 1 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin (n + 1))) :=
  rfl

private lemma asyncHKMeasure_eq_infinitePi (n : ℕ) :
    asyncHKMeasure n = Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (n + 1) := by
  simp [asyncHKMeasure, uniformFinMeasure]

/-- `asyncHKMeasure n` is a probability measure on `ℕ → Fin (n + 1)`. -/
scoped instance instIsProbabilityMeasureAsyncHKMeasure (n : ℕ) :
    IsProbabilityMeasure (asyncHKMeasure n) := by
  have : IsProbabilityMeasure (uniformFinMeasure (n + 1)) :=
    isProbabilityMeasure_uniformFinMeasure (Nat.succ_pos n)
  rw [asyncHKMeasure_eq_infinitePi]; infer_instance

/-- Active singleton `{ω t}` at step `t` in the asynchronous Hegselmann–Krause model. -/
def asyncHKActiveSet {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) : Finset (Fin (n + 1)) := {ω t}

theorem asyncHKActiveSet_def {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) :
    asyncHKActiveSet t ω = {ω t} := rfl

@[simp, grind =] theorem mem_asyncHKActiveSet {n : ℕ} {t : ℕ} {ω : ℕ → Fin (n + 1)}
    {i : Fin (n + 1)} : i ∈ asyncHKActiveSet t ω ↔ i = ω t := Finset.mem_singleton

/-- Stubbornness process of asynchronous Hegselmann–Krause on `Fin (n + 1)`: `0` on `ω t` and `1`
elsewhere. -/
def asyncHKStubbornness {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) (i : Fin (n + 1)) : ℝ :=
  if i = ω t then 0 else 1

theorem asyncHKStubbornness_def {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) (i : Fin (n + 1)) :
    asyncHKStubbornness t ω i = if i = ω t then 0 else 1 := rfl

@[simp, grind =] theorem asyncHKStubbornness_apply {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1))
    (i : Fin (n + 1)) : asyncHKStubbornness t ω i = if i = ω t then 0 else 1 := rfl

@[simp] theorem activeAgents_asyncHKStubbornness {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) :
    activeAgents (asyncHKStubbornness t ω) = asyncHKActiveSet t ω := by
  ext i; by_cases hi : i = ω t <;> simp [asyncHKActiveSet, hi]

@[simp] theorem maxActiveStubbornness_asyncHKStubbornness {n : ℕ} (t : ℕ) (ω : ℕ → Fin (n + 1)) :
    maxActiveStubbornness (asyncHKStubbornness t ω) = 0 := by
  rw [maxActiveStubbornness_def, activeAgents_asyncHKStubbornness, asyncHKActiveSet_def]; simp

/-- Asynchronous Hegselmann–Krause on `Fin (n + 1)` satisfies `IsGroupMixedHK`. -/
theorem isGroupMixedHK_asyncHK (n : ℕ) :
    IsGroupMixedHK (asyncHKMeasure n) (asyncHKStubbornness (n := n)) := by
  have : IsProbabilityMeasure (uniformFinMeasure (n + 1)) :=
    isProbabilityMeasure_uniformFinMeasure (Nat.succ_pos n)
  let φ : Fin (n + 1) → Fin (n + 1) → ℝ := fun k i ↦ if i = k then 0 else 1
  have hφ : Measurable φ := measurable_of_countable φ
  refine ⟨inferInstance, fun t ↦ hφ.comp (measurable_pi_apply t), ?_, ?_, ?_, ?_⟩
  · intro t ω i; by_cases hi : i = ω t <;> simp [hi]
  · rw [asyncHKMeasure_eq_infinitePi]
    exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ φ) fun _ ↦ hφ
  · intro t; rw [asyncHKMeasure_eq_infinitePi]
    exact identDistrib_infinitePi_eval_comp (uniformFinMeasure (n + 1)) hφ t
  · intro i
    refine ⟨{i}, ?_, Finset.mem_singleton_self i⟩
    rw [mem_discreteSupport]
    have hpre : (fun ω : ℕ → Fin (n + 1) ↦ activeAgents (asyncHKStubbornness 0 ω)) ⁻¹' {{i}} =
        (fun ω : ℕ → Fin (n + 1) ↦ ω 0) ⁻¹' ({i} : Set (Fin (n + 1))) := by
      ext ω; simp [asyncHKActiveSet, eq_comm]
    rw [hpre, asyncHKMeasure_eq_infinitePi,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton i),
      Measure.infinitePi_map_eval]
    simp only [uniformFinMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, ne_eq,
      ENNReal.inv_eq_zero]
    exact_mod_cast ENNReal.natCast_ne_top (n + 1)

end AsynchronousHK

section Deffuant

/-- Left-endpoint Deffuant update rule recovered from `mixedHKStep` when a social edge `s(i, j)`
is selected and `α i = 1 - 2 * μ`. -/
theorem mixedHKStep_deffuant_left {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) (ε μ : ℝ) {α : V → ℝ}
    (hα : α i = 1 - 2 * μ) (x : V → E) [Decidable (‖x i - x j‖ ≤ ε)] :
    mixedHKStep ε (pairUpdateGraph {s(i, j)} G) α x i =
      if ‖x i - x j‖ ≤ ε then x i + μ • (x j - x i) else x i := by
  classical
  rw [mixedHKStep_apply_eq_avg, hα]
  by_cases hdist : ‖x i - x j‖ ≤ ε
  · have hN : closedProfileNeighbors ε (pairUpdateGraph {s(i, j)} G) x i = {i, j} := by
      ext k
      simp only [mem_closedProfileNeighbors, profileGraph_adj, pairUpdateGraph_adj,
        Finset.mem_singleton, Finset.mem_insert]
      refine ⟨?_, fun hk ↦
        hk.elim (fun h ↦ Or.inl h) fun h ↦ h.symm ▸ Or.inr ⟨⟨rfl, hadj⟩, hdist⟩⟩
      rintro (rfl | ⟨⟨hk, _⟩, _⟩)
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hk with ⟨_, rfl⟩ | ⟨rfl, hki⟩
        · exact Or.inr rfl
        · exact Or.inl hki
    simp only [hdist, ↓reduceIte]
    rw [hN, Finset.card_pair hadj.ne, Finset.sum_pair hadj.ne]
    have hcoeff : (1 - (1 - 2 * μ)) / ((2 : ℕ) : ℝ) = μ := by ring
    rw [hcoeff, smul_add, sub_smul, one_smul, two_mul, add_smul, smul_sub]; abel
  · have hN : closedProfileNeighbors ε (pairUpdateGraph {s(i, j)} G) x i = {i} := by
      ext k
      simp only [mem_closedProfileNeighbors, profileGraph_adj, pairUpdateGraph_adj,
        Finset.mem_singleton]
      refine ⟨?_, fun hk ↦ Or.inl hk⟩
      rintro (rfl | ⟨⟨hk, _⟩, hle⟩)
      · rfl
      · rcases Sym2.eq_iff.mp hk with ⟨_, rfl⟩ | ⟨rfl, hki⟩
        · exact (hdist hle).elim
        · exact hki
    simp only [hdist, ↓reduceIte]
    rw [hN, Finset.card_singleton, Nat.cast_one, div_one, Finset.sum_singleton, ← add_smul]
    have h1 : (1 - 2 * μ) + (1 - (1 - 2 * μ)) = 1 := by ring
    rw [h1, one_smul]

/-- Right-endpoint Deffuant update rule recovered from `mixedHKStep` when `s(i, j)` is selected
and `α j = 1 - 2 * μ`. -/
theorem mixedHKStep_deffuant_right {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) (ε μ : ℝ) {α : V → ℝ}
    (hα : α j = 1 - 2 * μ) (x : V → E) [Decidable (‖x i - x j‖ ≤ ε)] :
    mixedHKStep ε (pairUpdateGraph {s(i, j)} G) α x j =
      if ‖x i - x j‖ ≤ ε then x j + μ • (x i - x j) else x j := by
  classical
  have hswap : ({s(i, j)} : Finset (Sym2 V)) = {s(j, i)} := by rw [Sym2.eq_swap]
  rw [hswap, mixedHKStep_deffuant_left hadj.symm ε μ hα x]
  by_cases hdist : ‖x i - x j‖ ≤ ε
  · have hdist' : ‖x j - x i‖ ≤ ε := by rwa [norm_sub_rev]
    simp [hdist, hdist']
  · have hdist' : ¬ ‖x j - x i‖ ≤ ε := by rwa [norm_sub_rev]
    simp [hdist, hdist']

/-- Non-endpoint agents (`k ≠ i`, `k ≠ j`) keep their opinions unchanged when only `{s(i, j)}` is
selected in `pairUpdateGraph`. -/
theorem mixedHKStep_deffuant_other {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (G : SimpleGraph V) {i j k : V} (hki : k ≠ i) (hkj : k ≠ j) (ε : ℝ)
    (α : V → ℝ) (x : V → E) :
    mixedHKStep ε (pairUpdateGraph {s(i, j)} G) α x k = x k := by
  have hN : closedProfileNeighbors ε (pairUpdateGraph {s(i, j)} G) x k = {k} := by
    ext l
    simp only [mem_closedProfileNeighbors, profileGraph_adj, pairUpdateGraph_adj,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (rfl | ⟨⟨heq, _⟩, _⟩)
    · rfl
    · rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left k l) with rfl | rfl
      · exact (hki rfl).elim
      · exact (hkj rfl).elim
  rw [mixedHKStep_apply_eq_avg, hN, Finset.card_singleton, Nat.cast_one, div_one,
    Finset.sum_singleton, ← add_smul]
  have h1 : α k + (1 - α k) = 1 := by ring
  rw [h1, one_smul]

/-- Canonical enumeration `Fin (Nat.card G.edgeSet) → Sym2 (Fin n)` of the edges of `G`. -/
noncomputable def deffuantEdgeOfIndex {n : ℕ} (G : SimpleGraph (Fin n))
    (k : Fin (Nat.card G.edgeSet)) : Sym2 (Fin n) :=
  ((Finite.equivFin G.edgeSet).symm k : Sym2 (Fin n))

theorem deffuantEdgeOfIndex_def {n : ℕ} (G : SimpleGraph (Fin n))
    (k : Fin (Nat.card G.edgeSet)) :
    deffuantEdgeOfIndex G k = ((Finite.equivFin G.edgeSet).symm k : Sym2 (Fin n)) := rfl

theorem deffuantEdgeOfIndex_mem_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    (k : Fin (Nat.card G.edgeSet)) : deffuantEdgeOfIndex G k ∈ G.edgeSet :=
  ((Finite.equivFin G.edgeSet).symm k).2

theorem deffuantEdgeOfIndex_injective {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (deffuantEdgeOfIndex G) :=
  Subtype.val_injective.comp (Finite.equivFin G.edgeSet).symm.injective

theorem exists_deffuantEdgeOfIndex_eq {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeSet) : ∃ k : Fin (Nat.card G.edgeSet), deffuantEdgeOfIndex G k = e :=
  ⟨Finite.equivFin G.edgeSet ⟨e, he⟩,
    congrArg Subtype.val ((Finite.equivFin G.edgeSet).symm_apply_apply ⟨e, he⟩)⟩

/-- Infinite-product uniform measure on `ℕ → Fin (Nat.card G.edgeSet)` driving the **Deffuant**
model on `G : SimpleGraph (Fin n)`. -/
noncomputable def deffuantMeasure {n : ℕ} (G : SimpleGraph (Fin n)) :
    Measure (ℕ → Fin (Nat.card G.edgeSet)) :=
  Measure.infinitePi fun _ : ℕ ↦
    ((Nat.card G.edgeSet : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin (Nat.card G.edgeSet)))

theorem deffuantMeasure_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    deffuantMeasure G =
      Measure.infinitePi fun _ : ℕ ↦
        ((Nat.card G.edgeSet : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin (Nat.card G.edgeSet))) :=
  rfl

private lemma deffuantMeasure_eq_infinitePi {n : ℕ} (G : SimpleGraph (Fin n)) :
    deffuantMeasure G =
      Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure (Nat.card G.edgeSet) := rfl

/-- Whenever `G ≠ ⊥`, `deffuantMeasure G` is a probability measure. -/
theorem isProbabilityMeasure_deffuantMeasure {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G ≠ ⊥) :
    IsProbabilityMeasure (deffuantMeasure G) := by
  have : Nonempty G.edgeSet := (SimpleGraph.edgeSet_nonempty.mpr hG).to_subtype
  have : IsProbabilityMeasure (uniformFinMeasure (Nat.card G.edgeSet)) :=
    isProbabilityMeasure_uniformFinMeasure Nat.card_pos
  rw [deffuantMeasure_eq_infinitePi]; infer_instance

/-- Random singleton matching `{deffuantEdgeOfIndex G (ω t)}` selected at time `t` in Deffuant. -/
noncomputable def deffuantMatching {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (ω : ℕ → Fin (Nat.card G.edgeSet)) : Finset (Sym2 (Fin n)) :=
  {deffuantEdgeOfIndex G (ω t)}

theorem deffuantMatching_def {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (ω : ℕ → Fin (Nat.card G.edgeSet)) :
    deffuantMatching G t ω = {deffuantEdgeOfIndex G (ω t)} := rfl

@[simp, grind =] theorem deffuantMatching_apply {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (ω : ℕ → Fin (Nat.card G.edgeSet)) :
    deffuantMatching G t ω = {deffuantEdgeOfIndex G (ω t)} := rfl

/-- Stubbornness process of the Deffuant model with convergence parameter `μ`: `1 - 2 * μ` on the
selected edge `deffuantEdgeOfIndex G (ω t)` and `1` elsewhere. -/
noncomputable def deffuantStubbornness {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) (t : ℕ)
    (ω : ℕ → Fin (Nat.card G.edgeSet)) (i : Fin n) : ℝ :=
  if i ∈ deffuantEdgeOfIndex G (ω t) then 1 - 2 * μ else 1

theorem deffuantStubbornness_def {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) (t : ℕ)
    (ω : ℕ → Fin (Nat.card G.edgeSet)) (i : Fin n) :
    deffuantStubbornness G μ t ω i =
      if i ∈ deffuantEdgeOfIndex G (ω t) then 1 - 2 * μ else 1 := rfl

@[simp, grind =] theorem deffuantStubbornness_apply {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ)
    (t : ℕ) (ω : ℕ → Fin (Nat.card G.edgeSet)) (i : Fin n) :
    deffuantStubbornness G μ t ω i =
      if i ∈ deffuantEdgeOfIndex G (ω t) then 1 - 2 * μ else 1 := rfl

/-- For `μ ∈ (0, 1/2]`, `maxActiveStubbornness` of Deffuant stubbornness equals `1 - 2 * μ`. -/
theorem maxActiveStubbornness_deffuantStubbornness {n : ℕ} (G : SimpleGraph (Fin n)) {μ : ℝ}
    (hμ : μ ∈ Set.Ioc 0 (1 / 2)) (t : ℕ) (ω : ℕ → Fin (Nat.card G.edgeSet)) :
    maxActiveStubbornness (deffuantStubbornness G μ t ω) = 1 - 2 * μ := by
  have hlt1 : 1 - 2 * μ < 1 := by linarith [hμ.1]
  have hnn : 0 ≤ 1 - 2 * μ := by linarith [hμ.2]
  rcases Sym2.mk_surjective (deffuantEdgeOfIndex G (ω t)) with ⟨⟨u, v⟩, huv⟩
  have hu_act : u ∈ activeAgents (deffuantStubbornness G μ t ω) := by
    rw [mem_activeAgents, deffuantStubbornness_apply, ← huv]; simp [hlt1]
  refine le_antisymm ?_ ?_
  · rw [maxActiveStubbornness_def, ← Real.coe_toNNReal (1 - 2 * μ) hnn]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi ↦ ?_)
    rw [mem_activeAgents, deffuantStubbornness_apply] at hi
    by_cases himem : i ∈ deffuantEdgeOfIndex G (ω t) <;> simp [himem] at hi ⊢
  · have hval : deffuantStubbornness G μ t ω u = 1 - 2 * μ := by
      rw [deffuantStubbornness_apply, ← huv]; simp
    exact hval ▸ le_maxActiveStubbornness_of_lt_one (mem_activeAgents.mp hu_act)

/-- On any nonempty-edge graph `G ≠ ⊥` and convergence rate `μ ∈ (0, 1/2]`, the Deffuant model
satisfies `IsPairMixedHK`. -/
theorem isPairMixedHK_deffuant {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G ≠ ⊥) {μ : ℝ}
    (hμ : μ ∈ Set.Ioc 0 (1 / 2)) :
    IsPairMixedHK (deffuantMeasure G) (fun _ ↦ G) (deffuantStubbornness G μ)
      (deffuantMatching G) := by
  have : Nonempty G.edgeSet := (SimpleGraph.edgeSet_nonempty.mpr hG).to_subtype
  have : IsProbabilityMeasure (uniformFinMeasure (Nat.card G.edgeSet)) :=
    isProbabilityMeasure_uniformFinMeasure Nat.card_pos
  have : IsProbabilityMeasure (deffuantMeasure G) := isProbabilityMeasure_deffuantMeasure hG
  let φ : Fin (Nat.card G.edgeSet) → Fin n → ℝ :=
    fun k i ↦ if i ∈ deffuantEdgeOfIndex G k then 1 - 2 * μ else 1
  let ψ : Fin (Nat.card G.edgeSet) → Finset (Sym2 (Fin n)) :=
    fun k ↦ {deffuantEdgeOfIndex G k}
  have hφ : Measurable φ := measurable_of_countable φ
  have hψ : Measurable ψ := measurable_of_countable ψ
  refine ⟨inferInstance, fun t ↦ hφ.comp (measurable_pi_apply t),
    fun t ↦ hψ.comp (measurable_pi_apply t), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i; rw [deffuantStubbornness_apply]
    by_cases hi : i ∈ deffuantEdgeOfIndex G (ω t)
    · simp only [hi, ↓reduceIte, Set.mem_Icc]; exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
    · simp [hi]
  · rw [deffuantMeasure_eq_infinitePi]
    exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ φ) fun _ ↦ hφ
  · intro t; rw [deffuantMeasure_eq_infinitePi]
    exact identDistrib_infinitePi_eval_comp _ hφ t
  · rw [deffuantMeasure_eq_infinitePi]
    exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ ψ) fun _ ↦ hψ
  · intro t; rw [deffuantMeasure_eq_infinitePi]
    exact identDistrib_infinitePi_eval_comp _ hψ t
  · intro t ω
    have hlt1 : 1 - 2 * μ < 1 := by linarith [hμ.1]
    ext i
    simp only [deffuantMatching_apply, mem_matchingVerts, Finset.mem_singleton, exists_eq_left,
      Set.mem_ofPred_eq, deffuantStubbornness_apply]
    by_cases hi : i ∈ deffuantEdgeOfIndex G (ω t) <;> simp [hi, hlt1]
  · intro M hM
    have hne : (deffuantMatching G 0 ⁻¹' {M}).Nonempty := Set.nonempty_iff_ne_empty.mpr
      fun hempty ↦ mem_discreteSupport.mp hM (by rw [hempty, measure_empty])
    obtain ⟨ω, hω⟩ := hne
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; subst hω
    rw [Set.mem_ofPred_eq, deffuantMatching_apply, Finset.coe_singleton]
    exact (G.isMatchingSet_singleton_iff _).mpr (deffuantEdgeOfIndex_mem_edgeSet G (ω 0))

/-- Complete-graph Deffuant specialization on `Fin n` for `2 ≤ n` and `μ ∈ (0, 1/2]`. -/
theorem isPairMixedHK_deffuant_top {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (1 / 2)) :
    IsPairMixedHK (deffuantMeasure (⊤ : SimpleGraph (Fin n))) (fun _ ↦ ⊤)
      (deffuantStubbornness (⊤ : SimpleGraph (Fin n)) μ)
      (deffuantMatching (⊤ : SimpleGraph (Fin n))) := by
  refine isPairMixedHK_deffuant (fun hbot ↦ ?_) hμ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj i₀ i₁ :=
    (SimpleGraph.top_adj i₀ i₁).mpr (by simp [i₀, i₁])
  rw [hbot] at hadj; exact (SimpleGraph.bot_adj i₀ i₁).mp hadj

end Deffuant

end Papers.arxiv_2112_13348
