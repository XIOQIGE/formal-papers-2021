module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Dynamic Model: Multi-Agent Configurations and Lazy Random Walks on Simple Graphs

Formalizes Sections 2.1 and 2.2 (states, populations, pairwise graph distance, social distancing,
gathering, lazy random walks, loop-random walks, and independent, population-dependent, and sticky
multi-agent Markov kernels) of Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search
Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`).

## Main declarations

- `Papers.arxiv_2111_05958.lrwStepProb`,
  `Papers.arxiv_2111_05958.lazyRandomWalkKernel`,
  `Papers.arxiv_2111_05958.lazyRandomWalkKernel_zero`,
  `Papers.arxiv_2111_05958.lrwStepProb_loopRandomWalk`: single-agent lazy random walk on a finite
  simple graph, pure random walk (`p = 0`), and loop-random walk equiprobability on `Δ`-regular
  graphs (`p = 1 / (Δ + 1)`).
- `Papers.arxiv_2111_05958.nodePopulation`,
  `Papers.arxiv_2111_05958.sum_nodePopulation`,
  `Papers.arxiv_2111_05958.IsSociallyDistanced`,
  `Papers.arxiv_2111_05958.isSociallyDistanced_one_iff_injective`,
  `Papers.arxiv_2111_05958.IsGathered`,
  `Papers.arxiv_2111_05958.not_exists_isSociallyDistanced_cycleGraph_five`: multi-agent state
  predicates and the `C_5` (`m = 3, D = 2`) benchmark witness.
- `Papers.arxiv_2111_05958.finiteMarkovKernel`,
  `Papers.arxiv_2111_05958.multiAgentKernel`,
  `Papers.arxiv_2111_05958.commonLRWKernel`,
  `Papers.arxiv_2111_05958.popDependentKernel`,
  `Papers.arxiv_2111_05958.stickyLRWKernel`: finite-state Markov kernels for heterogeneous,
  common, population-dependent, and coalescing sticky multi-agent walks on `Fin m → V`.

## Source correspondence

- Section 2.1 (States, populations, pairwise distance, social distancing, lines 250–275):
  `nodePopulation`, `sum_nodePopulation`, `IsSociallyDistanced`,
  `isSociallyDistanced_one_iff_injective`, `IsGathered`.
- Section 2.2, Definition 1 (Lazy Random Walk, Random Walk, Loop-Random Walk, lines 280–290):
  `lazyRandomWalkKernel`, `lrwStepProb`, `lazyRandomWalkKernel_zero`,
  `lrwStepProb_loopRandomWalk`.
- Section 2.2 (`m = 3, D = 2, C_5` impossibility remark, lines 300–301):
  `not_exists_isSociallyDistanced_cycleGraph_five`.
- Section 2.2 (Multi-agent Markov chains & population-dependent walks, lines 296–365):
  `multiAgentKernel`, `multiAgentKernel_apply_singleton_eq_pi`, `commonLRWKernel`,
  `popDependentKernel`, `popDependentKernel_const`, `stickyLRWKernel`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

/-! ### 1. Single-agent lazy random walks on finite simple graphs -/

section SingleAgentLRW

variable {V : Type*}

/-- One-step real transition probability of a lazy random walk with laziness `p` on a finite simple
graph `G`: at an isolated vertex (`G.degree u = 0`) the walk remains at `u`, while at a vertex of
positive degree it stays at `u` with probability `p` and moves equiprobably to each neighbor with
probability `(1 - p) / G.degree u`. -/
noncomputable def lrwStepProb [Fintype V] (G : SimpleGraph V) (p : ℝ) (u v : V) : ℝ := by
  classical
  exact if G.degree u = 0 then (if v = u then 1 else 0)
    else (if v = u then p else 0) + (if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0)

/-- Definitional expansion of `lrwStepProb`. -/
theorem lrwStepProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (u v : V) :
    lrwStepProb G p u v =
      if G.degree u = 0 then (if v = u then 1 else 0)
      else (if v = u then p else 0) + (if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0) := by
  unfold lrwStepProb
  convert rfl

/-- Simplified transition probability of `lrwStepProb` at a vertex of positive degree. -/
theorem lrwStepProb_of_degree_pos [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (hu : 0 < G.degree u) (p : ℝ) (v : V) :
    lrwStepProb G p u v =
      if v = u then p else if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0 := by
  rw [lrwStepProb_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hu.ne']
  by_cases hvu : v = u
  · subst hvu
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
      ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (G.loopless.irrefl v), add_zero]
  · simp [hvu]

/-- Nonnegativity of `lrwStepProb G p u v` for `p ∈ [0, 1]`. -/
theorem lrwStepProb_nonneg [Fintype V] (G : SimpleGraph V) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (u v : V) : 0 ≤ lrwStepProb G p u v := by
  classical
  rw [lrwStepProb_def]
  have h1 : 0 ≤ (if v = u then p else 0) := by split_ifs <;> linarith
  have h2 : 0 ≤ (if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0) := by
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr hp₁) (Nat.cast_nonneg _)
    · exact le_rfl
  by_cases hdeg : G.degree u = 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hdeg hn]
    split_ifs <;> linarith
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdeg]
    exact add_nonneg h1 h2

/-- Row sums of `lrwStepProb G p` equal `1`. -/
theorem sum_lrwStepProb [Fintype V] (G : SimpleGraph V) (p : ℝ) (u : V) :
    ∑ v : V, lrwStepProb G p u v = 1 := by
  classical
  by_cases hdeg : G.degree u = 0
  · simp [lrwStepProb_def, hdeg]
  · have hrewrite : ∀ v : V, lrwStepProb G p u v =
        (if v = u then p else 0) + (if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0) :=
      fun v ↦ (lrwStepProb_def G p u v).trans (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdeg)
    simp_rw [hrewrite, Finset.sum_add_distrib]
    have h1 : (∑ v : V, if v = u then p else 0) = p := by simp
    have h2 : (∑ v : V, if G.Adj u v then (1 - p) / (G.degree u : ℝ) else 0) = 1 - p := by
      have hcard : (Finset.univ.filter (fun v : V ↦ G.Adj u v)).card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [mem_neighborFinset]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hdeg)]
    linarith

/-- Loop-random walk equiprobability on a `Δ`-regular graph: when `p = 1 / (Δ + 1)`, every vertex
in `{u} ∪ N_G(u)` has equal transition probability `1 / (Δ + 1)`. -/
theorem lrwStepProb_loopRandomWalk [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (u v : V) :
    lrwStepProb G (1 / ((Δ : ℝ) + 1)) u v =
      if v = u ∨ G.Adj u v then 1 / ((Δ : ℝ) + 1) else 0 := by
  have hdeg : G.degree u = Δ := hreg u
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hadj : ¬ G.Adj u v := fun h ↦ by
      have hpos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩
      omega
    simp [lrwStepProb_def, hdeg, hadj]
  · have hu : 0 < G.degree u := by omega
    rw [lrwStepProb_of_degree_pos hu, hdeg]
    by_cases hvu : v = u
    · simp [hvu]
    · by_cases hadj : G.Adj u v
      · simp only [hvu, ↓reduceIte, hadj, false_or]
        have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΔ)
        have hΔ1 : (Δ : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hΔpos.ne', hΔ1]
        ring
      · simp [hvu, hadj]

/-- Single-agent lazy random walk Markov kernel on a finite simple graph `G` with laziness `p`,
defined via `SimpleGraph.randomWalkKernel` and `ProbabilityTheory.Kernel.lazyKernel`. -/
noncomputable def lazyRandomWalkKernel [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℝ) : Kernel V V :=
  G.randomWalkKernel.lazyKernel p

/-- Definitional expansion of `lazyRandomWalkKernel`. -/
theorem lazyRandomWalkKernel_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℝ) :
    lazyRandomWalkKernel G p = G.randomWalkKernel.lazyKernel p := rfl

/-- At `p = 0`, `lazyRandomWalkKernel G 0` reduces to the pure simple-graph random walk. -/
@[simp]
theorem lazyRandomWalkKernel_zero [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) : lazyRandomWalkKernel G 0 = G.randomWalkKernel :=
  Kernel.lazyKernel_zero G.randomWalkKernel

/-- `lazyRandomWalkKernel G p` is a Markov kernel whenever `p ∈ [0, 1]`. -/
theorem isMarkovKernel_lazyRandomWalkKernel [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsMarkovKernel (lazyRandomWalkKernel G p) :=
  Kernel.isMarkovKernel_lazyKernel hp₀ hp₁

/-- Singleton measure of `lazyRandomWalkKernel G p` matches `ENNReal.ofReal (lrwStepProb G p u v)`
for `p ∈ [0, 1]`. -/
theorem lazyRandomWalkKernel_apply_singleton [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (u v : V) :
    lazyRandomWalkKernel G p u {v} = ENNReal.ofReal (lrwStepProb G p u v) := by
  classical
  have hvcond : vertexConductance G.unitConductance u = (G.degree u : ℝ) := by
    rw [G.vertexConductance_unitConductance u, G.ncard_neighborSet u]
  rw [lazyRandomWalkKernel_def, Kernel.lazyKernel_apply_singleton, G.randomWalkKernel_def]
  by_cases hdeg : G.degree u = 0
  · have hv0 : vertexConductance G.unitConductance u = 0 := by simp [hvcond, hdeg]
    rw [conductanceKernel_apply_of_eq_zero hv0, lrwStepProb_def,
      ite_eq_left_iff.mpr fun hne ↦ absurd hdeg hne]
    by_cases hvu : v = u
    · subst hvu
      simp [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]
    · have huv : u ≠ v := Ne.symm hvu
      simp [hvu, huv, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · have hvpos : 0 < vertexConductance G.unitConductance u := by
      rw [hvcond]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    rw [conductanceKernel_apply_singleton_of_pos hvpos, hvcond, lrwStepProb_def,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdeg]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    by_cases hvu : v = u
    · subst hvu
      rw [unitConductance_self G v, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
        ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (G.loopless.irrefl v)]
      simp
    · have huv : u ≠ v := Ne.symm hvu
      simp only [huv, ↓reduceIte, zero_add, hvu]
      by_cases hadj : G.Adj u v
      · rw [unitConductance_of_adj hadj, ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn,
          NNReal.coe_one, ← ENNReal.ofReal_mul h1p, mul_one_div]
      · rw [unitConductance_of_not_adj hadj]
        simp [hadj]

/-- Real singleton transition probability of `lazyRandomWalkKernel G p`. -/
theorem lazyRandomWalkKernel_toReal_singleton [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (u v : V) :
    (lazyRandomWalkKernel G p u {v}).toReal = lrwStepProb G p u v := by
  rw [lazyRandomWalkKernel_apply_singleton G hp₀ hp₁,
    ENNReal.toReal_ofReal (lrwStepProb_nonneg G hp₀ hp₁ u v)]

end SingleAgentLRW

/-! ### 2. Multi-agent states, populations, social distancing, and gathering -/

section MultiAgentStates

variable {V : Type*} {m : ℕ}

/-- Population (number of agents) occupying vertex `v` in multi-agent configuration `x : Fin m → V`.
-/
def nodePopulation [DecidableEq V] (x : Fin m → V) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i = v).card

/-- Definitional expansion of `nodePopulation`. -/
theorem nodePopulation_def [DecidableEq V] (x : Fin m → V) (v : V) :
    nodePopulation x v = (Finset.univ.filter fun i : Fin m ↦ x i = v).card := rfl

/-- The population at any agent's current node is between `1` and `m`. -/
theorem one_le_nodePopulation_self [DecidableEq V] (x : Fin m → V) (i : Fin m) :
    1 ≤ nodePopulation x (x i) :=
  Finset.card_pos.mpr ⟨i, by simp⟩

/-- The population at any node is at most the total number of agents `m`. -/
theorem nodePopulation_le [DecidableEq V] (x : Fin m → V) (v : V) :
    nodePopulation x v ≤ m :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Node populations across all vertices sum to the total number of agents `m`. -/
theorem sum_nodePopulation [Fintype V] [DecidableEq V] (x : Fin m → V) :
    ∑ v : V, nodePopulation x v = m := by
  simp only [nodePopulation]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V) : Set V)
      (fun v : V ↦ Finset.univ.filter fun i : Fin m ↦ x i = v) :=
    fun u _ v _ huv ↦ Finset.disjoint_filter.mpr fun i _ hiu hiv ↦ huv (hiu.symm.trans hiv)
  rw [← Finset.card_biUnion hdisj]
  have hunion : (Finset.univ.biUnion fun v : V ↦ Finset.univ.filter fun i : Fin m ↦ x i = v) =
      Finset.univ := by ext i; simp
  rw [hunion, Finset.card_fin]

/-- Configuration `x : Fin m → V` is socially distanced at threshold `D` on `G` if every pair of
distinct agents has graph distance at least `D`. -/
def IsSociallyDistanced (G : SimpleGraph V) (D : ℕ) (x : Fin m → V) : Prop :=
  ∀ i j : Fin m, i ≠ j → D ≤ G.dist (x i) (x j)

/-- Definitional expansion of `IsSociallyDistanced`. -/
theorem isSociallyDistanced_def (G : SimpleGraph V) (D : ℕ) (x : Fin m → V) :
    IsSociallyDistanced G D x ↔ ∀ i j : Fin m, i ≠ j → D ≤ G.dist (x i) (x j) := Iff.rfl

/-- At `D = 1` on a connected graph, social distancing is equivalent to agents occupying pairwise
distinct vertices (spatial dispersion). -/
theorem isSociallyDistanced_one_iff_injective {G : SimpleGraph V} (hG : G.Connected)
    (x : Fin m → V) : IsSociallyDistanced G 1 x ↔ Function.Injective x := by
  refine ⟨fun h i j hij ↦ ?_, fun hinj i j hne ↦ ?_⟩
  · by_contra hne
    have hd := h i j hne
    rw [hij, dist_self] at hd
    omega
  · exact (hG (x i) (x j)).pos_dist_of_ne (hinj.ne hne)

/-- Configuration `x : Fin m → V` is gathered if all agents occupy a common vertex. -/
def IsGathered (x : Fin m → V) : Prop :=
  ∀ i j : Fin m, x i = x j

/-- Definitional expansion of `IsGathered`. -/
theorem isGathered_def (x : Fin m → V) :
    IsGathered x ↔ ∀ i j : Fin m, x i = x j := Iff.rfl

/-- On a connected graph, two vertices have distance `≥ 2` iff they are neither equal nor adjacent.
-/
theorem two_le_dist_iff_ne_and_not_adj {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    2 ≤ G.dist u v ↔ u ≠ v ∧ ¬ G.Adj u v := by
  refine ⟨fun h ↦ ⟨fun heq ↦ by simp [heq] at h, fun hadj ↦ ?_⟩, fun ⟨hne, hnadj⟩ ↦ ?_⟩
  · have h1 : G.dist u v = 1 := by
      have he : (G.dist u v : ℕ∞) = 1 :=
        (hG u v).coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr hadj)
      exact_mod_cast he
    omega
  · have hpos : 0 < G.dist u v := (hG u v).pos_dist_of_ne hne
    have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hnadj <| by
      apply edist_eq_one_iff_adj.mp
      rw [← (hG u v).coe_dist_eq_edist, h1, Nat.cast_one]
    omega

/-- No `3`-agent configuration on `cycleGraph 5` achieves pairwise distance `D = 2` (since the
`2`-independence number of `C_5` is `2`). -/
theorem not_exists_isSociallyDistanced_cycleGraph_five :
    ¬ ∃ x : Fin 3 → Fin 5, IsSociallyDistanced (cycleGraph 5) 2 x := by
  rintro ⟨x, hx⟩
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  have h01 := (two_le_dist_iff_ne_and_not_adj hconn (x 0) (x 1)).mp (hx 0 1 (by decide))
  have h02 := (two_le_dist_iff_ne_and_not_adj hconn (x 0) (x 2)).mp (hx 0 2 (by decide))
  have h12 := (two_le_dist_iff_ne_and_not_adj hconn (x 1) (x 2)).mp (hx 1 2 (by decide))
  revert h01 h02 h12
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end MultiAgentStates

/-! ### 3. Finite-state matrix kernels and multi-agent Markov chains -/

section MultiAgentKernels

/-- Markov kernel on a finite discrete state space `S` induced by real transition probabilities
`P : S → S → ℝ`. -/
noncomputable def finiteMarkovKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → S → ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable fun x ↦ ∑ y : S, ENNReal.ofReal (P x y) • Measure.dirac y

/-- Definitional expansion of `finiteMarkovKernel`. -/
theorem finiteMarkovKernel_def {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → S → ℝ) :
    finiteMarkovKernel P =
      Kernel.ofFunOfCountable fun x ↦ ∑ y : S, ENNReal.ofReal (P x y) • Measure.dirac y := rfl

/-- Pointwise measure evaluation of `finiteMarkovKernel P`. -/
theorem finiteMarkovKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → S → ℝ) (x : S) :
    finiteMarkovKernel P x = ∑ y : S, ENNReal.ofReal (P x y) • Measure.dirac y := rfl

/-- Singleton evaluation of `finiteMarkovKernel P` in `ℝ≥0∞`. -/
@[simp]
theorem finiteMarkovKernel_apply_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → S → ℝ) (x y : S) :
    finiteMarkovKernel P x {y} = ENNReal.ofReal (P x y) := by
  classical
  rw [finiteMarkovKernel_apply]
  have hterm : ∀ z : S,
      (ENNReal.ofReal (P x z) • Measure.dirac z) {y} =
        if z = y then ENNReal.ofReal (P x z) else 0 := fun z ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]
  simp only [sum_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Real singleton evaluation of `finiteMarkovKernel P` when `P x y ≥ 0`. -/
theorem finiteMarkovKernel_toReal_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : S → S → ℝ} {x y : S} (hP : 0 ≤ P x y) :
    (finiteMarkovKernel P x {y}).toReal = P x y := by
  rw [finiteMarkovKernel_apply_singleton, ENNReal.toReal_ofReal hP]

/-- `finiteMarkovKernel P` is a Markov kernel whenever `P` is entrywise nonnegative with unit row
sums. -/
theorem isMarkovKernel_finiteMarkovKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : S → S → ℝ}
    (hnonneg : ∀ x y, 0 ≤ P x y) (hsum : ∀ x, ∑ y : S, P x y = 1) :
    IsMarkovKernel (finiteMarkovKernel P) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [finiteMarkovKernel_apply]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnonneg x y), hsum x, ENNReal.ofReal_one]

/-- Lebesgue integral against `finiteMarkovKernel P x`. -/
theorem lintegral_finiteMarkovKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → S → ℝ) (x : S) (g : S → ℝ≥0∞) :
    ∫⁻ y, g y ∂(finiteMarkovKernel P x) = ∑ y : S, ENNReal.ofReal (P x y) * g y := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [finiteMarkovKernel_apply_singleton, mul_comm]

section GraphMultiAgentProb

variable {V : Type*} [Fintype V]

/-- Multi-agent transition probability under independent per-agent laziness profile `p : Fin m → ℝ`.
-/
noncomputable def multiAgentProb (G : SimpleGraph V) {m : ℕ} (p : Fin m → ℝ)
    (x y : Fin m → V) : ℝ :=
  ∏ i : Fin m, lrwStepProb G (p i) (x i) (y i)

/-- Definitional expansion of `multiAgentProb`. -/
theorem multiAgentProb_def (G : SimpleGraph V) {m : ℕ} (p : Fin m → ℝ) (x y : Fin m → V) :
    multiAgentProb G p x y = ∏ i : Fin m, lrwStepProb G (p i) (x i) (y i) := rfl

/-- Nonnegativity of `multiAgentProb` when all `p i ∈ [0, 1]`. -/
theorem multiAgentProb_nonneg (G : SimpleGraph V) {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin m → V) :
    0 ≤ multiAgentProb G p x y :=
  Finset.prod_nonneg fun i _ ↦ lrwStepProb_nonneg G (hp i).1 (hp i).2 (x i) (y i)

/-- Row sums of `multiAgentProb G p` equal `1`. -/
theorem sum_multiAgentProb (G : SimpleGraph V) {m : ℕ} (p : Fin m → ℝ) (x : Fin m → V) :
    ∑ y : Fin m → V, multiAgentProb G p x y = 1 := by
  simp only [multiAgentProb, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ sum_lrwStepProb G (p i) (x i)

/-- Transition probability of a population-dependent lazy random walk where an agent at vertex `v`
in state `x` adopts laziness `p (nodePopulation x v)`. -/
noncomputable def popDependentProb [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℕ → ℝ)
    (x y : Fin m → V) : ℝ :=
  ∏ i : Fin m, lrwStepProb G (p (nodePopulation x (x i))) (x i) (y i)

/-- Definitional expansion of `popDependentProb`. -/
theorem popDependentProb_def [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℕ → ℝ)
    (x y : Fin m → V) :
    popDependentProb G m p x y =
      ∏ i : Fin m, lrwStepProb G (p (nodePopulation x (x i))) (x i) (y i) := rfl

/-- Transition probability of the coalescing sticky lazy random walk: agents occupying the same
vertex coalesce and take a common step, induced by independent vertex transitions `f : V → V`. -/
noncomputable def stickyLRWProb [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℝ)
    (x y : Fin m → V) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : V → V ↦ f ∘ x = y), ∏ v : V, lrwStepProb G p v (f v)

/-- Definitional expansion of `stickyLRWProb`. -/
theorem stickyLRWProb_def [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℝ)
    (x y : Fin m → V) :
    stickyLRWProb G m p x y =
      ∑ f ∈ Finset.univ.filter (fun f : V → V ↦ f ∘ x = y),
        ∏ v : V, lrwStepProb G p v (f v) := rfl

/-- Coalescence invariance of `stickyLRWProb`: if `x i = x j` while `y i ≠ y j`, the transition
probability is `0`. -/
theorem stickyLRWProb_eq_zero_of_not_coalesced [DecidableEq V] (G : SimpleGraph V) {m : ℕ}
    (p : ℝ) {x y : Fin m → V} {i j : Fin m} (hx : x i = x j) (hy : y i ≠ y j) :
    stickyLRWProb G m p x y = 0 := by
  rw [stickyLRWProb, Finset.sum_eq_zero]
  intro f hf
  rw [Finset.mem_filter] at hf
  have hi : f (x i) = y i := congr_fun hf.2 i
  have hj : f (x j) = y j := congr_fun hf.2 j
  exact absurd (hi.symm.trans ((congr_arg f hx).trans hj)) hy

/-- Product formula for `stickyLRWProb` when `x` is injective (all agents occupy distinct nodes):
the sticky kernel coincides with independent per-agent steps. -/
theorem stickyLRWProb_of_injective [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (p : ℝ)
    {x : Fin m → V} (hx : Function.Injective x) (y : Fin m → V) :
    stickyLRWProb G m p x y = ∏ i : Fin m, lrwStepProb G p (x i) (y i) := by
  let S : Finset V := Finset.univ.image x
  have hS : ∀ v ∈ S, ∃ i, x i = v := fun v hv ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  let e : {f : V → V // f ∘ x = y} ≃ (∀ v : {v : V // v ∉ S}, V) :=
    { toFun := fun f v ↦ f.1 v.1
      invFun := fun g ↦ ⟨fun v ↦ if hv : v ∈ S then y (Classical.choose (hS v hv)) else g ⟨v, hv⟩,
        funext fun i ↦ by
          have hmem : x i ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ i)
          simp only [Function.comp_apply, hmem, ↓reduceDIte]
          exact congr_arg y (hx (Classical.choose_spec (hS (x i) hmem)))⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          have hspec := Classical.choose_spec (hS v hv)
          have hfi : f (x (Classical.choose (hS v hv))) = y (Classical.choose (hS v hv)) :=
            congr_fun hf _
          rw [← hfi, hspec]
        · simp [hv]
      right_inv := fun g ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv] }
  have hfilter : stickyLRWProb G m p x y =
      ∑ f : {f : V → V // f ∘ x = y}, ∏ v : V, lrwStepProb G p v (f.1 v) := by
    rw [stickyLRWProb]
    exact Finset.sum_subtype (Finset.univ.filter fun f : V → V ↦ f ∘ x = y)
      (fun f ↦ by simp) (fun f ↦ ∏ v : V, lrwStepProb G p v (f v))
  rw [hfilter]
  have hsplit : ∀ f : {f : V → V // f ∘ x = y},
      (∏ v : V, lrwStepProb G p v (f.1 v)) =
        (∏ i : Fin m, lrwStepProb G p (x i) (y i)) *
          ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v) := fun ⟨f, hf⟩ ↦ by
    rw [← Finset.prod_compl_mul_prod S (fun v ↦ lrwStepProb G p v (f v)), mul_comm]
    congr 1
    · rw [Finset.prod_image (fun i _ j _ hij ↦ hx hij)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← congr_fun hf i]; rfl
    · rw [← Finset.prod_coe_sort (Sᶜ)]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
        _ _ (fun _ ↦ rfl)
  calc (∑ f : {f : V → V // f ∘ x = y}, ∏ v : V, lrwStepProb G p v (f.1 v))
      = (∏ i : Fin m, lrwStepProb G p (x i) (y i)) *
          ∑ f : {f : V → V // f ∘ x = y}, ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ ↦ hsplit f
    _ = ∏ i : Fin m, lrwStepProb G p (x i) (y i) := by
        have hrest : (∑ f : {f : V → V // f ∘ x = y},
            ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v)) = 1 := by
          rw [Fintype.sum_equiv e _ (fun g ↦ ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (g v))
            (fun _ ↦ rfl), ← Fintype.prod_sum]
          exact Finset.prod_eq_one fun v _ ↦ sum_lrwStepProb G p v.1
        rw [hrest, mul_one]

/-- Two-occupied-node formula for `stickyLRWProb`: if every agent lies at one of two distinct
vertices `x i₀ ≠ x i₁`, `stickyLRWProb` equals the product of the two independent transitions from
`x i₀` and `x i₁` whenever coalesced agents stay together. -/
theorem stickyLRWProb_of_two_nodes [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (p : ℝ)
    {x y : Fin m → V} {i₀ i₁ : Fin m} (hne : x i₀ ≠ x i₁)
    (hcover : ∀ k : Fin m, x k = x i₀ ∨ x k = x i₁)
    (hcoal : ∀ k : Fin m, (x k = x i₀ → y k = y i₀) ∧ (x k = x i₁ → y k = y i₁)) :
    stickyLRWProb G m p x y =
      lrwStepProb G p (x i₀) (y i₀) * lrwStepProb G p (x i₁) (y i₁) := by
  let S : Finset V := {x i₀, x i₁}
  let e : {f : V → V // f ∘ x = y} ≃ (∀ v : {v : V // v ∉ S}, V) :=
    { toFun := fun f v ↦ f.1 v.1
      invFun := fun g ↦ ⟨fun v ↦ if v = x i₀ then y i₀ else if v = x i₁ then y i₁ else
        if hv : v ∈ S then y i₀ else g ⟨v, hv⟩,
        funext fun k ↦ by
          rcases hcover k with hk | hk
          · simp [hk, (hcoal k).1 hk]
          · simp [hk, hne.symm, (hcoal k).2 hk]⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases h0 : v = x i₀
        · subst h0; simp [← congr_fun hf i₀]
        · by_cases h1 : v = x i₁
          · subst h1; simp [h0, ← congr_fun hf i₁]
          · have hv : v ∉ S := by simp [S, h0, h1]
            simp [h0, h1, hv]
      right_inv := fun g ↦ funext fun ⟨v, hv⟩ ↦ by
        have h0 : v ≠ x i₀ := fun h ↦ hv (by simp [S, h])
        have h1 : v ≠ x i₁ := fun h ↦ hv (by simp [S, h])
        simp [h0, h1, hv] }
  have hfilter : stickyLRWProb G m p x y =
      ∑ f : {f : V → V // f ∘ x = y}, ∏ v : V, lrwStepProb G p v (f.1 v) := by
    rw [stickyLRWProb]
    exact Finset.sum_subtype (Finset.univ.filter fun f : V → V ↦ f ∘ x = y)
      (fun f ↦ by simp) (fun f ↦ ∏ v : V, lrwStepProb G p v (f v))
  rw [hfilter]
  have hsplit : ∀ f : {f : V → V // f ∘ x = y},
      (∏ v : V, lrwStepProb G p v (f.1 v)) =
        (lrwStepProb G p (x i₀) (y i₀) * lrwStepProb G p (x i₁) (y i₁)) *
          ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v) := fun ⟨f, hf⟩ ↦ by
    rw [← Finset.prod_compl_mul_prod S (fun v ↦ lrwStepProb G p v (f v)), mul_comm]
    congr 1
    · rw [Finset.prod_pair hne, ← congr_fun hf i₀, ← congr_fun hf i₁]; rfl
    · rw [← Finset.prod_coe_sort (Sᶜ)]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
        _ _ (fun _ ↦ rfl)
  calc (∑ f : {f : V → V // f ∘ x = y}, ∏ v : V, lrwStepProb G p v (f.1 v))
      = (lrwStepProb G p (x i₀) (y i₀) * lrwStepProb G p (x i₁) (y i₁)) *
          ∑ f : {f : V → V // f ∘ x = y}, ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ ↦ hsplit f
    _ = lrwStepProb G p (x i₀) (y i₀) * lrwStepProb G p (x i₁) (y i₁) := by
        have hrest : (∑ f : {f : V → V // f ∘ x = y},
            ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (e f v)) = 1 := by
          rw [Fintype.sum_equiv e _ (fun g ↦ ∏ v : {v : V // v ∉ S}, lrwStepProb G p v.1 (g v))
            (fun _ ↦ rfl), ← Fintype.prod_sum]
          exact Finset.prod_eq_one fun v _ ↦ sum_lrwStepProb G p v.1
        rw [hrest, mul_one]

end GraphMultiAgentProb

section GraphMultiAgentKernels

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Multi-agent Markov kernel for `m` agents walking independently on `G` with laziness profile
`p : Fin m → ℝ`. -/
noncomputable def multiAgentKernel (G : SimpleGraph V) {m : ℕ} (p : Fin m → ℝ) :
    Kernel (Fin m → V) (Fin m → V) :=
  finiteMarkovKernel (multiAgentProb G p)

/-- Definitional expansion of `multiAgentKernel`. -/
theorem multiAgentKernel_def (G : SimpleGraph V) {m : ℕ} (p : Fin m → ℝ) :
    multiAgentKernel G p = finiteMarkovKernel (multiAgentProb G p) := rfl

/-- Real singleton transition probability of `multiAgentKernel G p`. -/
theorem multiAgentKernel_toReal_singleton (G : SimpleGraph V) {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin m → V) :
    (multiAgentKernel G p x {y}).toReal = multiAgentProb G p x y :=
  finiteMarkovKernel_toReal_singleton (multiAgentProb_nonneg G hp x y)

/-- `multiAgentKernel G p` is a Markov kernel when every `p i ∈ [0, 1]`. -/
theorem isMarkovKernel_multiAgentKernel (G : SimpleGraph V) {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (multiAgentKernel G p) :=
  isMarkovKernel_finiteMarkovKernel (multiAgentProb_nonneg G hp) (sum_multiAgentProb G p)

/-- Agreement of `multiAgentKernel G p` on singletons with Mathlib's product measure `Measure.pi`
of independent single-agent `lazyRandomWalkKernel` steps. -/
theorem multiAgentKernel_apply_singleton_eq_pi (G : SimpleGraph V) {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin m → V) :
    multiAgentKernel G p x {y} =
      Measure.pi (fun i : Fin m ↦ lazyRandomWalkKernel G (p i) (x i)) {y} := by
  let _ : ∀ i : Fin m, IsProbabilityMeasure (lazyRandomWalkKernel G (p i) (x i)) := fun i ↦ by
    have hmk := isMarkovKernel_lazyRandomWalkKernel G (hp i).1 (hp i).2
    exact hmk.isProbabilityMeasure (x i)
  have hpi : ({y} : Set (Fin m → V)) = Set.univ.pi (fun i ↦ {y i}) := by
    ext z; simp [funext_iff]
  rw [multiAgentKernel, finiteMarkovKernel_apply_singleton, hpi, Measure.pi_pi, multiAgentProb,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ lrwStepProb_nonneg G (hp i).1 (hp i).2 _ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← lazyRandomWalkKernel_apply_singleton G (hp i).1 (hp i).2]

/-- Common-laziness multi-agent Markov kernel where all `m` agents use the same laziness `p`. -/
noncomputable def commonLRWKernel (G : SimpleGraph V) (m : ℕ) (p : ℝ) :
    Kernel (Fin m → V) (Fin m → V) :=
  multiAgentKernel G (fun _ : Fin m ↦ p)

/-- Definitional expansion of `commonLRWKernel`. -/
theorem commonLRWKernel_def (G : SimpleGraph V) (m : ℕ) (p : ℝ) :
    commonLRWKernel G m p = multiAgentKernel G (fun _ : Fin m ↦ p) := rfl

/-- Real singleton transition probability of `commonLRWKernel G m p`. -/
theorem commonLRWKernel_toReal_singleton (G : SimpleGraph V) (m : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x y : Fin m → V) :
    (commonLRWKernel G m p x {y}).toReal = ∏ i : Fin m, lrwStepProb G p (x i) (y i) :=
  multiAgentKernel_toReal_singleton G (fun _ ↦ ⟨hp₀, hp₁⟩) x y

/-- `commonLRWKernel G m p` is a Markov kernel for `p ∈ [0, 1]`. -/
theorem isMarkovKernel_commonLRWKernel (G : SimpleGraph V) (m : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : IsMarkovKernel (commonLRWKernel G m p) :=
  isMarkovKernel_multiAgentKernel G (fun _ ↦ ⟨hp₀, hp₁⟩)

/-- Population-dependent multi-agent Markov kernel on `Fin m → V`. -/
noncomputable def popDependentKernel [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℕ → ℝ) :
    Kernel (Fin m → V) (Fin m → V) :=
  finiteMarkovKernel (popDependentProb G m p)

/-- Definitional expansion of `popDependentKernel`. -/
theorem popDependentKernel_def [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℕ → ℝ) :
    popDependentKernel G m p = finiteMarkovKernel (popDependentProb G m p) := rfl

/-- Real singleton transition probability of `popDependentKernel G m p`. -/
theorem popDependentKernel_toReal_singleton [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    {p : ℕ → ℝ} (hp : ∀ k, 1 ≤ k → k ≤ m → p k ∈ Set.Icc (0 : ℝ) 1) (x y : Fin m → V) :
    (popDependentKernel G m p x {y}).toReal = popDependentProb G m p x y := by
  refine finiteMarkovKernel_toReal_singleton (Finset.prod_nonneg fun i _ ↦ ?_)
  have hk := hp _ (one_le_nodePopulation_self x i) (nodePopulation_le x (x i))
  exact lrwStepProb_nonneg G hk.1 hk.2 _ _

/-- `popDependentKernel G m p` is a Markov kernel whenever `p k ∈ [0, 1]` for `1 ≤ k ≤ m`. -/
theorem isMarkovKernel_popDependentKernel [DecidableEq V] (G : SimpleGraph V) (m : ℕ)
    {p : ℕ → ℝ} (hp : ∀ k, 1 ≤ k → k ≤ m → p k ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (popDependentKernel G m p) := by
  refine isMarkovKernel_finiteMarkovKernel (fun x y ↦ ?_) (fun x ↦ ?_)
  · exact Finset.prod_nonneg fun i _ ↦ by
      have hk := hp _ (one_le_nodePopulation_self x i) (nodePopulation_le x (x i))
      exact lrwStepProb_nonneg G hk.1 hk.2 _ _
  · simp only [popDependentProb, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ sum_lrwStepProb G _ (x i)

/-- Constant population-dependent strategy reduces identically to `commonLRWKernel`. -/
@[simp]
theorem popDependentKernel_const [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℝ) :
    popDependentKernel G m (fun _ ↦ p) = commonLRWKernel G m p := rfl

/-- Coalescing sticky multi-agent Markov kernel for the gathering (multi-rendezvous) problem. -/
noncomputable def stickyLRWKernel [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℝ) :
    Kernel (Fin m → V) (Fin m → V) :=
  finiteMarkovKernel (stickyLRWProb G m p)

/-- Definitional expansion of `stickyLRWKernel`. -/
theorem stickyLRWKernel_def [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (p : ℝ) :
    stickyLRWKernel G m p = finiteMarkovKernel (stickyLRWProb G m p) := rfl

/-- Real singleton transition probability of `stickyLRWKernel G m p`. -/
theorem stickyLRWKernel_toReal_singleton [DecidableEq V] (G : SimpleGraph V) (m : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x y : Fin m → V) :
    (stickyLRWKernel G m p x {y}).toReal = stickyLRWProb G m p x y :=
  finiteMarkovKernel_toReal_singleton <|
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun v _ ↦ lrwStepProb_nonneg G hp₀ hp₁ v _

/-- `stickyLRWKernel G m p` is a Markov kernel for `p ∈ [0, 1]`. -/
theorem isMarkovKernel_stickyLRWKernel [DecidableEq V] (G : SimpleGraph V) (m : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : IsMarkovKernel (stickyLRWKernel G m p) := by
  refine isMarkovKernel_finiteMarkovKernel (fun x y ↦ ?_) (fun x ↦ ?_)
  · exact Finset.sum_nonneg fun f _ ↦
      Finset.prod_nonneg fun v _ ↦ lrwStepProb_nonneg G hp₀ hp₁ v (f v)
  · simp only [stickyLRWProb]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → V)) : Set (Fin m → V))
        (fun y : Fin m → V ↦ Finset.univ.filter fun f : V → V ↦ f ∘ x = y) :=
      fun y₁ _ y₂ _ hy ↦ Finset.disjoint_filter.mpr fun f _ h1 h2 ↦ hy (h1.symm.trans h2)
    rw [← Finset.sum_biUnion hdisj]
    have hunion : (Finset.univ.biUnion fun y : Fin m → V ↦
        Finset.univ.filter fun f : V → V ↦ f ∘ x = y) = Finset.univ := by ext f; simp
    rw [hunion, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun v _ ↦ sum_lrwStepProb G p v

end GraphMultiAgentKernels

end MultiAgentKernels

end Papers.arxiv_2111_05958
