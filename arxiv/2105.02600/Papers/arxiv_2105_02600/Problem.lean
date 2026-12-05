module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Guillot, El-Houssaine Aghezzaf,
   Nour-Eddin El Faouzi, Angelo Furno, "Optimal Subgraph on Disturbed Network", arXiv:2105.02600
   (v1), https://arxiv.org/abs/2105.02600. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Optimal Subgraph on Disturbed Network: Problem Formulation

This module formalizes Section 3 (`\label{sec:definitionProblem}`) of Guillot, Aghezzaf,
El Faouzi, and Furno (`arXiv:2105.02600v1`), defining the public transportation network, the
complete bipartite urban access network, exact and access-simplified travel times, total weighted
traveling time, feasibility constraints, and optimal subgraphs for the Optimal Subgraph on
Disturbed Network Problem (OSDNP).

## Main declarations

- `Papers.«arxiv-2105.02600».TransitNetwork`: public transportation graph `PTN`, edge costs,
  all-pairs shortest-path cost matrix `PC`, access times `d`, and origin-destination demand `OD`.
- `Papers.«arxiv-2105.02600».TransitNetwork.urbanNetwork`: complete bipartite urban access graph
  `completeBipartiteGraph U V`.
- `Papers.«arxiv-2105.02600».TransitNetwork.dAcc`, `Papers.«arxiv-2105.02600».TransitNetwork.acc`,
  `Papers.«arxiv-2105.02600».TransitNetwork.dAccSubset`: minimum access times and nearest stops.
- `Papers.«arxiv-2105.02600».TransitNetwork.exactOptTravelTime`,
  `Papers.«arxiv-2105.02600».TransitNetwork.exactTotalWeightedTime`: exact itinerary travel time
  and total weighted traveling time prior to the delay simplification assumption, together with
  subset monotonicity (`exactTotalWeightedTimeFull_le`).
- `Papers.«arxiv-2105.02600».TransitNetwork.optTravelTime`,
  `Papers.«arxiv-2105.02600».TransitNetwork.totalWeightedTime`: simplified itinerary travel time
  and total weighted traveling time under the access-delay assumption.
- `Papers.«arxiv-2105.02600».SubgraphProblem`: OSDNP instance
  `(PTN, c, PC, UN, d, OD, p_elim, α, k)`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.IsFeasibleSubgraph`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.IsOptimalSubgraph`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.exists_isOptimalSubgraph_of_nonempty`: feasible and
  optimal stop subsets and existence of an optimal subgraph.

## Source correspondence

Compiled source `main.tex` (`arXiv:2105.02600v1`), Section 3
(`\label{sec:definitionProblem}`, lines 59–163):

- Line 61 (`PTN`, `c`, `PC`) and line 70 (`UN`, `d`, `d_{acc}`, `acc`, `OD`): `TransitNetwork`,
  `TransitNetwork.urbanNetwork`, `TransitNetwork.dAcc`, `TransitNetwork.acc`.
- Equations `\label{optVSol}` (line 96), `\label{optV}` (line 104), and lines 100, 108, 110, 114:
  `TransitNetwork.exactOptTravelTime`, `TransitNetwork.exactOptTravelTimeFull`,
  `TransitNetwork.exactTotalWeightedTime`, `TransitNetwork.dAccSubset`,
  `TransitNetwork.exactTotalWeightedTimeFull_le`.
- Assumption (`\label{optVSolAss,optVsolAssumptionSimpl}`, lines 123–139):
  `TransitNetwork.optTravelTime`, `TransitNetwork.optTravelTime_eq_inf'_product`,
  `TransitNetwork.totalWeightedTime`, `TransitNetwork.totalWeightedTimeFull_le`.
- Lines 86–92 and constraints `A)`–`C)` (lines 152–160): `SubgraphProblem`,
  `SubgraphProblem.IsFeasibleSubgraph`, `SubgraphProblem.IsOptimalSubgraph`,
  `SubgraphProblem.finite_isFeasibleSubgraph`,
  `SubgraphProblem.exists_isOptimalSubgraph_of_nonempty`.

## Formalization notes

- In `main.tex` line 114, the prose states `$TWT_V \leq TWT_{V_{sol}}$` and writes the non-negative
  delay as `$TWT_V - TWT_{V_{sol}} \geq 0$` (sign reversal of `$TWT_{V_{sol}} - TWT_V \geq 0$`).
- In `main.tex` line 127 (Eq. (3)), the minimum is written over `$(v_1, v_2) \in V^2$`
  instead of `$(v_1, v_2) \in V_{sol}^2$`; the formalization uses the simplified formula in
  Eq. (4) (line 135).
- See `README.md` (`## Formalization Notes`) for details and compiling counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2105_02600

open Finset SimpleGraph

noncomputable section

/-- A public transportation and urban access network consisting of an undirected transit graph
`ptn` on stops `V` with non-negative edge travel times `edgeCost` and shortest-path matrix
`shortestPathCost`, non-negative access times `accessTime` from urban centroids `U` to stops `V`,
and integer origin-destination travel demands `demand`. -/
structure TransitNetwork (U V : Type*) [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] where
  /-- Undirected public transportation graph `PTN = (V, E_t)` on bus stops `V`. -/
  ptn : SimpleGraph V
  /-- Non-negative edge traveling-time function `c : E_t → ℝ⁺`. -/
  edgeCost : ptn.edgeSet → ℝ
  /-- Non-negativity of edge traveling times. -/
  edgeCost_nonneg : ∀ e, 0 ≤ edgeCost e
  /-- Shortest-path traveling-time matrix `PC` on pairs of bus stops. -/
  shortestPathCost : V → V → ℝ
  /-- Non-negativity of shortest-path traveling times. -/
  shortestPathCost_nonneg : ∀ v₁ v₂, 0 ≤ shortestPathCost v₁ v₂
  /-- Access walking time `d(u, v)` from urban centroid `u` to bus stop `v`. -/
  accessTime : U → V → ℝ
  /-- Non-negativity of access walking times. -/
  accessTime_nonneg : ∀ u v, 0 ≤ accessTime u v
  /-- Origin-destination passenger demand matrix `OD`. -/
  demand : U → U → ℕ

namespace TransitNetwork

section NetworkDefs

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The complete bipartite urban network `UN = (U ∪ V, E_u)` connecting every urban centroid in
`U` to every bus stop in `V`. -/
def urbanNetwork (U V : Type*) : SimpleGraph (U ⊕ V) :=
  completeBipartiteGraph U V

/-- Definitional equality for `urbanNetwork`. -/
lemma urbanNetwork_def (U V : Type*) :
    urbanNetwork U V = completeBipartiteGraph U V :=
  rfl

/-- Minimal access time `d_{acc}^{V_{sol}}(u) = min_{v ∈ V_{sol}} d(u, v)` from urban centroid `u`
to a nonempty subset of bus stops `vSol`. -/
def dAccSubset (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) (u : U) : ℝ :=
  vSol.inf' hv (fun v ↦ net.accessTime u v)

/-- Definitional equality for `dAccSubset`. -/
lemma dAccSubset_def (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) (u : U) :
    net.dAccSubset vSol hv u = vSol.inf' hv (fun v ↦ net.accessTime u v) :=
  rfl

/-- Any stop `v ∈ vSol` bounds `dAccSubset vSol hv u` from above. -/
lemma dAccSubset_le (net : TransitNetwork U V) {vSol : Finset V} (hv : vSol.Nonempty) (u : U)
    {v : V} (hvMem : v ∈ vSol) :
    net.dAccSubset vSol hv u ≤ net.accessTime u v :=
  Finset.inf'_le (fun w ↦ net.accessTime u w) hvMem

/-- Lower-bound characterization for `dAccSubset`. -/
@[simp, grind =]
lemma le_dAccSubset_iff (net : TransitNetwork U V) {vSol : Finset V} (hv : vSol.Nonempty) (u : U)
    {r : ℝ} :
    r ≤ net.dAccSubset vSol hv u ↔ ∀ v ∈ vSol, r ≤ net.accessTime u v :=
  Finset.le_inf'_iff hv (fun v ↦ net.accessTime u v)

/-- Non-negativity of `dAccSubset`. -/
lemma dAccSubset_nonneg (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) (u : U) :
    0 ≤ net.dAccSubset vSol hv u :=
  (net.le_dAccSubset_iff hv u).2 (fun v _ ↦ net.accessTime_nonneg u v)

/-- Shrinking the active stop subset cannot decrease the minimal access time. -/
lemma dAccSubset_anti (net : TransitNetwork U V) {v₁ v₂ : Finset V} (hv₁ : v₁.Nonempty)
    (hv₂ : v₂.Nonempty) (hSub : v₁ ⊆ v₂) (u : U) :
    net.dAccSubset v₂ hv₂ u ≤ net.dAccSubset v₁ hv₁ u :=
  Finset.inf'_mono (fun v ↦ net.accessTime u v) hSub hv₁

/-- Existence of a stop in `vSol` attaining `dAccSubset vSol hv u`. -/
lemma exists_min_dAccSubset (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u : U) :
    ∃ v ∈ vSol, net.accessTime u v = net.dAccSubset vSol hv u := by
  classical
  obtain ⟨v, hvMem, hvMin⟩ := Finset.exists_min_image vSol (fun w ↦ net.accessTime u w) hv
  refine ⟨v, hvMem, le_antisymm ?_ (net.dAccSubset_le hv u hvMem)⟩
  exact (net.le_dAccSubset_iff hv u).2 hvMin

/-- Exact optimal travel time `Opt_{V_{sol}}(u₁, u₂)` between urban centroids `u₁` and `u₂` using
a nonempty stop subset `vSol`, prior to the access-delay simplification assumption. -/
def exactOptTravelTime (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u₁ u₂ : U) : ℝ :=
  (vSol ×ˢ vSol).inf' (hv.product hv)
    (fun p ↦ net.accessTime u₁ p.1 + net.shortestPathCost p.1 p.2 + net.accessTime u₂ p.2)

/-- Definitional equality for `exactOptTravelTime`. -/
lemma exactOptTravelTime_def (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u₁ u₂ : U) :
    net.exactOptTravelTime vSol hv u₁ u₂ =
      (vSol ×ˢ vSol).inf' (hv.product hv)
        (fun p ↦ net.accessTime u₁ p.1 + net.shortestPathCost p.1 p.2 + net.accessTime u₂ p.2) :=
  rfl

/-- Exact total weighted traveling time `TWT_{V_{sol}}` prior to the access-delay assumption. -/
def exactTotalWeightedTime (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) :
    ℝ :=
  ∑ u₁ : U, ∑ u₂ : U, (net.demand u₁ u₂ : ℝ) * net.exactOptTravelTime vSol hv u₁ u₂

/-- Definitional equality for `exactTotalWeightedTime`. -/
lemma exactTotalWeightedTime_def (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) :
    net.exactTotalWeightedTime vSol hv =
      ∑ u₁ : U, ∑ u₂ : U, (net.demand u₁ u₂ : ℝ) * net.exactOptTravelTime vSol hv u₁ u₂ :=
  rfl

/-- Deleting stops cannot decrease exact pairwise travel times. -/
lemma exactOptTravelTime_anti (net : TransitNetwork U V) {v₁ v₂ : Finset V} (hv₁ : v₁.Nonempty)
    (hv₂ : v₂.Nonempty) (hSub : v₁ ⊆ v₂) (u₁ u₂ : U) :
    net.exactOptTravelTime v₂ hv₂ u₁ u₂ ≤ net.exactOptTravelTime v₁ hv₁ u₁ u₂ :=
  Finset.inf'_mono _ (Finset.product_subset_product hSub hSub) (hv₁.product hv₁)

/-- Deleting stops cannot decrease exact total weighted traveling time (`TWT_{V₂} ≤ TWT_{V₁}`). -/
lemma exactTotalWeightedTime_anti (net : TransitNetwork U V) {v₁ v₂ : Finset V} (hv₁ : v₁.Nonempty)
    (hv₂ : v₂.Nonempty) (hSub : v₁ ⊆ v₂) :
    net.exactTotalWeightedTime v₂ hv₂ ≤ net.exactTotalWeightedTime v₁ hv₁ := by
  simp only [exactTotalWeightedTime_def]
  refine Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (net.exactOptTravelTime_anti hv₁ hv₂ hSub u₁ u₂)
    (Nat.cast_nonneg _)

section NonemptyStops

variable [Nonempty V]

/-- Minimal access time `d_{acc}(u) = min_{v ∈ V} d(u, v)` over all stops in `V`. -/
def dAcc (net : TransitNetwork U V) (u : U) : ℝ :=
  net.dAccSubset Finset.univ Finset.univ_nonempty u

/-- Definitional equality for `dAcc`. -/
lemma dAcc_def (net : TransitNetwork U V) (u : U) :
    net.dAcc u = net.dAccSubset Finset.univ Finset.univ_nonempty u :=
  rfl

/-- `dAccSubset` on `Finset.univ` equals `dAcc`. -/
@[simp, grind =]
lemma dAccSubset_univ (net : TransitNetwork U V) (u : U) :
    net.dAccSubset Finset.univ Finset.univ_nonempty u = net.dAcc u :=
  rfl

/-- Every stop `v : V` has `dAcc u ≤ accessTime u v`. -/
lemma dAcc_le (net : TransitNetwork U V) (u : U) (v : V) :
    net.dAcc u ≤ net.accessTime u v :=
  net.dAccSubset_le Finset.univ_nonempty u (Finset.mem_univ v)

/-- Non-negativity of `dAcc`. -/
lemma dAcc_nonneg (net : TransitNetwork U V) (u : U) : 0 ≤ net.dAcc u :=
  net.dAccSubset_nonneg Finset.univ Finset.univ_nonempty u

/-- For any nonempty stop subset `vSol`, `dAcc u ≤ dAccSubset vSol hv u`. -/
lemma dAcc_le_dAccSubset (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) (u : U) :
    net.dAcc u ≤ net.dAccSubset vSol hv u :=
  net.dAccSubset_anti hv Finset.univ_nonempty (Finset.subset_univ vSol) u

/-- A nearest bus stop `acc(u) ∈ argmin_{v ∈ V} d(u, v)` for urban centroid `u`. -/
def acc (net : TransitNetwork U V) (u : U) : V :=
  Classical.choose (net.exists_min_dAccSubset Finset.univ Finset.univ_nonempty u)

/-- The access time to `acc u` equals `dAcc u`. -/
@[simp, grind =]
lemma accessTime_acc_eq_dAcc (net : TransitNetwork U V) (u : U) :
    net.accessTime u (net.acc u) = net.dAcc u :=
  (Classical.choose_spec (net.exists_min_dAccSubset Finset.univ Finset.univ_nonempty u)).2

/-- `acc u` minimizes `accessTime u` over all `v : V`. -/
lemma acc_spec (net : TransitNetwork U V) (u : U) (v : V) :
    net.accessTime u (net.acc u) ≤ net.accessTime u v := by
  rw [net.accessTime_acc_eq_dAcc]
  exact net.dAcc_le u v

/-- Exact optimal travel time `Opt_V(u₁, u₂)` in the full network `V`. -/
def exactOptTravelTimeFull (net : TransitNetwork U V) (u₁ u₂ : U) : ℝ :=
  net.exactOptTravelTime Finset.univ Finset.univ_nonempty u₁ u₂

/-- Definitional equality for `exactOptTravelTimeFull`. -/
lemma exactOptTravelTimeFull_def (net : TransitNetwork U V) (u₁ u₂ : U) :
    net.exactOptTravelTimeFull u₁ u₂ =
      net.exactOptTravelTime Finset.univ Finset.univ_nonempty u₁ u₂ :=
  rfl

/-- Exact total weighted traveling time `TWT_V` in the full network `V`. -/
def exactTotalWeightedTimeFull (net : TransitNetwork U V) : ℝ :=
  net.exactTotalWeightedTime Finset.univ Finset.univ_nonempty

/-- Definitional equality for `exactTotalWeightedTimeFull`. -/
lemma exactTotalWeightedTimeFull_def (net : TransitNetwork U V) :
    net.exactTotalWeightedTimeFull =
      net.exactTotalWeightedTime Finset.univ Finset.univ_nonempty :=
  rfl

/-- In the exact model, `TWT_V ≤ TWT_{V_{sol}}`, so the induced total weighted delay
`TWT_{V_{sol}} - TWT_V` is non-negative. -/
theorem exactTotalWeightedTimeFull_le (net : TransitNetwork U V) (vSol : Finset V)
    (hv : vSol.Nonempty) :
    net.exactTotalWeightedTimeFull ≤ net.exactTotalWeightedTime vSol hv :=
  net.exactTotalWeightedTime_anti hv Finset.univ_nonempty (Finset.subset_univ vSol)

/-- Simplified optimal travel time `Opt_{V_{sol}}(u₁, u₂)` under the access-delay assumption
(`d_{acc}^{V_{sol}}(u₁) + d_{acc}^{V_{sol}}(u₂) + PC[acc(u₁)][acc(u₂)]`). -/
def optTravelTime (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u₁ u₂ : U) : ℝ :=
  net.dAccSubset vSol hv u₁ + net.dAccSubset vSol hv u₂ +
    net.shortestPathCost (net.acc u₁) (net.acc u₂)

/-- Definitional equality for `optTravelTime`. -/
lemma optTravelTime_def (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u₁ u₂ : U) :
    net.optTravelTime vSol hv u₁ u₂ =
      net.dAccSubset vSol hv u₁ + net.dAccSubset vSol hv u₂ +
        net.shortestPathCost (net.acc u₁) (net.acc u₂) :=
  rfl

/-- Minimizing `d(u₁, v₁) + PC[acc(u₁)][acc(u₂)] + d(u₂, v₂)` over `(v₁, v₂) ∈ vSol ×ˢ vSol`
reduces algebraically to `optTravelTime vSol hv u₁ u₂`. -/
theorem optTravelTime_eq_inf'_product (net : TransitNetwork U V) (vSol : Finset V)
    (hv : vSol.Nonempty) (u₁ u₂ : U) :
    (vSol ×ˢ vSol).inf' (hv.product hv)
      (fun p ↦ net.accessTime u₁ p.1 + net.shortestPathCost (net.acc u₁) (net.acc u₂) +
        net.accessTime u₂ p.2) =
      net.optTravelTime vSol hv u₁ u₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₁, hv₁, hEq₁⟩ := net.exists_min_dAccSubset vSol hv u₁
    obtain ⟨v₂, hv₂, hEq₂⟩ := net.exists_min_dAccSubset vSol hv u₂
    have hMem : (v₁, v₂) ∈ vSol ×ˢ vSol := Finset.mem_product.2 ⟨hv₁, hv₂⟩
    have hLe := Finset.inf'_le
      (fun p : V × V ↦ net.accessTime u₁ p.1 + net.shortestPathCost (net.acc u₁) (net.acc u₂) +
        net.accessTime u₂ p.2) hMem
    simp only [optTravelTime_def, ← hEq₁, ← hEq₂]
    linarith
  · rw [Finset.le_inf'_iff]
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp₁, hp₂⟩
    have h₁ := net.dAccSubset_le hv u₁ hp₁
    have h₂ := net.dAccSubset_le hv u₂ hp₂
    simp only [optTravelTime_def]
    linarith

/-- Non-negativity of `optTravelTime`. -/
lemma optTravelTime_nonneg (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty)
    (u₁ u₂ : U) :
    0 ≤ net.optTravelTime vSol hv u₁ u₂ := by
  simp only [optTravelTime_def]
  linarith [net.dAccSubset_nonneg vSol hv u₁, net.dAccSubset_nonneg vSol hv u₂,
    net.shortestPathCost_nonneg (net.acc u₁) (net.acc u₂)]

/-- Simplified optimal travel time `Opt_V(u₁, u₂)` on the full stop set `V`. -/
def optTravelTimeFull (net : TransitNetwork U V) (u₁ u₂ : U) : ℝ :=
  net.optTravelTime Finset.univ Finset.univ_nonempty u₁ u₂

/-- Expanded form of `optTravelTimeFull`. -/
@[simp, grind =]
lemma optTravelTimeFull_eq (net : TransitNetwork U V) (u₁ u₂ : U) :
    net.optTravelTimeFull u₁ u₂ =
      net.dAcc u₁ + net.dAcc u₂ + net.shortestPathCost (net.acc u₁) (net.acc u₂) := by
  simp [optTravelTimeFull, optTravelTime_def]

/-- Under the simplified travel-time model, `Opt_V(u₁, u₂) ≤ Opt_{V_{sol}}(u₁, u₂)`. -/
lemma optTravelTimeFull_le_optTravelTime (net : TransitNetwork U V) (vSol : Finset V)
    (hv : vSol.Nonempty) (u₁ u₂ : U) :
    net.optTravelTimeFull u₁ u₂ ≤ net.optTravelTime vSol hv u₁ u₂ := by
  simp only [optTravelTimeFull_eq, optTravelTime_def]
  linarith [net.dAcc_le_dAccSubset vSol hv u₁, net.dAcc_le_dAccSubset vSol hv u₂]

/-- Total weighted traveling time `TWT_{V_{sol}}` under the simplified travel-time model. -/
def totalWeightedTime (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) : ℝ :=
  ∑ u₁ : U, ∑ u₂ : U, (net.demand u₁ u₂ : ℝ) * net.optTravelTime vSol hv u₁ u₂

/-- Definitional equality for `totalWeightedTime`. -/
lemma totalWeightedTime_def (net : TransitNetwork U V) (vSol : Finset V) (hv : vSol.Nonempty) :
    net.totalWeightedTime vSol hv =
      ∑ u₁ : U, ∑ u₂ : U, (net.demand u₁ u₂ : ℝ) * net.optTravelTime vSol hv u₁ u₂ :=
  rfl

/-- Total weighted traveling time `TWT_V` on the full stop set `V`. -/
def totalWeightedTimeFull (net : TransitNetwork U V) : ℝ :=
  net.totalWeightedTime Finset.univ Finset.univ_nonempty

/-- In the simplified travel-time model, `TWT_V ≤ TWT_{V_{sol}}`, so the induced total weighted
delay `TWT_{V_{sol}} - TWT_V` is non-negative. -/
theorem totalWeightedTimeFull_le (net : TransitNetwork U V) (vSol : Finset V)
    (hv : vSol.Nonempty) :
    net.totalWeightedTimeFull ≤ net.totalWeightedTime vSol hv := by
  simp only [totalWeightedTimeFull, totalWeightedTime_def]
  refine Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (net.optTravelTimeFull_le_optTravelTime vSol hv u₁ u₂)
    (Nat.cast_nonneg _)

end NonemptyStops

end NetworkDefs

end TransitNetwork

/-- An instance `I = (PTN, c, PC, UN, d, OD, p_{elim}, α, k)` of the Optimal Subgraph on
Disturbed Network Problem (OSDNP). -/
structure SubgraphProblem (U V : Type*) [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] where
  /-- Underlying transit and urban access network. -/
  net : TransitNetwork U V
  /-- Minimum required stop deletion fraction `p_{elim} ∈ [0, 1]`. -/
  pElim : ℝ
  /-- Non-negativity of `p_{elim}`. -/
  pElim_nonneg : 0 ≤ pElim
  /-- Upper bound `p_{elim} ≤ 1`. -/
  pElim_le_one : pElim ≤ 1
  /-- Admissible multiplicative travel-time increase factor `α > 1`. -/
  alpha : ℝ
  /-- Condition `1 < α`. -/
  one_lt_alpha : 1 < alpha
  /-- Per-centroid admissible multiplicative access-time increase factor `k[u] ≥ 0`. -/
  accessFactor : U → ℝ
  /-- Non-negativity of `k[u]`. -/
  accessFactor_nonneg : ∀ u, 0 ≤ accessFactor u

namespace SubgraphProblem

section FeasibilityAndOptimality

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- A subset of bus stops `vSol : Finset V` is feasible (`vSol ∈ V_F`) for `I` if it is nonempty
and satisfies constraints `A)` access-time increase bound, `B)` pairwise travel-time increase
bound, and `C)` minimum stop deletion cardinality bound. -/
def IsFeasibleSubgraph (I : SubgraphProblem U V) (vSol : Finset V) : Prop :=
  ∃ hv : vSol.Nonempty,
    (∀ u : U, I.net.dAccSubset vSol hv u ≤ I.accessFactor u * I.net.dAcc u) ∧
    (∀ u₁ u₂ : U, I.net.optTravelTime vSol hv u₁ u₂ ≤ I.alpha * I.net.optTravelTimeFull u₁ u₂) ∧
    ((vSol.card : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ))

/-- Definitional equality for `IsFeasibleSubgraph`. -/
lemma isFeasibleSubgraph_def (I : SubgraphProblem U V) (vSol : Finset V) :
    I.IsFeasibleSubgraph vSol =
      (∃ hv : vSol.Nonempty,
        (∀ u : U, I.net.dAccSubset vSol hv u ≤ I.accessFactor u * I.net.dAcc u) ∧
        (∀ u₁ u₂ : U,
          I.net.optTravelTime vSol hv u₁ u₂ ≤ I.alpha * I.net.optTravelTimeFull u₁ u₂) ∧
        ((vSol.card : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ))) :=
  rfl

/-- Characterization of `IsFeasibleSubgraph`. -/
@[simp, grind =]
lemma isFeasibleSubgraph_iff (I : SubgraphProblem U V) {vSol : Finset V} :
    I.IsFeasibleSubgraph vSol ↔
      ∃ hv : vSol.Nonempty,
        (∀ u : U, I.net.dAccSubset vSol hv u ≤ I.accessFactor u * I.net.dAcc u) ∧
        (∀ u₁ u₂ : U,
          I.net.optTravelTime vSol hv u₁ u₂ ≤ I.alpha * I.net.optTravelTimeFull u₁ u₂) ∧
        ((vSol.card : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ)) :=
  Iff.rfl

/-- Any feasible subgraph is nonempty. -/
lemma IsFeasibleSubgraph.nonempty {I : SubgraphProblem U V} {vSol : Finset V}
    (h : I.IsFeasibleSubgraph vSol) : vSol.Nonempty :=
  h.1

/-- Constraint `A)` for a feasible subgraph. -/
lemma IsFeasibleSubgraph.access_le {I : SubgraphProblem U V} {vSol : Finset V}
    (h : I.IsFeasibleSubgraph vSol) (u : U) :
    I.net.dAccSubset vSol h.nonempty u ≤ I.accessFactor u * I.net.dAcc u :=
  h.2.1 u

/-- Constraint `B)` for a feasible subgraph. -/
lemma IsFeasibleSubgraph.travel_le {I : SubgraphProblem U V} {vSol : Finset V}
    (h : I.IsFeasibleSubgraph vSol) (u₁ u₂ : U) :
    I.net.optTravelTime vSol h.nonempty u₁ u₂ ≤ I.alpha * I.net.optTravelTimeFull u₁ u₂ :=
  h.2.2.1 u₁ u₂

/-- Constraint `C)` for a feasible subgraph. -/
lemma IsFeasibleSubgraph.card_le {I : SubgraphProblem U V} {vSol : Finset V}
    (h : I.IsFeasibleSubgraph vSol) :
    (vSol.card : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ) :=
  h.2.2.2

/-- A subset of bus stops `vStar : Finset V` is an optimal solution of OSDNP if it is feasible
and minimizes `totalWeightedTime` among all feasible subgraphs. -/
def IsOptimalSubgraph (I : SubgraphProblem U V) (vStar : Finset V) : Prop :=
  ∃ hvStar : vStar.Nonempty,
    I.IsFeasibleSubgraph vStar ∧
    ∀ (vSol : Finset V) (hv : vSol.Nonempty),
      I.IsFeasibleSubgraph vSol →
        I.net.totalWeightedTime vStar hvStar ≤ I.net.totalWeightedTime vSol hv

/-- Definitional equality for `IsOptimalSubgraph`. -/
lemma isOptimalSubgraph_def (I : SubgraphProblem U V) (vStar : Finset V) :
    I.IsOptimalSubgraph vStar =
      (∃ hvStar : vStar.Nonempty,
        I.IsFeasibleSubgraph vStar ∧
        ∀ (vSol : Finset V) (hv : vSol.Nonempty),
          I.IsFeasibleSubgraph vSol →
            I.net.totalWeightedTime vStar hvStar ≤ I.net.totalWeightedTime vSol hv) :=
  rfl

/-- Characterization of `IsOptimalSubgraph`. -/
@[simp, grind =]
lemma isOptimalSubgraph_iff (I : SubgraphProblem U V) {vStar : Finset V} :
    I.IsOptimalSubgraph vStar ↔
      ∃ hvStar : vStar.Nonempty,
        I.IsFeasibleSubgraph vStar ∧
        ∀ (vSol : Finset V) (hv : vSol.Nonempty),
          I.IsFeasibleSubgraph vSol →
            I.net.totalWeightedTime vStar hvStar ≤ I.net.totalWeightedTime vSol hv :=
  Iff.rfl

/-- The set `{vSol : Finset V | I.IsFeasibleSubgraph vSol}` of feasible solutions is finite. -/
theorem finite_isFeasibleSubgraph (I : SubgraphProblem U V) :
    {vSol : Finset V | I.IsFeasibleSubgraph vSol}.Finite :=
  Set.toFinite _

/-- Whenever at least one feasible subgraph exists, OSDNP admits an optimal subgraph. -/
theorem exists_isOptimalSubgraph_of_nonempty (I : SubgraphProblem U V)
    (hne : ∃ vSol : Finset V, I.IsFeasibleSubgraph vSol) :
    ∃ vStar : Finset V, I.IsOptimalSubgraph vStar := by
  classical
  let feas : Finset (Finset V) := Finset.univ.filter (fun vSol ↦ I.IsFeasibleSubgraph vSol)
  have hFeasNe : feas.Nonempty := by
    obtain ⟨vSol, hvSol⟩ := hne
    exact ⟨vSol, Finset.mem_filter.2 ⟨Finset.mem_univ vSol, hvSol⟩⟩
  let obj : Finset V → ℝ := fun vSol ↦
    if hv : vSol.Nonempty then I.net.totalWeightedTime vSol hv else 0
  obtain ⟨vStar, hvStarMem, hvStarMin⟩ :=
    Set.exists_min_image (feas : Set (Finset V)) obj feas.finite_toSet hFeasNe
  have hvStarFeas : I.IsFeasibleSubgraph vStar := (Finset.mem_filter.1 hvStarMem).2
  refine ⟨vStar, hvStarFeas.nonempty, hvStarFeas, fun vSol hv hvSol ↦ ?_⟩
  have hvSolMem : vSol ∈ feas := Finset.mem_filter.2 ⟨Finset.mem_univ vSol, hvSol⟩
  have hLe := hvStarMin vSol hvSolMem
  simpa only [obj, dite_eq_left hvStarFeas.nonempty, dite_eq_left hv] using hLe

end FeasibilityAndOptimality

end SubgraphProblem

end

end Papers.arxiv_2105_02600
