module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Network Coloring Game: Definitions, Strategies, and Markov Chains

This module formalizes the core definitions of the network coloring game, the Greedy strategy,
and the Frugal strategy from Fryganiotis, Papavassiliou, and Pelekis,
*A note on the network coloring game: A randomized distributed $(\Delta + 1)$-coloring algorithm*
(`arXiv:2106.00402`, Section 1.1, Section 1.3, and Section 2).

## Main definitions

- `Papers.arxiv_2106_00402.isHappy`, `happySet`, `unhappySet`, `payoff`, `isNashEquilibrium` —
  player happiness, payoffs, and Nash equilibria (proper `k`-colorings) on a finite simple graph.
- `neighborColors`, `freeColors`, `candidateColors`, `frugalAvailColors`, `greedyAvailColors` —
  neighbor color sets $\mathcal{C}_t(v)$, free colors $[k] \setminus \mathcal{C}_t(v)$,
  candidate colors $\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))$, and strategy availability
  sets $\mathcal{A}_t(v)$.
- `happyNeighbors`, `unhappyNeighbors`, `happyNeighborColors`, `happyNeighborColorCount`,
  `sameColorUnhappyNeighbors`, `diffColorUnhappyNeighbors` — Section 2 neighborhood partitions
  $H_t(v), U_t(v), F_t(v), f_t(v), S_t(v), D_t(v)$.
- `frugalStepPMF`, `frugalKernel`, `frugalLaw`, `frugalTauVertex`, `frugalTau`,
  `frugalTauVertexReal`, `frugalTauReal` — one-step transition, Markov kernel, Ionescu–Tulcea
  path law, and 1-indexed convergence stopping times for the Frugal strategy.
- `greedyStepPMF`, `greedyKernel`, `greedyLaw`, `greedyTauVertex`, `greedyTau`,
  `greedyTauReal` — one-step transition, Markov kernel, path law from an arbitrary starting
  coloring, and 0-indexed convergence stopping times for the Greedy strategy.

## Main results

- `isNashEquilibrium_iff_proper` and `toProperColoring` — equivalence between Nash equilibria
  and `SimpleGraph.Coloring (Fin k)`.
- `two_le_card_freeColors` and `two_le_card_candidateColors_of_not_isHappy` — Remark 1 and
  Remark 2 cardinality lower bounds.
- `isHappy_of_frugal_step` and `isHappy_of_greedy_step` — permanence of happy players under
  both strategies.
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Combinatorics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ}

/-- A player `v` is happy under coloring `c` if no neighbor of `v` shares the same color. -/
def isHappy (c : V → Fin k) (v : V) : Prop :=
  ∀ u ∈ G.neighborFinset v, c u ≠ c v

instance instDecidableIsHappy (c : V → Fin k) (v : V) : Decidable (isHappy G c v) :=
  inferInstanceAs (Decidable (∀ u ∈ G.neighborFinset v, c u ≠ c v))

/-- Characterization of player happiness over `G.neighborFinset v`. -/
theorem isHappy_iff_neighborFinset (c : V → Fin k) (v : V) :
    isHappy G c v ↔ ∀ u ∈ G.neighborFinset v, c u ≠ c v := by
  rfl

/-- Characterization of player happiness in terms of graph adjacency. -/
theorem isHappy_iff_adj (c : V → Fin k) (v : V) :
    isHappy G c v ↔ ∀ u : V, G.Adj v u → c u ≠ c v := by
  simp only [isHappy, SimpleGraph.mem_neighborFinset]

/-- A player is unhappy iff some neighbor has the same color. -/
theorem not_isHappy_iff (c : V → Fin k) (v : V) :
    ¬ isHappy G c v ↔ ∃ u ∈ G.neighborFinset v, c u = c v := by
  simp [isHappy]

/-- The set $H_t$ of happy players under coloring `c`. -/
def happySet (c : V → Fin k) : Finset V :=
  Finset.univ.filter (isHappy G c)

/-- The set $U_t = V \setminus H_t$ of unhappy players under coloring `c`. -/
def unhappySet (c : V → Fin k) : Finset V :=
  Finset.univ.filter (fun v ↦ ¬ isHappy G c v)

/-- Membership in `happySet`. -/
@[simp]
theorem mem_happySet (c : V → Fin k) (v : V) :
    v ∈ happySet G c ↔ isHappy G c v := by
  simp [happySet]

/-- Membership in `unhappySet`. -/
@[simp]
theorem mem_unhappySet (c : V → Fin k) (v : V) :
    v ∈ unhappySet G c ↔ ¬ isHappy G c v := by
  simp [unhappySet]

/-- `unhappySet` is the complement of `happySet` in `V`. -/
theorem unhappySet_eq_sdiff [DecidableEq V] (c : V → Fin k) :
    unhappySet G c = Finset.univ \ happySet G c := by
  ext v
  simp [unhappySet, happySet]

/-- Payoff of player `v` in the network coloring game: `1` if happy, `0` if unhappy. -/
def payoff (c : V → Fin k) (v : V) : ℕ :=
  if isHappy G c v then 1 else 0

/-- A coloring is a Nash equilibrium of the network coloring game iff every player is happy. -/
def isNashEquilibrium (c : V → Fin k) : Prop :=
  ∀ v : V, isHappy G c v

instance instDecidableIsNashEquilibrium (c : V → Fin k) : Decidable (isNashEquilibrium G c) :=
  inferInstanceAs (Decidable (∀ v : V, isHappy G c v))

/-- A coloring is a Nash equilibrium iff every player receives payoff `1`. -/
theorem isNashEquilibrium_iff_payoff (c : V → Fin k) :
    isNashEquilibrium G c ↔ ∀ v : V, payoff G c v = 1 := by
  constructor
  · intro h v
    simp [payoff, h v]
  · intro h v
    have hv := h v
    by_cases hh : isHappy G c v
    · exact hh
    · simp [payoff, hh] at hv

/-- A coloring is a Nash equilibrium iff it is a proper `k`-coloring of `G`. -/
theorem isNashEquilibrium_iff_proper (c : V → Fin k) :
    isNashEquilibrium G c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  constructor
  · intro h u v huv
    exact ((isHappy_iff_adj G c u).mp (h u) v huv).symm
  · intro h v
    rw [isHappy_iff_adj]
    intro u hvu
    exact h hvu.symm

/-- Construct a `SimpleGraph.Coloring (Fin k)` from a Nash equilibrium. -/
def toProperColoring (c : V → Fin k) (h : isNashEquilibrium G c) : G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk c fun huv ↦ (isNashEquilibrium_iff_proper G c).mp h huv

/-- Every `SimpleGraph.Coloring (Fin k)` is a Nash equilibrium. -/
theorem isNashEquilibrium_of_coloring (C : G.Coloring (Fin k)) :
    isNashEquilibrium G C :=
  (isNashEquilibrium_iff_proper G C).mpr fun _ _ huv ↦ C.valid huv

/-- The set $\mathcal{C}_t(v) = \{c(u) : u \in \mathcal{N}(v)\}$ of colors chosen by neighbors
of `v`. -/
def neighborColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  (G.neighborFinset v).image c

/-- Image representation of `neighborColors`. -/
theorem neighborColors_eq_image (c : V → Fin k) (v : V) :
    neighborColors G c v = (G.neighborFinset v).image c := by
  rfl

/-- Membership characterization for `neighborColors`. -/
theorem mem_neighborColors (c : V → Fin k) (v : V) (i : Fin k) :
    i ∈ neighborColors G c v ↔ ∃ u ∈ G.neighborFinset v, c u = i := by
  simp [neighborColors]

/-- A player is happy iff her own color is not in `neighborColors`. -/
theorem isHappy_iff_not_mem_neighborColors (c : V → Fin k) (v : V) :
    isHappy G c v ↔ c v ∉ neighborColors G c v := by
  rw [mem_neighborColors, isHappy]
  simp

/-- The cardinality of `neighborColors` is at most the degree of `v`. -/
theorem card_neighborColors_le_degree (c : V → Fin k) (v : V) :
    (neighborColors G c v).card ≤ G.degree v := by
  simpa [neighborColors, SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_image_le (f := c) (s := G.neighborFinset v)

/-- The cardinality of `neighborColors` is at most `G.maxDegree`. -/
theorem card_neighborColors_le_maxDegree (c : V → Fin k) (v : V) :
    (neighborColors G c v).card ≤ G.maxDegree :=
  (card_neighborColors_le_degree G c v).trans (G.degree_le_maxDegree v)

/-- The set $[k] \setminus \mathcal{C}_t(v)$ of colors not chosen by any neighbor of `v`. -/
def freeColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  Finset.univ \ neighborColors G c v

/-- Membership in `freeColors`. -/
@[simp]
theorem mem_freeColors (c : V → Fin k) (v : V) (i : Fin k) :
    i ∈ freeColors G c v ↔ i ∉ neighborColors G c v := by
  simp [freeColors]

/-- Cardinality formula for `freeColors`. -/
theorem card_freeColors (c : V → Fin k) (v : V) :
    (freeColors G c v).card = k - (neighborColors G c v).card := by
  rw [freeColors, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Under $k \ge \Delta + 1$, every vertex has at least one free color. -/
theorem one_le_card_freeColors (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    1 ≤ (freeColors G c v).card := by
  rw [card_freeColors]
  have hdeg := card_neighborColors_le_maxDegree G c v
  omega

/-- Under $k \ge \Delta + 1$, `freeColors` is nonempty. -/
theorem freeColors_nonempty (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    (freeColors G c v).Nonempty :=
  Finset.card_pos.mp (one_le_card_freeColors G hk c v)

/-- Remark 1 bound: under $k \ge \Delta + 2$, every vertex has at least two free colors. -/
theorem two_le_card_freeColors (hk : G.maxDegree + 2 ≤ k) (c : V → Fin k) (v : V) :
    2 ≤ (freeColors G c v).card := by
  rw [card_freeColors]
  have hdeg := card_neighborColors_le_maxDegree G c v
  omega

/-- The candidate color set $\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))$ from Section 1.3
and Section 2 of the paper. -/
def candidateColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  insert (c v) (freeColors G c v)

/-- Membership in `candidateColors`. -/
theorem mem_candidateColors (c : V → Fin k) (v : V) (i : Fin k) :
    i ∈ candidateColors G c v ↔ i = c v ∨ i ∉ neighborColors G c v := by
  simp [candidateColors]

/-- `c v` always belongs to `candidateColors G c v`. -/
@[simp]
theorem self_mem_candidateColors (c : V → Fin k) (v : V) :
    c v ∈ candidateColors G c v :=
  Finset.mem_insert_self _ _

/-- `freeColors` is a subset of `candidateColors`. -/
theorem freeColors_subset_candidateColors (c : V → Fin k) (v : V) :
    freeColors G c v ⊆ candidateColors G c v :=
  Finset.subset_insert _ _

/-- `candidateColors` is always nonempty. -/
theorem candidateColors_nonempty (c : V → Fin k) (v : V) :
    (candidateColors G c v).Nonempty :=
  ⟨c v, self_mem_candidateColors G c v⟩

/-- For an unhappy vertex `v`, `c v ∉ freeColors`, so `|candidateColors| = 1 + |freeColors|`. -/
theorem card_candidateColors_of_not_isHappy (c : V → Fin k) {v : V} (hv : ¬ isHappy G c v) :
    (candidateColors G c v).card = (freeColors G c v).card + 1 := by
  have hmem : c v ∉ freeColors G c v := by
    rw [mem_freeColors, not_not]
    exact not_not.mp ((not_iff_not.mpr (isHappy_iff_not_mem_neighborColors G c v)).mp hv)
  rw [candidateColors, Finset.card_insert_of_notMem hmem]

/-- For an unhappy vertex `v`, `|candidateColors| = k - |neighborColors \ {c v}|`. -/
theorem card_candidateColors_eq_sub_erase (c : V → Fin k) {v : V} (hv : ¬ isHappy G c v) :
    (candidateColors G c v).card = k - ((neighborColors G c v).erase (c v)).card := by
  have hmem : c v ∈ neighborColors G c v :=
    not_not.mp ((not_iff_not.mpr (isHappy_iff_not_mem_neighborColors G c v)).mp hv)
  have hle : (neighborColors G c v).card ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (neighborColors G c v)
  have hpos : 1 ≤ (neighborColors G c v).card := Finset.one_le_card.mpr ⟨c v, hmem⟩
  rw [card_candidateColors_of_not_isHappy G c hv, card_freeColors, Finset.card_erase_of_mem hmem]
  omega

/-- Remark 2 bound: under $k \ge \Delta + 1$, every unhappy vertex has at least two candidate
colors. -/
theorem two_le_card_candidateColors_of_not_isHappy (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    {v : V} (hv : ¬ isHappy G c v) :
    2 ≤ (candidateColors G c v).card := by
  rw [card_candidateColors_of_not_isHappy G c hv]
  have hfree := one_le_card_freeColors G hk c v
  omega

/-- The set $\mathcal{A}_t(v)$ of available colors under the Frugal strategy:
$\{c_t(v)\}$ if $v \in H_t$, and $\{c_t(v)\} \cup ([k] \setminus \mathcal{C}_t(v))$ if
$v \in U_t$ (Section 2, lines 309 and 315). -/
def frugalAvailColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  if isHappy G c v then {c v} else candidateColors G c v

/-- On a happy vertex, `frugalAvailColors` is `{c v}`. -/
theorem frugalAvailColors_of_isHappy (c : V → Fin k) {v : V} (hv : isHappy G c v) :
    frugalAvailColors G c v = {c v} :=
  ite_eq_left hv

/-- On an unhappy vertex, `frugalAvailColors` equals `candidateColors`. -/
theorem frugalAvailColors_of_not_isHappy (c : V → Fin k) {v : V} (hv : ¬ isHappy G c v) :
    frugalAvailColors G c v = candidateColors G c v :=
  ite_eq_right hv

/-- `c v` always belongs to `frugalAvailColors G c v`. -/
@[simp]
theorem self_mem_frugalAvailColors (c : V → Fin k) (v : V) :
    c v ∈ frugalAvailColors G c v := by
  unfold frugalAvailColors
  split_ifs
  · exact Finset.mem_singleton_self _
  · exact self_mem_candidateColors G c v

/-- `frugalAvailColors` is always nonempty. -/
theorem frugalAvailColors_nonempty (c : V → Fin k) (v : V) :
    (frugalAvailColors G c v).Nonempty :=
  ⟨c v, self_mem_frugalAvailColors G c v⟩

/-- For an unhappy vertex under $k \ge \Delta + 1$, `|frugalAvailColors| ≥ 2`. -/
theorem two_le_card_frugalAvailColors (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    {v : V} (hv : ¬ isHappy G c v) :
    2 ≤ (frugalAvailColors G c v).card := by
  rw [frugalAvailColors_of_not_isHappy G c hv]
  exact two_le_card_candidateColors_of_not_isHappy G hk c hv

/-- The set of colors from which player `v` samples under the Greedy strategy:
$\{c_t(v)\}$ if $v \in H_t$, and $[k] \setminus \mathcal{C}_t(v)$ if $v \in U_t$. -/
def greedyAvailColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  if isHappy G c v then {c v} else freeColors G c v

/-- On a happy vertex, `greedyAvailColors` is `{c v}`. -/
theorem greedyAvailColors_of_isHappy (c : V → Fin k) {v : V} (hv : isHappy G c v) :
    greedyAvailColors G c v = {c v} :=
  ite_eq_left hv

/-- On an unhappy vertex, `greedyAvailColors` equals `freeColors`. -/
theorem greedyAvailColors_of_not_isHappy (c : V → Fin k) {v : V} (hv : ¬ isHappy G c v) :
    greedyAvailColors G c v = freeColors G c v :=
  ite_eq_right hv

/-- Under $k \ge \Delta + 1$, `greedyAvailColors` is always nonempty. -/
theorem greedyAvailColors_nonempty (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    (greedyAvailColors G c v).Nonempty := by
  unfold greedyAvailColors
  split_ifs
  · exact Finset.singleton_nonempty _
  · exact freeColors_nonempty G hk c v

/-- The set $H_t(v)$ of happy neighbors of `v`. -/
def happyNeighbors (c : V → Fin k) (v : V) : Finset V :=
  (G.neighborFinset v).filter (isHappy G c)

/-- The set $U_t(v) = \mathcal{N}(v) \setminus H_t(v)$ of unhappy neighbors of `v`. -/
def unhappyNeighbors (c : V → Fin k) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u ↦ ¬ isHappy G c u)

/-- Membership in `happyNeighbors`. -/
theorem mem_happyNeighbors (c : V → Fin k) (v u : V) :
    u ∈ happyNeighbors G c v ↔ u ∈ G.neighborFinset v ∧ isHappy G c u := by
  simp [happyNeighbors]

/-- Membership in `unhappyNeighbors`. -/
theorem mem_unhappyNeighbors (c : V → Fin k) (v u : V) :
    u ∈ unhappyNeighbors G c v ↔ u ∈ G.neighborFinset v ∧ ¬ isHappy G c u := by
  simp [unhappyNeighbors]

/-- `happyNeighbors` and `unhappyNeighbors` partition `G.neighborFinset v`. -/
theorem card_happyNeighbors_add_card_unhappyNeighbors (c : V → Fin k) (v : V) :
    (happyNeighbors G c v).card + (unhappyNeighbors G c v).card = G.degree v := by
  rw [happyNeighbors, unhappyNeighbors, Finset.card_filter_add_card_filter_not,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The set $F_t(v) = \{c(u) : u \in H_t(v)\}$ of colors chosen by happy neighbors of `v`. -/
def happyNeighborColors (c : V → Fin k) (v : V) : Finset (Fin k) :=
  (happyNeighbors G c v).image c

/-- The count $f_t(v) = |F_t(v)|$. -/
def happyNeighborColorCount (c : V → Fin k) (v : V) : ℕ :=
  (happyNeighborColors G c v).card

/-- Cardinality formula for `happyNeighborColorCount`. -/
theorem happyNeighborColorCount_eq_card (c : V → Fin k) (v : V) :
    happyNeighborColorCount G c v = (happyNeighborColors G c v).card := by
  rfl

/-- Membership in `happyNeighborColors`. -/
theorem mem_happyNeighborColors (c : V → Fin k) (v : V) (i : Fin k) :
    i ∈ happyNeighborColors G c v ↔ ∃ u ∈ happyNeighbors G c v, c u = i := by
  simp [happyNeighborColors]

/-- `happyNeighborColors` is a subset of `neighborColors`. -/
theorem happyNeighborColors_subset_neighborColors (c : V → Fin k) (v : V) :
    happyNeighborColors G c v ⊆ neighborColors G c v :=
  Finset.image_subset_image (Finset.filter_subset _ _)

/-- `f_t(v) ≤ |H_t(v)|`. -/
theorem happyNeighborColorCount_le_card_happyNeighbors (c : V → Fin k) (v : V) :
    happyNeighborColorCount G c v ≤ (happyNeighbors G c v).card :=
  Finset.card_image_le

/-- `|U_t(v)| + f_t(v) ≤ G.maxDegree`. -/
theorem card_unhappyNeighbors_add_happyNeighborColorCount_le_maxDegree (c : V → Fin k) (v : V) :
    (unhappyNeighbors G c v).card + happyNeighborColorCount G c v ≤ G.maxDegree := by
  have h1 := happyNeighborColorCount_le_card_happyNeighbors G c v
  have h2 := card_happyNeighbors_add_card_unhappyNeighbors G c v
  have h3 := G.degree_le_maxDegree v
  omega

/-- The set $S_t(v) = \{u \in U_t(v) : c(u) = c(v)\}$ of same-color unhappy neighbors. -/
def sameColorUnhappyNeighbors (c : V → Fin k) (v : V) : Finset V :=
  (unhappyNeighbors G c v).filter (fun u ↦ c u = c v)

/-- The set $D_t(v) = \{u \in U_t(v) : c(u) \neq c(v)\}$ of different-color unhappy neighbors. -/
def diffColorUnhappyNeighbors (c : V → Fin k) (v : V) : Finset V :=
  (unhappyNeighbors G c v).filter (fun u ↦ c u ≠ c v)

/-- Membership in `sameColorUnhappyNeighbors`. -/
theorem mem_sameColorUnhappyNeighbors (c : V → Fin k) (v u : V) :
    u ∈ sameColorUnhappyNeighbors G c v ↔ u ∈ unhappyNeighbors G c v ∧ c u = c v := by
  simp [sameColorUnhappyNeighbors]

/-- Membership in `diffColorUnhappyNeighbors`. -/
theorem mem_diffColorUnhappyNeighbors (c : V → Fin k) (v u : V) :
    u ∈ diffColorUnhappyNeighbors G c v ↔ u ∈ unhappyNeighbors G c v ∧ c u ≠ c v := by
  simp [diffColorUnhappyNeighbors]

/-- `S_t(v)` and `D_t(v)` partition `U_t(v)`. -/
theorem card_sameColor_add_card_diffColor (c : V → Fin k) (v : V) :
    (sameColorUnhappyNeighbors G c v).card + (diffColorUnhappyNeighbors G c v).card =
      (unhappyNeighbors G c v).card := by
  rw [sameColorUnhappyNeighbors, diffColorUnhappyNeighbors,
    Finset.card_filter_add_card_filter_not]

/-- `S_t(v)` and `D_t(v)` are disjoint. -/
theorem disjoint_sameColor_diffColor (c : V → Fin k) (v : V) :
    Disjoint (sameColorUnhappyNeighbors G c v) (diffColorUnhappyNeighbors G c v) := by
  rw [Finset.disjoint_left]
  intro u huS huD
  rw [mem_sameColorUnhappyNeighbors] at huS
  rw [mem_diffColorUnhappyNeighbors] at huD
  exact huD.2 huS.2

/-- Union of `S_t(v)` and `D_t(v)` is `U_t(v)`. -/
theorem sameColor_union_diffColor [DecidableEq V] (c : V → Fin k) (v : V) :
    sameColorUnhappyNeighbors G c v ∪ diffColorUnhappyNeighbors G c v =
      unhappyNeighbors G c v := by
  ext u
  simp only [Finset.mem_union, mem_sameColorUnhappyNeighbors, mem_diffColorUnhappyNeighbors]
  tauto

/-- No color in `frugalAvailColors G c v` belongs to `happyNeighborColors G c v`. -/
theorem not_mem_happyNeighborColors_of_mem_frugalAvailColors (c : V → Fin k) (v : V) {i : Fin k}
    (hi : i ∈ frugalAvailColors G c v) : i ∉ happyNeighborColors G c v := by
  intro hF
  rw [mem_happyNeighborColors] at hF
  rcases hF with ⟨u, hu, rfl⟩
  rw [mem_happyNeighbors] at hu
  have huv : v ∈ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.1.symm
  have hne : c v ≠ c u := hu.2 v huv
  unfold frugalAvailColors at hi
  split_ifs at hi with hv
  · rw [Finset.mem_singleton] at hi
    exact hne hi.symm
  · rw [mem_candidateColors] at hi
    rcases hi with hEq | hnotmem
    · exact hne hEq.symm
    · exact hnotmem ((mem_neighborColors G c v (c u)).mpr ⟨u, hu.1, rfl⟩)

/-- For every `u ∈ S_t(v)`, `c v ∈ frugalAvailColors G c u`. -/
theorem self_color_mem_frugalAvailColors_of_mem_sameColor (c : V → Fin k) {v u : V}
    (hu : u ∈ sameColorUnhappyNeighbors G c v) :
    c v ∈ frugalAvailColors G c u := by
  rw [mem_sameColorUnhappyNeighbors] at hu
  rw [← hu.2]
  exact self_mem_frugalAvailColors G c u

/-- For every `u ∈ D_t(v)`, `c v ∉ frugalAvailColors G c u`. -/
theorem self_color_not_mem_frugalAvailColors_of_mem_diffColor (c : V → Fin k) {v u : V}
    (hu : u ∈ diffColorUnhappyNeighbors G c v) :
    c v ∉ frugalAvailColors G c u := by
  rw [mem_diffColorUnhappyNeighbors, mem_unhappyNeighbors] at hu
  rw [frugalAvailColors_of_not_isHappy G c hu.1.2, mem_candidateColors]
  rintro (hEq | hnotmem)
  · exact hu.2 hEq.symm
  · apply hnotmem
    rw [mem_neighborColors]
    refine ⟨v, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.1.1.symm

/-- For every `u ∈ D_t(v)`, `c u ∉ frugalAvailColors G c v`. -/
theorem neighbor_color_not_mem_frugalAvailColors_of_mem_diffColor (c : V → Fin k) {v u : V}
    (hu : u ∈ diffColorUnhappyNeighbors G c v) :
    c u ∉ frugalAvailColors G c v := by
  rw [mem_diffColorUnhappyNeighbors, mem_unhappyNeighbors] at hu
  unfold frugalAvailColors
  split_ifs with hv
  · rw [Finset.mem_singleton]
    exact hu.2
  · rw [mem_candidateColors]
    rintro (hEq | hnotmem)
    · exact hu.2 hEq
    · exact hnotmem ((mem_neighborColors G c v (c u)).mpr ⟨u, hu.1.1, rfl⟩)

/-- Every happy player stays happy after any valid Frugal transition step. -/
theorem isHappy_of_frugal_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) {v : V} (hv : isHappy G c v) :
    isHappy G c' v ∧ c' v = c v := by
  have hcv : c' v = c v := by
    have hv' := hstep v
    rw [frugalAvailColors_of_isHappy G c hv, Finset.mem_singleton] at hv'
    exact hv'
  refine ⟨?_, hcv⟩
  intro u hu
  rw [hcv]
  have hu' := hstep u
  by_cases hhu : isHappy G c u
  · rw [frugalAvailColors_of_isHappy G c hhu, Finset.mem_singleton] at hu'
    rw [hu']
    exact hv u hu
  · rw [frugalAvailColors_of_not_isHappy G c hhu, mem_candidateColors] at hu'
    rcases hu' with hEq | hnotmem
    · rw [hEq]
      exact hv u hu
    · intro hcontra
      apply hnotmem
      rw [mem_neighborColors]
      refine ⟨v, ?_, hcontra.symm⟩
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact hu.symm

/-- Every happy player stays happy after any valid Greedy transition step. -/
theorem isHappy_of_greedy_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ greedyAvailColors G c u) {v : V} (hv : isHappy G c v) :
    isHappy G c' v ∧ c' v = c v := by
  have hcv : c' v = c v := by
    have hv' := hstep v
    rw [greedyAvailColors_of_isHappy G c hv, Finset.mem_singleton] at hv'
    exact hv'
  refine ⟨?_, hcv⟩
  intro u hu
  rw [hcv]
  have hu' := hstep u
  by_cases hhu : isHappy G c u
  · rw [greedyAvailColors_of_isHappy G c hhu, Finset.mem_singleton] at hu'
    rw [hu']
    exact hv u hu
  · rw [greedyAvailColors_of_not_isHappy G c hhu, mem_freeColors] at hu'
    intro hcontra
    apply hu'
    rw [mem_neighborColors]
    refine ⟨v, ?_, hcontra.symm⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.symm

/-- Monotonicity of `happyNeighbors` under any valid Frugal transition step. -/
theorem happyNeighbors_subset_of_frugal_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    happyNeighbors G c v ⊆ happyNeighbors G c' v := by
  intro u hu
  rw [mem_happyNeighbors] at hu ⊢
  exact ⟨hu.1, (isHappy_of_frugal_step G c c' hstep hu.2).1⟩

/-- Monotonicity of `happyNeighborColors` under any valid Frugal transition step. -/
theorem happyNeighborColors_subset_of_frugal_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    happyNeighborColors G c v ⊆ happyNeighborColors G c' v := by
  intro i hi
  rw [mem_happyNeighborColors] at hi ⊢
  rcases hi with ⟨u, hu, rfl⟩
  have hmem := happyNeighbors_subset_of_frugal_step G c c' hstep v hu
  have hEq := (isHappy_of_frugal_step G c c' hstep ((mem_happyNeighbors G c v u).mp hu).2).2
  exact ⟨u, hmem, hEq⟩

/-- Monotonicity of `happyNeighborColorCount` under any valid Frugal transition step. -/
theorem happyNeighborColorCount_le_of_frugal_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    happyNeighborColorCount G c v ≤ happyNeighborColorCount G c' v :=
  Finset.card_le_card (happyNeighborColors_subset_of_frugal_step G c c' hstep v)

/-- After one valid Frugal step, every candidate color of `v` avoids `happyNeighborColors G c v`. -/
theorem candidateColors_subset_sdiff_happyNeighborColors_of_frugal_step (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    candidateColors G c' v ⊆ Finset.univ \ happyNeighborColors G c v := by
  intro i hi
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [mem_candidateColors] at hi
  rcases hi with rfl | hnotmem
  · exact not_mem_happyNeighborColors_of_mem_frugalAvailColors G c v (hstep v)
  · intro hF
    have hF' := happyNeighborColors_subset_of_frugal_step G c c' hstep v hF
    exact hnotmem (happyNeighborColors_subset_neighborColors G c' v hF')

/-- Upper bound `|candidateColors G c' v| ≤ k - f_t(v)` after one valid Frugal step. -/
theorem card_candidateColors_le_sub_happyNeighborColorCount (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    (candidateColors G c' v).card ≤ k - happyNeighborColorCount G c v := by
  calc
    (candidateColors G c' v).card ≤ (Finset.univ \ happyNeighborColors G c v).card :=
      Finset.card_le_card
        (candidateColors_subset_sdiff_happyNeighborColors_of_frugal_step G c c' hstep v)
    _ = k - happyNeighborColorCount G c v := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        happyNeighborColorCount]

/-- Upper bound `|freeColors G c' v| ≤ k - f_t(v)` after one valid Frugal step. -/
theorem card_freeColors_le_sub_happyNeighborColorCount (c c' : V → Fin k)
    (hstep : ∀ u : V, c' u ∈ frugalAvailColors G c u) (v : V) :
    (freeColors G c' v).card ≤ k - happyNeighborColorCount G c v :=
  (Finset.card_le_card (freeColors_subset_candidateColors G c' v)).trans
    (card_candidateColors_le_sub_happyNeighborColorCount G c c' hstep v)

/-- Key Section 2 lower bound (line 463): for unhappy `v`,
`|D(v)| + |H(v)| + |A(v)| ≥ k`, equivalently `|D(v)| ≥ k - |H(v)| - |A(v)|`. -/
theorem card_le_card_diffColor_add_happyNeighbors_add_frugalAvailColors (c : V → Fin k) {v : V}
    (hv : ¬ isHappy G c v) :
    k ≤ (diffColorUnhappyNeighbors G c v).card + (happyNeighbors G c v).card +
      (frugalAvailColors G c v).card := by
  have hsub : (neighborColors G c v).erase (c v) ⊆
      happyNeighborColors G c v ∪ (diffColorUnhappyNeighbors G c v).image c := by
    intro i hi
    rw [Finset.mem_erase, mem_neighborColors] at hi
    rcases hi with ⟨hne, u, hu, rfl⟩
    rw [Finset.mem_union]
    by_cases hhu : isHappy G c u
    · exact Or.inl ((mem_happyNeighborColors G c v (c u)).mpr
        ⟨u, (mem_happyNeighbors G c v u).mpr ⟨hu, hhu⟩, rfl⟩)
    · refine Or.inr (Finset.mem_image.mpr ⟨u, ?_, rfl⟩)
      rw [mem_diffColorUnhappyNeighbors, mem_unhappyNeighbors]
      exact ⟨⟨hu, hhu⟩, hne⟩
  have hcard : ((neighborColors G c v).erase (c v)).card ≤
      (happyNeighbors G c v).card + (diffColorUnhappyNeighbors G c v).card := by
    calc
      ((neighborColors G c v).erase (c v)).card
        ≤ (happyNeighborColors G c v ∪ (diffColorUnhappyNeighbors G c v).image c).card :=
          Finset.card_le_card hsub
      _ ≤ (happyNeighborColors G c v).card + ((diffColorUnhappyNeighbors G c v).image c).card :=
          Finset.card_union_le _ _
      _ ≤ (happyNeighbors G c v).card + (diffColorUnhappyNeighbors G c v).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
  rw [frugalAvailColors_of_not_isHappy G c hv, card_candidateColors_eq_sub_erase G c hv]
  omega

/-- Key Section 2 upper bound (line 468): for unhappy `v` under `k ≥ Δ + 1`,
`|S(v)| ≤ |A(v)|`. -/
theorem card_sameColor_le_card_frugalAvailColors (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    {v : V} (hv : ¬ isHappy G c v) :
    (sameColorUnhappyNeighbors G c v).card ≤ (frugalAvailColors G c v).card := by
  have h1 := card_le_card_diffColor_add_happyNeighbors_add_frugalAvailColors G c hv
  have h2 := card_sameColor_add_card_diffColor G c v
  have h3 := card_happyNeighbors_add_card_unhappyNeighbors G c v
  have h4 := G.degree_le_maxDegree v
  omega

/-- Key Section 2 upper bound (line 470): under `k ≥ Δ + 1`,
`|D(v)| ≤ k - |H(v)|`. -/
theorem card_diffColor_le_sub_card_happyNeighbors (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    (v : V) :
    (diffColorUnhappyNeighbors G c v).card ≤ k - (happyNeighbors G c v).card := by
  have h2 := card_sameColor_add_card_diffColor G c v
  have h3 := card_happyNeighbors_add_card_unhappyNeighbors G c v
  have h4 := G.degree_le_maxDegree v
  omega

end Combinatorics

section MarkovChains

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (k : ℕ)

/-- Single-player next-round color PMF under the Frugal strategy. -/
noncomputable def frugalPlayerPMF (c : V → Fin k) (v : V) : PMF (Fin k) :=
  Cslib.Probability.PMF.uniformOfFinset (frugalAvailColors G c v)
    (frugalAvailColors_nonempty G c v)

/-- Joint one-round transition PMF under the Frugal strategy: all players update simultaneously
and independently. -/
noncomputable def frugalStepPMF (c : V → Fin k) : PMF (V → Fin k) :=
  Cslib.Probability.PMF.pi (frugalPlayerPMF G k c)

/-- `frugalPlayerPMF` is uniform over `frugalAvailColors`. -/
theorem frugalPlayerPMF_eq_uniformOfFinset (c : V → Fin k) (v : V) :
    frugalPlayerPMF G k c v =
      Cslib.Probability.PMF.uniformOfFinset (frugalAvailColors G c v)
        (frugalAvailColors_nonempty G c v) := by
  rfl

/-- `frugalStepPMF` is the independent product of `frugalPlayerPMF`. -/
theorem frugalStepPMF_eq_pi (c : V → Fin k) :
    frugalStepPMF G k c = Cslib.Probability.PMF.pi (frugalPlayerPMF G k c) := by
  rfl

/-- Explicit formula for `frugalPlayerPMF`. -/
theorem frugalPlayerPMF_apply (c : V → Fin k) (v : V) (i : Fin k) :
    frugalPlayerPMF G k c v i =
      if i ∈ frugalAvailColors G c v then ((frugalAvailColors G c v).card : ℝ≥0∞)⁻¹ else 0 := by
  unfold frugalPlayerPMF
  convert Cslib.Probability.PMF.uniformOfFinset_apply (frugalAvailColors G c v)
    (frugalAvailColors_nonempty G c v) i

/-- Explicit product formula for `frugalStepPMF`. -/
theorem frugalStepPMF_apply (c c' : V → Fin k) :
    frugalStepPMF G k c c' = ∏ v : V, frugalPlayerPMF G k c v (c' v) :=
  Cslib.Probability.PMF.pi_apply _ c'

/-- Support characterization for `frugalStepPMF`. -/
theorem mem_support_frugalStepPMF_iff (c c' : V → Fin k) :
    c' ∈ (frugalStepPMF G k c).support ↔ ∀ v : V, c' v ∈ frugalAvailColors G c v := by
  rw [frugalStepPMF, Cslib.Probability.PMF.mem_support_pi_iff]
  refine forall_congr' fun v ↦ ?_
  exact Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _

/-- Markov transition kernel of the Frugal strategy on colorings `V → Fin k`. -/
noncomputable def frugalKernel : Kernel (V → Fin k) (V → Fin k) :=
  Kernel.ofPMF (frugalStepPMF G k)

instance instIsMarkovKernelFrugalKernel : IsMarkovKernel (frugalKernel G k) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (frugalStepPMF G k)))

/-- Initial round-1 distribution of the Frugal strategy: every player independently chooses a
color uniformly at random from `Fin k`. -/
noncomputable def frugalInitPMF (hk : 0 < k) : PMF (V → Fin k) :=
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  Cslib.Probability.PMF.pi (fun _ : V ↦ Cslib.Probability.PMF.uniformOfFintype (Fin k))

/-- `frugalInitPMF` equals the uniform distribution over all colorings `V → Fin k`. -/
theorem frugalInitPMF_eq_uniformOfFintype [DecidableEq V] (hk : 0 < k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    frugalInitPMF (V := V) k hk = Cslib.Probability.PMF.uniformOfFintype (V → Fin k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Cslib.Probability.PMF.pi_uniformOfFintype (ι := V) (α := fun _ ↦ Fin k)

/-- The Ionescu–Tulcea path law of the Frugal strategy on `ℕ → (V → Fin k)`.
Here `ω 0` is the coloring after round `1` (the initial independent uniform coloring) and
`ω m` is the coloring after round `m + 1`. -/
noncomputable def frugalLaw (hk : 0 < k) : Measure (ℕ → (V → Fin k)) :=
  TauCeti.Probability.markovChainLaw (frugalInitPMF (V := V) k hk).toMeasure (frugalKernel G k)

instance instIsProbabilityMeasureFrugalLaw (hk : 0 < k) :
    IsProbabilityMeasure (frugalLaw G k hk) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))

/-- `frugalKernel` is induced by `frugalStepPMF`. -/
theorem frugalKernel_eq_ofPMF : frugalKernel G k = Kernel.ofPMF (frugalStepPMF G k) := by
  rfl

/-- `frugalLaw` is the homogeneous Markov chain law of `frugalInitPMF` and `frugalKernel`. -/
theorem frugalLaw_eq_markovChainLaw (hk : 0 < k) :
    frugalLaw G k hk =
      TauCeti.Probability.markovChainLaw (frugalInitPMF (V := V) k hk).toMeasure
        (frugalKernel G k) := by
  rfl

/-- `frugalInitPMF` is the independent product of uniform colorings on `Fin k`. -/
theorem frugalInitPMF_eq_pi (hk : 0 < k) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    frugalInitPMF (V := V) k hk =
      Cslib.Probability.PMF.pi (fun _ : V ↦ Cslib.Probability.PMF.uniformOfFintype (Fin k)) := by
  rfl

/-- Single-player next-round color PMF under the Greedy strategy (defined for all
`k ≥ G.maxDegree + 1`). -/
noncomputable def greedyPlayerPMF (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    PMF (Fin k) :=
  Cslib.Probability.PMF.uniformOfFinset (greedyAvailColors G c v)
    (greedyAvailColors_nonempty G hk c v)

/-- Joint one-round transition PMF under the Greedy strategy. -/
noncomputable def greedyStepPMF (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) : PMF (V → Fin k) :=
  Cslib.Probability.PMF.pi (greedyPlayerPMF G k hk c)

/-- `greedyPlayerPMF` is uniform over `greedyAvailColors`. -/
theorem greedyPlayerPMF_eq_uniformOfFinset (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    greedyPlayerPMF G k hk c v =
      Cslib.Probability.PMF.uniformOfFinset (greedyAvailColors G c v)
        (greedyAvailColors_nonempty G hk c v) := by
  rfl

/-- `greedyStepPMF` is the independent product of `greedyPlayerPMF`. -/
theorem greedyStepPMF_eq_pi (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) :
    greedyStepPMF G k hk c = Cslib.Probability.PMF.pi (greedyPlayerPMF G k hk c) := by
  rfl

/-- Explicit formula for `greedyPlayerPMF`. -/
theorem greedyPlayerPMF_apply (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) (i : Fin k) :
    greedyPlayerPMF G k hk c v i =
      if i ∈ greedyAvailColors G c v then ((greedyAvailColors G c v).card : ℝ≥0∞)⁻¹ else 0 := by
  unfold greedyPlayerPMF
  convert Cslib.Probability.PMF.uniformOfFinset_apply (greedyAvailColors G c v)
    (greedyAvailColors_nonempty G hk c v) i

/-- Explicit product formula for `greedyStepPMF`. -/
theorem greedyStepPMF_apply (hk : G.maxDegree + 1 ≤ k) (c c' : V → Fin k) :
    greedyStepPMF G k hk c c' = ∏ v : V, greedyPlayerPMF G k hk c v (c' v) :=
  Cslib.Probability.PMF.pi_apply _ c'

/-- Support characterization for `greedyStepPMF`. -/
theorem mem_support_greedyStepPMF_iff (hk : G.maxDegree + 1 ≤ k) (c c' : V → Fin k) :
    c' ∈ (greedyStepPMF G k hk c).support ↔ ∀ v : V, c' v ∈ greedyAvailColors G c v := by
  rw [greedyStepPMF, Cslib.Probability.PMF.mem_support_pi_iff]
  refine forall_congr' fun v ↦ ?_
  exact Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _

/-- Markov transition kernel of the Greedy strategy on colorings `V → Fin k`. -/
noncomputable def greedyKernel (hk : G.maxDegree + 1 ≤ k) : Kernel (V → Fin k) (V → Fin k) :=
  Kernel.ofPMF (greedyStepPMF G k hk)

instance instIsMarkovKernelGreedyKernel (hk : G.maxDegree + 1 ≤ k) :
    IsMarkovKernel (greedyKernel G k hk) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (greedyStepPMF G k hk)))

/-- The Ionescu–Tulcea path law of the Greedy strategy starting from an arbitrary deterministic
initial assignment `c₀ : V → Fin k`. Here `ω 0 = c₀` and `ω t` is the coloring after `t`
Greedy rounds. -/
noncomputable def greedyLaw (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k) :
    Measure (ℕ → (V → Fin k)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac c₀) (greedyKernel G k hk)

instance instIsProbabilityMeasureGreedyLaw (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k) :
    IsProbabilityMeasure (greedyLaw G k hk c₀) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))

/-- `greedyKernel` is induced by `greedyStepPMF`. -/
theorem greedyKernel_eq_ofPMF (hk : G.maxDegree + 1 ≤ k) :
    greedyKernel G k hk = Kernel.ofPMF (greedyStepPMF G k hk) := by
  rfl

/-- `greedyLaw` is the homogeneous Markov chain law from `Measure.dirac c₀` with `greedyKernel`. -/
theorem greedyLaw_eq_markovChainLaw (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k) :
    greedyLaw G k hk c₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac c₀) (greedyKernel G k hk) := by
  rfl

/-- 1-indexed first round $\tau_v \in \mathbb{N}_\infty$ after which player `v` is happy along a
Frugal trajectory `ω` (where `ω m` is round `m + 1`). Equals `⊤` if `v` is never happy. -/
noncomputable def frugalTauVertex (v : V) (ω : ℕ → (V → Fin k)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : isHappy G (ω m) v), ((m + 1 : ℕ) : ℕ∞)

/-- 1-indexed first round $\tau = \max_v \tau_v \in \mathbb{N}_\infty$ after which all players
are happy along a Frugal trajectory `ω`. -/
noncomputable def frugalTau (ω : ℕ → (V → Fin k)) : ℕ∞ :=
  Finset.univ.sup (fun v ↦ frugalTauVertex G k v ω)

/-- Real-valued version of `frugalTauVertex` (coincides with `frugalTauVertex` a.s. once
finiteness is established). -/
noncomputable def frugalTauVertexReal (v : V) (ω : ℕ → (V → Fin k)) : ℝ :=
  ((frugalTauVertex G k v ω).toNat : ℝ)

/-- Real-valued version of `frugalTau` (coincides with `frugalTau` a.s. once finiteness is
established). -/
noncomputable def frugalTauReal (ω : ℕ → (V → Fin k)) : ℝ :=
  ((frugalTau G k ω).toNat : ℝ)

/-- 0-indexed first round $\tau_v \in \mathbb{N}_\infty$ at which player `v` is happy along a
Greedy trajectory `ω` starting from `ω 0 = c₀`. Equals `⊤` if `v` is never happy. -/
noncomputable def greedyTauVertex (v : V) (ω : ℕ → (V → Fin k)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : isHappy G (ω m) v), (m : ℕ∞)

/-- 0-indexed first round $\tau = \max_v \tau_v \in \mathbb{N}_\infty$ at which all players
are happy along a Greedy trajectory `ω`. -/
noncomputable def greedyTau (ω : ℕ → (V → Fin k)) : ℕ∞ :=
  Finset.univ.sup (fun v ↦ greedyTauVertex G k v ω)

/-- Real-valued version of `greedyTau`. -/
noncomputable def greedyTauReal (ω : ℕ → (V → Fin k)) : ℝ :=
  ((greedyTau G k ω).toNat : ℝ)

/-- `frugalTau` is the supremum of `frugalTauVertex` over all vertices. -/
theorem frugalTau_eq_sup (ω : ℕ → (V → Fin k)) :
    frugalTau G k ω = Finset.univ.sup (fun v ↦ frugalTauVertex G k v ω) := by
  rfl

/-- Cast formula for `frugalTauVertexReal`. -/
theorem frugalTauVertexReal_eq_toNat (v : V) (ω : ℕ → (V → Fin k)) :
    frugalTauVertexReal G k v ω = ((frugalTauVertex G k v ω).toNat : ℝ) := by
  rfl

/-- Cast formula for `frugalTauReal`. -/
theorem frugalTauReal_eq_toNat (ω : ℕ → (V → Fin k)) :
    frugalTauReal G k ω = ((frugalTau G k ω).toNat : ℝ) := by
  rfl

/-- `greedyTau` is the supremum of `greedyTauVertex` over all vertices. -/
theorem greedyTau_eq_sup (ω : ℕ → (V → Fin k)) :
    greedyTau G k ω = Finset.univ.sup (fun v ↦ greedyTauVertex G k v ω) := by
  rfl

/-- Cast formula for `greedyTauReal`. -/
theorem greedyTauReal_eq_toNat (ω : ℕ → (V → Fin k)) :
    greedyTauReal G k ω = ((greedyTau G k ω).toNat : ℝ) := by
  rfl

/-- `frugalTauVertex` is always at least `1`. -/
theorem one_le_frugalTauVertex (v : V) (ω : ℕ → (V → Fin k)) :
    (1 : ℕ∞) ≤ frugalTauVertex G k v ω := by
  refine le_iInf fun m ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast Nat.succ_pos m

/-- For `t : ℕ`, `t < frugalTauVertex G k v ω` iff `v` is unhappy at every step `m < t`. -/
theorem natCast_lt_frugalTauVertex_iff (v : V) (ω : ℕ → (V → Fin k)) (t : ℕ) :
    (t : ℕ∞) < frugalTauVertex G k v ω ↔ ∀ m < t, ¬ isHappy G (ω m) v := by
  constructor
  · intro h m hm hh
    have hle : frugalTauVertex G k v ω ≤ ((m + 1 : ℕ) : ℕ∞) :=
      iInf₂_le m hh
    have hlt : (t : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le h hle
    exact absurd (Nat.cast_lt.mp hlt) (by omega)
  · intro h
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ frugalTauVertex G k v ω := by
      refine le_iInf fun m ↦ le_iInf fun hh ↦ ?_
      have hmt : t ≤ m := not_lt.mp fun hlt ↦ h m hlt hh
      exact_mod_cast Nat.add_le_add_right hmt 1
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) hle

/-- For `t : ℕ`, `frugalTauVertex G k v ω ≤ t` iff `v` is happy at some step `m < t`. -/
theorem frugalTauVertex_le_natCast_iff (v : V) (ω : ℕ → (V → Fin k)) (t : ℕ) :
    frugalTauVertex G k v ω ≤ (t : ℕ∞) ↔ ∃ m < t, isHappy G (ω m) v := by
  rw [← not_lt, natCast_lt_frugalTauVertex_iff]
  push Not
  rfl

/-- `frugalTauVertex` is finite iff `v` is happy at some step `m`. -/
theorem frugalTauVertex_ne_top_iff (v : V) (ω : ℕ → (V → Fin k)) :
    frugalTauVertex G k v ω ≠ ⊤ ↔ ∃ m : ℕ, isHappy G (ω m) v := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
    have hle : frugalTauVertex G k v ω ≤ (n : ℕ∞) := hn.symm.le
    rcases (frugalTauVertex_le_natCast_iff G k v ω n).mp hle with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (iInf₂_le m hm)

/-- For `t : ℕ`, `t < greedyTauVertex G k v ω` iff `v` is unhappy at every step `m ≤ t`. -/
theorem natCast_lt_greedyTauVertex_iff (v : V) (ω : ℕ → (V → Fin k)) (t : ℕ) :
    (t : ℕ∞) < greedyTauVertex G k v ω ↔ ∀ m ≤ t, ¬ isHappy G (ω m) v := by
  constructor
  · intro h m hm hh
    have hle : greedyTauVertex G k v ω ≤ (m : ℕ∞) := iInf₂_le m hh
    have hlt : (t : ℕ∞) < (m : ℕ∞) := lt_of_lt_of_le h hle
    exact absurd (Nat.cast_lt.mp hlt) (by omega)
  · intro h
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ greedyTauVertex G k v ω := by
      refine le_iInf fun m ↦ le_iInf fun hh ↦ ?_
      have hmt : t + 1 ≤ m := Nat.succ_le_of_lt (not_le.mp fun hle' ↦ h m hle' hh)
      exact_mod_cast hmt
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) hle

/-- For `t : ℕ`, `greedyTauVertex G k v ω ≤ t` iff `v` is happy at some step `m ≤ t`. -/
theorem greedyTauVertex_le_natCast_iff (v : V) (ω : ℕ → (V → Fin k)) (t : ℕ) :
    greedyTauVertex G k v ω ≤ (t : ℕ∞) ↔ ∃ m ≤ t, isHappy G (ω m) v := by
  rw [← not_lt, natCast_lt_greedyTauVertex_iff]
  push Not
  rfl

/-- `greedyTauVertex` is `⊤` iff `v` is never happy along `ω`. -/
theorem greedyTauVertex_eq_top_iff (v : V) (ω : ℕ → (V → Fin k)) :
    greedyTauVertex G k v ω = ⊤ ↔ ∀ m : ℕ, ¬ isHappy G (ω m) v := by
  constructor
  · intro h m hh
    have hle : greedyTauVertex G k v ω ≤ (m : ℕ∞) := iInf₂_le m hh
    rw [h] at hle
    exact ENat.natCast_ne_top m (top_le_iff.mp hle)
  · intro h
    rw [eq_top_iff]
    refine le_iInf fun m ↦ le_iInf fun hh ↦ ?_
    exact absurd hh (h m)

private theorem measurable_enat_of_preimage_singleton {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℕ∞} (hf : ∀ a : ℕ∞, MeasurableSet (f ⁻¹' {a})) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ a ∈ s, f ⁻¹' {a} := by
    ext ω
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ hf a

private theorem measurable_sup_enat {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℕ∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun ω ↦ f ω ⊔ g ω := by
  refine measurable_enat_of_preimage_singleton fun a ↦ ?_
  have hs : (fun ω ↦ f ω ⊔ g ω) ⁻¹' {a} =
      ⋃ p : ℕ∞ × ℕ∞, ⋃ (_ : p.1 ⊔ p.2 = a), (f ⁻¹' {p.1} ∩ g ⁻¹' {p.2}) := by
    ext ω
    simp
  rw [hs]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
    (hf (MeasurableSet.singleton p.1)).inter (hg (MeasurableSet.singleton p.2))

private theorem measurable_finset_sup_enat {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℕ∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup (fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    have hsup : (fun ω ↦ (insert a t).sup (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ t.sup (fun i ↦ f i ω) := by
      ext ω
      simp [Finset.sup_insert]
    rw [hsup]
    exact measurable_sup_enat (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype V] in
/-- Any predicate evaluated at coordinate `m` of `ℕ → (V → Fin k)` defines a measurable set. -/
theorem measurableSet_eval_pred [Finite V] (m : ℕ) (P : (V → Fin k) → Prop) :
    MeasurableSet {ω : ℕ → (V → Fin k) | P (ω m)} := by
  have h : {ω : ℕ → (V → Fin k) | P (ω m)} = (fun ω ↦ ω m) ⁻¹' {c | P c} := by
    ext ω
    rfl
  rw [h]
  exact (measurable_pi_apply m) MeasurableSet.of_discrete

/-- Measurability of `frugalTauVertex`. -/
@[fun_prop]
theorem measurable_frugalTauVertex (v : V) : Measurable (frugalTauVertex G k v) := by
  refine measurable_enat_of_preimage_singleton fun a ↦ ?_
  induction a using ENat.recTopCoe with
  | top =>
    have hset : frugalTauVertex G k v ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω : ℕ → (V → Fin k) | ¬ isHappy G (ω m) v} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h m hm
        exact frugalTauVertex_ne_top_iff G k v ω |>.mpr ⟨m, hm⟩ h
      · intro h
        by_contra hne
        rcases (frugalTauVertex_ne_top_iff G k v ω).mp hne with ⟨m, hm⟩
        exact h m hm
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ measurableSet_eval_pred k m (fun c ↦ ¬ isHappy G c v)
  | coe n =>
    have hleM (r : ℕ) :
        MeasurableSet {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω ≤ (r : ℕ∞)} := by
      have : {ω : ℕ → (V → Fin k) | frugalTauVertex G k v ω ≤ (r : ℕ∞)} =
          ⋃ m ∈ Finset.range r, {ω | isHappy G (ω m) v} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
          frugalTauVertex_le_natCast_iff, exists_prop]
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        measurableSet_eval_pred k m (fun c ↦ isHappy G c v)
    have hset : frugalTauVertex G k v ⁻¹' {(n : ℕ∞)} =
        {ω | frugalTauVertex G k v ω ≤ (n : ℕ∞)} ∩
          {ω | ¬ frugalTauVertex G k v ω ≤ ((n - 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases n with
      | zero =>
        have h1 := one_le_frugalTauVertex G k v ω
        constructor
        · intro h; rw [h] at h1; exact absurd h1 (by decide)
        · rintro ⟨h, _⟩; exact absurd (h1.trans h) (by decide)
      | succ m =>
        simp only [Nat.add_sub_cancel]
        constructor
        · intro h; rw [h]; exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self m⟩
        · rintro ⟨h1, h2⟩
          have hlt : (m : ℕ∞) < frugalTauVertex G k v ω := not_le.mp h2
          rcases ENat.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1) with ⟨r, hr⟩
          rw [← hr] at h1 hlt ⊢
          have h1' : r ≤ m + 1 := Nat.cast_le.mp h1
          have hlt' : m < r := Nat.cast_lt.mp hlt
          exact_mod_cast (show r = m + 1 by omega)
    rw [hset]
    exact (hleM n).inter (hleM (n - 1)).compl

/-- Measurability of `frugalTau`. -/
@[fun_prop]
theorem measurable_frugalTau : Measurable (frugalTau G k) :=
  measurable_finset_sup_enat Finset.univ fun v _ ↦ measurable_frugalTauVertex G k v

/-- Measurability of `frugalTauVertexReal`. -/
@[fun_prop]
theorem measurable_frugalTauVertexReal (v : V) : Measurable (frugalTauVertexReal G k v) :=
  (measurable_from_top : Measurable fun x : ℕ∞ ↦ (x.toNat : ℝ)).comp
    (measurable_frugalTauVertex G k v)

/-- Measurability of `frugalTauReal`. -/
@[fun_prop]
theorem measurable_frugalTauReal : Measurable (frugalTauReal G k) :=
  (measurable_from_top : Measurable fun x : ℕ∞ ↦ (x.toNat : ℝ)).comp
    (measurable_frugalTau G k)

/-- Measurability of `greedyTauVertex`. -/
@[fun_prop]
theorem measurable_greedyTauVertex (v : V) : Measurable (greedyTauVertex G k v) := by
  refine measurable_enat_of_preimage_singleton fun a ↦ ?_
  induction a using ENat.recTopCoe with
  | top =>
    have hset : greedyTauVertex G k v ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω : ℕ → (V → Fin k) | ¬ isHappy G (ω m) v} := by
      ext ω
      simp [greedyTauVertex_eq_top_iff]
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ measurableSet_eval_pred k m (fun c ↦ ¬ isHappy G c v)
  | coe n =>
    have hleM (r : ℕ) :
        MeasurableSet {ω : ℕ → (V → Fin k) | greedyTauVertex G k v ω ≤ (r : ℕ∞)} := by
      have : {ω : ℕ → (V → Fin k) | greedyTauVertex G k v ω ≤ (r : ℕ∞)} =
          ⋃ m ∈ Finset.range (r + 1), {ω | isHappy G (ω m) v} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
          greedyTauVertex_le_natCast_iff, exists_prop]
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        measurableSet_eval_pred k m (fun c ↦ isHappy G c v)
    cases n with
    | zero =>
      have hset : greedyTauVertex G k v ⁻¹' {(0 : ℕ∞)} =
          {ω | greedyTauVertex G k v ω ≤ (0 : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, nonpos_iff_eq_zero]
      rw [Nat.cast_zero, hset]
      exact hleM 0
    | succ m =>
      have hset : greedyTauVertex G k v ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {ω | greedyTauVertex G k v ω ≤ ((m + 1 : ℕ) : ℕ∞)} ∩
            {ω | ¬ greedyTauVertex G k v ω ≤ (m : ℕ∞)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h; rw [h]; exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self m⟩
        · rintro ⟨h1, h2⟩
          have hlt : (m : ℕ∞) < greedyTauVertex G k v ω := not_le.mp h2
          rcases ENat.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1) with ⟨r, hr⟩
          rw [← hr] at h1 hlt ⊢
          have h1' : r ≤ m + 1 := Nat.cast_le.mp h1
          have hlt' : m < r := Nat.cast_lt.mp hlt
          exact_mod_cast (show r = m + 1 by omega)
      rw [hset]
      exact (hleM (m + 1)).inter (hleM m).compl

/-- Measurability of `greedyTau`. -/
@[fun_prop]
theorem measurable_greedyTau : Measurable (greedyTau G k) :=
  measurable_finset_sup_enat Finset.univ fun v _ ↦ measurable_greedyTauVertex G k v

/-- Measurability of `greedyTauReal`. -/
@[fun_prop]
theorem measurable_greedyTauReal : Measurable (greedyTauReal G k) :=
  (measurable_from_top : Measurable fun x : ℕ∞ ↦ (x.toNat : ℝ)).comp
    (measurable_greedyTau G k)

/-- Along a `frugalLaw`-a.e. trajectory, every transition stays inside the support of
`frugalStepPMF`. -/
theorem ae_frugal_step_mem_support (hk : 0 < k) :
    ∀ᵐ ω ∂(frugalLaw G k hk), ∀ m : ℕ, ∀ v : V, ω (m + 1) v ∈ frugalAvailColors G (ω m) v := by
  rw [ae_all_iff]
  intro m
  have hpair :
      (frugalLaw G k hk).map (fun ω ↦ (ω m, ω (m + 1))) =
        ((frugalLaw G k hk).map (fun ω ↦ ω m)) ⊗ₘ (frugalKernel G k) :=
    TauCeti.Probability.markovChainLaw_map_pair_succ _ _ m
  have hnull :
      (frugalLaw G k hk) {ω | ¬ ∀ v : V, ω (m + 1) v ∈ frugalAvailColors G (ω m) v} = 0 := by
    let bad : Set ((V → Fin k) × (V → Fin k)) :=
      {p | ¬ ∀ v : V, p.2 v ∈ frugalAvailColors G p.1 v}
    have hbad : MeasurableSet bad := MeasurableSet.of_discrete
    have hpre :
        {ω : ℕ → (V → Fin k) | ¬ ∀ v : V, ω (m + 1) v ∈ frugalAvailColors G (ω m) v} =
          (fun ω ↦ (ω m, ω (m + 1))) ⁻¹' bad := rfl
    rw [hpre,
      ← Measure.map_apply ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))) hbad,
      hpair, Measure.compProd_apply hbad]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)).mpr ?_
    refine ae_of_all _ fun c ↦ ?_
    dsimp only [frugalKernel, Pi.zero_apply]
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    rw [Set.disjoint_left]
    intro c' hc' hnot
    exact hnot ((mem_support_frugalStepPMF_iff G k c c').mp hc')
  exact ae_iff.mpr hnull

/-- Along a `frugalLaw`-a.e. trajectory, once a vertex is happy it stays happy forever. -/
theorem ae_frugal_happy_mono (hk : 0 < k) :
    ∀ᵐ ω ∂(frugalLaw G k hk), ∀ v : V, ∀ m₁ m₂ : ℕ,
      m₁ ≤ m₂ → isHappy G (ω m₁) v → isHappy G (ω m₂) v := by
  filter_upwards [ae_frugal_step_mem_support G k hk] with ω hω v m₁ m₂ hm hh
  induction m₂, hm using Nat.le_induction with
  | base => exact hh
  | succ n _ ih => exact (isHappy_of_frugal_step G (ω n) (ω (n + 1)) (hω n) ih).1

/-- Along a `greedyLaw`-a.e. trajectory, every transition stays inside the support of
`greedyStepPMF`. -/
theorem ae_greedy_step_mem_support (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k) :
    ∀ᵐ ω ∂(greedyLaw G k hk c₀), ∀ m : ℕ, ∀ v : V,
      ω (m + 1) v ∈ greedyAvailColors G (ω m) v := by
  rw [ae_all_iff]
  intro m
  have hpair :
      (greedyLaw G k hk c₀).map (fun ω ↦ (ω m, ω (m + 1))) =
        ((greedyLaw G k hk c₀).map (fun ω ↦ ω m)) ⊗ₘ (greedyKernel G k hk) :=
    TauCeti.Probability.markovChainLaw_map_pair_succ _ _ m
  have hnull :
      (greedyLaw G k hk c₀) {ω | ¬ ∀ v : V, ω (m + 1) v ∈ greedyAvailColors G (ω m) v} = 0 := by
    let bad : Set ((V → Fin k) × (V → Fin k)) :=
      {p | ¬ ∀ v : V, p.2 v ∈ greedyAvailColors G p.1 v}
    have hbad : MeasurableSet bad := MeasurableSet.of_discrete
    have hpre :
        {ω : ℕ → (V → Fin k) | ¬ ∀ v : V, ω (m + 1) v ∈ greedyAvailColors G (ω m) v} =
          (fun ω ↦ (ω m, ω (m + 1))) ⁻¹' bad := rfl
    rw [hpre,
      ← Measure.map_apply ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))) hbad,
      hpair, Measure.compProd_apply hbad]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)).mpr ?_
    refine ae_of_all _ fun c ↦ ?_
    dsimp only [greedyKernel, Pi.zero_apply]
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    rw [Set.disjoint_left]
    intro c' hc' hnot
    exact hnot ((mem_support_greedyStepPMF_iff G k hk c c').mp hc')
  exact ae_iff.mpr hnull

/-- Along a `greedyLaw`-a.e. trajectory, once a vertex is happy it stays happy forever. -/
theorem ae_greedy_happy_mono (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k) :
    ∀ᵐ ω ∂(greedyLaw G k hk c₀), ∀ v : V, ∀ m₁ m₂ : ℕ,
      m₁ ≤ m₂ → isHappy G (ω m₁) v → isHappy G (ω m₂) v := by
  filter_upwards [ae_greedy_step_mem_support G k hk c₀] with ω hω v m₁ m₂ hm hh
  induction m₂, hm using Nat.le_induction with
  | base => exact hh
  | succ n _ ih => exact (isHappy_of_greedy_step G (ω n) (ω (n + 1)) (hω n) ih).1

/-- Almost everywhere under `frugalLaw`, for `t ≥ 1`, `t < frugalTauVertex G k v ω` iff
`v` is unhappy at round `t` (i.e. step `t - 1`). -/
theorem ae_frugalTauVertex_gt_iff_unhappy (hk : 0 < k) (v : V) (t : ℕ) (ht : 1 ≤ t) :
    ∀ᵐ ω ∂(frugalLaw G k hk),
      ((t : ℕ∞) < frugalTauVertex G k v ω) ↔ ¬ isHappy G (ω (t - 1)) v := by
  filter_upwards [ae_frugal_happy_mono G k hk] with ω hmono
  rw [natCast_lt_frugalTauVertex_iff]
  constructor
  · intro h
    exact h (t - 1) (by omega)
  · intro h m hm hhm
    exact h (hmono v m (t - 1) (by omega) hhm)

/-- Almost everywhere under `greedyLaw`, for `t : ℕ`, `t < greedyTauVertex G k v ω` iff
`v` is unhappy at step `t`. -/
theorem ae_greedyTauVertex_gt_iff_unhappy (hk : G.maxDegree + 1 ≤ k) (c₀ : V → Fin k)
    (v : V) (t : ℕ) :
    ∀ᵐ ω ∂(greedyLaw G k hk c₀),
      ((t : ℕ∞) < greedyTauVertex G k v ω) ↔ ¬ isHappy G (ω t) v := by
  filter_upwards [ae_greedy_happy_mono G k hk c₀] with ω hmono
  rw [natCast_lt_greedyTauVertex_iff]
  constructor
  · intro h
    exact h t le_rfl
  · intro h m hm hhm
    exact h (hmono v m t hm hhm)

end MarkovChains

end Papers.arxiv_2106_00402
