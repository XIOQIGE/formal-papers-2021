module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannah Scanlon and John Gemmer, "Epidemic Conditions with Temporary Link Deactivation on a
Network SIR Disease Model", arXiv:2107.10940 (v1, 2021-07-22), https://arxiv.org/abs/2107.10940.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Adaptive Network SIR Model, Graph Degree Moments, and Convergence Diagnostics

Formalization of the discrete-time adaptive network SIR model, underlying graph degree statistics,
excess-degree friendship-paradox analysis, and Monte Carlo relative $L^2$ convergence diagnostics
from Section 2.1, Section 2.2, Table 1, and Section 4 of Hannah Scanlon and John Gemmer,
*Epidemic Conditions with Temporary Link Deactivation on a Network SIR Disease Model*
(`main.tex`, `arXiv:2107.10940v1`).

## Main declarations

- **Graph degree statistics, handshaking, and Table 1 ring lattice**:
  - `Papers.arxiv_2107_10940.card_edgeFinset_eq_averageDegree_mul_card_div_two`,
    `Papers.arxiv_2107_10940.isRegularOfDegree_ringLattice_100_12`,
    `Papers.arxiv_2107_10940.averageDegree_ringLattice_100_12`,
    `Papers.arxiv_2107_10940.card_edgeFinset_ringLattice_100_12`.
- **Friendship paradox and excess-degree variance decomposition**:
  - `Papers.arxiv_2107_10940.degreeVariance`, `Papers.arxiv_2107_10940.meanNeighborDegree`,
    `Papers.arxiv_2107_10940.meanExcessDegree`,
    `Papers.arxiv_2107_10940.degreeVariance_nonneg`,
    `Papers.arxiv_2107_10940.degreeVariance_eq_zero_iff`,
    `Papers.arxiv_2107_10940.degreeVariance_eq_zero_of_isRegularOfDegree`,
    `Papers.arxiv_2107_10940.meanNeighborDegree_eq_sum_neighbor_degrees_div`,
    `Papers.arxiv_2107_10940.meanNeighborDegree_eq_averageDegree_add_var_div`,
    `Papers.arxiv_2107_10940.meanExcessDegree_eq_averageDegree_sub_one_add_var_div`,
    `Papers.arxiv_2107_10940.averageDegree_le_meanNeighborDegree`,
    `Papers.arxiv_2107_10940.averageDegree_sub_one_le_meanExcessDegree`,
    `Papers.arxiv_2107_10940.meanExcessDegree_eq_averageDegree_sub_one_iff`,
    `Papers.arxiv_2107_10940.meanExcessDegree_of_isRegularOfDegree`,
    `Papers.arxiv_2107_10940.meanExcessDegree_lt_averageDegree_add_one_of_isRegularOfDegree`,
    `Papers.arxiv_2107_10940.ringLattice_100_12_counterexample_excessDegree`,
    `Papers.arxiv_2107_10940.starGraph_fin4_excessDegree_witness`.
- **Discrete-time adaptive network SIR Markov model**:
  - `Papers.arxiv_2107_10940.NodeState`, `Papers.arxiv_2107_10940.card_nodeState`,
    `Papers.arxiv_2107_10940.sum_nodeState`,
    `Papers.arxiv_2107_10940.indicatorS`, `Papers.arxiv_2107_10940.indicatorI`,
    `Papers.arxiv_2107_10940.indicatorR`,
    `Papers.arxiv_2107_10940.indicator_partition_of_unity`,
    `Papers.arxiv_2107_10940.activeInfectedNeighbors`,
    `Papers.arxiv_2107_10940.activeInfectedNeighbors_eq_card`,
    `Papers.arxiv_2107_10940.activeInfectedNeighbors_nonneg`,
    `Papers.arxiv_2107_10940.activeInfectedNeighbors_le_degree`,
    `Papers.arxiv_2107_10940.nodeTransProb`, `Papers.arxiv_2107_10940.sum_nodeTransProb_eq_one`,
    `Papers.arxiv_2107_10940.nodeTransProb_nonneg`,
    `Papers.arxiv_2107_10940.nodeTransProb_le_one`,
    `Papers.arxiv_2107_10940.nodeTransPMF`,
    `Papers.arxiv_2107_10940.edgeDeactProb`, `Papers.arxiv_2107_10940.edgeReactProb`,
    `Papers.arxiv_2107_10940.edgeReactProb_RR_symm`,
    `Papers.arxiv_2107_10940.rr_undirected_reactivation_prob`,
    `Papers.arxiv_2107_10940.deact_react_update_le`,
    `Papers.arxiv_2107_10940.fromRel_deact_react_le`,
    `Papers.arxiv_2107_10940.subgraph_of_edgeDeactProb_step`.
- **Monte Carlo relative $L^2$ convergence diagnostics**:
  - `Papers.arxiv_2107_10940.relL2Error`,
    `Papers.arxiv_2107_10940.relL2Error_eq_sqrt_sum`,
    `Papers.arxiv_2107_10940.relL2Error_nonneg`,
    `Papers.arxiv_2107_10940.relL2Error_self`,
    `Papers.arxiv_2107_10940.relL2Error_eq_zero_iff`,
    `Papers.arxiv_2107_10940.relL2Error_smul`,
    `Papers.arxiv_2107_10940.relL2Error_triangle`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1, handshaking relation (`line 171`) & Table 1 (`lines 278, 290, 292`):
  `card_edgeFinset_eq_averageDegree_mul_card_div_two`, `isRegularOfDegree_ringLattice_100_12`,
  `averageDegree_ringLattice_100_12`, `card_edgeFinset_ringLattice_100_12`.
- Section 2.1, node states, indicators, active infected neighbors, and node transitions
  (`lines 173–185`): `NodeState`, `indicatorS`, `indicatorI`, `indicatorR`,
  `activeInfectedNeighbors`, `activeInfectedNeighbors_eq_card`, `nodeTransProb`, `nodeTransPMF`.
- Section 2.1, link deactivation and reactivation probabilities (`lines 187–196`):
  `edgeDeactProb`, `edgeReactProb`, `edgeReactProb_RR_symm`, `rr_undirected_reactivation_prob`,
  `deact_react_update_le`, `fromRel_deact_react_le`, `subgraph_of_edgeDeactProb_step`.
- Section 2.2, Monte Carlo relative $L^2$ error diagnostics Eqs. (8)–(9)
  (`lines 231–235, 261–264`): `relL2Error`, `relL2Error_eq_sqrt_sum`, `relL2Error_nonneg`,
  `relL2Error_self`, `relL2Error_eq_zero_iff`, `relL2Error_smul`, `relL2Error_triangle`.
- Section 4, friendship paradox and average excess degree (`line 489`):
  `degreeVariance`, `meanNeighborDegree`, `meanExcessDegree`,
  `meanNeighborDegree_eq_averageDegree_add_var_div`,
  `meanExcessDegree_eq_averageDegree_sub_one_add_var_div`,
  `averageDegree_le_meanNeighborDegree`, `averageDegree_sub_one_le_meanExcessDegree`,
  `meanExcessDegree_eq_averageDegree_sub_one_iff`,
  `meanExcessDegree_lt_averageDegree_add_one_of_isRegularOfDegree`,
  `ringLattice_100_12_counterexample_excessDegree`, `starGraph_fin4_excessDegree_witness`.

## Formalization Notes

- **Section 4 (`line 489`, average excess degree inequality)**: The text asserts that the
  friendship paradox implies $\langle k \rangle_{\mathrm{ex}} \ge \langle k \rangle + 1$.
  Exact moment calculation on finite simple graphs yields
  $\langle k_{\mathrm{nbr}} \rangle = \langle k \rangle + \sigma_k^2 / \langle k \rangle \ge
  \langle k \rangle$ for the mean neighbor degree and
  $\langle k \rangle_{\mathrm{ex}} = \langle k \rangle - 1 + \sigma_k^2 / \langle k \rangle \ge
  \langle k \rangle - 1$ for the mean excess degree, with equality iff the graph is regular.
  Consequently, $\langle k \rangle_{\mathrm{ex}} < \langle k \rangle + 1$ holds for every
  nonempty $d$-regular graph with $d \ne 0$ (in particular on the paper's Table 1 ring lattice
  with $N = 100$ and $\langle k \rangle = 12$, where $\langle k \rangle_{\mathrm{ex}} = 11$)
  and also fails on heterogeneous non-regular graphs such as the $4$-vertex star graph
  ($\langle k \rangle = 3/2$, $\langle k_{\mathrm{nbr}} \rangle = 2$,
  $\langle k \rangle_{\mathrm{ex}} = 1 < 5/2$).
- **Section 2.1 (`line 187`, prose subscript)**: The prose writes $D_{j,1}^{k+1}$ as a
  typographical slip for $D_{j,i}^{k+1}$; line 196 explicitly states symmetry for all $i$ and $j$.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2107_10940

/-! ### 1. Graph Degree Statistics, Handshaking, and Ring Lattice Benchmark -/

section DegreeStatistics

/-- Exact handshaking identity relating the edge count $\bar{N}$ of a finite simple graph on a
nonempty vertex type to its average degree $\langle k \rangle$ and vertex count $N$:
$\bar{N} = \frac{\langle k \rangle N}{2}$. -/
theorem card_edgeFinset_eq_averageDegree_mul_card_div_two
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) = G.averageDegree * (Fintype.card V : ℝ) / 2 := by
  linarith [G.averageDegree_mul_card_eq_two_mul_card_edgeFinset]

/-- The initial circulant ring lattice `SimpleGraph.regularCirculantGraph 100 12` on `ZMod 100` is
`12`-regular. -/
theorem isRegularOfDegree_ringLattice_100_12
    [DecidableRel (SimpleGraph.regularCirculantGraph 100 12).Adj] :
    (SimpleGraph.regularCirculantGraph 100 12).IsRegularOfDegree 12 :=
  SimpleGraph.isRegularOfDegree_regularCirculantGraph ⟨50, rfl⟩ (by norm_num)

/-- The initial circulant ring lattice `SimpleGraph.regularCirculantGraph 100 12` has average
degree $\langle k \rangle = 12$. -/
theorem averageDegree_ringLattice_100_12
    [DecidableRel (SimpleGraph.regularCirculantGraph 100 12).Adj] :
    (SimpleGraph.regularCirculantGraph 100 12).averageDegree = 12 := by
  simpa using isRegularOfDegree_ringLattice_100_12.averageDegree_eq

/-- The initial circulant ring lattice `SimpleGraph.regularCirculantGraph 100 12` on $N = 100$
vertices has $\bar{N} = 600$ edges. -/
theorem card_edgeFinset_ringLattice_100_12
    [DecidableRel (SimpleGraph.regularCirculantGraph 100 12).Adj] :
    (#(SimpleGraph.regularCirculantGraph 100 12).edgeFinset : ℝ) = 600 := by
  rw [card_edgeFinset_eq_averageDegree_mul_card_div_two, averageDegree_ringLattice_100_12,
    ZMod.card]
  norm_num

end DegreeStatistics

/-! ### 2. Friendship Paradox and Excess Degree Analysis -/

section FriendshipParadox

variable {V : Type*}

/-- Empirical variance of the vertex degree distribution of a finite simple graph `G`:
$\sigma_k^2 = \frac{1}{|V|} \sum_{v \in V} (\deg(v) - \langle k \rangle)^2$. -/
noncomputable def degreeVariance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, ((G.degree v : ℝ) - G.averageDegree) ^ 2) / (Fintype.card V : ℝ)

/-- Definitional expansion of `degreeVariance`. -/
theorem degreeVariance_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeVariance G =
      (∑ v : V, ((G.degree v : ℝ) - G.averageDegree) ^ 2) / (Fintype.card V : ℝ) :=
  rfl

/-- Mean degree of a uniformly randomly chosen endpoint of an edge (mean neighbor degree) of `G`:
$\langle k_{\mathrm{nbr}} \rangle = \frac{\sum_{v \in V} \deg(v)^2}{\sum_{v \in V} \deg(v)}$. -/
noncomputable def meanNeighborDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ) ^ 2) / (∑ v : V, (G.degree v : ℝ))

/-- Definitional expansion of `meanNeighborDegree`. -/
theorem meanNeighborDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    meanNeighborDegree G = (∑ v : V, (G.degree v : ℝ) ^ 2) / (∑ v : V, (G.degree v : ℝ)) :=
  rfl

/-- Mean excess degree $\langle k \rangle_{\mathrm{ex}} = \langle k_{\mathrm{nbr}} \rangle - 1$,
measuring the expected number of other edges incident to the vertex reached by traversing a random
edge. -/
noncomputable def meanExcessDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  meanNeighborDegree G - 1

/-- Definitional expansion of `meanExcessDegree`. -/
theorem meanExcessDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    meanExcessDegree G = meanNeighborDegree G - 1 :=
  rfl

/-- The degree variance of any finite simple graph is nonnegative. -/
theorem degreeVariance_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ degreeVariance G := by
  rw [degreeVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite vertex type, `degreeVariance G = 0` iff every vertex has degree equal to
`G.averageDegree`. -/
theorem degreeVariance_eq_zero_iff [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeVariance G = 0 ↔ ∀ v : V, (G.degree v : ℝ) = G.averageDegree := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [degreeVariance_def, div_eq_zero_iff, or_iff_left hN,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- A regular simple graph on a nonempty finite vertex type has zero degree variance. -/
theorem degreeVariance_eq_zero_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    degreeVariance G = 0 :=
  (degreeVariance_eq_zero_iff G).mpr fun v ↦ by rw [hreg.degree_eq, hreg.averageDegree_eq]

/-- Double-counting identity expressing `meanNeighborDegree G` as the average neighbor degree
summed over all directed edges of `G`. -/
theorem meanNeighborDegree_eq_sum_neighbor_degrees_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    meanNeighborDegree G =
      (∑ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (∑ v : V, (G.degree v : ℝ)) := by
  rw [meanNeighborDegree_def]
  congr 1
  have hstep :
      ∑ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) =
        ∑ v : V, ∑ w : V, if G.Adj v w then (G.degree w : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hrow :
      (∑ v : V, if G.Adj v w then (G.degree w : ℝ) else 0) =
        ∑ _v ∈ G.neighborFinset w, (G.degree w : ℝ) := by
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
  rw [hrow, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]

private lemma sum_sq_degrees_eq [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v : ℝ) ^ 2) =
      degreeVariance G * (Fintype.card V : ℝ) +
        G.averageDegree ^ 2 * (Fintype.card V : ℝ) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar : degreeVariance G * (Fintype.card V : ℝ) =
      ∑ v : V, ((G.degree v : ℝ) - G.averageDegree) ^ 2 := by
    rw [degreeVariance_def, div_mul_cancel₀ _ hN]
  have hexp :
      ∑ v : V, ((G.degree v : ℝ) - G.averageDegree) ^ 2 =
        (∑ v : V, (G.degree v : ℝ) ^ 2) -
          2 * G.averageDegree * (∑ v : V, (G.degree v : ℝ)) +
            (Fintype.card V : ℝ) * G.averageDegree ^ 2 := by
    calc
      ∑ v : V, ((G.degree v : ℝ) - G.averageDegree) ^ 2
          = ∑ v : V,
              ((G.degree v : ℝ) ^ 2 - 2 * G.averageDegree * (G.degree v : ℝ) +
                G.averageDegree ^ 2) := by
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (∑ v : V, (G.degree v : ℝ) ^ 2) -
            (∑ v : V, 2 * G.averageDegree * (G.degree v : ℝ)) +
              (∑ _v : V, G.averageDegree ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ v : V, (G.degree v : ℝ) ^ 2) -
            2 * G.averageDegree * (∑ v : V, (G.degree v : ℝ)) +
              (Fintype.card V : ℝ) * G.averageDegree ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [G.averageDegree_mul_card_eq_sum_degrees.symm] at hexp
  linarith

/-- Variance decomposition for the mean neighbor degree on a nonempty graph with positive average
degree:
$\langle k_{\mathrm{nbr}} \rangle = \langle k \rangle + \frac{\sigma_k^2}{\langle k \rangle}$. -/
theorem meanNeighborDegree_eq_averageDegree_add_var_div [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (havg : 0 < G.averageDegree) :
    meanNeighborDegree G = G.averageDegree + degreeVariance G / G.averageDegree := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg_ne : G.averageDegree ≠ 0 := havg.ne'
  rw [meanNeighborDegree_def, ← G.averageDegree_mul_card_eq_sum_degrees, sum_sq_degrees_eq]
  field_simp
  ring

/-- Variance decomposition for the mean excess degree on a nonempty graph with positive average
degree:
$\langle k \rangle_{\mathrm{ex}} = \langle k \rangle - 1 + \frac{\sigma_k^2}{\langle k \rangle}$. -/
theorem meanExcessDegree_eq_averageDegree_sub_one_add_var_div [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (havg : 0 < G.averageDegree) :
    meanExcessDegree G = G.averageDegree - 1 + degreeVariance G / G.averageDegree := by
  rw [meanExcessDegree_def, meanNeighborDegree_eq_averageDegree_add_var_div havg]
  ring

/-- **Friendship paradox**: on any nonempty finite graph with positive average degree, the mean
neighbor degree is at least the average degree
($\langle k \rangle \le \langle k_{\mathrm{nbr}} \rangle$). -/
theorem averageDegree_le_meanNeighborDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (havg : 0 < G.averageDegree) :
    G.averageDegree ≤ meanNeighborDegree G := by
  rw [meanNeighborDegree_eq_averageDegree_add_var_div havg]
  have hterm : 0 ≤ degreeVariance G / G.averageDegree :=
    div_nonneg (degreeVariance_nonneg G) havg.le
  linarith

/-- Sharp friendship-paradox lower bound for the mean excess degree on any nonempty finite graph
with positive average degree: $\langle k \rangle - 1 \le \langle k \rangle_{\mathrm{ex}}$. -/
theorem averageDegree_sub_one_le_meanExcessDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (havg : 0 < G.averageDegree) :
    G.averageDegree - 1 ≤ meanExcessDegree G := by
  rw [meanExcessDegree_def]
  linarith [averageDegree_le_meanNeighborDegree havg]

/-- Equality characterization in the excess-degree friendship paradox: when `0 < G.averageDegree`,
$\langle k \rangle_{\mathrm{ex}} = \langle k \rangle - 1$ iff every vertex has degree equal to
`G.averageDegree`. -/
theorem meanExcessDegree_eq_averageDegree_sub_one_iff [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (havg : 0 < G.averageDegree) :
    meanExcessDegree G = G.averageDegree - 1 ↔ ∀ v : V, (G.degree v : ℝ) = G.averageDegree := by
  rw [meanExcessDegree_eq_averageDegree_sub_one_add_var_div havg, ← degreeVariance_eq_zero_iff G]
  constructor
  · intro h
    have hdiv : degreeVariance G / G.averageDegree = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right havg.ne'
  · intro hvar
    simp [hvar]

/-- On any nonempty `d`-regular graph with `d ≠ 0`, the mean excess degree equals `(d : ℝ) - 1`. -/
theorem meanExcessDegree_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : d ≠ 0) :
    meanExcessDegree G = (d : ℝ) - 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have havg : 0 < G.averageDegree := by rwa [hreg.averageDegree_eq]
  rw [meanExcessDegree_eq_averageDegree_sub_one_add_var_div havg,
    degreeVariance_eq_zero_of_isRegularOfDegree hreg, hreg.averageDegree_eq]
  ring

/-- On every nonempty `d`-regular graph with `d ≠ 0`, the mean excess degree satisfies
$\langle k \rangle_{\mathrm{ex}} = d - 1 < \langle k \rangle + 1$. -/
theorem meanExcessDegree_lt_averageDegree_add_one_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : d ≠ 0) :
    meanExcessDegree G < G.averageDegree + 1 := by
  rw [meanExcessDegree_of_isRegularOfDegree hreg hd, hreg.averageDegree_eq]
  linarith

/-- Concrete counterexample on the `12`-regular `100`-vertex circulant ring lattice:
`meanExcessDegree` equals `11`, refuting `⟨k⟩ + 1 ≤ ⟨k⟩_ex`. -/
theorem ringLattice_100_12_counterexample_excessDegree
    [DecidableRel (SimpleGraph.regularCirculantGraph 100 12).Adj] :
    meanExcessDegree (SimpleGraph.regularCirculantGraph 100 12) = 11 ∧
      ¬ ((SimpleGraph.regularCirculantGraph 100 12).averageDegree + 1 ≤
        meanExcessDegree (SimpleGraph.regularCirculantGraph 100 12)) := by
  have hex : meanExcessDegree (SimpleGraph.regularCirculantGraph 100 12) = 11 := by
    simpa using (meanExcessDegree_of_isRegularOfDegree isRegularOfDegree_ringLattice_100_12
      (by norm_num)).trans (by norm_num)
  refine ⟨hex, ?_⟩
  rw [hex, averageDegree_ringLattice_100_12]
  norm_num

/-- Non-regular witness using the `4`-vertex star graph `SimpleGraph.starGraph (0 : Fin 4)`
(degrees `3, 1, 1, 1`): strict friendship paradox holds
(`⟨k⟩ = 3/2 < 2 = ⟨k_nbr⟩` and `⟨k⟩ - 1 = 1/2 < 1 = ⟨k⟩_ex`), while
`⟨k⟩ + 1 ≤ ⟨k⟩_ex` still fails (`5/2 ≤ 1` is false). -/
theorem starGraph_fin4_excessDegree_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
    G.averageDegree = 3 / 2 ∧
      meanNeighborDegree G = 2 ∧
      meanExcessDegree G = 1 ∧
      G.averageDegree < meanNeighborDegree G ∧
      G.averageDegree - 1 < meanExcessDegree G ∧
      ¬ (G.averageDegree + 1 ≤ meanExcessDegree G) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hdeg0 : (G.degree 0 : ℝ) = 3 := by
    simp [G, SimpleGraph.degree_starGraph_center]
  have hdeg1 : (G.degree 1 : ℝ) = 1 := by
    simp [G, SimpleGraph.degree_starGraph_of_ne_center]
  have hdeg2 : (G.degree 2 : ℝ) = 1 := by
    simp [G, SimpleGraph.degree_starGraph_of_ne_center]
  have hdeg3 : (G.degree 3 : ℝ) = 1 := by
    simp [G, SimpleGraph.degree_starGraph_of_ne_center]
  have hsum1 : (∑ v : Fin 4, (G.degree v : ℝ)) = 6 := by
    rw [Fin.sum_univ_four, hdeg0, hdeg1, hdeg2, hdeg3]
    norm_num
  have hsum2 : (∑ v : Fin 4, (G.degree v : ℝ) ^ 2) = 12 := by
    rw [Fin.sum_univ_four, hdeg0, hdeg1, hdeg2, hdeg3]
    norm_num
  have havg : G.averageDegree = 3 / 2 := by
    rw [SimpleGraph.averageDegree_eq_sum_degrees_div, hsum1, Fintype.card_fin]
    norm_num
  have hnbr : meanNeighborDegree G = 2 := by
    rw [meanNeighborDegree_def, hsum2, hsum1]
    norm_num
  have hex : meanExcessDegree G = 1 := by
    rw [meanExcessDegree_def, hnbr]
    norm_num
  refine ⟨havg, hnbr, hex, ?_, ?_, ?_⟩ <;> linarith

end FriendshipParadox

/-! ### 3. Discrete-Time Adaptive Network SIR Markov Model -/

section NetworkSIRModel

/-- Compartmental state of an individual node in the adaptive network SIR model:
susceptible (`S`), infected (`I`), or recovered (`R`). -/
inductive NodeState : Type
  | S
  | I
  | R
  deriving DecidableEq

instance : Fintype NodeState where
  elems := {.S, .I, .R}
  complete x := by cases x <;> simp

/-- The node state space `{S, I, R}` has cardinality `3`. -/
@[simp]
theorem card_nodeState : Fintype.card NodeState = 3 := by decide

/-- Expansion of a finite sum over `NodeState = {S, I, R}`. -/
theorem sum_nodeState {α : Type*} [AddCommMonoid α] (f : NodeState → α) :
    ∑ s : NodeState, f s = f .S + f .I + f .R := by
  change ({.S, .I, .R} : Finset NodeState).sum f = f .S + f .I + f .R
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

section Indicators

variable {V : Type*}

/-- Indicator vector $S^k$ taking value `1` at node `i` when `σ i = .S` and `0` otherwise. -/
noncomputable def indicatorS (σ : V → NodeState) (i : V) : ℝ :=
  if σ i = .S then 1 else 0

/-- Definitional expansion of `indicatorS`. -/
theorem indicatorS_def (σ : V → NodeState) :
    indicatorS σ = fun i ↦ if σ i = .S then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `indicatorS`. -/
@[simp, grind =]
theorem indicatorS_apply (σ : V → NodeState) (i : V) :
    indicatorS σ i = if σ i = .S then 1 else 0 :=
  rfl

/-- Indicator vector $I^k$ taking value `1` at node `i` when `σ i = .I` and `0` otherwise. -/
noncomputable def indicatorI (σ : V → NodeState) (i : V) : ℝ :=
  if σ i = .I then 1 else 0

/-- Definitional expansion of `indicatorI`. -/
theorem indicatorI_def (σ : V → NodeState) :
    indicatorI σ = fun i ↦ if σ i = .I then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `indicatorI`. -/
@[simp, grind =]
theorem indicatorI_apply (σ : V → NodeState) (i : V) :
    indicatorI σ i = if σ i = .I then 1 else 0 :=
  rfl

/-- Indicator vector $R^k$ taking value `1` at node `i` when `σ i = .R` and `0` otherwise. -/
noncomputable def indicatorR (σ : V → NodeState) (i : V) : ℝ :=
  if σ i = .R then 1 else 0

/-- Definitional expansion of `indicatorR`. -/
theorem indicatorR_def (σ : V → NodeState) :
    indicatorR σ = fun i ↦ if σ i = .R then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `indicatorR`. -/
@[simp, grind =]
theorem indicatorR_apply (σ : V → NodeState) (i : V) :
    indicatorR σ i = if σ i = .R then 1 else 0 :=
  rfl

/-- At every node `i`, the three SIR state indicator vectors form a partition of unity:
$S_i^k + I_i^k + R_i^k = 1$. -/
theorem indicator_partition_of_unity (σ : V → NodeState) (i : V) :
    indicatorS σ i + indicatorI σ i + indicatorR σ i = 1 := by
  simp only [indicatorS_apply, indicatorI_apply, indicatorR_apply]
  cases σ i <;> norm_num

end Indicators

section NodeTransitions

variable {V : Type*}

/-- Number of active infected neighbors of node `i` via the exact matrix bilinear expression
$(I^k)^T (A - D) e_i$, where `A = G.adjMatrix ℝ` and `D = D.adjMatrix ℝ`. -/
noncomputable def activeInfectedNeighbors [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (i : V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  dotProduct (indicatorI σ) ((G.adjMatrix ℝ - D.adjMatrix ℝ).mulVec (Pi.single i 1))

/-- Definitional expansion of `activeInfectedNeighbors`. -/
theorem activeInfectedNeighbors_def [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (i : V) :
    activeInfectedNeighbors G D σ i =
      let _ : DecidableEq V := Classical.decEq V
      dotProduct (indicatorI σ) ((G.adjMatrix ℝ - D.adjMatrix ℝ).mulVec (Pi.single i 1)) :=
  rfl

/-- Compatibility of `activeInfectedNeighbors` with any explicit `[DecidableEq V]` instance. -/
theorem activeInfectedNeighbors_eq_dotProduct [Fintype V] [DecidableEq V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (i : V) :
    activeInfectedNeighbors G D σ i =
      dotProduct (indicatorI σ) ((G.adjMatrix ℝ - D.adjMatrix ℝ).mulVec (Pi.single i 1)) := by
  rw [activeInfectedNeighbors_def]
  convert rfl

/-- Combinatorial equivalence: whenever the deactivated graph `D` is a subgraph of `G` (`D ≤ G`),
the matrix expression $(I^k)^T (A - D) e_i$ equals the number of vertices `j` adjacent to `i` in
`G`, not deactivated in `D`, and currently in state `.I`. -/
theorem activeInfectedNeighbors_eq_card [Fintype V] {G D : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] (hDG : D ≤ G) (σ : V → NodeState) (i : V) :
    activeInfectedNeighbors G D σ i =
      ((Finset.univ.filter fun j ↦ G.Adj i j ∧ ¬ D.Adj i j ∧ σ j = .I).card : ℝ) := by
  classical
  rw [activeInfectedNeighbors_eq_dotProduct, Matrix.sub_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, dotProduct_sub]
  have hcolG : (G.adjMatrix ℝ).col i = G.adjMatrix ℝ i := by
    ext j
    simp [Matrix.col_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hcolD : (D.adjMatrix ℝ).col i = D.adjMatrix ℝ i := by
    ext j
    simp [Matrix.col_apply, SimpleGraph.adjMatrix_apply, D.adj_comm]
  rw [hcolG, hcolD, SimpleGraph.dotProduct_adjMatrix, SimpleGraph.dotProduct_adjMatrix]
  have hsub : D.neighborFinset i ⊆ G.neighborFinset i := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact hDG hj
  have hsplit := Finset.sum_sdiff hsub (f := indicatorI σ)
  have hdiff :
      (∑ j ∈ G.neighborFinset i, indicatorI σ j) -
          ∑ j ∈ D.neighborFinset i, indicatorI σ j =
        ∑ j ∈ G.neighborFinset i \ D.neighborFinset i, indicatorI σ j :=
    (eq_sub_of_add_eq hsplit).symm
  rw [hdiff]
  have hfilt :
      (G.neighborFinset i \ D.neighborFinset i).filter (fun j ↦ σ j = .I) =
        Finset.univ.filter fun j ↦ G.Adj i j ∧ ¬ D.Adj i j ∧ σ j = .I := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, and_assoc]
  rw [← hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [indicatorI_apply]
  split_ifs <;> norm_num

/-- When `D ≤ G`, the active infected neighbor count at node `i` is nonnegative. -/
theorem activeInfectedNeighbors_nonneg [Fintype V] {G D : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] (hDG : D ≤ G) (σ : V → NodeState) (i : V) :
    0 ≤ activeInfectedNeighbors G D σ i := by
  rw [activeInfectedNeighbors_eq_card hDG]
  exact Nat.cast_nonneg _

/-- When `D ≤ G`, the active infected neighbor count at node `i` is at most `G.degree i`. -/
theorem activeInfectedNeighbors_le_degree [Fintype V] {G D : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] (hDG : D ≤ G) (σ : V → NodeState) (i : V) :
    activeInfectedNeighbors G D σ i ≤ (G.degree i : ℝ) := by
  rw [activeInfectedNeighbors_eq_card hDG, ← G.card_neighborFinset_eq_degree]
  refine Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_)
  rw [Finset.mem_filter] at hj
  exact (G.mem_neighborFinset i j).mpr hj.2.1

/-- One-step Markov transition probability for node `i` moving from current state `σ i` to `next`,
matching the discrete-time SIR rules with infection parameter `β`, recovery parameter `γ`, and
time step `dt`. -/
noncomputable def nodeTransProb [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState)
    (β γ dt : ℝ) (i : V) (next : NodeState) : ℝ :=
  match σ i, next with
  | .S, .S => 1 - β * dt * activeInfectedNeighbors G D σ i
  | .S, .I => β * dt * activeInfectedNeighbors G D σ i
  | .S, .R => 0
  | .I, .S => 0
  | .I, .I => 1 - γ * dt
  | .I, .R => γ * dt
  | .R, .S => 0
  | .R, .I => 0
  | .R, .R => 1

/-- Definitional expansion of `nodeTransProb`. -/
theorem nodeTransProb_def [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState)
    (β γ dt : ℝ) (i : V) (next : NodeState) :
    nodeTransProb G D σ β γ dt i next =
      match σ i, next with
      | .S, .S => 1 - β * dt * activeInfectedNeighbors G D σ i
      | .S, .I => β * dt * activeInfectedNeighbors G D σ i
      | .S, .R => 0
      | .I, .S => 0
      | .I, .I => 1 - γ * dt
      | .I, .R => γ * dt
      | .R, .S => 0
      | .R, .I => 0
      | .R, .R => 1 :=
  rfl

@[simp, grind =]
theorem nodeTransProb_S_S [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .S) :
    nodeTransProb G D σ β γ dt i .S = 1 - β * dt * activeInfectedNeighbors G D σ i := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_S_I [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .S) :
    nodeTransProb G D σ β γ dt i .I = β * dt * activeInfectedNeighbors G D σ i := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_S_R [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .S) :
    nodeTransProb G D σ β γ dt i .R = 0 := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_I_S [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .I) :
    nodeTransProb G D σ β γ dt i .S = 0 := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_I_I [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .I) :
    nodeTransProb G D σ β γ dt i .I = 1 - γ * dt := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_I_R [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .I) :
    nodeTransProb G D σ β γ dt i .R = γ * dt := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_R_S [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .R) :
    nodeTransProb G D σ β γ dt i .S = 0 := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_R_I [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .R) :
    nodeTransProb G D σ β γ dt i .I = 0 := by
  simp [nodeTransProb_def, h]

@[simp, grind =]
theorem nodeTransProb_R_R [Fintype V] (G D : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel D.Adj] {σ : V → NodeState} (β γ dt : ℝ) {i : V} (h : σ i = .R) :
    nodeTransProb G D σ β γ dt i .R = 1 := by
  simp [nodeTransProb_def, h]

/-- For every node `i`, the transition probabilities across `{S, I, R}` sum to `1`. -/
theorem sum_nodeTransProb_eq_one [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (β γ dt : ℝ) (i : V) :
    ∑ s : NodeState, nodeTransProb G D σ β γ dt i s = 1 := by
  rw [sum_nodeState]
  cases h : σ i <;> simp [h]

/-- Under valid step-size bounds (`D ≤ G`, `0 ≤ β`, `0 ≤ γ`, `0 ≤ dt`,
`β * dt * G.degree i ≤ 1`, and `γ * dt ≤ 1`), every node transition probability is nonnegative. -/
theorem nodeTransProb_nonneg [Fintype V] {G D : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] {σ : V → NodeState} {β γ dt : ℝ} {i : V}
    (hDG : D ≤ G) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hβ_le : β * dt * (G.degree i : ℝ) ≤ 1) (hγ_le : γ * dt ≤ 1) (next : NodeState) :
    0 ≤ nodeTransProb G D σ β γ dt i next := by
  have hact0 : 0 ≤ activeInfectedNeighbors G D σ i := activeInfectedNeighbors_nonneg hDG σ i
  have hact_le : activeInfectedNeighbors G D σ i ≤ (G.degree i : ℝ) :=
    activeInfectedNeighbors_le_degree hDG σ i
  have hβdt : 0 ≤ β * dt := mul_nonneg hβ hdt
  have hinf_le : β * dt * activeInfectedNeighbors G D σ i ≤ 1 :=
    (mul_le_mul_of_nonneg_left hact_le hβdt).trans hβ_le
  cases h : σ i <;> cases next <;> simp only [nodeTransProb_def, h]
  · linarith
  · exact mul_nonneg hβdt hact0
  · exact le_rfl
  · exact le_rfl
  · linarith
  · exact mul_nonneg hγ hdt
  · exact le_rfl
  · exact le_rfl
  · exact zero_le_one

/-- Under valid step-size bounds, every node transition probability is at most `1`. -/
theorem nodeTransProb_le_one [Fintype V] {G D : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] {σ : V → NodeState} {β γ dt : ℝ} {i : V}
    (hDG : D ≤ G) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hβ_le : β * dt * (G.degree i : ℝ) ≤ 1) (hγ_le : γ * dt ≤ 1) (next : NodeState) :
    nodeTransProb G D σ β γ dt i next ≤ 1 := by
  rw [← sum_nodeTransProb_eq_one G D σ β γ dt i]
  exact Finset.single_le_sum
    (fun s _ ↦ nodeTransProb_nonneg hDG hβ hγ hdt hβ_le hγ_le s) (Finset.mem_univ next)

/-- The one-step node state transition distribution bundled as a genuine Mathlib `PMF NodeState`. -/
noncomputable def nodeTransPMF [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (β γ dt : ℝ) (i : V)
    (hDG : D ≤ G) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hβ_le : β * dt * (G.degree i : ℝ) ≤ 1) (hγ_le : γ * dt ≤ 1) : PMF NodeState :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (nodeTransProb G D σ β γ dt i s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦
        nodeTransProb_nonneg hDG hβ hγ hdt hβ_le hγ_le s),
      sum_nodeTransProb_eq_one, ENNReal.ofReal_one]

/-- Definitional expansion of `nodeTransPMF`. -/
theorem nodeTransPMF_def [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (β γ dt : ℝ) (i : V)
    (hDG : D ≤ G) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hβ_le : β * dt * (G.degree i : ℝ) ≤ 1) (hγ_le : γ * dt ≤ 1) :
    nodeTransPMF G D σ β γ dt i hDG hβ hγ hdt hβ_le hγ_le =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (nodeTransProb G D σ β γ dt i s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦
            nodeTransProb_nonneg hDG hβ hγ hdt hβ_le hγ_le s),
          sum_nodeTransProb_eq_one, ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation of `nodeTransPMF` at a target state `next : NodeState`. -/
@[simp, grind =]
theorem nodeTransPMF_apply [Fintype V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (σ : V → NodeState) (β γ dt : ℝ) (i : V)
    (hDG : D ≤ G) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hβ_le : β * dt * (G.degree i : ℝ) ≤ 1) (hγ_le : γ * dt ≤ 1) (next : NodeState) :
    nodeTransPMF G D σ β γ dt i hDG hβ hγ hdt hβ_le hγ_le next =
      ENNReal.ofReal (nodeTransProb G D σ β γ dt i next) :=
  rfl

end NodeTransitions

section EdgeTransitions

variable {V : Type*}

/-- Directed edge deactivation probability `P(D_{i,j}^{k+1} = 1 | S_i^k = I_j^k = A_{i,j} = 1,
D_{i,j}^k = 0) = p * dt`, returning `0` when `(i, j)` is not an active `(S, I)` edge of `G`. -/
noncomputable def edgeDeactProb (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (σ : V → NodeState) (p dt : ℝ) (i j : V) : ℝ :=
  if σ i = .S ∧ σ j = .I ∧ G.Adj i j ∧ ¬ D.Adj i j then p * dt else 0

/-- Definitional expansion of `edgeDeactProb`. -/
theorem edgeDeactProb_def (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (σ : V → NodeState) (p dt : ℝ) (i j : V) :
    edgeDeactProb G D σ p dt i j =
      if σ i = .S ∧ σ j = .I ∧ G.Adj i j ∧ ¬ D.Adj i j then p * dt else 0 :=
  rfl

/-- Pointwise evaluation of `edgeDeactProb`. -/
@[simp, grind =]
theorem edgeDeactProb_apply (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (σ : V → NodeState) (p dt : ℝ) (i j : V) :
    edgeDeactProb G D σ p dt i j =
      if σ i = .S ∧ σ j = .I ∧ G.Adj i j ∧ ¬ D.Adj i j then p * dt else 0 :=
  rfl

/-- Nonnegativity of `edgeDeactProb` when `0 ≤ p` and `0 ≤ dt`. -/
theorem edgeDeactProb_nonneg (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (σ : V → NodeState) {p dt : ℝ} (hp : 0 ≤ p) (hdt : 0 ≤ dt) (i j : V) :
    0 ≤ edgeDeactProb G D σ p dt i j := by
  rw [edgeDeactProb_def]
  split_ifs
  · exact mul_nonneg hp hdt
  · exact le_rfl

/-- Upper bound `edgeDeactProb ≤ 1` when `p * dt ≤ 1`. -/
theorem edgeDeactProb_le_one (G D : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel D.Adj]
    (σ : V → NodeState) {p dt : ℝ} (hle : p * dt ≤ 1) (i j : V) :
    edgeDeactProb G D σ p dt i j ≤ 1 := by
  rw [edgeDeactProb_def]
  split_ifs
  · exact hle
  · exact zero_le_one

/-- Any pair `(i, j)` with nonzero deactivation probability is an active `(S, I)` edge of `G`. -/
theorem edgeDeactProb_ne_zero_imp {G D : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel D.Adj]
    {σ : V → NodeState} {p dt : ℝ} {i j : V} (hne : edgeDeactProb G D σ p dt i j ≠ 0) :
    σ i = .S ∧ σ j = .I ∧ G.Adj i j ∧ ¬ D.Adj i j := by
  rw [edgeDeactProb_def] at hne
  by_contra hnot
  simp [hnot] at hne

/-- Directed edge reactivation probability for a deactivated edge `D.Adj i j`: `r * dt` for
`(R, S)` endpoints, `(r / 2) * dt` for `(R, R)` endpoints, and `0` otherwise. -/
noncomputable def edgeReactProb (D : SimpleGraph V) [DecidableRel D.Adj]
    (σ : V → NodeState) (r dt : ℝ) (i j : V) : ℝ :=
  if σ i = .R ∧ σ j = .S ∧ D.Adj i j then r * dt
  else if σ i = .R ∧ σ j = .R ∧ D.Adj i j then (r / 2) * dt
  else 0

/-- Definitional expansion of `edgeReactProb`. -/
theorem edgeReactProb_def (D : SimpleGraph V) [DecidableRel D.Adj]
    (σ : V → NodeState) (r dt : ℝ) (i j : V) :
    edgeReactProb D σ r dt i j =
      if σ i = .R ∧ σ j = .S ∧ D.Adj i j then r * dt
      else if σ i = .R ∧ σ j = .R ∧ D.Adj i j then (r / 2) * dt
      else 0 :=
  rfl

/-- Pointwise evaluation of `edgeReactProb`. -/
@[simp, grind =]
theorem edgeReactProb_apply (D : SimpleGraph V) [DecidableRel D.Adj]
    (σ : V → NodeState) (r dt : ℝ) (i j : V) :
    edgeReactProb D σ r dt i j =
      if σ i = .R ∧ σ j = .S ∧ D.Adj i j then r * dt
      else if σ i = .R ∧ σ j = .R ∧ D.Adj i j then (r / 2) * dt
      else 0 :=
  rfl

/-- Symmetry of `edgeReactProb` on `(R, R)` pairs. -/
theorem edgeReactProb_RR_symm (D : SimpleGraph V) [DecidableRel D.Adj]
    {σ : V → NodeState} (r dt : ℝ) {i j : V} (hi : σ i = .R) (hj : σ j = .R) :
    edgeReactProb D σ r dt i j = edgeReactProb D σ r dt j i := by
  simp [hi, hj, D.adj_comm]

/-- Nonnegativity of `edgeReactProb` when `0 ≤ r` and `0 ≤ dt`. -/
theorem edgeReactProb_nonneg (D : SimpleGraph V) [DecidableRel D.Adj]
    (σ : V → NodeState) {r dt : ℝ} (hr : 0 ≤ r) (hdt : 0 ≤ dt) (i j : V) :
    0 ≤ edgeReactProb D σ r dt i j := by
  rw [edgeReactProb_def]
  split_ifs
  · exact mul_nonneg hr hdt
  · exact mul_nonneg (div_nonneg hr (by norm_num)) hdt
  · exact le_rfl

/-- Upper bound `edgeReactProb ≤ 1` when `0 ≤ r`, `0 ≤ dt`, and `r * dt ≤ 1`. -/
theorem edgeReactProb_le_one (D : SimpleGraph V) [DecidableRel D.Adj]
    (σ : V → NodeState) {r dt : ℝ} (hr : 0 ≤ r) (hdt : 0 ≤ dt) (hle : r * dt ≤ 1) (i j : V) :
    edgeReactProb D σ r dt i j ≤ 1 := by
  rw [edgeReactProb_def]
  split_ifs
  · exact hle
  · have hhalf : (r / 2) * dt ≤ r * dt := by
      have : r / 2 ≤ r := by linarith
      exact mul_le_mul_of_nonneg_right this hdt
    exact hhalf.trans hle
  · exact zero_le_one

/-- Exact probability that an undirected deactivated `(R, R)` edge is reactivated by at least one
of its two directed endpoints firing independently with probability `(r / 2) * dt`:
$1 - (1 - \frac{r}{2}\Delta t)^2 = r \Delta t - (\frac{r}{2}\Delta t)^2$. -/
theorem rr_undirected_reactivation_prob (r dt : ℝ) :
    1 - (1 - (r / 2) * dt) ^ 2 = r * dt - (r / 2 * dt) ^ 2 := by
  ring

/-- Symmetrically deleting reactivated edges and adding deactivated edges contained in `G`
preserves `D ≤ G`. -/
theorem deact_react_update_le {G D deact react : SimpleGraph V}
    (hDG : D ≤ G) (hdeact : deact ≤ G) :
    (D \ react) ⊔ deact ≤ G :=
  sup_le (sdiff_le.trans hDG) hdeact

/-- Symmetrizing arbitrary directed deactivation and reactivation predicates via
`SimpleGraph.fromRel` preserves `D ≤ G` whenever deactivation triggers only on edges of `G`. -/
theorem fromRel_deact_react_le {G D : SimpleGraph V} (deactRel reactRel : V → V → Prop)
    (hDG : D ≤ G) (hdeact : ∀ i j, deactRel i j → G.Adj i j) :
    (D \ SimpleGraph.fromRel reactRel) ⊔ SimpleGraph.fromRel deactRel ≤ G := by
  refine deact_react_update_le hDG fun i j hij ↦ ?_
  rw [SimpleGraph.fromRel_adj] at hij
  rcases hij.2 with h | h
  · exact hdeact i j h
  · exact (hdeact j i h).symm

/-- Any symmetric post-step deactivated graph `D'` whose newly added edges arise solely from pairs
with nonzero deactivation probability `edgeDeactProb G D σ p dt` satisfies `D' ≤ G`. -/
theorem subgraph_of_edgeDeactProb_step {G D D' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel D.Adj] {σ : V → NodeState} {p dt : ℝ}
    (hDG : D ≤ G)
    (hstep : ∀ i j, D'.Adj i j →
      D.Adj i j ∨ edgeDeactProb G D σ p dt i j ≠ 0 ∨ edgeDeactProb G D σ p dt j i ≠ 0) :
    D' ≤ G := by
  intro i j hij
  rcases hstep i j hij with hD | hdeact | hdeact_sym
  · exact hDG hD
  · exact (edgeDeactProb_ne_zero_imp hdeact).2.2.1
  · exact (edgeDeactProb_ne_zero_imp hdeact_sym).2.2.1.symm

end EdgeTransitions

end NetworkSIRModel

/-! ### 4. Monte Carlo Relative $L^2$ Convergence Diagnostics -/

section ConvergenceDiagnostics

/-- Relative $L^2$ error diagnostic comparing two curves `J, Jbar : EuclideanSpace ℝ (Fin K)`
over `K` time steps: $\|J - \bar{J}\|_2 / \|J\|_2$. -/
noncomputable def relL2Error {K : ℕ} (J Jbar : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ‖J - Jbar‖ / ‖J‖

/-- Definitional expansion of `relL2Error`. -/
theorem relL2Error_def {K : ℕ} (J Jbar : EuclideanSpace ℝ (Fin K)) :
    relL2Error J Jbar = ‖J - Jbar‖ / ‖J‖ :=
  rfl

/-- Explicit coordinate sum-of-squares formula for the relative $L^2$ error:
$\|J - \bar{J}\|_2 / \|J\|_2 = (\sum_k (J_k - \bar{J}_k)^2)^{1/2} / (\sum_k J_k^2)^{1/2}$. -/
theorem relL2Error_eq_sqrt_sum {K : ℕ} (J Jbar : EuclideanSpace ℝ (Fin K)) :
    relL2Error J Jbar =
      Real.sqrt (∑ k : Fin K, (J k - Jbar k) ^ 2) / Real.sqrt (∑ k : Fin K, (J k) ^ 2) := by
  rw [relL2Error_def, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The relative $L^2$ error is always nonnegative. -/
theorem relL2Error_nonneg {K : ℕ} (J Jbar : EuclideanSpace ℝ (Fin K)) :
    0 ≤ relL2Error J Jbar :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The relative $L^2$ error of any curve with itself is `0`. -/
@[simp]
theorem relL2Error_self {K : ℕ} (J : EuclideanSpace ℝ (Fin K)) :
    relL2Error J J = 0 := by
  simp [relL2Error_def]

/-- For a nonzero reference curve `J ≠ 0`, `relL2Error J Jbar = 0` iff `Jbar = J`. -/
theorem relL2Error_eq_zero_iff {K : ℕ} {J Jbar : EuclideanSpace ℝ (Fin K)} (hJ : J ≠ 0) :
    relL2Error J Jbar = 0 ↔ Jbar = J := by
  rw [relL2Error_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero,
    or_iff_left hJ, eq_comm]

/-- Positive homogeneity (scale invariance) of the relative $L^2$ error for a nonzero reference
curve `J ≠ 0` under nonzero scalar multiplication `c ≠ 0`. -/
theorem relL2Error_smul {K : ℕ} {c : ℝ} (hc : c ≠ 0) {J : EuclideanSpace ℝ (Fin K)} (hJ : J ≠ 0)
    (Jbar : EuclideanSpace ℝ (Fin K)) :
    relL2Error (c • J) (c • Jbar) = relL2Error J Jbar := by
  have hnorm_J : ‖J‖ ≠ 0 := norm_ne_zero_iff.mpr hJ
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [relL2Error_def, relL2Error_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs]
  field_simp [hnorm_J, hc_abs]

/-- Weighted triangle inequality chaining two relative $L^2$ error diagnostics across nonzero
reference curves `J ≠ 0` and `Jbar ≠ 0`. -/
theorem relL2Error_triangle {K : ℕ} {J Jbar : EuclideanSpace ℝ (Fin K)} (hJ : J ≠ 0)
    (hJbar : Jbar ≠ 0) (L : EuclideanSpace ℝ (Fin K)) :
    relL2Error J L ≤ relL2Error J Jbar + (‖Jbar‖ / ‖J‖) * relL2Error Jbar L := by
  rw [relL2Error_def, relL2Error_def, relL2Error_def]
  have hnorm_J : 0 < ‖J‖ := norm_pos_iff.mpr hJ
  have hnorm_Jbar : ‖Jbar‖ ≠ 0 := norm_ne_zero_iff.mpr hJbar
  have hprod : (‖Jbar‖ / ‖J‖) * (‖Jbar - L‖ / ‖Jbar‖) = ‖Jbar - L‖ / ‖J‖ := by
    field_simp [hnorm_J.ne', hnorm_Jbar]
  rw [hprod, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub J Jbar L) hnorm_J.le

end ConvergenceDiagnostics

end Papers.arxiv_2107_10940
