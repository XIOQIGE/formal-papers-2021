module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heterogeneous Random Hypergraph Models, Hypothesis Testing Risk, and Rate Functions

This module formalizes the foundational probability models, hypergraph carriers, testing risk
functional, and Kullback–Leibler rate function from Section 1 and Section 2 of Mingao Yuan and
Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`):

1. **Hyperedges, sample space, and bridge to `TauCeti.UniformHypergraph`**:
   - `Hyperedge m N`: `m`-element vertex subsets `{e : Finset (Fin N) // e.card = m}` on `[N]`
     with cardinality `N.choose m` (`card_hyperedge`).
   - `HypergraphSample m N`: edge-indicator configurations `Hyperedge m N → ℕ`, bridged to
     `TauCeti.UniformHypergraph m (Fin N)` via `toUniformHypergraph` and to the `m`-dimensional
     `0`–`1` symmetric adjacency array $A \in (\{0, 1\}^N)^{\otimes m}$ via `adjacencyTensor`,
     together with no-self-loop (`adjacencyTensor_eq_zero_of_not_injective`) and permutation
     symmetry (`adjacencyTensor_comp_equiv`) properties.
2. **Subhypergraph edge sets and edge counts $A_D$**:
   - `subHyperedges m D`: `m`-uniform hyperedges contained in a vertex subset `D : Finset (Fin N)`,
     with cardinality `D.card.choose m` (`card_subHyperedges`).
   - `subEdgeCount D ω`: subhypergraph edge count $A_D = \sum_{e \subseteq D} \omega(e)$, together
     with the exact factorial relation
     $\sum_{i_1, \dots, i_m \in D} A_{i_1 \dots i_m} = m! \, |\{e \in \mathcal{E}(\omega) :
       e \subseteq D\}|$
     (`sum_adjacencyTensor_eq_factorial_mul_card_edges_filter`).
3. **Heterogeneous Erdős–Rényi null model $\mathcal{H}_m(N, p)$ and planted dense subhypergraph
   model $\mathcal{H}_m(N, p; n, \rho_S)$**:
   - `nullMeasure p`: product measure $\bigotimes_e \mathrm{Ber}(p_e)$ on `HypergraphSample m N`
     with coordinate independence (`iIndepFun_eval_nullMeasure`) and marginal success/failure
     probabilities (`nullMeasure_real_eval_eq_one`, `nullMeasure_real_eval_eq_zero`).
   - `plantedProb p S ρ` and `plantedMeasure p S ρ`: heterogeneous alternative product measure
     enhancing edge probabilities within `S` by factor `ρ`, with coordinate independence and
     piecewise marginal evaluation (`plantedMeasure_real_eval_eq_one`).
4. **Expected edge counts $\mathbb{E}_0[A_D]$, $\mathbb{E}_S[A_D]$, edge rate $\mu_{D, m}$, and
   Chernoff tail bounds**:
   - `nullExpectedEdges p D` and `edgeRate p D`: null expected subhypergraph edge count
     $\mathbb{E}_0[A_D] = \sum_{e \subseteq D} p_e$ and normalized edge rate
     $\mu_{D, m} = \mathbb{E}_0[A_D] / \binom{|D|}{m}$, together with Bochner integral identities
     under $\mathbb{P}_0$ (`integral_subEdgeCount_nullMeasure`) and $\mathbb{P}_S$
     (`integral_subEdgeCount_plantedMeasure_of_subset`) and multiplicative Chernoff tail bounds.
5. **Hypothesis testing risk $\phi_N(T)$, asymptotic power, and asymptotic powerlessness**:
   - `maxTypeIIError p n ρ T` and `testRisk p n ρ T`: worst-case Type II error
     $\max_{|S| = n} \mathbb{P}_S(T = 0)$ (with finite-attainment theorem
     `exists_card_eq_and_plantedMeasure_eq_maxTypeIIError`) and total testing risk
     $\phi_N(T) = \mathbb{P}_0(T = 1) + \max_{|S| = n} \mathbb{P}_S(T = 0)$.
   - `IsAsymptoticallyPowerful` ($\phi_N(T) \to 0$) and `IsAsymptoticallyPowerless`
     ($\phi_N(T) \to 1$).
6. **Kullback–Leibler rate function $h(x) = (x + 1)\log(x + 1) - x$ and analytic inequalities**:
   - `klRate`: wrapper around `ProbabilityTheory.bennettRate` with strict monotonicity and
     bijectivity on $[0, \infty)$ (`strictMonoOn_klRate_Ici`, `existsUnique_nonneg_klRate_eq`),
     upper quadratic bound $h(x) \le x^2$ (`klRate_le_sq`), second-moment KL domination
     $2u^2 < h((1 + u)^2 - 1)$ for $u > 0$ (`two_mul_sq_lt_klRate_sq_sub_one`), and perspective
     monotonicity $a h([x/a - 1]_+) \le b h([x/b - 1]_+)$ for $0 < b \le a$ and $x \ge 0$
     (`antitoneOn_mul_klRate_posPart_div_sub_one`).

## Main declarations

- `Papers.arxiv_2104_04047.Hyperedge`,
  `Papers.arxiv_2104_04047.HypergraphSample`,
  `Papers.arxiv_2104_04047.toUniformHypergraph`,
  `Papers.arxiv_2104_04047.adjacencyTensor`: hyperedges, sample configurations, bridge to
  `TauCeti.UniformHypergraph`, and `m`-dimensional adjacency tensor.
- `Papers.arxiv_2104_04047.subHyperedges`,
  `Papers.arxiv_2104_04047.subEdgeCount`,
  `Papers.arxiv_2104_04047.sum_adjacencyTensor_eq_factorial_mul_card_edges_filter`:
  subhypergraph edge sets, edge counts $A_D$, and ordered-tuple tensor sum identity.
- `Papers.arxiv_2104_04047.nullMeasure`,
  `Papers.arxiv_2104_04047.plantedProb`,
  `Papers.arxiv_2104_04047.plantedMeasure`: heterogeneous null and planted dense subhypergraph
  probability measures $\mathbb{P}_0$ and $\mathbb{P}_S$.
- `Papers.arxiv_2104_04047.nullExpectedEdges`,
  `Papers.arxiv_2104_04047.edgeRate`,
  `Papers.arxiv_2104_04047.integral_subEdgeCount_nullMeasure`,
  `Papers.arxiv_2104_04047.integral_subEdgeCount_plantedMeasure_of_subset`: expected edge
  counts $\mathbb{E}_0[A_D]$, $\mathbb{E}_S[A_D]$, and edge rate $\mu_{D, m}$.
- `Papers.arxiv_2104_04047.maxTypeIIError`,
  `Papers.arxiv_2104_04047.testRisk`,
  `Papers.arxiv_2104_04047.IsAsymptoticallyPowerful`,
  `Papers.arxiv_2104_04047.IsAsymptoticallyPowerless`: testing risk $\phi_N(T)$ and asymptotic
  testing predicates.
- `Papers.arxiv_2104_04047.klRate`,
  `Papers.arxiv_2104_04047.klRate_le_sq`,
  `Papers.arxiv_2104_04047.existsUnique_nonneg_klRate_eq`,
  `Papers.arxiv_2104_04047.two_mul_sq_lt_klRate_sq_sub_one`,
  `Papers.arxiv_2104_04047.antitoneOn_mul_klRate_posPart_div_sub_one`: Kullback–Leibler rate
  function $h(x)$ and analytic properties.

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:151–158`): `Hyperedge`, `card_hyperedge`, `HypergraphSample`,
    `toUniformHypergraph`, `mem_edges_toUniformHypergraph_iff`, `adjacencyTensor`,
    `adjacencyTensor_eq_one_iff`, `adjacencyTensor_eq_zero_of_not_injective`,
    `adjacencyTensor_comp_equiv`.
  - Section 1 (`main.tex:158–181`, Eqs. (1), (2), (3)): `nullMeasure`,
    `iIndepFun_eval_nullMeasure`, `nullMeasure_real_eval_eq_one`, `nullMeasure_real_eval_eq_zero`,
    `plantedProb`, `plantedMeasure`, `iIndepFun_eval_plantedMeasure`,
    `plantedMeasure_real_eval_eq_one`.
  - Section 1 (`main.tex:187–194`): `maxTypeIIError`, `testRisk`,
    `exists_card_eq_and_plantedMeasure_eq_maxTypeIIError`, `IsAsymptoticallyPowerful`,
    `IsAsymptoticallyPowerless`.
  - Section 2 (`main.tex:218–223`): `subHyperedges`, `card_subHyperedges`,
    `subEdgeCount`, `sum_adjacencyTensor_eq_factorial_mul_card_edges_filter`, `nullExpectedEdges`,
    `integral_subEdgeCount_nullMeasure`, `integral_subEdgeCount_plantedMeasure_of_subset`,
    `edgeRate`, `klRate`.
  - Section 3 & Section 4 (lines 451, 509, 550–560): `antitoneOn_mul_klRate_posPart_div_sub_one`,
    `klRate_le_sq`, `existsUnique_nonneg_klRate_eq`, `two_mul_sq_lt_klRate_sq_sub_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

/-! ### 1. Hyperedges, sample space, and bridge to `TauCeti.UniformHypergraph` -/

section HypergraphCarrier

/-- An undirected `m`-uniform hyperedge on the vertex set `[N] = Fin N`, represented as an
`m`-element finite subset of `Fin N`. -/
@[nolint defsWithUnderscore]
abbrev Hyperedge (m N : ℕ) : Type :=
  {e : Finset (Fin N) // e.card = m}

/-- Every `e : Hyperedge m N` has vertex cardinality `m`. -/
@[simp, grind =]
theorem card_coe_hyperedge {m N : ℕ} (e : Hyperedge m N) :
    (e : Finset (Fin N)).card = m :=
  e.2

/-- The number of `m`-uniform hyperedges on `N` vertices is `N.choose m`. -/
theorem card_hyperedge (m N : ℕ) :
    Fintype.card (Hyperedge m N) = N.choose m := by
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ : Finset (Finset (Fin N))).filter (fun e ↦ e.card = m) =
        (Finset.univ : Finset (Fin N)).powersetCard m := by
    ext e
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Sample space of edge-indicator configurations on `m`-uniform hyperedges over `Fin N`. Under
Bernoulli product measures each coordinate takes values in `{0, 1} ⊆ ℕ`. -/
@[nolint defsWithUnderscore]
abbrev HypergraphSample (m N : ℕ) : Type :=
  Hyperedge m N → ℕ

/-- Bridge from an edge-indicator sample `ω : HypergraphSample m N` to `TauCeti.UniformHypergraph`:
the active edges are the `m`-subsets `e` with `ω e = 1`. -/
@[nolint defsWithUnderscore]
def toUniformHypergraph {m N : ℕ} (ω : HypergraphSample m N) :
    TauCeti.UniformHypergraph m (Fin N) where
  edges := (Finset.univ.filter fun e : Hyperedge m N ↦ ω e = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩
  edge_card := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    exact e'.2

/-- A vertex subset `e : Finset (Fin N)` is an edge of `toUniformHypergraph ω` if and only if
`e.card = m` and `ω ⟨e, h⟩ = 1`. -/
@[simp, grind =]
theorem mem_edges_toUniformHypergraph_iff {m N : ℕ} (ω : HypergraphSample m N)
    (e : Finset (Fin N)) :
    e ∈ (toUniformHypergraph ω).edges ↔ ∃ h : e.card = m, ω ⟨e, h⟩ = 1 := by
  simp [toUniformHypergraph]

/-- For `e : Hyperedge m N`, its underlying vertex finset belongs to `(toUniformHypergraph ω).edges`
if and only if `ω e = 1`. -/
@[grind =]
theorem coe_mem_edges_toUniformHypergraph_iff {m N : ℕ} (ω : HypergraphSample m N)
    (e : Hyperedge m N) :
    (e : Finset (Fin N)) ∈ (toUniformHypergraph ω).edges ↔ ω e = 1 := by
  simp [mem_edges_toUniformHypergraph_iff, e.2]

/-- The `m`-dimensional `0`–`1` symmetric adjacency tensor $A_{i_1 \dots i_m}$ associated to a
hypergraph sample `ω`: equal to `1` when `{i_1, ..., i_m}` has `m` distinct vertices and
`ω ⟨{i_1, ..., i_m}, h⟩ = 1`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
def adjacencyTensor {m N : ℕ} (ω : HypergraphSample m N) (idx : Fin m → Fin N) : ℕ :=
  if h : (Finset.univ.image idx).card = m then
    if ω ⟨Finset.univ.image idx, h⟩ = 1 then 1 else 0
  else 0

/-- Definitional unfolding of `adjacencyTensor`. -/
theorem adjacencyTensor_def {m N : ℕ} (ω : HypergraphSample m N) (idx : Fin m → Fin N) :
    adjacencyTensor ω idx =
      if h : (Finset.univ.image idx).card = m then
        if ω ⟨Finset.univ.image idx, h⟩ = 1 then 1 else 0
      else 0 := by
  rfl

/-- Every entry of `adjacencyTensor` is either `0` or `1`. -/
theorem adjacencyTensor_eq_zero_or_one {m N : ℕ} (ω : HypergraphSample m N)
    (idx : Fin m → Fin N) :
    adjacencyTensor ω idx = 0 ∨ adjacencyTensor ω idx = 1 := by
  rw [adjacencyTensor_def]
  split_ifs <;> simp

/-- Every entry of `adjacencyTensor` is at most `1`. -/
theorem adjacencyTensor_le_one {m N : ℕ} (ω : HypergraphSample m N) (idx : Fin m → Fin N) :
    adjacencyTensor ω idx ≤ 1 := by
  rcases adjacencyTensor_eq_zero_or_one ω idx with h | h <;> omega

/-- $A_{i_1 \dots i_m} = 1$ if and only if $\{i_1, \dots, i_m\} \in \mathcal{E}(\omega)$. -/
@[simp, grind =]
theorem adjacencyTensor_eq_one_iff {m N : ℕ} (ω : HypergraphSample m N)
    (idx : Fin m → Fin N) :
    adjacencyTensor ω idx = 1 ↔ Finset.univ.image idx ∈ (toUniformHypergraph ω).edges := by
  rw [adjacencyTensor_def, mem_edges_toUniformHypergraph_iff]
  split_ifs with h1 h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1]

/-- $A_{i_1 \dots i_m} = 0$ if and only if $\{i_1, \dots, i_m\} \notin \mathcal{E}(\omega)$. -/
@[simp, grind =]
theorem adjacencyTensor_eq_zero_iff {m N : ℕ} (ω : HypergraphSample m N)
    (idx : Fin m → Fin N) :
    adjacencyTensor ω idx = 0 ↔ Finset.univ.image idx ∉ (toUniformHypergraph ω).edges := by
  rw [← adjacencyTensor_eq_one_iff]
  rcases adjacencyTensor_eq_zero_or_one ω idx with h | h <;> simp [h]

private lemma card_image_univ_eq_iff_injective {m N : ℕ} (idx : Fin m → Fin N) :
    (Finset.univ.image idx).card = m ↔ Function.Injective idx := by
  simpa [Set.injOn_univ] using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin m))) (f := idx))

/-- **No self-loops in the adjacency tensor**: if the index tuple `idx : Fin m → Fin N` has
repeated vertices (`¬ Function.Injective idx`), then `adjacencyTensor ω idx = 0`. -/
theorem adjacencyTensor_eq_zero_of_not_injective {m N : ℕ} (ω : HypergraphSample m N)
    {idx : Fin m → Fin N} (h : ¬ Function.Injective idx) :
    adjacencyTensor ω idx = 0 := by
  have hcard : (Finset.univ.image idx).card ≠ m :=
    mt (card_image_univ_eq_iff_injective idx).mp h
  rw [adjacencyTensor_def]
  split_ifs with h1
  · exact absurd h1 hcard
  · rfl
  · rfl

/-- **Permutation symmetry of the adjacency tensor**: permuting the `m` indices by any
`τ : Equiv.Perm (Fin m)` leaves `adjacencyTensor ω` invariant. -/
theorem adjacencyTensor_comp_equiv {m N : ℕ} (ω : HypergraphSample m N)
    (idx : Fin m → Fin N) (τ : Equiv.Perm (Fin m)) :
    adjacencyTensor ω (idx ∘ τ) = adjacencyTensor ω idx := by
  have himg : Finset.univ.image (idx ∘ τ) = Finset.univ.image idx := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact (τ.surjective.exists (p := fun a ↦ idx a = v)).symm
  rcases adjacencyTensor_eq_zero_or_one ω idx with h0 | h1
  · rw [h0, adjacencyTensor_eq_zero_iff, himg]
    exact (adjacencyTensor_eq_zero_iff ω idx).mp h0
  · rw [h1, adjacencyTensor_eq_one_iff, himg]
    exact (adjacencyTensor_eq_one_iff ω idx).mp h1

end HypergraphCarrier

/-! ### 2. Subhypergraph edge sets and edge counts $A_D$ -/

section SubhypergraphCounts

/-- The finset of `m`-uniform hyperedges whose vertices are contained in `D : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
def subHyperedges (m : ℕ) {N : ℕ} (D : Finset (Fin N)) : Finset (Hyperedge m N) :=
  Finset.univ.filter fun e ↦ (e : Finset (Fin N)) ⊆ D

/-- A hyperedge `e` belongs to `subHyperedges m D` if and only if `(e : Finset (Fin N)) ⊆ D`. -/
@[simp, grind =]
theorem mem_subHyperedges_iff {m N : ℕ} {D : Finset (Fin N)} {e : Hyperedge m N} :
    e ∈ subHyperedges m D ↔ (e : Finset (Fin N)) ⊆ D := by
  simp [subHyperedges]

/-- On the full vertex set `Finset.univ`, `subHyperedges m Finset.univ` is `Finset.univ`. -/
@[simp]
theorem subHyperedges_univ (m N : ℕ) :
    subHyperedges m (Finset.univ : Finset (Fin N)) = Finset.univ := by
  ext e
  simp

/-- Monotonicity of `subHyperedges` with respect to vertex subset inclusion. -/
theorem subHyperedges_mono {m N : ℕ} {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    subHyperedges m D₁ ⊆ subHyperedges m D₂ :=
  fun _ he ↦ mem_subHyperedges_iff.mpr ((mem_subHyperedges_iff.mp he).trans h)

/-- Mapping `subHyperedges m D` to `Finset (Fin N)` yields `D.powersetCard m`. -/
theorem map_val_subHyperedges (m : ℕ) {N : ℕ} (D : Finset (Fin N)) :
    (subHyperedges m D).map ⟨Subtype.val, Subtype.val_injective⟩ = D.powersetCard m := by
  ext e
  simp only [Finset.mem_map, mem_subHyperedges_iff, Function.Embedding.coeFn_mk,
    Subtype.exists, Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, haD, rfl⟩
    exact ⟨haD, ha⟩
  · rintro ⟨heD, he⟩
    exact ⟨e, he, heD, rfl⟩

/-- The number of `m`-uniform hyperedges contained in `D` is `D.card.choose m` ($|D|^{(m)}$). -/
theorem card_subHyperedges (m : ℕ) {N : ℕ} (D : Finset (Fin N)) :
    (subHyperedges m D).card = D.card.choose m := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, map_val_subHyperedges,
    Finset.card_powersetCard]

/-- When `D.card < m`, `subHyperedges m D` is empty. -/
theorem subHyperedges_eq_empty_of_card_lt {m N : ℕ} {D : Finset (Fin N)} (hD : D.card < m) :
    subHyperedges m D = ∅ := by
  rw [← Finset.card_eq_zero, card_subHyperedges, Nat.choose_eq_zero_of_lt hD]

/-- Real-valued subhypergraph edge count $A_D(\omega) = \sum_{e \subseteq D} \omega(e)$ on a vertex
subset `D : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
def subEdgeCount {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) : ℝ :=
  ∑ e ∈ subHyperedges m D, (ω e : ℝ)

/-- Definitional unfolding of `subEdgeCount`. -/
theorem subEdgeCount_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    subEdgeCount D ω = ∑ e ∈ subHyperedges m D, (ω e : ℝ) := by
  rfl

/-- `subEdgeCount D ω` is always nonnegative. -/
theorem subEdgeCount_nonneg {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    0 ≤ subEdgeCount D ω :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- When `D.card < m`, `subEdgeCount D ω = 0`. -/
theorem subEdgeCount_eq_zero_of_card_lt {m N : ℕ} {D : Finset (Fin N)} (hD : D.card < m)
    (ω : HypergraphSample m N) :
    subEdgeCount D ω = 0 := by
  simp [subEdgeCount_def, subHyperedges_eq_empty_of_card_lt hD]

/-- The active edges of `toUniformHypergraph ω` contained in `D` are the image of
`{e ∈ subHyperedges m D | ω e = 1}` under `Subtype.val`. -/
theorem filter_edges_toUniformHypergraph_eq_map {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) :
    (toUniformHypergraph ω).edges.filter (· ⊆ D) =
      ((subHyperedges m D).filter fun e ↦ ω e = 1).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e
  simp only [Finset.mem_filter, mem_edges_toUniformHypergraph_iff, Finset.mem_map,
    mem_subHyperedges_iff, Function.Embedding.coeFn_mk, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨he, hω⟩, heD⟩
    exact ⟨e, he, ⟨heD, hω⟩, rfl⟩
  · rintro ⟨a, ha, ⟨haD, hω⟩, rfl⟩
    exact ⟨⟨ha, hω⟩, haD⟩

/-- When `ω e ∈ {0, 1}` for all `e ∈ subHyperedges m D`, `subEdgeCount D ω` equals the cardinality
of `(toUniformHypergraph ω).edges.filter (· ⊆ D)`. -/
theorem subEdgeCount_eq_card_edges_filter {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N)
    (hω : ∀ e ∈ subHyperedges m D, ω e ∈ ({0, 1} : Set ℕ)) :
    subEdgeCount D ω = (((toUniformHypergraph ω).edges.filter (· ⊆ D)).card : ℝ) := by
  rw [filter_edges_toUniformHypergraph_eq_map, Finset.card_map, subEdgeCount_def,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases hω e he with h0 | h1
  · simp [h0]
  · simp [Set.mem_singleton_iff.mp h1]

private lemma card_piFinset_filter_image_eq_factorial {m N : ℕ} (D e : Finset (Fin N))
    (heD : e ⊆ D) (he : e.card = m) :
    ((Fintype.piFinset fun _ : Fin m ↦ D).filter
      fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e).card = m.factorial := by
  let F := (Fintype.piFinset fun _ : Fin m ↦ D).filter
    fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e
  change F.card = m.factorial
  rw [← Fintype.card_coe]
  have hbij : ∀ idx : F, Function.Bijective (fun i : Fin m ↦ (⟨idx.1 i, by
      have himg : Finset.univ.image idx.1 = e := (Finset.mem_filter.mp idx.2).2
      rw [← himg]
      exact Finset.mem_image_of_mem idx.1 (Finset.mem_univ i)⟩ : e)) := by
    intro idx
    have himg : Finset.univ.image idx.1 = e := (Finset.mem_filter.mp idx.2).2
    have hinj : Function.Injective idx.1 :=
      (card_image_univ_eq_iff_injective idx.1).mp (Eq.symm himg ▸ he)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ hinj (Subtype.ext_iff.mp hij), ?_⟩
    rw [Fintype.card_fin, Fintype.card_coe, he]
  let toEquiv : F → (Fin m ≃ e) := fun idx ↦ Equiv.ofBijective _ (hbij idx)
  let ofEquiv : (Fin m ≃ e) → F := fun τ ↦
    ⟨fun i ↦ (τ i : Fin N), by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ heD (τ i).2, ?_⟩
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun hv ↦ ?_⟩
      refine ⟨Equiv.symm τ ⟨v, hv⟩, ?_⟩
      simp⟩
  have hEquiv : F ≃ (Fin m ≃ e) :=
    { toFun := toEquiv
      invFun := ofEquiv
      left_inv := fun idx ↦ by
        ext i
        simp [toEquiv, ofEquiv]
      right_inv := fun τ ↦ by
        ext i
        simp [toEquiv, ofEquiv] }
  have hev : e ≃ Fin m :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, he, Fintype.card_fin])
  calc
    Fintype.card F = Fintype.card (Fin m ≃ e) := Fintype.card_congr hEquiv
    _ = Fintype.card (Equiv.Perm (Fin m)) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) hev)
    _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **Ordered-tuple tensor sum formula**: summing the `0`–`1` adjacency tensor $A_{i_1 \dots i_m}$
over all ordered tuples $(i_1, \dots, i_m) \in D^m$ counts each `m`-uniform edge inside `D`
with multiplicity `m!`. -/
theorem sum_adjacencyTensor_eq_factorial_mul_card_edges_filter {m N : ℕ}
    (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    (∑ idx ∈ Fintype.piFinset (fun _ : Fin m ↦ D), adjacencyTensor ω idx) =
      m.factorial * ((toUniformHypergraph ω).edges.filter (· ⊆ D)).card := by
  let E := (toUniformHypergraph ω).edges.filter (· ⊆ D)
  let P := Fintype.piFinset (fun _ : Fin m ↦ D)
  have hterm : ∀ idx ∈ P,
      adjacencyTensor ω idx = if Finset.univ.image idx ∈ E then 1 else 0 := by
    intro idx hidx
    have himgD : Finset.univ.image idx ⊆ D := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (Fintype.mem_piFinset.mp hidx) i
    rcases adjacencyTensor_eq_zero_or_one ω idx with h0 | h1
    · have hnot : Finset.univ.image idx ∉ (toUniformHypergraph ω).edges :=
        (adjacencyTensor_eq_zero_iff ω idx).mp h0
      have hnotE : Finset.univ.image idx ∉ E := fun hE ↦ hnot (Finset.mem_filter.mp hE).1
      rw [h0]
      split_ifs
      rfl
    · have hmem : Finset.univ.image idx ∈ (toUniformHypergraph ω).edges :=
        (adjacencyTensor_eq_one_iff ω idx).mp h1
      have hmemE : Finset.univ.image idx ∈ E := Finset.mem_filter.mpr ⟨hmem, himgD⟩
      rw [h1]
      split_ifs
      rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
  have hfiber := @Finset.card_eq_sum_card_fiberwise _ _ _
    (fun idx : Fin m → Fin N ↦ Finset.univ.image idx)
    (P.filter fun idx ↦ Finset.univ.image idx ∈ E) E
    (fun idx hidx ↦ (Finset.mem_filter.mp hidx).2)
  rw [hfiber]
  have hinner : ∀ e ∈ E,
      ((P.filter fun idx ↦ Finset.univ.image idx ∈ E).filter
        fun idx ↦ Finset.univ.image idx = e).card = m.factorial := by
    intro e heE
    have hfilter_eq :
        ((P.filter fun idx ↦ Finset.univ.image idx ∈ E).filter
          fun idx ↦ Finset.univ.image idx = e) =
        (P.filter fun idx ↦ Finset.univ.image idx = e) := by
      ext idx
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hP, _⟩, heq⟩ ↦ ⟨hP, heq⟩, fun ⟨hP, heq⟩ ↦ ⟨⟨hP, heq ▸ heE⟩, heq⟩⟩
    rw [hfilter_eq]
    have heD : e ⊆ D := (Finset.mem_filter.mp heE).2
    have he_card : e.card = m :=
      (toUniformHypergraph ω).edge_card e (Finset.mem_filter.mp heE).1
    exact card_piFinset_filter_image_eq_factorial D e heD he_card
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- When `ω e ∈ {0, 1}` for all `e ∈ subHyperedges m D`, the real-cast sum of
`adjacencyTensor ω idx` over `idx ∈ D^m` equals `(m.factorial : ℝ) * subEdgeCount D ω`. -/
theorem sum_cast_adjacencyTensor_eq_factorial_mul_subEdgeCount {m N : ℕ}
    (D : Finset (Fin N)) (ω : HypergraphSample m N)
    (hω : ∀ e ∈ subHyperedges m D, ω e ∈ ({0, 1} : Set ℕ)) :
    (∑ idx ∈ Fintype.piFinset (fun _ : Fin m ↦ D), (adjacencyTensor ω idx : ℝ)) =
      (m.factorial : ℝ) * subEdgeCount D ω := by
  rw [subEdgeCount_eq_card_edges_filter D ω hω]
  exact_mod_cast sum_adjacencyTensor_eq_factorial_mul_card_edges_filter D ω

end SubhypergraphCounts

/-! ### 3. Heterogeneous Erdős–Rényi null model and planted model -/

section ProbabilityModels

/-- The heterogeneous Erdős–Rényi null probability measure $\mathbb{P}_0$ on
`HypergraphSample m N` for the model $\mathcal{H}_m(N, p)$, given by the product of independent
Bernoulli laws $\mathrm{Ber}(p_e)$ over all `e : Hyperedge m N`. -/
@[nolint defsWithUnderscore]
noncomputable def nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval) :
    Measure (HypergraphSample m N) :=
  Measure.pi fun e ↦ Ber((1 : ℕ), 0, p e)

/-- `nullMeasure p` is a probability measure on `HypergraphSample m N`. -/
instance {m N : ℕ} (p : Hyperedge m N → unitInterval) :
    IsProbabilityMeasure (nullMeasure p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun e ↦ Ber((1 : ℕ), 0, p e)))

/-- Under `nullMeasure p`, the edge indicators `(e, ω) ↦ ω e` are mutually independent. -/
theorem iIndepFun_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval) :
    iIndepFun (fun (e : Hyperedge m N) (ω : HypergraphSample m N) ↦ ω e) (nullMeasure p) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under `nullMeasure p`, the real-cast edge indicators `(e, ω) ↦ (ω e : ℝ)` are mutually
independent. -/
theorem iIndepFun_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval) :
    iIndepFun (fun (e : Hyperedge m N) (ω : HypergraphSample m N) ↦ (ω e : ℝ))
      (nullMeasure p) := by
  simpa [Function.comp_def] using
    (iIndepFun_eval_nullMeasure p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

/-- Under `nullMeasure p`, each edge coordinate `ω ↦ ω e` has law `Ber((1 : ℕ), 0, p e)`. -/
theorem hasLaw_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    HasLaw (fun ω : HypergraphSample m N ↦ ω e) Ber((1 : ℕ), 0, p e) (nullMeasure p) :=
  (measurePreserving_eval (fun e' : Hyperedge m N ↦ Ber((1 : ℕ), 0, p e')) e).hasLaw

/-- Under `nullMeasure p`, each real-cast edge coordinate `ω ↦ (ω e : ℝ)` has law
`Ber((1 : ℝ), 0, p e)`. -/
theorem hasLaw_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    HasLaw (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) Ber((1 : ℝ), 0, p e) (nullMeasure p) :=
  TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p e

/-- Under the null hypothesis $H_0$, $\mathbb{P}_0(A_e = 1) = p_e$. -/
@[simp]
theorem nullMeasure_real_eval_eq_one {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    (nullMeasure p).real {ω | ω e = 1} = (p e : ℝ) :=
  measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_nullMeasure p e)

/-- Under the null hypothesis $H_0$, $\mathbb{P}_0(A_e = 0) = 1 - p_e$. -/
@[simp]
theorem nullMeasure_real_eval_eq_zero {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    (nullMeasure p).real {ω | ω e = 0} = 1 - (p e : ℝ) :=
  measureReal_eq_zero_of_hasLaw_bernoulliMeasure (hasLaw_eval_nullMeasure p e)

/-- Edge probability profile for the planted dense subhypergraph model
$\mathcal{H}_m(N, p; n, \rho_S)$ with planted vertex set `S : Finset (Fin N)` and multiplier
`ρ : ℝ`: equal to `ρ * p_e` (clamped to `[0, 1]`) when `e ⊆ S`, and `p_e` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def plantedProb {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) (e : Hyperedge m N) : unitInterval :=
  if (e : Finset (Fin N)) ⊆ S then
    ⟨max 0 (min (ρ * (p e : ℝ)) 1),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  else
    p e

/-- Outside the planted vertex set `S`, `plantedProb p S ρ e` equals `p e`. -/
@[simp]
theorem plantedProb_of_not_subset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) {e : Hyperedge m N} (he : ¬ (e : Finset (Fin N)) ⊆ S) :
    plantedProb p S ρ e = p e := by
  unfold plantedProb
  split_ifs
  rfl

/-- Outside the planted vertex set `S`, `(plantedProb p S ρ e : ℝ) = (p e : ℝ)`. -/
@[grind =]
theorem coe_plantedProb_of_not_subset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) {e : Hyperedge m N} (he : ¬ (e : Finset (Fin N)) ⊆ S) :
    (plantedProb p S ρ e : ℝ) = (p e : ℝ) := by
  rw [plantedProb_of_not_subset p S ρ he]

/-- Inside the planted vertex set `S`, whenever `0 ≤ ρ` and `ρ * (p e : ℝ) ≤ 1`,
`(plantedProb p S ρ e : ℝ) = ρ * (p e : ℝ)`. -/
theorem coe_plantedProb_of_subset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) {e : Hyperedge m N} (he : (e : Finset (Fin N)) ⊆ S)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ * (p e : ℝ) ≤ 1) :
    (plantedProb p S ρ e : ℝ) = ρ * (p e : ℝ) := by
  have hnonneg : 0 ≤ ρ * (p e : ℝ) := mul_nonneg hρ0 (unitInterval.nonneg (p e))
  unfold plantedProb
  split_ifs
  change max 0 (min (ρ * (p e : ℝ)) 1) = ρ * (p e : ℝ)
  rw [min_eq_left hρ1, max_eq_right hnonneg]

/-- At multiplier `ρ = 1`, `plantedProb p S 1` coincides with the null profile `p`. -/
@[simp]
theorem plantedProb_one {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) :
    plantedProb p S 1 = p := by
  ext e
  by_cases he : (e : Finset (Fin N)) ⊆ S
  · rw [coe_plantedProb_of_subset p S 1 he zero_le_one (by simpa using unitInterval.le_one (p e)),
      one_mul]
  · rw [coe_plantedProb_of_not_subset p S 1 he]

/-- The alternative probability measure $\mathbb{P}_S$ on `HypergraphSample m N` for the planted
dense subhypergraph model $\mathcal{H}_m(N, p; n, \rho_S)$ with planted vertex set `S` and
enhancement parameter `ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) : Measure (HypergraphSample m N) :=
  nullMeasure (plantedProb p S ρ)

/-- `plantedMeasure p S ρ` is a probability measure on `HypergraphSample m N`. -/
instance {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ) :
    IsProbabilityMeasure (plantedMeasure p S ρ) := by
  unfold plantedMeasure
  infer_instance

/-- At multiplier `ρ = 1`, `plantedMeasure p S 1` equals `nullMeasure p`. -/
@[simp]
theorem plantedMeasure_one {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) :
    plantedMeasure p S 1 = nullMeasure p := by
  simp [plantedMeasure]

/-- Under `plantedMeasure p S ρ`, the edge indicators `(e, ω) ↦ ω e` are mutually independent. -/
theorem iIndepFun_eval_plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) :
    iIndepFun (fun (e : Hyperedge m N) (ω : HypergraphSample m N) ↦ ω e)
      (plantedMeasure p S ρ) :=
  iIndepFun_eval_nullMeasure (plantedProb p S ρ)

/-- Under `plantedMeasure p S ρ`, the real-cast edge indicators `(e, ω) ↦ (ω e : ℝ)` are mutually
independent. -/
theorem iIndepFun_cast_eval_plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) :
    iIndepFun (fun (e : Hyperedge m N) (ω : HypergraphSample m N) ↦ (ω e : ℝ))
      (plantedMeasure p S ρ) :=
  iIndepFun_cast_eval_nullMeasure (plantedProb p S ρ)

/-- Under `plantedMeasure p S ρ`, each edge coordinate `ω ↦ ω e` has law
`Ber((1 : ℕ), 0, plantedProb p S ρ e)`. -/
theorem hasLaw_eval_plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) (e : Hyperedge m N) :
    HasLaw (fun ω : HypergraphSample m N ↦ ω e) Ber((1 : ℕ), 0, plantedProb p S ρ e)
      (plantedMeasure p S ρ) :=
  hasLaw_eval_nullMeasure (plantedProb p S ρ) e

/-- Under `plantedMeasure p S ρ`, for any edge `e ⊆ S` with `0 ≤ ρ` and `ρ * p_e ≤ 1`,
$\mathbb{P}_S(A_e = 1) = \rho p_e$. -/
theorem plantedMeasure_real_eval_eq_one_of_subset {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) {e : Hyperedge m N} (he : (e : Finset (Fin N)) ⊆ S)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ * (p e : ℝ) ≤ 1) :
    (plantedMeasure p S ρ).real {ω | ω e = 1} = ρ * (p e : ℝ) := by
  rw [plantedMeasure, nullMeasure_real_eval_eq_one, coe_plantedProb_of_subset p S ρ he hρ0 hρ1]

/-- Under `plantedMeasure p S ρ`, for any edge `e ⊈ S`, $\mathbb{P}_S(A_e = 1) = p_e$. -/
@[simp]
theorem plantedMeasure_real_eval_eq_one_of_not_subset {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ) {e : Hyperedge m N}
    (he : ¬ (e : Finset (Fin N)) ⊆ S) :
    (plantedMeasure p S ρ).real {ω | ω e = 1} = (p e : ℝ) := by
  rw [plantedMeasure, nullMeasure_real_eval_eq_one, coe_plantedProb_of_not_subset p S ρ he]

/-- Under the alternative hypothesis $H_1$ with planted subset `S` and multiplier `ρ` satisfying
`0 ≤ ρ` and `ρ * p_e ≤ 1`, $\mathbb{P}_S(A_e = 1)$ equals $\rho p_e$ if $e \subseteq S$ and $p_e$
otherwise. -/
theorem plantedMeasure_real_eval_eq_one {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) (e : Hyperedge m N) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ * (p e : ℝ) ≤ 1) :
    (plantedMeasure p S ρ).real {ω | ω e = 1} =
      if (e : Finset (Fin N)) ⊆ S then ρ * (p e : ℝ) else (p e : ℝ) := by
  split_ifs with he
  · exact plantedMeasure_real_eval_eq_one_of_subset p S ρ he hρ0 hρ1
  · exact plantedMeasure_real_eval_eq_one_of_not_subset p S ρ he

end ProbabilityModels

/-! ### 4. Expectations, edge rate, and Chernoff bounds -/

section ExpectationsAndEdgeRate

/-- Expected subhypergraph edge count $\mathbb{E}_0[A_D] = \sum_{e \subseteq D} p_e$ on a vertex
subset `D : Finset (Fin N)` under the null model $\mathcal{H}_m(N, p)$. -/
@[nolint defsWithUnderscore]
def nullExpectedEdges {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) : ℝ :=
  ∑ e ∈ subHyperedges m D, (p e : ℝ)

/-- Definitional unfolding of `nullExpectedEdges`. -/
theorem nullExpectedEdges_def {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    nullExpectedEdges p D = ∑ e ∈ subHyperedges m D, (p e : ℝ) := by
  rfl

/-- `nullExpectedEdges p D` is nonnegative. -/
theorem nullExpectedEdges_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    0 ≤ nullExpectedEdges p D :=
  Finset.sum_nonneg fun e _ ↦ unitInterval.nonneg (p e)

/-- `nullExpectedEdges p D` is bounded above by `D.card.choose m`. -/
theorem nullExpectedEdges_le_choose {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    nullExpectedEdges p D ≤ (D.card.choose m : ℝ) := by
  calc
    nullExpectedEdges p D ≤ ∑ _e ∈ subHyperedges m D, (1 : ℝ) :=
      Finset.sum_le_sum fun e _ ↦ unitInterval.le_one (p e)
    _ = (D.card.choose m : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_subHyperedges]

/-- When `D.card < m`, `nullExpectedEdges p D = 0`. -/
theorem nullExpectedEdges_eq_zero_of_card_lt {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : D.card < m) :
    nullExpectedEdges p D = 0 := by
  simp [nullExpectedEdges_def, subHyperedges_eq_empty_of_card_lt hD]

/-- Monotonicity of `nullExpectedEdges p` with respect to vertex subset inclusion. -/
theorem nullExpectedEdges_mono {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    nullExpectedEdges p D₁ ≤ nullExpectedEdges p D₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (subHyperedges_mono h) fun e _ _ ↦
    unitInterval.nonneg (p e)

/-- Each real-cast edge indicator `ω ↦ (ω e : ℝ)` is a.e. measurable under `nullMeasure p`. -/
theorem aemeasurable_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    AEMeasurable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (nullMeasure p) :=
  (hasLaw_cast_eval_nullMeasure p e).aemeasurable

/-- Under `nullMeasure p`, each real-cast edge indicator `(ω e : ℝ)` lies in `[0, 1]` almost
surely. -/
theorem ae_mem_Icc_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    ∀ᵐ ω ∂(nullMeasure p), (ω e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlaw := hasLaw_cast_eval_nullMeasure p e
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (p e) isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-- Each real-cast edge indicator `ω ↦ (ω e : ℝ)` is integrable under `nullMeasure p`. -/
theorem integrable_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    Integrable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (nullMeasure p) :=
  Integrable.of_mem_Icc 0 1 (aemeasurable_cast_eval_nullMeasure p e)
    (ae_mem_Icc_cast_eval_nullMeasure p e)

/-- The expectation of `(ω e : ℝ)` under `nullMeasure p` is `(p e : ℝ)`. -/
@[simp]
theorem integral_cast_eval_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (e : Hyperedge m N) :
    ∫ ω, (ω e : ℝ) ∂(nullMeasure p) = (p e : ℝ) :=
  TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hasLaw_cast_eval_nullMeasure p e)

private lemma integral_and_integrable_sum_cast_eval {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (s : Finset (Hyperedge m N)) :
    (∫ ω, (∑ e ∈ s, (ω e : ℝ)) ∂(nullMeasure p) = ∑ e ∈ s, (p e : ℝ)) ∧
      Integrable (fun ω : HypergraphSample m N ↦ ∑ e ∈ s, (ω e : ℝ)) (nullMeasure p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a := integrable_cast_eval_nullMeasure p a
    refine ⟨?_, hint_a.add ih.2⟩
    rw [integral_add hint_a ih.2, integral_cast_eval_nullMeasure p a, ih.1]

/-- `subEdgeCount D` is integrable under `nullMeasure p`. -/
theorem integrable_subEdgeCount_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    Integrable (subEdgeCount D) (nullMeasure p) :=
  (integral_and_integrable_sum_cast_eval p (subHyperedges m D)).2

/-- The Bochner integral of `subEdgeCount D` under `nullMeasure p` equals
`nullExpectedEdges p D` ($\mathbb{E}_0[A_D] = \sum_{e \subseteq D} p_e$). -/
@[simp, grind =]
theorem integral_subEdgeCount_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) :
    ∫ ω, subEdgeCount D ω ∂(nullMeasure p) = nullExpectedEdges p D :=
  (integral_and_integrable_sum_cast_eval p (subHyperedges m D)).1

/-- For any vertex subset `D ⊆ S`, `0 ≤ ρ`, and `∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1`,
the expected subhypergraph edge count under `plantedMeasure p S ρ` satisfies
$\mathbb{E}_S[A_D] = \rho \, \mathbb{E}_0[A_D]$. -/
theorem integral_subEdgeCount_plantedMeasure_of_subset {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D S : Finset (Fin N)} {ρ : ℝ}
    (hDS : D ⊆ S) (hρ0 : 0 ≤ ρ)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) :
    ∫ ω, subEdgeCount D ω ∂(plantedMeasure p S ρ) = ρ * nullExpectedEdges p D := by
  rw [plantedMeasure, integral_subEdgeCount_nullMeasure, nullExpectedEdges_def,
    nullExpectedEdges_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heS : (e : Finset (Fin N)) ⊆ S := (mem_subHyperedges_iff.mp he).trans hDS
  exact coe_plantedProb_of_subset p S ρ heS hρ0 (hρ1 e (mem_subHyperedges_iff.mpr heS))

/-- The null edge rate $\mu_{D, m} = \mathbb{E}_0[A_D] / \binom{|D|}{m}$ of a vertex subset
`D : Finset (Fin N)`. When `D.card < m`, `D.card.choose m = 0` and `edgeRate p D = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def edgeRate {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) : ℝ :=
  nullExpectedEdges p D / (D.card.choose m : ℝ)

/-- Definitional unfolding of `edgeRate`. -/
theorem edgeRate_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    edgeRate p D = nullExpectedEdges p D / (D.card.choose m : ℝ) := by
  rfl

/-- The edge rate $\mu_{D, m}$ is nonnegative. -/
theorem edgeRate_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    0 ≤ edgeRate p D :=
  div_nonneg (nullExpectedEdges_nonneg p D) (Nat.cast_nonneg _)

/-- The edge rate $\mu_{D, m}$ is at most `1`. -/
theorem edgeRate_le_one {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    edgeRate p D ≤ 1 :=
  div_le_one_of_le₀ (nullExpectedEdges_le_choose p D) (Nat.cast_nonneg _)

/-- When `D.card < m`, `edgeRate p D = 0`. -/
theorem edgeRate_eq_zero_of_card_lt {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : D.card < m) :
    edgeRate p D = 0 := by
  simp [edgeRate_def, Nat.choose_eq_zero_of_lt hD]

/-- When `m ≤ D.card`, `(D.card.choose m : ℝ) * edgeRate p D = nullExpectedEdges p D`
($|D|^{(m)} \mu_{D, m} = \mathbb{E}_0[A_D]$). -/
theorem choose_mul_edgeRate_eq_nullExpectedEdges {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hD : m ≤ D.card) :
    (D.card.choose m : ℝ) * edgeRate p D = nullExpectedEdges p D :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hD).ne')

end ExpectationsAndEdgeRate

/-! ### 5. Hypothesis testing risk $\phi_N(T)$, asymptotic power, and asymptotic powerlessness -/

section TestingRisk

/-- Worst-case Type II error $\max_{|S| = n} \mathbb{P}_S(T = 0)$ of a test
`T : HypergraphSample m N → ℕ` across all `n`-element candidate vertex subsets
`S : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
noncomputable def maxTypeIIError {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) : ℝ :=
  sSup ((fun S ↦ (plantedMeasure p S (ρ S)).real {ω | T ω = 0}) ''
    {S : Finset (Fin N) | S.card = n})

/-- Definitional unfolding of `maxTypeIIError`. -/
theorem maxTypeIIError_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    maxTypeIIError p n ρ T =
      sSup ((fun S ↦ (plantedMeasure p S (ρ S)).real {ω | T ω = 0}) ''
        {S : Finset (Fin N) | S.card = n}) := by
  rfl

/-- Total hypothesis testing risk
$\phi_N(T) = \mathbb{P}_0(T = 1) + \max_{|S| = n} \mathbb{P}_S(T = 0)$ of a test
`T : HypergraphSample m N → ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def testRisk {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) : ℝ :=
  (nullMeasure p).real {ω | T ω = 1} + maxTypeIIError p n ρ T

/-- Definitional unfolding of `testRisk`. -/
theorem testRisk_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    testRisk p n ρ T = (nullMeasure p).real {ω | T ω = 1} + maxTypeIIError p n ρ T := by
  rfl

/-- `maxTypeIIError p n ρ T` is nonnegative. -/
theorem maxTypeIIError_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    0 ≤ maxTypeIIError p n ρ T := by
  rw [maxTypeIIError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨S, _, rfl⟩
  exact measureReal_nonneg

/-- `maxTypeIIError p n ρ T` is at most `1`. -/
theorem maxTypeIIError_le_one {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    maxTypeIIError p n ρ T ≤ 1 := by
  rw [maxTypeIIError_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨S, _, rfl⟩
  exact measureReal_le_one

/-- `testRisk p n ρ T` is nonnegative. -/
theorem testRisk_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    0 ≤ testRisk p n ρ T :=
  add_nonneg measureReal_nonneg (maxTypeIIError_nonneg p n ρ T)

/-- For every subset `S : Finset (Fin N)` with `S.card = n`, its Type II error
`(plantedMeasure p S (ρ S)).real {ω | T ω = 0}` is bounded above by `maxTypeIIError p n ρ T`. -/
theorem le_maxTypeIIError {m N : ℕ} (p : Hyperedge m N → unitInterval) {n : ℕ}
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) {S : Finset (Fin N)}
    (hS : S.card = n) :
    (plantedMeasure p S (ρ S)).real {ω | T ω = 0} ≤ maxTypeIIError p n ρ T := by
  rw [maxTypeIIError_def]
  refine le_csSup ⟨1, ?_⟩ ⟨S, hS, rfl⟩
  rintro _ ⟨S', _, rfl⟩
  exact measureReal_le_one

/-- When `n ≤ N`, if `(plantedMeasure p S (ρ S)).real {ω | T ω = 0} ≤ B` holds for every
`S : Finset (Fin N)` with `S.card = n`, then `maxTypeIIError p n ρ T ≤ B`. -/
theorem maxTypeIIError_le_of_forall {m N : ℕ} (p : Hyperedge m N → unitInterval) {n : ℕ}
    (hn : n ≤ N) (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) {B : ℝ}
    (hB : ∀ S : Finset (Fin N), S.card = n →
      (plantedMeasure p S (ρ S)).real {ω | T ω = 0} ≤ B) :
    maxTypeIIError p n ρ T ≤ B := by
  have huniv : n ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hn
  rcases Finset.exists_subset_card_eq huniv with ⟨S₀, _, hS₀⟩
  rw [maxTypeIIError_def]
  refine csSup_le ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact hB S hS

/-- When `n ≤ N`, the supremum in `maxTypeIIError p n ρ T` is attained by some `n`-element subset
`S : Finset (Fin N)`. -/
theorem exists_card_eq_and_plantedMeasure_eq_maxTypeIIError {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {n : ℕ} (hn : n ≤ N)
    (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ) :
    ∃ S : Finset (Fin N), S.card = n ∧
      (plantedMeasure p S (ρ S)).real {ω | T ω = 0} = maxTypeIIError p n ρ T := by
  have huniv : n ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hn
  rcases Finset.exists_subset_card_eq huniv with ⟨S₀, _, hS₀⟩
  let A : Set ℝ :=
    (fun S ↦ (plantedMeasure p S (ρ S)).real {ω | T ω = 0}) ''
      {S : Finset (Fin N) | S.card = n}
  have hne : A.Nonempty := ⟨_, ⟨S₀, hS₀, rfl⟩⟩
  have hmem : sSup A ∈ A := (Set.toFinite A).isCompact.sSup_mem hne
  rcases hmem with ⟨S, hS, hEq⟩
  exact ⟨S, hS, hEq⟩

/-- A sequence of tests `T k` is **asymptotically powerful** if its risk
$\phi_{N_k}(T_k) \to 0$ as $k \to \infty$. -/
@[nolint defsWithUnderscore]
def IsAsymptoticallyPowerful {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) : Prop :=
  Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAsymptoticallyPowerful`. -/
theorem isAsymptoticallyPowerful_def {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) :
    IsAsymptoticallyPowerful p n ρ T =
      Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 0) := by
  rfl

/-- Characterization of `IsAsymptoticallyPowerful` as convergence of `testRisk` to `0`. -/
@[simp, grind =]
theorem isAsymptoticallyPowerful_iff {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) :
    IsAsymptoticallyPowerful p n ρ T ↔
      Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 0) := by
  rfl

/-- A sequence of tests `T k` is **asymptotically powerless** if its risk
$\phi_{N_k}(T_k) \to 1$ as $k \to \infty$. -/
@[nolint defsWithUnderscore]
def IsAsymptoticallyPowerless {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) : Prop :=
  Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 1)

/-- Definitional unfolding of `IsAsymptoticallyPowerless`. -/
theorem isAsymptoticallyPowerless_def {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) :
    IsAsymptoticallyPowerless p n ρ T =
      Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 1) := by
  rfl

/-- Characterization of `IsAsymptoticallyPowerless` as convergence of `testRisk` to `1`. -/
@[simp, grind =]
theorem isAsymptoticallyPowerless_iff {m : ℕ} {N : ℕ → ℕ}
    (p : ∀ k, Hyperedge m (N k) → unitInterval) (n : ℕ → ℕ)
    (ρ : ∀ k, Finset (Fin (N k)) → ℝ)
    (T : ∀ k, HypergraphSample m (N k) → ℕ) :
    IsAsymptoticallyPowerless p n ρ T ↔
      Filter.Tendsto (fun k ↦ testRisk (p k) (n k) (ρ k) (T k)) Filter.atTop (nhds 1) := by
  rfl

end TestingRisk

/-! ### 6. Kullback–Leibler rate function $h(x) = (x + 1)\log(x + 1) - x$ and analytic lemmas -/

section KLRateFunction

/-- The paper's Kullback–Leibler / Poissonian rate function $h(x) = (x + 1)\log(x + 1) - x$,
defined as `ProbabilityTheory.bennettRate x`. -/
@[nolint defsWithUnderscore]
noncomputable def klRate (x : ℝ) : ℝ :=
  ProbabilityTheory.bennettRate x

/-- Definitional unfolding of `klRate` to `ProbabilityTheory.bennettRate`. -/
theorem klRate_def (x : ℝ) : klRate x = ProbabilityTheory.bennettRate x := by
  rfl

/-- Explicit formula $h(x) = (x + 1)\log(x + 1) - x$. -/
theorem klRate_apply (x : ℝ) :
    klRate x = (x + 1) * Real.log (x + 1) - x := by
  rw [klRate_def, ProbabilityTheory.bennettRate_def, add_comm 1 x]

/-- $h(0) = 0$. -/
@[simp, grind =]
theorem klRate_zero : klRate 0 = 0 :=
  ProbabilityTheory.bennettRate_zero

/-- $h(-1) = 1$. -/
@[simp, grind =]
theorem klRate_neg_one : klRate (-1) = 1 :=
  ProbabilityTheory.bennettRate_neg_one

/-- For every $x > -1$, $h(x) \ge 0$. -/
theorem klRate_nonneg_of_gt_neg_one {x : ℝ} (hx : -1 < x) : 0 ≤ klRate x :=
  ProbabilityTheory.bennettRate_nonneg_of_gt_neg_one hx

/-- For every $x \ge 0$, $h(x) \ge 0$. -/
theorem klRate_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klRate x :=
  ProbabilityTheory.bennettRate_nonneg hx

/-- For every $x > 0$, $h(x) > 0$. -/
theorem klRate_pos {x : ℝ} (hx : 0 < x) : 0 < klRate x :=
  ProbabilityTheory.bennettRate_pos hx

/-- Lower bound $x^2 / (2 (1 + x / 3)) \le h(x)$ for $x \ge 0$. -/
theorem bernstein_rate_le_klRate {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + x / 3)) ≤ klRate x :=
  ProbabilityTheory.bernstein_rate_le_bennettRate hx

/-- Lower-tail quadratic bound $x^2 / 2 \le h(-x)$ for $x \in [0, 1)$. -/
theorem sq_div_two_le_klRate_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 / 2 ≤ klRate (-x) :=
  ProbabilityTheory.sq_div_two_le_bennettRate_neg hx0 hx1

/-- For every $x > -1$, `klRate` has derivative $\log(1 + x)$ at $x$. -/
theorem hasDerivAt_klRate {x : ℝ} (hx : -1 < x) :
    HasDerivAt klRate (Real.log (1 + x)) x := by
  have h1x : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
    h1.log h1x.ne'
  have hprod : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
      (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
    h1.mul hlog
  have hsub : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t)
      (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1) x :=
    HasDerivAt.sub hprod (hasDerivAt_id x)
  have hfn : klRate = fun t : ℝ ↦ (1 + t) * Real.log (1 + t) - t := by
    ext t
    exact ProbabilityTheory.bennettRate_def t
  have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
    field_simp [h1x.ne']
    ring
  rw [hfn, ← hval]
  exact hsub

/-- `klRate` is continuous on $[0, \infty)$. -/
theorem continuousOn_klRate_Ici : ContinuousOn klRate (Set.Ici 0) :=
  fun _ (hx : 0 ≤ _) ↦ (hasDerivAt_klRate (by linarith)).continuousAt.continuousWithinAt

/-- `klRate` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_klRate_Ici : StrictMonoOn klRate (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_klRate_Ici ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_gt : -1 < x := by linarith [Set.mem_Ioi.mp hx]
  rw [(hasDerivAt_klRate hx_gt).deriv]
  exact Real.log_pos (by linarith [Set.mem_Ioi.mp hx])

/-- `klRate` is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_klRate_Ici : MonotoneOn klRate (Set.Ici 0) :=
  strictMonoOn_klRate_Ici.monotoneOn

/-- **Quadratic upper bound on $h(x)$**: for every $x \ge 0$, $h(x) \le x^2$
(equivalently $\sqrt{h(x)} \le x$, i.e., $h^{-1}(y) \ge \sqrt{y}$ for $y \ge 0$). -/
theorem klRate_le_sq {x : ℝ} (hx : 0 ≤ x) : klRate x ≤ x ^ 2 := by
  have h1x : 0 < x + 1 := by linarith
  have hlog : Real.log (x + 1) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos h1x]
  have hmul : (x + 1) * Real.log (x + 1) ≤ (x + 1) * x :=
    mul_le_mul_of_nonneg_left hlog h1x.le
  rw [klRate_apply]
  linarith

/-- For every $x \ge 0$, $\sqrt{h(x)} \le x$. -/
theorem sqrt_klRate_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (klRate x) ≤ x :=
  (Real.sqrt_le_sqrt (klRate_le_sq hx)).trans_eq (Real.sqrt_sq hx)

/-- **Unique solvability of $h(x) = y$ on $[0, \infty)$**: for every $y \ge 0$, there exists a
unique $x \ge 0$ such that $h(x) = y$. -/
theorem existsUnique_nonneg_klRate_eq {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ klRate x = y := by
  let b : ℝ := 2 * y + 2
  have hb0 : 0 ≤ b := by positivity
  have hb_ge : y ≤ klRate b := by
    have hden_pos : 0 < 2 * (1 + b / 3) := by positivity
    have hden_le : 2 * (1 + b / 3) ≤ 2 * b := by
      dsimp only [b]
      linarith
    have h1 : y ≤ b ^ 2 / (2 * b) := by
      have hb_ne : b ≠ 0 := by positivity
      have hdiv : b ^ 2 / (2 * b) = y + 1 := by
        dsimp only [b]
        field_simp [hb_ne]
      linarith
    have h2 : b ^ 2 / (2 * b) ≤ b ^ 2 / (2 * (1 + b / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg b) hden_pos hden_le
    exact (h1.trans h2).trans (bernstein_rate_le_klRate hb0)
  have hivt : y ∈ klRate '' Set.Icc 0 b :=
    intermediate_value_Icc hb0 (continuousOn_klRate_Ici.mono Set.Icc_subset_Ici_self)
      ⟨by simpa using hy, hb_ge⟩
  rcases hivt with ⟨x, hx, hxy⟩
  refine ⟨x, ⟨hx.1, hxy⟩, ?_⟩
  rintro x' ⟨hx', hx'y⟩
  exact strictMonoOn_klRate_Ici.injOn hx' hx.1 (hx'y.trans hxy.symm)

/-- **Second-moment KL domination**: for every $u > 0$, $2 u^2 < h((1 + u)^2 - 1)$. -/
theorem two_mul_sq_lt_klRate_sq_sub_one {u : ℝ} (hu : 0 < u) :
    2 * u ^ 2 < klRate ((1 + u) ^ 2 - 1) := by
  let g : ℝ → ℝ := fun t ↦ klRate ((1 + t) ^ 2 - 1) - 2 * t ^ 2
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g (4 * klRate t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hsq_gt : -1 < (1 + t) ^ 2 - 1 := by
      have hpos : 0 < (1 + t) ^ 2 := sq_pos_of_pos h1t
      linarith
    have hinner : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2 - 1) (2 * (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t) ^ (2 - 1) * 1) t :=
        h1.pow 2
      have hsub := hsq.sub_const 1
      convert hsub using 1
      ring
    have hcomp : HasDerivAt (fun s : ℝ ↦ klRate ((1 + s) ^ 2 - 1))
        (Real.log (1 + ((1 + t) ^ 2 - 1)) * (2 * (1 + t))) t :=
      (hasDerivAt_klRate hsq_gt).comp t hinner
    have hquad : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id t).pow 2
      convert hsq.const_mul 2 using 1
      ring
    have hdiff := hcomp.sub hquad
    convert hdiff using 1
    have hlog : Real.log (1 + ((1 + t) ^ 2 - 1)) = 2 * Real.log (1 + t) := by
      have harg : 1 + ((1 + t) ^ 2 - 1) = (1 + t) ^ 2 := by ring
      rw [harg, Real.log_pow, Nat.cast_ofNat]
    rw [hlog, klRate_def, ProbabilityTheory.bennettRate_def]
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
    fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g (fun t ↦ 4 * klRate t) hu hg_cont
      (fun t ht ↦ hg_deriv t ht.1.le) with ⟨c, hc, hslope⟩
  have hpos_c : 0 < 4 * klRate c := mul_pos (by norm_num) (klRate_pos hc.1)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hslope
  have hgu_eq : 4 * klRate c * u = g u := (eq_div_iff hu.ne').mp hslope
  have hgu_pos : 0 < g u := hgu_eq ▸ mul_pos hpos_c hu
  dsimp only [g] at hgu_pos
  linarith

/-- For every $u \ge 0$, $2 u^2 \le h((1 + u)^2 - 1)$. -/
theorem two_mul_sq_le_klRate_sq_sub_one {u : ℝ} (hu : 0 ≤ u) :
    2 * u ^ 2 ≤ klRate ((1 + u) ^ 2 - 1) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · exact (two_mul_sq_lt_klRate_sq_sub_one hu_pos).le

/-- **Perspective monotonicity of $a \mapsto a h([x / a - 1]_+)$**: for every $x \ge 0$ and
$0 < b \le a$,
$$a \, h\!\left(\max\!\left(\frac{x}{a} - 1, 0\right)\right) \le
  b \, h\!\left(\max\!\left(\frac{x}{b} - 1, 0\right)\right).$$ -/
theorem antitoneOn_mul_klRate_posPart_div_sub_one {x : ℝ} (hx : 0 ≤ x) {a b : ℝ}
    (hb : 0 < b) (hba : b ≤ a) :
    a * klRate (max (x / a - 1) 0) ≤ b * klRate (max (x / b - 1) 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have ha : 0 < a := hb.trans_le hba
    by_cases hxa : x ≤ a
    · have hdiv_a : x / a - 1 ≤ 0 := by
        have : x / a ≤ 1 := (div_le_one ha).mpr hxa
        linarith
      rw [max_eq_right hdiv_a, klRate_zero, mul_zero]
      exact mul_nonneg hb.le (klRate_nonneg (le_max_right _ _))
    · push Not at hxa
      have hxb : b < x := hba.trans_lt hxa
      have hdiv_a : 0 ≤ x / a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr hxa.le)
      have hdiv_b : 0 ≤ x / b - 1 := sub_nonneg.mpr ((one_le_div hb).mpr hxb.le)
      rw [max_eq_left hdiv_a, max_eq_left hdiv_b]
      have hexpand : ∀ t > (0 : ℝ),
          t * klRate (x / t - 1) = x * (Real.log x - Real.log t) - x + t := by
        intro t ht
        rw [klRate_apply]
        have harg : x / t - 1 + 1 = x / t := sub_add_cancel (x / t) 1
        rw [harg, Real.log_div hx_pos.ne' ht.ne']
        field_simp [ht.ne']
        ring
      rw [hexpand a ha, hexpand b hb]
      have hba_div_pos : 0 < b / a := div_pos hb ha
      have hba_div_le : b / a ≤ 1 := (div_le_one ha).mpr hba
      have hlog_le : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba_div_pos
      have hlog_nonpos : Real.log (b / a) ≤ 0 := by linarith
      have hmul_a : a * Real.log (b / a) ≤ b - a := by
        have hstep := mul_le_mul_of_nonneg_left hlog_le ha.le
        have hcancel : a * (b / a - 1) = b - a := by
          field_simp [ha.ne']
        linarith
      have hmul_x : x * (Real.log b - Real.log a) ≤ b - a := by
        rw [← Real.log_div hb.ne' ha.ne']
        exact (mul_le_mul_of_nonpos_right hxa.le hlog_nonpos).trans hmul_a
      linarith

/-! ### Multiplicative Chernoff tail bounds for subhypergraph edge counts $A_D$ -/

/-- **Upper-tail multiplicative Chernoff bound for $A_D$ under $\mathbb{P}_0$**: for every vertex
subset `D : Finset (Fin N)` and every $\delta \ge 0$,
$$\mathbb{P}_0\bigl(A_D \ge (1 + \delta)\mathbb{E}_0[A_D]\bigr) \le
  \exp\bigl(-\mathbb{E}_0[A_D] \, h(\delta)\bigr).$$ -/
theorem nullMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (nullMeasure p).real {ω | (1 + δ) * nullExpectedEdges p D ≤ subEdgeCount D ω} ≤
      Real.exp (-nullExpectedEdges p D * klRate δ) := by
  have hsum :
      (∑ e ∈ subHyperedges m D, ∫ ω, (ω e : ℝ) ∂(nullMeasure p)) = nullExpectedEdges p D := by
    simp [nullExpectedEdges_def]
  have hbound :=
    (iIndepFun_cast_eval_nullMeasure p).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := subHyperedges m D) (fun e _ ↦ aemeasurable_cast_eval_nullMeasure p e)
      (fun e _ ↦ ae_mem_Icc_cast_eval_nullMeasure p e) hδ
  simpa only [hsum, subEdgeCount_def, klRate_def] using hbound

/-- **Lower-tail multiplicative Chernoff bound for $A_D$ under $\mathbb{P}_0$**: for every vertex
subset `D : Finset (Fin N)` and every $\delta \in [0, 1)$,
$$\mathbb{P}_0\bigl(A_D \le (1 - \delta)\mathbb{E}_0[A_D]\bigr) \le
  \exp\bigl(-\mathbb{E}_0[A_D] \, h(-\delta)\bigr).$$ -/
theorem nullMeasure_real_subEdgeCount_le_one_sub_mul_le_exp_klRate {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (nullMeasure p).real {ω | subEdgeCount D ω ≤ (1 - δ) * nullExpectedEdges p D} ≤
      Real.exp (-nullExpectedEdges p D * klRate (-δ)) := by
  have hsum :
      (∑ e ∈ subHyperedges m D, ∫ ω, (ω e : ℝ) ∂(nullMeasure p)) = nullExpectedEdges p D := by
    simp [nullExpectedEdges_def]
  have hbound :=
    (iIndepFun_cast_eval_nullMeasure p).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (s := subHyperedges m D) (fun e _ ↦ aemeasurable_cast_eval_nullMeasure p e)
      (fun e _ ↦ ae_mem_Icc_cast_eval_nullMeasure p e) hδ0 hδ1
  simpa only [hsum, subEdgeCount_def, klRate_def] using hbound

end KLRateFunction

end Papers.arxiv_2104_04047
