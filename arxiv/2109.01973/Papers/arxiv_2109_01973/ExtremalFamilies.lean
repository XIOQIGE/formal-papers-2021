module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Graphs and Edge-Deletion Families for Spectral $k$-Hamiltonicity

This module formalizes the canonical extremal graphs $H_{n,k,\delta}$ and $L_{n,k,\delta}$,
their vertex partitions $X, Y, Z$, their core edge sets $E_1(H_{n,k,\delta})$ and
$E_1(L_{n,k,\delta})$, the edge-deletion families $\mathcal{H}_{n,k,\delta}^{(1)}$,
$\mathcal{L}_{n,k,\delta}^{(1)}$, $\mathcal{H}_{n,k,\delta}^{(2)}$, and
$\mathcal{L}_{n,k,\delta}^{(2)}$, and the structural spanning-subgraph and connectivity
characterizations from Sections 1, 2, and 4 of Li and Peng (`arXiv:2109.01973`).

For natural numbers $n, k, \delta$, we model
$$H_{n,k,\delta} = K_\delta \vee (K_{n - 2\delta + k} \cup I_{\delta - k}), \qquad
  L_{n,k,\delta} = K_{k + 1} \vee (K_{n - \delta - 1} \cup K_{\delta - k})$$
directly on `SimpleGraph` using `SimpleGraph.join` and `SimpleGraph.sum` (`⊕g`), where the
central clique order is `n + k - 2 * δ` (matching $n - 2\delta + k$ whenever `2 * δ ≤ n + k`).

## Main declarations

- `Papers.arxiv_2109_01973.HGraphVert`, `Papers.arxiv_2109_01973.HGraph`,
  `Papers.arxiv_2109_01973.HGraph_def`, `Papers.arxiv_2109_01973.LGraphVert`,
  `Papers.arxiv_2109_01973.LGraph`, `Papers.arxiv_2109_01973.LGraph_def`:
  vertex types and `SimpleGraph` realizations of $H_{n,k,\delta}$ and $L_{n,k,\delta}$, with
  decidable adjacency instances and `@[simp]`/`@[grind =]` adjacency lemmas.
- `Papers.arxiv_2109_01973.card_HGraphVert`, `Papers.arxiv_2109_01973.card_LGraphVert`,
  `Papers.arxiv_2109_01973.hPartY`, `Papers.arxiv_2109_01973.hPartZ`,
  `Papers.arxiv_2109_01973.hPartX`, `Papers.arxiv_2109_01973.lPartY`,
  `Papers.arxiv_2109_01973.lPartZ`, `Papers.arxiv_2109_01973.lPartX`:
  exact vertex counts and canonical three-part vertex partitions $Y \sqcup Z \sqcup X$.
- `Papers.arxiv_2109_01973.degree_HGraph_inl`, `Papers.arxiv_2109_01973.degree_HGraph_inr_inl`,
  `Papers.arxiv_2109_01973.degree_HGraph_inr_inr`, `Papers.arxiv_2109_01973.degree_LGraph_inl`,
  `Papers.arxiv_2109_01973.degree_LGraph_inr_inl`,
  `Papers.arxiv_2109_01973.degree_LGraph_inr_inr`,
  `Papers.arxiv_2109_01973.minDegree_HGraph`, `Papers.arxiv_2109_01973.minDegree_LGraph`,
  `Papers.arxiv_2109_01973.connected_HGraph`, `Papers.arxiv_2109_01973.connected_LGraph`:
  exact vertex degrees, minimum degree $\delta$, and connectivity.
- `Papers.arxiv_2109_01973.card_edgeFinset_HGraph`,
  `Papers.arxiv_2109_01973.card_edgeFinset_LGraph`,
  `Papers.arxiv_2109_01973.card_edgeFinset_LGraph_lt_HGraph`,
  `Papers.arxiv_2109_01973.card_edgeFinset_HGraph_succ_lt_HGraph`:
  exact edge counts and extremal edge-count inequalities.
- `Papers.arxiv_2109_01973.IsSpanningSubgraphOf`,
  `Papers.arxiv_2109_01973.IsSpanningSubgraphOf.card_edgeFinset_le`,
  `Papers.arxiv_2109_01973.IsSpanningSubgraphOf.card_edgeFinset_eq_iff_iso`:
  spanning subgraph containment up to vertex equivalence and edge-count rigidity.
- `Papers.arxiv_2109_01973.hGraphCoreEdges`, `Papers.arxiv_2109_01973.lGraphCoreEdges`,
  `Papers.arxiv_2109_01973.IsInHFamily1`, `Papers.arxiv_2109_01973.IsInHFamily2`,
  `Papers.arxiv_2109_01973.IsInLFamily1`, `Papers.arxiv_2109_01973.IsInLFamily2`:
  core edge sets $E_1(H_{n,k,\delta}), E_1(L_{n,k,\delta})$ and edge-deletion families.
- `Papers.arxiv_2109_01973.exists_iso_deleteEdges_hGraphCoreEdges`,
  `Papers.arxiv_2109_01973.isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph`,
  `Papers.arxiv_2109_01973.exists_iso_deleteEdges_lGraphCoreEdges`,
  `Papers.arxiv_2109_01973.isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph`:
  minimum-degree spanning-subgraph decomposition into core edge deletions.
- `Papers.arxiv_2109_01973.connected_HGraph_deleteEdges`,
  `Papers.arxiv_2109_01973.connected_LGraph_deleteEdges`,
  `Papers.arxiv_2109_01973.IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges`,
  `Papers.arxiv_2109_01973.IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges`:
  connectivity of bounded core deletions and trimmed exact-$M$ spanning supergraphs.
- `Papers.arxiv_2109_01973.extremalFamilies_basic_witness_10_0_2`,
  `Papers.arxiv_2109_01973.extremalFamilies_edges_witness_10_0_2`,
  `Papers.arxiv_2109_01973.extremalFamilies_deleteEdges_witness_10_0_2`,
  `Papers.arxiv_2109_01973.extremalFamilies_basic_witness_15_1_3`,
  `Papers.arxiv_2109_01973.extremalFamilies_deleteEdges_witness_15_1_3`:
  concrete non-vacuity and separation witnesses.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Sections 1, 2, and 4):
- `\label{defh}`, `\label{eqhnkd}`: `HGraph`, `LGraph`, `minDegree_HGraph`,
  `minDegree_LGraph`, `card_edgeFinset_HGraph`, `card_edgeFinset_LGraph`,
  `card_edgeFinset_LGraph_lt_HGraph`, `card_edgeFinset_HGraph_succ_lt_HGraph`.
- Section 2 definitions of $\mathcal{H}_{n,k,\delta}^{(1)}$ and $\mathcal{L}_{n,k,\delta}^{(1)}$:
  `hPartY`, `hPartZ`, `hPartX`, `lPartY`, `lPartZ`, `lPartX`, `hGraphCoreEdges`, `lGraphCoreEdges`,
  `IsInHFamily1`, `IsInLFamily1`.
- `\label{thmFKL}`, `\label{lem32}`:
  `IsSpanningSubgraphOf`, `IsInHFamily2`, `IsInLFamily2`,
  `isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph`,
  `isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph`,
  `connected_HGraph_deleteEdges`, `connected_LGraph_deleteEdges`,
  `IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges`,
  `IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph

/-! ### Canonical extremal graphs `HGraph` and `LGraph` -/

section ExtremalGraphDefs

/-- Vertex type of `HGraph n k δ`: the disjoint union of `Fin δ` ($Y$),
`Fin (n + k - 2 * δ)` ($Z$), and `Fin (δ - k)` ($X$). Under `2 * δ ≤ n + k`, this matches
$n - 2\delta + k$ without $\mathbb{N}$-subtraction truncation. -/
abbrev HGraphVert (n k δ : ℕ) : Type :=
  Fin δ ⊕ (Fin (n + k - 2 * δ) ⊕ Fin (δ - k))

/-- The extremal graph $H_{n,k,\delta} = K_\delta \vee (K_{n - 2\delta + k} \cup I_{\delta - k})$
on `HGraphVert n k δ`. -/
def HGraph (n k δ : ℕ) : SimpleGraph (HGraphVert n k δ) :=
  (⊤ : SimpleGraph (Fin δ)).join
    ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k))))

/-- Definitional unfolding of `HGraph`. -/
theorem HGraph_def (n k δ : ℕ) :
    HGraph n k δ =
      (⊤ : SimpleGraph (Fin δ)).join
        ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k)))) := rfl

/-- Decidability of adjacency in `HGraph`. -/
instance instDecidableRelHGraphAdj (n k δ : ℕ) : DecidableRel (HGraph n k δ).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin δ))
    ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k))))

@[simp, grind =] theorem HGraph_adj_inl {n k δ : ℕ} {u v : Fin δ} :
    (HGraph n k δ).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind .] theorem HGraph_adj_inl_inr {n k δ : ℕ} (u : Fin δ)
    (v : Fin (n + k - 2 * δ) ⊕ Fin (δ - k)) : (HGraph n k δ).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem HGraph_adj_inr_inl {n k δ : ℕ}
    (v : Fin (n + k - 2 * δ) ⊕ Fin (δ - k)) (u : Fin δ) :
    (HGraph n k δ).Adj (.inr v) (.inl u) := trivial

@[simp, grind =] theorem HGraph_adj_inr_inl_inr_inl {n k δ : ℕ} {u v : Fin (n + k - 2 * δ)} :
    (HGraph n k δ).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by simp [HGraph_def]

@[simp, grind =] theorem HGraph_adj_inr_inr_inr_inr {n k δ : ℕ} {u v : Fin (δ - k)} :
    (HGraph n k δ).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ False := by simp [HGraph_def]

@[simp, grind =] theorem HGraph_adj_inr_inl_inr_inr {n k δ : ℕ}
    (u : Fin (n + k - 2 * δ)) (v : Fin (δ - k)) :
    (HGraph n k δ).Adj (.inr (.inl u)) (.inr (.inr v)) ↔ False := by simp [HGraph_def]

@[simp, grind =] theorem HGraph_adj_inr_inr_inr_inl {n k δ : ℕ}
    (u : Fin (δ - k)) (v : Fin (n + k - 2 * δ)) :
    (HGraph n k δ).Adj (.inr (.inr u)) (.inr (.inl v)) ↔ False := by simp [HGraph_def]

/-- Full case-split characterization of adjacency in `HGraph`. -/
@[grind =]
theorem HGraph_adj {n k δ : ℕ} {x y : HGraphVert n k δ} :
    (HGraph n k δ).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr (.inl u), .inr (.inl v) => u ≠ v
      | .inr (.inl _), .inr (.inr _) => False
      | .inr (.inr _), .inr (.inl _) => False
      | .inr (.inr _), .inr (.inr _) => False := by
  rcases x with u | (u | u) <;> rcases y with v | (v | v) <;> simp

/-- Vertex type of `LGraph n k δ`: the disjoint union of `Fin (k + 1)` ($Y$),
`Fin (n - δ - 1)` ($Z$), and `Fin (δ - k)` ($X$). -/
abbrev LGraphVert (n k δ : ℕ) : Type :=
  Fin (k + 1) ⊕ (Fin (n - δ - 1) ⊕ Fin (δ - k))

/-- The extremal graph $L_{n,k,\delta} = K_{k + 1} \vee (K_{n - \delta - 1} \cup K_{\delta - k})$
on `LGraphVert n k δ`. -/
def LGraph (n k δ : ℕ) : SimpleGraph (LGraphVert n k δ) :=
  (⊤ : SimpleGraph (Fin (k + 1))).join
    ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k))))

/-- Definitional unfolding of `LGraph`. -/
theorem LGraph_def (n k δ : ℕ) :
    LGraph n k δ =
      (⊤ : SimpleGraph (Fin (k + 1))).join
        ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k)))) := rfl

/-- Decidability of adjacency in `LGraph`. -/
instance instDecidableRelLGraphAdj (n k δ : ℕ) : DecidableRel (LGraph n k δ).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin (k + 1)))
    ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k))))

@[simp, grind =] theorem LGraph_adj_inl {n k δ : ℕ} {u v : Fin (k + 1)} :
    (LGraph n k δ).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind .] theorem LGraph_adj_inl_inr {n k δ : ℕ} (u : Fin (k + 1))
    (v : Fin (n - δ - 1) ⊕ Fin (δ - k)) : (LGraph n k δ).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem LGraph_adj_inr_inl {n k δ : ℕ}
    (v : Fin (n - δ - 1) ⊕ Fin (δ - k)) (u : Fin (k + 1)) :
    (LGraph n k δ).Adj (.inr v) (.inl u) := trivial

@[simp, grind =] theorem LGraph_adj_inr_inl_inr_inl {n k δ : ℕ} {u v : Fin (n - δ - 1)} :
    (LGraph n k δ).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by simp [LGraph_def]

@[simp, grind =] theorem LGraph_adj_inr_inr_inr_inr {n k δ : ℕ} {u v : Fin (δ - k)} :
    (LGraph n k δ).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ u ≠ v := by simp [LGraph_def]

@[simp, grind =] theorem LGraph_adj_inr_inl_inr_inr {n k δ : ℕ}
    (u : Fin (n - δ - 1)) (v : Fin (δ - k)) :
    (LGraph n k δ).Adj (.inr (.inl u)) (.inr (.inr v)) ↔ False := by simp [LGraph_def]

@[simp, grind =] theorem LGraph_adj_inr_inr_inr_inl {n k δ : ℕ}
    (u : Fin (δ - k)) (v : Fin (n - δ - 1)) :
    (LGraph n k δ).Adj (.inr (.inr u)) (.inr (.inl v)) ↔ False := by simp [LGraph_def]

/-- Full case-split characterization of adjacency in `LGraph`. -/
@[grind =]
theorem LGraph_adj {n k δ : ℕ} {x y : LGraphVert n k δ} :
    (LGraph n k δ).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr (.inl u), .inr (.inl v) => u ≠ v
      | .inr (.inl _), .inr (.inr _) => False
      | .inr (.inr _), .inr (.inl _) => False
      | .inr (.inr u), .inr (.inr v) => u ≠ v := by
  rcases x with u | (u | u) <;> rcases y with v | (v | v) <;> simp

end ExtremalGraphDefs

/-! ### Vertex cardinalities and canonical vertex partitions -/

section VertexPartitions

/-- Exact vertex count of `HGraphVert n k δ` in terms of its three summands. -/
theorem card_HGraphVert_eq (n k δ : ℕ) :
    Fintype.card (HGraphVert n k δ) = δ + (n + k - 2 * δ) + (δ - k) := by
  simp [Fintype.card_sum, add_assoc]

/-- Under `k ≤ δ` and `2 * δ ≤ n + k`, `HGraphVert n k δ` has cardinality `n`. -/
theorem card_HGraphVert {n k δ : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) :
    Fintype.card (HGraphVert n k δ) = n := by rw [card_HGraphVert_eq]; omega

/-- Exact vertex count of `LGraphVert n k δ` in terms of its three summands. -/
theorem card_LGraphVert_eq (n k δ : ℕ) :
    Fintype.card (LGraphVert n k δ) = (k + 1) + (n - δ - 1) + (δ - k) := by
  simp [Fintype.card_sum, add_assoc]

/-- Under `k ≤ δ` and `δ + 1 ≤ n`, `LGraphVert n k δ` has cardinality `n`. -/
theorem card_LGraphVert {n k δ : ℕ} (hk : k ≤ δ) (hn : δ + 1 ≤ n) :
    Fintype.card (LGraphVert n k δ) = n := by rw [card_LGraphVert_eq]; omega

/-- The dominating clique part $Y$ (`Fin δ`) of `HGraph n k δ`. -/
def hPartY (n k δ : ℕ) : Finset (HGraphVert n k δ) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The large clique part $Z$ (`Fin (n + k - 2 * δ)`) of `HGraph n k δ`. -/
def hPartZ (n k δ : ℕ) : Finset (HGraphVert n k δ) :=
  Finset.univ.map ⟨fun z ↦ .inr (.inl z), Sum.inr_injective.comp Sum.inl_injective⟩

/-- The independent part $X$ (`Fin (δ - k)`) of `HGraph n k δ`. -/
def hPartX (n k δ : ℕ) : Finset (HGraphVert n k δ) :=
  Finset.univ.map ⟨fun x ↦ .inr (.inr x), Sum.inr_injective.comp Sum.inr_injective⟩

/-- Definitional unfolding of `hPartY`. -/
theorem hPartY_def (n k δ : ℕ) :
    hPartY n k δ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
/-- Definitional unfolding of `hPartZ`. -/
theorem hPartZ_def (n k δ : ℕ) :
    hPartZ n k δ =
      Finset.univ.map ⟨fun z ↦ .inr (.inl z), Sum.inr_injective.comp Sum.inl_injective⟩ := rfl
/-- Definitional unfolding of `hPartX`. -/
theorem hPartX_def (n k δ : ℕ) :
    hPartX n k δ =
      Finset.univ.map ⟨fun x ↦ .inr (.inr x), Sum.inr_injective.comp Sum.inr_injective⟩ := rfl

@[simp, grind =] theorem mem_hPartY {n k δ : ℕ} {v : HGraphVert n k δ} :
    v ∈ hPartY n k δ ↔ ∃ y : Fin δ, v = .inl y := by simp [hPartY_def, eq_comm]
@[simp, grind =] theorem mem_hPartZ {n k δ : ℕ} {v : HGraphVert n k δ} :
    v ∈ hPartZ n k δ ↔ ∃ z : Fin (n + k - 2 * δ), v = .inr (.inl z) := by
  simp [hPartZ_def, eq_comm]
@[simp, grind =] theorem mem_hPartX {n k δ : ℕ} {v : HGraphVert n k δ} :
    v ∈ hPartX n k δ ↔ ∃ x : Fin (δ - k), v = .inr (.inr x) := by simp [hPartX_def, eq_comm]

@[simp] theorem card_hPartY (n k δ : ℕ) : (hPartY n k δ).card = δ := by simp [hPartY_def]
@[simp] theorem card_hPartZ (n k δ : ℕ) : (hPartZ n k δ).card = n + k - 2 * δ := by
  simp [hPartZ_def]
@[simp] theorem card_hPartX (n k δ : ℕ) : (hPartX n k δ).card = δ - k := by simp [hPartX_def]

/-- `hPartY` and `hPartZ` are disjoint. -/
theorem disjoint_hPartY_hPartZ (n k δ : ℕ) : Disjoint (hPartY n k δ) (hPartZ n k δ) :=
  Finset.disjoint_left.mpr fun _ hy hz ↦ by simp only [mem_hPartY, mem_hPartZ] at hy hz; grind

/-- `hPartY` and `hPartX` are disjoint. -/
theorem disjoint_hPartY_hPartX (n k δ : ℕ) : Disjoint (hPartY n k δ) (hPartX n k δ) :=
  Finset.disjoint_left.mpr fun _ hy hx ↦ by simp only [mem_hPartY, mem_hPartX] at hy hx; grind

/-- `hPartZ` and `hPartX` are disjoint. -/
theorem disjoint_hPartZ_hPartX (n k δ : ℕ) : Disjoint (hPartZ n k δ) (hPartX n k δ) :=
  Finset.disjoint_left.mpr fun _ hz hx ↦ by simp only [mem_hPartZ, mem_hPartX] at hz hx; grind

/-- The parts `hPartY`, `hPartZ`, and `hPartX` partition `HGraphVert n k δ`. -/
theorem hPartY_union_hPartZ_union_hPartX (n k δ : ℕ) :
    hPartY n k δ ∪ hPartZ n k δ ∪ hPartX n k δ = Finset.univ := by
  ext v; rcases v with y | (z | x) <;> simp

/-- The dominating clique part $Y$ (`Fin (k + 1)`) of `LGraph n k δ`. -/
def lPartY (n k δ : ℕ) : Finset (LGraphVert n k δ) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- The large clique part $Z$ (`Fin (n - δ - 1)`) of `LGraph n k δ`. -/
def lPartZ (n k δ : ℕ) : Finset (LGraphVert n k δ) :=
  Finset.univ.map ⟨fun z ↦ .inr (.inl z), Sum.inr_injective.comp Sum.inl_injective⟩

/-- The small clique part $X$ (`Fin (δ - k)`) of `LGraph n k δ`. -/
def lPartX (n k δ : ℕ) : Finset (LGraphVert n k δ) :=
  Finset.univ.map ⟨fun x ↦ .inr (.inr x), Sum.inr_injective.comp Sum.inr_injective⟩

/-- Definitional unfolding of `lPartY`. -/
theorem lPartY_def (n k δ : ℕ) :
    lPartY n k δ = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
/-- Definitional unfolding of `lPartZ`. -/
theorem lPartZ_def (n k δ : ℕ) :
    lPartZ n k δ =
      Finset.univ.map ⟨fun z ↦ .inr (.inl z), Sum.inr_injective.comp Sum.inl_injective⟩ := rfl
/-- Definitional unfolding of `lPartX`. -/
theorem lPartX_def (n k δ : ℕ) :
    lPartX n k δ =
      Finset.univ.map ⟨fun x ↦ .inr (.inr x), Sum.inr_injective.comp Sum.inr_injective⟩ := rfl

@[simp, grind =] theorem mem_lPartY {n k δ : ℕ} {v : LGraphVert n k δ} :
    v ∈ lPartY n k δ ↔ ∃ y : Fin (k + 1), v = .inl y := by simp [lPartY_def, eq_comm]
@[simp, grind =] theorem mem_lPartZ {n k δ : ℕ} {v : LGraphVert n k δ} :
    v ∈ lPartZ n k δ ↔ ∃ z : Fin (n - δ - 1), v = .inr (.inl z) := by simp [lPartZ_def, eq_comm]
@[simp, grind =] theorem mem_lPartX {n k δ : ℕ} {v : LGraphVert n k δ} :
    v ∈ lPartX n k δ ↔ ∃ x : Fin (δ - k), v = .inr (.inr x) := by simp [lPartX_def, eq_comm]

@[simp] theorem card_lPartY (n k δ : ℕ) : (lPartY n k δ).card = k + 1 := by simp [lPartY_def]
@[simp] theorem card_lPartZ (n k δ : ℕ) : (lPartZ n k δ).card = n - δ - 1 := by simp [lPartZ_def]
@[simp] theorem card_lPartX (n k δ : ℕ) : (lPartX n k δ).card = δ - k := by simp [lPartX_def]

/-- `lPartY` and `lPartZ` are disjoint. -/
theorem disjoint_lPartY_lPartZ (n k δ : ℕ) : Disjoint (lPartY n k δ) (lPartZ n k δ) :=
  Finset.disjoint_left.mpr fun _ hy hz ↦ by simp only [mem_lPartY, mem_lPartZ] at hy hz; grind

/-- `lPartY` and `lPartX` are disjoint. -/
theorem disjoint_lPartY_lPartX (n k δ : ℕ) : Disjoint (lPartY n k δ) (lPartX n k δ) :=
  Finset.disjoint_left.mpr fun _ hy hx ↦ by simp only [mem_lPartY, mem_lPartX] at hy hx; grind

/-- `lPartZ` and `lPartX` are disjoint. -/
theorem disjoint_lPartZ_lPartX (n k δ : ℕ) : Disjoint (lPartZ n k δ) (lPartX n k δ) :=
  Finset.disjoint_left.mpr fun _ hz hx ↦ by simp only [mem_lPartZ, mem_lPartX] at hz hx; grind

/-- The parts `lPartY`, `lPartZ`, and `lPartX` partition `LGraphVert n k δ`. -/
theorem lPartY_union_lPartZ_union_lPartX (n k δ : ℕ) :
    lPartY n k δ ∪ lPartZ n k δ ∪ lPartX n k δ = Finset.univ := by
  ext v; rcases v with y | (z | x) <;> simp

end VertexPartitions

/-! ### Degrees, minimum degrees, connectivity, and edge counts -/

section DegreesAndConnectivity

private lemma degree_top_fin {m : ℕ} (u : Fin m) :
    (⊤ : SimpleGraph (Fin m)).degree u = m - 1 := by
  simp [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl]

/-- Every vertex in `hPartY` of `HGraph n k δ` has degree `(δ - 1) + (n + k - 2 * δ) + (δ - k)`. -/
theorem degree_HGraph_inl (n k δ : ℕ) (u : Fin δ) :
    (HGraph n k δ).degree (.inl u) = (δ - 1) + (n + k - 2 * δ) + (δ - k) := by
  have hdeg : (HGraph n k δ).degree (.inl u) =
      (⊤ : SimpleGraph (Fin δ)).degree u +
        Fintype.card (Fin (n + k - 2 * δ) ⊕ Fin (δ - k)) :=
    degree_join_inl (G := (⊤ : SimpleGraph (Fin δ)))
      (H := (⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k)))) u
  rw [hdeg, degree_top_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Under `k ≤ δ` and `2 * δ ≤ n + k`, every vertex in `hPartY` of `HGraph n k δ` has degree
`n - 1`. -/
theorem degree_HGraph_inl_of_le {n k δ : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) (u : Fin δ) :
    (HGraph n k δ).degree (.inl u) = n - 1 := by
  have hδ : 1 ≤ δ := Fin.pos u; rw [degree_HGraph_inl]; omega

/-- Every vertex in `hPartZ` of `HGraph n k δ` has degree `δ + (n + k - 2 * δ - 1)`. -/
theorem degree_HGraph_inr_inl (n k δ : ℕ) (u : Fin (n + k - 2 * δ)) :
    (HGraph n k δ).degree (.inr (.inl u)) = δ + (n + k - 2 * δ - 1) := by
  have hdeg : (HGraph n k δ).degree (.inr (.inl u)) =
      ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g
          (⊥ : SimpleGraph (Fin (δ - k)))).degree (.inl u) + Fintype.card (Fin δ) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin δ)))
      (H := (⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k)))) (.inl u)
  rw [hdeg, degree_sum_inl, degree_top_fin, Fintype.card_fin, add_comm]

/-- Under `k ≤ δ` and `2 * δ ≤ n + k`, every vertex in `hPartZ` of `HGraph n k δ` has degree
`n - δ + k - 1`. -/
theorem degree_HGraph_inr_inl_of_le {n k δ : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k)
    (u : Fin (n + k - 2 * δ)) :
    (HGraph n k δ).degree (.inr (.inl u)) = n - δ + k - 1 := by
  have hpos : 1 ≤ n + k - 2 * δ := Fin.pos u; rw [degree_HGraph_inr_inl]; omega

/-- Every vertex in `hPartX` of `HGraph n k δ` has degree `δ`. -/
@[simp] theorem degree_HGraph_inr_inr (n k δ : ℕ) (u : Fin (δ - k)) :
    (HGraph n k δ).degree (.inr (.inr u)) = δ := by
  have hdeg : (HGraph n k δ).degree (.inr (.inr u)) =
      ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g
          (⊥ : SimpleGraph (Fin (δ - k)))).degree (.inr u) + Fintype.card (Fin δ) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin δ)))
      (H := (⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k)))) (.inr u)
  rw [hdeg, degree_sum_inr, bot_degree, zero_add, Fintype.card_fin]

/-- Every vertex in `hPartX n k δ` has degree `δ` in `HGraph n k δ`. -/
theorem degree_HGraph_of_mem_hPartX {n k δ : ℕ} {v : HGraphVert n k δ} (hv : v ∈ hPartX n k δ) :
    (HGraph n k δ).degree v = δ := by
  obtain ⟨x, rfl⟩ := mem_hPartX.mp hv; exact degree_HGraph_inr_inr n k δ x

/-- Every vertex in `lPartY` of `LGraph n k δ` has degree `k + (n - δ - 1) + (δ - k)`. -/
theorem degree_LGraph_inl (n k δ : ℕ) (u : Fin (k + 1)) :
    (LGraph n k δ).degree (.inl u) = k + (n - δ - 1) + (δ - k) := by
  have hdeg : (LGraph n k δ).degree (.inl u) =
      (⊤ : SimpleGraph (Fin (k + 1))).degree u +
        Fintype.card (Fin (n - δ - 1) ⊕ Fin (δ - k)) :=
    degree_join_inl (G := (⊤ : SimpleGraph (Fin (k + 1))))
      (H := (⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k)))) u
  rw [hdeg, degree_top_fin, Nat.add_sub_cancel, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]; omega

/-- Under `k ≤ δ` and `δ + 1 ≤ n`, every vertex in `lPartY` of `LGraph n k δ` has degree `n - 1`. -/
theorem degree_LGraph_inl_of_le {n k δ : ℕ} (hk : k ≤ δ) (hn : δ + 1 ≤ n) (u : Fin (k + 1)) :
    (LGraph n k δ).degree (.inl u) = n - 1 := by rw [degree_LGraph_inl]; omega

/-- Every vertex in `lPartZ` of `LGraph n k δ` has degree `n - δ + k - 1`. -/
@[simp] theorem degree_LGraph_inr_inl (n k δ : ℕ) (u : Fin (n - δ - 1)) :
    (LGraph n k δ).degree (.inr (.inl u)) = n - δ + k - 1 := by
  have hpos : 1 ≤ n - δ - 1 := Fin.pos u
  have hdeg : (LGraph n k δ).degree (.inr (.inl u)) =
      ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g
          (⊤ : SimpleGraph (Fin (δ - k)))).degree (.inl u) + Fintype.card (Fin (k + 1)) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin (k + 1))))
      (H := (⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k)))) (.inl u)
  rw [hdeg, degree_sum_inl, degree_top_fin, Fintype.card_fin]; omega

/-- Every vertex in `lPartX` of `LGraph n k δ` has degree `δ`. -/
@[simp] theorem degree_LGraph_inr_inr (n k δ : ℕ) (u : Fin (δ - k)) :
    (LGraph n k δ).degree (.inr (.inr u)) = δ := by
  have hpos : 1 ≤ δ - k := Fin.pos u
  have hdeg : (LGraph n k δ).degree (.inr (.inr u)) =
      ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g
          (⊤ : SimpleGraph (Fin (δ - k)))).degree (.inr u) + Fintype.card (Fin (k + 1)) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin (k + 1))))
      (H := (⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k)))) (.inr u)
  rw [hdeg, degree_sum_inr, degree_top_fin, Fintype.card_fin]; omega

/-- Every vertex in `lPartX n k δ` has degree `δ` in `LGraph n k δ`. -/
theorem degree_LGraph_of_mem_lPartX {n k δ : ℕ} {v : LGraphVert n k δ} (hv : v ∈ lPartX n k δ) :
    (LGraph n k δ).degree v = δ := by
  obtain ⟨x, rfl⟩ := mem_lPartX.mp hv; exact degree_LGraph_inr_inr n k δ x

/-- For `k < δ`, the minimum degree of `HGraph n k δ` is `δ`. -/
theorem minDegree_HGraph {n k δ : ℕ} (hk : k < δ) : (HGraph n k δ).minDegree = δ := by
  have hXpos : 0 < δ - k := Nat.sub_pos_of_lt hk
  have : Nonempty (HGraphVert n k δ) := ⟨.inr (.inr ⟨0, hXpos⟩)⟩
  refine le_antisymm ?_ ?_
  · calc (HGraph n k δ).minDegree
        ≤ (HGraph n k δ).degree (.inr (.inr ⟨0, hXpos⟩)) := minDegree_le_degree _ _
      _ = δ := degree_HGraph_inr_inr n k δ _
  · refine le_minDegree_of_forall_le_degree (HGraph n k δ) δ ?_
    rintro (u | (u | u))
    · rw [degree_HGraph_inl]; omega
    · rw [degree_HGraph_inr_inl]; have hpos : 1 ≤ n + k - 2 * δ := Fin.pos u; omega
    · rw [degree_HGraph_inr_inr]

/-- For `k < δ` and `2 * δ + 1 ≤ n + k`, the minimum degree of `LGraph n k δ` is `δ`. -/
theorem minDegree_LGraph {n k δ : ℕ} (hk : k < δ) (hn : 2 * δ + 1 ≤ n + k) :
    (LGraph n k δ).minDegree = δ := by
  have hXpos : 0 < δ - k := Nat.sub_pos_of_lt hk
  have : Nonempty (LGraphVert n k δ) := ⟨.inr (.inr ⟨0, hXpos⟩)⟩
  refine le_antisymm ?_ ?_
  · calc (LGraph n k δ).minDegree
        ≤ (LGraph n k δ).degree (.inr (.inr ⟨0, hXpos⟩)) := minDegree_le_degree _ _
      _ = δ := degree_LGraph_inr_inr n k δ _
  · refine le_minDegree_of_forall_le_degree (LGraph n k δ) δ ?_
    rintro (u | (u | u))
    · rw [degree_LGraph_inl]; omega
    · rw [degree_LGraph_inr_inl]; have hpos : 1 ≤ n - δ - 1 := Fin.pos u; omega
    · rw [degree_LGraph_inr_inr]

/-- `HGraph n k δ` is connected whenever `1 ≤ δ`. -/
theorem connected_HGraph {n k δ : ℕ} (hδ : 1 ≤ δ) : (HGraph n k δ).Connected := by
  have : Nonempty (Fin δ) := ⟨⟨0, hδ⟩⟩; exact connected_join_of_left connected_top

/-- `LGraph n k δ` is connected for all `n`, `k`, and `δ`. -/
theorem connected_LGraph (n k δ : ℕ) : (LGraph n k δ).Connected := by
  have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩; exact connected_join_of_left connected_top

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma choose_two_add (x y : ℕ) :
    (x + y).choose 2 = x.choose 2 + x * y + y.choose 2 := by
  have h : 2 * (x + y).choose 2 = 2 * (x.choose 2 + x * y + y.choose 2) := by
    rw [two_mul_choose_two, mul_add, mul_add, two_mul_choose_two, two_mul_choose_two]
    cases x with
    | zero => simp
    | succ x =>
      cases y with
      | zero => simp
      | succ y => simp only [Nat.add_succ_sub_one, Nat.succ_sub_one]; ring
  omega

/-- Exact edge count of `HGraph n k δ` in terms of its summand cardinalities. -/
theorem card_edgeFinset_HGraph_eq (n k δ : ℕ) :
    (HGraph n k δ).edgeFinset.card = (δ + (n + k - 2 * δ)).choose 2 + δ * (δ - k) := by
  have hcard : (HGraph n k δ).edgeFinset.card =
      (⊤ : SimpleGraph (Fin δ)).edgeFinset.card +
        ((⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g
          (⊥ : SimpleGraph (Fin (δ - k)))).edgeFinset.card +
        Fintype.card (Fin δ) * Fintype.card (Fin (n + k - 2 * δ) ⊕ Fin (δ - k)) :=
    card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin δ)))
      (H := (⊤ : SimpleGraph (Fin (n + k - 2 * δ))) ⊕g (⊥ : SimpleGraph (Fin (δ - k))))
  have hbot : ∀ {inst : Fintype (⊥ : SimpleGraph (Fin (δ - k))).edgeSet},
      @Finset.card _ (@edgeFinset _ (⊥ : SimpleGraph (Fin (δ - k))) inst) = 0 := by
    intro inst; simp
  have hadd := choose_two_add δ (n + k - 2 * δ)
  rw [hcard, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_top_eq_card_choose_two, hbot, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  linarith

/-- Under `k ≤ δ` and `2 * δ ≤ n + k`, `HGraph n k δ` has
`(n - δ + k).choose 2 + δ * (δ - k)` edges. -/
theorem card_edgeFinset_HGraph {n k δ : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) :
    (HGraph n k δ).edgeFinset.card = (n - δ + k).choose 2 + δ * (δ - k) := by
  have hsum : δ + (n + k - 2 * δ) = n - δ + k := by omega
  rw [card_edgeFinset_HGraph_eq, hsum]

/-- Exact edge count of `LGraph n k δ` in terms of its summand cardinalities. -/
theorem card_edgeFinset_LGraph_eq (n k δ : ℕ) :
    (LGraph n k δ).edgeFinset.card =
      ((k + 1) + (n - δ - 1)).choose 2 + (k + 1) * (δ - k) + (δ - k).choose 2 := by
  have hcard : (LGraph n k δ).edgeFinset.card =
      (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset.card +
        ((⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g
          (⊤ : SimpleGraph (Fin (δ - k)))).edgeFinset.card +
        Fintype.card (Fin (k + 1)) * Fintype.card (Fin (n - δ - 1) ⊕ Fin (δ - k)) :=
    card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin (k + 1))))
      (H := (⊤ : SimpleGraph (Fin (n - δ - 1))) ⊕g (⊤ : SimpleGraph (Fin (δ - k))))
  have hadd := choose_two_add (k + 1) (n - δ - 1)
  rw [hcard, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  linarith

/-- Under `δ + 1 ≤ n`, `LGraph n k δ` has
`(n - δ + k).choose 2 + (k + 1) * (δ - k) + (δ - k).choose 2` edges. -/
theorem card_edgeFinset_LGraph {n k δ : ℕ} (hn : δ + 1 ≤ n) :
    (LGraph n k δ).edgeFinset.card =
      (n - δ + k).choose 2 + (k + 1) * (δ - k) + (δ - k).choose 2 := by
  have hsum : (k + 1) + (n - δ - 1) = n - δ + k := by omega
  rw [card_edgeFinset_LGraph_eq, hsum]

/-- For `k + 2 ≤ δ` and `2 * δ ≤ n + k`, `LGraph n k δ` has strictly fewer edges than
`HGraph n k δ`. -/
theorem card_edgeFinset_LGraph_lt_HGraph {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * δ ≤ n + k) :
    (LGraph n k δ).edgeFinset.card < (HGraph n k δ).edgeFinset.card := by
  have hn1 : δ + 1 ≤ n := by omega
  rw [card_edgeFinset_LGraph hn1, card_edgeFinset_HGraph (by omega) hn]
  obtain ⟨m, hm⟩ : ∃ m, δ - k = m + 2 := ⟨δ - k - 2, by omega⟩
  have hδ : δ = k + (m + 2) := by omega
  suffices h2 : 2 * ((k + 1) * (δ - k) + (δ - k).choose 2) < 2 * (δ * (δ - k)) by omega
  rw [mul_add, two_mul_choose_two, hm, hδ]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]; nlinarith

/-- For `k ≤ δ`, `2 * (δ + 1) ≤ n + k`, and `3 * δ + 3 ≤ n + 2 * k`,
`HGraph n k (δ + 1)` has strictly fewer edges than `HGraph n k δ`. -/
theorem card_edgeFinset_HGraph_succ_lt_HGraph {n k δ : ℕ} (hk : k ≤ δ)
    (hn1 : 2 * (δ + 1) ≤ n + k) (hn2 : 3 * δ + 3 ≤ n + 2 * k) :
    (HGraph n k (δ + 1)).edgeFinset.card < (HGraph n k δ).edgeFinset.card := by
  have hn0 : 2 * δ ≤ n + k := by omega
  rw [card_edgeFinset_HGraph (by omega) hn1, card_edgeFinset_HGraph hk hn0]
  set m := n - (δ + 1) + k
  have hm : n - δ + k = m + 1 := by omega
  have hdk : δ + 1 - k = (δ - k) + 1 := by omega
  have hch : (m + 1).choose 2 = m.choose 2 + m := by rw [choose_two_add m 1]; simp
  have hmul : (δ + 1) * ((δ - k) + 1) = δ * (δ - k) + (δ - k) + δ + 1 := by ring
  rw [hm, hch, hdk, hmul]; omega

/-- Convenience form of `card_edgeFinset_HGraph_succ_lt_HGraph` for `k < δ` and
`6 * δ - 5 * k + 5 ≤ n`. -/
theorem card_edgeFinset_HGraph_succ_lt_HGraph_of_fkl_bound {n k δ : ℕ} (hk : k < δ)
    (hn : 6 * δ - 5 * k + 5 ≤ n) :
    (HGraph n k (δ + 1)).edgeFinset.card < (HGraph n k δ).edgeFinset.card :=
  card_edgeFinset_HGraph_succ_lt_HGraph (by omega) (by omega) (by omega)

end DegreesAndConnectivity

/-! ### Spanning subgraph containment -/

section SpanningSubgraphOf

/-- A graph `G : SimpleGraph V` is a *spanning subgraph* of `H : SimpleGraph W` if there exists a
bijection `e : V ≃ W` such that `G ≤ H.comap e`. -/
def IsSpanningSubgraphOf {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V ≃ W, G ≤ H.comap e

/-- Definitional unfolding of `IsSpanningSubgraphOf`. -/
theorem isSpanningSubgraphOf_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsSpanningSubgraphOf G H = ∃ e : V ≃ W, G ≤ H.comap e := rfl

@[grind =] theorem isSpanningSubgraphOf_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsSpanningSubgraphOf G H ↔ ∃ e : V ≃ W, G ≤ H.comap e := Iff.rfl

/-- Reflexivity of `IsSpanningSubgraphOf`. -/
@[refl] theorem IsSpanningSubgraphOf.refl {V : Type*} (G : SimpleGraph V) :
    IsSpanningSubgraphOf G G := ⟨Equiv.refl V, by simp⟩

/-- Reflexivity of `IsSpanningSubgraphOf` with implicit graph argument. -/
theorem IsSpanningSubgraphOf.rfl {V : Type*} {G : SimpleGraph V} :
    IsSpanningSubgraphOf G G := .refl G

/-- Every subgraph `G ≤ H` on the same vertex type is a spanning subgraph of `H`. -/
theorem IsSpanningSubgraphOf.of_le {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) :
    IsSpanningSubgraphOf G H := ⟨Equiv.refl V, by simpa using h⟩

/-- Transitivity of `IsSpanningSubgraphOf`. -/
@[trans] theorem IsSpanningSubgraphOf.trans {V W U : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (hGH : IsSpanningSubgraphOf G H) (hHK : IsSpanningSubgraphOf H K) :
    IsSpanningSubgraphOf G K := by
  obtain ⟨e₁, he₁⟩ := hGH; obtain ⟨e₂, he₂⟩ := hHK
  exact ⟨e₁.trans e₂, fun _ _ hadj ↦ he₂ (he₁ hadj)⟩

/-- Left monotonicity of `IsSpanningSubgraphOf`. -/
theorem IsSpanningSubgraphOf.mono_left {V W : Type*} {G₁ G₂ : SimpleGraph V}
    {H : SimpleGraph W} (h12 : G₁ ≤ G₂) (h2 : IsSpanningSubgraphOf G₂ H) :
    IsSpanningSubgraphOf G₁ H := (IsSpanningSubgraphOf.of_le h12).trans h2

/-- Right monotonicity of `IsSpanningSubgraphOf`. -/
theorem IsSpanningSubgraphOf.mono_right {V W : Type*} {G : SimpleGraph V}
    {H₁ H₂ : SimpleGraph W} (h1 : IsSpanningSubgraphOf G H₁) (h12 : H₁ ≤ H₂) :
    IsSpanningSubgraphOf G H₂ := h1.trans (IsSpanningSubgraphOf.of_le h12)

/-- An edge-deleted graph `H.deleteEdges s` is a spanning subgraph of `H`. -/
theorem IsSpanningSubgraphOf.of_deleteEdges {W : Type*} (H : SimpleGraph W) (s : Set (Sym2 W)) :
    IsSpanningSubgraphOf (H.deleteEdges s) H := IsSpanningSubgraphOf.of_le (deleteEdges_le s)

/-- Any graph isomorphism witnesses spanning subgraph containment. -/
theorem Iso.isSpanningSubgraphOf {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsSpanningSubgraphOf G H := ⟨e.toEquiv, fun _ _ hadj ↦ e.map_adj_iff.mpr hadj⟩

/-- Nonempty isomorphism implies spanning subgraph containment. -/
theorem isSpanningSubgraphOf_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Nonempty (G ≃g H)) : IsSpanningSubgraphOf G H := h.elim Iso.isSpanningSubgraphOf

/-- Graph isomorphisms preserve `IsSpanningSubgraphOf` on both sides. -/
theorem Iso.isSpanningSubgraphOf_congr {V V' W W' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') :
    IsSpanningSubgraphOf G H ↔ IsSpanningSubgraphOf G' H' :=
  ⟨fun h ↦ ((Iso.isSpanningSubgraphOf e₁.symm).trans h).trans (Iso.isSpanningSubgraphOf e₂),
   fun h ↦ ((Iso.isSpanningSubgraphOf e₁).trans h).trans (Iso.isSpanningSubgraphOf e₂.symm)⟩

/-- Every spanning subgraph of `H` is contained in `H` in the sense of `SimpleGraph.IsContained`. -/
theorem IsSpanningSubgraphOf.isContained {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsSpanningSubgraphOf G H) : G ⊑ H := by
  obtain ⟨e, he⟩ := h; exact ⟨⟨e, fun hadj ↦ he hadj⟩, e.injective⟩

/-- A spanning subgraph has the same number of vertices as the host graph. -/
theorem IsSpanningSubgraphOf.card_verts_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsSpanningSubgraphOf G H) :
    Fintype.card V = Fintype.card W := by obtain ⟨e, _⟩ := h; exact Fintype.card_congr e

/-- A spanning subgraph has minimum degree at most the host graph's minimum degree. -/
theorem IsSpanningSubgraphOf.minDegree_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : IsSpanningSubgraphOf G H) : G.minDegree ≤ H.minDegree := by
  obtain ⟨e, he⟩ := h
  have hle : G.comap e.symm ≤ H := fun _ _ hadj ↦ by simpa [comap_adj] using he hadj
  rw [← (Iso.comap e.symm G).minDegree_eq]; exact minDegree_le_minDegree hle

/-- A spanning subgraph has at most as many edges as the host graph. -/
theorem IsSpanningSubgraphOf.card_edgeFinset_le {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : IsSpanningSubgraphOf G H) : G.edgeFinset.card ≤ H.edgeFinset.card := by
  obtain ⟨e, he⟩ := h
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  let _ : Fintype (G.comap e.symm).edgeSet := Fintype.ofEquiv G.edgeSet iso.symm.mapEdgeSet
  have hle : G.comap e.symm ≤ H := fun _ _ hadj ↦ by simpa [comap_adj] using he hadj
  rw [← iso.card_edgeFinset_eq]; exact Finset.card_le_card (edgeFinset_mono hle)

/-- A spanning subgraph with the same edge count as its host is isomorphic to the host graph. -/
theorem IsSpanningSubgraphOf.iso_of_card_edgeFinset_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : IsSpanningSubgraphOf G H) (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  obtain ⟨e, he⟩ := h
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  let _ : Fintype (G.comap e.symm).edgeSet := Fintype.ofEquiv G.edgeSet iso.symm.mapEdgeSet
  have hle : G.comap e.symm ≤ H := fun _ _ hadj ↦ by simpa [comap_adj] using he hadj
  have hsub : (G.comap e.symm).edgeFinset ⊆ H.edgeFinset := edgeFinset_mono hle
  have hcard' : H.edgeFinset.card ≤ (G.comap e.symm).edgeFinset.card := by
    rw [iso.card_edgeFinset_eq, hcard]
  have heq : G.comap e.symm = H := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub hcard')
  exact ⟨heq ▸ iso.symm⟩

/-- A spanning subgraph has the same edge count as its host if and only if they are isomorphic. -/
theorem IsSpanningSubgraphOf.card_edgeFinset_eq_iff_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : IsSpanningSubgraphOf G H) : G.edgeFinset.card = H.edgeFinset.card ↔ Nonempty (G ≃g H) :=
  ⟨h.iso_of_card_edgeFinset_eq, fun ⟨e⟩ ↦ e.card_edgeFinset_eq⟩

/-- `G` is isomorphic to `H` iff `G` is a spanning subgraph of `H` with the same edge count. -/
theorem isSpanningSubgraphOf_and_card_edgeFinset_eq_iff_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet] :
    (IsSpanningSubgraphOf G H ∧ G.edgeFinset.card = H.edgeFinset.card) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨h, hcard⟩ ↦ h.iso_of_card_edgeFinset_eq hcard,
   fun ⟨e⟩ ↦ ⟨Iso.isSpanningSubgraphOf e, e.card_edgeFinset_eq⟩⟩

end SpanningSubgraphOf

/-! ### Core edge sets and edge-deletion extremal families -/

section CoreEdgesAndFamilies

/-- The core edge set $E_1(H_{n,k,\delta})$ of `HGraph n k δ`: all edges with both
endpoints in `hPartY n k δ ∪ hPartZ n k δ` (equivalently, neither endpoint in `hPartX n k δ`). -/
def hGraphCoreEdges (n k δ : ℕ) : Finset (Sym2 (HGraphVert n k δ)) :=
  (HGraph n k δ).edgeFinset ∩ (hPartY n k δ ∪ hPartZ n k δ).sym2

/-- Definitional unfolding of `hGraphCoreEdges`. -/
theorem hGraphCoreEdges_def (n k δ : ℕ) :
    hGraphCoreEdges n k δ = (HGraph n k δ).edgeFinset ∩ (hPartY n k δ ∪ hPartZ n k δ).sym2 := rfl

/-- Every core edge of `HGraph n k δ` is an edge of `HGraph n k δ`. -/
theorem hGraphCoreEdges_subset (n k δ : ℕ) :
    hGraphCoreEdges n k δ ⊆ (HGraph n k δ).edgeFinset := Finset.inter_subset_left

@[simp, grind =]
theorem mem_hGraphCoreEdges {n k δ : ℕ} {e : Sym2 (HGraphVert n k δ)} :
    e ∈ hGraphCoreEdges n k δ ↔
      e ∈ (HGraph n k δ).edgeFinset ∧ ∀ v ∈ e, v ∉ hPartX n k δ := by
  simp only [hGraphCoreEdges_def, Finset.mem_inter, Finset.mem_sym2_iff, Finset.mem_union]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rcases v with y | (z | x) <;> simp

/-- Membership in `hGraphCoreEdges` for an explicit pair `s(u, v)`. -/
theorem mk_mem_hGraphCoreEdges {n k δ : ℕ} {u v : HGraphVert n k δ} :
    s(u, v) ∈ hGraphCoreEdges n k δ ↔
      (HGraph n k δ).Adj u v ∧ u ∉ hPartX n k δ ∧ v ∉ hPartX n k δ := by
  simp [mem_hGraphCoreEdges, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private lemma card_coreEdges_eq {W α : Type*} [Fintype α]
    {H : SimpleGraph W} (core : Finset (Sym2 W)) (sX : Finset W) (f : α ↪ W)
    (hmem : ∀ u v : W, s(u, v) ∈ core ↔ H.Adj u v ∧ u ∉ sX ∧ v ∉ sX)
    (hadj : ∀ a b : α, a ≠ b → H.Adj (f a) (f b))
    (hnotX : ∀ a : α, f a ∉ sX)
    (hsurj : ∀ w : W, w ∉ sX → ∃ a : α, f a = w) :
    core.card = (Fintype.card α).choose 2 := by
  classical
  have heq : core = (⊤ : SimpleGraph α).edgeFinset.map f.sym2Map := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      rw [hmem, Finset.mem_map]
      constructor
      · rintro ⟨huv, hu, hv⟩
        obtain ⟨a, rfl⟩ := hsurj u hu
        obtain ⟨b, rfl⟩ := hsurj v hv
        have hab : a ≠ b := fun h ↦ huv.ne (congrArg f h)
        exact ⟨s(a, b), by simp [hab], rfl⟩
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | h a b =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj, Embedding.sym2Map_apply,
            Sym2.map_mk, Sym2.eq_iff] at he' hmap
          have hfab : H.Adj (f a) (f b) := hadj a b he'
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hfab, hnotX a, hnotX b⟩
          · exact ⟨hfab.symm, hnotX b, hnotX a⟩
  rw [heq, Finset.card_map, card_edgeFinset_top_eq_card_choose_two]

private def hCoreVertEmb (n k δ : ℕ) : Fin δ ⊕ Fin (n + k - 2 * δ) ↪ HGraphVert n k δ where
  toFun | .inl y => .inl y | .inr z => .inr (.inl z)
  inj' a b h := by rcases a with y | z <;> rcases b with y' | z' <;> simp_all

@[simp] private lemma hCoreVertEmb_inl (n k δ : ℕ) (y : Fin δ) :
    hCoreVertEmb n k δ (.inl y) = .inl y := rfl
@[simp] private lemma hCoreVertEmb_inr (n k δ : ℕ) (z : Fin (n + k - 2 * δ)) :
    hCoreVertEmb n k δ (.inr z) = .inr (.inl z) := rfl

/-- Exact cardinality of `hGraphCoreEdges n k δ`. -/
theorem card_hGraphCoreEdges_eq (n k δ : ℕ) :
    (hGraphCoreEdges n k δ).card = (δ + (n + k - 2 * δ)).choose 2 := by
  have h := card_coreEdges_eq (hGraphCoreEdges n k δ) (hPartX n k δ) (hCoreVertEmb n k δ)
    (fun _ _ ↦ mk_mem_hGraphCoreEdges)
    (fun a b hab ↦ by rcases a with y | z <;> rcases b with y' | z' <;> simp_all)
    (fun a ↦ by rcases a with y | z <;> simp)
    (fun w hw ↦ by
      rcases w with y | (z | x)
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr z, rfl⟩
      · simp at hw)
  simpa [Fintype.card_sum] using h

/-- Under `k ≤ δ` and `2 * δ ≤ n + k`, `hGraphCoreEdges n k δ` has
`(n - δ + k).choose 2` edges. -/
theorem card_hGraphCoreEdges {n k δ : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) :
    (hGraphCoreEdges n k δ).card = (n - δ + k).choose 2 := by
  have hsum : δ + (n + k - 2 * δ) = n - δ + k := by omega
  rw [card_hGraphCoreEdges_eq, hsum]

/-- The core edge set $E_1(L_{n,k,\delta})$ of `LGraph n k δ`: all edges with both
endpoints in `lPartY n k δ ∪ lPartZ n k δ` (equivalently, neither endpoint in `lPartX n k δ`). -/
def lGraphCoreEdges (n k δ : ℕ) : Finset (Sym2 (LGraphVert n k δ)) :=
  (LGraph n k δ).edgeFinset ∩ (lPartY n k δ ∪ lPartZ n k δ).sym2

/-- Definitional unfolding of `lGraphCoreEdges`. -/
theorem lGraphCoreEdges_def (n k δ : ℕ) :
    lGraphCoreEdges n k δ = (LGraph n k δ).edgeFinset ∩ (lPartY n k δ ∪ lPartZ n k δ).sym2 := rfl

/-- Every core edge of `LGraph n k δ` is an edge of `LGraph n k δ`. -/
theorem lGraphCoreEdges_subset (n k δ : ℕ) :
    lGraphCoreEdges n k δ ⊆ (LGraph n k δ).edgeFinset := Finset.inter_subset_left

@[simp, grind =]
theorem mem_lGraphCoreEdges {n k δ : ℕ} {e : Sym2 (LGraphVert n k δ)} :
    e ∈ lGraphCoreEdges n k δ ↔
      e ∈ (LGraph n k δ).edgeFinset ∧ ∀ v ∈ e, v ∉ lPartX n k δ := by
  simp only [lGraphCoreEdges_def, Finset.mem_inter, Finset.mem_sym2_iff, Finset.mem_union]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rcases v with y | (z | x) <;> simp

/-- Membership in `lGraphCoreEdges` for an explicit pair `s(u, v)`. -/
theorem mk_mem_lGraphCoreEdges {n k δ : ℕ} {u v : LGraphVert n k δ} :
    s(u, v) ∈ lGraphCoreEdges n k δ ↔
      (LGraph n k δ).Adj u v ∧ u ∉ lPartX n k δ ∧ v ∉ lPartX n k δ := by
  simp [mem_lGraphCoreEdges, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private def lCoreVertEmb (n k δ : ℕ) : Fin (k + 1) ⊕ Fin (n - δ - 1) ↪ LGraphVert n k δ where
  toFun | .inl y => .inl y | .inr z => .inr (.inl z)
  inj' a b h := by rcases a with y | z <;> rcases b with y' | z' <;> simp_all

@[simp] private lemma lCoreVertEmb_inl (n k δ : ℕ) (y : Fin (k + 1)) :
    lCoreVertEmb n k δ (.inl y) = .inl y := rfl
@[simp] private lemma lCoreVertEmb_inr (n k δ : ℕ) (z : Fin (n - δ - 1)) :
    lCoreVertEmb n k δ (.inr z) = .inr (.inl z) := rfl

/-- Exact cardinality of `lGraphCoreEdges n k δ`. -/
theorem card_lGraphCoreEdges_eq (n k δ : ℕ) :
    (lGraphCoreEdges n k δ).card = ((k + 1) + (n - δ - 1)).choose 2 := by
  have h := card_coreEdges_eq (lGraphCoreEdges n k δ) (lPartX n k δ) (lCoreVertEmb n k δ)
    (fun _ _ ↦ mk_mem_lGraphCoreEdges)
    (fun a b hab ↦ by rcases a with y | z <;> rcases b with y' | z' <;> simp_all)
    (fun a ↦ by rcases a with y | z <;> simp)
    (fun w hw ↦ by
      rcases w with y | (z | x)
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr z, rfl⟩
      · simp at hw)
  simpa [Fintype.card_sum] using h

/-- Under `δ + 1 ≤ n`, `lGraphCoreEdges n k δ` has `(n - δ + k).choose 2` edges. -/
theorem card_lGraphCoreEdges {n k δ : ℕ} (hn : δ + 1 ≤ n) :
    (lGraphCoreEdges n k δ).card = (n - δ + k).choose 2 := by
  have hsum : (k + 1) + (n - δ - 1) = n - δ + k := by omega
  rw [card_lGraphCoreEdges_eq, hsum]

/-- The extremal deletion family $\mathcal{H}_{n,k,\delta}^{(1)}$: graphs isomorphic to
`(HGraph n k δ).deleteEdges (E' : Set _)` with `E' ⊆ hGraphCoreEdges n k δ` and
`E'.card ≤ δ * (δ - k) / 4`. -/
def IsInHFamily1 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ hGraphCoreEdges n k δ, E'.card ≤ δ * (δ - k) / 4 ∧
    Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ))))

/-- The residual deletion family $\mathcal{H}_{n,k,\delta}^{(2)}$: graphs isomorphic to
`(HGraph n k δ).deleteEdges (E' : Set _)` with `E' ⊆ hGraphCoreEdges n k δ` and
`δ * (δ - k) / 4 + 1 ≤ E'.card`. -/
def IsInHFamily2 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ hGraphCoreEdges n k δ, δ * (δ - k) / 4 + 1 ≤ E'.card ∧
    Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ))))

/-- The extremal deletion family $\mathcal{L}_{n,k,\delta}^{(1)}$: graphs isomorphic to
`(LGraph n k δ).deleteEdges (E' : Set _)` with `E' ⊆ lGraphCoreEdges n k δ` and
`E'.card ≤ (k + 1) * (δ - k) / 4`. -/
def IsInLFamily1 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ lGraphCoreEdges n k δ, E'.card ≤ (k + 1) * (δ - k) / 4 ∧
    Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ))))

/-- The residual deletion family $\mathcal{L}_{n,k,\delta}^{(2)}$: graphs isomorphic to
`(LGraph n k δ).deleteEdges (E' : Set _)` with `E' ⊆ lGraphCoreEdges n k δ` and
`(k + 1) * (δ - k) / 4 + 1 ≤ E'.card`. -/
def IsInLFamily2 (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E' ⊆ lGraphCoreEdges n k δ, (k + 1) * (δ - k) / 4 + 1 ≤ E'.card ∧
    Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ))))

/-- Definitional unfolding of `IsInHFamily1`. -/
theorem isInHFamily1_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsInHFamily1 n k δ G =
      (∃ E' ⊆ hGraphCoreEdges n k δ, E'.card ≤ δ * (δ - k) / 4 ∧
        Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ))))) := rfl
/-- Definitional unfolding of `IsInHFamily2`. -/
theorem isInHFamily2_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsInHFamily2 n k δ G =
      (∃ E' ⊆ hGraphCoreEdges n k δ, δ * (δ - k) / 4 + 1 ≤ E'.card ∧
        Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ))))) := rfl
/-- Definitional unfolding of `IsInLFamily1`. -/
theorem isInLFamily1_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsInLFamily1 n k δ G =
      (∃ E' ⊆ lGraphCoreEdges n k δ, E'.card ≤ (k + 1) * (δ - k) / 4 ∧
        Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ))))) := rfl
/-- Definitional unfolding of `IsInLFamily2`. -/
theorem isInLFamily2_def (n k δ : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsInLFamily2 n k δ G =
      (∃ E' ⊆ lGraphCoreEdges n k δ, (k + 1) * (δ - k) / 4 + 1 ≤ E'.card ∧
        Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ))))) := rfl

@[grind =] theorem isInHFamily1_iff {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsInHFamily1 n k δ G ↔
      ∃ E' ⊆ hGraphCoreEdges n k δ, E'.card ≤ δ * (δ - k) / 4 ∧
        Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))) := Iff.rfl
@[grind =] theorem isInHFamily2_iff {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsInHFamily2 n k δ G ↔
      ∃ E' ⊆ hGraphCoreEdges n k δ, δ * (δ - k) / 4 + 1 ≤ E'.card ∧
        Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))) := Iff.rfl
@[grind =] theorem isInLFamily1_iff {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsInLFamily1 n k δ G ↔
      ∃ E' ⊆ lGraphCoreEdges n k δ, E'.card ≤ (k + 1) * (δ - k) / 4 ∧
        Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) := Iff.rfl
@[grind =] theorem isInLFamily2_iff {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsInLFamily2 n k δ G ↔
      ∃ E' ⊆ lGraphCoreEdges n k δ, (k + 1) * (δ - k) / 4 + 1 ≤ E'.card ∧
        Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) := Iff.rfl

/-- Graph isomorphisms preserve `IsInHFamily1`. -/
theorem Iso.isInHFamily1_iff {n k δ : ℕ} {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsInHFamily1 n k δ G ↔ IsInHFamily1 n k δ G' :=
  ⟨fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans iso⟩⟩,
   fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans iso⟩⟩⟩

/-- Graph isomorphisms preserve `IsInHFamily2`. -/
theorem Iso.isInHFamily2_iff {n k δ : ℕ} {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsInHFamily2 n k δ G ↔ IsInHFamily2 n k δ G' :=
  ⟨fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans iso⟩⟩,
   fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans iso⟩⟩⟩

/-- Graph isomorphisms preserve `IsInLFamily1`. -/
theorem Iso.isInLFamily1_iff {n k δ : ℕ} {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsInLFamily1 n k δ G ↔ IsInLFamily1 n k δ G' :=
  ⟨fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans iso⟩⟩,
   fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans iso⟩⟩⟩

/-- Graph isomorphisms preserve `IsInLFamily2`. -/
theorem Iso.isInLFamily2_iff {n k δ : ℕ} {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    IsInLFamily2 n k δ G ↔ IsInLFamily2 n k δ G' :=
  ⟨fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.symm.trans iso⟩⟩,
   fun ⟨E', hE', hc, ⟨iso⟩⟩ ↦ ⟨E', hE', hc, ⟨e.trans iso⟩⟩⟩

end CoreEdgesAndFamilies

/-! ### Structural characterizations, decomposition, and connectivity -/

section StructuralCharacterization

/-- `HGraph n k δ` belongs to `IsInHFamily1 n k δ`. -/
theorem HGraph_mem_isInHFamily1 (n k δ : ℕ) : IsInHFamily1 n k δ (HGraph n k δ) :=
  ⟨∅, Finset.empty_subset _, Nat.zero_le _,
    ⟨by simpa [deleteEdges_empty] using (Iso.refl : HGraph n k δ ≃g HGraph n k δ)⟩⟩

/-- `LGraph n k δ` belongs to `IsInLFamily1 n k δ`. -/
theorem LGraph_mem_isInLFamily1 (n k δ : ℕ) : IsInLFamily1 n k δ (LGraph n k δ) :=
  ⟨∅, Finset.empty_subset _, Nat.zero_le _,
    ⟨by simpa [deleteEdges_empty] using (Iso.refl : LGraph n k δ ≃g LGraph n k δ)⟩⟩

/-- A core-edge deletion of `HGraph n k δ` with `≤ δ * (δ - k) / 4` deleted edges lies in
`IsInHFamily1 n k δ`. -/
theorem deleteEdges_mem_isInHFamily1 {n k δ : ℕ}
    {E' : Finset (Sym2 (HGraphVert n k δ))} (hE' : E' ⊆ hGraphCoreEdges n k δ)
    (hcard : E'.card ≤ δ * (δ - k) / 4) :
    IsInHFamily1 n k δ ((HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))) :=
  ⟨E', hE', hcard, ⟨Iso.refl⟩⟩

/-- A core-edge deletion of `HGraph n k δ` with `δ * (δ - k) / 4 + 1 ≤ E'.card` lies in
`IsInHFamily2 n k δ`. -/
theorem deleteEdges_mem_isInHFamily2 {n k δ : ℕ}
    {E' : Finset (Sym2 (HGraphVert n k δ))} (hE' : E' ⊆ hGraphCoreEdges n k δ)
    (hcard : δ * (δ - k) / 4 + 1 ≤ E'.card) :
    IsInHFamily2 n k δ ((HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))) :=
  ⟨E', hE', hcard, ⟨Iso.refl⟩⟩

/-- A core-edge deletion of `LGraph n k δ` with `≤ (k + 1) * (δ - k) / 4` deleted edges lies in
`IsInLFamily1 n k δ`. -/
theorem deleteEdges_mem_isInLFamily1 {n k δ : ℕ}
    {E' : Finset (Sym2 (LGraphVert n k δ))} (hE' : E' ⊆ lGraphCoreEdges n k δ)
    (hcard : E'.card ≤ (k + 1) * (δ - k) / 4) :
    IsInLFamily1 n k δ ((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) :=
  ⟨E', hE', hcard, ⟨Iso.refl⟩⟩

/-- A core-edge deletion of `LGraph n k δ` with `(k + 1) * (δ - k) / 4 + 1 ≤ E'.card` lies in
`IsInLFamily2 n k δ`. -/
theorem deleteEdges_mem_isInLFamily2 {n k δ : ℕ}
    {E' : Finset (Sym2 (LGraphVert n k δ))} (hE' : E' ⊆ lGraphCoreEdges n k δ)
    (hcard : (k + 1) * (δ - k) / 4 + 1 ≤ E'.card) :
    IsInLFamily2 n k δ ((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) :=
  ⟨E', hE', hcard, ⟨Iso.refl⟩⟩

/-- Every graph in `IsInHFamily1 n k δ` is a spanning subgraph of `HGraph n k δ`. -/
theorem IsInHFamily1.isSpanningSubgraphOf {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (h : IsInHFamily1 n k δ G) : IsSpanningSubgraphOf G (HGraph n k δ) := by
  obtain ⟨_, _, _, ⟨iso⟩⟩ := h; exact (Iso.isSpanningSubgraphOf iso).trans (.of_deleteEdges _ _)

/-- Every graph in `IsInHFamily2 n k δ` is a spanning subgraph of `HGraph n k δ`. -/
theorem IsInHFamily2.isSpanningSubgraphOf {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (h : IsInHFamily2 n k δ G) : IsSpanningSubgraphOf G (HGraph n k δ) := by
  obtain ⟨_, _, _, ⟨iso⟩⟩ := h; exact (Iso.isSpanningSubgraphOf iso).trans (.of_deleteEdges _ _)

/-- Every graph in `IsInLFamily1 n k δ` is a spanning subgraph of `LGraph n k δ`. -/
theorem IsInLFamily1.isSpanningSubgraphOf {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (h : IsInLFamily1 n k δ G) : IsSpanningSubgraphOf G (LGraph n k δ) := by
  obtain ⟨_, _, _, ⟨iso⟩⟩ := h; exact (Iso.isSpanningSubgraphOf iso).trans (.of_deleteEdges _ _)

/-- Every graph in `IsInLFamily2 n k δ` is a spanning subgraph of `LGraph n k δ`. -/
theorem IsInLFamily2.isSpanningSubgraphOf {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (h : IsInLFamily2 n k δ G) : IsSpanningSubgraphOf G (LGraph n k δ) := by
  obtain ⟨_, _, _, ⟨iso⟩⟩ := h; exact (Iso.isSpanningSubgraphOf iso).trans (.of_deleteEdges _ _)

private lemma card_eq_of_iso_deleteEdges {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {E₁ E₂ : Finset (Sym2 W)}
    (h1 : E₁ ⊆ H.edgeFinset) (h2 : E₂ ⊆ H.edgeFinset)
    (e : H.deleteEdges (E₁ : Set (Sym2 W)) ≃g H.deleteEdges (E₂ : Set (Sym2 W))) :
    E₁.card = E₂.card := by
  classical
  have hcard := e.card_edgeFinset_eq
  simp only [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset h1,
    Finset.card_sdiff_of_subset h2] at hcard
  have hle1 : E₁.card ≤ H.edgeFinset.card := Finset.card_le_card h1
  have hle2 : E₂.card ≤ H.edgeFinset.card := Finset.card_le_card h2
  omega

/-- The families `IsInHFamily1 n k δ` and `IsInHFamily2 n k δ` are disjoint. -/
theorem not_isInHFamily1_and_isInHFamily2 {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    ¬ (IsInHFamily1 n k δ G ∧ IsInHFamily2 n k δ G) := by
  rintro ⟨⟨E₁, hE₁, hc₁, ⟨e₁⟩⟩, ⟨E₂, hE₂, hc₂, ⟨e₂⟩⟩⟩
  have hcard := card_eq_of_iso_deleteEdges
    (hE₁.trans (hGraphCoreEdges_subset n k δ))
    (hE₂.trans (hGraphCoreEdges_subset n k δ)) (e₁.symm.trans e₂)
  omega

/-- The families `IsInLFamily1 n k δ` and `IsInLFamily2 n k δ` are disjoint. -/
theorem not_isInLFamily1_and_isInLFamily2 {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} :
    ¬ (IsInLFamily1 n k δ G ∧ IsInLFamily2 n k δ G) := by
  rintro ⟨⟨E₁, hE₁, hc₁, ⟨e₁⟩⟩, ⟨E₂, hE₂, hc₂, ⟨e₂⟩⟩⟩
  have hcard := card_eq_of_iso_deleteEdges
    (hE₁.trans (lGraphCoreEdges_subset n k δ))
    (hE₂.trans (lGraphCoreEdges_subset n k δ)) (e₁.symm.trans e₂)
  omega

private lemma notMem_edgeFinset_sdiff_of_degree_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G' H : SimpleGraph W} [DecidableRel G'.Adj] [DecidableRel H.Adj]
    (hle : G' ≤ H) {δ : ℕ} (hmin : δ ≤ G'.minDegree)
    {u : W} (hdeg : H.degree u = δ) {e : Sym2 W} (he : e ∈ H.edgeFinset \ G'.edgeFinset) :
    u ∉ e := by
  intro hu
  rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h v w =>
    rw [mem_edgeSet, mem_edgeSet] at he
    have hadj : ∃ z, H.Adj u z ∧ ¬ G'.Adj u z := by
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact ⟨w, he.1, he.2⟩
      · exact ⟨v, he.1.symm, fun h ↦ he.2 h.symm⟩
    obtain ⟨z, hzH, hzG⟩ := hadj
    have hssub : G'.neighborFinset u ⊂ H.neighborFinset u := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · rw [mem_neighborFinset] at hx ⊢; exact hle hx
      · exact hzG ((mem_neighborFinset G' u z).mp (heq ▸ (mem_neighborFinset H u z).mpr hzH))
    have hlt : G'.degree u < H.degree u := by
      simpa only [card_neighborFinset_eq_degree] using Finset.card_lt_card hssub
    have hle_deg : δ ≤ G'.degree u := hmin.trans (G'.minDegree_le_degree u)
    omega

private lemma exists_iso_deleteEdges_core {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsub : IsSpanningSubgraphOf G H) {δ : ℕ} (hmin : δ ≤ G.minDegree)
    (core : Finset (Sym2 W)) (sX : Finset W)
    (hcore : ∀ e, e ∈ core ↔ e ∈ H.edgeFinset ∧ ∀ v ∈ e, v ∉ sX)
    (hdegX : ∀ v ∈ sX, H.degree v = δ) :
    ∃ E' ⊆ core, Nonempty (G ≃g H.deleteEdges (E' : Set (Sym2 W))) := by
  classical
  obtain ⟨e, he⟩ := hsub
  let G' : SimpleGraph W := G.comap e.symm
  have iso : G ≃g G' := (Iso.comap e.symm G).symm
  have hle : G' ≤ H := fun _ _ hadj ↦ by simpa [G', comap_adj] using he hadj
  have hmin' : δ ≤ G'.minDegree := by simpa [← iso.minDegree_eq] using hmin
  let E' : Finset (Sym2 W) := H.edgeFinset \ G'.edgeFinset
  have hdel : H.deleteEdges (E' : Set (Sym2 W)) = G' := by
    have hset : (E' : Set (Sym2 W)) = H.edgeSet \ G'.edgeSet := by simp [E', Finset.coe_sdiff]
    rw [hset, deleteEdges_sdiff_eq_of_le hle]
  refine ⟨E', fun a ha ↦ (hcore a).mpr ⟨(Finset.mem_sdiff.mp ha).1, fun u hu huX ↦ ?_⟩,
    ⟨hdel ▸ iso⟩⟩
  exact notMem_edgeFinset_sdiff_of_degree_eq hle hmin' (hdegX u huX) ha hu

/-- Any spanning subgraph `G` of `HGraph n k δ` with minimum degree at least `δ`
is isomorphic to `(HGraph n k δ).deleteEdges (E' : Set _)` for some core edge set
`E' ⊆ hGraphCoreEdges n k δ`. -/
theorem exists_iso_deleteEdges_hGraphCoreEdges {n k δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (HGraph n k δ)) (hmin : δ ≤ G.minDegree) :
    ∃ E' ⊆ hGraphCoreEdges n k δ,
      Nonempty (G ≃g (HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))) :=
  exists_iso_deleteEdges_core hsub hmin (hGraphCoreEdges n k δ) (hPartX n k δ)
    (fun _ ↦ mem_hGraphCoreEdges) (fun _ ↦ degree_HGraph_of_mem_hPartX)

/-- Any spanning subgraph `G` of `HGraph n k δ` with minimum degree at least `δ`
belongs to `IsInHFamily1 n k δ` or `IsInHFamily2 n k δ`. -/
theorem isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph {n k δ : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (HGraph n k δ)) (hmin : δ ≤ G.minDegree) :
    IsInHFamily1 n k δ G ∨ IsInHFamily2 n k δ G := by
  obtain ⟨E', hE', iso⟩ := exists_iso_deleteEdges_hGraphCoreEdges hsub hmin
  rcases le_or_gt E'.card (δ * (δ - k) / 4) with hc | hc
  · exact Or.inl ⟨E', hE', hc, iso⟩
  · exact Or.inr ⟨E', hE', hc, iso⟩

/-- Any spanning subgraph `G` of `LGraph n k δ` with minimum degree at least `δ`
is isomorphic to `(LGraph n k δ).deleteEdges (E' : Set _)` for some core edge set
`E' ⊆ lGraphCoreEdges n k δ`. -/
theorem exists_iso_deleteEdges_lGraphCoreEdges {n k δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (LGraph n k δ)) (hmin : δ ≤ G.minDegree) :
    ∃ E' ⊆ lGraphCoreEdges n k δ,
      Nonempty (G ≃g (LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) :=
  exists_iso_deleteEdges_core hsub hmin (lGraphCoreEdges n k δ) (lPartX n k δ)
    (fun _ ↦ mem_lGraphCoreEdges) (fun _ ↦ degree_LGraph_of_mem_lPartX)

/-- Any spanning subgraph `G` of `LGraph n k δ` with minimum degree at least `δ`
belongs to `IsInLFamily1 n k δ` or `IsInLFamily2 n k δ`. -/
theorem isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph {n k δ : ℕ}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : IsSpanningSubgraphOf G (LGraph n k δ)) (hmin : δ ≤ G.minDegree) :
    IsInLFamily1 n k δ G ∨ IsInLFamily2 n k δ G := by
  obtain ⟨E', hE', iso⟩ := exists_iso_deleteEdges_lGraphCoreEdges hsub hmin
  rcases le_or_gt E'.card ((k + 1) * (δ - k) / 4) with hc | hc
  · exact Or.inl ⟨E', hE', hc, iso⟩
  · exact Or.inr ⟨E', hE', hc, iso⟩

/-- If no edge in `E'` is incident to `u`, deleting `E'` preserves the neighbor finset of `u`. -/
theorem neighborFinset_deleteEdges_of_not_incident {W : Type*}
    (H : SimpleGraph W) {E' : Finset (Sym2 W)} {u : W}
    [Fintype (H.neighborSet u)]
    [Fintype ((H.deleteEdges (E' : Set (Sym2 W))).neighborSet u)]
    (hu : ∀ e ∈ E', u ∉ e) :
    (H.deleteEdges (E' : Set (Sym2 W))).neighborFinset u = H.neighborFinset u := by
  ext v
  simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe, and_iff_left_iff_imp]
  exact fun _ hs ↦ hu s(u, v) hs (Sym2.mem_mk_left u v)

/-- If no edge in `E'` is incident to `u`, deleting `E'` preserves the degree of `u`. -/
theorem degree_deleteEdges_of_not_incident {W : Type*}
    (H : SimpleGraph W) {E' : Finset (Sym2 W)} {u : W}
    [Fintype (H.neighborSet u)]
    [Fintype ((H.deleteEdges (E' : Set (Sym2 W))).neighborSet u)]
    (hu : ∀ e ∈ E', u ∉ e) :
    (H.deleteEdges (E' : Set (Sym2 W))).degree u = H.degree u := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_of_not_incident H hu,
    card_neighborFinset_eq_degree]

/-- Deleting any subset `E' ⊆ hGraphCoreEdges n k δ` preserves the degree `δ` of every vertex in
`hPartX`. -/
theorem degree_HGraph_deleteEdges_inr_inr {n k δ : ℕ}
    {E' : Finset (Sym2 (HGraphVert n k δ))} (hE' : E' ⊆ hGraphCoreEdges n k δ)
    (x : Fin (δ - k))
    [Fintype (((HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))).neighborSet
      (.inr (.inr x)))] :
    ((HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))).degree (.inr (.inr x)) =
      δ := by
  rw [degree_deleteEdges_of_not_incident, degree_HGraph_inr_inr]
  intro e he hmem
  exact (mem_hGraphCoreEdges.mp (hE' he)).2 _ hmem (by simp)

/-- Deleting any subset `E' ⊆ lGraphCoreEdges n k δ` preserves the degree `δ` of every vertex in
`lPartX`. -/
theorem degree_LGraph_deleteEdges_inr_inr {n k δ : ℕ}
    {E' : Finset (Sym2 (LGraphVert n k δ))} (hE' : E' ⊆ lGraphCoreEdges n k δ)
    (x : Fin (δ - k))
    [Fintype (((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))).neighborSet
      (.inr (.inr x)))] :
    ((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))).degree (.inr (.inr x)) =
      δ := by
  rw [degree_deleteEdges_of_not_incident, degree_LGraph_inr_inr]
  intro e he hmem
  exact (mem_lGraphCoreEdges.mp (hE' he)).2 _ hmem (by simp)

/-- Deleting `E'` edges from `H` decreases the degree of any vertex `u` by at most `E'.card`. -/
theorem sub_card_le_degree_deleteEdges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (E' : Finset (Sym2 W)) (u : W) :
    H.degree u - E'.card ≤ (H.deleteEdges (E' : Set (Sym2 W))).degree u := by
  let D : Finset W := H.neighborFinset u \ (H.deleteEdges (E' : Set (Sym2 W))).neighborFinset u
  have hsub : (H.deleteEdges (E' : Set (Sym2 W))).neighborFinset u ⊆ H.neighborFinset u := by
    intro v hv; rw [mem_neighborFinset] at hv ⊢
    exact (deleteEdges_le _ : H.deleteEdges (E' : Set (Sym2 W)) ≤ H) hv
  have hcardD : D.card = H.degree u - (H.deleteEdges (E' : Set (Sym2 W))).degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      Finset.card_sdiff_of_subset hsub]
  have himg : D.image (fun v ↦ s(u, v)) ⊆ E' := by
    intro e he; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    simp only [D, Finset.mem_sdiff, mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
      not_and, not_not] at hv
    exact hv.2 hv.1
  have hinj : Set.InjOn (fun v : W ↦ s(u, v)) D := by
    intro v₁ _ v₂ _ heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  have hle : D.card ≤ E'.card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  omega

private lemma connected_top_deleteEdges {α : Type*} [Fintype α]
    {E' : Finset (Sym2 α)} (hcard : E'.card + 2 ≤ Fintype.card α) :
    ((⊤ : SimpleGraph α).deleteEdges (E' : Set (Sym2 α))).Connected := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v; · subst huv; exact .rfl
  by_cases he : s(u, v) ∉ E'; · exact Adj.reachable (deleteEdges_adj.mpr ⟨huv, he⟩)
  push Not at he
  let S : Finset α := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
  have hScard : S.card = Fintype.card α - 2 := by
    simp only [S, Finset.card_erase_of_mem hv_mem,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  by_cases hw : ∃ w ∈ S,
      ((⊤ : SimpleGraph α).deleteEdges (E' : Set (Sym2 α))).Adj u w ∧
      ((⊤ : SimpleGraph α).deleteEdges (E' : Set (Sym2 α))).Adj w v
  · obtain ⟨w, _, huw, hwv⟩ := hw; exact (Adj.reachable huw).trans (Adj.reachable hwv)
  let f : α → Sym2 α := fun w ↦ if s(u, w) ∈ E' then s(u, w) else s(w, v)
  have hf_mem : ∀ w ∈ S, f w ∈ E'.erase s(u, v) := by
    intro w hwS
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hwS).2).1
    have hwv : w ≠ v := (Finset.mem_erase.mp hwS).1
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · dsimp [f]; split_ifs <;> simp only [Sym2.eq_iff] <;> tauto
    · dsimp [f]; split_ifs with h1
      · exact h1
      · by_contra h2
        exact hw ⟨w, hwS,
          deleteEdges_adj.mpr ⟨(top_adj u w).mpr hwu.symm, Finset.mem_coe.not.mpr h1⟩,
          deleteEdges_adj.mpr ⟨(top_adj w v).mpr hwv, Finset.mem_coe.not.mpr h2⟩⟩
  have hf_inj : Set.InjOn f S := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    have hw1u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
    have hw1v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
    have hmem1 : w₁ ∈ f w₁ := by dsimp [f]; split_ifs <;> simp
    rw [hfeq] at hmem1; dsimp [f] at hmem1
    split_ifs at hmem1 <;> simp only [Sym2.mem_iff] at hmem1
    · exact hmem1.resolve_left hw1u
    · exact hmem1.resolve_right hw1v
  have hle_card : S.card ≤ (E'.erase s(u, v)).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  rw [hScard, Finset.card_erase_of_mem he] at hle_card
  have hEpos : 1 ≤ E'.card := Finset.card_pos.mpr ⟨s(u, v), he⟩
  omega

private lemma connected_of_core_top_deleteEdges {W α : Type*} [Fintype α]
    {H : SimpleGraph W} {E' : Finset (Sym2 W)} (f : α ↪ W)
    (hadj : ∀ a b : α, a ≠ b → H.Adj (f a) (f b))
    (hcard : E'.card + 2 ≤ Fintype.card α)
    (hanchor : ∃ a₀ : α, ∀ w : W, (∃ a : α, w = f a) ∨
      (H.deleteEdges (E' : Set (Sym2 W))).Adj (f a₀) w) :
    (H.deleteEdges (E' : Set (Sym2 W))).Connected := by
  classical
  let Ecore : Finset (Sym2 α) := Finset.univ.filter fun e ↦ Sym2.map f e ∈ E'
  have himg : Ecore.image (Sym2.map f) ⊆ E' := by
    intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp he₀).2
  have hcard_core : Ecore.card ≤ E'.card := by
    rw [← Finset.card_image_of_injective Ecore (Sym2.map.injective f.injective)]
    exact Finset.card_le_card himg
  have hconn := connected_top_deleteEdges (E' := Ecore) (by omega)
  let φ : (⊤ : SimpleGraph α).deleteEdges (Ecore : Set (Sym2 α)) →g
      H.deleteEdges (E' : Set (Sym2 W)) :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        rw [deleteEdges_adj, top_adj, Finset.mem_coe] at hab
        rw [deleteEdges_adj, Finset.mem_coe]
        exact ⟨hadj a b hab.1, fun hmem ↦ hab.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩ }
  obtain ⟨a₀, ha₀⟩ := hanchor
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f a₀, fun w ↦ ?_⟩
  rcases ha₀ w with ⟨a, rfl⟩ | hadj_w
  · exact (hconn a₀ a).map φ
  · exact hadj_w.reachable

/-- Any core-edge deletion `(HGraph n k δ).deleteEdges (E' : Set _)` with `1 ≤ δ`, `k ≤ δ`,
`E' ⊆ hGraphCoreEdges n k δ`, and `E'.card + 2 ≤ n - δ + k` is connected. -/
theorem connected_HGraph_deleteEdges {n k δ : ℕ} (hδ : 1 ≤ δ) (hk : k ≤ δ)
    {E' : Finset (Sym2 (HGraphVert n k δ))} (hE' : E' ⊆ hGraphCoreEdges n k δ)
    (hcard : E'.card + 2 ≤ n - δ + k) :
    ((HGraph n k δ).deleteEdges (E' : Set (Sym2 (HGraphVert n k δ)))).Connected := by
  refine connected_of_core_top_deleteEdges (hCoreVertEmb n k δ) ?_ ?_ ?_
  · intro a b hab; rcases a with y₁ | z₁ <;> rcases b with y₂ | z₂ <;> simp_all
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · refine ⟨.inl ⟨0, hδ⟩, fun w ↦ ?_⟩
    rcases w with y | (z | x)
    · exact Or.inl ⟨.inl y, rfl⟩
    · exact Or.inl ⟨.inr z, rfl⟩
    · refine Or.inr (deleteEdges_adj.mpr ⟨by simp, fun hmem ↦ ?_⟩)
      exact absurd (by simp) ((mem_hGraphCoreEdges.mp (hE' hmem)).2 _ (Sym2.mem_mk_right _ _))

/-- Any core-edge deletion `(LGraph n k δ).deleteEdges (E' : Set _)` with
`E' ⊆ lGraphCoreEdges n k δ` and `E'.card + 2 ≤ n - δ + k` is connected. -/
theorem connected_LGraph_deleteEdges {n k δ : ℕ}
    {E' : Finset (Sym2 (LGraphVert n k δ))} (hE' : E' ⊆ lGraphCoreEdges n k δ)
    (hcard : E'.card + 2 ≤ n - δ + k) :
    ((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))).Connected := by
  refine connected_of_core_top_deleteEdges (lCoreVertEmb n k δ) ?_ ?_ ?_
  · intro a b hab; rcases a with y₁ | z₁ <;> rcases b with y₂ | z₂ <;> simp_all
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · refine ⟨.inl ⟨0, Nat.succ_pos k⟩, fun w ↦ ?_⟩
    rcases w with y | (z | x)
    · exact Or.inl ⟨.inl y, rfl⟩
    · exact Or.inl ⟨.inr z, rfl⟩
    · refine Or.inr (deleteEdges_adj.mpr ⟨by simp, fun hmem ↦ ?_⟩)
      exact absurd (by simp) ((mem_lGraphCoreEdges.mp (hE' hmem)).2 _ (Sym2.mem_mk_right _ _))

/-- Every graph `G` in `IsInHFamily2 n k δ` is a spanning subgraph of
`(HGraph n k δ).deleteEdges (E₀ : Set _)` for some core edge set `E₀ ⊆ hGraphCoreEdges n k δ`
of exact cardinality `δ * (δ - k) / 4 + 1`. -/
theorem IsInHFamily2.exists_isSpanningSubgraphOf_exact_deleteEdges
    {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} (hG : IsInHFamily2 n k δ G) :
    ∃ E₀ ⊆ hGraphCoreEdges n k δ, E₀.card = δ * (δ - k) / 4 + 1 ∧
      IsSpanningSubgraphOf G ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))) := by
  obtain ⟨E', hE', hcard, ⟨iso⟩⟩ := hG
  obtain ⟨E₀, hE₀E', hE₀card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨E₀, hE₀E'.trans hE', hE₀card,
    (Iso.isSpanningSubgraphOf iso).mono_right (deleteEdges_anti (Finset.coe_subset.mpr hE₀E'))⟩

/-- Under `1 ≤ δ`, `k ≤ δ`, and `δ * (δ - k) / 4 + 3 ≤ n - δ + k`, every graph in
`IsInHFamily2 n k δ` is a spanning subgraph of a connected exact-`M` deletion of `HGraph n k δ`
(`M = δ * (δ - k) / 4 + 1`). -/
theorem IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges
    {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hδ : 1 ≤ δ) (hk : k ≤ δ) (hM : δ * (δ - k) / 4 + 3 ≤ n - δ + k)
    (hG : IsInHFamily2 n k δ G) :
    ∃ E₀ ⊆ hGraphCoreEdges n k δ, E₀.card = δ * (δ - k) / 4 + 1 ∧
      ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).Connected ∧
      IsSpanningSubgraphOf G ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))) := by
  obtain ⟨E₀, hE₀, hcard, hsub⟩ := IsInHFamily2.exists_isSpanningSubgraphOf_exact_deleteEdges hG
  exact ⟨E₀, hE₀, hcard, connected_HGraph_deleteEdges hδ hk hE₀ (by omega), hsub⟩

/-- Every graph `G` in `IsInLFamily2 n k δ` is a spanning subgraph of
`(LGraph n k δ).deleteEdges (E₀ : Set _)` for some core edge set `E₀ ⊆ lGraphCoreEdges n k δ`
of exact cardinality `(k + 1) * (δ - k) / 4 + 1`. -/
theorem IsInLFamily2.exists_isSpanningSubgraphOf_exact_deleteEdges
    {n k δ : ℕ} {V : Type*} {G : SimpleGraph V} (hG : IsInLFamily2 n k δ G) :
    ∃ E₀ ⊆ lGraphCoreEdges n k δ, E₀.card = (k + 1) * (δ - k) / 4 + 1 ∧
      IsSpanningSubgraphOf G ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))) := by
  obtain ⟨E', hE', hcard, ⟨iso⟩⟩ := hG
  obtain ⟨E₀, hE₀E', hE₀card⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨E₀, hE₀E'.trans hE', hE₀card,
    (Iso.isSpanningSubgraphOf iso).mono_right (deleteEdges_anti (Finset.coe_subset.mpr hE₀E'))⟩

/-- Under `(k + 1) * (δ - k) / 4 + 3 ≤ n - δ + k`, every graph in `IsInLFamily2 n k δ`
is a spanning subgraph of a connected exact-`M` deletion of `LGraph n k δ`
(`M = (k + 1) * (δ - k) / 4 + 1`). -/
theorem IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges
    {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hM : (k + 1) * (δ - k) / 4 + 3 ≤ n - δ + k)
    (hG : IsInLFamily2 n k δ G) :
    ∃ E₀ ⊆ lGraphCoreEdges n k δ, E₀.card = (k + 1) * (δ - k) / 4 + 1 ∧
      ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).Connected ∧
      IsSpanningSubgraphOf G ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))) := by
  obtain ⟨E₀, hE₀, hcard, hsub⟩ := IsInLFamily2.exists_isSpanningSubgraphOf_exact_deleteEdges hG
  exact ⟨E₀, hE₀, hcard, connected_LGraph_deleteEdges hE₀ (by omega), hsub⟩

end StructuralCharacterization

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete order, connectivity, and minimum-degree witness for `(n, k, δ) = (10, 0, 2)`. -/
theorem extremalFamilies_basic_witness_10_0_2 :
    Fintype.card (HGraphVert 10 0 2) = 10 ∧
    Fintype.card (LGraphVert 10 0 2) = 10 ∧
    (HGraph 10 0 2).Connected ∧
    (LGraph 10 0 2).Connected ∧
    (HGraph 10 0 2).minDegree = 2 ∧
    (LGraph 10 0 2).minDegree = 2 :=
  ⟨card_HGraphVert (by omega) (by omega), card_LGraphVert (by omega) (by omega),
    connected_HGraph (by omega), connected_LGraph 10 0 2,
    minDegree_HGraph (by omega), minDegree_LGraph (by omega) (by omega)⟩

/-- Concrete edge-count and deletion-family membership witness for `(n, k, δ) = (10, 0, 2)`. -/
theorem extremalFamilies_edges_witness_10_0_2 :
    (HGraph 10 0 2).edgeFinset.card = 32 ∧
    (LGraph 10 0 2).edgeFinset.card = 31 ∧
    (HGraph 10 0 3).edgeFinset.card = 30 ∧
    IsInHFamily1 10 0 2 (HGraph 10 0 2) ∧
    ¬ IsInHFamily2 10 0 2 (HGraph 10 0 2) ∧
    IsInLFamily1 10 0 2 (LGraph 10 0 2) ∧
    ¬ IsInLFamily2 10 0 2 (LGraph 10 0 2) := by
  refine ⟨?_, ?_, ?_, HGraph_mem_isInHFamily1 10 0 2,
    fun h2 ↦ not_isInHFamily1_and_isInHFamily2 ⟨HGraph_mem_isInHFamily1 10 0 2, h2⟩,
    LGraph_mem_isInLFamily1 10 0 2,
    fun h2 ↦ not_isInLFamily1_and_isInLFamily2 ⟨LGraph_mem_isInLFamily1 10 0 2, h2⟩⟩
  · rw [card_edgeFinset_HGraph (by omega) (by omega)]; decide
  · rw [card_edgeFinset_LGraph (by omega)]; decide
  · rw [card_edgeFinset_HGraph (by omega) (by omega)]; decide

/-- Concrete connected two-edge core deletion witness in `IsInHFamily2 10 0 2`. -/
theorem extremalFamilies_deleteEdges_witness_10_0_2 :
    ∃ E₀ : Finset (Sym2 (HGraphVert 10 0 2)),
      E₀ ⊆ hGraphCoreEdges 10 0 2 ∧ E₀.card = 2 ∧
      ((HGraph 10 0 2).deleteEdges (E₀ : Set (Sym2 (HGraphVert 10 0 2)))).Connected ∧
      IsInHFamily2 10 0 2 ((HGraph 10 0 2).deleteEdges (E₀ : Set (Sym2 (HGraphVert 10 0 2)))) ∧
      ¬ IsInHFamily1 10 0 2
        ((HGraph 10 0 2).deleteEdges (E₀ : Set (Sym2 (HGraphVert 10 0 2)))) := by
  have hcore : 2 ≤ (hGraphCoreEdges 10 0 2).card := by
    rw [card_hGraphCoreEdges (by omega) (by omega)]; decide
  obtain ⟨E₀, hE₀, hcard⟩ := Finset.exists_subset_card_eq hcore
  have hdel2 : IsInHFamily2 10 0 2
      ((HGraph 10 0 2).deleteEdges (E₀ : Set (Sym2 (HGraphVert 10 0 2)))) :=
    deleteEdges_mem_isInHFamily2 hE₀ (by omega)
  exact ⟨E₀, hE₀, hcard, connected_HGraph_deleteEdges (by omega) (by omega) hE₀ (by omega), hdel2,
    fun h1 ↦ not_isInHFamily1_and_isInHFamily2 ⟨h1, hdel2⟩⟩

/-- Concrete positive-$k$ order, connectivity, minimum-degree, and edge-count witness for
`(n, k, δ) = (15, 1, 3)`. -/
theorem extremalFamilies_basic_witness_15_1_3 :
    Fintype.card (HGraphVert 15 1 3) = 15 ∧
    Fintype.card (LGraphVert 15 1 3) = 15 ∧
    (HGraph 15 1 3).Connected ∧
    (LGraph 15 1 3).Connected ∧
    (HGraph 15 1 3).minDegree = 3 ∧
    (LGraph 15 1 3).minDegree = 3 ∧
    (HGraph 15 1 3).edgeFinset.card = 84 ∧
    (LGraph 15 1 3).edgeFinset.card = 83 := by
  refine ⟨card_HGraphVert (by omega) (by omega), card_LGraphVert (by omega) (by omega),
    connected_HGraph (by omega), connected_LGraph 15 1 3,
    minDegree_HGraph (by omega), minDegree_LGraph (by omega) (by omega), ?_, ?_⟩
  · rw [card_edgeFinset_HGraph (by omega) (by omega)]; decide
  · rw [card_edgeFinset_LGraph (by omega)]; decide

/-- Concrete positive-$k$ edge comparison and connected core deletion witness in
`IsInLFamily2 15 1 3`. -/
theorem extremalFamilies_deleteEdges_witness_15_1_3 :
    (HGraph 15 1 4).edgeFinset.card = 78 ∧
    (LGraph 15 1 3).edgeFinset.card < (HGraph 15 1 3).edgeFinset.card ∧
    (HGraph 15 1 4).edgeFinset.card < (HGraph 15 1 3).edgeFinset.card ∧
    ∃ E₀ : Finset (Sym2 (LGraphVert 15 1 3)),
      E₀ ⊆ lGraphCoreEdges 15 1 3 ∧ E₀.card = 2 ∧
      ((LGraph 15 1 3).deleteEdges (E₀ : Set (Sym2 (LGraphVert 15 1 3)))).Connected ∧
      IsInLFamily2 15 1 3 ((LGraph 15 1 3).deleteEdges (E₀ : Set (Sym2 (LGraphVert 15 1 3)))) ∧
      ¬ IsInLFamily1 15 1 3
        ((LGraph 15 1 3).deleteEdges (E₀ : Set (Sym2 (LGraphVert 15 1 3)))) := by
  refine ⟨?_, card_edgeFinset_LGraph_lt_HGraph (by omega) (by omega),
    card_edgeFinset_HGraph_succ_lt_HGraph (by omega) (by omega) (by omega), ?_⟩
  · rw [card_edgeFinset_HGraph (by omega) (by omega)]; decide
  · have hcore : 2 ≤ (lGraphCoreEdges 15 1 3).card := by
      rw [card_lGraphCoreEdges (by omega)]; decide
    obtain ⟨E₀, hE₀, hcard⟩ := Finset.exists_subset_card_eq hcore
    have hdel2 : IsInLFamily2 15 1 3
        ((LGraph 15 1 3).deleteEdges (E₀ : Set (Sym2 (LGraphVert 15 1 3)))) :=
      deleteEdges_mem_isInLFamily2 hE₀ (by omega)
    exact ⟨E₀, hE₀, hcard, connected_LGraph_deleteEdges hE₀ (by omega), hdel2,
      fun h1 ↦ not_isInLFamily1_and_isInLFamily2 ⟨h1, hdel2⟩⟩

end Witnesses

end Papers.arxiv_2109_01973
