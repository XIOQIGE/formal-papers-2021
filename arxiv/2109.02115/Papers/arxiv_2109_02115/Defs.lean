module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core definitions for Auza–Lee (arXiv:2109.02115)

Shared graph, cut, matrix-query, randomized adaptive query, and quantum query definitions for the
formalization of *On the query complexity of connectivity with global queries* by Arinta Auza and
Troy Lee (`arXiv:2109.02115`).

## Main definitions

* `Papers.arxiv_2109_02115.EdgeSlot`: 2-element subsets of a vertex set $V$ (non-diagonal
  `Sym2 V`).
* `Papers.arxiv_2109_02115.WeightedGraph`: undirected non-negatively weighted graph $G = (V, w)$
  with support `SimpleGraph`, adjacency matrix, and simple-graph embedding.
* `Papers.arxiv_2109_02115.WeightedGraph.IsSpanningForest`: spanning forest of $G$.
* `Papers.arxiv_2109_02115.WeightedGraph.cutWeight`, `minCut`: cut weight $w(\Delta_G(S))$ and
  minimum cut weight $\lambda(G)$.
* `Papers.arxiv_2109_02115.masterQuery`, `boolMatVec`, `posIndicator`: master-model query
  $[Ax]_{>0} \circ (1 - x)$ and Boolean matrix-vector multiplication $A \vee x$.
* `Papers.arxiv_2109_02115.QueryTree`, `RandQueryAlg`: adaptive deterministic and randomized
  query algorithms (supporting both deterministic and randomized oracles).
* `Papers.arxiv_2109_02115.QuantumQueryTree`, `RandQuantumQueryAlg`: adaptive quantum query
  algorithms built directly on `Cslib.Quantum.runValue` and `Cslib.Quantum.measure`.

## Main results

* `Papers.arxiv_2109_02115.WeightedGraph.minCut_pos_iff_connected`: for $n \ge 2$,
  $\lambda(G) > 0$ iff the support graph of $G$ is connected.
* `Papers.arxiv_2109_02115.prop_boolean`: Proposition 2 (`prop:boolean`),
  $[Ax]_{>0} = [A]_{>0} \vee x$ for non-negative $A$ and $x \in \{0, 1\}^n$.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021).
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Matrix
open scoped ENNReal

/-! ### Edge slots and weighted graphs -/

/-- The set $V^{(2)}$ of 2-element subsets (edge slots) of a vertex set `V`, represented as
non-diagonal unordered pairs in `Sym2 V`. -/
abbrev EdgeSlot (V : Type*) : Type _ :=
  { e : Sym2 V // ¬ e.IsDiag }

/-- Construct an `EdgeSlot V` from two distinct vertices. -/
@[expose] def mkEdgeSlot {V : Type*} {u v : V} (h : u ≠ v) : EdgeSlot V :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩

theorem mkEdgeSlot_val {V : Type*} {u v : V} (h : u ≠ v) : (mkEdgeSlot h).1 = s(u, v) := by
  rfl

theorem mkEdgeSlot_symm {V : Type*} {u v : V} (h : u ≠ v) :
    mkEdgeSlot h = mkEdgeSlot h.symm := by
  apply Subtype.ext
  exact Sym2.eq_swap

/-- The number of edge slots on `Fin n` is `n.choose 2`. -/
theorem card_edgeSlot_fin (n : ℕ) : Fintype.card (EdgeSlot (Fin n)) = n.choose 2 := by
  classical
  have h1 : Fintype.card (EdgeSlot (Fin n)) =
      (Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have hcard :
      (Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag).card +
        (Finset.univ.filter fun e : Sym2 (Fin n) => e.IsDiag).card =
      (Finset.univ : Finset (Sym2 (Fin n))).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Sym2 (Fin n))))
      (fun e : Sym2 (Fin n) => e.IsDiag)
    omega
  have hdiag : (Finset.univ.filter fun e : Sym2 (Fin n) => e.IsDiag).card = n := by
    have heq : (Finset.univ.filter fun e : Sym2 (Fin n) => e.IsDiag) =
        Finset.univ.image (fun v : Fin n => s(v, v)) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u = v := Sym2.mk_isDiag_iff.mp h
          exact ⟨u, by subst huv; rfl⟩
      · rintro ⟨v, rfl⟩
        simp
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
      simpa [Sym2.eq_iff] using hab), Finset.card_fin]
  have htot : (Finset.univ : Finset (Sym2 (Fin n))).card = (n + 1).choose 2 := by
    rw [Finset.card_univ, Sym2.card, Fintype.card_fin]
  have hstep : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  omega

/-- An undirected non-negatively weighted graph $G = (V, w)$ with
$w : V^{(2)} \to \mathbb{R}_{\ge 0}$ (Section 2 of Auza–Lee). -/
@[ext] structure WeightedGraph (V : Type*) where
  /-- Non-negative weight assigned to each 2-element subset of `V`. -/
  weight : EdgeSlot V → ℝ
  /-- All edge-slot weights are non-negative. -/
  weight_nonneg : ∀ e : EdgeSlot V, 0 ≤ weight e

namespace WeightedGraph

variable {V : Type*}

/-- The support simple graph $G_{\mathrm{supp}} = (V, E(G))$ where
$E(G) = \{e \in V^{(2)} : w(e) > 0\}$. -/
def supportGraph (G : WeightedGraph V) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, 0 < G.weight (mkEdgeSlot h)
  symm := ⟨fun u v ⟨h, hw⟩ => ⟨h.symm, by rwa [← mkEdgeSlot_symm h]⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ => h rfl⟩

theorem supportGraph_adj_iff (G : WeightedGraph V) {u v : V} :
    G.supportGraph.Adj u v ↔ ∃ h : u ≠ v, 0 < G.weight (mkEdgeSlot h) :=
  Iff.rfl

/-- The symmetric zero-diagonal adjacency matrix $A \in \mathbb{R}^{V \times V}$ of a weighted
graph $G = (V, w)$. -/
noncomputable def adjMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  fun u v =>
    let : Decidable (u = v) := Classical.propDecidable _
    if h : u = v then 0 else G.weight (mkEdgeSlot h)

theorem adjMatrix_diag (G : WeightedGraph V) (v : V) : G.adjMatrix v v = 0 := by
  classical
  simp [adjMatrix]

theorem adjMatrix_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.adjMatrix u v = G.weight (mkEdgeSlot h) := by
  classical
  simp [adjMatrix, h]

theorem adjMatrix_nonneg (G : WeightedGraph V) (u v : V) : 0 ≤ G.adjMatrix u v := by
  classical
  by_cases h : u = v
  · simp [adjMatrix, h]
  · rw [adjMatrix_of_ne G h]
    exact G.weight_nonneg _

theorem adjMatrix_symm (G : WeightedGraph V) (u v : V) :
    G.adjMatrix u v = G.adjMatrix v u := by
  classical
  by_cases h : u = v
  · subst h; rfl
  · rw [adjMatrix_of_ne G h, adjMatrix_of_ne G (Ne.symm h), mkEdgeSlot_symm h]

theorem adjMatrix_pos_iff (G : WeightedGraph V) {u v : V} :
    0 < G.adjMatrix u v ↔ G.supportGraph.Adj u v := by
  classical
  by_cases h : u = v
  · subst h
    simp [adjMatrix_diag, SimpleGraph.irrefl]
  · rw [adjMatrix_of_ne G h, supportGraph_adj_iff]
    exact ⟨fun hw => ⟨h, hw⟩, fun ⟨_, hw⟩ => hw⟩

/-- Embed an unweighted simple graph $H$ as a $\{0, 1\}$-weighted graph. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) : WeightedGraph V where
  weight e :=
    let : Decidable (e.1 ∈ H.edgeSet) := Classical.propDecidable _
    if e.1 ∈ H.edgeSet then 1 else 0
  weight_nonneg e := by
    classical
    split_ifs <;> norm_num

theorem ofSimpleGraph_weight_mkEdgeSlot (H : SimpleGraph V) {u v : V} (h : u ≠ v)
    [Decidable (H.Adj u v)] :
    (ofSimpleGraph H).weight (mkEdgeSlot h) = if H.Adj u v then 1 else 0 := by
  classical
  by_cases hadj : H.Adj u v <;> simp [ofSimpleGraph, mkEdgeSlot, SimpleGraph.mem_edgeSet, hadj]

theorem ofSimpleGraph_supportGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).supportGraph = H := by
  classical
  ext u v
  rw [supportGraph_adj_iff]
  constructor
  · rintro ⟨h, hw⟩
    simp only [ofSimpleGraph, mkEdgeSlot] at hw
    by_contra hnot
    simp [SimpleGraph.mem_edgeSet, hnot] at hw
  · intro hadj
    refine ⟨H.ne_of_adj hadj, ?_⟩
    simp [ofSimpleGraph, mkEdgeSlot, SimpleGraph.mem_edgeSet, hadj]

/-- Integer-weight condition $w(e) \in \{0, 1, \ldots, M - 1\}$ (Section 5.2). -/
def HasBoundedNatWeights (G : WeightedGraph V) (M : ℕ) : Prop :=
  ∀ e : EdgeSlot V, ∃ k : ℕ, k < M ∧ G.weight e = (k : ℝ)

theorem hasBoundedNatWeights_iff (G : WeightedGraph V) (M : ℕ) :
    G.HasBoundedNatWeights M ↔ ∀ e : EdgeSlot V, ∃ k : ℕ, k < M ∧ G.weight e = (k : ℝ) :=
  Iff.rfl

theorem ofSimpleGraph_hasBoundedNatWeights (H : SimpleGraph V) :
    (ofSimpleGraph H).HasBoundedNatWeights 2 := by
  classical
  intro e
  by_cases h : e.1 ∈ H.edgeSet
  · exact ⟨1, by omega, by simp [ofSimpleGraph, h]⟩
  · exact ⟨0, by omega, by simp [ofSimpleGraph, h]⟩

/-- A spanning forest of a weighted graph $G = (V, w)$ is an acyclic subgraph of $G$'s support
graph having the same connected components as $G$. -/
def IsSpanningForest (G : WeightedGraph V) (F : SimpleGraph V) : Prop :=
  F ≤ G.supportGraph ∧ F.IsAcyclic ∧
    ∀ u v : V, G.supportGraph.Reachable u v → F.Reachable u v

theorem isSpanningForest_iff (G : WeightedGraph V) (F : SimpleGraph V) :
    G.IsSpanningForest F ↔
      F ≤ G.supportGraph ∧ F.IsAcyclic ∧
        ∀ u v : V, G.supportGraph.Reachable u v → F.Reachable u v :=
  Iff.rfl

theorem IsSpanningForest.reachable_iff {G : WeightedGraph V} {F : SimpleGraph V}
    (hF : G.IsSpanningForest F) (u v : V) :
    F.Reachable u v ↔ G.supportGraph.Reachable u v :=
  ⟨fun h => h.mono hF.1, hF.2.2 u v⟩

/-! ### Cuts and minimum cut weight -/

/-- A proper non-empty subset $S \subsetneq V$ is a *shore* of a cut. -/
def IsShore [Fintype V] (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

theorem isShore_iff [Fintype V] (S : Finset V) :
    IsShore S ↔ S.Nonempty ∧ S ≠ Finset.univ :=
  Iff.rfl

/-- Indicator of whether an edge slot `e` crosses the cut $\Delta_{K_n}(S)$ (has exactly one
endpoint in `S`). -/
def crossesCut [DecidableEq V] (S : Finset V) (e : EdgeSlot V) : Bool :=
  Sym2.lift ⟨fun u v => xor (decide (u ∈ S)) (decide (v ∈ S)),
    fun u v => by simp [Bool.xor_comm]⟩ e.1

theorem crossesCut_mkEdgeSlot [DecidableEq V] (S : Finset V) {u v : V} (h : u ≠ v) :
    crossesCut S (mkEdgeSlot h) = xor (decide (u ∈ S)) (decide (v ∈ S)) := by
  unfold crossesCut mkEdgeSlot
  rfl

theorem crossesCut_eq_true_iff [DecidableEq V] (S : Finset V) {u v : V} (h : u ≠ v) :
    crossesCut S (mkEdgeSlot h) = true ↔ (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
  rw [crossesCut_mkEdgeSlot]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

theorem crossesCut_compl [Fintype V] [DecidableEq V] (S : Finset V) (e : EdgeSlot V) :
    crossesCut Sᶜ e = crossesCut S e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    change crossesCut Sᶜ (mkEdgeSlot hne) = crossesCut S (mkEdgeSlot hne)
    rw [crossesCut_mkEdgeSlot, crossesCut_mkEdgeSlot]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Characteristic vector $\chi_S \in \{0, 1\}^{V^{(2)}}$ of $\Delta_{K_n}(S)$. -/
def cutIndicator [DecidableEq V] (S : Finset V) : EdgeSlot V → ℝ :=
  fun e => if crossesCut S e then 1 else 0

theorem cutIndicator_apply [DecidableEq V] (S : Finset V) (e : EdgeSlot V) :
    cutIndicator S e = if crossesCut S e then 1 else 0 := by
  rfl

theorem cutIndicator_nonneg [DecidableEq V] (S : Finset V) (e : EdgeSlot V) :
    0 ≤ cutIndicator S e := by
  unfold cutIndicator
  split_ifs <;> norm_num

theorem cutIndicator_compl [Fintype V] [DecidableEq V] (S : Finset V) :
    cutIndicator Sᶜ = cutIndicator S := by
  ext e
  simp [cutIndicator, crossesCut_compl]

/-- Cut weight $w(\Delta_G(S)) = \langle \chi_S, w \rangle = \sum_{e \in \Delta_{K_n}(S)} w(e)$. -/
def cutWeight [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) : ℝ :=
  cutIndicator S ⬝ᵥ G.weight

theorem cutWeight_eq_dotProduct [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S = cutIndicator S ⬝ᵥ G.weight := by
  rfl

theorem cutWeight_eq_sum [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S = ∑ e : EdgeSlot V, if crossesCut S e then G.weight e else 0 := by
  unfold cutWeight dotProduct cutIndicator
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem cutWeight_nonneg [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    0 ≤ G.cutWeight S := by
  rw [cutWeight_eq_sum]
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact G.weight_nonneg e
  · exact le_rfl

theorem cutWeight_compl [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight Sᶜ = G.cutWeight S := by
  simp [cutWeight, cutIndicator_compl]

/-- The finite set of all shores $\emptyset \ne S \subsetneq V$. -/
def shores (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V => S.Nonempty ∧ S ≠ Finset.univ

theorem mem_shores_iff [Fintype V] [DecidableEq V] {S : Finset V} :
    S ∈ shores V ↔ IsShore S := by
  simp [shores, IsShore]

theorem shores_nonempty [Fintype V] [DecidableEq V] [Nontrivial V] :
    (shores V).Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u}, mem_shores_iff.mpr ⟨Finset.singleton_nonempty u, ?_⟩⟩
  intro h
  have hv : v ∈ ({u} : Finset V) := h ▸ Finset.mem_univ v
  exact huv (Finset.mem_singleton.mp hv).symm

/-- Minimum cut weight $\lambda(G) = \min_{\emptyset \ne S \subsetneq V} w(\Delta_G(S))$
(totalized to `0` when `|V| ≤ 1`). -/
noncomputable def minCut [Fintype V] [DecidableEq V] (G : WeightedGraph V) : ℝ :=
  if h : (shores V).Nonempty then
    ((shores V).image (G.cutWeight)).min' (h.image _)
  else
    0

theorem minCut_eq_zero_of_not_nontrivial [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (h : ¬ Nontrivial V) : G.minCut = 0 := by
  have hempty : ¬ (shores V).Nonempty := by
    rintro ⟨S, hS⟩
    rcases (mem_shores_iff.mp hS) with ⟨⟨u, hu⟩, hne⟩
    apply hne
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact (not_nontrivial_iff_subsingleton.mp h).elim v u ▸ hu
  simp [minCut, hempty]

theorem minCut_nonneg [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    0 ≤ G.minCut := by
  unfold minCut
  split_ifs with h
  · rw [Finset.le_min'_iff]
    rintro _ hmem
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hmem
    exact G.cutWeight_nonneg S
  · exact le_rfl

theorem minCut_le_cutWeight [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {S : Finset V} (hS : IsShore S) :
    G.minCut ≤ G.cutWeight S := by
  have hne : (shores V).Nonempty := ⟨S, mem_shores_iff.mpr hS⟩
  simp only [minCut, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_shores_iff.mpr hS))

theorem exists_minCut_shore [Fintype V] [DecidableEq V] [Nontrivial V] (G : WeightedGraph V) :
    ∃ S : Finset V, IsShore S ∧ G.cutWeight S = G.minCut := by
  have hne : (shores V).Nonempty := shores_nonempty
  simp only [minCut, hne, ↓reduceDIte]
  have hmem := Finset.min'_mem ((shores V).image G.cutWeight) (hne.image _)
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨S, mem_shores_iff.mp hS, hEq⟩

theorem le_minCut_iff [Fintype V] [DecidableEq V] [Nontrivial V] (G : WeightedGraph V) (τ : ℝ) :
    τ ≤ G.minCut ↔ ∀ S : Finset V, IsShore S → τ ≤ G.cutWeight S := by
  constructor
  · intro h S hS
    exact le_trans h (G.minCut_le_cutWeight hS)
  · intro h
    obtain ⟨S, hS, hEq⟩ := G.exists_minCut_shore
    rw [← hEq]
    exact h S hS

theorem cutWeight_pos_iff [Fintype V] [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    0 < G.cutWeight S ↔ ∃ u ∈ S, ∃ v ∉ S, G.supportGraph.Adj u v := by
  rw [cutWeight_eq_sum]
  have hnonneg : ∀ e ∈ (Finset.univ : Finset (EdgeSlot V)),
      0 ≤ if crossesCut S e then G.weight e else 0 := by
    intro e _
    split_ifs
    · exact G.weight_nonneg e
    · exact le_rfl
  rw [Finset.sum_pos_iff_of_nonneg hnonneg]
  constructor
  · rintro ⟨⟨e, he⟩, -, hpos⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
      have hslot : (⟨s(u, v), he⟩ : EdgeSlot V) = mkEdgeSlot hne := rfl
      rw [hslot] at hpos
      have hcross : crossesCut S (mkEdgeSlot hne) = true := by
        by_contra hnc
        rw [Bool.not_eq_true] at hnc
        rw [hnc] at hpos
        simp at hpos
      have hw : 0 < G.weight (mkEdgeSlot hne) := by
        simpa [hcross] using hpos
      rcases (crossesCut_eq_true_iff S hne).mp hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, hu, v, hv, hne, hw⟩
      · exact ⟨v, hv, u, hu, hne.symm, by rwa [← mkEdgeSlot_symm hne]⟩
  · rintro ⟨u, hu, v, hv, hne, hw⟩
    refine ⟨mkEdgeSlot hne, Finset.mem_univ _, ?_⟩
    have hcross : crossesCut S (mkEdgeSlot hne) = true :=
      (crossesCut_eq_true_iff S hne).mpr (Or.inl ⟨hu, hv⟩)
    simpa [hcross] using hw

/-- For $|V| \ge 2$, a weighted graph is connected (in its support graph) iff $\lambda(G) > 0$. -/
theorem minCut_pos_iff_connected [Fintype V] [DecidableEq V] [Nontrivial V] (G : WeightedGraph V) :
    0 < G.minCut ↔ G.supportGraph.Connected := by
  constructor
  · intro hpos
    refine ⟨fun u v => ?_⟩
    classical
    let S : Finset V := Finset.univ.filter fun x => G.supportGraph.Reachable u x
    by_cases hv : v ∈ S
    · exact (Finset.mem_filter.mp hv).2
    · exfalso
      have hS : IsShore S := by
        refine ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩⟩, ?_⟩
        intro hEq
        exact hv (hEq ▸ Finset.mem_univ v)
      have hcw : 0 < G.cutWeight S := lt_of_lt_of_le hpos (G.minCut_le_cutWeight hS)
      obtain ⟨x, hx, y, hy, hxy⟩ := (G.cutWeight_pos_iff S).mp hcw
      have hux : G.supportGraph.Reachable u x := (Finset.mem_filter.mp hx).2
      have huy : G.supportGraph.Reachable u y := hux.trans hxy.reachable
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩)
  · intro hconn
    obtain ⟨S, hS, hEq⟩ := G.exists_minCut_shore
    rw [← hEq, cutWeight_pos_iff]
    obtain ⟨u, hu⟩ := hS.1
    have hnotall : ∃ v, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hS.2 (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hnotall
    obtain ⟨p⟩ := hconn u v
    clear hEq hS hconn
    induction p with
    | nil => exact absurd hu hv
    | @cons a b c hab p ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨a, hu, b, hb, hab⟩

end WeightedGraph

/-! ### Boolean vectors, matrix-vector queries, and Proposition 2 (`prop:boolean`) -/

/-- Entrywise positivity indicator $[y]_{>0} \in \{0, 1\}^\iota$ (Section 4). -/
noncomputable def posIndicator {ι : Type*} (y : ι → ℝ) : ι → Bool :=
  fun i => @decide (0 < y i) (Classical.propDecidable _)

theorem posIndicator_eq_true_iff {ι : Type*} (y : ι → ℝ) (i : ι) :
    posIndicator y i = true ↔ 0 < y i := by
  classical
  simp [posIndicator]

/-- Matrix entrywise positivity indicator $[A]_{>0} \in \{0, 1\}^{\iota \times \kappa}$. -/
noncomputable def matPosIndicator {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ Bool :=
  fun i j => @decide (0 < A i j) (Classical.propDecidable _)

theorem matPosIndicator_eq_true_iff {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    matPosIndicator A i j = true ↔ 0 < A i j := by
  classical
  simp [matPosIndicator]

/-- Boolean matrix-vector multiplication $(B \vee x)_i = \bigvee_j (B_{i,j} \wedge x_j)$. -/
def boolMatVec {ι κ : Type*} [Fintype κ] (B : Matrix ι κ Bool) (x : κ → Bool) : ι → Bool :=
  fun i => decide (∃ j : κ, B i j = true ∧ x j = true)

theorem boolMatVec_apply {ι κ : Type*} [Fintype κ] (B : Matrix ι κ Bool) (x : κ → Bool) (i : ι) :
    boolMatVec B x i = decide (∃ j : κ, B i j = true ∧ x j = true) := by
  rfl

/-- Entrywise (Hadamard) product of Boolean vectors $u \circ v$. -/
@[expose] def boolHadamard {ι : Type*} (u v : ι → Bool) : ι → Bool :=
  fun i => u i && v i

theorem boolHadamard_apply {ι : Type*} (u v : ι → Bool) (i : ι) :
    boolHadamard u v i = (u i && v i) := by
  rfl

/-- Entrywise Boolean complement $1 - x$. -/
@[expose] def boolComplement {ι : Type*} (x : ι → Bool) : ι → Bool :=
  fun i => !x i

theorem boolComplement_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    boolComplement x i = !x i := by
  rfl

/-- Cast a Boolean vector $x \in \{0, 1\}^\iota$ to a real $\{0, 1\}$-vector. -/
@[expose] def boolToReal {ι : Type*} (x : ι → Bool) : ι → ℝ :=
  fun i => if x i then 1 else 0

theorem boolToReal_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    boolToReal x i = if x i then 1 else 0 := by
  rfl

/-- Master-model query answer $[A x]_{>0} \circ (1 - x)$ on a real matrix $A$ and Boolean query
vector $x \in \{0, 1\}^V$ (Section 4). -/
noncomputable def masterQuery {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → Bool) :
    V → Bool :=
  boolHadamard (posIndicator (A.mulVec (boolToReal x))) (boolComplement x)

theorem masterQuery_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → Bool) :
    masterQuery A x = boolHadamard (posIndicator (A.mulVec (boolToReal x))) (boolComplement x) := by
  rfl

/-- Boolean master-model query answer $(B \vee x) \circ (1 - x)$ on a Boolean matrix $B$. -/
def boolMasterQuery {V : Type*} [Fintype V] (B : Matrix V V Bool) (x : V → Bool) : V → Bool :=
  boolHadamard (boolMatVec B x) (boolComplement x)

theorem boolMasterQuery_apply {V : Type*} [Fintype V] (B : Matrix V V Bool) (x : V → Bool) :
    boolMasterQuery B x = boolHadamard (boolMatVec B x) (boolComplement x) := by
  rfl

/-- **Proposition 2 (`prop:boolean`, `main.tex:432-435`)**: For any non-negative matrix
$A \in \mathbb{R}^{n \times n}$ and Boolean vector $x \in \{0, 1\}^n$,
$[A x]_{>0} = [A]_{>0} \vee x$. -/
theorem prop_boolean {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (x : κ → Bool) :
    posIndicator (A.mulVec (boolToReal x)) = boolMatVec (matPosIndicator A) x := by
  classical
  ext i
  simp only [posIndicator, boolMatVec, matPosIndicator, Matrix.mulVec, dotProduct, boolToReal]
  apply decide_eq_decide.mpr
  have hterm : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ A i j * (if x j then (1 : ℝ) else 0) := by
    intro j _
    split_ifs
    · simpa using hA i j
    · simp
  rw [Finset.sum_pos_iff_of_nonneg hterm]
  constructor
  · rintro ⟨j, -, hj⟩
    cases hx : x j
    · simp [hx] at hj
    · exact ⟨j, by simpa [hx] using hj, hx⟩
  · rintro ⟨j, hpos, hx⟩
    exact ⟨j, Finset.mem_univ j, by simpa [hx] using hpos⟩

/-- Immediate consequence of Proposition 2 for the master model: for non-negative $A$,
$[A x]_{>0} \circ (1 - x) = ([A]_{>0} \vee x) \circ (1 - x)$. -/
theorem masterQuery_eq_boolMasterQuery {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (x : V → Bool) :
    masterQuery A x = boolMasterQuery (matPosIndicator A) x := by
  simp [masterQuery, boolMasterQuery, prop_boolean A hA x]

/-! ### Adaptive deterministic and randomized query algorithms -/

/-- An adaptive deterministic query decision tree with query type `Q`, answer type `A`, and
output type `O`. -/
inductive QueryTree (Q A O : Type*) where
  | leaf (out : O) : QueryTree Q A O
  | branch (query : Q) (next : A → QueryTree Q A O) : QueryTree Q A O

namespace QueryTree

variable {Q A O : Type*}

/-- Output of a deterministic query tree on a deterministic oracle. -/
def eval (oracle : Q → A) : QueryTree Q A O → O
  | .leaf out => out
  | .branch q next => eval oracle (next (oracle q))

theorem eval_leaf (oracle : Q → A) (out : O) :
    (QueryTree.leaf out : QueryTree Q A O).eval oracle = out := by
  rfl

theorem eval_branch (oracle : Q → A) (q : Q) (next : A → QueryTree Q A O) :
    (QueryTree.branch q next).eval oracle = (next (oracle q)).eval oracle := by
  rfl

/-- Number of queries made by a deterministic query tree on a given oracle. -/
def cost (oracle : Q → A) : QueryTree Q A O → ℕ
  | .leaf _ => 0
  | .branch q next => 1 + cost oracle (next (oracle q))

/-- The exact list of queries asked along the execution path on `oracle`. -/
def queriesOn (oracle : Q → A) : QueryTree Q A O → List Q
  | .leaf _ => []
  | .branch q next => q :: queriesOn oracle (next (oracle q))

theorem length_queriesOn (oracle : Q → A) (t : QueryTree Q A O) :
    (t.queriesOn oracle).length = t.cost oracle := by
  induction t with
  | leaf _ => rfl
  | branch q next ih => simp [queriesOn, cost, ih, Nat.add_comm]

theorem eval_eq_of_agrees {oracle oracle' : Q → A} (t : QueryTree Q A O)
    (h : ∀ q ∈ t.queriesOn oracle, oracle' q = oracle q) :
    t.eval oracle' = t.eval oracle := by
  induction t with
  | leaf _ => rfl
  | branch q next ih =>
    have hq : oracle' q = oracle q := h q (by simp [queriesOn])
    simp only [eval, hq]
    exact ih (oracle q) fun q' hq' => h q' (by simp [queriesOn, hq'])

/-- Worst-case query count bound `CostLe B t`: every root-to-leaf path in `t` makes at most `B`
queries. -/
def CostLe : ℕ → QueryTree Q A O → Prop
  | _, .leaf _ => True
  | 0, .branch _ _ => False
  | B + 1, .branch _ next => ∀ a : A, CostLe B (next a)

@[simp] theorem costLe_leaf (B : ℕ) (out : O) :
    CostLe B (QueryTree.leaf out : QueryTree Q A O) := by
  cases B <;> trivial

theorem not_costLe_zero_branch (q : Q) (next : A → QueryTree Q A O) :
    ¬ CostLe 0 (.branch q next) := by
  intro h; exact h

theorem costLe_branch_succ_iff (B : ℕ) (q : Q) (next : A → QueryTree Q A O) :
    CostLe (B + 1) (.branch q next) ↔ ∀ a : A, CostLe B (next a) := by
  rfl

theorem CostLe.mono {B₁ B₂ : ℕ} {t : QueryTree Q A O} (h : CostLe B₁ t) (hle : B₁ ≤ B₂) :
    CostLe B₂ t := by
  induction t generalizing B₁ B₂ with
  | leaf _ => simp
  | branch q next ih =>
    cases B₁ with
    | zero => exact False.elim h
    | succ k₁ =>
      cases B₂ with
      | zero => omega
      | succ k₂ =>
        intro a
        exact ih a (h a) (Nat.le_of_succ_le_succ hle)

theorem cost_le_of_costLe {B : ℕ} {t : QueryTree Q A O} (h : CostLe B t) (oracle : Q → A) :
    t.cost oracle ≤ B := by
  induction t generalizing B with
  | leaf _ => simp [cost]
  | branch q next ih =>
    cases B with
    | zero => exact False.elim h
    | succ k =>
      have := ih (oracle q) (h (oracle q))
      simp [cost]
      omega

/-- Every query asked along every root-to-leaf path satisfies predicate `P`. -/
def AllQueries (P : Q → Prop) : QueryTree Q A O → Prop
  | .leaf _ => True
  | .branch q next => P q ∧ ∀ a : A, AllQueries P (next a)

@[simp] theorem allQueries_leaf (P : Q → Prop) (out : O) :
    AllQueries P (QueryTree.leaf out : QueryTree Q A O) :=
  trivial

theorem allQueries_branch_iff (P : Q → Prop) (q : Q) (next : A → QueryTree Q A O) :
    AllQueries P (.branch q next) ↔ P q ∧ ∀ a : A, AllQueries P (next a) :=
  Iff.rfl

/-- Evaluate a query tree against a randomized oracle `Q → PMF A`. -/
noncomputable def evalPMF (oracle : Q → PMF A) : QueryTree Q A O → PMF O
  | .leaf out => PMF.pure out
  | .branch q next => (oracle q).bind fun a => (next a).evalPMF oracle

@[simp] theorem evalPMF_leaf (oracle : Q → PMF A) (out : O) :
    (QueryTree.leaf out : QueryTree Q A O).evalPMF oracle = PMF.pure out := by
  rfl

@[simp] theorem evalPMF_branch (oracle : Q → PMF A) (q : Q) (next : A → QueryTree Q A O) :
    (QueryTree.branch q next).evalPMF oracle =
      (oracle q).bind fun a => (next a).evalPMF oracle := by
  rfl

theorem evalPMF_pure (oracle : Q → A) (t : QueryTree Q A O) :
    t.evalPMF (fun q => PMF.pure (oracle q)) = PMF.pure (t.eval oracle) := by
  induction t with
  | leaf _ => rfl
  | branch q next ih =>
    simp [evalPMF, eval, ih]

/-- Map outputs of a query tree. -/
def mapOut {O' : Type*} (f : O → O') : QueryTree Q A O → QueryTree Q A O'
  | .leaf out => .leaf (f out)
  | .branch q next => .branch q fun a => (next a).mapOut f

theorem eval_mapOut {O' : Type*} (f : O → O') (oracle : Q → A) (t : QueryTree Q A O) :
    (t.mapOut f).eval oracle = f (t.eval oracle) := by
  induction t with
  | leaf _ => rfl
  | branch q next ih => simp [mapOut, eval, ih]

theorem costLe_mapOut {O' : Type*} {B : ℕ} (f : O → O') {t : QueryTree Q A O} (h : CostLe B t) :
    CostLe B (t.mapOut f) := by
  induction t generalizing B with
  | leaf _ => simp [mapOut]
  | branch q next ih =>
    cases B with
    | zero => exact False.elim h
    | succ k => exact fun a => ih a (h a)

/-- Translate queries through a simulation map `simQ : Q → Q'` and answer decoder
`simA : Q → A' → A`. -/
def translate {Q' A' : Type*} (simQ : Q → Q') (simA : Q → A' → A) :
    QueryTree Q A O → QueryTree Q' A' O
  | .leaf out => .leaf out
  | .branch q next => .branch (simQ q) fun a' => (next (simA q a')).translate simQ simA

theorem eval_translate {Q' A' : Type*} (simQ : Q → Q') (simA : Q → A' → A)
    (oracle' : Q' → A') (t : QueryTree Q A O) :
    (t.translate simQ simA).eval oracle' = t.eval (fun q => simA q (oracle' (simQ q))) := by
  induction t with
  | leaf _ => rfl
  | branch q next ih => simp [translate, eval, ih]

theorem costLe_translate {Q' A' : Type*} {B : ℕ} (simQ : Q → Q') (simA : Q → A' → A)
    {t : QueryTree Q A O} (h : CostLe B t) :
    CostLe B (t.translate simQ simA) := by
  induction t generalizing B with
  | leaf _ => simp [translate]
  | branch q next ih =>
    cases B with
    | zero => exact False.elim h
    | succ k => exact fun a' => ih (simA q a') (h (simA q a'))

/-- Sequential composition (`bind`) of query trees. -/
def bind {O' : Type*} : QueryTree Q A O → (O → QueryTree Q A O') → QueryTree Q A O'
  | .leaf out, k => k out
  | .branch q next, k => .branch q fun a => (next a).bind k

theorem eval_bind {O' : Type*} (oracle : Q → A) (t : QueryTree Q A O)
    (k : O → QueryTree Q A O') :
    (t.bind k).eval oracle = (k (t.eval oracle)).eval oracle := by
  induction t with
  | leaf _ => rfl
  | branch q next ih => simp [bind, eval, ih]

theorem costLe_bind {O' : Type*} {B₁ B₂ : ℕ} {t : QueryTree Q A O} {k : O → QueryTree Q A O'}
    (ht : CostLe B₁ t) (hk : ∀ o, CostLe B₂ (k o)) :
    CostLe (B₁ + B₂) (t.bind k) := by
  induction t generalizing B₁ with
  | leaf o => exact (hk o).mono (Nat.le_add_left B₂ B₁)
  | branch q next ih =>
    cases B₁ with
    | zero => exact False.elim ht
    | succ m =>
      rw [Nat.succ_add]
      exact fun a => ih a (ht a)

/-- Non-adaptive query tree asking a fixed list of queries `qs` and applying `decode` to the list
of answers. -/
def nonAdaptive (qs : List Q) (decode : List A → O) : QueryTree Q A O :=
  match qs with
  | [] => .leaf (decode [])
  | q :: rest => .branch q fun a => nonAdaptive rest fun ans => decode (a :: ans)

theorem eval_nonAdaptive (oracle : Q → A) (qs : List Q) (decode : List A → O) :
    (nonAdaptive qs decode).eval oracle = decode (qs.map oracle) := by
  induction qs generalizing decode with
  | nil => rfl
  | cons q rest ih => simp [nonAdaptive, eval, ih]

theorem costLe_nonAdaptive (qs : List Q) (decode : List A → O) :
    CostLe qs.length (nonAdaptive qs decode) := by
  induction qs generalizing decode with
  | nil => trivial
  | cons q rest ih =>
    intro a
    exact ih (fun ans => decode (a :: ans))

/-- Every execution path of `t` receiving answers satisfying `Good q` lands in `Accept`. -/
def GoodPath (Good : Q → A → Prop) (Accept : Set O) : QueryTree Q A O → Prop
  | .leaf out => out ∈ Accept
  | .branch q next => ∀ a : A, Good q a → GoodPath Good Accept (next a)

/-- **Union bound for randomized oracle simulation**: if every `q` queried by `t` receives an
answer satisfying `Good q` from `oracle` with failure probability at most `δ`, and every path of
`Good` answers lands in `Accept`, then `evalPMF oracle t` fails to land in `Accept` with
probability at most `B * δ`. -/
theorem toOuterMeasure_evalPMF_compl_le {B : ℕ} (t : QueryTree Q A O) (hB : t.CostLe B)
    (P : Q → Prop) (hP : t.AllQueries P)
    (oracle : Q → PMF A) (Good : Q → A → Prop) (δ : ℝ≥0∞)
    (hGood : ∀ q, P q → (oracle q).toOuterMeasure {a | ¬ Good q a} ≤ δ)
    (Accept : Set O) (hAcc : t.GoodPath Good Accept) :
    (t.evalPMF oracle).toOuterMeasure Acceptᶜ ≤ (B : ℝ≥0∞) * δ := by
  classical
  induction t generalizing B with
  | leaf out =>
    have hout : out ∈ Accept := hAcc
    have hnot : out ∉ Acceptᶜ := fun h => h hout
    rw [evalPMF, PMF.toOuterMeasure_pure_apply]
    simp [hnot]
  | branch q next ih =>
    cases B with
    | zero => exact False.elim hB
    | succ k =>
      rw [evalPMF, PMF.toOuterMeasure_bind_apply]
      have hterm : ∀ a : A,
          oracle q a * ((next a).evalPMF oracle).toOuterMeasure Acceptᶜ ≤
            oracle q a * ((k : ℝ≥0∞) * δ) +
              oracle q a * ({a' : A | ¬ Good q a'}.indicator (1 : A → ℝ≥0∞) a) := by
        intro a
        by_cases hga : Good q a
        · have hle := ih a (hB a) (hP.2 a) (hAcc a hga)
          calc oracle q a * ((next a).evalPMF oracle).toOuterMeasure Acceptᶜ
              ≤ oracle q a * ((k : ℝ≥0∞) * δ) := by gcongr
            _ ≤ oracle q a * ((k : ℝ≥0∞) * δ) +
                oracle q a * ({a' : A | ¬ Good q a'}.indicator (1 : A → ℝ≥0∞) a) :=
              le_self_add
        · have h1 : ((next a).evalPMF oracle).toOuterMeasure Acceptᶜ ≤ 1 :=
            Cslib.Probability.PMF.toOuterMeasure_le_one _ _
          have hind : ({a' : A | ¬ Good q a'}.indicator (1 : A → ℝ≥0∞) a) = 1 := by
            simp [Set.indicator, hga]
          rw [hind]
          calc oracle q a * ((next a).evalPMF oracle).toOuterMeasure Acceptᶜ
              ≤ oracle q a * 1 := by gcongr
            _ ≤ oracle q a * ((k : ℝ≥0∞) * δ) + oracle q a * 1 := le_add_self
      calc ∑' a : A, oracle q a * ((next a).evalPMF oracle).toOuterMeasure Acceptᶜ
          ≤ ∑' a : A, (oracle q a * ((k : ℝ≥0∞) * δ) +
              oracle q a * ({a' : A | ¬ Good q a'}.indicator (1 : A → ℝ≥0∞) a)) :=
            tsum_le_tsum hterm
        _ = (∑' a : A, oracle q a * ((k : ℝ≥0∞) * δ)) +
              (∑' a : A, oracle q a * ({a' : A | ¬ Good q a'}.indicator (1 : A → ℝ≥0∞) a)) :=
            tsum_add
        _ = (k : ℝ≥0∞) * δ + (oracle q).toOuterMeasure {a' | ¬ Good q a'} := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        _ ≤ (k : ℝ≥0∞) * δ + δ := by gcongr; exact hGood q hP.1
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * δ := by
            push_cast
            ring

/-- **Noisy simulation of a deterministic oracle**: if `randOracle q` equals `detOracle q` except
with probability at most `δ`, then `t.evalPMF randOracle` outputs `t.eval detOracle` except with
probability at most `B * δ`. -/
theorem toOuterMeasure_evalPMF_ne_eval_le {B : ℕ} (t : QueryTree Q A O) (hB : t.CostLe B)
    (detOracle : Q → A) (randOracle : Q → PMF A) (δ : ℝ≥0∞)
    (hGood : ∀ q, (randOracle q).toOuterMeasure {a | a ≠ detOracle q} ≤ δ) :
    (t.evalPMF randOracle).toOuterMeasure {o | o ≠ t.eval detOracle} ≤ (B : ℝ≥0∞) * δ := by
  have hP : ∀ t' : QueryTree Q A O, t'.AllQueries (fun _ => True) := fun t' => by
    induction t' with
    | leaf _ => trivial
    | branch _ _ ih => exact ⟨trivial, ih⟩
  have hAcc : ∀ t' : QueryTree Q A O,
      t'.GoodPath (fun q a => a = detOracle q) {o | o = t'.eval detOracle} := fun t' => by
    induction t' with
    | leaf _ => rfl
    | branch q next ih =>
      intro a ha
      subst ha
      exact ih (detOracle q)
  have h := toOuterMeasure_evalPMF_compl_le t hB (fun _ => True) (hP t) randOracle
    (fun q a => a = detOracle q) δ (fun q _ => hGood q) {o | o = t.eval detOracle} (hAcc t)
  simpa [Set.compl_def] using h

end QueryTree

/-- A randomized adaptive query algorithm is a probability distribution (`PMF`) over deterministic
query trees. -/
abbrev RandQueryAlg (Q A O : Type*) : Type _ :=
  PMF (QueryTree Q A O)

namespace RandQueryAlg

variable {Q A O : Type*}

/-- Output distribution of a randomized query algorithm on a deterministic oracle. -/
noncomputable def run (alg : RandQueryAlg Q A O) (oracle : Q → A) : PMF O :=
  alg.map fun t => t.eval oracle

theorem run_eq_map (alg : RandQueryAlg Q A O) (oracle : Q → A) :
    alg.run oracle = alg.map fun t => t.eval oracle := by
  rfl

/-- Output distribution of a randomized query algorithm on a randomized oracle. -/
noncomputable def runPMF (alg : RandQueryAlg Q A O) (oracle : Q → PMF A) : PMF O :=
  alg.bind fun t => t.evalPMF oracle

theorem runPMF_eq_bind (alg : RandQueryAlg Q A O) (oracle : Q → PMF A) :
    alg.runPMF oracle = alg.bind fun t => t.evalPMF oracle := by
  rfl

/-- Expected number of queries made by `alg` on `oracle` (in `ℝ≥0∞`). -/
noncomputable def expectedCost (alg : RandQueryAlg Q A O) (oracle : Q → A) : ℝ≥0∞ :=
  ∑' t : QueryTree Q A O, alg t * (t.cost oracle : ℝ≥0∞)

theorem expectedCost_eq_tsum (alg : RandQueryAlg Q A O) (oracle : Q → A) :
    alg.expectedCost oracle = ∑' t : QueryTree Q A O, alg t * (t.cost oracle : ℝ≥0∞) := by
  rfl

/-- Worst-case query bound: every tree in the support of `alg` makes at most `B` queries. -/
def UsesAtMost (alg : RandQueryAlg Q A O) (B : ℕ) : Prop :=
  ∀ t ∈ alg.support, t.CostLe B

theorem usesAtMost_iff (alg : RandQueryAlg Q A O) (B : ℕ) :
    alg.UsesAtMost B ↔ ∀ t ∈ alg.support, t.CostLe B :=
  Iff.rfl

/-- Every query asked by every tree in the support of `alg` satisfies `P`. -/
def AllQueries (alg : RandQueryAlg Q A O) (P : Q → Prop) : Prop :=
  ∀ t ∈ alg.support, t.AllQueries P

theorem allQueries_iff (alg : RandQueryAlg Q A O) (P : Q → Prop) :
    alg.AllQueries P ↔ ∀ t ∈ alg.support, t.AllQueries P :=
  Iff.rfl

/-- Translate queries of a randomized algorithm through `(simQ, simA)`. -/
noncomputable def translate {Q' A' : Type*} (simQ : Q → Q') (simA : Q → A' → A)
    (alg : RandQueryAlg Q A O) : RandQueryAlg Q' A' O :=
  alg.map fun t => t.translate simQ simA

theorem run_translate {Q' A' : Type*} (simQ : Q → Q') (simA : Q → A' → A)
    (alg : RandQueryAlg Q A O) (oracle' : Q' → A') :
    (alg.translate simQ simA).run oracle' = alg.run (fun q => simA q (oracle' (simQ q))) := by
  simp only [translate, run, PMF.map_comp]
  congr 1
  ext t
  exact t.eval_translate simQ simA oracle'

theorem usesAtMost_translate {Q' A' : Type*} {B : ℕ} (simQ : Q → Q') (simA : Q → A' → A)
    {alg : RandQueryAlg Q A O} (h : alg.UsesAtMost B) :
    (alg.translate simQ simA).UsesAtMost B := by
  intro t' ht'
  rw [translate, PMF.mem_support_map_iff] at ht'
  obtain ⟨t, ht, rfl⟩ := ht'
  exact QueryTree.costLe_translate simQ simA (h t ht)

/-- **Noisy oracle union bound for `RandQueryAlg`**: replacing `detOracle` by `randOracle` with
per-query error at most `δ` increases failure probability on any acceptance set `Accept` by at most
`B * δ`. -/
theorem toOuterMeasure_runPMF_compl_le {B : ℕ} (alg : RandQueryAlg Q A O)
    (hB : alg.UsesAtMost B) (detOracle : Q → A) (randOracle : Q → PMF A) (δ : ℝ≥0∞)
    (hGood : ∀ q, (randOracle q).toOuterMeasure {a | a ≠ detOracle q} ≤ δ)
    (Accept : Set O) :
    (alg.runPMF randOracle).toOuterMeasure Acceptᶜ ≤
      (alg.run detOracle).toOuterMeasure Acceptᶜ + (B : ℝ≥0∞) * δ := by
  classical
  rw [runPMF, PMF.toOuterMeasure_bind_apply, run, PMF.toOuterMeasure_map_apply]
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  have hterm : ∀ t : QueryTree Q A O,
      alg t * (t.evalPMF randOracle).toOuterMeasure Acceptᶜ ≤
        alg t * ((fun t' : QueryTree Q A O => t'.eval detOracle) ⁻¹' Acceptᶜ).indicator 1 t +
          alg t * ((B : ℝ≥0∞) * δ) := by
    intro t
    by_cases hsupp : t ∈ alg.support
    · by_cases hmem : t.eval detOracle ∈ Accept
      · have hsub : Acceptᶜ ⊆ {o | o ≠ t.eval detOracle} := fun o ho heq => ho (heq ▸ hmem)
        have hle1 := (t.evalPMF randOracle).toOuterMeasure.mono hsub
        have hle2 := QueryTree.toOuterMeasure_evalPMF_ne_eval_le t (hB t hsupp) detOracle
          randOracle δ hGood
        calc alg t * (t.evalPMF randOracle).toOuterMeasure Acceptᶜ
            ≤ alg t * ((B : ℝ≥0∞) * δ) := by gcongr; exact le_trans hle1 hle2
          _ ≤ _ := le_add_self
      · have hind : ((fun t' : QueryTree Q A O => t'.eval detOracle) ⁻¹' Acceptᶜ).indicator
            (1 : QueryTree Q A O → ℝ≥0∞) t = 1 := by
          simp [Set.indicator, hmem]
        rw [hind]
        have h1 : (t.evalPMF randOracle).toOuterMeasure Acceptᶜ ≤ 1 :=
          Cslib.Probability.PMF.toOuterMeasure_le_one _ _
        calc alg t * (t.evalPMF randOracle).toOuterMeasure Acceptᶜ
            ≤ alg t * 1 := by gcongr
          _ ≤ _ := le_self_add
    · have hzero : alg t = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [hzero]
  calc ∑' t : QueryTree Q A O, alg t * (t.evalPMF randOracle).toOuterMeasure Acceptᶜ
      ≤ ∑' t : QueryTree Q A O,
          (alg t * ((fun t' : QueryTree Q A O => t'.eval detOracle) ⁻¹' Acceptᶜ).indicator 1 t +
            alg t * ((B : ℝ≥0∞) * δ)) := tsum_le_tsum hterm
    _ = (∑' t, alg t *
          ((fun t' : QueryTree Q A O => t'.eval detOracle) ⁻¹' Acceptᶜ).indicator 1 t) +
          (∑' t, alg t * ((B : ℝ≥0∞) * δ)) := tsum_add
    _ = (∑' t, alg t *
          ((fun t' : QueryTree Q A O => t'.eval detOracle) ⁻¹' Acceptᶜ).indicator 1 t) +
          (B : ℝ≥0∞) * δ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end RandQueryAlg

/-! ### Adaptive quantum query algorithms on `Cslib.Quantum.runValue` -/

/-- An adaptive quantum query tree with oracle index type `ι`, value register `V`, oracle alphabet
`α`, and per-symbol unitary `step`. Each internal node executes a coherent `q`-query circuit via
`Cslib.Quantum.runValue step U ψ₀`, measures in the computational basis via
`Cslib.Quantum.measure`, and branches on the classical outcome. -/
inductive QuantumQueryTree (ι V α : Type) [Fintype ι] [Fintype V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (O : Type*) where
  | leaf (out : O) : QuantumQueryTree ι V α step O
  | runStep (W : Type) [Fintype W] (q : ℕ)
      (U : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
      (ψ₀ : Cslib.Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1)
      (next : (ι × V × W) → QuantumQueryTree ι V α step O) :
      QuantumQueryTree ι V α step O

namespace QuantumQueryTree

variable {ι V α : Type} [Fintype ι] [Fintype V]
  {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)} {O : Type*}

/-- Output distribution (`PMF O`) of an adaptive quantum query tree on oracle input `x : ι → α`,
using exact Born-rule measurements (`Cslib.Quantum.measure`) on `Cslib.Quantum.runValue`. -/
noncomputable def eval (x : ι → α) : QuantumQueryTree ι V α step O → PMF O
  | .leaf out => PMF.pure out
  | @runStep _ _ _ _ _ _ _ W instW q U ψ₀ hψ₀ next =>
    let : Fintype W := instW
    let hnorm : ‖Cslib.Quantum.runValue step U ψ₀ x q‖ = 1 := by
      rw [Cslib.Quantum.norm_runValue, hψ₀]
    (Cslib.Quantum.measure (Cslib.Quantum.runValue step U ψ₀ x q) hnorm).bind fun outcome =>
      (next outcome).eval x

@[simp] theorem eval_leaf (x : ι → α) (out : O) :
    (QuantumQueryTree.leaf out : QuantumQueryTree ι V α step O).eval x = PMF.pure out := by
  rfl

theorem eval_runStep (x : ι → α) (W : Type) [Fintype W] (q : ℕ)
    (U : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (ψ₀ : Cslib.Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1)
    (next : (ι × V × W) → QuantumQueryTree ι V α step O) :
    (QuantumQueryTree.runStep W q U ψ₀ hψ₀ next).eval x =
      (Cslib.Quantum.measure (Cslib.Quantum.runValue step U ψ₀ x q)
        (by rw [Cslib.Quantum.norm_runValue, hψ₀])).bind fun outcome =>
        (next outcome).eval x := by
  rfl

/-- Worst-case total quantum query count bound along every measurement branch. -/
def QueryBound : ℕ → QuantumQueryTree ι V α step O → Prop
  | _, .leaf _ => True
  | B, @runStep _ _ _ _ _ _ _ _ _ q _ _ _ next =>
      q ≤ B ∧ ∀ outcome, QueryBound (B - q) (next outcome)

@[simp] theorem queryBound_leaf (B : ℕ) (out : O) :
    QueryBound B (QuantumQueryTree.leaf out : QuantumQueryTree ι V α step O) :=
  trivial

theorem queryBound_runStep_iff (B : ℕ) (W : Type) [Fintype W] (q : ℕ)
    (U : ℕ → Cslib.Quantum.ValueState ι V W →ₗᵢ[ℂ] Cslib.Quantum.ValueState ι V W)
    (ψ₀ : Cslib.Quantum.ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1)
    (next : (ι × V × W) → QuantumQueryTree ι V α step O) :
    QueryBound B (QuantumQueryTree.runStep W q U ψ₀ hψ₀ next) ↔
      q ≤ B ∧ ∀ outcome, QueryBound (B - q) (next outcome) :=
  Iff.rfl

theorem QueryBound.mono {B₁ B₂ : ℕ} {t : QuantumQueryTree ι V α step O}
    (h : QueryBound B₁ t) (hle : B₁ ≤ B₂) : QueryBound B₂ t := by
  induction t generalizing B₁ B₂ with
  | leaf _ => simp [QueryBound]
  | runStep W q U ψ₀ hψ₀ next ih =>
    exact ⟨le_trans h.1 hle, fun o => ih o (h.2 o) (Nat.sub_le_sub_right hle q)⟩

/-- Sequential composition (`bind`) of adaptive quantum query trees. -/
def bind {O' : Type*} :
    QuantumQueryTree ι V α step O → (O → QuantumQueryTree ι V α step O') →
      QuantumQueryTree ι V α step O'
  | .leaf out, k => k out
  | @runStep _ _ _ _ _ _ _ W instW q U ψ₀ hψ₀ next, k =>
      let : Fintype W := instW
      .runStep W q U ψ₀ hψ₀ fun o => (next o).bind k

theorem eval_bind {O' : Type*} (x : ι → α) (t : QuantumQueryTree ι V α step O)
    (k : O → QuantumQueryTree ι V α step O') :
    (t.bind k).eval x = (t.eval x).bind fun o => (k o).eval x := by
  induction t with
  | leaf out => simp [QuantumQueryTree.bind, eval]
  | runStep W q U ψ₀ hψ₀ next ih =>
    simp only [QuantumQueryTree.bind, eval, PMF.bind_bind]
    congr 1
    funext o
    exact ih o

theorem queryBound_bind {O' : Type*} {B₁ B₂ : ℕ} {t : QuantumQueryTree ι V α step O}
    {k : O → QuantumQueryTree ι V α step O'}
    (ht : QueryBound B₁ t) (hk : ∀ o, QueryBound B₂ (k o)) :
    QueryBound (B₁ + B₂) (t.bind k) := by
  induction t generalizing B₁ with
  | leaf o => exact (hk o).mono (Nat.le_add_left B₂ B₁)
  | runStep W q U ψ₀ hψ₀ next ih =>
    refine ⟨le_trans ht.1 (Nat.le_add_right B₁ B₂), fun o => ?_⟩
    have hsub : B₁ + B₂ - q = (B₁ - q) + B₂ := Nat.sub_add_comm ht.1
    rw [hsub]
    exact ih o (ht.2 o)

/-- Compile a classical query tree over an abstract oracle `(Q, A)` into an adaptive quantum query
tree by replacing each classical query `q : Q` with a quantum subroutine `sub q`. -/
def compile {Q A : Type*} (sub : Q → QuantumQueryTree ι V α step A) :
    QueryTree Q A O → QuantumQueryTree ι V α step O
  | .leaf out => .leaf out
  | .branch q next => (sub q).bind fun a => compile sub (next a)

theorem eval_compile {Q A : Type*} (sub : Q → QuantumQueryTree ι V α step A)
    (x : ι → α) (t : QueryTree Q A O) :
    (compile sub t).eval x = t.evalPMF (fun q => (sub q).eval x) := by
  induction t with
  | leaf _ => rfl
  | branch q next ih =>
    simp only [compile, QueryTree.evalPMF, eval_bind]
    congr 1
    funext a
    exact ih a

theorem queryBound_compile {Q A : Type*} {B₁ B₂ : ℕ}
    (sub : Q → QuantumQueryTree ι V α step A) (hsub : ∀ q, QueryBound B₂ (sub q))
    {t : QueryTree Q A O} (ht : t.CostLe B₁) :
    QueryBound (B₁ * B₂) (compile sub t) := by
  induction t generalizing B₁ with
  | leaf _ => simp [compile]
  | branch q next ih =>
    cases B₁ with
    | zero => exact False.elim ht
    | succ m =>
      have hmul : (m + 1) * B₂ = B₂ + m * B₂ := by ring
      rw [hmul]
      exact queryBound_bind (hsub q) (fun a => ih a (ht a))

end QuantumQueryTree

/-- A randomized adaptive quantum query algorithm (`PMF` over `QuantumQueryTree`). -/
abbrev RandQuantumQueryAlg (ι V α : Type) [Fintype ι] [Fintype V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (O : Type*) : Type _ :=
  PMF (QuantumQueryTree ι V α step O)

namespace RandQuantumQueryAlg

variable {ι V α : Type} [Fintype ι] [Fintype V]
  {step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)} {O : Type*}

/-- Output distribution of a randomized adaptive quantum query algorithm on oracle input `x`. -/
noncomputable def run (alg : RandQuantumQueryAlg ι V α step O) (x : ι → α) : PMF O :=
  alg.bind fun t => t.eval x

theorem run_eq_bind (alg : RandQuantumQueryAlg ι V α step O) (x : ι → α) :
    alg.run x = alg.bind fun t => t.eval x := by
  rfl

/-- Worst-case quantum query bound across all trees in the support of `alg`. -/
def UsesAtMost (alg : RandQuantumQueryAlg ι V α step O) (B : ℕ) : Prop :=
  ∀ t ∈ alg.support, t.QueryBound B

theorem usesAtMost_iff (alg : RandQuantumQueryAlg ι V α step O) (B : ℕ) :
    alg.UsesAtMost B ↔ ∀ t ∈ alg.support, t.QueryBound B :=
  Iff.rfl

/-- Compile a classical randomized query algorithm into a randomized adaptive quantum query
algorithm using quantum subroutines `sub`. -/
noncomputable def compile {Q A : Type*} (sub : Q → QuantumQueryTree ι V α step A)
    (alg : RandQueryAlg Q A O) : RandQuantumQueryAlg ι V α step O :=
  alg.map fun t => QuantumQueryTree.compile sub t

theorem run_compile {Q A : Type*} (sub : Q → QuantumQueryTree ι V α step A)
    (alg : RandQueryAlg Q A O) (x : ι → α) :
    (compile sub alg).run x = alg.runPMF (fun q => (sub q).eval x) := by
  simp only [compile, run, RandQueryAlg.runPMF, PMF.bind_map]
  congr 1
  funext t
  exact QuantumQueryTree.eval_compile sub x t

theorem usesAtMost_compile {Q A : Type*} {B₁ B₂ : ℕ}
    (sub : Q → QuantumQueryTree ι V α step A) (hsub : ∀ q, (sub q).QueryBound B₂)
    {alg : RandQueryAlg Q A O} (halg : alg.UsesAtMost B₁) :
    (compile sub alg).UsesAtMost (B₁ * B₂) := by
  intro qt hqt
  rw [compile, PMF.mem_support_map_iff] at hqt
  obtain ⟨t, ht, rfl⟩ := hqt
  exact QuantumQueryTree.queryBound_compile sub hsub (halg t ht)

end RandQuantumQueryAlg

end Papers.arxiv_2109_02115
