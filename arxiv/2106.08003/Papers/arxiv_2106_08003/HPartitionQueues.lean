module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.HPartition
public import Papers.arxiv_2106_08003.QueueRainbow

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# $H$-Partitions, Layered Width, and Queue Layouts

This module formalizes Section 3.3 (`sec:planar-outline`) of Bekos, Gronemann, and Raftopoulou,
*On the Queue Number of Planar Graphs* (`arXiv:2106.08003`), including Lemma `lem:hpartitionqueus`
(Dujmović et al. 2020, Lemma 9), Properties `(P.1)`–`(P.3)`, edge categories `(E.1)`–`(E.5)`, and
the refined `42`-queue assembly theorem used in Section 5 (`sec:main`).

## Main definitions

* `Papers.arxiv_2106_08003.GraphLayering`: a layering `L = (V_0, V_1, …)` of `G` where adjacent
  vertices lie in the same or consecutive layers, with `bfsLayering` as a canonical instance.
* `Papers.arxiv_2106_08003.HasLayeringWidth`: layered-width bound `|A_x ∩ V_d| ≤ ℓ`.
* `Papers.arxiv_2106_08003.hPartitionOrder`: the DJMMUW vertex order
  `V_0, V_1, …` ordering each layer by bag order `πH` and tie-breaking within each `A_x ∩ V_d` by
  a ranking `rank`.
* `Papers.arxiv_2106_08003.intraLayerIntraBagGraph`, `interLayerIntraBagGraph`,
  `intraLayerInterBagSlice`, `forwardInterLayerInterBagSlice`, `backwardInterLayerInterBagSlice`,
  `interBagGraph`: the five edge-category subgraphs `(E.1)`–`(E.5)` and all inter-bag edges.

## Main results

* `Papers.arxiv_2106_08003.intraLayerIntraBag_nest_same_bag_and_layer` and
  `Papers.arxiv_2106_08003.interLayerIntraBag_nest_same_bag_and_layers` (`(P.1)`).
* `Papers.arxiv_2106_08003.interLayer_nest_same_layers` (`(P.2)`).
* `Papers.arxiv_2106_08003.intraLayerInterBagSlice_rainbow_bags`,
  `Papers.arxiv_2106_08003.forwardInterLayerInterBagSlice_rainbow_bags`, and
  `Papers.arxiv_2106_08003.backwardInterLayerInterBagSlice_rainbow_bags` (`(P.3)`).
* `Papers.arxiv_2106_08003.lemma_hpartition_queues` (`lem:hpartitionqueus`) and
  `Papers.arxiv_2106_08003.queueNumber_le_of_hPartition` (`eq:upper_bound`).
* `Papers.arxiv_2106_08003.hasQueueNumberLe_42_of_rainbow_bounds`: the `42`-queue assembly
  criterion from refined rainbow bounds on `(E.2)` and `(E.3)`–`(E.5)`.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Graph Layerings and Layered Width -/

section Layering

variable {V W : Type*}

/-- A layering `L = (V_0, V_1, …)` of a simple graph `G`: a layer index `layer : V → ℕ` such that
endpoints of every edge of `G` lie in the same layer or in consecutive layers. -/
@[ext]
structure GraphLayering (G : SimpleGraph V) where
  /-- The layer index assigned to each vertex of `G`. -/
  layer : V → ℕ
  /-- Adjacent vertices differ in layer index by at most `1`. -/
  adj_layer : ∀ ⦃u v : V⦄, G.Adj u v →
    layer u = layer v ∨ layer u + 1 = layer v ∨ layer v + 1 = layer u

/-- The BFS-layering of `G` rooted at `root : V`, assigning each vertex its graph distance
`G.dist root v`. -/
@[expose] noncomputable def bfsLayering (G : SimpleGraph V) (root : V) : GraphLayering G where
  layer := G.bfsLayer root
  adj_layer {_ _} hadj := by
    rcases G.isIntraLayer_or_isInterLayer_of_adj root hadj with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- The bag-layer intersection `A_x ∩ V_d` of an `H`-partition `P` with a layering `L`. -/
def bagLayerSetOf {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (x : W) (d : ℕ) : Set V :=
  {v : V | P.part v = x ∧ L.layer v = d}

/-- An `H`-partition `P` has layered width at most `ℓ` with respect to a layering `L` if every
bag-layer intersection `A_x ∩ V_d` is finite of cardinality at most `ℓ`. -/
def HasLayeringWidth {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (ℓ : ℕ) : Prop :=
  ∀ (x : W) (d : ℕ), (bagLayerSetOf P L x d).Finite ∧ (bagLayerSetOf P L x d).ncard ≤ ℓ

/-- For a BFS-layering, `HasLayeringWidth` coincides with `HPartition.HasLayeredWidth`. -/
theorem hasLayeringWidth_bfsLayering_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (root : V) (ℓ : ℕ) :
    HasLayeringWidth P (bfsLayering G root) ℓ ↔ P.HasLayeredWidth root ℓ :=
  Iff.rfl

/-- Cardinality bound on a `Finset` contained in a single bag-layer intersection `A_x ∩ V_d`. -/
theorem card_le_of_subset_bagLayerSetOf {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ}
    (hw : HasLayeringWidth P L ℓ) {x : W} {d : ℕ} {s : Finset V}
    (hs : ∀ v ∈ s, P.part v = x ∧ L.layer v = d) : s.card ≤ ℓ := by
  have hsub : (s : Set V) ⊆ bagLayerSetOf P L x d := fun v hv ↦ hs v (Finset.mem_coe.mp hv)
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (hw x d).1).trans (hw x d).2

end Layering

/-! ### 2. The Lexicographic Layer-Bag-Rank Vertex Order -/

section LexOrder

variable {V W : Type*}

/-- Upper bound `1 + max (πH (P.part v))` used to pack `(layer, bag, rank)` into `ℕ`. -/
def bagStride [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (πH : W → ℕ) : ℕ :=
  Finset.univ.sup (fun v : V ↦ πH (P.part v)) + 1

/-- Upper bound `1 + max (rank v)` used to pack `(layer, bag, rank)` into `ℕ`. -/
def rankStride [Fintype V] (rank : V → ℕ) : ℕ :=
  Finset.univ.sup rank + 1

private lemma lt_bagStride [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (πH : W → ℕ) (v : V) :
    πH (P.part v) < bagStride P πH :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun u : V ↦ πH (P.part u)) (Finset.mem_univ v))

private lemma lt_rankStride [Fintype V] (rank : V → ℕ) (v : V) :
    rank v < rankStride rank :=
  Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ v))

/-- The DJMMUW lexicographic vertex order `\overrightarrow{V_0}, \overrightarrow{V_1}, …`
ordering vertices first by layer `L.layer v`, then by bag position `πH (P.part v)`, and finally
within each bag-layer intersection `A_x ∩ V_d` by `rank v`. -/
def hPartitionOrder [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (πH : W → ℕ) (rank : V → ℕ) (v : V) : ℕ :=
  (L.layer v * bagStride P πH + πH (P.part v)) * rankStride rank + rank v

/-- Strict-order characterization of `hPartitionOrder`. -/
theorem hPartitionOrder_lt_iff [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) {πH : W → ℕ} (hπH : Function.Injective πH)
    (rank : V → ℕ) (u v : V) :
    hPartitionOrder P L πH rank u < hPartitionOrder P L πH rank v ↔
      L.layer u < L.layer v ∨
        (L.layer u = L.layer v ∧
          (πH (P.part u) < πH (P.part v) ∨ (P.part u = P.part v ∧ rank u < rank v))) := by
  have hB : 0 < bagStride P πH := Nat.succ_pos _
  have hbu := lt_bagStride P πH u
  have hbv := lt_bagStride P πH v
  have hru := lt_rankStride rank u
  have hrv := lt_rankStride rank v
  set B := bagStride P πH
  set R := rankStride rank
  have hlex : ∀ a₁ a₂ b₁ b₂ S : ℕ, b₁ < S → b₂ < S →
      (a₁ * S + b₁ < a₂ * S + b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)) := by
    intro a₁ a₂ b₁ b₂ S hb₁ hb₂
    constructor
    · intro hlt
      rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
      · exact Or.inl ha
      · exact Or.inr ⟨rfl, by omega⟩
      · have hmul : (a₂ + 1) * S ≤ a₁ * S := Nat.mul_le_mul_right S ha
        rw [Nat.add_mul, one_mul] at hmul
        omega
    · rintro (ha | ⟨rfl, hb⟩)
      · have hmul : (a₁ + 1) * S ≤ a₂ * S := Nat.mul_le_mul_right S ha
        rw [Nat.add_mul, one_mul] at hmul
        omega
      · omega
  dsimp only [hPartitionOrder]
  rw [hlex _ _ _ _ R hru hrv, hlex _ _ _ _ B hbu hbv]
  have heq_iff : L.layer u * B + πH (P.part u) = L.layer v * B + πH (P.part v) ↔
      L.layer u = L.layer v ∧ P.part u = P.part v := by
    constructor
    · intro heq
      have hdiv : L.layer u = L.layer v := by
        have h1 : (L.layer u * B + πH (P.part u)) / B = L.layer u := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hbu, add_zero]
        have h2 : (L.layer v * B + πH (P.part v)) / B = L.layer v := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hbv, add_zero]
        rw [← h1, ← h2, heq]
      refine ⟨hdiv, hπH ?_⟩
      rw [hdiv] at heq; omega
    · rintro ⟨hl, hp⟩; rw [hl, hp]
  rw [heq_iff]
  tauto

/-- `hPartitionOrder` is injective whenever `πH` is injective and `rank` distinguishes vertices
within each bag-layer intersection `A_x ∩ V_d`. -/
theorem hPartitionOrder_injective [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ}
    (hrank : ∀ ⦃u v : V⦄, P.part u = P.part v → L.layer u = L.layer v → rank u = rank v → u = v) :
    Function.Injective (hPartitionOrder P L πH rank) := by
  intro u v huv
  have h1 := (hPartitionOrder_lt_iff P L hπH rank u v).not.mp (by omega)
  have h2 := (hPartitionOrder_lt_iff P L hπH rank v u).not.mp (by omega)
  push Not at h1 h2
  have hl : L.layer u = L.layer v := le_antisymm h2.1 h1.1
  have hp : P.part u = P.part v :=
    hπH (le_antisymm (h2.2 hl.symm).1 (h1.2 hl).1)
  have hr : rank u = rank v :=
    le_antisymm ((h2.2 hl.symm).2 hp.symm) ((h1.2 hl).2 hp)
  exact hrank hp hl hr

/-- `hPartitionOrder` respects layer order: `π u < π v` implies `L.layer u ≤ L.layer v`. -/
theorem layer_le_of_hPartitionOrder_lt [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ} {u v : V}
    (hlt : hPartitionOrder P L πH rank u < hPartitionOrder P L πH rank v) :
    L.layer u ≤ L.layer v := by
  rcases (hPartitionOrder_lt_iff P L hπH rank u v).mp hlt with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- Within the same layer, `hPartitionOrder` respects bag order weakly. -/
theorem bag_le_of_hPartitionOrder_lt [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ} {u v : V} (hlay : L.layer u = L.layer v)
    (hlt : hPartitionOrder P L πH rank u < hPartitionOrder P L πH rank v) :
    πH (P.part u) ≤ πH (P.part v) := by
  rcases (hPartitionOrder_lt_iff P L hπH rank u v).mp hlt with h | ⟨_, h | ⟨hp, _⟩⟩
  · omega
  · exact le_of_lt h
  · rw [hp]

/-- Within the same layer and same bag, `hPartitionOrder` strictly reflects `rank`. -/
theorem rank_lt_of_hPartitionOrder_lt [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ} {u v : V} (hlay : L.layer u = L.layer v) (hbag : P.part u = P.part v)
    (hlt : hPartitionOrder P L πH rank u < hPartitionOrder P L πH rank v) :
    rank u < rank v := by
  rcases (hPartitionOrder_lt_iff P L hπH rank u v).mp hlt with h | ⟨_, h | ⟨_, hr⟩⟩
  · omega
  · rw [hbag] at h; exact (lt_irrefl _ h).elim
  · exact hr

end LexOrder

/-! ### 3. Edge Categories (E.1)–(E.5) and Properties (P.1)–(P.3) -/

section EdgeCategories

variable {V W : Type*}

/-- Category `(E.1)`: intra-layer intra-bag edges of `G`. -/
@[expose] def intraLayerIntraBagGraph {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ L.layer u = L.layer v ∧ P.part u = P.part v
  symm := ⟨fun _ _ ⟨hadj, hl, hp⟩ ↦ ⟨hadj.symm, hl.symm, hp.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Category `(E.2)`: inter-layer intra-bag edges of `G`. -/
@[expose] def interLayerIntraBagGraph {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) : SimpleGraph V where
  Adj u v := G.Adj u v ∧
    (L.layer u + 1 = L.layer v ∨ L.layer v + 1 = L.layer u) ∧ P.part u = P.part v
  symm := ⟨fun _ _ ⟨hadj, hl, hp⟩ ↦ ⟨hadj.symm, hl.symm, hp.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Category `(E.3)`: intra-layer inter-bag edges of `G` whose bag-pair lies in subgraph `Q ≤ H`. -/
@[expose] def intraLayerInterBagSlice {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (Q : SimpleGraph W) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ L.layer u = L.layer v ∧ Q.Adj (P.part u) (P.part v)
  symm := ⟨fun _ _ ⟨hadj, hl, hq⟩ ↦ ⟨hadj.symm, hl.symm, hq.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Category `(E.4)`: forward inter-layer inter-bag edges of `G` projecting to `Q ≤ H`. -/
@[expose] def forwardInterLayerInterBagSlice {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (πH : W → ℕ) (Q : SimpleGraph W) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ Q.Adj (P.part u) (P.part v) ∧
    ((L.layer u + 1 = L.layer v ∧ πH (P.part u) < πH (P.part v)) ∨
      (L.layer v + 1 = L.layer u ∧ πH (P.part v) < πH (P.part u)))
  symm := ⟨fun _ _ ⟨hadj, hq, h⟩ ↦ ⟨hadj.symm, hq.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Category `(E.5)`: backward inter-layer inter-bag edges of `G` projecting to `Q ≤ H`. -/
@[expose] def backwardInterLayerInterBagSlice {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (πH : W → ℕ) (Q : SimpleGraph W) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ Q.Adj (P.part u) (P.part v) ∧
    ((L.layer u + 1 = L.layer v ∧ πH (P.part v) < πH (P.part u)) ∨
      (L.layer v + 1 = L.layer u ∧ πH (P.part u) < πH (P.part v)))
  symm := ⟨fun _ _ ⟨hadj, hq, h⟩ ↦ ⟨hadj.symm, hq.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- All inter-bag edges of `G` (union of `(E.3)`, `(E.4)`, `(E.5)`). -/
@[expose] def interBagGraph {G : SimpleGraph V} {H : SimpleGraph W} (P : G.HPartition H) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ H.Adj (P.part u) (P.part v)
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Covering of all edges of `G` by `(E.1)`, `(E.2)`, and the `Q`-slices of `(E.3)`–`(E.5)`. -/
theorem le_five_categories {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) {πH : W → ℕ} (hπH : Function.Injective πH)
    {k : ℕ} {Q : Fin k → SimpleGraph W} (hcovH : H ≤ ⨆ t, Q t) :
    G ≤ intraLayerIntraBagGraph P L ⊔ interLayerIntraBagGraph P L ⊔
      (⨆ t, intraLayerInterBagSlice P L (Q t)) ⊔
      (⨆ t, forwardInterLayerInterBagSlice P L πH (Q t)) ⊔
      (⨆ t, backwardInterLayerInterBagSlice P L πH (Q t)) := by
  intro u v huv
  rcases P.adj_part huv with hp | hH
  · rcases L.adj_layer huv with hl | hl
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨huv, hl, hp⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨huv, hl, hp⟩)))
  · obtain ⟨t, ht⟩ := iSup_adj.mp (hcovH hH)
    rcases L.adj_layer huv with hl | hlu | hlv
    · exact Or.inl (Or.inl (Or.inr (iSup_adj.mpr ⟨t, huv, hl, ht⟩)))
    · rcases lt_or_gt_of_ne (hπH.ne hH.ne) with hlt | hgt
      · exact Or.inl (Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inl ⟨hlu, hlt⟩⟩))
      · exact Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inl ⟨hlu, hgt⟩⟩)
    · rcases lt_or_gt_of_ne (hπH.ne hH.ne) with hlt | hgt
      · exact Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inr ⟨hlv, hlt⟩⟩)
      · exact Or.inl (Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inr ⟨hlv, hgt⟩⟩))

/-- Covering of all inter-bag edges of `G` by the `Q`-slices of `(E.3)`–`(E.5)`. -/
theorem interBagGraph_le_three_categories {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) {πH : W → ℕ} (hπH : Function.Injective πH)
    {k : ℕ} {Q : Fin k → SimpleGraph W} (hcovH : H ≤ ⨆ t, Q t) :
    interBagGraph P ≤
      (⨆ t, intraLayerInterBagSlice P L (Q t)) ⊔
      (⨆ t, forwardInterLayerInterBagSlice P L πH (Q t)) ⊔
      (⨆ t, backwardInterLayerInterBagSlice P L πH (Q t)) := by
  intro u v ⟨huv, hH⟩
  obtain ⟨t, ht⟩ := iSup_adj.mp (hcovH hH)
  rcases L.adj_layer huv with hl | hlu | hlv
  · exact Or.inl (Or.inl (iSup_adj.mpr ⟨t, huv, hl, ht⟩))
  · rcases lt_or_gt_of_ne (hπH.ne hH.ne) with hlt | hgt
    · exact Or.inl (Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inl ⟨hlu, hlt⟩⟩))
    · exact Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inl ⟨hlu, hgt⟩⟩)
  · rcases lt_or_gt_of_ne (hπH.ne hH.ne) with hlt | hgt
    · exact Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inr ⟨hlv, hlt⟩⟩)
    · exact Or.inl (Or.inr (iSup_adj.mpr ⟨t, huv, ht, Or.inr ⟨hlv, hgt⟩⟩))

/-- **Property `(P.2)` (`p:inter-layer-nest`)**: if two inter-layer edges `(u₁, v₁)` and `(u₂, v₂)`
strictly nest in `hPartitionOrder`, then `u₁, u₂` lie in the same layer `d` and `v₁, v₂` lie in the
next layer `d + 1`. -/
theorem interLayer_nest_same_layers [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ} {u₁ v₁ u₂ v₂ : V}
    (hl₁ : L.layer u₁ + 1 = L.layer v₁ ∨ L.layer v₁ + 1 = L.layer u₁)
    (hl₂ : L.layer u₂ + 1 = L.layer v₂ ∨ L.layer v₂ + 1 = L.layer u₂)
    (h12 : hPartitionOrder P L πH rank u₁ < hPartitionOrder P L πH rank u₂)
    (h22 : hPartitionOrder P L πH rank u₂ < hPartitionOrder P L πH rank v₂)
    (h21 : hPartitionOrder P L πH rank v₂ < hPartitionOrder P L πH rank v₁) :
    L.layer u₁ = L.layer u₂ ∧ L.layer v₁ = L.layer v₂ ∧ L.layer u₁ + 1 = L.layer v₁ := by
  have ha := layer_le_of_hPartitionOrder_lt hπH h12
  have hb := layer_le_of_hPartitionOrder_lt hπH h22
  have hc := layer_le_of_hPartitionOrder_lt hπH h21
  have h1 : L.layer u₁ + 1 = L.layer v₁ := by rcases hl₁ with h | h <;> omega
  have h2 : L.layer u₂ + 1 = L.layer v₂ := by rcases hl₂ with h | h <;> omega
  exact ⟨by omega, by omega, h1⟩

/-- If two intra-layer edges `(u₁, v₁)` and `(u₂, v₂)` strictly nest in `hPartitionOrder`, all four
endpoints lie in the same layer. -/
theorem intraLayer_nest_same_layer [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ} (hπH : Function.Injective πH)
    {rank : V → ℕ} {u₁ v₁ u₂ v₂ : V}
    (hl₁ : L.layer u₁ = L.layer v₁) (hl₂ : L.layer u₂ = L.layer v₂)
    (h12 : hPartitionOrder P L πH rank u₁ < hPartitionOrder P L πH rank u₂)
    (h22 : hPartitionOrder P L πH rank u₂ < hPartitionOrder P L πH rank v₂)
    (h21 : hPartitionOrder P L πH rank v₂ < hPartitionOrder P L πH rank v₁) :
    L.layer u₁ = L.layer u₂ ∧ L.layer v₁ = L.layer v₂ := by
  have ha := layer_le_of_hPartitionOrder_lt hπH h12
  have hb := layer_le_of_hPartitionOrder_lt hπH h22
  have hc := layer_le_of_hPartitionOrder_lt hπH h21
  exact ⟨by omega, by omega⟩

/-- **Property `(P.1)` for `(E.1)`**: two nested intra-layer intra-bag edges belong to the same bag
and the same layer. -/
theorem intraLayerIntraBag_nest_same_bag_and_layer [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ}
    (hπH : Function.Injective πH) {rank : V → ℕ} {u₁ v₁ u₂ v₂ : V}
    (h₁ : (intraLayerIntraBagGraph P L).Adj u₁ v₁)
    (h₂ : (intraLayerIntraBagGraph P L).Adj u₂ v₂)
    (h12 : hPartitionOrder P L πH rank u₁ < hPartitionOrder P L πH rank u₂)
    (h22 : hPartitionOrder P L πH rank u₂ < hPartitionOrder P L πH rank v₂)
    (h21 : hPartitionOrder P L πH rank v₂ < hPartitionOrder P L πH rank v₁) :
    P.part u₁ = P.part u₂ ∧ L.layer u₁ = L.layer u₂ := by
  have ⟨hlu, hlv⟩ := intraLayer_nest_same_layer hπH h₁.2.1 h₂.2.1 h12 h22 h21
  have hb1 := bag_le_of_hPartitionOrder_lt hπH hlu h12
  have hb2 := bag_le_of_hPartitionOrder_lt hπH hlv.symm h21
  rw [← h₁.2.2, ← h₂.2.2] at hb2
  exact ⟨hπH (le_antisymm hb1 hb2), hlu⟩

/-- **Property `(P.1)` + `(P.2)` for `(E.2)`**: two nested inter-layer intra-bag edges belong to
the same bag and span the same pair of consecutive layers. -/
theorem interLayerIntraBag_nest_same_bag_and_layers [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {πH : W → ℕ}
    (hπH : Function.Injective πH) {rank : V → ℕ} {u₁ v₁ u₂ v₂ : V}
    (h₁ : (interLayerIntraBagGraph P L).Adj u₁ v₁)
    (h₂ : (interLayerIntraBagGraph P L).Adj u₂ v₂)
    (h12 : hPartitionOrder P L πH rank u₁ < hPartitionOrder P L πH rank u₂)
    (h22 : hPartitionOrder P L πH rank u₂ < hPartitionOrder P L πH rank v₂)
    (h21 : hPartitionOrder P L πH rank v₂ < hPartitionOrder P L πH rank v₁) :
    P.part u₁ = P.part u₂ ∧ L.layer u₁ = L.layer u₂ ∧ L.layer v₁ = L.layer v₂ ∧
      L.layer u₁ + 1 = L.layer v₁ := by
  have ⟨hlu, hlv, hstep⟩ := interLayer_nest_same_layers hπH h₁.2.1 h₂.2.1 h12 h22 h21
  have hb1 := bag_le_of_hPartitionOrder_lt hπH hlu h12
  have hb2 := bag_le_of_hPartitionOrder_lt hπH hlv.symm h21
  rw [← h₁.2.2, ← h₂.2.2] at hb2
  exact ⟨hπH (le_antisymm hb1 hb2), hlu, hlv, hstep⟩

/-- **Category `(E.1)` rainbow bound**: intra-layer intra-bag edges avoid `(ℓ / 2 + 1)`-rainbows
in `hPartitionOrder`. -/
theorem intraLayerIntraBag_hasNoRainbow [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ)
    {πH : W → ℕ} (hπH : Function.Injective πH) (rank : V → ℕ) :
    HasNoRainbow (intraLayerIntraBagGraph P L) (hPartitionOrder P L πH rank) (ℓ / 2 + 1) := by
  classical
  rintro ⟨u, v, hadj, hu, hv, huv⟩
  let r := ℓ / 2 + 1
  have hsame : ∀ i : Fin r,
      P.part (u i) = P.part (u 0) ∧ L.layer (u i) = L.layer (u 0) ∧
        P.part (v i) = P.part (u 0) ∧ L.layer (v i) = L.layer (u 0) := by
    intro i
    rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
    · exact ⟨rfl, rfl, (hadj 0).2.2.symm, (hadj 0).2.1.symm⟩
    · have ⟨hbag, hlay⟩ := intraLayerIntraBag_nest_same_bag_and_layer hπH (hadj 0) (hadj i)
        (hu hpos) (huv i i) (hv hpos)
      exact ⟨hbag.symm, hlay.symm, (hadj i).2.2.symm.trans hbag.symm,
        (hadj i).2.1.symm.trans hlay.symm⟩
  let S_u : Finset V := Finset.univ.image u
  let S_v : Finset V := Finset.univ.image v
  have hdisj : Disjoint S_u S_v := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxv with ⟨j, _, heq⟩
    exact absurd heq.symm (ne_of_lt (huv i j) ∘ congrArg (hPartitionOrder P L πH rank))
  have hcard_u : S_u.card = r := by
    rw [Finset.card_image_of_injective _ (IsRainbow.injective_left ⟨hadj, hu, hv, huv⟩)]
    simp [r]
  have hcard_v : S_v.card = r := by
    rw [Finset.card_image_of_injective _ (IsRainbow.injective_right ⟨hadj, hu, hv, huv⟩)]
    simp [r]
  have hcard_union : (S_u ∪ S_v).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_u, hcard_v]; omega
  have hle := card_le_of_subset_bagLayerSetOf hw (x := P.part (u 0)) (d := L.layer (u 0))
    (s := S_u ∪ S_v) fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hxu | hxv
      · rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
        exact ⟨(hsame i).1, (hsame i).2.1⟩
      · rcases Finset.mem_image.mp hxv with ⟨i, _, rfl⟩
        exact ⟨(hsame i).2.2.1, (hsame i).2.2.2⟩
  omega

/-- **Category `(E.2)` rainbow bound**: inter-layer intra-bag edges avoid `(ℓ + 1)`-rainbows in
`hPartitionOrder`. -/
theorem interLayerIntraBag_hasNoRainbow [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ)
    {πH : W → ℕ} (hπH : Function.Injective πH) (rank : V → ℕ) :
    HasNoRainbow (interLayerIntraBagGraph P L) (hPartitionOrder P L πH rank) (ℓ + 1) := by
  classical
  rintro ⟨u, v, hadj, hu, hv, huv⟩
  have hsame : ∀ i : Fin (ℓ + 1),
      P.part (u i) = P.part (u 0) ∧ L.layer (u i) = L.layer (u 0) := by
    intro i
    rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
    · exact ⟨rfl, rfl⟩
    · have ⟨hbag, hlay, _, _⟩ := interLayerIntraBag_nest_same_bag_and_layers hπH (hadj 0) (hadj i)
        (hu hpos) (huv i i) (hv hpos)
      exact ⟨hbag.symm, hlay.symm⟩
  let S_u : Finset V := Finset.univ.image u
  have hcard_u : S_u.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ (IsRainbow.injective_left ⟨hadj, hu, hv, huv⟩)]
    simp
  have hle := card_le_of_subset_bagLayerSetOf hw (x := P.part (u 0)) (d := L.layer (u 0))
    (s := S_u) fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hsame i
  omega

/-- Shared `(P.3)` bag-sharing and rainbow-size core for `(E.3)`, `(E.4)`, and `(E.5)`. -/
private lemma interBagSlice_rainbow_bags_core [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ)
    {πH : W → ℕ} (hπH : Function.Injective πH) {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH)
    {rank : V → ℕ} {r : ℕ} (hr : 1 ≤ r) {u v : Fin r → V}
    (hu : StrictMono (fun i : Fin r ↦ hPartitionOrder P L πH rank (u i)))
    (hv : StrictAnti (fun i : Fin r ↦ hPartitionOrder P L πH rank (v i)))
    (hlu : ∀ i : Fin r, L.layer (u i) = L.layer (u ⟨0, hr⟩))
    (hlv : ∀ i : Fin r, L.layer (v i) = L.layer (v ⟨0, hr⟩))
    (hQadj : ∀ i : Fin r, Q.Adj (P.part (u i)) (P.part (v i)))
    (hdir : (∀ i : Fin r, πH (P.part (u i)) < πH (P.part (v i))) ∨
      (∀ i : Fin r, πH (P.part (v i)) < πH (P.part (u i)))) :
    ((∀ i : Fin r, P.part (u i) = P.part (u ⟨0, hr⟩)) ∨
      (∀ i : Fin r, P.part (v i) = P.part (v ⟨0, hr⟩))) ∧ r ≤ ℓ := by
  classical
  let i0 : Fin r := ⟨0, hr⟩
  let il : Fin r := ⟨r - 1, by omega⟩
  have hi0_le : ∀ x : Fin r, i0 ≤ x := fun x ↦ Nat.zero_le x.val
  have hle_il : ∀ x : Fin r, x ≤ il := fun x ↦ Nat.le_sub_one_of_lt x.isLt
  have hu_mono : Monotone (fun i : Fin r ↦ πH (P.part (u i))) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact bag_le_of_hPartitionOrder_lt hπH ((hlu i).trans (hlu j).symm) (hu hlt)
  have hv_anti : Antitone (fun i : Fin r ↦ πH (P.part (v i))) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact bag_le_of_hPartitionOrder_lt hπH ((hlv j).trans (hlv i).symm) (hv hlt)
  have hsame : (∀ i : Fin r, P.part (u i) = P.part (u i0)) ∨
      (∀ i : Fin r, P.part (v i) = P.part (v i0)) := by
    by_cases h1 : πH (P.part (u i0)) = πH (P.part (u il))
    · left
      intro i
      have hle1 : πH (P.part (u i0)) ≤ πH (P.part (u i)) := hu_mono (hi0_le i)
      have hle2 : πH (P.part (u i)) ≤ πH (P.part (u il)) := hu_mono (hle_il i)
      exact hπH (by omega)
    · right
      have hlt_u : πH (P.part (u i0)) < πH (P.part (u il)) :=
        lt_of_le_of_ne (hu_mono (hi0_le il)) h1
      have hv_eq : πH (P.part (v il)) = πH (P.part (v i0)) := by
        have hle := hv_anti (hi0_le il)
        by_contra hne
        have hlt_v : πH (P.part (v il)) < πH (P.part (v i0)) := lt_of_le_of_ne hle hne
        rcases hdir with hfwd | hbwd
        · exact hQ (hQadj i0) (hQadj il) hlt_u (hfwd il) hlt_v
        · exact hQ (hQadj il).symm (hQadj i0).symm hlt_v (hbwd i0) hlt_u
      intro i
      have hle1 : πH (P.part (v il)) ≤ πH (P.part (v i)) := hv_anti (hle_il i)
      have hle2 : πH (P.part (v i)) ≤ πH (P.part (v i0)) := hv_anti (hi0_le i)
      exact hπH (by omega)
  have hr_le : r ≤ ℓ := by
    rcases hsame with hsu | hsv
    · let S : Finset V := Finset.univ.image u
      have hinj_u : Function.Injective u :=
        fun _ _ h ↦ hu.injective (congrArg (hPartitionOrder P L πH rank) h)
      have hcard : S.card = r := by rw [Finset.card_image_of_injective _ hinj_u]; simp
      have hle := card_le_of_subset_bagLayerSetOf hw (x := P.part (u i0)) (d := L.layer (u i0))
        (s := S) fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ⟨hsu i, hlu i⟩
      omega
    · let S : Finset V := Finset.univ.image v
      have hinj_v : Function.Injective v :=
        fun _ _ h ↦ hv.injective (congrArg (hPartitionOrder P L πH rank) h)
      have hcard : S.card = r := by rw [Finset.card_image_of_injective _ hinj_v]; simp
      have hle := card_le_of_subset_bagLayerSetOf hw (x := P.part (v i0)) (d := L.layer (v i0))
        (s := S) fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ⟨hsv i, hlv i⟩
      omega
  exact ⟨hsame, hr_le⟩

/-- **Property `(P.3)` (`p:inter-rainbow`) for `(E.3)` (intra-layer inter-bag)**:
for any `r`-rainbow (`1 ≤ r`) in `intraLayerInterBagSlice P L Q` where `Q.IsQueuePage πH`, all
endpoints lie in a single layer, the bags satisfy `πH (P.part (u i)) < πH (P.part (v i))`, either
all left endpoints or all right endpoints share a bag, and `r ≤ ℓ`. -/
theorem intraLayerInterBagSlice_rainbow_bags [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ)
    {πH : W → ℕ} (hπH : Function.Injective πH) {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH)
    {rank : V → ℕ} {r : ℕ} (hr : 1 ≤ r) {u v : Fin r → V}
    (hR : IsRainbow (intraLayerInterBagSlice P L Q) (hPartitionOrder P L πH rank) r u v) :
    (∀ i : Fin r, L.layer (u i) = L.layer (u ⟨0, hr⟩) ∧ L.layer (v i) = L.layer (u ⟨0, hr⟩)) ∧
      (∀ i : Fin r, πH (P.part (u i)) < πH (P.part (v i))) ∧
      ((∀ i : Fin r, P.part (u i) = P.part (u ⟨0, hr⟩)) ∨
        (∀ i : Fin r, P.part (v i) = P.part (v ⟨0, hr⟩))) ∧
      r ≤ ℓ := by
  rcases hR with ⟨hadj, hu, hv, huv⟩
  let i0 : Fin r := ⟨0, hr⟩
  have hlay : ∀ i : Fin r, L.layer (u i) = L.layer (u i0) ∧ L.layer (v i) = L.layer (u i0) := by
    intro i
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h | hpos
    · have hi : i = i0 := Fin.ext h.symm
      rw [hi]; exact ⟨rfl, (hadj i0).2.1.symm⟩
    · have ⟨hlu, _⟩ := intraLayer_nest_same_layer hπH (hadj i0).2.1 (hadj i).2.1
        (hu hpos) (huv i i) (hv hpos)
      exact ⟨hlu.symm, (hadj i).2.1.symm.trans hlu.symm⟩
  have hbag_lt : ∀ i : Fin r, πH (P.part (u i)) < πH (P.part (v i)) := fun i ↦ by
    have hle := bag_le_of_hPartitionOrder_lt hπH ((hlay i).1.trans (hlay i).2.symm) (huv i i)
    have hne : πH (P.part (u i)) ≠ πH (P.part (v i)) := hπH.ne (hadj i).2.2.ne
    omega
  have ⟨hsame, hr_le⟩ := interBagSlice_rainbow_bags_core hw hπH hQ hr hu hv
    (fun i ↦ (hlay i).1) (fun i ↦ (hlay i).2.trans (hlay i0).2.symm)
    (fun i ↦ (hadj i).2.2) (Or.inl hbag_lt)
  exact ⟨hlay, hbag_lt, hsame, hr_le⟩

/-- **Property `(P.3)` (`p:inter-rainbow`) for `(E.4)` (forward inter-layer inter-bag)**:
for any `r`-rainbow (`1 ≤ r`) in `forwardInterLayerInterBagSlice P L πH Q` where
`Q.IsQueuePage πH`, all `u i` lie in a layer `d`, all `v i` lie in layer `d + 1`,
`πH (P.part (u i)) < πH (P.part (v i))`, either all `u i` or all `v i` share a bag, and `r ≤ ℓ`. -/
theorem forwardInterLayerInterBagSlice_rainbow_bags [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ}
    (hw : HasLayeringWidth P L ℓ) {πH : W → ℕ} (hπH : Function.Injective πH)
    {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH) {rank : V → ℕ} {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin r → V}
    (hR : IsRainbow (forwardInterLayerInterBagSlice P L πH Q) (hPartitionOrder P L πH rank) r u v) :
    (∀ i : Fin r, L.layer (u i) = L.layer (u ⟨0, hr⟩) ∧
        L.layer (v i) = L.layer (u ⟨0, hr⟩) + 1) ∧
      (∀ i : Fin r, πH (P.part (u i)) < πH (P.part (v i))) ∧
      ((∀ i : Fin r, P.part (u i) = P.part (u ⟨0, hr⟩)) ∨
        (∀ i : Fin r, P.part (v i) = P.part (v ⟨0, hr⟩))) ∧
      r ≤ ℓ := by
  rcases hR with ⟨hadj, hu, hv, huv⟩
  let i0 : Fin r := ⟨0, hr⟩
  have hstep_all : ∀ i : Fin r,
      L.layer (u i) + 1 = L.layer (v i) ∧ πH (P.part (u i)) < πH (P.part (v i)) := fun i ↦ by
    have hle := layer_le_of_hPartitionOrder_lt hπH (huv i i)
    rcases (hadj i).2.2 with ⟨hl, hb⟩ | ⟨hl, _⟩
    · exact ⟨hl, hb⟩
    · omega
  have hlay : ∀ i : Fin r,
      L.layer (u i) = L.layer (u i0) ∧ L.layer (v i) = L.layer (u i0) + 1 := by
    intro i
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h | hpos
    · have hi : i = i0 := Fin.ext h.symm
      rw [hi]; exact ⟨rfl, (hstep_all i0).1.symm⟩
    · have ⟨hlu, _, _⟩ := interLayer_nest_same_layers hπH (Or.inl (hstep_all i0).1)
        (Or.inl (hstep_all i).1) (hu hpos) (huv i i) (hv hpos)
      exact ⟨hlu.symm, by have := (hstep_all i).1; omega⟩
  have ⟨hsame, hr_le⟩ := interBagSlice_rainbow_bags_core hw hπH hQ hr hu hv
    (fun i ↦ (hlay i).1) (fun i ↦ (hlay i).2.trans (hlay i0).2.symm)
    (fun i ↦ (hadj i).2.1) (Or.inl fun i ↦ (hstep_all i).2)
  exact ⟨hlay, fun i ↦ (hstep_all i).2, hsame, hr_le⟩

/-- **Property `(P.3)` (`p:inter-rainbow`) for `(E.5)` (backward inter-layer inter-bag)**:
for any `r`-rainbow (`1 ≤ r`) in `backwardInterLayerInterBagSlice P L πH Q` where
`Q.IsQueuePage πH`, all `u i` lie in a layer `d`, all `v i` lie in layer `d + 1`,
`πH (P.part (v i)) < πH (P.part (u i))`, either all `u i` or all `v i` share a bag, and `r ≤ ℓ`. -/
theorem backwardInterLayerInterBagSlice_rainbow_bags [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ}
    (hw : HasLayeringWidth P L ℓ) {πH : W → ℕ} (hπH : Function.Injective πH)
    {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH) {rank : V → ℕ} {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin r → V}
    (hR : IsRainbow (backwardInterLayerInterBagSlice P L πH Q)
      (hPartitionOrder P L πH rank) r u v) :
    (∀ i : Fin r, L.layer (u i) = L.layer (u ⟨0, hr⟩) ∧
        L.layer (v i) = L.layer (u ⟨0, hr⟩) + 1) ∧
      (∀ i : Fin r, πH (P.part (v i)) < πH (P.part (u i))) ∧
      ((∀ i : Fin r, P.part (u i) = P.part (u ⟨0, hr⟩)) ∨
        (∀ i : Fin r, P.part (v i) = P.part (v ⟨0, hr⟩))) ∧
      r ≤ ℓ := by
  rcases hR with ⟨hadj, hu, hv, huv⟩
  let i0 : Fin r := ⟨0, hr⟩
  have hstep_all : ∀ i : Fin r,
      L.layer (u i) + 1 = L.layer (v i) ∧ πH (P.part (v i)) < πH (P.part (u i)) := fun i ↦ by
    have hle := layer_le_of_hPartitionOrder_lt hπH (huv i i)
    rcases (hadj i).2.2 with ⟨hl, hb⟩ | ⟨hl, _⟩
    · exact ⟨hl, hb⟩
    · omega
  have hlay : ∀ i : Fin r,
      L.layer (u i) = L.layer (u i0) ∧ L.layer (v i) = L.layer (u i0) + 1 := by
    intro i
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with h | hpos
    · have hi : i = i0 := Fin.ext h.symm
      rw [hi]; exact ⟨rfl, (hstep_all i0).1.symm⟩
    · have ⟨hlu, _, _⟩ := interLayer_nest_same_layers hπH (Or.inl (hstep_all i0).1)
        (Or.inl (hstep_all i).1) (hu hpos) (huv i i) (hv hpos)
      exact ⟨hlu.symm, by have := (hstep_all i).1; omega⟩
  have ⟨hsame, hr_le⟩ := interBagSlice_rainbow_bags_core hw hπH hQ hr hu hv
    (fun i ↦ (hlay i).1) (fun i ↦ (hlay i).2.trans (hlay i0).2.symm)
    (fun i ↦ (hadj i).2.1) (Or.inr fun i ↦ (hstep_all i).2)
  exact ⟨hlay, fun i ↦ (hstep_all i).2, hsame, hr_le⟩

/-- Category `(E.3)` per-queue rainbow bound: no `(ℓ + 1)`-rainbow. -/
theorem intraLayerInterBagSlice_hasNoRainbow [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ)
    {πH : W → ℕ} (hπH : Function.Injective πH) {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH)
    (rank : V → ℕ) :
    HasNoRainbow (intraLayerInterBagSlice P L Q) (hPartitionOrder P L πH rank) (ℓ + 1) := by
  rintro ⟨u, v, hR⟩
  have h := (intraLayerInterBagSlice_rainbow_bags hw hπH hQ (Nat.succ_pos ℓ) hR).2.2.2
  omega

/-- Category `(E.4)` per-queue rainbow bound: no `(ℓ + 1)`-rainbow. -/
theorem forwardInterLayerInterBagSlice_hasNoRainbow [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ}
    (hw : HasLayeringWidth P L ℓ) {πH : W → ℕ} (hπH : Function.Injective πH)
    {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH) (rank : V → ℕ) :
    HasNoRainbow (forwardInterLayerInterBagSlice P L πH Q)
      (hPartitionOrder P L πH rank) (ℓ + 1) := by
  rintro ⟨u, v, hR⟩
  have h := (forwardInterLayerInterBagSlice_rainbow_bags hw hπH hQ (Nat.succ_pos ℓ) hR).2.2.2
  omega

/-- Category `(E.5)` per-queue rainbow bound: no `(ℓ + 1)`-rainbow. -/
theorem backwardInterLayerInterBagSlice_hasNoRainbow [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {P : G.HPartition H} {L : GraphLayering G} {ℓ : ℕ}
    (hw : HasLayeringWidth P L ℓ) {πH : W → ℕ} (hπH : Function.Injective πH)
    {Q : SimpleGraph W} (hQ : Q.IsQueuePage πH) (rank : V → ℕ) :
    HasNoRainbow (backwardInterLayerInterBagSlice P L πH Q)
      (hPartitionOrder P L πH rank) (ℓ + 1) := by
  rintro ⟨u, v, hR⟩
  have h := (backwardInterLayerInterBagSlice_rainbow_bags hw hπH hQ (Nat.succ_pos ℓ) hR).2.2.2
  omega

end EdgeCategories

/-! ### 4. Lemma `lem:hpartitionqueus` and Refined 42-Queue Assembly -/

section MainLemmas

variable {V W : Type*}

/-- **Lemma `lem:hpartitionqueus` (Dujmović et al. 2020, Lemma 9; `main.tex:277-288`)**:
for finite graphs `G` and `H`, if `H` admits a `k`-queue layout and `G` has an `H`-partition `P`
of layered-width `ℓ` with respect to a layering `L`, then `G` admits a
`(3 * ℓ * k + (3 * ℓ) / 2)`-queue layout using the layered vertex order `hPartitionOrder`. -/
theorem lemma_hpartition_queues [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k ℓ : ℕ} (hH : H.HasQueueNumberLe k) (P : G.HPartition H) (L : GraphLayering G)
    (hw : HasLayeringWidth P L ℓ) :
    ∃ (π : V → ℕ), Function.Injective π ∧
      (∀ u v : V, L.layer u < L.layer v → π u < π v) ∧
      ∃ (Q : Fin (3 * ℓ * k + (3 * ℓ) / 2) → SimpleGraph V),
        (∀ i, (Q i).IsQueuePage π) ∧ G ≤ ⨆ i, Q i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨πH, hπH, QH, hQH, hcovH⟩ := hH
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rank : V → ℕ := Fin.val ∘ eV
  let π : V → ℕ := hPartitionOrder P L πH rank
  have hπ_inj : Function.Injective π :=
    hPartitionOrder_injective P L hπH fun _ _ _ _ h ↦ eV.injective (Fin.ext h)
  have hE1 := exists_queuePages_of_hasNoRainbow hπ_inj
    (intraLayerIntraBag_hasNoRainbow hw hπH rank)
  have hE2 := exists_queuePages_of_hasNoRainbow hπ_inj
    (interLayerIntraBag_hasNoRainbow hw hπH rank)
  have hE3 := exists_queuePages_iSup (G := fun t : Fin k ↦ intraLayerInterBagSlice P L (QH t))
    (k := fun _ : Fin k ↦ ℓ) fun t ↦
      exists_queuePages_of_hasNoRainbow hπ_inj
        (intraLayerInterBagSlice_hasNoRainbow hw hπH (hQH t) rank)
  have hE4 := exists_queuePages_iSup
    (G := fun t : Fin k ↦ forwardInterLayerInterBagSlice P L πH (QH t))
    (k := fun _ : Fin k ↦ ℓ) fun t ↦
      exists_queuePages_of_hasNoRainbow hπ_inj
        (forwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH t) rank)
  have hE5 := exists_queuePages_iSup
    (G := fun t : Fin k ↦ backwardInterLayerInterBagSlice P L πH (QH t))
    (k := fun _ : Fin k ↦ ℓ) fun t ↦
      exists_queuePages_of_hasNoRainbow hπ_inj
        (backwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH t) rank)
  have h12 := exists_queuePages_sup hE1 hE2
  have h123 := exists_queuePages_sup h12 hE3
  have h1234 := exists_queuePages_sup h123 hE4
  have h12345 := exists_queuePages_sup h1234 hE5
  obtain ⟨Qraw, hQraw, hcovRaw⟩ := h12345
  have hGcov : G ≤ _ := (le_five_categories P L hπH hcovH).trans hcovRaw
  have hsum_eq :
      ℓ / 2 + ℓ + ∑ _ : Fin k, ℓ + ∑ _ : Fin k, ℓ + ∑ _ : Fin k, ℓ =
        3 * ℓ * k + (3 * ℓ) / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdiv : ℓ / 2 + ℓ = (3 * ℓ) / 2 := by omega
    have hmul : k * ℓ + k * ℓ + k * ℓ = 3 * ℓ * k := by ring
    omega
  refine ⟨π, hπ_inj, fun u v huv ↦ (hPartitionOrder_lt_iff P L hπH rank u v).mpr (Or.inl huv),
    fun i ↦ Qraw (Fin.cast hsum_eq.symm i), fun i ↦ hQraw _, ?_⟩
  intro u v huv
  obtain ⟨i, hi⟩ := iSup_adj.mp (hGcov huv)
  exact iSup_adj.mpr ⟨Fin.cast hsum_eq i, by simpa using hi⟩

/-- **Equation `eq:upper_bound` (`main.tex:285-287`)**:
for finite graphs `G` and `H`, if `G` has an `H`-partition of layered-width `ℓ`, then
`qn(G) ≤ 3 * ℓ * qn(H) + ⌊3ℓ / 2⌋`. -/
theorem queueNumber_le_of_hPartition [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) {ℓ : ℕ} (hw : HasLayeringWidth P L ℓ) :
    queueNumber G ≤ 3 * ℓ * queueNumber H + (3 * ℓ) / 2 := by
  obtain ⟨π, hπ, _, Q, hQ, hcov⟩ :=
    lemma_hpartition_queues (hasQueueNumberLe_queueNumber H) P L hw
  exact queueNumber_le_of_hasQueueNumberLe ⟨π, hπ, Q, hQ, hcov⟩

/-- **Refined 42-queue assembly**: given a layered-width-`3` `H`-partition `P` with respect to `L`,
a `5`-queue layout `(πH, QH)` of `H`, and an intra-bag-layer ranking `rank` such that:
1. inter-layer intra-bag edges `(E.2)` avoid `3`-rainbows (`lem:reduce_1`), and
2. for `c ∈ {2, 3}`, the `QH c`-slices of `(E.3)`, `(E.4)`, and `(E.5)` avoid `3`-rainbows
   (`lem:reduce_2`),
the inter-bag edges avoid a `40`-rainbow (in fact partition into `39` queue pages), and `G` admits
a `42`-queue layout under `hPartitionOrder P L πH rank`. -/
theorem hasQueueNumberLe_42_of_rainbow_bounds [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : G.HPartition H) (L : GraphLayering G) (hw : HasLayeringWidth P L 3)
    {πH : W → ℕ} (hπH : Function.Injective πH)
    {QH : Fin 5 → SimpleGraph W} (hQH : ∀ i, (QH i).IsQueuePage πH) (hcovH : H ≤ ⨆ i, QH i)
    {rank : V → ℕ}
    (hrank : ∀ ⦃u v : V⦄, P.part u = P.part v → L.layer u = L.layer v → rank u = rank v → u = v)
    (hred1 : HasNoRainbow (interLayerIntraBagGraph P L) (hPartitionOrder P L πH rank) 3)
    (hred2_intra : ∀ c : Fin 5, (c = 2 ∨ c = 3) →
      HasNoRainbow (intraLayerInterBagSlice P L (QH c)) (hPartitionOrder P L πH rank) 3)
    (hred2_fwd : ∀ c : Fin 5, (c = 2 ∨ c = 3) →
      HasNoRainbow (forwardInterLayerInterBagSlice P L πH (QH c))
        (hPartitionOrder P L πH rank) 3)
    (hred2_bwd : ∀ c : Fin 5, (c = 2 ∨ c = 3) →
      HasNoRainbow (backwardInterLayerInterBagSlice P L πH (QH c))
        (hPartitionOrder P L πH rank) 3) :
    HasNoRainbow (interBagGraph P) (hPartitionOrder P L πH rank) 40 ∧
      G.HasQueueNumberLe 42 := by
  let π := hPartitionOrder P L πH rank
  have hπ_inj : Function.Injective π := hPartitionOrder_injective P L hπH hrank
  let qCap : Fin 5 → ℕ := fun c ↦ if c = 2 ∨ c = 3 then 2 else 3
  have hsum13 : ∑ c : Fin 5, qCap c = 13 := by decide
  have hE1 := exists_queuePages_of_hasNoRainbow hπ_inj
    (intraLayerIntraBag_hasNoRainbow hw hπH rank)
  have hE2 := exists_queuePages_of_hasNoRainbow hπ_inj hred1
  have hE3 := exists_queuePages_iSup (G := fun c : Fin 5 ↦ intraLayerInterBagSlice P L (QH c))
    (k := qCap) fun c ↦ by
      fin_cases c
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (intraLayerInterBagSlice_hasNoRainbow hw hπH (hQH 0) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (intraLayerInterBagSlice_hasNoRainbow hw hπH (hQH 1) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_intra 2 (Or.inl rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_intra 3 (Or.inr rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (intraLayerInterBagSlice_hasNoRainbow hw hπH (hQH 4) rank)
  have hE4 := exists_queuePages_iSup
    (G := fun c : Fin 5 ↦ forwardInterLayerInterBagSlice P L πH (QH c)) (k := qCap) fun c ↦ by
      fin_cases c
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (forwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 0) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (forwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 1) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_fwd 2 (Or.inl rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_fwd 3 (Or.inr rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (forwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 4) rank)
  have hE5 := exists_queuePages_iSup
    (G := fun c : Fin 5 ↦ backwardInterLayerInterBagSlice P L πH (QH c)) (k := qCap) fun c ↦ by
      fin_cases c
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (backwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 0) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (backwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 1) rank)
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_bwd 2 (Or.inl rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj (hred2_bwd 3 (Or.inr rfl))
      · exact exists_queuePages_of_hasNoRainbow hπ_inj
          (backwardInterLayerInterBagSlice_hasNoRainbow hw hπH (hQH 4) rank)
  have h34 := exists_queuePages_sup hE3 hE4
  have h345 := exists_queuePages_sup h34 hE5
  obtain ⟨Qinter, hQinter, hcovInter⟩ := h345
  have hInterNo40 : HasNoRainbow (interBagGraph P) π 40 := by
    have hno := hasNoRainbow_of_queuePages hQinter
      ((interBagGraph_le_three_categories P L hπH hcovH).trans hcovInter)
    have h39 : (∑ c : Fin 5, qCap c) + (∑ c : Fin 5, qCap c) + (∑ c : Fin 5, qCap c) + 1 = 40 := by
      rw [hsum13]
    rwa [h39] at hno
  have h12 := exists_queuePages_sup hE1 hE2
  have hall := exists_queuePages_sup h12 ⟨Qinter, hQinter, hcovInter⟩
  obtain ⟨Qall, hQall, hcovAll⟩ := hall
  have h42 : (3 / 2 + 2) + ((∑ c : Fin 5, qCap c) + (∑ c : Fin 5, qCap c) +
      (∑ c : Fin 5, qCap c)) = 42 := by
    rw [hsum13]
  refine ⟨hInterNo40, π, hπ_inj, fun i ↦ Qall (Fin.cast h42.symm i), fun i ↦ hQall _, ?_⟩
  intro u v huv
  have hcov : G ≤ (intraLayerIntraBagGraph P L ⊔ interLayerIntraBagGraph P L) ⊔
      ((⨆ t, intraLayerInterBagSlice P L (QH t)) ⊔
        (⨆ t, forwardInterLayerInterBagSlice P L πH (QH t)) ⊔
        (⨆ t, backwardInterLayerInterBagSlice P L πH (QH t))) := by
    intro a b hab
    have h5 := le_five_categories P L hπH hcovH hab
    rcases h5 with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inl (Or.inl h3))
    · exact Or.inr (Or.inl (Or.inr h4))
    · exact Or.inr (Or.inr h5)
  obtain ⟨i, hi⟩ := iSup_adj.mp (hcovAll (hcov huv))
  exact iSup_adj.mpr ⟨Fin.cast h42 i, by simpa using hi⟩

end MainLemmas

end Papers.arxiv_2106_08003
