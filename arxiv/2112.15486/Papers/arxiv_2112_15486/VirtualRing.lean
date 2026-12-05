module

/- Source paper provenance (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang, "Efficient and Reliable
   Overlay Networks for Decentralized Federated Learning", arXiv:2112.15486 (v1),
   https://arxiv.org/abs/2112.15486, dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Virtual-Ring Overlay Topologies for Decentralized Federated Learning

This module formalizes the practical $d$-regular overlay network construction and single-node
two-hop failure recovery protocol from Section 4 of Yifan Hua, Kevin Miller, Andrea L. Bertozzi,
Chen Qian, and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized Federated
Learning"* (`arXiv:2112.15486v1`):

1. **Virtual coordinates and single-space circular rings**:
`Papers.«arxiv-2112.15486».IsValidVirtualCoords`
   assigns to each node $v \in V$ an $L$-tuple of distinct coordinates in $[0, 1)^L$. For any
   injective coordinate map $x : V \to \mathbb{R}$, `Papers.«arxiv-2112.15486».ringOrderEquiv`
   canonically
   orders the vertices in increasing coordinate order, and
   `Papers.«arxiv-2112.15486».ringSpaceGraph`
   defines the resulting circular ring graph, proved isomorphic to `SimpleGraph.cycleGraph`,
   connected, and $2$-regular for $|V| \ge 3$.
2. **Multi-ring overlay graph**: `Papers.«arxiv-2112.15486».virtualRingOverlayGraph` forms the union
   (supremum) of the $L$ virtual-ring graphs. We prove connectedness for $L \ge 1$ and $|V| \ge 3$
   (`Papers.«arxiv-2112.15486».connected_virtualRingOverlayGraph`), the degree upper bound $\deg(v)
   \le 2L$
   (`Papers.«arxiv-2112.15486».degree_virtualRingOverlayGraph_le`), and exact $2L$-regularity when
   the $L$
   rings share no colliding edges (`Papers.«arxiv-2112.15486».HasNoRingCollision`,
   `Papers.«arxiv-2112.15486».isRegularOfDegree_virtualRingOverlay_of_no_collision`).
3. **Collision repair and the 9-node 2-ring example**:
`Papers.«arxiv-2112.15486».connected_sup_of_connected`
   and `Papers.«arxiv-2112.15486».degree_sup_of_disjoint_matching` establish that adjoining an
   edge-disjoint matching on deficit vertices preserves connectedness and restores exact
   regularity. We instantiate this on the exact 9-node 2-ring configuration `fig1Coords`
   ($A \dots I$), proving coordinate validity
   (`Papers.«arxiv-2112.15486».isValidVirtualCoords_fig1`),
   identifying the exact colliding edges `{0, 8}` (`{A, I}`) and `{3, 4}` (`{D, E}`)
   (`Papers.«arxiv-2112.15486».fig1_colliding_edgeSet`,
   `Papers.«arxiv-2112.15486».fig1_colliding_adj_iff`), and
   proving that adjoining the two cross-edges `{0, 3}` (`{A, D}`) and `{8, 4}` (`{I, E}`) yields
   a connected $4$-regular graph
   (`Papers.«arxiv-2112.15486».fig1RepairedGraph_connected_and_regular`).
4. **Two-hop single-node failure recovery**: for $|V| \ge 4$ and a failing node $x \in V$,
   `Papers.«arxiv-2112.15486».twoHopRecoverGraph` removes $x$ and connects the two adjacent
   neighbors
   $y_i, z_i$ of $x$ in each virtual space $i$. We prove that this protocol reconstructs the
   exact virtual-ring overlay graph on $V \setminus \{x\}$
   (`Papers.«arxiv-2112.15486».twoHopRecoverGraph_eq_virtualRingOverlayGraph`), preserving
   connectedness and
   the $2L$ degree bound (`Papers.«arxiv-2112.15486».connected_twoHopRecoverGraph`,
   `Papers.«arxiv-2112.15486».degree_twoHopRecoverGraph_le`).

## Main declarations

- **Virtual coordinates & single-space ring**: `Papers.«arxiv-2112.15486».IsValidVirtualCoords`,
  `Papers.«arxiv-2112.15486».isValidVirtualCoords_def`,
  `Papers.«arxiv-2112.15486».isValidVirtualCoords_iff`,
  `Papers.«arxiv-2112.15486».IsValidVirtualCoords.restrict`,
  `Papers.«arxiv-2112.15486».ringOrderEquiv`,
  `Papers.«arxiv-2112.15486».ringOrderEquiv_def`, `Papers.«arxiv-2112.15486».apply_ringOrderEquiv`,
  `Papers.«arxiv-2112.15486».strictMono_comp_ringOrderEquiv`,
  `Papers.«arxiv-2112.15486».ringOrderEquiv_eq_iff`,
  `Papers.«arxiv-2112.15486».ringSpaceGraph`, `Papers.«arxiv-2112.15486».ringSpaceGraph_def`,
  `Papers.«arxiv-2112.15486».ringSpaceGraph_adj`,
  `Papers.«arxiv-2112.15486».ringSpaceGraph_eq_top_of_card_eq_two`,
  `Papers.«arxiv-2112.15486».ringSpaceGraphCycleIso`,
  `Papers.«arxiv-2112.15486».connected_ringSpaceGraph`,
  `Papers.«arxiv-2112.15486».isRegularOfDegree_ringSpaceGraph`.
- **Multi-ring overlay graph**: `Papers.«arxiv-2112.15486».virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».virtualRingOverlayGraph_def`,
  `Papers.«arxiv-2112.15486».virtualRingOverlayGraph_adj`,
  `Papers.«arxiv-2112.15486».connected_virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».degree_virtualRingOverlayGraph_le`,
  `Papers.«arxiv-2112.15486».HasNoRingCollision`,
  `Papers.«arxiv-2112.15486».hasNoRingCollision_def`,
  `Papers.«arxiv-2112.15486».hasNoRingCollision_iff`,
  `Papers.«arxiv-2112.15486».isRegularOfDegree_virtualRingOverlay_of_no_collision`.
- **Collision repair & 9-node witness**: `Papers.«arxiv-2112.15486».connected_sup_of_connected`,
  `Papers.«arxiv-2112.15486».degree_sup_of_disjoint_matching`,
  `Papers.«arxiv-2112.15486».fig1Coords`,
  `Papers.«arxiv-2112.15486».isValidVirtualCoords_fig1`,
  `Papers.«arxiv-2112.15486».fig1_colliding_edgeSet`,
  `Papers.«arxiv-2112.15486».fig1_colliding_adj_iff`,
  `Papers.«arxiv-2112.15486».not_hasNoRingCollision_fig1`,
  `Papers.«arxiv-2112.15486».fig1RepairGraph`, `Papers.«arxiv-2112.15486».fig1RepairedGraph`,
  `Papers.«arxiv-2112.15486».fig1RepairedGraph_connected_and_regular`.
- **Two-hop single-node failure recovery**: `Papers.«arxiv-2112.15486».ringPredNeighbor`,
  `Papers.«arxiv-2112.15486».ringSuccNeighbor`, `Papers.«arxiv-2112.15486».twoHopRecoverGraph`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph_def`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph_adj`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph_eq_sup_fromEdgeSet`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph_eq_virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».connected_twoHopRecoverGraph`,
  `Papers.«arxiv-2112.15486».degree_twoHopRecoverGraph_le`.

## Source correspondence

- Section 4 (`\label{sec:practical-network}`), virtual coordinates and circular ring spaces:
  `Papers.«arxiv-2112.15486».IsValidVirtualCoords`, `Papers.«arxiv-2112.15486».ringOrderEquiv`,
  `Papers.«arxiv-2112.15486».ringSpaceGraph`, `Papers.«arxiv-2112.15486».ringSpaceGraphCycleIso`,
  `Papers.«arxiv-2112.15486».connected_ringSpaceGraph`,
  `Papers.«arxiv-2112.15486».isRegularOfDegree_ringSpaceGraph`.
- Section 4 (`\label{sec:practical-network}`), $L$-space overlay graph ($d = 2L$):
  `Papers.«arxiv-2112.15486».virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».connected_virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».degree_virtualRingOverlayGraph_le`,
  `Papers.«arxiv-2112.15486».HasNoRingCollision`,
  `Papers.«arxiv-2112.15486».isRegularOfDegree_virtualRingOverlay_of_no_collision`.
- Section 4 (`\label{sec:practical-network}`) & Figure 1 (`\label{fig:DFL-topology}`), collision
  repair and 9-node 2-ring construction: `Papers.«arxiv-2112.15486».connected_sup_of_connected`,
  `Papers.«arxiv-2112.15486».degree_sup_of_disjoint_matching`,
  `Papers.«arxiv-2112.15486».fig1Coords`,
  `Papers.«arxiv-2112.15486».isValidVirtualCoords_fig1`,
  `Papers.«arxiv-2112.15486».fig1_colliding_edgeSet`,
  `Papers.«arxiv-2112.15486».fig1_colliding_adj_iff`, `Papers.«arxiv-2112.15486».fig1RepairGraph`,
  `Papers.«arxiv-2112.15486».fig1RepairedGraph`,
  `Papers.«arxiv-2112.15486».fig1RepairedGraph_connected_and_regular`.
- Section 4.1 (`Network recovery from node failures`), two-hop neighbor recovery protocol:
  `Papers.«arxiv-2112.15486».ringPredNeighbor`, `Papers.«arxiv-2112.15486».ringSuccNeighbor`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph`,
  `Papers.«arxiv-2112.15486».twoHopRecoverGraph_eq_virtualRingOverlayGraph`,
  `Papers.«arxiv-2112.15486».connected_twoHopRecoverGraph`,
  `Papers.«arxiv-2112.15486».degree_twoHopRecoverGraph_le`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15486

/-! ### 1. Virtual Coordinates and Single-Space Circular Ring -/

/-- A virtual-coordinate assignment `coords : V → Fin L → ℝ` is valid when every coordinate lies
in `[0, 1)` and each virtual space `i : Fin L` assigns pairwise distinct coordinates to vertices. -/
def IsValidVirtualCoords {V : Type*} (L : ℕ) (coords : V → Fin L → ℝ) : Prop :=
  (∀ v i, 0 ≤ coords v i ∧ coords v i < 1) ∧
    (∀ i, Function.Injective (fun v ↦ coords v i))

lemma isValidVirtualCoords_def {V : Type*} (L : ℕ) (coords : V → Fin L → ℝ) :
    IsValidVirtualCoords L coords =
      ((∀ v i, 0 ≤ coords v i ∧ coords v i < 1) ∧
        (∀ i, Function.Injective (fun v ↦ coords v i))) :=
  rfl

@[simp, grind =]
lemma isValidVirtualCoords_iff {V : Type*} (L : ℕ) (coords : V → Fin L → ℝ) :
    IsValidVirtualCoords L coords ↔
      (∀ v i, 0 ≤ coords v i ∧ coords v i < 1) ∧
        (∀ i, Function.Injective (fun v ↦ coords v i)) :=
  Iff.rfl

/-- Restricting a valid virtual-coordinate assignment to the subtype `{v : V // v ≠ x}` of
surviving nodes preserves validity. -/
lemma IsValidVirtualCoords.restrict {V : Type*} {L : ℕ} {coords : V → Fin L → ℝ}
    (hcoords : IsValidVirtualCoords L coords) (x : V) :
    IsValidVirtualCoords L (fun v : {v : V // v ≠ x} ↦ coords v.1) :=
  ⟨fun v i ↦ hcoords.1 v.1 i, fun i _ _ huv ↦ Subtype.ext (hcoords.2 i huv)⟩

/-- Canonical increasing ordering `Fin (Fintype.card V) ≃ V` induced by an injective real-valued
coordinate map `x : V → ℝ` via `Finset.orderIsoOfFin` on `Finset.univ.image x`. -/
noncomputable def ringOrderEquiv {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) : Fin (Fintype.card V) ≃ V :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  have hcard : (Finset.univ.image x).card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
  ((Finset.univ.image x).orderIsoOfFin hcard).toEquiv.trans
    (Equiv.ofBijective
      (fun v ↦ ⟨x v, Finset.mem_image_of_mem x (Finset.mem_univ v)⟩)
      ⟨fun _ _ h ↦ hx (congr_arg Subtype.val h),
       fun ⟨_, hy⟩ ↦ by
         obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
         exact ⟨v, rfl⟩⟩).symm

lemma ringOrderEquiv_def {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) :
    ringOrderEquiv x hx =
      let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
      have hcard : (Finset.univ.image x).card = Fintype.card V := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
      ((Finset.univ.image x).orderIsoOfFin hcard).toEquiv.trans
        (Equiv.ofBijective
          (fun v ↦ ⟨x v, Finset.mem_image_of_mem x (Finset.mem_univ v)⟩)
          ⟨fun _ _ h ↦ hx (congr_arg Subtype.val h),
           fun ⟨_, hy⟩ ↦ by
             obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
             exact ⟨v, rfl⟩⟩).symm :=
  rfl

/-- Evaluating `x` at the `k`-th vertex of `ringOrderEquiv x hx` recovers the `k`-th smallest
coordinate in `Finset.univ.image x`. -/
theorem apply_ringOrderEquiv {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (k : Fin (Fintype.card V)) :
    let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
    have hcard : (Finset.univ.image x).card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    x (ringOrderEquiv x hx k) = ((Finset.univ.image x).orderIsoOfFin hcard k).1 := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  let eImg : V ≃ (Finset.univ.image x) := Equiv.ofBijective
    (fun v ↦ ⟨x v, Finset.mem_image_of_mem x (Finset.mem_univ v)⟩)
    ⟨fun _ _ h ↦ hx (congr_arg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by
       obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
       exact ⟨v, rfl⟩⟩
  exact congr_arg Subtype.val (eImg.apply_symm_apply _)

/-- The coordinate map `x` composed with `ringOrderEquiv x hx` is strictly monotone. -/
theorem strictMono_comp_ringOrderEquiv {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) :
    StrictMono (x ∘ ringOrderEquiv x hx) := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  intro i j hij
  simp only [Function.comp_apply, apply_ringOrderEquiv]
  exact ((Finset.univ.image x).orderIsoOfFin _).strictMono hij

/-- An equivalence `e : Fin (Fintype.card V) ≃ V` equals `ringOrderEquiv x hx` if and only if
`x ∘ e` is strictly monotone. -/
theorem ringOrderEquiv_eq_iff {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (e : Fin (Fintype.card V) ≃ V) :
    ringOrderEquiv x hx = e ↔ StrictMono (x ∘ e) := by
  refine ⟨fun h ↦ h ▸ strictMono_comp_ringOrderEquiv x hx, fun he ↦ ?_⟩
  have hrange : Set.range (x ∘ ringOrderEquiv x hx) = Set.range (x ∘ e) := by
    rw [(ringOrderEquiv x hx).surjective.range_comp x, e.surjective.range_comp x]
  have hcomp : x ∘ ringOrderEquiv x hx = x ∘ e :=
    (strictMono_comp_ringOrderEquiv x hx).eq_of_range_eq he hrange
  ext k
  exact hx (congr_fun hcomp k)

/-- The circular ring graph on `V` induced by an injective coordinate map `x : V → ℝ`, defined
as the pullback of `SimpleGraph.cycleGraph (Fintype.card V)` along `(ringOrderEquiv x hx).symm`. -/
noncomputable def ringSpaceGraph {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) : SimpleGraph V :=
  (SimpleGraph.cycleGraph (Fintype.card V)).comap (ringOrderEquiv x hx).symm

/-- Decidability of adjacency in `ringSpaceGraph x hx` inherited from `SimpleGraph.cycleGraph`. -/
noncomputable instance instDecidableRelRingSpaceGraphAdj
    {V : Type*} [Fintype V] (x : V → ℝ) (hx : Function.Injective x) :
    DecidableRel (ringSpaceGraph x hx).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph (Fintype.card V)).Adj
    ((ringOrderEquiv x hx).symm u) ((ringOrderEquiv x hx).symm v)))

lemma ringSpaceGraph_def {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) :
    ringSpaceGraph x hx =
      (SimpleGraph.cycleGraph (Fintype.card V)).comap (ringOrderEquiv x hx).symm :=
  rfl

@[simp, grind =]
lemma ringSpaceGraph_adj {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (u v : V) :
    (ringSpaceGraph x hx).Adj u v ↔
      (SimpleGraph.cycleGraph (Fintype.card V)).Adj
        ((ringOrderEquiv x hx).symm u) ((ringOrderEquiv x hx).symm v) :=
  Iff.rfl

private def cycleGraphCastIso {n m : ℕ} (h : n = m) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph m where
  __ := (Fin.castOrderIso h).toEquiv
  map_rel_iff' := by
    intro a b
    subst h
    rfl

/-- On a 2-vertex type, `ringSpaceGraph x hx` is the complete graph `⊤`. -/
theorem ringSpaceGraph_eq_top_of_card_eq_two {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (hcard : Fintype.card V = 2) :
    ringSpaceGraph x hx = ⊤ := by
  have h2 : ∀ a b : Fin 2,
      (SimpleGraph.cycleGraph 2).Adj a b ↔ (⊤ : SimpleGraph (Fin 2)).Adj a b := by
    intro a b
    rw [SimpleGraph.cycleGraph_two_eq_top]
  ext u v
  rw [ringSpaceGraph_adj, ← (cycleGraphCastIso hcard).map_rel_iff, h2,
    SimpleGraph.top_adj, SimpleGraph.top_adj]
  simp [(ringOrderEquiv x hx).symm.injective.eq_iff]

/-- Canonical graph isomorphism between `ringSpaceGraph x hx` and
`SimpleGraph.cycleGraph (Fintype.card V)`. -/
noncomputable def ringSpaceGraphCycleIso {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) :
    ringSpaceGraph x hx ≃g SimpleGraph.cycleGraph (Fintype.card V) :=
  SimpleGraph.Iso.comap (ringOrderEquiv x hx).symm (SimpleGraph.cycleGraph (Fintype.card V))

/-- For `3 ≤ Fintype.card V`, the single-space ring graph `ringSpaceGraph x hx` is connected. -/
theorem connected_ringSpaceGraph {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (hcard : 3 ≤ Fintype.card V) :
    (ringSpaceGraph x hx).Connected := by
  rw [(ringSpaceGraphCycleIso x hx).connected_iff]
  have hcast : SimpleGraph.cycleGraph (Fintype.card V) ≃g
      SimpleGraph.cycleGraph ((Fintype.card V - 1) + 1) :=
    cycleGraphCastIso (by omega)
  rw [hcast.connected_iff]
  exact SimpleGraph.connected_cycleGraph_add_one

/-- For `3 ≤ Fintype.card V`, the single-space ring graph `ringSpaceGraph x hx` is `2`-regular. -/
theorem isRegularOfDegree_ringSpaceGraph {V : Type*} [Fintype V]
    (x : V → ℝ) (hx : Function.Injective x) (hcard : 3 ≤ Fintype.card V) :
    (ringSpaceGraph x hx).IsRegularOfDegree 2 := by
  intro v
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr ((ringSpaceGraphCycleIso x hx).mapNeighborSet v),
    SimpleGraph.card_neighborSet_eq_degree]
  let e : SimpleGraph.cycleGraph (Fintype.card V) ≃g
      SimpleGraph.cycleGraph ((Fintype.card V - 3) + 3) :=
    cycleGraphCastIso (by omega)
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (e.mapNeighborSet _),
    SimpleGraph.card_neighborSet_eq_degree]
  exact SimpleGraph.cycleGraph_degree_three_le

/-! ### 2. Multi-Ring Overlay Graph -/

/-- The `L`-space virtual-ring overlay graph on `V`, defined as the supremum of the `L`
single-space ring graphs `ringSpaceGraph (fun v ↦ coords v i) (hcoords.2 i)`. -/
noncomputable def virtualRingOverlayGraph {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) : SimpleGraph V :=
  ⨆ i : Fin L, ringSpaceGraph (fun v ↦ coords v i) (hcoords.2 i)

/-- Decidability of adjacency in the `L`-space virtual-ring overlay graph. -/
noncomputable instance instDecidableRelVirtualRingOverlayGraphAdj
    {V : Type*} [Fintype V] {L : ℕ} {coords : V → Fin L → ℝ}
    (hcoords : IsValidVirtualCoords L coords) :
    DecidableRel (virtualRingOverlayGraph hcoords).Adj :=
  fun u v ↦ decidable_of_iff
    (∃ i : Fin L, (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u v)
    SimpleGraph.iSup_adj.symm

lemma virtualRingOverlayGraph_def {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) :
    virtualRingOverlayGraph hcoords =
      ⨆ i : Fin L, ringSpaceGraph (fun v ↦ coords v i) (hcoords.2 i) :=
  rfl

@[simp, grind =]
lemma virtualRingOverlayGraph_adj {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) (u v : V) :
    (virtualRingOverlayGraph hcoords).Adj u v ↔
      ∃ i : Fin L, (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u v :=
  SimpleGraph.iSup_adj

/-- For `1 ≤ L` and `3 ≤ Fintype.card V`, the multi-ring overlay graph is connected. -/
theorem connected_virtualRingOverlayGraph {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (hL : 1 ≤ L) (hcard : 3 ≤ Fintype.card V) :
    (virtualRingOverlayGraph hcoords).Connected := by
  let i₀ : Fin L := ⟨0, by omega⟩
  exact (connected_ringSpaceGraph (fun v ↦ coords v i₀) (hcoords.2 i₀) hcard).mono
    (le_iSup (fun i : Fin L ↦ ringSpaceGraph (fun v ↦ coords v i) (hcoords.2 i)) i₀)

private lemma neighborFinset_virtualRingOverlayGraph {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) (v : V) :
    (virtualRingOverlayGraph hcoords).neighborFinset v =
      Finset.univ.biUnion (fun i : Fin L ↦
        (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).neighborFinset v) := by
  ext w
  simp [SimpleGraph.mem_neighborFinset, virtualRingOverlayGraph_adj]

/-- For `3 ≤ Fintype.card V`, every vertex in the `L`-space overlay graph has degree at most
`2 * L`. -/
theorem degree_virtualRingOverlayGraph_le {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (hcard : 3 ≤ Fintype.card V) (v : V) :
    (virtualRingOverlayGraph hcoords).degree v ≤ 2 * L := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_virtualRingOverlayGraph]
  calc
    (Finset.univ.biUnion (fun i : Fin L ↦
        (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).neighborFinset v)).card
      ≤ ∑ i : Fin L,
          ((ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).neighborFinset v).card :=
        Finset.card_biUnion_le
    _ = ∑ _i : Fin L, 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact isRegularOfDegree_ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i) hcard v
    _ = 2 * L := by simp [Nat.mul_comm]

/-- Predicate asserting that no two distinct virtual ring spaces share an adjacent vertex pair. -/
def HasNoRingCollision {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) : Prop :=
  ∀ i j : Fin L, i ≠ j → ∀ u v : V,
    ¬ ((ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u v ∧
      (ringSpaceGraph (fun w ↦ coords w j) (hcoords.2 j)).Adj u v)

lemma hasNoRingCollision_def {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) :
    HasNoRingCollision hcoords =
      (∀ i j : Fin L, i ≠ j → ∀ u v : V,
        ¬ ((ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u v ∧
          (ringSpaceGraph (fun w ↦ coords w j) (hcoords.2 j)).Adj u v)) :=
  rfl

@[simp, grind =]
lemma hasNoRingCollision_iff {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) :
    HasNoRingCollision hcoords ↔
      ∀ i j : Fin L, i ≠ j → ∀ u v : V,
        ¬ ((ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u v ∧
          (ringSpaceGraph (fun w ↦ coords w j) (hcoords.2 j)).Adj u v) :=
  Iff.rfl

/-- When `3 ≤ Fintype.card V` and the `L` virtual spaces have no colliding edges, the overlay
graph is strictly `2 * L`-regular. -/
theorem isRegularOfDegree_virtualRingOverlay_of_no_collision
    {V : Type*} [Fintype V] {L : ℕ} {coords : V → Fin L → ℝ}
    (hcoords : IsValidVirtualCoords L coords) (hcard : 3 ≤ Fintype.card V)
    (hcoll : HasNoRingCollision hcoords) :
    (virtualRingOverlayGraph hcoords).IsRegularOfDegree (2 * L) := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_virtualRingOverlayGraph]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) (fun i : Fin L ↦
      (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).neighborFinset v) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact hcoll i j hij v w
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hwi,
        (SimpleGraph.mem_neighborFinset _ _ _).mp hwj⟩
  rw [Finset.card_biUnion hdisj]
  calc
    ∑ i : Fin L,
        ((ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).neighborFinset v).card
      = ∑ _i : Fin L, 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact isRegularOfDegree_ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i) hcard v
    _ = 2 * L := by simp [Nat.mul_comm]

/-! ### 3. Collision Repair and Exact 9-Node 2-Ring Topology -/

/-- Adding repair edges `R` to a connected graph `G` preserves connectedness. -/
theorem connected_sup_of_connected {V : Type*} {G R : SimpleGraph V}
    (hG : G.Connected) : (G ⊔ R).Connected :=
  hG.mono le_sup_left

/-- Adjoining an edge-disjoint graph `R` whose vertices have degree `1` on the deficit set `S`
and `0` outside `S` restores exact `d`-regularity. -/
theorem degree_sup_of_disjoint_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G R : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel R.Adj]
    {S : Finset V} {d : ℕ}
    (hdisj : Disjoint G R)
    (hG : ∀ v : V, if v ∈ S then G.degree v + 1 = d else G.degree v = d)
    (hR : ∀ v : V, R.degree v = if v ∈ S then 1 else 0) :
    (G ⊔ R).IsRegularOfDegree d := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_sup_of_disjoint (G₁ := G) (G₂ := R) v hdisj,
    Finset.card_disjUnion,
    SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree,
    hR v]
  have hGv := hG v
  by_cases hv : v ∈ S <;> simp [hv] at hGv ⊢ <;> omega

/-- 2-dimensional virtual coordinates of the 9-node 2-ring benchmark (`A..I` indexed `0..8`):
`A=(0.05, 0.17)`, `B=(0.13, 0.62)`, `C=(0.23, 0.91)`, `D=(0.36, 0.53)`, `E=(0.42, 0.42)`,
`F=(0.51, 0.58)`, `G=(0.63, 0.73)`, `H=(0.78, 0.26)`, `I=(0.91, 0.97)`. -/
def fig1Coords : Fin 9 → Fin 2 → ℝ :=
  ![![0.05, 0.17], ![0.13, 0.62], ![0.23, 0.91],
    ![0.36, 0.53], ![0.42, 0.42], ![0.51, 0.58],
    ![0.63, 0.73], ![0.78, 0.26], ![0.91, 0.97]]

private def fig1Space2Order : Equiv.Perm (Fin 9) where
  toFun := ![0, 7, 4, 3, 5, 1, 6, 2, 8]
  invFun := ![0, 5, 7, 3, 2, 4, 6, 1, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma strictMono_fig1Coords_zero :
    StrictMono (fun v : Fin 9 ↦ fig1Coords v 0) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [fig1Coords]

private lemma strictMono_fig1Coords_one_comp :
    StrictMono ((fun v : Fin 9 ↦ fig1Coords v 1) ∘ fig1Space2Order) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [fig1Coords, fig1Space2Order]

/-- The 9-node 2-ring coordinate assignment `fig1Coords` is valid. -/
theorem isValidVirtualCoords_fig1 : IsValidVirtualCoords 2 fig1Coords := by
  refine ⟨fun v i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases v <;> fin_cases i <;> norm_num [fig1Coords]
  · fin_cases i
    · exact strictMono_fig1Coords_zero.injective
    · intro u v huv
      exact fig1Space2Order.symm.injective
        (strictMono_fig1Coords_one_comp.injective (by simpa using huv))

private def fig1Space1Graph : SimpleGraph (Fin 9) :=
  SimpleGraph.cycleGraph 9

private def fig1Space2Graph : SimpleGraph (Fin 9) :=
  (SimpleGraph.cycleGraph 9).comap fig1Space2Order.symm

private def fig1OverlayGraph : SimpleGraph (Fin 9) :=
  fig1Space1Graph ⊔ fig1Space2Graph

private instance instDecidableRelFig1Space1GraphAdj : DecidableRel fig1Space1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 9).Adj u v))

private instance instDecidableRelFig1Space2GraphAdj : DecidableRel fig1Space2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((SimpleGraph.cycleGraph 9).Adj (fig1Space2Order.symm u) (fig1Space2Order.symm v)))

private instance instDecidableRelFig1OverlayGraphAdj : DecidableRel fig1OverlayGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1Space1Graph.Adj u v ∨ fig1Space2Graph.Adj u v))

private lemma ringOrderEquiv_fig1_zero :
    ringOrderEquiv (fun v ↦ fig1Coords v 0) (isValidVirtualCoords_fig1.2 0) =
      Equiv.refl (Fin 9) := by
  refine (ringOrderEquiv_eq_iff _ _ _).mpr fun i j hij ↦ ?_
  exact strictMono_fig1Coords_zero hij

private lemma ringOrderEquiv_fig1_one :
    ringOrderEquiv (fun v ↦ fig1Coords v 1) (isValidVirtualCoords_fig1.2 1) =
      fig1Space2Order :=
  (ringOrderEquiv_eq_iff _ _ _).mpr strictMono_fig1Coords_one_comp

private lemma ringSpaceGraph_fig1_zero_eq :
    ringSpaceGraph (fun v ↦ fig1Coords v 0) (isValidVirtualCoords_fig1.2 0) =
      fig1Space1Graph := by
  ext u v
  rw [ringSpaceGraph_adj, ringOrderEquiv_fig1_zero,
    ← (cycleGraphCastIso (Fintype.card_fin 9)).map_rel_iff]
  rfl

private lemma ringSpaceGraph_fig1_one_eq :
    ringSpaceGraph (fun v ↦ fig1Coords v 1) (isValidVirtualCoords_fig1.2 1) =
      fig1Space2Graph := by
  ext u v
  rw [ringSpaceGraph_adj, ringOrderEquiv_fig1_one,
    ← (cycleGraphCastIso (Fintype.card_fin 9)).map_rel_iff]
  rfl

private lemma virtualRingOverlayGraph_fig1_eq :
    virtualRingOverlayGraph isValidVirtualCoords_fig1 = fig1OverlayGraph := by
  ext u v
  simp only [virtualRingOverlayGraph_adj, Fin.exists_fin_two, Fin.isValue,
    ringSpaceGraph_fig1_zero_eq, ringSpaceGraph_fig1_one_eq, fig1OverlayGraph,
    SimpleGraph.sup_adj]

private lemma fig1_space_adj_and_iff (u v : Fin 9) :
    (fig1Space1Graph.Adj u v ∧ fig1Space2Graph.Adj u v) ↔
      s(u, v) = s(0, 8) ∨ s(u, v) = s(3, 4) := by
  revert u v
  decide

/-- The exact colliding vertex pairs shared by Space 1 and Space 2 in `fig1Coords` are
`{0, 8}` (`{A, I}`) and `{3, 4}` (`{D, E}`). -/
theorem fig1_colliding_adj_iff (u v : Fin 9) :
    ((ringSpaceGraph (fun w ↦ fig1Coords w 0) (isValidVirtualCoords_fig1.2 0)).Adj u v ∧
      (ringSpaceGraph (fun w ↦ fig1Coords w 1) (isValidVirtualCoords_fig1.2 1)).Adj u v) ↔
      s(u, v) = s(0, 8) ∨ s(u, v) = s(3, 4) := by
  rw [ringSpaceGraph_fig1_zero_eq, ringSpaceGraph_fig1_one_eq]
  exact fig1_space_adj_and_iff u v

/-- The intersection of the edge sets of Space 1 and Space 2 in `fig1Coords` is
`{s(0, 8), s(3, 4)}`. -/
theorem fig1_colliding_edgeSet :
    (ringSpaceGraph (fun v ↦ fig1Coords v 0) (isValidVirtualCoords_fig1.2 0)).edgeSet ∩
      (ringSpaceGraph (fun v ↦ fig1Coords v 1) (isValidVirtualCoords_fig1.2 1)).edgeSet =
      {s(0, 8), s(3, 4)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_inter_iff, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact fig1_colliding_adj_iff u v

/-- Negative benchmark: the 9-node 2-ring configuration `fig1Coords` does not satisfy
`HasNoRingCollision` because `{0, 8}` and `{3, 4}` collide. -/
theorem not_hasNoRingCollision_fig1 : ¬ HasNoRingCollision isValidVirtualCoords_fig1 := by
  intro hcoll
  exact hcoll 0 1 (by decide) 0 8 ((fig1_colliding_adj_iff 0 8).mpr (Or.inl rfl))

/-- The two repair cross-edges `s(0, 3)` (`{A, D}`) and `s(8, 4)` (`{I, E}`) resolving the two
colliding edges of the 9-node 2-ring overlay topology. -/
def fig1RepairGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet {s(0, 3), s(8, 4)}

/-- Decidability of adjacency in `fig1RepairGraph`. -/
instance instDecidableRelFig1RepairGraphAdj : DecidableRel fig1RepairGraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((s(u, v) = s(0, 3) ∨ s(u, v) = s(8, 4)) ∧ u ≠ v)
    (by simp [fig1RepairGraph, SimpleGraph.fromEdgeSet_adj])

/-- The repaired 9-node 2-ring overlay topology obtained by adjoining `fig1RepairGraph` to
`virtualRingOverlayGraph isValidVirtualCoords_fig1`. -/
noncomputable def fig1RepairedGraph : SimpleGraph (Fin 9) :=
  virtualRingOverlayGraph isValidVirtualCoords_fig1 ⊔ fig1RepairGraph

/-- Decidability of adjacency in `fig1RepairedGraph`. -/
noncomputable instance instDecidableRelFig1RepairedGraphAdj :
    DecidableRel fig1RepairedGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((virtualRingOverlayGraph isValidVirtualCoords_fig1).Adj u v ∨ fig1RepairGraph.Adj u v))

private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter (G.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

private lemma fig1OverlayGraph_disjoint_repair :
    Disjoint fig1OverlayGraph fig1RepairGraph := by
  rw [_root_.disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
  revert u v
  decide

private lemma fig1OverlayGraph_degree_eq (v : Fin 9) :
    if v ∈ ({0, 3, 4, 8} : Finset (Fin 9)) then
      fig1OverlayGraph.degree v + 1 = 4
    else
      fig1OverlayGraph.degree v = 4 := by
  simp_rw [degree_eq_card_filter]
  revert v
  decide

private lemma fig1RepairGraph_degree_eq (v : Fin 9) :
    fig1RepairGraph.degree v = if v ∈ ({0, 3, 4, 8} : Finset (Fin 9)) then 1 else 0 := by
  simp_rw [degree_eq_card_filter]
  revert v
  decide

private lemma degree_congr_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (v : V)
    [inst₁ : Fintype (G₁.neighborSet v)] [inst₂ : Fintype (G₂.neighborSet v)]
    (h : G₁ = G₂) : G₁.degree v = G₂.degree v := by
  subst h
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- The repaired 9-node 2-ring topology `fig1RepairedGraph` is connected and `4`-regular. -/
theorem fig1RepairedGraph_connected_and_regular :
    fig1RepairedGraph.Connected ∧ fig1RepairedGraph.IsRegularOfDegree 4 := by
  refine ⟨connected_sup_of_connected
      (connected_virtualRingOverlayGraph isValidVirtualCoords_fig1 (by omega) (by simp)), ?_⟩
  have hdisj : Disjoint (virtualRingOverlayGraph isValidVirtualCoords_fig1) fig1RepairGraph := by
    rw [virtualRingOverlayGraph_fig1_eq]
    exact fig1OverlayGraph_disjoint_repair
  have hG : ∀ v : Fin 9,
      if v ∈ ({0, 3, 4, 8} : Finset (Fin 9)) then
        (virtualRingOverlayGraph isValidVirtualCoords_fig1).degree v + 1 = 4
      else
        (virtualRingOverlayGraph isValidVirtualCoords_fig1).degree v = 4 := by
    intro v
    rw [degree_congr_graph v virtualRingOverlayGraph_fig1_eq]
    exact fig1OverlayGraph_degree_eq v
  intro v
  have hdeg := degree_sup_of_disjoint_matching hdisj hG fig1RepairGraph_degree_eq v
  rw [← hdeg]
  exact degree_congr_graph v rfl

/-! ### 4. Two-Hop Single-Node Failure Recovery -/

/-- The predecessor neighbor of `x` on the virtual ring of space `i` when `3 ≤ Fintype.card V`. -/
noncomputable def ringPredNeighbor {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 3 ≤ Fintype.card V) (i : Fin L) : {v : V // v ≠ x} :=
  let _ : NeZero (Fintype.card V) := ⟨by omega⟩
  let e := ringOrderEquiv (fun w ↦ coords w i) (hcoords.2 i)
  ⟨e (e.symm x - 1), fun h ↦ by
    have h1 : e.symm x - 1 = e.symm x := e.injective (h.trans (e.apply_symm_apply x).symm)
    have h2 : (1 : Fin (Fintype.card V)) = 0 := sub_eq_self.mp h1
    have h3 := congr_arg Fin.val h2
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V)] at h3
    omega⟩

/-- The successor neighbor of `x` on the virtual ring of space `i` when `3 ≤ Fintype.card V`. -/
noncomputable def ringSuccNeighbor {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 3 ≤ Fintype.card V) (i : Fin L) : {v : V // v ≠ x} :=
  let _ : NeZero (Fintype.card V) := ⟨by omega⟩
  let e := ringOrderEquiv (fun w ↦ coords w i) (hcoords.2 i)
  ⟨e (e.symm x + 1), fun h ↦ by
    have h1 : e.symm x + 1 = e.symm x := e.injective (h.trans (e.apply_symm_apply x).symm)
    have h2 : (1 : Fin (Fintype.card V)) = 0 := add_eq_left.mp h1
    have h3 := congr_arg Fin.val h2
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V)] at h3
    omega⟩

private lemma ringPredNeighbor_ne_ringSuccNeighbor {V : Type*} [Fintype V]
    {L : ℕ} {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 3 ≤ Fintype.card V) (i : Fin L) :
    ringPredNeighbor hcoords x hcard i ≠ ringSuccNeighbor hcoords x hcard i := by
  intro h
  let _ : NeZero (Fintype.card V) := ⟨by omega⟩
  let e := ringOrderEquiv (fun w ↦ coords w i) (hcoords.2 i)
  have h1 : e.symm x - 1 = e.symm x + 1 := e.injective (congr_arg Subtype.val h)
  have h2 : e.symm x + (1 + 1) = e.symm x := by
    calc
      e.symm x + (1 + 1) = (e.symm x + 1) + 1 := (add_assoc _ _ _).symm
      _ = (e.symm x - 1) + 1 := by rw [← h1]
      _ = e.symm x := sub_add_cancel _ _
  have h3 : (1 + 1 : Fin (Fintype.card V)) = 0 := add_eq_left.mp h2
  have h4 := congr_arg Fin.val h3
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
    Nat.mod_eq_of_lt (by omega : 2 < Fintype.card V)] at h4
  omega

private lemma adj_ringPred_iff {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 3 ≤ Fintype.card V) (i : Fin L) (u : {v : V // v ≠ x}) :
    (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x u.1 ↔
      u = ringPredNeighbor hcoords x hcard i ∨ u = ringSuccNeighbor hcoords x hcard i := by
  let _ : NeZero (Fintype.card V) := ⟨by omega⟩
  let e := ringOrderEquiv (fun w ↦ coords w i) (hcoords.2 i)
  have hN : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  let castN : Fin (Fintype.card V) ≃ Fin ((Fintype.card V - 2) + 2) := (Fin.castOrderIso hN).toEquiv
  rw [ringSpaceGraph_adj, ← (cycleGraphCastIso hN).map_rel_iff]
  change (SimpleGraph.cycleGraph ((Fintype.card V - 2) + 2)).Adj
      (castN (e.symm x)) (castN (e.symm u.1)) ↔ _
  have hnei : (SimpleGraph.cycleGraph ((Fintype.card V - 2) + 2)).Adj
      (castN (e.symm x)) (castN (e.symm u.1)) ↔
      castN (e.symm u.1) = castN (e.symm x) - 1 ∨
        castN (e.symm u.1) = castN (e.symm x) + 1 := by
    simpa [SimpleGraph.mem_neighborSet] using
      Set.ext_iff.mp (SimpleGraph.cycleGraph_neighborSet (v := castN (e.symm x)))
        (castN (e.symm u.1))
  rw [hnei]
  have hcast_val : ∀ k : Fin (Fintype.card V), (castN k).val = k.val := fun _ ↦ rfl
  have hpred : u = ringPredNeighbor hcoords x hcard i ↔
      castN (e.symm u.1) = castN (e.symm x) - 1 := by
    rw [Subtype.ext_iff]
    change u.1 = e (e.symm x - 1) ↔ _
    rw [eq_comm, ← e.eq_symm_apply, eq_comm]
    simp only [Fin.ext_iff, Fin.val_sub, Fin.val_one', hcast_val, ← hN]
  have hsucc : u = ringSuccNeighbor hcoords x hcard i ↔
      castN (e.symm u.1) = castN (e.symm x) + 1 := by
    rw [Subtype.ext_iff]
    change u.1 = e (e.symm x + 1) ↔ _
    rw [eq_comm, ← e.eq_symm_apply, eq_comm]
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one', hcast_val, ← hN]
  rw [hpred, hsucc]

/-- The two-hop failure-recovery graph on `{v : V // v ≠ x}` after node `x` fails: it retains all
surviving edges of `virtualRingOverlayGraph hcoords` on `V \ {x}` and directly connects the two
neighbors of `x` in each virtual space `i : Fin L`. -/
noncomputable def twoHopRecoverGraph {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) (x : V) :
    SimpleGraph {v : V // v ≠ x} :=
  (virtualRingOverlayGraph hcoords).induce {v : V | v ≠ x} ⊔
    ⨆ i : Fin L, SimpleGraph.fromRel (fun u v : {v : V // v ≠ x} ↦
      (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x u.1 ∧
      (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x v.1)

/-- Decidability of adjacency in the two-hop single-node failure recovery graph. -/
noncomputable instance instDecidableRelTwoHopRecoverGraphAdj
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ} {coords : V → Fin L → ℝ}
    (hcoords : IsValidVirtualCoords L coords) (x : V) :
    DecidableRel (twoHopRecoverGraph hcoords x).Adj :=
  fun u v ↦ decidable_of_iff
    (((virtualRingOverlayGraph hcoords).induce {w : V | w ≠ x}).Adj u v ∨
      ∃ i : Fin L, (SimpleGraph.fromRel (fun a b : {w : V // w ≠ x} ↦
        (ringSpaceGraph (fun z ↦ coords z i) (hcoords.2 i)).Adj x a.1 ∧
        (ringSpaceGraph (fun z ↦ coords z i) (hcoords.2 i)).Adj x b.1)).Adj u v)
    (by simp [twoHopRecoverGraph])

lemma twoHopRecoverGraph_def {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) (x : V) :
    twoHopRecoverGraph hcoords x =
      (virtualRingOverlayGraph hcoords).induce {v : V | v ≠ x} ⊔
        ⨆ i : Fin L, SimpleGraph.fromRel (fun u v : {v : V // v ≠ x} ↦
          (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x u.1 ∧
          (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x v.1) :=
  rfl

@[simp, grind =]
lemma twoHopRecoverGraph_adj {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords) (x : V)
    (u v : {v : V // v ≠ x}) :
    (twoHopRecoverGraph hcoords x).Adj u v ↔
      ∃ i : Fin L,
        (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj u.1 v.1 ∨
          (u ≠ v ∧ (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x u.1 ∧
            (ringSpaceGraph (fun w ↦ coords w i) (hcoords.2 i)).Adj x v.1) := by
  simp only [twoHopRecoverGraph, SimpleGraph.sup_adj, SimpleGraph.induce_adj,
    virtualRingOverlayGraph_adj, SimpleGraph.iSup_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr ⟨hne, h1, h2⟩⟩
    · exact ⟨i, Or.inr ⟨hne, h2, h1⟩⟩
  · rintro ⟨i, h | ⟨hne, h1, h2⟩⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, hne, Or.inl ⟨h1, h2⟩⟩

/-- When `3 ≤ Fintype.card V`, the recovery edges added in space `i` are precisely the single
edge `s(ringPredNeighbor hcoords x hcard i, ringSuccNeighbor hcoords x hcard i)` between the
two distinct neighbors of `x` in space `i`. -/
theorem twoHopRecoverGraph_eq_sup_fromEdgeSet
    {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 3 ≤ Fintype.card V) :
    twoHopRecoverGraph hcoords x =
      (virtualRingOverlayGraph hcoords).induce {v : V | v ≠ x} ⊔
        ⨆ i : Fin L, SimpleGraph.fromEdgeSet
          {s(ringPredNeighbor hcoords x hcard i, ringSuccNeighbor hcoords x hcard i)} := by
  ext u v
  simp only [twoHopRecoverGraph, SimpleGraph.sup_adj, SimpleGraph.induce_adj,
    SimpleGraph.iSup_adj, SimpleGraph.fromRel_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  refine or_congr_right (exists_congr fun i ↦ ?_)
  rw [adj_ringPred_iff hcoords x hcard i u, adj_ringPred_iff hcoords x hcard i v]
  have hne_ps := ringPredNeighbor_ne_ringSuccNeighbor hcoords x hcard i
  grind

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  grind [SimpleGraph.cycleGraph_adj', Fin.coe_int_sub_eq_ite]

private lemma cycleGraph_succAbove_twoHop_iff {m : ℕ} (k₀ : Fin (m + 4)) (a b : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 4)).Adj (k₀.succAbove a) (k₀.succAbove b) ∨
      (a ≠ b ∧ (SimpleGraph.cycleGraph (m + 4)).Adj k₀ (k₀.succAbove a) ∧
        (SimpleGraph.cycleGraph (m + 4)).Adj k₀ (k₀.succAbove b)) ↔
      (SimpleGraph.cycleGraph (m + 3)).Adj a b := by
  rw [cycleGraph_adj_val_iff (by omega), cycleGraph_adj_val_iff (by omega),
    cycleGraph_adj_val_iff (by omega), cycleGraph_adj_val_iff (by omega)]
  have hab : a ≠ b ↔ a.val ≠ b.val := Fin.ne_iff_vne a b
  have halt := a.isLt
  have hblt := b.isLt
  have hklt := k₀.isLt
  have hm4 : m + 4 - 1 = m + 3 := rfl
  have hm3 : m + 3 - 1 = m + 2 := rfl
  rw [hab, hm4, hm3]
  by_cases h1 : a.castSucc < k₀ <;> by_cases h2 : b.castSucc < k₀
  · rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.val_castSucc, Fin.val_castSucc]
    have h1' : a.val < k₀.val := h1
    have h2' : b.val < k₀.val := h2
    omega
  · rw [Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h2),
      Fin.val_castSucc, Fin.val_succ]
    have h1' : a.val < k₀.val := h1
    have h2' : k₀.val ≤ b.val := Fin.not_lt.mp h2
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h1),
      Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.val_succ, Fin.val_castSucc]
    have h1' : k₀.val ≤ a.val := Fin.not_lt.mp h1
    have h2' : b.val < k₀.val := h2
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h1),
      Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h2),
      Fin.val_succ, Fin.val_succ]
    have h1' : k₀.val ≤ a.val := Fin.not_lt.mp h1
    have h2' : k₀.val ≤ b.val := Fin.not_lt.mp h2
    omega

private lemma ringSpaceGraph_twoHop_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℝ) (hf : Function.Injective f) (x : V) (hcard : 4 ≤ Fintype.card V)
    (u v : {v : V // v ≠ x}) :
    (ringSpaceGraph f hf).Adj u.1 v.1 ∨
      (u ≠ v ∧ (ringSpaceGraph f hf).Adj x u.1 ∧ (ringSpaceGraph f hf).Adj x v.1) ↔
      (ringSpaceGraph (fun w : {v : V // v ≠ x} ↦ f w.1)
        (fun _ _ h ↦ Subtype.ext (hf h))).Adj u v := by
  have hcardV' : Fintype.card {v : V // v ≠ x} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v = x), Fintype.card_subtype_eq x]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card {v : V // v ≠ x} = m + 3 :=
    ⟨Fintype.card {v : V // v ≠ x} - 3, by omega⟩
  have hcardV : Fintype.card V = m + 4 := by omega
  let e := ringOrderEquiv f hf
  let e' := ringOrderEquiv (fun w : {v : V // v ≠ x} ↦ f w.1)
    (fun _ _ h ↦ Subtype.ext (hf h))
  let castN : Fin (m + 4) ≃o Fin (Fintype.card V) := Fin.castOrderIso hcardV.symm
  let castM : Fin (m + 3) ≃o Fin (Fintype.card {v : V // v ≠ x}) := Fin.castOrderIso hm.symm
  let k₀ : Fin (m + 4) := castN.symm (e.symm x)
  let gFun : Fin (m + 3) → {v : V // v ≠ x} := fun j ↦
    ⟨e (castN (k₀.succAbove j)), fun h ↦ by
      have h1 : k₀.succAbove j = k₀ :=
        castN.injective (e.injective (h.trans (e.apply_symm_apply x).symm))
      exact Fin.succAbove_ne k₀ j h1⟩
  have hgInj : Function.Injective gFun := by
    intro j₁ j₂ h
    exact Fin.succAbove_right_injective
      (castN.injective (e.injective (congr_arg Subtype.val h)))
  have hgBij : Function.Bijective gFun :=
    (Fintype.bijective_iff_injective_and_card gFun).mpr
      ⟨hgInj, by rw [Fintype.card_fin, hm]⟩
  let g : Fin (Fintype.card {v : V // v ≠ x}) ≃ {v : V // v ≠ x} :=
    castM.symm.toEquiv.trans (Equiv.ofBijective gFun hgBij)
  have he' : e' = g := by
    refine (ringOrderEquiv_eq_iff _ _ g).mpr fun p q hpq ↦ ?_
    simp only [Function.comp_apply, g, Equiv.trans_apply, Equiv.ofBijective_apply, gFun]
    apply strictMono_comp_ringOrderEquiv f hf
    exact castN.strictMono ((Fin.strictMono_succAbove k₀) (castM.symm.strictMono hpq))
  let a : Fin (m + 3) := castM.symm (e'.symm u)
  let b : Fin (m + 3) := castM.symm (e'.symm v)
  have hu_eq : u = gFun a := by
    have h1 : u = g (g.symm u) := (g.apply_symm_apply u).symm
    have h2 : g.symm u = e'.symm u := by rw [he']
    rw [h1, h2]
    rfl
  have hv_eq : v = gFun b := by
    have h1 : v = g (g.symm v) := (g.apply_symm_apply v).symm
    have h2 : g.symm v = e'.symm v := by rw [he']
    rw [h1, h2]
    rfl
  have heu : e.symm u.1 = castN (k₀.succAbove a) := by
    rw [hu_eq]
    simp [gFun]
  have hev : e.symm v.1 = castN (k₀.succAbove b) := by
    rw [hv_eq]
    simp [gFun]
  have hex : e.symm x = castN k₀ := by simp [k₀]
  have hab_ne : u ≠ v ↔ a ≠ b := by
    rw [hu_eq, hv_eq]
    exact hgInj.ne_iff
  have hadj_castN : ∀ p q : Fin (m + 4),
      (SimpleGraph.cycleGraph (Fintype.card V)).Adj (castN p) (castN q) ↔
        (SimpleGraph.cycleGraph (m + 4)).Adj p q := by
    intro p q
    exact (cycleGraphCastIso hcardV.symm).map_rel_iff
  have hadj_castM : (SimpleGraph.cycleGraph (Fintype.card {v : V // v ≠ x})).Adj
      (e'.symm u) (e'.symm v) ↔
      (SimpleGraph.cycleGraph (m + 3)).Adj a b := by
    have h1 : e'.symm u = castM a := by simp [a]
    have h2 : e'.symm v = castM b := by simp [b]
    rw [h1, h2]
    exact (cycleGraphCastIso hm.symm).map_rel_iff
  simp only [ringSpaceGraph_adj]
  change (SimpleGraph.cycleGraph (Fintype.card V)).Adj (e.symm u.1) (e.symm v.1) ∨
      (u ≠ v ∧ (SimpleGraph.cycleGraph (Fintype.card V)).Adj (e.symm x) (e.symm u.1) ∧
        (SimpleGraph.cycleGraph (Fintype.card V)).Adj (e.symm x) (e.symm v.1)) ↔
    (SimpleGraph.cycleGraph (Fintype.card {v : V // v ≠ x})).Adj (e'.symm u) (e'.symm v)
  rw [heu, hev, hex, hadj_castN, hadj_castN, hadj_castN, hab_ne, hadj_castM]
  exact cycleGraph_succAbove_twoHop_iff k₀ a b

/-- The two-hop single-node failure recovery graph `twoHopRecoverGraph hcoords x` reconstructs
the exact virtual-ring overlay graph `virtualRingOverlayGraph (hcoords.restrict x)` on the
surviving `N - 1` nodes. -/
theorem twoHopRecoverGraph_eq_virtualRingOverlayGraph
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 4 ≤ Fintype.card V) :
    twoHopRecoverGraph hcoords x = virtualRingOverlayGraph (hcoords.restrict x) := by
  ext u v
  rw [twoHopRecoverGraph_adj, virtualRingOverlayGraph_adj]
  exact exists_congr fun i ↦
    ringSpaceGraph_twoHop_adj_iff (fun w ↦ coords w i) (hcoords.2 i) x hcard u v

/-- For `1 ≤ L` and `4 ≤ Fintype.card V`, the two-hop recovery graph after any single-node
failure remains connected. -/
theorem connected_twoHopRecoverGraph
    {V : Type*} [Fintype V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hL : 1 ≤ L) (hcard : 4 ≤ Fintype.card V) :
    (twoHopRecoverGraph hcoords x).Connected := by
  classical
  rw [twoHopRecoverGraph_eq_virtualRingOverlayGraph hcoords x hcard]
  have hcard' : 3 ≤ Fintype.card {v : V // v ≠ x} := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v = x), Fintype.card_subtype_eq x]
    omega
  exact connected_virtualRingOverlayGraph (hcoords.restrict x) hL hcard'

/-- For `4 ≤ Fintype.card V`, every surviving node in `twoHopRecoverGraph hcoords x` has degree
at most `2 * L`. -/
theorem degree_twoHopRecoverGraph_le
    {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    {coords : V → Fin L → ℝ} (hcoords : IsValidVirtualCoords L coords)
    (x : V) (hcard : 4 ≤ Fintype.card V) (v : {v : V // v ≠ x}) :
    (twoHopRecoverGraph hcoords x).degree v ≤ 2 * L := by
  rw [degree_congr_graph v (twoHopRecoverGraph_eq_virtualRingOverlayGraph hcoords x hcard)]
  have hcard' : 3 ≤ Fintype.card {v : V // v ≠ x} := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v = x), Fintype.card_subtype_eq x]
    omega
  exact degree_virtualRingOverlayGraph_le (hcoords.restrict x) hcard' v

end Papers.arxiv_2112_15486

