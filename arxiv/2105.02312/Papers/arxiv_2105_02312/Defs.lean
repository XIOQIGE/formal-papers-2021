module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. M. Mynhardt, L. Neilson, "Lower Bound
   and Exact Values for the Boundary Independence Broadcast Number of a Tree", arXiv:2105.02312,
   https://arxiv.org/abs/2105.02312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Broadcast Independence and Tree Decomposition Definitions

Core definitions and foundational APIs for boundary-independent broadcasts and branch-subtree
decompositions of trees in C. M. Mynhardt and L. Neilson, *Lower Bound and Exact Values for the
Boundary Independence Broadcast Number of a Tree* (`arXiv:2105.02312v1`).

## Main declarations

- **Broadcasts and domination**: `compEccent`, `IsBroadcast`, `broadcastWeight`, `posSet`,
  `oneSet`, `gtOneSet`, `posFinset`, `Hears`, `Overdominates`, `unheardSet`,
  `IsDominatingBroadcast`, `IsMinimalDominatingBroadcast`, `upperBroadcastNum`,
  `IsHearingIndep`, `hearingIndepBroadcastNum`.
- **Boundary independence**: `fNeighborhood`, `fBoundary`, `fPrivateNeighborhood`,
  `fPrivateBoundary`, `CoversEdge`, `uncoveredEdges`, `IsBnIndep`, `IsMaximalBnIndep`,
  `bnIndepBroadcastNum`, `IsAlphaBnBroadcast`, together with the chain
  `G.indepNum ≤ bnIndepBroadcastNum G ≤ hearingIndepBroadcastNum G` and the characterization of
  boundary independence via non-boundary overlap.
- **Tree branch structure**: `branchNum`, `degTwoSet`, `degTwoFinset`, `IsEndpath`,
  `branchLeaves`, `branchLeavesFinset`, `branchLeafRep`, `branchRep`, `branchEqSet`,
  `branchGeSet`, `smallLeafBranchSet`, `rhoNum`, `extDegTwoSet`, `intDegTwoSet`,
  `interiorVerts`, `interiorGraph`, `branchSubtreeVerts`, `branchSubtree`, `branchSubtreeFinset`,
  `maxLeafVal`, `sumLeafVal`, `lossVal`, unique branch-vertex assignment for leaves, starlikeness
  of branch subtrees, and the vertex-partition identity.

## Source correspondence

Corresponds to the definitions and structural preliminaries in `arXiv:2105.02312v1`, Sections 1
(Introduction, Definitions 1.1–1.2) and 2 (main bounds and notation).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2105_02312

open SimpleGraph

/-! ### 1. Broadcasts, Domination, and Boundary Independence -/

section BroadcastDefs

variable {V : Type*}

/-- Component-restricted vertex eccentricity: the supremum of `G.edist v w` over all vertices `w`
reachable from `v`. Equal to `G.eccent v` when `G` is connected, and always finite on a finite
graph even when `G` is disconnected. -/
noncomputable def compEccent (G : SimpleGraph V) (v : V) : ℕ∞ :=
  ⨆ w : {u : V // G.Reachable v u}, G.edist v w.1
lemma compEccent_def (G : SimpleGraph V) (v : V) :
    compEccent G v = ⨆ w : {u : V // G.Reachable v u}, G.edist v w.1 := rfl
/-- For any vertex `w` reachable from `v`, `G.edist v w ≤ compEccent G v`. -/
lemma edist_le_compEccent_of_reachable {G : SimpleGraph V} {v w : V} (hvw : G.Reachable v w) :
    G.edist v w ≤ compEccent G v :=
  le_iSup (fun x : {u : V // G.Reachable v u} ↦ G.edist v x.1) ⟨w, hvw⟩
/-- When `G` is connected, `compEccent G v` coincides with `G.eccent v`. -/
@[simp] theorem compEccent_eq_eccent_of_connected {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    compEccent G v = G.eccent v :=
  le_antisymm (by rw [compEccent_def, iSup_le_iff]; exact fun _ ↦ G.edist_le_eccent)
    (by rw [G.eccent_def, iSup_le_iff]; exact fun u ↦ edist_le_compEccent_of_reachable (hG v u))
/-- On a finite vertex type, `compEccent G v ≤ Nat.card V - 1`. -/
theorem compEccent_le_natCard_sub_one_of_finite [Finite V] (G : SimpleGraph V) (v : V) :
    compEccent G v ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  have hfin : Fintype V := Fintype.ofFinite V
  rw [compEccent_def, iSup_le_iff]; rintro ⟨w, hvw⟩
  obtain ⟨p, hp, _⟩ := hvw.exists_path_of_dist
  have hlt : p.length < Fintype.card V := hp.length_lt
  have hle : p.length ≤ Nat.card V - 1 := by rw [Nat.card_eq_fintype_card]; omega
  exact (Walk.edist_le p).trans (Nat.cast_le.mpr hle)
/-- On a finite vertex type, `compEccent G v` is strictly less than `⊤`. -/
theorem compEccent_lt_top_of_finite [Finite V] (G : SimpleGraph V) (v : V) :
    compEccent G v < ⊤ :=
  lt_of_le_of_lt (compEccent_le_natCard_sub_one_of_finite G v) (ENat.natCast_lt_top _)
/-- On a finite vertex type, `compEccent G v ≠ ⊤`. -/
theorem compEccent_ne_top_of_finite [Finite V] (G : SimpleGraph V) (v : V) :
    compEccent G v ≠ ⊤ := (compEccent_lt_top_of_finite G v).ne
/-- On a nontrivial connected graph, `1 ≤ compEccent G v` for every vertex `v`. -/
theorem one_le_compEccent_of_connected [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : 1 ≤ compEccent G v := by
  rw [compEccent_eq_eccent_of_connected hG v]
  exact Order.one_le_iff_ne_zero.mpr (G.eccent_ne_zero v)

/-- A function `f : V → ℕ` is a **broadcast** on `G` if `f v ≤ compEccent G v` for all `v : V`.
On connected graphs this is `f v ≤ G.eccent v`; on disconnected graphs it decomposes over
connected components. -/
def IsBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ v : V, (f v : ℕ∞) ≤ compEccent G v
lemma isBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    IsBroadcast G f = (∀ v : V, (f v : ℕ∞) ≤ compEccent G v) := rfl
@[simp, grind =] lemma isBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsBroadcast G f ↔ ∀ v : V, (f v : ℕ∞) ≤ compEccent G v := Iff.rfl
/-- On a connected graph, `IsBroadcast G f` iff `(f v : ℕ∞) ≤ G.eccent v` for all `v`. -/
theorem isBroadcast_iff_of_connected {G : SimpleGraph V} (hG : G.Connected) {f : V → ℕ} :
    IsBroadcast G f ↔ ∀ v : V, (f v : ℕ∞) ≤ G.eccent v := by
  simp [isBroadcast_iff, compEccent_eq_eccent_of_connected hG]
/-- The zero function is always a broadcast. -/
lemma isBroadcast_zero (G : SimpleGraph V) : IsBroadcast G 0 := fun _ ↦ bot_le
/-- Pointwise smaller functions preserve `IsBroadcast`. -/
lemma IsBroadcast.le_of_le {G : SimpleGraph V} {f g : V → ℕ} (hf : IsBroadcast G f)
    (hgf : g ≤ f) : IsBroadcast G g := fun v ↦ le_trans (Nat.cast_le.mpr (hgf v)) (hf v)
/-- On a finite graph, any broadcast satisfies `f v ≤ Nat.card V - 1` for every vertex `v`. -/
theorem IsBroadcast.le_card_sub_one_of_finite [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsBroadcast G f) (v : V) : f v ≤ Nat.card V - 1 :=
  Nat.cast_le.mp ((hf v).trans (compEccent_le_natCard_sub_one_of_finite G v))
/-- On a finite connected graph, any broadcast satisfies `f v ≤ G.diam` for every vertex `v`. -/
theorem IsBroadcast.le_diam_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} (hf : IsBroadcast G f) (v : V) : f v ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  have hle : (f v : ℕ∞) ≤ G.ediam :=
    ((isBroadcast_iff_of_connected hG).mp hf v).trans G.eccent_le_ediam
  rw [← G.natCast_diam_eq_ediam_iff.mpr (G.connected_iff_ediam_ne_top.mp hG)] at hle
  exact Nat.cast_le.mp hle
/-- On a nontrivial connected graph, any function bounded by `1` is a broadcast. -/
theorem isBroadcast_of_le_one_of_connected [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {f : V → ℕ} (hf : ∀ v, f v ≤ 1) : IsBroadcast G f := fun v ↦
  (Nat.cast_le.mpr (hf v)).trans (by simpa using one_le_compEccent_of_connected hG v)

/-- The **weight** `σ(f) = ∑ v, f v` of a broadcast `f` on a finite vertex type. -/
def broadcastWeight [Fintype V] (f : V → ℕ) : ℕ := ∑ v : V, f v
lemma broadcastWeight_def [Fintype V] (f : V → ℕ) : broadcastWeight f = ∑ v : V, f v := rfl
@[simp] lemma broadcastWeight_zero [Fintype V] : broadcastWeight (0 : V → ℕ) = 0 := by
  simp [broadcastWeight_def]
/-- Weight is monotone in `f`. -/
lemma broadcastWeight_mono [Fintype V] {f g : V → ℕ} (hfg : f ≤ g) :
    broadcastWeight f ≤ broadcastWeight g := Finset.sum_le_sum fun v _ ↦ hfg v
/-- Weight strictly increases under strict pointwise increase (`g < f`). -/
theorem broadcastWeight_lt_of_lt [Fintype V] {f g : V → ℕ} (hgf : g < f) :
    broadcastWeight g < broadcastWeight f :=
  let ⟨hle, v₀, hv₀⟩ := Pi.lt_def.mp hgf
  Finset.sum_lt_sum (fun v _ ↦ hle v) ⟨v₀, Finset.mem_univ v₀, hv₀⟩
/-- Updating a vertex to a `ℕ` value adjusts `broadcastWeight` predictably when replacing `f v`. -/
theorem broadcastWeight_update_add [Fintype V] [DecidableEq V] (f : V → ℕ) (v : V) (c : ℕ) :
    broadcastWeight (Function.update f v c) + f v = broadcastWeight f + c := by
  simp only [broadcastWeight_def]
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f v c) (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have hcong : ∑ x ∈ Finset.univ.erase v, Function.update f v c x =
      ∑ x ∈ Finset.univ.erase v, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 c f
  rw [Function.update_self, hcong] at h1; omega
/-- Updating a single vertex `v` in `f` from `f v` to `f v - 1` decreases weight by `1` when
`0 < f v`. -/
theorem broadcastWeight_update_sub_one [Fintype V] [DecidableEq V] {f : V → ℕ} {v : V}
    (hv : 0 < f v) : broadcastWeight (Function.update f v (f v - 1)) + 1 = broadcastWeight f := by
  have h := broadcastWeight_update_add f v (f v - 1); omega

/-- The set `V_f^+` of **broadcasting vertices** (vertices with `0 < f v`). -/
def posSet (f : V → ℕ) : Set V := {v | 0 < f v}
lemma posSet_def (f : V → ℕ) : posSet f = {v | 0 < f v} := rfl
@[simp, grind =] lemma mem_posSet_iff {f : V → ℕ} {v : V} : v ∈ posSet f ↔ 0 < f v := Iff.rfl
/-- The set of vertices broadcasting with strength `1` (`f v = 1`). -/
def oneSet (f : V → ℕ) : Set V := {v | f v = 1}
lemma oneSet_def (f : V → ℕ) : oneSet f = {v | f v = 1} := rfl
@[simp, grind =] lemma mem_oneSet_iff {f : V → ℕ} {v : V} : v ∈ oneSet f ↔ f v = 1 := Iff.rfl
/-- The set `V_f^+ \ V_f^1` of vertices broadcasting with strength strictly greater than `1`. -/
def gtOneSet (f : V → ℕ) : Set V := posSet f \ oneSet f
lemma gtOneSet_def (f : V → ℕ) : gtOneSet f = posSet f \ oneSet f := rfl
@[simp, grind =] lemma mem_gtOneSet_iff {f : V → ℕ} {v : V} : v ∈ gtOneSet f ↔ 1 < f v := by
  simp only [gtOneSet_def, Set.mem_sdiff, mem_posSet_iff, mem_oneSet_iff]; omega
lemma posSet_eq_oneSet_union_gtOneSet (f : V → ℕ) : posSet f = oneSet f ∪ gtOneSet f := by
  ext v; simp only [mem_posSet_iff, Set.mem_union, mem_oneSet_iff, mem_gtOneSet_iff]; omega
lemma disjoint_oneSet_gtOneSet (f : V → ℕ) : Disjoint (oneSet f) (gtOneSet f) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_oneSet_iff] at h1; rw [mem_gtOneSet_iff] at h2; omega
/-- On a finite vertex type, the `Finset` of broadcasting vertices `V_f^+`. -/
noncomputable def posFinset [Fintype V] (f : V → ℕ) : Finset V := by
  classical exact (posSet f).toFinset
lemma posFinset_def [Fintype V] (f : V → ℕ) :
    posFinset f = by classical exact (posSet f).toFinset := rfl
@[simp] lemma coe_posFinset [Fintype V] (f : V → ℕ) : (posFinset f : Set V) = posSet f := by
  classical simp [posFinset_def]
@[simp, grind =] lemma mem_posFinset [Fintype V] {f : V → ℕ} {v : V} :
    v ∈ posFinset f ↔ 0 < f v := by classical simp [posFinset_def]
/-- `broadcastWeight f` equals the sum of `f v` over `posFinset f`. -/
theorem broadcastWeight_eq_sum_posFinset [Fintype V] (f : V → ℕ) :
    broadcastWeight f = ∑ v ∈ posFinset f, f v := by
  rw [broadcastWeight_def]
  refine (Finset.sum_subset (Finset.subset_univ (posFinset f)) fun v _ hv ↦ ?_).symm
  rw [mem_posFinset, not_lt, Nat.le_zero] at hv; exact hv

/-- Vertex `u` **hears** broadcast `f` from vertex `v` (equivalently, `v` `f`-dominates `u`) iff
`0 < f v` and `G.edist u v ≤ (f v : ℕ∞)`. Argument order: `Hears G f u v` means "`u` hears `v`". -/
def Hears (G : SimpleGraph V) (f : V → ℕ) (u v : V) : Prop := 0 < f v ∧ G.edist u v ≤ (f v : ℕ∞)
lemma hears_def (G : SimpleGraph V) (f : V → ℕ) (u v : V) :
    Hears G f u v = (0 < f v ∧ G.edist u v ≤ (f v : ℕ∞)) := rfl
@[simp, grind =] lemma hears_iff {G : SimpleGraph V} {f : V → ℕ} {u v : V} :
    Hears G f u v ↔ 0 < f v ∧ G.edist u v ≤ (f v : ℕ∞) := Iff.rfl
lemma Hears.pos {G : SimpleGraph V} {f : V → ℕ} {u v : V} (h : Hears G f u v) : 0 < f v := h.1
lemma Hears.edist_le {G : SimpleGraph V} {f : V → ℕ} {u v : V} (h : Hears G f u v) :
    G.edist u v ≤ (f v : ℕ∞) := h.2
lemma Hears.reachable {G : SimpleGraph V} {f : V → ℕ} {u v : V} (h : Hears G f u v) :
    G.Reachable u v :=
  G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h.2)
/-- For reachable vertices, `Hears G f u v` iff `0 < f v` and `G.dist u v ≤ f v`. -/
theorem hears_iff_dist_of_reachable {G : SimpleGraph V} {f : V → ℕ} {u v : V}
    (hr : G.Reachable u v) : Hears G f u v ↔ 0 < f v ∧ G.dist u v ≤ f v := by
  rw [hears_iff, ← hr.coe_dist_eq_edist, Nat.cast_le]
/-- On a connected graph, `Hears G f u v` iff `0 < f v` and `G.dist u v ≤ f v`. -/
theorem hears_iff_dist_of_connected {G : SimpleGraph V} (hG : G.Connected) {f : V → ℕ}
    {u v : V} : Hears G f u v ↔ 0 < f v ∧ G.dist u v ≤ f v :=
  hears_iff_dist_of_reachable (hG u v)
lemma Hears.self_of_pos {G : SimpleGraph V} {f : V → ℕ} {v : V} (hv : 0 < f v) :
    Hears G f v v := ⟨hv, by simp⟩
lemma Hears.mono {G : SimpleGraph V} {f g : V → ℕ} (hfg : f ≤ g) {u v : V}
    (h : Hears G f u v) : Hears G g u v :=
  ⟨lt_of_lt_of_le h.1 (hfg v), h.2.trans (Nat.cast_le.mpr (hfg v))⟩

/-- Vertex `v` **overdominates** vertex `u` under `f` iff `G.edist u v < (f v : ℕ∞)`.
Argument order: `Overdominates G f v u` means "`v` overdominates `u`" (note: `v` is the
broadcaster and `u` is the dominated vertex, opposite to the order in `Hears G f u v`). -/
def Overdominates (G : SimpleGraph V) (f : V → ℕ) (v u : V) : Prop := G.edist u v < (f v : ℕ∞)
lemma overdominates_def (G : SimpleGraph V) (f : V → ℕ) (v u : V) :
    Overdominates G f v u = (G.edist u v < (f v : ℕ∞)) := rfl
@[simp, grind =] lemma overdominates_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    Overdominates G f v u ↔ G.edist u v < (f v : ℕ∞) := Iff.rfl
lemma Overdominates.pos {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : Overdominates G f v u) : 0 < f v :=
  Nat.cast_pos.mp (lt_of_le_of_lt bot_le h)
lemma Overdominates.hears {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : Overdominates G f v u) : Hears G f u v := ⟨h.pos, le_of_lt h⟩
lemma Overdominates.reachable {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (h : Overdominates G f v u) : G.Reachable u v := h.hears.reachable
/-- For reachable vertices, `Overdominates G f v u` iff `G.dist u v < f v`. -/
theorem overdominates_iff_dist_of_reachable {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (hr : G.Reachable u v) : Overdominates G f v u ↔ G.dist u v < f v := by
  rw [overdominates_iff, ← hr.coe_dist_eq_edist, Nat.cast_lt]
/-- On a connected graph, `Overdominates G f v u` iff `G.dist u v < f v`. -/
theorem overdominates_iff_dist_of_connected {G : SimpleGraph V} (hG : G.Connected) {f : V → ℕ}
    {v u : V} : Overdominates G f v u ↔ G.dist u v < f v :=
  overdominates_iff_dist_of_reachable (hG u v)

/-- The set `U_f` of **unheard vertices** that hear `f` from no vertex. -/
def unheardSet (G : SimpleGraph V) (f : V → ℕ) : Set V := {u | ¬ ∃ v, Hears G f u v}
lemma unheardSet_def (G : SimpleGraph V) (f : V → ℕ) :
    unheardSet G f = {u | ¬ ∃ v, Hears G f u v} := rfl
@[simp, grind =] lemma mem_unheardSet_iff {G : SimpleGraph V} {f : V → ℕ} {u : V} :
    u ∈ unheardSet G f ↔ ¬ ∃ v, Hears G f u v := Iff.rfl
/-- A broadcast `f` is **dominating** on `G` if every vertex hears `f` from some vertex. -/
def IsDominatingBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBroadcast G f ∧ unheardSet G f = ∅
lemma isDominatingBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    IsDominatingBroadcast G f = (IsBroadcast G f ∧ unheardSet G f = ∅) := rfl
@[simp, grind =] lemma isDominatingBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsDominatingBroadcast G f ↔ IsBroadcast G f ∧ ∀ u : V, ∃ v : V, Hears G f u v := by
  rw [isDominatingBroadcast_def, Set.eq_empty_iff_forall_notMem]
  simp only [mem_unheardSet_iff, not_not]
lemma IsDominatingBroadcast.isBroadcast {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDominatingBroadcast G f) : IsBroadcast G f := hf.1
lemma IsDominatingBroadcast.hears {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsDominatingBroadcast G f) (u : V) : ∃ v : V, Hears G f u v :=
  (isDominatingBroadcast_iff.mp hf).2 u

/-- A dominating broadcast `f` is **minimal dominating** if no dominating broadcast `g` satisfies
`g < f`. -/
def IsMinimalDominatingBroadcast (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsDominatingBroadcast G f ∧ ¬ ∃ g, IsDominatingBroadcast G g ∧ g < f
lemma isMinimalDominatingBroadcast_def (G : SimpleGraph V) (f : V → ℕ) :
    IsMinimalDominatingBroadcast G f =
      (IsDominatingBroadcast G f ∧ ¬ ∃ g, IsDominatingBroadcast G g ∧ g < f) := rfl
@[simp, grind =] lemma isMinimalDominatingBroadcast_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsMinimalDominatingBroadcast G f ↔
      IsDominatingBroadcast G f ∧ ¬ ∃ g, IsDominatingBroadcast G g ∧ g < f := Iff.rfl
/-- The **upper broadcast domination number** `Γ_b(G)` is the maximum weight of a minimal
dominating broadcast on `G`. -/
noncomputable def upperBroadcastNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ f, IsMinimalDominatingBroadcast G f ∧ broadcastWeight f = k}
lemma upperBroadcastNum_def [Fintype V] (G : SimpleGraph V) :
    upperBroadcastNum G =
      sSup {k | ∃ f, IsMinimalDominatingBroadcast G f ∧ broadcastWeight f = k} := rfl

/-- A broadcast `f` is **hearing independent** (or **independent**) if no two distinct
broadcasting vertices hear `f` from each other. -/
def IsHearingIndep (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBroadcast G f ∧ ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v → ¬ Hears G f u v
lemma isHearingIndep_def (G : SimpleGraph V) (f : V → ℕ) :
    IsHearingIndep G f =
      (IsBroadcast G f ∧ ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v → ¬ Hears G f u v) := rfl
@[simp, grind =] lemma isHearingIndep_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsHearingIndep G f ↔
      IsBroadcast G f ∧ ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v → ¬ Hears G f u v := Iff.rfl
lemma isHearingIndep_zero (G : SimpleGraph V) : IsHearingIndep G 0 :=
  ⟨isBroadcast_zero G, fun _ hu ↦ by simp at hu⟩
/-- The **hearing-independent broadcast number** `α_h(G)` is the maximum weight of a hearing
independent broadcast on `G`. -/
noncomputable def hearingIndepBroadcastNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ f, IsHearingIndep G f ∧ broadcastWeight f = k}
lemma hearingIndepBroadcastNum_def [Fintype V] (G : SimpleGraph V) :
    hearingIndepBroadcastNum G =
      sSup {k | ∃ f, IsHearingIndep G f ∧ broadcastWeight f = k} := rfl

/-- The `f`-**neighborhood** `N_f(v)` of `v` consists of vertices at distance at most `f v` from
`v`. -/
def fNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V := {u | G.edist u v ≤ (f v : ℕ∞)}
lemma fNeighborhood_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fNeighborhood G f v = {u | G.edist u v ≤ (f v : ℕ∞)} := rfl
@[simp, grind =] lemma mem_fNeighborhood_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    u ∈ fNeighborhood G f v ↔ G.edist u v ≤ (f v : ℕ∞) := Iff.rfl
lemma mem_fNeighborhood_self (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    v ∈ fNeighborhood G f v := by simp
lemma mem_fNeighborhood_iff_hears_of_pos {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (hv : 0 < f v) : u ∈ fNeighborhood G f v ↔ Hears G f u v := by simp [hv]
/-- The **broadcast boundary** `B_f(v)` of `v` consists of vertices at distance exactly `f v` from
`v`. -/
def fBoundary (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V := {u | G.edist u v = (f v : ℕ∞)}
lemma fBoundary_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fBoundary G f v = {u | G.edist u v = (f v : ℕ∞)} := rfl
@[simp, grind =] lemma mem_fBoundary_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    u ∈ fBoundary G f v ↔ G.edist u v = (f v : ℕ∞) := Iff.rfl
lemma fBoundary_subset_fNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fBoundary G f v ⊆ fNeighborhood G f v := fun _ h ↦ le_of_eq h
/-- The **`f`-private neighborhood** `PN_f(v)` consists of vertices in `N_f(v)` that do not
belong to `N_f(w)` for any other `w ∈ V_f^+`. -/
def fPrivateNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V :=
  {u ∈ fNeighborhood G f v | ∀ w ∈ posSet f, w ≠ v → u ∉ fNeighborhood G f w}
lemma fPrivateNeighborhood_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fPrivateNeighborhood G f v =
      {u ∈ fNeighborhood G f v | ∀ w ∈ posSet f, w ≠ v → u ∉ fNeighborhood G f w} := rfl
@[simp, grind =] lemma mem_fPrivateNeighborhood_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    u ∈ fPrivateNeighborhood G f v ↔
      u ∈ fNeighborhood G f v ∧ ∀ w ∈ posSet f, w ≠ v → u ∉ fNeighborhood G f w := Iff.rfl
lemma fPrivateNeighborhood_subset_fNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fPrivateNeighborhood G f v ⊆ fNeighborhood G f v := fun _ h ↦ h.1
/-- The **`f`-private boundary** `PB_f(v)` consists of vertices in `N_f(v)` that are no longer
dominated if the broadcast strength at `v` is decreased by `1`. -/
def fPrivateBoundary (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V := by
  classical exact {u ∈ fNeighborhood G f v | ¬ ∃ w, Hears G (Function.update f v (f v - 1)) u w}
lemma fPrivateBoundary_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fPrivateBoundary G f v = by
      classical
      exact {u ∈ fNeighborhood G f v | ¬ ∃ w, Hears G (Function.update f v (f v - 1)) u w} :=
  rfl
@[simp, grind =] lemma mem_fPrivateBoundary_iff [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}
    {v u : V} : u ∈ fPrivateBoundary G f v ↔
      u ∈ fNeighborhood G f v ∧ ¬ ∃ w, Hears G (Function.update f v (f v - 1)) u w := by
  rw [fPrivateBoundary_def, Set.mem_ofPred_eq]; convert Iff.rfl
lemma fPrivateBoundary_subset_fNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    fPrivateBoundary G f v ⊆ fNeighborhood G f v := by
  classical exact fun _ h ↦ h.1

/-- If `v` broadcasts with strength `1` and hears no other broadcasting vertex, then
`v ∈ PB_f(v)`. -/
theorem mem_fPrivateBoundary_self_of_mem_oneSet {G : SimpleGraph V} {f : V → ℕ}
    {v : V} (hv : v ∈ oneSet f) (hno : ∀ w ∈ posSet f, w ≠ v → ¬ Hears G f v w) :
    v ∈ fPrivateBoundary G f v := by
  classical
  refine (mem_fPrivateBoundary_iff).mpr ⟨mem_fNeighborhood_self G f v, fun ⟨w, hw⟩ ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv; have hpos := hw.pos; rw [Function.update_self, mem_oneSet_iff.mp hv] at hpos; omega
  · rw [hears_iff, Function.update_of_ne hwv] at hw; exact hno w hw.1 hwv hw

/-- If `v` broadcasts with strength greater than `1`, then `PB_f(v) = B_f(v) ∩ PN_f(v)`. -/
theorem fPrivateBoundary_eq_fBoundary_inter_fPrivateNeighborhood_of_mem_gtOneSet
    {G : SimpleGraph V} {f : V → ℕ} {v : V} (hv : v ∈ gtOneSet f) :
    fPrivateBoundary G f v = fBoundary G f v ∩ fPrivateNeighborhood G f v := by
  classical
  have hv1 : 1 < f v := mem_gtOneSet_iff.mp hv
  ext u; rw [mem_fPrivateBoundary_iff, Set.mem_inter_iff, mem_fBoundary_iff,
    mem_fPrivateNeighborhood_iff]
  constructor
  · rintro ⟨huN, hnot⟩
    have hnv : ¬ Hears G (Function.update f v (f v - 1)) u v := fun h ↦ hnot ⟨v, h⟩
    rw [hears_iff, Function.update_self] at hnv
    have hgt : ((f v - 1 : ℕ) : ℕ∞) < G.edist u v :=
      not_le.mp fun hle ↦ hnv ⟨by omega, hle⟩
    have hbd : G.edist u v = (f v : ℕ∞) := by
      have huN' : G.edist u v ≤ (f v : ℕ∞) := huN
      cases hd : G.edist u v with
      | top => rw [hd] at huN'; exact absurd huN' (by simp)
      | coe d =>
        rw [hd] at hgt huN'; have := Nat.cast_lt.mp hgt; have := Nat.cast_le.mp huN'
        simp [show d = f v by omega]
    refine ⟨hbd, huN, fun w hw hwv huw ↦ hnot ⟨w, ?_⟩⟩
    rw [hears_iff, Function.update_of_ne hwv]; exact ⟨hw, huw⟩
  · rintro ⟨hbd, huN, hpriv⟩
    refine ⟨huN, fun ⟨w, hw⟩ ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; rw [hears_iff, Function.update_self, hbd, Nat.cast_le] at hw; omega
    · rw [hears_iff, Function.update_of_ne hwv] at hw; exact hpriv w hw.1 hwv hw.2

/-- Edge `{u, v}` is **covered** by `x` under `f` if `u, v ∈ N_f(x)` (`x ∈ V_f^+`) and not both
`u` and `v` lie on the boundary `B_f(x)`. -/
def CoversEdge (G : SimpleGraph V) (f : V → ℕ) (x u v : V) : Prop :=
  G.Adj u v ∧ x ∈ posSet f ∧ u ∈ fNeighborhood G f x ∧ v ∈ fNeighborhood G f x ∧
    ¬ (u ∈ fBoundary G f x ∧ v ∈ fBoundary G f x)
lemma coversEdge_def (G : SimpleGraph V) (f : V → ℕ) (x u v : V) : CoversEdge G f x u v =
    (G.Adj u v ∧ x ∈ posSet f ∧ u ∈ fNeighborhood G f x ∧ v ∈ fNeighborhood G f x ∧
      ¬ (u ∈ fBoundary G f x ∧ v ∈ fBoundary G f x)) := rfl
@[simp, grind =] lemma coversEdge_iff {G : SimpleGraph V} {f : V → ℕ} {x u v : V} :
    CoversEdge G f x u v ↔ G.Adj u v ∧ x ∈ posSet f ∧ u ∈ fNeighborhood G f x ∧
      v ∈ fNeighborhood G f x ∧ ¬ (u ∈ fBoundary G f x ∧ v ∈ fBoundary G f x) := Iff.rfl
lemma CoversEdge.symm {G : SimpleGraph V} {f : V → ℕ} {x u v : V}
    (h : CoversEdge G f x u v) : CoversEdge G f x v u :=
  ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, fun ⟨hv, hu⟩ ↦ h.2.2.2.2 ⟨hu, hv⟩⟩
lemma coversEdge_comm {G : SimpleGraph V} {f : V → ℕ} {x u v : V} :
    CoversEdge G f x u v ↔ CoversEdge G f x v u := ⟨CoversEdge.symm, CoversEdge.symm⟩
lemma CoversEdge.adj {G : SimpleGraph V} {f : V → ℕ} {x u v : V}
    (h : CoversEdge G f x u v) : G.Adj u v := h.1
lemma CoversEdge.pos {G : SimpleGraph V} {f : V → ℕ} {x u v : V}
    (h : CoversEdge G f x u v) : x ∈ posSet f := h.2.1

/-- The set `U_f^E` of edges of `G` that are not covered by any broadcasting vertex. -/
def uncoveredEdges (G : SimpleGraph V) (f : V → ℕ) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ¬ ∃ x u v, e = s(u, v) ∧ CoversEdge G f x u v}
lemma uncoveredEdges_def (G : SimpleGraph V) (f : V → ℕ) :
    uncoveredEdges G f = {e ∈ G.edgeSet | ¬ ∃ x u v, e = s(u, v) ∧ CoversEdge G f x u v} := rfl
@[simp, grind =] lemma mem_uncoveredEdges_iff {G : SimpleGraph V} {f : V → ℕ} {e : Sym2 V} :
    e ∈ uncoveredEdges G f ↔
      e ∈ G.edgeSet ∧ ¬ ∃ x u v, e = s(u, v) ∧ CoversEdge G f x u v := Iff.rfl
/-- An edge `s(u, v)` remains in `G - U_f^E` iff some vertex covers it under `f`. -/
theorem deleteEdges_uncoveredEdges_adj_iff {G : SimpleGraph V} {f : V → ℕ} {u v : V} :
    (G.deleteEdges (uncoveredEdges G f)).Adj u v ↔ ∃ x, CoversEdge G f x u v := by
  rw [deleteEdges_adj, mem_uncoveredEdges_iff, G.mem_edgeSet]
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ?_,
    fun ⟨x, hcov⟩ ↦ ⟨hcov.adj, fun ⟨_, hno⟩ ↦ hno ⟨x, u, v, rfl, hcov⟩⟩⟩
  by_contra hno
  exact hnot ⟨hadj, fun ⟨x, u', v', hmk, hcov⟩ ↦ by
    rw [Sym2.eq_iff] at hmk; rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno ⟨x, hcov⟩
    · exact hno ⟨x, hcov.symm⟩⟩

/-- A broadcast `f` is **boundary independent** (**bn-independent**) if it is a broadcast and
for any distinct `u, v ∈ V_f^+`, `N_f(u) ∩ N_f(v) ⊆ B_f(u) ∩ B_f(v)`. -/
def IsBnIndep (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBroadcast G f ∧
    ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v →
      fNeighborhood G f u ∩ fNeighborhood G f v ⊆ fBoundary G f u ∩ fBoundary G f v
lemma isBnIndep_def (G : SimpleGraph V) (f : V → ℕ) : IsBnIndep G f =
    (IsBroadcast G f ∧ ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v →
      fNeighborhood G f u ∩ fNeighborhood G f v ⊆ fBoundary G f u ∩ fBoundary G f v) := rfl
@[simp, grind =] lemma isBnIndep_iff {G : SimpleGraph V} {f : V → ℕ} : IsBnIndep G f ↔
    IsBroadcast G f ∧ ∀ u ∈ posSet f, ∀ v ∈ posSet f, u ≠ v →
      fNeighborhood G f u ∩ fNeighborhood G f v ⊆ fBoundary G f u ∩ fBoundary G f v := Iff.rfl

/-- Equivalent hearing formulation of boundary independence: a broadcast `f` is bn-independent iff
whenever a vertex `x` hears `f` from two distinct vertices `u, v ∈ V_f^+`, every `w ∈ V_f^+` has
`G.edist x w ≥ f w`. -/
theorem isBnIndep_iff_forall_hears {G : SimpleGraph V} {f : V → ℕ} :
    IsBnIndep G f ↔
      IsBroadcast G f ∧
        ∀ x u v : V, u ∈ posSet f → v ∈ posSet f → u ≠ v →
          Hears G f x u → Hears G f x v → ∀ w ∈ posSet f, (f w : ℕ∞) ≤ G.edist x w := by
  constructor
  · rintro ⟨hbc, hbn⟩
    refine ⟨hbc, fun x u v hu hv huv hxu hxv w hw ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hxw : x ∈ fNeighborhood G f w := le_of_lt hlt
    by_cases hwu : w = u
    · subst hwu
      rw [mem_fBoundary_iff.mp (hbn w hw v hv huv ⟨hxw, hxv.edist_le⟩).1] at hlt
      exact lt_irrefl _ hlt
    · rw [mem_fBoundary_iff.mp (hbn u hu w hw (Ne.symm hwu) ⟨hxu.edist_le, hxw⟩).2] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨hbc, hhear⟩
    refine ⟨hbc, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
    exact ⟨le_antisymm hxu (hhear x u v hu hv huv ⟨hu, hxu⟩ ⟨hv, hxv⟩ u hu),
      le_antisymm hxv (hhear x u v hu hv huv ⟨hu, hxu⟩ ⟨hv, hxv⟩ v hv)⟩

lemma isBnIndep_zero (G : SimpleGraph V) : IsBnIndep G 0 :=
  ⟨isBroadcast_zero G, fun _ hu ↦ by simp at hu⟩

/-- Decreasing a bn-independent broadcast pointwise preserves bn-independence. -/
theorem IsBnIndep.le_of_le {G : SimpleGraph V} {f g : V → ℕ} (hf : IsBnIndep G f)
    (hgf : g ≤ f) : IsBnIndep G g := by
  refine ⟨hf.1.le_of_le hgf, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
  have hbd := hf.2 u (lt_of_lt_of_le hu (hgf u)) v (lt_of_lt_of_le hv (hgf v)) huv
    ⟨mem_fNeighborhood_iff.mpr ((mem_fNeighborhood_iff.mp hxu).trans (Nat.cast_le.mpr (hgf u))),
      mem_fNeighborhood_iff.mpr ((mem_fNeighborhood_iff.mp hxv).trans (Nat.cast_le.mpr (hgf v)))⟩
  have heq_u : G.edist x u = (f u : ℕ∞) := hbd.1
  have heq_v : G.edist x v = (f v : ℕ∞) := hbd.2
  exact ⟨le_antisymm hxu (heq_u ▸ Nat.cast_le.mpr (hgf u)),
    le_antisymm hxv (heq_v ▸ Nat.cast_le.mpr (hgf v))⟩

/-- Every bn-independent broadcast is hearing independent. -/
theorem IsBnIndep.isHearingIndep {G : SimpleGraph V} {f : V → ℕ} (hf : IsBnIndep G f) :
    IsHearingIndep G f := by
  refine ⟨hf.1, fun u hu v hv huv hhear ↦ ?_⟩
  have hbd : G.edist u u = (f u : ℕ∞) :=
    (hf.2 u hu v hv huv ⟨mem_fNeighborhood_self G f u, hhear.edist_le⟩).1
  simp only [G.edist_self] at hbd
  have h0 : f u = 0 := Nat.cast_eq_zero.mp hbd.symm
  rw [mem_posSet_iff] at hu; omega

/-- Under a bn-independent broadcast, each edge is covered by at most one broadcasting vertex. -/
theorem IsBnIndep.eq_of_coversEdge {G : SimpleGraph V} {f : V → ℕ} (hf : IsBnIndep G f)
    {x y u v : V} (hx : CoversEdge G f x u v) (hy : CoversEdge G f y u v) : x = y := by
  by_contra hne
  exact hx.2.2.2.2 ⟨(hf.2 x hx.pos y hy.pos hne ⟨hx.2.2.1, hy.2.2.1⟩).1,
    (hf.2 x hx.pos y hy.pos hne ⟨hx.2.2.2.1, hy.2.2.2.1⟩).1⟩

/-- A bn-independent broadcast `f` is **maximal bn-independent** if no bn-independent broadcast
`g` satisfies `f < g`. -/
def IsMaximalBnIndep (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBnIndep G f ∧ ¬ ∃ g, IsBnIndep G g ∧ f < g
lemma isMaximalBnIndep_def (G : SimpleGraph V) (f : V → ℕ) :
    IsMaximalBnIndep G f = (IsBnIndep G f ∧ ¬ ∃ g, IsBnIndep G g ∧ f < g) := rfl
@[simp, grind =] lemma isMaximalBnIndep_iff {G : SimpleGraph V} {f : V → ℕ} :
    IsMaximalBnIndep G f ↔ IsBnIndep G f ∧ ¬ ∃ g, IsBnIndep G g ∧ f < g := Iff.rfl
/-- The **boundary independence broadcast number** `α_bn(G)` is the maximum weight of a
bn-independent broadcast on `G`. -/
noncomputable def bnIndepBroadcastNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ f, IsBnIndep G f ∧ broadcastWeight f = k}
lemma bnIndepBroadcastNum_def [Fintype V] (G : SimpleGraph V) :
    bnIndepBroadcastNum G = sSup {k | ∃ f, IsBnIndep G f ∧ broadcastWeight f = k} := rfl
/-- A broadcast `f` is an **`α_bn(G)`-broadcast** if it is bn-independent of maximum weight
`bnIndepBroadcastNum G`. -/
def IsAlphaBnBroadcast [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsBnIndep G f ∧ broadcastWeight f = bnIndepBroadcastNum G
lemma isAlphaBnBroadcast_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsAlphaBnBroadcast G f = (IsBnIndep G f ∧ broadcastWeight f = bnIndepBroadcastNum G) := rfl
@[simp, grind =] lemma isAlphaBnBroadcast_iff [Fintype V] {G : SimpleGraph V} {f : V → ℕ} :
    IsAlphaBnBroadcast G f ↔ IsBnIndep G f ∧ broadcastWeight f = bnIndepBroadcastNum G := Iff.rfl

/-- The set of weights of broadcasts on a finite graph is bounded above. -/
theorem bddAbove_broadcastWeight_isBroadcast [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | ∃ f, IsBroadcast G f ∧ broadcastWeight f = k} := by
  refine ⟨Fintype.card V * Fintype.card V, ?_⟩
  rintro k ⟨f, hf, rfl⟩
  rw [broadcastWeight_def]
  calc
    ∑ v : V, f v ≤ ∑ _v : V, Fintype.card V :=
      Finset.sum_le_sum fun v _ ↦ (hf.le_card_sub_one_of_finite v).trans
        (by rw [Nat.card_eq_fintype_card]; exact Nat.sub_le _ _)
    _ = Fintype.card V * Fintype.card V := by simp [smul_eq_mul]
/-- The set of weights of bn-independent broadcasts on a finite graph is bounded above. -/
theorem bddAbove_broadcastWeight_isBnIndep [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | ∃ f, IsBnIndep G f ∧ broadcastWeight f = k} :=
  let ⟨M, hM⟩ := bddAbove_broadcastWeight_isBroadcast G
  ⟨M, fun _ ⟨f, hf, hk⟩ ↦ hM ⟨f, hf.1, hk⟩⟩
/-- The set of weights of hearing-independent broadcasts on a finite graph is bounded above. -/
theorem bddAbove_broadcastWeight_isHearingIndep [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | ∃ f, IsHearingIndep G f ∧ broadcastWeight f = k} :=
  let ⟨M, hM⟩ := bddAbove_broadcastWeight_isBroadcast G
  ⟨M, fun _ ⟨f, hf, hk⟩ ↦ hM ⟨f, hf.1, hk⟩⟩
/-- The weight of any bn-independent broadcast is at most `bnIndepBroadcastNum G`. -/
theorem IsBnIndep.broadcastWeight_le [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsBnIndep G f) : broadcastWeight f ≤ bnIndepBroadcastNum G :=
  le_csSup (bddAbove_broadcastWeight_isBnIndep G) ⟨f, hf, rfl⟩
/-- The weight of any hearing-independent broadcast is at most `hearingIndepBroadcastNum G`. -/
theorem IsHearingIndep.broadcastWeight_le [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsHearingIndep G f) : broadcastWeight f ≤ hearingIndepBroadcastNum G :=
  le_csSup (bddAbove_broadcastWeight_isHearingIndep G) ⟨f, hf, rfl⟩
/-- Every finite graph admits an `α_bn(G)`-broadcast. -/
theorem exists_isAlphaBnBroadcast [Fintype V] (G : SimpleGraph V) :
    ∃ f, IsAlphaBnBroadcast G f := by
  have hne : {k | ∃ f, IsBnIndep G f ∧ broadcastWeight f = k}.Nonempty :=
    ⟨0, 0, isBnIndep_zero G, broadcastWeight_zero⟩
  exact Nat.sSup_mem hne (bddAbove_broadcastWeight_isBnIndep G)
/-- Every `α_bn(G)`-broadcast is maximal bn-independent. -/
theorem IsAlphaBnBroadcast.isMaximalBnIndep [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsAlphaBnBroadcast G f) : IsMaximalBnIndep G f := by
  refine ⟨hf.1, fun ⟨g, hg, hlt⟩ ↦ ?_⟩
  have hwt := broadcastWeight_lt_of_lt hlt; have hle := hg.broadcastWeight_le; rw [hf.2] at hwt
  omega
/-- For any finite graph `G`, `α_bn(G) ≤ α_h(G)`. -/
theorem bnIndepBroadcastNum_le_hearingIndepBroadcastNum [Fintype V] (G : SimpleGraph V) :
    bnIndepBroadcastNum G ≤ hearingIndepBroadcastNum G := by
  obtain ⟨f, hf, hwt⟩ := exists_isAlphaBnBroadcast G
  exact hwt ▸ hf.isHearingIndep.broadcastWeight_le
/-- For any finite nontrivial connected graph `G`, `α(G) ≤ α_bn(G)`. -/
theorem indepNum_le_bnIndepBroadcastNum [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : G.indepNum ≤ bnIndepBroadcastNum G := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let f : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
  have hbc : IsBroadcast G f := isBroadcast_of_le_one_of_connected hG fun v ↦ by
    dsimp only [f]; split_ifs <;> omega
  have hbn : IsBnIndep G f := by
    refine ⟨hbc, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
    rw [mem_posSet_iff] at hu hv
    have huS : u ∈ S := by by_contra h; simp [f, h] at hu
    have hvS : v ∈ S := by by_contra h; simp [f, h] at hv
    have hfu : f u = 1 := by simp [f, huS]
    have hfv : f v = 1 := by simp [f, hvS]
    have hnadj : ¬ G.Adj u v := hS.isIndepSet huS hvS huv
    have hxu' : G.edist x u ≤ 1 := by simpa [mem_fNeighborhood_iff, hfu] using hxu
    have hxv' : G.edist x v ≤ 1 := by simpa [mem_fNeighborhood_iff, hfv] using hxv
    have hne_u : x ≠ u := by
      rintro rfl; rw [G.edist_le_one_iff_adj_or_eq] at hxv'; exact hxv'.elim hnadj huv
    have hne_v : x ≠ v := by
      rintro rfl; rw [G.edist_le_one_iff_adj_or_eq] at hxu'
      exact hxu'.elim (fun hadj ↦ hnadj hadj.symm) huv.symm
    have h1u : G.edist x u = 1 :=
      le_antisymm hxu' (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne_u))
    have h1v : G.edist x v = 1 :=
      le_antisymm hxv' (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne_v))
    exact ⟨by simp [mem_fBoundary_iff, h1u, hfu], by simp [mem_fBoundary_iff, h1v, hfv]⟩
  have hwt : broadcastWeight f = G.indepNum := by
    rw [broadcastWeight_def]; simp only [f, Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.univ.filter fun v : V ↦ v ∈ S) = S by ext; simp]; exact hS.card_eq
  exact hwt ▸ hbn.broadcastWeight_le

end BroadcastDefs

/-! ### 2. Tree Branch Structure, Endpaths, and Branch Subtrees -/

section TreeDefs

variable {V : Type*}

/-- The **branch number** `b(T)` of a finite graph is the number of branch vertices. -/
noncomputable def branchNum [Fintype V] (T : SimpleGraph V) : ℕ := T.branchVertexFinset.card
lemma branchNum_def [Fintype V] (T : SimpleGraph V) : branchNum T = T.branchVertexFinset.card := rfl
theorem branchNum_eq_ncard [Fintype V] (T : SimpleGraph V) :
    branchNum T = T.branchVertexSet.ncard := T.card_branchVertexFinset_eq_ncard_branchVertexSet

/-- The set `W_2(T)` of vertices of degree `2` in `T`, defined via `(T.neighborSet v).ncard = 2`
without requiring `[Fintype V]` or `[DecidableRel T.Adj]`. -/
def degTwoSet (T : SimpleGraph V) : Set V := {v | (T.neighborSet v).ncard = 2}
lemma degTwoSet_def (T : SimpleGraph V) : degTwoSet T = {v | (T.neighborSet v).ncard = 2} := rfl
@[simp, grind =] lemma mem_degTwoSet_iff {T : SimpleGraph V} {v : V} :
    v ∈ degTwoSet T ↔ (T.neighborSet v).ncard = 2 := Iff.rfl
/-- On a finite vertex type, the `Finset` of degree-`2` vertices of `T`. -/
noncomputable def degTwoFinset [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact (degTwoSet T).toFinset
lemma degTwoFinset_def [Fintype V] (T : SimpleGraph V) :
    degTwoFinset T = by classical exact (degTwoSet T).toFinset := rfl
@[simp] lemma coe_degTwoFinset [Fintype V] (T : SimpleGraph V) :
    (degTwoFinset T : Set V) = degTwoSet T := by classical simp [degTwoFinset_def]
@[simp, grind =] lemma mem_degTwoFinset [Fintype V] {T : SimpleGraph V} {v : V} :
    v ∈ degTwoFinset T ↔ v ∈ degTwoSet T := by classical simp [degTwoFinset_def]
theorem card_degTwoFinset_eq_ncard [Fintype V] (T : SimpleGraph V) :
    (degTwoFinset T).card = (degTwoSet T).ncard := by
  classical simp [degTwoFinset_def, Set.ncard_eq_toFinset_card']
/-- With `[Fintype V]` and `[DecidableRel T.Adj]`, `v ∈ degTwoSet T` iff `T.degree v = 2`. -/
theorem mem_degTwoSet_iff_degree_eq_two [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (v : V) : v ∈ degTwoSet T ↔ T.degree v = 2 := by rw [mem_degTwoSet_iff, T.ncard_neighborSet]
/-- Degree-`2` vertices are never leaves. -/
lemma disjoint_degTwoSet_leafSet (T : SimpleGraph V) : Disjoint (degTwoSet T) T.leafSet := by
  rw [Set.disjoint_left]; intro v hv hl
  rw [mem_degTwoSet_iff] at hv; rw [T.mem_leafSet_iff, T.isLeaf_iff_ncard_neighborSet_eq_one] at hl
  omega
/-- Degree-`2` vertices are never branch vertices. -/
lemma disjoint_degTwoSet_branchVertexSet (T : SimpleGraph V) :
    Disjoint (degTwoSet T) T.branchVertexSet := by
  rw [Set.disjoint_left]; intro v hv hb; rw [mem_degTwoSet_iff] at hv
  obtain ⟨a, b, _, hset⟩ := Set.ncard_eq_two.mp hv
  obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := T.mem_branchVertexSet_iff.mp hb
  have hm1 : u₁ ∈ ({a, b} : Set V) := hset ▸ h1
  have hm2 : u₂ ∈ ({a, b} : Set V) := hset ▸ h2
  have hm3 : u₃ ∈ ({a, b} : Set V) := hset ▸ h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3
  rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> rcases hm3 with rfl | rfl <;> tauto
/-- In any nontrivial connected graph, `v ∈ degTwoSet T` iff `v` is neither a leaf nor a branch
vertex. -/
theorem mem_degTwoSet_iff_not_isLeaf_not_isBranchVertex [Nontrivial V] {T : SimpleGraph V}
    (hT : T.Connected) {v : V} : v ∈ degTwoSet T ↔ ¬ T.IsLeaf v ∧ ¬ T.IsBranchVertex v := by
  refine ⟨fun hv ↦ ⟨Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) hv,
    Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) hv⟩, fun ⟨hnl, hnb⟩ ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := (T.isNonLeaf_iff_not_isLeaf hT).mpr hnl
  have hset : T.neighborSet v = {a, b} := by
    ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩
    by_contra hcab; push Not at hcab
    exact hnb ⟨a, b, c, ha, hb, hc, hab, hcab.1.symm, hcab.2.symm⟩
  rw [mem_degTwoSet_iff, hset, Set.ncard_pair hab]

/-- Any internal vertex of a path has at least two distinct neighbors on that path, hence is a
non-leaf vertex. -/
theorem isNonLeaf_of_internal_isPath {T : SimpleGraph V} {a b z : V} {p : T.Walk a b}
    (hp : p.IsPath) (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b) : T.IsNonLeaf z := by
  obtain ⟨i, hzi, hip⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ hza (by rw [← hzi, h, Walk.getVert_zero])
  have hil : i < p.length :=
    lt_of_le_of_ne hip fun h ↦ hzb (by rw [← hzi, h, Walk.getVert_length])
  have hadj1 : T.Adj z (p.getVert (i - 1)) := by
    rw [← hzi]; have h1 := p.adj_getVert_succ (by omega : i - 1 < p.length)
    rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
  have hadj2 : T.Adj z (p.getVert (i + 1)) := by rw [← hzi]; exact p.adj_getVert_succ hil
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
    have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  exact ⟨p.getVert (i - 1), hadj1, p.getVert (i + 1), hadj2, hne⟩
/-- In a connected graph, an internal vertex of a path that is not a branch vertex has
degree `2`. -/
theorem degTwo_of_internal_not_isBranchVertex {T : SimpleGraph V} (hT : T.Connected) {a b z : V}
    {p : T.Walk a b} (hp : p.IsPath) (hz : z ∈ p.support) (hza : z ≠ a) (hzb : z ≠ b)
    (hnb : ¬ T.IsBranchVertex z) : z ∈ degTwoSet T := by
  have hnl := isNonLeaf_of_internal_isPath hp hz hza hzb
  have : Nontrivial V := ⟨⟨a, z, hza.symm⟩⟩
  exact (mem_degTwoSet_iff_not_isLeaf_not_isBranchVertex hT).mpr ⟨hnl.not_isLeaf, hnb⟩

/-- A path `p : T.Walk u l` is an **endpath** if `l` is a leaf and every internal vertex of `p`
has degree `2`. -/
def IsEndpath (T : SimpleGraph V) {u l : V} (p : T.Walk u l) : Prop :=
  p.IsPath ∧ T.IsLeaf l ∧ ∀ x ∈ p.support, x ≠ u → x ≠ l → x ∈ degTwoSet T
lemma isEndpath_def (T : SimpleGraph V) {u l : V} (p : T.Walk u l) :
    IsEndpath T p = (p.IsPath ∧ T.IsLeaf l ∧ ∀ x ∈ p.support, x ≠ u → x ≠ l → x ∈ degTwoSet T) :=
  rfl
@[simp, grind =] lemma isEndpath_iff {T : SimpleGraph V} {u l : V} {p : T.Walk u l} :
    IsEndpath T p ↔ p.IsPath ∧ T.IsLeaf l ∧ ∀ x ∈ p.support, x ≠ u → x ≠ l → x ∈ degTwoSet T :=
  Iff.rfl
/-- The **leaf set** `L(v)` of `v` consists of leaves `l` reachable from `v` via an endpath. For
`v ∈ B(T)`, this is the set of leaves attached to `v`. -/
def branchLeaves (T : SimpleGraph V) (v : V) : Set V :=
  {l ∈ T.leafSet | ∃ p : T.Walk v l, IsEndpath T p}
lemma branchLeaves_def (T : SimpleGraph V) (v : V) :
    branchLeaves T v = {l ∈ T.leafSet | ∃ p : T.Walk v l, IsEndpath T p} := rfl
@[simp, grind =] lemma mem_branchLeaves_iff {T : SimpleGraph V} {v l : V} :
    l ∈ branchLeaves T v ↔ l ∈ T.leafSet ∧ ∃ p : T.Walk v l, IsEndpath T p := Iff.rfl
/-- On a finite vertex type, the `Finset` of `branchLeaves T v`. -/
noncomputable def branchLeavesFinset [Fintype V] (T : SimpleGraph V) (v : V) : Finset V := by
  classical exact (branchLeaves T v).toFinset
lemma branchLeavesFinset_def [Fintype V] (T : SimpleGraph V) (v : V) :
    branchLeavesFinset T v = by classical exact (branchLeaves T v).toFinset := rfl
@[simp] lemma coe_branchLeavesFinset [Fintype V] (T : SimpleGraph V) (v : V) :
    (branchLeavesFinset T v : Set V) = branchLeaves T v := by
  classical simp [branchLeavesFinset_def]
@[simp, grind =] lemma mem_branchLeavesFinset [Fintype V] {T : SimpleGraph V} {v l : V} :
    l ∈ branchLeavesFinset T v ↔ l ∈ branchLeaves T v := by classical simp [branchLeavesFinset_def]
theorem card_branchLeavesFinset_eq_ncard [Fintype V] (T : SimpleGraph V) (v : V) :
    (branchLeavesFinset T v).card = (branchLeaves T v).ncard := by
  classical simp [branchLeavesFinset_def, Set.ncard_eq_toFinset_card']

/-- The **branch-leaf representation** `BL(T)` on `B(T) ∪ L(T)`, where distinct vertices `x ≠ y`
are adjacent iff there is a path in `T` between them whose internal vertices all have degree `2`. -/
def branchLeafRep (T : SimpleGraph V) : SimpleGraph ↥(T.branchVertexSet ∪ T.leafSet) where
  Adj x y := x ≠ y ∧ ∃ p : T.Walk x.1 y.1,
    p.IsPath ∧ ∀ z ∈ p.support, z ≠ x.1 → z ≠ y.1 → z ∈ degTwoSet T
  symm.symm := by
    rintro x y ⟨hne, p, hp, hint⟩
    refine ⟨hne.symm, p.reverse, hp.reverse, fun z hz hzy hzx ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz; exact hint z hz hzx hzy
  loopless.irrefl := fun _ h ↦ h.1 rfl
lemma branchLeafRep_adj_iff (T : SimpleGraph V) {x y : ↥(T.branchVertexSet ∪ T.leafSet)} :
    (branchLeafRep T).Adj x y ↔ x ≠ y ∧ ∃ p : T.Walk x.1 y.1,
      p.IsPath ∧ ∀ z ∈ p.support, z ≠ x.1 → z ≠ y.1 → z ∈ degTwoSet T := Iff.rfl
/-- The **branch representation** `B(T)` on `B(T)`, where distinct branch vertices `b₁ ≠ b₂` are
adjacent iff there is a path in `T` between them containing no other branch vertices. (In a tree,
this is the unique `b₁–b₂` path.) -/
def branchRep (T : SimpleGraph V) : SimpleGraph ↥T.branchVertexSet where
  Adj b₁ b₂ := b₁ ≠ b₂ ∧ ∃ p : T.Walk b₁.1 b₂.1,
    p.IsPath ∧ ∀ z ∈ p.support, z ≠ b₁.1 → z ≠ b₂.1 → ¬ T.IsBranchVertex z
  symm.symm := by
    rintro b₁ b₂ ⟨hne, p, hp, hint⟩
    refine ⟨hne.symm, p.reverse, hp.reverse, fun z hz hb2 hb1 ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz; exact hint z hz hb1 hb2
  loopless.irrefl := fun _ h ↦ h.1 rfl
lemma branchRep_adj_iff (T : SimpleGraph V) {b₁ b₂ : ↥T.branchVertexSet} :
    (branchRep T).Adj b₁ b₂ ↔ b₁ ≠ b₂ ∧ ∃ p : T.Walk b₁.1 b₂.1,
      p.IsPath ∧ ∀ z ∈ p.support, z ≠ b₁.1 → z ≠ b₂.1 → ¬ T.IsBranchVertex z := Iff.rfl
/-- In a tree, `branchRep T` is the subgraph of `branchLeafRep T` induced on `B(T)`. -/
theorem IsTree.branchRep_adj_iff_branchLeafRep_adj {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ : ↥T.branchVertexSet} :
    (branchRep T).Adj b₁ b₂ ↔
      (branchLeafRep T).Adj ⟨b₁.1, Or.inl b₁.2⟩ ⟨b₂.1, Or.inl b₂.2⟩ := by
  rw [branchRep_adj_iff, branchLeafRep_adj_iff]
  refine and_congr (by simp [Subtype.ext_iff]) ⟨fun ⟨p, hp, hint⟩ ↦ ⟨p, hp, fun z hz h1 h2 ↦
    degTwo_of_internal_not_isBranchVertex hT.connected hp hz h1 h2 (hint z hz h1 h2)⟩,
    fun ⟨p, hp, hint⟩ ↦ ⟨p, hp, fun z hz h1 h2 ↦
      Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) (hint z hz h1 h2)⟩⟩
/-- For a branch vertex `b ∈ B(T)` and leaf `l ∈ L(T)`, `l ∈ branchLeaves T b` iff `b` and `l`
are adjacent in `branchLeafRep T`. -/
theorem mem_branchLeaves_iff_branchLeafRep_adj {T : SimpleGraph V}
    (b : ↥T.branchVertexSet) (l : ↥T.leafSet) :
    l.1 ∈ branchLeaves T b.1 ↔
      (branchLeafRep T).Adj ⟨b.1, Or.inl b.2⟩ ⟨l.1, Or.inr l.2⟩ := by
  rw [mem_branchLeaves_iff, branchLeafRep_adj_iff]
  have hne : (⟨b.1, Or.inl b.2⟩ : ↥(T.branchVertexSet ∪ T.leafSet)) ≠ ⟨l.1, Or.inr l.2⟩ := by
    intro heq
    exact (T.mem_branchVertexSet_iff.mp b.2).not_isLeaf
      (congrArg Subtype.val heq ▸ T.mem_leafSet_iff.mp l.2)
  exact ⟨fun ⟨_, p, hp, _, hint⟩ ↦ ⟨hne, p, hp, hint⟩,
    fun ⟨_, p, hp, hint⟩ ↦ ⟨l.2, p, hp, T.mem_leafSet_iff.mp l.2, hint⟩⟩

private lemma eq_of_mem_degTwoSet_of_ne {T : SimpleGraph V} {w prev u v : V}
    (hw : w ∈ degTwoSet T) (hprev : T.Adj w prev) (hu : T.Adj w u) (hv : T.Adj w v)
    (hup : u ≠ prev) (hvp : v ≠ prev) : u = v := by
  obtain ⟨a, b, _, hset⟩ := Set.ncard_eq_two.mp hw
  have hpab : prev ∈ ({a, b} : Set V) := hset ▸ hprev
  have huab : u ∈ ({a, b} : Set V) := hset ▸ hu
  have hvab : v ∈ ({a, b} : Set V) := hset ▸ hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpab huab hvab
  rcases hpab with rfl | rfl <;> rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl <;> tauto

/-- Deterministic degree-`2` walk comparison: if two paths starting at `w` avoid the same neighbor
`prev` of `w`, and all their non-terminal vertices lie in `degTwoSet T`, then one path ends at
a vertex of the other. -/
private lemma degTwo_walk_prefix {T : SimpleGraph V} {prev w y₁ y₂ : V}
    (hadj : T.Adj prev w) {p₁ : T.Walk w y₁} {p₂ : T.Walk w y₂}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hprev₁ : prev ∉ p₁.support) (hprev₂ : prev ∉ p₂.support)
    (hdeg₁ : ∀ z ∈ p₁.support, z ≠ y₁ → z ∈ degTwoSet T)
    (hdeg₂ : ∀ z ∈ p₂.support, z ≠ y₂ → z ∈ degTwoSet T) :
    y₁ ∈ p₂.support ∨ y₂ ∈ p₁.support := by
  induction p₁ generalizing prev with
  | nil => exact Or.inl p₂.start_mem_support
  | @cons w u y₁ hw₁ q₁ ih =>
    by_cases hwy₂ : w = y₂
    · exact Or.inr (hwy₂ ▸ (Walk.cons hw₁ q₁).start_mem_support)
    have hwy₁ : w ≠ y₁ := fun h ↦
      ((Walk.cons_isPath_iff hw₁ q₁).mp hp₁).2 (h ▸ q₁.end_mem_support)
    have hwdeg : w ∈ degTwoSet T := hdeg₁ w (Walk.start_mem_support _) hwy₁
    cases p₂ with
    | nil => exact absurd rfl hwy₂
    | @cons _ v _ hw₂ q₂ =>
      have huv : u = v := eq_of_mem_degTwoSet_of_ne hwdeg hadj.symm hw₁ hw₂
        (fun h ↦ hprev₁ (h ▸ by simp)) (fun h ↦ hprev₂ (h ▸ by simp))
      subst huv
      exact (ih hw₁ hp₁.of_cons hp₂.of_cons ((Walk.cons_isPath_iff hw₁ q₁).mp hp₁).2
        ((Walk.cons_isPath_iff hw₂ q₂).mp hp₂).2
        (fun z hz ↦ hdeg₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hdeg₂ z (List.mem_cons_of_mem _ hz))).imp
        (fun h ↦ List.mem_cons_of_mem _ h) (fun h ↦ List.mem_cons_of_mem _ h)

private lemma exists_first_branchVertex_prefix {T : SimpleGraph V} {u b₀ : V}
    (q : T.Walk u b₀) (hq : q.IsPath) (hb₀ : b₀ ∈ T.branchVertexSet) :
    ∃ (b : V) (r : T.Walk u b), b ∈ T.branchVertexSet ∧ r.IsPath ∧ r.support ⊆ q.support ∧
      ∀ z ∈ r.support, z ≠ b → ¬ T.IsBranchVertex z := by
  induction q with
  | @nil v => exact ⟨v, Walk.nil, hb₀, Walk.IsPath.nil, fun _ h ↦ h,
      fun z hz hzb ↦ absurd (by simpa using hz) hzb⟩
  | @cons a x b₀ hax q' ih =>
    by_cases ha : a ∈ T.branchVertexSet
    · exact ⟨a, Walk.nil, ha, Walk.IsPath.nil,
        fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp,
        fun z hz hza ↦ absurd (by simpa using hz) hza⟩
    · obtain ⟨b, r', hb, hr', hsub, hnob⟩ := ih hq.of_cons hb₀
      refine ⟨b, Walk.cons hax r', hb, hr'.cons fun hm ↦ ((Walk.cons_isPath_iff hax q').mp hq).2
        (hsub hm), fun z hz ↦ ?_, fun z hz hzb ↦ ?_⟩
      · simp only [Walk.support_cons, List.mem_cons] at hz ⊢; exact hz.imp_right fun h ↦ hsub h
      · rw [Walk.support_cons, List.mem_cons] at hz; rcases hz with rfl | hz'
        · exact fun hbr ↦ ha (T.mem_branchVertexSet_iff.mpr hbr)
        · exact hnob z hz' hzb

private lemma start_notMem_tail_support_of_isPath {T : SimpleGraph V} {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have hnd := hp.support_nodup; rw [← Walk.cons_tail_support] at hnd
  exact (List.nodup_cons.mp hnd).1

/-- In a tree with at least one branch vertex, every leaf belongs to `branchLeaves T b` for some
branch vertex `b`, and the `b–l` path is an endpath. -/
theorem IsTree.exists_endpath_mem_branchLeaves_of_isLeaf {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {l : V} (hl : l ∈ T.leafSet) :
    ∃ b ∈ T.branchVertexSet, l ∈ branchLeaves T b := by
  obtain ⟨b₀, hb₀'⟩ := hb₀; obtain ⟨q, hq⟩ := hT.connected.exists_isPath l b₀
  obtain ⟨b, r, hb, hr, _, hnob⟩ := exists_first_branchVertex_prefix q hq hb₀'
  refine ⟨b, hb, hl, r.reverse, hr.reverse, T.mem_leafSet_iff.mp hl, fun x hx hxb hxl ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hx
  exact degTwo_of_internal_not_isBranchVertex hT.connected hr hx hxl hxb (hnob x hx hxb)

private lemma degTwo_walk_prefix_tail {T : SimpleGraph V} {x y₁ y₂ : V}
    {q₁ : T.Walk x y₁} {q₂ : T.Walk x y₂} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hn₁ : ¬ q₁.Nil) (hn₂ : ¬ q₂.Nil) (hsnd : q₁.snd = q₂.snd)
    (hdeg₁ : ∀ z ∈ q₁.support.tail, z ≠ y₁ → z ∈ degTwoSet T)
    (hdeg₂ : ∀ z ∈ q₂.support.tail, z ≠ y₂ → z ∈ degTwoSet T) :
    y₁ ∈ q₂.support.tail ∨ y₂ ∈ q₁.support.tail := by
  let t₁ := q₁.tail; let t₂ := q₂.tail.copy hsnd.symm rfl
  have hst₁ : t₁.support = q₁.support.tail := Walk.support_tail_of_not_nil _ hn₁
  have hst₂ : t₂.support = q₂.support.tail := by
    rw [Walk.support_copy]; exact Walk.support_tail_of_not_nil _ hn₂
  have hsub := degTwo_walk_prefix (q₁.adj_snd hn₁) hq₁.tail
    (by rw [Walk.isPath_copy]; exact hq₂.tail)
    (hst₁ ▸ start_notMem_tail_support_of_isPath hq₁)
    (hst₂ ▸ start_notMem_tail_support_of_isPath hq₂)
    (fun z hz hzy ↦ hdeg₁ z (hst₁ ▸ hz) hzy) (fun z hz hzy ↦ hdeg₂ z (hst₂ ▸ hz) hzy)
  exact hsub.imp (fun h ↦ hst₂ ▸ h) (fun h ↦ hst₁ ▸ h)

private lemma mem_support_or_mem_support_of_endpaths_to_leaf {T : SimpleGraph V} {u b l : V}
    (hl : T.IsLeaf l) {q : T.Walk u l} {p : T.Walk b l}
    (hq : q.IsPath) (hp : p.IsPath) (hu : u ≠ l) (hb : b ≠ l)
    (hdeg_q : ∀ z ∈ q.support, z ≠ u → z ≠ l → z ∈ degTwoSet T)
    (hdeg_p : ∀ z ∈ p.support, z ≠ b → z ≠ l → z ∈ degTwoSet T) :
    u ∈ p.support ∨ b ∈ q.support := by
  let rq := q.reverse; let rp := p.reverse
  have hnil_q : ¬ rq.Nil := Walk.not_nil_of_ne hu.symm
  have hnil_p : ¬ rp.Nil := Walk.not_nil_of_ne hb.symm
  have hsnd : rq.snd = rp.snd := hl.eq_of_adj (rq.adj_snd hnil_q) (rp.adj_snd hnil_p)
  have mem_q : ∀ {z}, z ∈ rq.support.tail → z ∈ q.support := fun hz ↦
    List.mem_reverse.mp (Walk.support_reverse q ▸ List.mem_of_mem_tail hz)
  have mem_p : ∀ {z}, z ∈ rp.support.tail → z ∈ p.support := fun hz ↦
    List.mem_reverse.mp (Walk.support_reverse p ▸ List.mem_of_mem_tail hz)
  have hl_q : l ∉ rq.support.tail := start_notMem_tail_support_of_isPath hq.reverse
  have hl_p : l ∉ rp.support.tail := start_notMem_tail_support_of_isPath hp.reverse
  exact (degTwo_walk_prefix_tail hq.reverse hp.reverse hnil_q hnil_p hsnd
    (fun z hz hzu ↦ hdeg_q z (mem_q hz) hzu fun h ↦ hl_q (by subst h; exact hz))
    (fun z hz hzb ↦ hdeg_p z (mem_p hz) hzb fun h ↦ hl_p (by subst h; exact hz))).imp
    (fun h ↦ mem_p h) (fun h ↦ mem_q h)

/-- Every leaf belongs to `branchLeaves T b` for at most one branch vertex `b`. -/
theorem unique_branchVertex_of_mem_branchLeaves {T : SimpleGraph V} {b₁ b₂ l : V}
    (hb₁ : b₁ ∈ T.branchVertexSet) (hb₂ : b₂ ∈ T.branchVertexSet)
    (hl₁ : l ∈ branchLeaves T b₁) (hl₂ : l ∈ branchLeaves T b₂) : b₁ = b₂ := by
  obtain ⟨hl, p₁, hp₁, _, hdeg₁⟩ := hl₁
  obtain ⟨_, p₂, hp₂, _, hdeg₂⟩ := hl₂
  have hl' : T.IsLeaf l := T.mem_leafSet_iff.mp hl
  have hne₁ : b₁ ≠ l := fun h ↦ (T.mem_branchVertexSet_iff.mp hb₁).not_isLeaf (h ▸ hl')
  have hne₂ : b₂ ≠ l := fun h ↦ (T.mem_branchVertexSet_iff.mp hb₂).not_isLeaf (h ▸ hl')
  by_contra hne
  rcases mem_support_or_mem_support_of_endpaths_to_leaf hl' hp₁ hp₂ hne₁ hne₂ hdeg₁ hdeg₂ with
    hb1 | hb2
  · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
      (hdeg₂ b₁ hb1 hne hne₁) hb₁
  · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
      (hdeg₁ b₂ hb2 (Ne.symm hne) hne₂) hb₂

/-- In a tree with at least one branch vertex, every leaf belongs to `branchLeaves T b` for a
unique branch vertex `b`. -/
theorem IsTree.existsUnique_branchVertex_mem_branchLeaves {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {l : V} (hl : l ∈ T.leafSet) :
    ∃! b, b ∈ T.branchVertexSet ∧ l ∈ branchLeaves T b := by
  obtain ⟨b, hb, hbl⟩ := IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hl
  exact ⟨b, ⟨hb, hbl⟩, fun b' ⟨hb', hb'l⟩ ↦ unique_branchVertex_of_mem_branchLeaves hb' hb hb'l hbl⟩

/-- In a tree, if `l ∈ branchLeaves T v`, then every `v–l` path is an endpath. -/
theorem IsTree.isEndpath_of_mem_branchLeaves {T : SimpleGraph V} (hT : T.IsTree) {v l : V}
    (hl : l ∈ branchLeaves T v) {p : T.Walk v l} (hp : p.IsPath) : IsEndpath T p := by
  obtain ⟨_, q, hq⟩ := hl
  have heq : (⟨p, hp⟩ : T.Path v l) = ⟨q, hq.1⟩ :=
    (hT.isAcyclic.subsingleton_path v l).elim _ _
  have hpq : p = q := congrArg Subtype.val heq
  exact hpq ▸ hq

theorem IsTree.branchVertexSet_nonempty_iff_one_le_branchNum [Fintype V] (T : SimpleGraph V) :
    T.branchVertexSet.Nonempty ↔ 1 ≤ branchNum T := by
  rw [branchNum_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero, ← Finset.coe_nonempty,
    T.coe_branchVertexFinset]

/-- The set `B_i(T)` of branch vertices of `T` having exactly `i` attached leaves. -/
def branchEqSet (T : SimpleGraph V) (i : ℕ) : Set V :=
  {b ∈ T.branchVertexSet | (branchLeaves T b).ncard = i}
lemma branchEqSet_def (T : SimpleGraph V) (i : ℕ) :
    branchEqSet T i = {b ∈ T.branchVertexSet | (branchLeaves T b).ncard = i} := rfl
@[simp, grind =] lemma mem_branchEqSet_iff {T : SimpleGraph V} {i : ℕ} {b : V} :
    b ∈ branchEqSet T i ↔ b ∈ T.branchVertexSet ∧ (branchLeaves T b).ncard = i := Iff.rfl
/-- The set `B_{>=i}(T)` of branch vertices of `T` having at least `i` attached leaves. -/
def branchGeSet (T : SimpleGraph V) (i : ℕ) : Set V :=
  {b ∈ T.branchVertexSet | i ≤ (branchLeaves T b).ncard}
lemma branchGeSet_def (T : SimpleGraph V) (i : ℕ) :
    branchGeSet T i = {b ∈ T.branchVertexSet | i ≤ (branchLeaves T b).ncard} := rfl
@[simp, grind =] lemma mem_branchGeSet_iff {T : SimpleGraph V} {i : ℕ} {b : V} :
    b ∈ branchGeSet T i ↔ b ∈ T.branchVertexSet ∧ i ≤ (branchLeaves T b).ncard := Iff.rfl
/-- On a finite vertex type, the `Finset` version of `branchEqSet T i`. -/
noncomputable def branchEqFinset [Fintype V] (T : SimpleGraph V) (i : ℕ) : Finset V := by
  classical exact (branchEqSet T i).toFinset
@[simp] lemma coe_branchEqFinset [Fintype V] (T : SimpleGraph V) (i : ℕ) :
    (branchEqFinset T i : Set V) = branchEqSet T i := by classical simp [branchEqFinset]
@[simp, grind =] lemma mem_branchEqFinset [Fintype V] {T : SimpleGraph V} {i : ℕ} {b : V} :
    b ∈ branchEqFinset T i ↔ b ∈ branchEqSet T i := by classical simp [branchEqFinset]
/-- On a finite vertex type, the `Finset` version of `branchGeSet T i`. -/
noncomputable def branchGeFinset [Fintype V] (T : SimpleGraph V) (i : ℕ) : Finset V := by
  classical exact (branchGeSet T i).toFinset
@[simp] lemma coe_branchGeFinset [Fintype V] (T : SimpleGraph V) (i : ℕ) :
    (branchGeFinset T i : Set V) = branchGeSet T i := by classical simp [branchGeFinset]
@[simp, grind =] lemma mem_branchGeFinset [Fintype V] {T : SimpleGraph V} {i : ℕ} {b : V} :
    b ∈ branchGeFinset T i ↔ b ∈ branchGeSet T i := by classical simp [branchGeFinset]
/-- The set `R(T) = B_0(T) ∪ B_1(T)` of branch vertices with at most one attached leaf. -/
def smallLeafBranchSet (T : SimpleGraph V) : Set V :=
  {b ∈ T.branchVertexSet | (branchLeaves T b).ncard ≤ 1}
lemma smallLeafBranchSet_def (T : SimpleGraph V) :
    smallLeafBranchSet T = {b ∈ T.branchVertexSet | (branchLeaves T b).ncard ≤ 1} := rfl
@[simp, grind =] lemma mem_smallLeafBranchSet_iff {T : SimpleGraph V} {b : V} :
    b ∈ smallLeafBranchSet T ↔ b ∈ T.branchVertexSet ∧ (branchLeaves T b).ncard ≤ 1 := Iff.rfl
/-- On a finite vertex type, the `Finset` version of `smallLeafBranchSet T`. -/
noncomputable def smallLeafBranchFinset [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact (smallLeafBranchSet T).toFinset
@[simp] lemma coe_smallLeafBranchFinset [Fintype V] (T : SimpleGraph V) :
    (smallLeafBranchFinset T : Set V) = smallLeafBranchSet T := by
  classical simp [smallLeafBranchFinset]
@[simp, grind =] lemma mem_smallLeafBranchFinset [Fintype V] {T : SimpleGraph V} {b : V} :
    b ∈ smallLeafBranchFinset T ↔ b ∈ smallLeafBranchSet T := by
  classical simp [smallLeafBranchFinset]
/-- The count `ρ(T) = |R(T)| = |B_0(T)| + |B_1(T)|`. -/
noncomputable def rhoNum [Fintype V] (T : SimpleGraph V) : ℕ := (smallLeafBranchFinset T).card
lemma rhoNum_def [Fintype V] (T : SimpleGraph V) :
    rhoNum T = (smallLeafBranchFinset T).card := rfl
lemma smallLeafBranchSet_eq_union (T : SimpleGraph V) :
    smallLeafBranchSet T = branchEqSet T 0 ∪ branchEqSet T 1 := by
  ext b; simp only [mem_smallLeafBranchSet_iff, Set.mem_union, mem_branchEqSet_iff]
  constructor
  · rintro ⟨hb, hle⟩; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [hb, h]
  · rintro (⟨hb, h⟩ | ⟨hb, h⟩) <;> exact ⟨hb, by omega⟩
lemma disjoint_branchEqSet_zero_one (T : SimpleGraph V) :
    Disjoint (branchEqSet T 0) (branchEqSet T 1) := by
  rw [Set.disjoint_left]; intro b h0 h1; rw [mem_branchEqSet_iff] at h0 h1; omega
theorem rhoNum_eq_card_zero_add_one [Fintype V] (T : SimpleGraph V) :
    rhoNum T = (branchEqFinset T 0).card + (branchEqFinset T 1).card := by
  classical
  rw [rhoNum_def, ← Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro b h0 h1
    exact Set.disjoint_left.mp (disjoint_branchEqSet_zero_one T)
      (mem_branchEqFinset.mp h0) (mem_branchEqFinset.mp h1))]
  congr 1; rw [← Finset.coe_inj, Finset.coe_union, coe_smallLeafBranchFinset, coe_branchEqFinset,
    coe_branchEqFinset, smallLeafBranchSet_eq_union]
theorem branchNum_eq_rhoNum_add_card_ge_two [Fintype V] (T : SimpleGraph V) :
    branchNum T = rhoNum T + (branchGeFinset T 2).card := by
  classical
  rw [branchNum_def, rhoNum_def, ← Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro b h1 h2
    rw [mem_smallLeafBranchFinset, mem_smallLeafBranchSet_iff] at h1
    rw [mem_branchGeFinset, mem_branchGeSet_iff] at h2; omega)]
  congr 1; ext b
  simp only [T.mem_branchVertexFinset, Finset.mem_union, mem_smallLeafBranchFinset,
    mem_smallLeafBranchSet_iff, mem_branchGeFinset, mem_branchGeSet_iff, T.mem_branchVertexSet_iff]
  exact ⟨fun hb ↦ (le_or_gt (branchLeaves T b).ncard 1).elim
    (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩), fun h ↦ h.elim And.left And.left⟩
theorem branchNum_eq_card_zero_add_ge_one [Fintype V] (T : SimpleGraph V) :
    branchNum T = (branchEqFinset T 0).card + (branchGeFinset T 1).card := by
  classical
  rw [branchNum_def, ← Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro b h0 h1
    rw [mem_branchEqFinset, mem_branchEqSet_iff] at h0
    rw [mem_branchGeFinset, mem_branchGeSet_iff] at h1; omega)]
  congr 1; ext b
  simp only [T.mem_branchVertexFinset, Finset.mem_union, mem_branchEqFinset, mem_branchEqSet_iff,
    mem_branchGeFinset, mem_branchGeSet_iff, T.mem_branchVertexSet_iff]
  exact ⟨fun hb ↦ (Nat.eq_zero_or_pos (branchLeaves T b).ncard).elim
    (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩), fun h ↦ h.elim And.left And.left⟩
/-- Exterior degree-`2` vertices `W_ext(T)`: degree-`2` vertices lying on an endpath. -/
def extDegTwoSet (T : SimpleGraph V) : Set V :=
  {u ∈ degTwoSet T | ∃ (w l : V) (p : T.Walk w l), IsEndpath T p ∧ u ∈ p.support}
lemma extDegTwoSet_def (T : SimpleGraph V) : extDegTwoSet T =
    {u ∈ degTwoSet T | ∃ (w l : V) (p : T.Walk w l), IsEndpath T p ∧ u ∈ p.support} := rfl
@[simp, grind =] lemma mem_extDegTwoSet_iff {T : SimpleGraph V} {u : V} :
    u ∈ extDegTwoSet T ↔
      u ∈ degTwoSet T ∧ ∃ (w l : V) (p : T.Walk w l), IsEndpath T p ∧ u ∈ p.support := Iff.rfl
/-- Interior degree-`2` vertices `W_int(T) = W_2(T) \ W_ext(T)`. -/
def intDegTwoSet (T : SimpleGraph V) : Set V := degTwoSet T \ extDegTwoSet T
lemma intDegTwoSet_def (T : SimpleGraph V) : intDegTwoSet T = degTwoSet T \ extDegTwoSet T := rfl
@[simp, grind =] lemma mem_intDegTwoSet_iff {T : SimpleGraph V} {u : V} :
    u ∈ intDegTwoSet T ↔ u ∈ degTwoSet T ∧ u ∉ extDegTwoSet T := Iff.rfl
/-- On a finite vertex type, the `Finset` version of `extDegTwoSet T`. -/
noncomputable def extDegTwoFinset [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact (extDegTwoSet T).toFinset
@[simp] lemma coe_extDegTwoFinset [Fintype V] (T : SimpleGraph V) :
    (extDegTwoFinset T : Set V) = extDegTwoSet T := by classical simp [extDegTwoFinset]
@[simp, grind =] lemma mem_extDegTwoFinset [Fintype V] {T : SimpleGraph V} {u : V} :
    u ∈ extDegTwoFinset T ↔ u ∈ extDegTwoSet T := by classical simp [extDegTwoFinset]
/-- On a finite vertex type, the `Finset` version of `intDegTwoSet T`. -/
noncomputable def intDegTwoFinset [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact (intDegTwoSet T).toFinset
@[simp] lemma coe_intDegTwoFinset [Fintype V] (T : SimpleGraph V) :
    (intDegTwoFinset T : Set V) = intDegTwoSet T := by classical simp [intDegTwoFinset]
@[simp, grind =] lemma mem_intDegTwoFinset [Fintype V] {T : SimpleGraph V} {u : V} :
    u ∈ intDegTwoFinset T ↔ u ∈ intDegTwoSet T := by classical simp [intDegTwoFinset]
/-- The interior vertex set `B_0(T) ∪ B_1(T) ∪ W_int(T)` of `Int(T)`. -/
def interiorVerts (T : SimpleGraph V) : Set V := smallLeafBranchSet T ∪ intDegTwoSet T
lemma interiorVerts_def (T : SimpleGraph V) :
    interiorVerts T = smallLeafBranchSet T ∪ intDegTwoSet T := rfl
lemma interiorVerts_eq_branchEq_union (T : SimpleGraph V) :
    interiorVerts T = branchEqSet T 0 ∪ branchEqSet T 1 ∪ intDegTwoSet T := by
  rw [interiorVerts_def, smallLeafBranchSet_eq_union]
/-- The interior graph `Int(T)` induced on `B_0(T) ∪ B_1(T) ∪ W_int(T)`. -/
def interiorGraph (T : SimpleGraph V) : SimpleGraph ↥(interiorVerts T) :=
  T.induce (interiorVerts T)
lemma interiorGraph_def (T : SimpleGraph V) :
    interiorGraph T = T.induce (interiorVerts T) := rfl
/-- On a finite vertex type, the `Finset` version of `interiorVerts T`. -/
noncomputable def interiorFinset [Fintype V] (T : SimpleGraph V) : Finset V := by
  classical exact (interiorVerts T).toFinset
@[simp] lemma coe_interiorFinset [Fintype V] (T : SimpleGraph V) :
    (interiorFinset T : Set V) = interiorVerts T := by classical simp [interiorFinset]
@[simp, grind =] lemma mem_interiorFinset [Fintype V] {T : SimpleGraph V} {v : V} :
    v ∈ interiorFinset T ↔ v ∈ interiorVerts T := by classical simp [interiorFinset]
/-- The vertex set `V(T_b)` of the branch subtree `T_b` rooted at `b`. -/
def branchSubtreeVerts (T : SimpleGraph V) (b : V) : Set V :=
  {x | x = b ∨ ∃ l ∈ branchLeaves T b, ∃ p : T.Walk b l, p.IsPath ∧ x ∈ p.support}
lemma branchSubtreeVerts_def (T : SimpleGraph V) (b : V) : branchSubtreeVerts T b =
    {x | x = b ∨ ∃ l ∈ branchLeaves T b, ∃ p : T.Walk b l, p.IsPath ∧ x ∈ p.support} := rfl
@[simp, grind =] lemma mem_branchSubtreeVerts_iff {T : SimpleGraph V} {b x : V} :
    x ∈ branchSubtreeVerts T b ↔
      x = b ∨ ∃ l ∈ branchLeaves T b, ∃ p : T.Walk b l, p.IsPath ∧ x ∈ p.support := Iff.rfl
lemma mem_branchSubtreeVerts_self (T : SimpleGraph V) (b : V) :
    b ∈ branchSubtreeVerts T b := Or.inl rfl
/-- The branch subtree `T_b` induced on `{b}` and all `b–l` endpaths for `l ∈ L(b)`. -/
def branchSubtree (T : SimpleGraph V) (b : V) : SimpleGraph ↥(branchSubtreeVerts T b) :=
  T.induce (branchSubtreeVerts T b)
lemma branchSubtree_def (T : SimpleGraph V) (b : V) :
    branchSubtree T b = T.induce (branchSubtreeVerts T b) := rfl
/-- On a finite vertex type, the `Finset` version of `branchSubtreeVerts T b`. -/
noncomputable def branchSubtreeFinset [Fintype V] (T : SimpleGraph V) (b : V) : Finset V := by
  classical exact (branchSubtreeVerts T b).toFinset
@[simp] lemma coe_branchSubtreeFinset [Fintype V] (T : SimpleGraph V) (b : V) :
    (branchSubtreeFinset T b : Set V) = branchSubtreeVerts T b := by
  classical simp [branchSubtreeFinset]
@[simp, grind =] lemma mem_branchSubtreeFinset [Fintype V] {T : SimpleGraph V} {b x : V} :
    x ∈ branchSubtreeFinset T b ↔ x ∈ branchSubtreeVerts T b := by
  classical simp [branchSubtreeFinset]

private lemma notMem_tail_dropUntil_of_mem_takeUntil [DecidableEq V] {T : SimpleGraph V}
    {a b x z : V} {p : T.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support)
    (hz1 : z ∈ (p.takeUntil x hx).support) (hz2 : z ∈ (p.dropUntil x hx).support.tail) :
    False := by
  have hnd := hp.support_nodup
  rw [← p.take_spec hx, Walk.support_append, List.nodup_append] at hnd
  exact hnd.2.2 z hz1 z hz2 rfl

/-- A degree-`2` vertex belongs to `W_ext(T)` iff it starts an endpath to some leaf. -/
theorem mem_extDegTwoSet_iff_exists_endpath_from {T : SimpleGraph V} {u : V} :
    u ∈ extDegTwoSet T ↔ u ∈ degTwoSet T ∧ ∃ (l : V) (p : T.Walk u l), IsEndpath T p := by
  classical
  refine ⟨?_, fun ⟨hu, l, p, hp⟩ ↦ ⟨hu, u, l, p, hp, p.start_mem_support⟩⟩
  rintro ⟨hu, w, l, p, ⟨hp, hl, hdeg⟩, hup⟩
  refine ⟨hu, l, p.dropUntil u hup, hp.dropUntil hup, hl, fun x hx hxu hxl ↦ ?_⟩
  refine hdeg x (p.support_dropUntil_subset_support hup hx) ?_ hxl
  rintro rfl
  have hxt : x ∈ (p.dropUntil u hup).support.tail :=
    (List.mem_cons.mp (Walk.cons_tail_support (p.dropUntil u hup) ▸ hx)).resolve_left hxu
  exact notMem_tail_dropUntil_of_mem_takeUntil hp hup (p.takeUntil u hup).start_mem_support hxt

/-- In a tree with at least one branch vertex, `u ∈ W_ext(T)` iff `u ∈ W_2(T)` and `u` lies on
a `b–l` endpath for some `b ∈ B(T)` and `l ∈ L(b)`. -/
theorem IsTree.mem_extDegTwoSet_iff_exists_branchLeaf_path {T : SimpleGraph V} (hT : T.IsTree)
    (hb₀ : T.branchVertexSet.Nonempty) {u : V} :
    u ∈ extDegTwoSet T ↔
      u ∈ degTwoSet T ∧ ∃ b ∈ T.branchVertexSet, ∃ l ∈ branchLeaves T b,
        ∃ p : T.Walk b l, p.IsPath ∧ u ∈ p.support := by
  refine ⟨fun huext ↦ ?_, fun ⟨hu, b, _, l, hbl, p, hp, hup⟩ ↦
    ⟨hu, b, l, p, IsTree.isEndpath_of_mem_branchLeaves hT hbl hp, hup⟩⟩
  obtain ⟨hu, l, q, hq⟩ := mem_extDegTwoSet_iff_exists_endpath_from.mp huext
  have hl : l ∈ T.leafSet := T.mem_leafSet_iff.mpr hq.2.1
  obtain ⟨b, hb, hbl⟩ := IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hl
  have hbl' := hbl; obtain ⟨_, p, hp⟩ := hbl'
  have hnu : u ≠ l := fun h ↦ Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T) (h ▸ hu) hl
  have hnb : b ≠ l := fun h ↦ (T.mem_branchVertexSet_iff.mp hb).not_isLeaf (h ▸ hq.2.1)
  rcases mem_support_or_mem_support_of_endpaths_to_leaf hq.2.1 hq.1 hp.1 hnu hnb hq.2.2 hp.2.2 with
    humem | hbmem
  · exact ⟨hu, b, hb, l, hbl, p, hp.1, humem⟩
  · have hbu : b ≠ u :=
      fun h ↦ Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) (h ▸ hu) hb
    exact absurd (hq.2.2 b hbmem hbu hnb)
      (Set.disjoint_right.mp (disjoint_degTwoSet_branchVertexSet T) hb)

/-- If two branch-to-leaf endpaths in a tree share a non-root vertex `x`, they end at the same
leaf. -/
private lemma eq_leaf_of_internal_endpaths {T : SimpleGraph V} (hT : T.IsTree)
    {b₁ b₂ l₁ l₂ x : V} (hb₁ : b₁ ∈ T.branchVertexSet)
    (hl₁ : l₁ ∈ branchLeaves T b₁) (hl₂ : l₂ ∈ branchLeaves T b₂)
    {p₁ : T.Walk b₁ l₁} {p₂ : T.Walk b₂ l₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hx₁ : x ∈ p₁.support) (hx₂ : x ∈ p₂.support) (hxb₁ : x ≠ b₁) (hxb₂ : x ≠ b₂) :
    l₁ = l₂ := by
  classical
  have he₁ := IsTree.isEndpath_of_mem_branchLeaves hT hl₁ hp₁
  have he₂ := IsTree.isEndpath_of_mem_branchLeaves hT hl₂ hp₂
  by_cases hxl₁ : x = l₁
  · subst hxl₁; by_contra hne
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (he₂.2.2 x hx₂ hxb₂ hne) (T.mem_leafSet_iff.mpr he₁.2.1)
  by_cases hxl₂ : x = l₂
  · subst hxl₂; by_contra hne
    exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
      (he₁.2.2 x hx₁ hxb₁ (Ne.symm hne)) (T.mem_leafSet_iff.mpr he₂.2.1)
  have hxdeg : x ∈ degTwoSet T := he₁.2.2 x hx₁ hxb₁ hxl₁
  let q₁ := p₁.takeUntil x hx₁; let r₁ := p₁.dropUntil x hx₁
  let q₂ := p₂.takeUntil x hx₂; let r₂ := p₂.dropUntil x hx₂
  have hnr₁ : ¬ r₁.Nil := Walk.not_nil_of_ne hxl₁
  have hnr₂ : ¬ r₂.Nil := Walk.not_nil_of_ne hxl₂
  have hnq₁ : ¬ q₁.reverse.Nil := Walk.not_nil_of_ne hxb₁
  have hq₁p : q₁.reverse.IsPath := (hp₁.takeUntil hx₁).reverse
  have hr₁p : r₁.IsPath := hp₁.dropUntil hx₁
  have hr₂p : r₂.IsPath := hp₂.dropUntil hx₂
  have hne_qr : q₁.reverse.snd ≠ r₁.snd := fun heq ↦
    notMem_tail_dropUntil_of_mem_takeUntil hp₁ hx₁
      (List.mem_reverse.mp (Walk.support_reverse q₁ ▸
        List.mem_of_mem_tail (q₁.reverse.snd_mem_tail_support hnq₁)))
      (heq ▸ r₁.snd_mem_tail_support hnr₁)
  have mem_r1 : ∀ {z}, z ∈ r₁.support.tail → z ∈ p₁.support := fun hz ↦
    p₁.support_dropUntil_subset_support hx₁ (List.mem_of_mem_tail hz)
  have mem_r2 : ∀ {z}, z ∈ r₂.support.tail → z ∈ p₂.support := fun hz ↦
    p₂.support_dropUntil_subset_support hx₂ (List.mem_of_mem_tail hz)
  have mem_q1 : ∀ {z}, z ∈ q₁.reverse.support.tail → z ∈ p₁.support := fun hz ↦
    p₁.support_takeUntil_subset_support hx₁
      (List.mem_reverse.mp (Walk.support_reverse q₁ ▸ List.mem_of_mem_tail hz))
  have hb₁_not : b₁ ∉ r₁.support.tail := fun hm ↦
    notMem_tail_dropUntil_of_mem_takeUntil hp₁ hx₁ q₁.start_mem_support hm
  have hb₂_not : b₂ ∉ r₂.support.tail := fun hm ↦
    notMem_tail_dropUntil_of_mem_takeUntil hp₂ hx₂ q₂.start_mem_support hm
  have hl₁_not : l₁ ∉ q₁.reverse.support.tail := fun hm ↦
    notMem_tail_dropUntil_of_mem_takeUntil hp₁ hx₁
      (List.mem_reverse.mp (Walk.support_reverse q₁ ▸ List.mem_of_mem_tail hm))
      ((List.mem_cons.mp (Walk.cons_tail_support r₁ ▸ r₁.end_mem_support)).resolve_left
        (Ne.symm hxl₁))
  by_cases hcase : r₂.snd = q₁.reverse.snd
  · rcases degTwo_walk_prefix_tail hq₁p hr₂p hnq₁ hnr₂ hcase.symm
      (fun z hz hzb ↦ he₁.2.2 z (mem_q1 hz) hzb fun h ↦ hl₁_not (by subst h; exact hz))
      (fun z hz hzl ↦ he₂.2.2 z (mem_r2 hz) (fun h ↦ hb₂_not (by subst h; exact hz)) hzl) with
      hb1m | hl2m
    · have hnb : b₁ ≠ l₂ := fun h ↦ (T.mem_branchVertexSet_iff.mp hb₁).not_isLeaf (h ▸ he₂.2.1)
      exact False.elim (Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
        (he₂.2.2 b₁ (mem_r2 hb1m) (fun h ↦ hb₂_not (h ▸ hb1m)) hnb) hb₁)
    · have hnb : l₂ ≠ b₁ := fun h ↦ (T.mem_branchVertexSet_iff.mp hb₁).not_isLeaf (h.symm ▸ he₂.2.1)
      exact False.elim (Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
        (he₁.2.2 l₂ (mem_q1 hl2m) hnb fun h ↦ hl₁_not (h ▸ hl2m)) (T.mem_leafSet_iff.mpr he₂.2.1))
  · have hr12 : r₁.snd = r₂.snd := eq_of_mem_degTwoSet_of_ne hxdeg (q₁.reverse.adj_snd hnq₁)
      (r₁.adj_snd hnr₁) (r₂.adj_snd hnr₂) hne_qr.symm hcase
    rcases degTwo_walk_prefix_tail hr₁p hr₂p hnr₁ hnr₂ hr12
      (fun z hz hzl ↦ he₁.2.2 z (mem_r1 hz) (fun h ↦ hb₁_not (by subst h; exact hz)) hzl)
      (fun z hz hzl ↦ he₂.2.2 z (mem_r2 hz) (fun h ↦ hb₂_not (by subst h; exact hz)) hzl) with
      hl1m | hl2m
    · by_contra hne
      exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
        (he₂.2.2 l₁ (mem_r2 hl1m) (fun h ↦ hb₂_not (h ▸ hl1m)) hne)
        (T.mem_leafSet_iff.mpr he₁.2.1)
    · by_contra hne
      exact Set.disjoint_left.mp (disjoint_degTwoSet_leafSet T)
        (he₁.2.2 l₂ (mem_r1 hl2m) (fun h ↦ hb₁_not (h ▸ hl2m)) (Ne.symm hne))
        (T.mem_leafSet_iff.mpr he₂.2.1)

/-- Distinct branch vertices in a tree have vertex-disjoint branch subtrees. -/
theorem IsTree.disjoint_branchSubtreeVerts {T : SimpleGraph V} (hT : T.IsTree) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ T.branchVertexSet) (hb₂ : b₂ ∈ T.branchVertexSet) (hne : b₁ ≠ b₂) :
    Disjoint (branchSubtreeVerts T b₁) (branchSubtreeVerts T b₂) := by
  have not_on_other : ∀ {a b x : V}, a ∈ T.branchVertexSet → a ≠ b →
      (∃ l ∈ branchLeaves T b, ∃ p : T.Walk b l, p.IsPath ∧ x ∈ p.support) → x ≠ a := by
    rintro a b x ha hab ⟨l, hl, p, hp, hxp⟩ rfl
    have he := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
    have hnl : x ≠ l := fun h ↦ (T.mem_branchVertexSet_iff.mp ha).not_isLeaf (h ▸ he.2.1)
    exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T) (he.2.2 x hxp hab hnl) ha
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases hx₁ with rfl | h1
  · exact hx₂.elim (fun h ↦ hne h) fun h2 ↦ not_on_other hb₁ hne h2 rfl
  · rcases hx₂ with rfl | h2
    · exact not_on_other hb₂ hne.symm h1 rfl
    · obtain ⟨l₁, hl₁, p₁, hp₁, hxp₁⟩ := h1; obtain ⟨l₂, hl₂, p₂, hp₂, hxp₂⟩ := h2
      by_cases hxb₁ : x = b₁
      · exact not_on_other hb₁ hne ⟨l₂, hl₂, p₂, hp₂, hxp₂⟩ hxb₁
      by_cases hxb₂ : x = b₂
      · exact not_on_other hb₂ hne.symm ⟨l₁, hl₁, p₁, hp₁, hxp₁⟩ hxb₂
      have heq := eq_leaf_of_internal_endpaths hT hb₁ hl₁ hl₂ hp₁ hp₂ hxp₁ hxp₂ hxb₁ hxb₂
      exact hne (unique_branchVertex_of_mem_branchLeaves hb₁ hb₂ hl₁ (heq ▸ hl₂))

/-- Each branch subtree `T_b` of a tree `T` is itself a tree. -/
theorem IsTree.isTree_branchSubtree {T : SimpleGraph V} (hT : T.IsTree) (b : V) :
    (branchSubtree T b).IsTree := by
  classical
  have : Nonempty ↥(branchSubtreeVerts T b) := ⟨⟨b, mem_branchSubtreeVerts_self T b⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce _⟩
  suffices hroot : ∀ z : ↥(branchSubtreeVerts T b),
      (branchSubtree T b).Reachable ⟨b, mem_branchSubtreeVerts_self T b⟩ z from
    (hroot x).symm.trans (hroot y)
  rintro ⟨z, rfl | ⟨l, hl, p, hp, hzp⟩⟩
  · exact Reachable.refl _
  · exact ⟨Walk.induce (branchSubtreeVerts T b) (p.takeUntil z hzp) fun _ hw ↦
      Or.inr ⟨l, hl, p, hp, p.support_takeUntil_subset_support hzp hw⟩⟩

/-- Each branch subtree `T_b` of a tree `T` rooted at a branch vertex `b` is starlike (a tree with
at most one branch vertex). -/
theorem IsTree.isStarlike_branchSubtree {T : SimpleGraph V} (hT : T.IsTree) {b : V}
    (hb : b ∈ T.branchVertexSet) : (branchSubtree T b).IsStarlike := by
  refine ⟨IsTree.isTree_branchSubtree hT b, fun x hx y hy ↦ Subtype.ext ?_⟩
  have hsub : ∀ z ∈ (branchSubtree T b).branchVertexSet, z.1 = b := by
    rintro ⟨z, rfl | ⟨l, hl, p, hp, hzp⟩⟩ hzbr
    · rfl
    · obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ :=
        (branchSubtree T b).mem_branchVertexSet_iff.mp hzbr
      have hzT : T.IsBranchVertex z := ⟨u₁.1, u₂.1, u₃.1, h1, h2, h3,
        Subtype.coe_ne_coe.mpr h12, Subtype.coe_ne_coe.mpr h13, Subtype.coe_ne_coe.mpr h23⟩
      by_contra hzb
      have he := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
      by_cases hzl : z = l
      · exact hzT.not_isLeaf (hzl ▸ he.2.1)
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
          (he.2.2 z hzp hzb hzl) (T.mem_branchVertexSet_iff.mpr hzT)
  exact (hsub x hx).trans (hsub y hy).symm

/-- For every branch vertex `b` in a finite tree, `|V(T_b)| = 1 + ∑ l ∈ L(b), dist_T(b, l)`. -/
theorem IsTree.card_branchSubtreeFinset_eq_one_add_sum_dist [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {b : V} (hb : b ∈ T.branchVertexSet) :
    (branchSubtreeFinset T b).card = 1 + ∑ l ∈ branchLeavesFinset T b, T.dist b l := by
  classical
  let pathOf (l : V) : T.Walk b l := (hT.connected.exists_isPath b l).choose
  have hpathOf : ∀ l, (pathOf l).IsPath := fun l ↦ (hT.connected.exists_isPath b l).choose_spec
  let tailSet (l : V) : Finset V := (pathOf l).support.tail.toFinset
  have hmem_tail : ∀ l x, x ∈ tailSet l ↔ x ∈ (pathOf l).support ∧ x ≠ b := fun l x ↦ by
    simp only [tailSet, List.mem_toFinset]
    refine ⟨fun hx ↦ ⟨Walk.cons_tail_support (pathOf l) ▸ List.mem_cons_of_mem b hx,
      fun h ↦ start_notMem_tail_support_of_isPath (hpathOf l) (h ▸ hx)⟩, fun ⟨hx, hxb⟩ ↦ ?_⟩
    rw [← Walk.cons_tail_support (pathOf l)] at hx
    exact (List.mem_cons.mp hx).resolve_left hxb
  have hcard_tail : ∀ l, (tailSet l).card = T.dist b l := fun l ↦ by
    have hnd : (pathOf l).support.tail.Nodup := by
      have h := (hpathOf l).support_nodup; rw [← Walk.cons_tail_support (pathOf l)] at h
      exact (List.nodup_cons.mp h).2
    rw [List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel, hT.dist_eq_length_of_isPath (hpathOf l)]
  have hbi : (branchLeavesFinset T b).biUnion tailSet = (branchSubtreeFinset T b).erase b := by
    ext x; simp only [Finset.mem_biUnion, mem_branchLeavesFinset, hmem_tail, Finset.mem_erase,
      mem_branchSubtreeFinset, mem_branchSubtreeVerts_iff]
    refine ⟨fun ⟨l, hl, hx, hxb⟩ ↦ ⟨hxb, Or.inr ⟨l, hl, pathOf l, hpathOf l, hx⟩⟩, ?_⟩
    rintro ⟨hxb, rfl | ⟨l, hl, p, hp, hxp⟩⟩
    · exact absurd rfl hxb
    · have hp_eq : p = pathOf l := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path b l).elim ⟨p, hp⟩ ⟨pathOf l, hpathOf l⟩)
      exact ⟨l, hl, hp_eq ▸ hxp, hxb⟩
  have hdisj : Set.PairwiseDisjoint (branchLeavesFinset T b : Set V) tailSet :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [hmem_tail] at hx₁ hx₂
      exact hne (eq_leaf_of_internal_endpaths hT hb (mem_branchLeavesFinset.mp hl₁)
        (mem_branchLeavesFinset.mp hl₂) (hpathOf l₁) (hpathOf l₂) hx₁.1 hx₂.1 hx₁.2 hx₂.2)
  have hsum : ((branchSubtreeFinset T b).erase b).card =
      ∑ l ∈ branchLeavesFinset T b, T.dist b l := by
    rw [← hbi, Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl fun l _ ↦ hcard_tail l
  rw [← Finset.card_erase_add_one (mem_branchSubtreeFinset.mpr (mem_branchSubtreeVerts_self T b)),
    hsum, add_comm]

/-- In a finite tree with at least one branch vertex, every vertex belongs either to
`branchSubtreeVerts T b \ {b}` for some `b ∈ B_{>=1}(T)`, to `B(T)`, or to `W_int(T)`. -/
theorem IsTree.vertex_partition_of_branchVertexSet_nonempty [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb₀ : T.branchVertexSet.Nonempty) (v : V) :
    (∃ b ∈ branchGeSet T 1, v ∈ branchSubtreeVerts T b \ {b}) ∨
      v ∈ T.branchVertexSet ∨ v ∈ intDegTwoSet T := by
  classical
  by_cases hbv : v ∈ T.branchVertexSet
  · exact Or.inr (Or.inl hbv)
  by_cases hlv : v ∈ T.leafSet
  · obtain ⟨b, hb, hbl⟩ := IsTree.exists_endpath_mem_branchLeaves_of_isLeaf hT hb₀ hlv
    have hbl' := hbl; obtain ⟨_, p, hp⟩ := hbl'
    have hpos : 1 ≤ (branchLeaves T b).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hbl⟩)
    exact Or.inl ⟨b, ⟨hb, hpos⟩, Or.inr ⟨v, hbl, p, hp.1, p.end_mem_support⟩, fun h ↦ hbv (h ▸ hb)⟩
  · have hnt : Nontrivial V := let ⟨b₀, hb₀'⟩ := hb₀; ⟨⟨v, b₀, fun h ↦ hbv (h ▸ hb₀')⟩⟩
    have hvdeg : v ∈ degTwoSet T :=
      (mem_degTwoSet_iff_not_isLeaf_not_isBranchVertex hT.connected).mpr ⟨hlv, hbv⟩
    by_cases hvext : v ∈ extDegTwoSet T
    · obtain ⟨_, b, hb, l, hbl, p, hp, hvp⟩ :=
        (IsTree.mem_extDegTwoSet_iff_exists_branchLeaf_path hT hb₀).mp hvext
      have hpos : 1 ≤ (branchLeaves T b).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨l, hbl⟩)
      exact Or.inl ⟨b, ⟨hb, hpos⟩, Or.inr ⟨l, hbl, p, hp, hvp⟩, fun h ↦ hbv (h ▸ hb)⟩
    · exact Or.inr (Or.inr ⟨hvdeg, hvext⟩)

/-- Vertex-partition cardinality identity for any finite tree with at least one branch vertex:
`∑ b ∈ B_{>=1}(T), (|V(T_b)| - 1) + b(T) + |W_int(T)| = |V(T)|`. -/
theorem IsTree.sum_card_branchSubtreeFinset_sub_one_add [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hb₀ : T.branchVertexSet.Nonempty) :
    (∑ b ∈ branchGeFinset T 1, ((branchSubtreeFinset T b).card - 1)) +
      branchNum T + (intDegTwoFinset T).card = Fintype.card V := by
  classical
  let S (b : V) : Finset V := (branchSubtreeFinset T b).erase b
  let B₁ := branchGeFinset T 1
  have hS_disj : Set.PairwiseDisjoint (B₁ : Set V) S :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_erase, mem_branchSubtreeFinset] at hx₁ hx₂
      exact Set.disjoint_left.mp (IsTree.disjoint_branchSubtreeVerts hT
        (mem_branchGeFinset.mp hb₁).1 (mem_branchGeFinset.mp hb₂).1 hne) hx₁.2 hx₂.2
  have hS_not_branch : ∀ b ∈ B₁, ∀ x ∈ S b, x ∉ T.branchVertexFinset := fun b _ x hx hxb ↦ by
    rw [Finset.mem_erase, mem_branchSubtreeFinset, mem_branchSubtreeVerts_iff] at hx
    rcases hx.2 with rfl | ⟨l, hl, p, hp, hxp⟩
    · exact hx.1 rfl
    · have he := IsTree.isEndpath_of_mem_branchLeaves hT hl hp
      have hxb' := T.mem_branchVertexFinset.mp hxb
      by_cases hxl : x = l
      · exact hxb'.not_isLeaf (hxl ▸ he.2.1)
      · exact Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
          (he.2.2 x hxp hx.1 hxl) (T.mem_branchVertexSet_iff.mpr hxb')
  have hS_not_int : ∀ b ∈ B₁, ∀ x ∈ S b, x ∉ intDegTwoFinset T := fun b _ x hx hxi ↦ by
    rw [Finset.mem_erase, mem_branchSubtreeFinset, mem_branchSubtreeVerts_iff] at hx
    rw [mem_intDegTwoFinset, mem_intDegTwoSet_iff] at hxi
    rcases hx.2 with rfl | ⟨l, hl, p, hp, hxp⟩
    · exact hx.1 rfl
    · exact hxi.2 ⟨hxi.1, b, l, p, IsTree.isEndpath_of_mem_branchLeaves hT hl hp, hxp⟩
  have hdisj1 : Disjoint (B₁.biUnion S) T.branchVertexFinset := Finset.disjoint_left.mpr fun x hx ↦
    let ⟨b, hb, hxs⟩ := Finset.mem_biUnion.mp hx; hS_not_branch b hb x hxs
  have hdisj2 : Disjoint (B₁.biUnion S ∪ T.branchVertexFinset) (intDegTwoFinset T) :=
    Finset.disjoint_left.mpr fun x hx hxi ↦ (Finset.mem_union.mp hx).elim
      (fun hx1 ↦ let ⟨b, hb, hxs⟩ := Finset.mem_biUnion.mp hx1; hS_not_int b hb x hxs hxi)
      (fun hx2 ↦ Set.disjoint_left.mp (disjoint_degTwoSet_branchVertexSet T)
        (mem_intDegTwoFinset.mp hxi).1 (T.mem_branchVertexFinset.mp hx2))
  have huniv : B₁.biUnion S ∪ T.branchVertexFinset ∪ intDegTwoFinset T = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro v
    rcases IsTree.vertex_partition_of_branchVertexSet_nonempty hT hb₀ v with
      ⟨b, hb, hvs, hvb⟩ | hbv | hiv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨b, mem_branchGeFinset.mpr hb,
          Finset.mem_erase.mpr ⟨hvb, mem_branchSubtreeFinset.mpr hvs⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (T.mem_branchVertexFinset.mpr hbv))
    · exact Finset.mem_union_right _ (mem_intDegTwoFinset.mpr hiv)
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hS_disj] at hcard
  have hsum_eq : ∑ b ∈ B₁, (S b).card =
      ∑ b ∈ branchGeFinset T 1, ((branchSubtreeFinset T b).card - 1) :=
    Finset.sum_congr rfl fun b _ ↦
      Finset.card_erase_of_mem (mem_branchSubtreeFinset.mpr (mem_branchSubtreeVerts_self T b))
  rwa [hsum_eq, ← branchNum_def] at hcard

/-- The maximum distance `M_b` from `b` to any attached leaf in `L(b)` (`0` if `L(b) = ∅`). -/
noncomputable def maxLeafVal [Fintype V] (T : SimpleGraph V) (b : V) : ℕ :=
  (branchLeavesFinset T b).sup (T.dist b)
lemma maxLeafVal_def [Fintype V] (T : SimpleGraph V) (b : V) :
    maxLeafVal T b = (branchLeavesFinset T b).sup (T.dist b) := rfl
/-- The sum `S_b = ∑ l ∈ L(b), dist_T(b, l)` of distances from `b` to its attached leaves. -/
noncomputable def sumLeafVal [Fintype V] (T : SimpleGraph V) (b : V) : ℕ :=
  ∑ l ∈ branchLeavesFinset T b, T.dist b l
lemma sumLeafVal_def [Fintype V] (T : SimpleGraph V) (b : V) :
    sumLeafVal T b = ∑ l ∈ branchLeavesFinset T b, T.dist b l := rfl
/-- The **loss** `ℓ_b = S_b - M_b` at branch vertex `b`. -/
noncomputable def lossVal [Fintype V] (T : SimpleGraph V) (b : V) : ℕ :=
  sumLeafVal T b - maxLeafVal T b
lemma lossVal_def [Fintype V] (T : SimpleGraph V) (b : V) :
    lossVal T b = sumLeafVal T b - maxLeafVal T b := rfl

lemma le_maxLeafVal_of_mem [Fintype V] {T : SimpleGraph V} {b l : V}
    (hl : l ∈ branchLeavesFinset T b) : T.dist b l ≤ maxLeafVal T b := Finset.le_sup hl
theorem exists_mem_dist_eq_maxLeafVal [Fintype V] {T : SimpleGraph V} {b : V}
    (hne : (branchLeavesFinset T b).Nonempty) :
    ∃ l ∈ branchLeavesFinset T b, T.dist b l = maxLeafVal T b := by
  simpa [maxLeafVal_def] using Finset.sup_mem_of_nonempty (f := T.dist b) hne
theorem maxLeafVal_le_sumLeafVal [Fintype V] (T : SimpleGraph V) (b : V) :
    maxLeafVal T b ≤ sumLeafVal T b := by
  by_cases hne : (branchLeavesFinset T b).Nonempty
  · obtain ⟨l, hl, hdist⟩ := exists_mem_dist_eq_maxLeafVal hne
    rw [← hdist, sumLeafVal_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [maxLeafVal_def, sumLeafVal_def, hne]
theorem maxLeafVal_add_lossVal_eq_sumLeafVal [Fintype V] (T : SimpleGraph V) (b : V) :
    maxLeafVal T b + lossVal T b = sumLeafVal T b := by
  rw [lossVal_def]; have := maxLeafVal_le_sumLeafVal T b; omega
theorem IsTree.card_branchSubtreeFinset_eq_sumLeafVal_add_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {b : V} (hb : b ∈ T.branchVertexSet) :
    (branchSubtreeFinset T b).card = sumLeafVal T b + 1 := by
  rw [IsTree.card_branchSubtreeFinset_eq_one_add_sum_dist hT hb, sumLeafVal_def, add_comm]

/-- Positive nontrivial witness: on `starGraph (0 : Fin 4)`, placing strength `1` on the three
leaves `1, 2, 3` gives a bn-independent broadcast of weight `3`, and `0` is a branch vertex. -/
theorem exists_isBnIndep_starGraph_four :
    ∃ f : Fin 4 → ℕ, IsBnIndep (starGraph (0 : Fin 4)) f ∧ broadcastWeight f = 3 ∧
      (0 : Fin 4) ∈ (starGraph (0 : Fin 4)).branchVertexSet := by
  let T := starGraph (0 : Fin 4); let f : Fin 4 → ℕ := fun i ↦ if i = 0 then 0 else 1
  have hbc : IsBroadcast T f :=
    isBroadcast_of_le_one_of_connected (isTree_starGraph (0 : Fin 4)).connected fun i ↦ by
      dsimp only [f]; split_ifs <;> omega
  have hbn : IsBnIndep T f := by
    refine ⟨hbc, fun u hu v hv huv x ⟨hxu, hxv⟩ ↦ ?_⟩
    have hu' : u ≠ 0 := by intro h; simp [f, h] at hu
    have hv' : v ≠ 0 := by intro h; simp [f, h] at hv
    have hfu : f u = 1 := by simp [f, hu']
    have hfv : f v = 1 := by simp [f, hv']
    have hxu' : T.edist x u ≤ 1 := by simpa [mem_fNeighborhood_iff, hfu] using hxu
    have hxv' : T.edist x v ≤ 1 := by simpa [mem_fNeighborhood_iff, hfv] using hxv
    have hne_u : x ≠ u := by
      rintro rfl; rcases T.edist_le_one_iff_adj_or_eq.mp hxv' with hadj | heq
      · rw [starGraph_adj] at hadj; exact hadj.2.elim hu' hv'
      · exact huv heq
    have hne_v : x ≠ v := by
      rintro rfl; rcases T.edist_le_one_iff_adj_or_eq.mp hxu' with hadj | heq
      · rw [starGraph_adj] at hadj; exact hadj.2.elim hv' hu'
      · exact huv heq.symm
    exact ⟨by simp [mem_fBoundary_iff, hfu, le_antisymm hxu'
        (Order.one_le_iff_pos.mpr (T.edist_pos_of_ne hne_u))],
      by simp [mem_fBoundary_iff, hfv, le_antisymm hxv'
        (Order.one_le_iff_pos.mpr (T.edist_pos_of_ne hne_v))]⟩
  exact ⟨f, hbn, by decide, T.mem_branchVertexSet_iff.mpr
    ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Negative witness: on `starGraph (0 : Fin 4)`, placing strength `1` on adjacent vertices `0`
and `1` fails boundary independence (`0` lies in the interior of `N_f(0)`). -/
theorem exists_not_isBnIndep_starGraph_four :
    ∃ f : Fin 4 → ℕ, ¬ IsBnIndep (starGraph (0 : Fin 4)) f := by
  let T := starGraph (0 : Fin 4)
  let f : Fin 4 → ℕ := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
  refine ⟨f, fun ⟨_, hbn⟩ ↦ ?_⟩
  have h1 : T.edist 0 1 ≤ 1 := T.edist_le_one_iff_adj_or_eq.mpr (Or.inl (by decide))
  have hmem := hbn 0 (by simp [f]) 1 (by simp [f]) (by decide)
    ⟨show (0 : Fin 4) ∈ fNeighborhood T f 0 by simp [mem_fNeighborhood_iff, f],
     show (0 : Fin 4) ∈ fNeighborhood T f 1 by simpa [mem_fNeighborhood_iff, f] using h1⟩
  have h0 : T.edist 0 0 = 1 := by simpa [mem_fBoundary_iff, f] using hmem.1
  simp at h0

end TreeDefs

end Papers.arxiv_2105_02312
