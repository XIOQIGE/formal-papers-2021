module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Core definitions for faster 3-coloring of small-diameter graphs

This module introduces the mathematical objects, graph-theoretic notation, reduction rules, layer
structures, target-graph families, and canonical Turing-machine encodings used throughout the
formalization of Dębski, Piecyk, and Rzążewski, *Faster 3-coloring of small-diameter graphs*
(`arXiv:2104.13860`).

## Main definitions

* `Papers.arxiv_2104_13860.LoopGraph`: graphs with possible self-loops (for `List H-Coloring`),
  isomorphisms, properties `(P1)`–`(P3)`, the family `InFamilyH` ($\mathcal{H}$), and canonical
  cycles and paths (`cycleLoopGraph`, `pathLoopGraph`, `oneLoopPathGraph`, `twoLoopPathGraph`).
* `Papers.arxiv_2104_13860.IsListHomomorphism`, `HasListHomomorphism`, `HasListColoring`:
  list homomorphisms from a simple graph `G` to a loop graph `H`, shown equivalent to
  `HasListColoring` for `H = K3`.
* `Papers.arxiv_2104_13860.openNeighborhood`, `closedNeighborhood`, `closedBall`, `openBall`,
  `setOpenNeighborhood`, `setClosedNeighborhood`, `Dominates`: Section 2 neighborhood and
  domination notation.
* `Papers.arxiv_2104_13860.IsReducedH`, `layerOne`, `layerTwo`, `layerHigh`: reduced instances
  and layer structure $(V_1, V_2, V_{\ge 3})$.
* `Papers.arxiv_2104_13860.ListNatColoringInstance`, `TwoListColoring`: arbitrary-color
  2-list coloring instances for Edwards' theorem (`thm:edwards`).
* `Papers.arxiv_2104_13860.FinListGraph`, `encFinListGraph`, `ListHColoringDiamLe`,
  `ListHColoringDiamEq`, `ListThreeColoringDiamLe`, `ListThreeColoringDiamEq`: canonical
  indexed instances and decision problems for small-diameter `List H-Coloring` and
  `List 3-Coloring`.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Graphs with possible self-loops (`List H-Coloring`) -/

/-- A graph whose edges form a symmetric relation, allowing self-loops. -/
@[ext]
structure LoopGraph (V : Type*) where
  /-- Adjacency relation (loops `Adj v v` are permitted). -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : Std.Symm Adj

namespace LoopGraph

variable {V W : Type*}

/-- Symmetry helper for `LoopGraph.Adj`. -/
theorem adj_symm {H : LoopGraph V} {u v : V} (h : H.Adj u v) : H.Adj v u :=
  H.symm.symm u v h

/-- Embed a simple graph as a loopless `LoopGraph`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : LoopGraph V where
  Adj := G.Adj
  symm := G.symm

@[simp]
theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := Iff.rfl

/-- The underlying loopless simple graph of a `LoopGraph`. -/
@[expose] def toSimpleGraph (H : LoopGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ H.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, H.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem toSimpleGraph_adj (H : LoopGraph V) (u v : V) :
    H.toSimpleGraph.Adj u v ↔ u ≠ v ∧ H.Adj u v := Iff.rfl

/-- A `LoopGraph` is connected iff its underlying simple graph is connected. -/
def Connected (H : LoopGraph V) : Prop :=
  H.toSimpleGraph.Connected

/-- Characterization of `LoopGraph.Connected`. -/
theorem connected_iff {H : LoopGraph V} : H.Connected ↔ H.toSimpleGraph.Connected := Iff.rfl

/-- Shortest-path extended distance in a `LoopGraph` (computed in its underlying simple graph). -/
noncomputable def edist (H : LoopGraph V) (u v : V) : ℕ∞ :=
  H.toSimpleGraph.edist u v

/-- Characterization of `LoopGraph.edist`. -/
theorem edist_eq (H : LoopGraph V) (u v : V) : H.edist u v = H.toSimpleGraph.edist u v := by rfl

/-- Induced subgraph of a `LoopGraph` obtained by deleting a vertex `x`. -/
@[expose] def deleteVertex (H : LoopGraph V) (x : V) : LoopGraph {v : V // v ≠ x} where
  Adj u v := H.Adj u.1 v.1
  symm := ⟨fun _ _ h => H.adj_symm h⟩

@[simp]
theorem deleteVertex_adj (H : LoopGraph V) (x : V) (u v : {v : V // v ≠ x}) :
    (H.deleteVertex x).Adj u v ↔ H.Adj u.1 v.1 := Iff.rfl

/-- Isomorphism of graphs with possible loops. -/
structure Iso (H₁ : LoopGraph V) (H₂ : LoopGraph W) extends V ≃ W where
  /-- Adjacency is preserved and reflected. -/
  map_rel_iff' : ∀ {u v : V}, H₂.Adj (toEquiv u) (toEquiv v) ↔ H₁.Adj u v

/-- Two `LoopGraph`s are isomorphic. -/
def Isomorphic (H₁ : LoopGraph V) (H₂ : LoopGraph W) : Prop :=
  Nonempty (H₁.Iso H₂)

/-- Characterization of `LoopGraph.Isomorphic`. -/
theorem isomorphic_iff {H₁ : LoopGraph V} {H₂ : LoopGraph W} :
    H₁.Isomorphic H₂ ↔ Nonempty (H₁.Iso H₂) := Iff.rfl

/-- The identity isomorphism of a `LoopGraph`. -/
def Iso.refl (H : LoopGraph V) : H.Iso H where
  toEquiv := Equiv.refl V
  map_rel_iff' := Iff.rfl

/-- Inverse of a `LoopGraph` isomorphism. -/
def Iso.symm {H₁ : LoopGraph V} {H₂ : LoopGraph W} (e : H₁.Iso H₂) : H₂.Iso H₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {u v} := by
    have h := e.map_rel_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of `LoopGraph` isomorphisms. -/
def Iso.trans {U : Type*} {H₁ : LoopGraph V} {H₂ : LoopGraph W} {H₃ : LoopGraph U}
    (e₁ : H₁.Iso H₂) (e₂ : H₂.Iso H₃) : H₁.Iso H₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' := by
    intro u v
    exact e₂.map_rel_iff'.trans e₁.map_rel_iff'

/-- Property `(P1)`: every vertex has at most two neighbors (counting itself if looped). -/
def HasPropertyP1 (H : LoopGraph V) : Prop :=
  ∀ v : V, ENat.card {w : V // H.Adj v w} ≤ 2

/-- Characterization of `(P1)`. -/
theorem hasPropertyP1_iff {H : LoopGraph V} :
    H.HasPropertyP1 ↔ ∀ v : V, ENat.card {w : V // H.Adj v w} ≤ 2 := Iff.rfl

/-- Property `(P2)`: any two distinct vertices have at most one common neighbor. -/
def HasPropertyP2 (H : LoopGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ENat.card {w : V // H.Adj u w ∧ H.Adj v w} ≤ 1

/-- Characterization of `(P2)`. -/
theorem hasPropertyP2_iff {H : LoopGraph V} :
    H.HasPropertyP2 ↔ ∀ u v : V, u ≠ v → ENat.card {w : V // H.Adj u w ∧ H.Adj v w} ≤ 1 := Iff.rfl

/-- Property `(P3)`: `H` has no self-loops. -/
def HasPropertyP3 (H : LoopGraph V) : Prop :=
  ∀ v : V, ¬ H.Adj v v

/-- Characterization of `(P3)`. -/
theorem hasPropertyP3_iff {H : LoopGraph V} :
    H.HasPropertyP3 ↔ ∀ v : V, ¬ H.Adj v v := Iff.rfl

/-- The family $\mathcal{H}$ of finite connected graphs (with possible loops) satisfying `(P1)`. -/
def InFamilyH (H : LoopGraph V) : Prop :=
  Finite V ∧ H.Connected ∧ H.HasPropertyP1

/-- Characterization of membership in $\mathcal{H}$. -/
theorem inFamilyH_iff {H : LoopGraph V} :
    H.InFamilyH ↔ Finite V ∧ H.Connected ∧ H.HasPropertyP1 := Iff.rfl

/-- Distinct vertices have distinct open/looped neighborhoods (used for the diameter-3 branching
rule). -/
def HasDistinctNeighborhoods (H : LoopGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ w : V, H.Adj u w ↔ ¬ H.Adj v w

/-- Characterization of `HasDistinctNeighborhoods`. -/
theorem hasDistinctNeighborhoods_iff {H : LoopGraph V} :
    H.HasDistinctNeighborhoods ↔ ∀ u v : V, u ≠ v → ∃ w : V, H.Adj u w ↔ ¬ H.Adj v w := Iff.rfl

/-- An isomorphism induces an isomorphism of underlying simple graphs. -/
def Iso.toSimpleGraphIso {H₁ : LoopGraph V} {H₂ : LoopGraph W} (e : H₁.Iso H₂) :
    H₁.toSimpleGraph ≃g H₂.toSimpleGraph where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [toSimpleGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, e.map_rel_iff']

/-- `K₃` as a `LoopGraph` on `Fin 3` (representing `List 3-Coloring`). -/
def K3 : LoopGraph (Fin 3) :=
  ofSimpleGraph (⊤ : SimpleGraph (Fin 3))

@[simp]
theorem K3_adj (u v : Fin 3) : K3.Adj u v ↔ u ≠ v := Iff.rfl

/-- The cycle graph `C_k` on `Fin k` (for `k ≥ 3`, loopless). -/
def cycle (k : ℕ) : LoopGraph (Fin k) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem cycle_adj {k : ℕ} (u v : Fin k) :
    (cycle k).Adj u v ↔ u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val) := Iff.rfl

/-- The loopless path graph `P_k` on `Fin k`. -/
def path (k : ℕ) : LoopGraph (Fin k) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩

theorem path_adj {k : ℕ} (u v : Fin k) :
    (path k).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := Iff.rfl

/-- The path graph on `Fin k` with a single loop at endpoint `0`. -/
def oneLoopPath (k : ℕ) : LoopGraph (Fin k) where
  Adj u v := (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨ (u.val = 0 ∧ v.val = 0)
  symm := ⟨fun _ _ h => h.imp Or.symm And.symm⟩

theorem oneLoopPath_adj {k : ℕ} (u v : Fin k) :
    (oneLoopPath k).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨ (u.val = 0 ∧ v.val = 0) := Iff.rfl

/-- The path graph `P*_k` on `Fin k` with loops on both endpoints `0` and `k - 1`. -/
def twoLoopPath (k : ℕ) : LoopGraph (Fin k) where
  Adj u v :=
    (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
      (u.val = 0 ∧ v.val = 0) ∨ (u.val + 1 = k ∧ v.val + 1 = k)
  symm := ⟨fun _ _ h => h.imp Or.symm (fun h' => h'.imp And.symm And.symm)⟩

theorem twoLoopPath_adj {k : ℕ} (u v : Fin k) :
    (twoLoopPath k).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
        (u.val = 0 ∧ v.val = 0) ∨ (u.val + 1 = k ∧ v.val + 1 = k) := Iff.rfl

/-- `K₃` satisfies property `(P1)`. -/
theorem K3_hasPropertyP1 : K3.HasPropertyP1 := by
  classical
  intro c
  have hcard : ENat.card {w : Fin 3 // K3.Adj c w} =
      ((Finset.univ.filter (fun w : Fin 3 => c ≠ w)).card : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card]
    congr 1
    simpa only [K3_adj] using Fintype.card_subtype (fun w : Fin 3 => K3.Adj c w)
  rw [hcard]
  have hle : ∀ x : Fin 3, (Finset.univ.filter (fun w : Fin 3 => x ≠ w)).card ≤ 2 := by decide
  exact_mod_cast hle c

/-- `K₃` satisfies property `(P2)`. -/
theorem K3_hasPropertyP2 : K3.HasPropertyP2 := by
  classical
  intro u v huv
  have hcard : ENat.card {w : Fin 3 // K3.Adj u w ∧ K3.Adj v w} =
      ((Finset.univ.filter (fun w : Fin 3 => u ≠ w ∧ v ≠ w)).card : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card]
    congr 1
    simpa only [K3_adj] using Fintype.card_subtype (fun w : Fin 3 => K3.Adj u w ∧ K3.Adj v w)
  rw [hcard]
  have hle : ∀ a b : Fin 3, a ≠ b →
      (Finset.univ.filter (fun w : Fin 3 => a ≠ w ∧ b ≠ w)).card ≤ 1 := by decide
  exact_mod_cast hle u v huv

/-- `K₃` satisfies property `(P3)`. -/
theorem K3_hasPropertyP3 : K3.HasPropertyP3 := fun _ h => h rfl

instance instDecidableRelK3 : DecidableRel K3.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

instance instDecidableRelCycle (k : ℕ) : DecidableRel (cycle k).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)))

instance instDecidableRelPath (k : ℕ) : DecidableRel (path k).Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

instance instDecidableRelOneLoopPath (k : ℕ) : DecidableRel (oneLoopPath k).Adj := fun u v =>
  inferInstanceAs
    (Decidable ((u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨ (u.val = 0 ∧ v.val = 0)))

instance instDecidableRelTwoLoopPath (k : ℕ) : DecidableRel (twoLoopPath k).Adj := fun u v =>
  inferInstanceAs
    (Decidable ((u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
      (u.val = 0 ∧ v.val = 0) ∨ (u.val + 1 = k ∧ v.val + 1 = k)))

/-- `K3` is isomorphic to `cycle 3`. -/
def isoK3CycleThree : K3.Iso (cycle 3) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

end LoopGraph

/-! ### List homomorphisms and list colorings -/

section ListHomomorphism

variable {V C : Type*}

/-- `φ : V → C` is a list homomorphism from `(G, L)` to `H`: adjacent vertices in `G` map to
adjacent vertices in `H`, and every vertex `v` receives a color from `L v`. -/
def IsListHomomorphism (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C)
    (φ : V → C) : Prop :=
  (∀ u v, G.Adj u v → H.Adj (φ u) (φ v)) ∧ ∀ v, φ v ∈ L v

/-- Characterization of `IsListHomomorphism`. -/
theorem isListHomomorphism_iff {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C}
    {φ : V → C} :
    IsListHomomorphism G H L φ ↔ (∀ u v, G.Adj u v → H.Adj (φ u) (φ v)) ∧ ∀ v, φ v ∈ L v :=
  Iff.rfl

/-- `(G, L)` admits a list homomorphism to `H`. -/
def HasListHomomorphism (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C) : Prop :=
  ∃ φ : V → C, IsListHomomorphism G H L φ

/-- Characterization of `HasListHomomorphism`. -/
theorem hasListHomomorphism_iff {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C} :
    HasListHomomorphism G H L ↔ ∃ φ : V → C, IsListHomomorphism G H L φ := Iff.rfl

/-- `(G, L)` admits a proper vertex coloring respecting lists `L`. -/
def HasListColoring (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : G.Coloring C, ∀ v, c v ∈ L v

/-- Characterization of `HasListColoring`. -/
theorem hasListColoring_iff {G : SimpleGraph V} {L : V → Finset C} :
    HasListColoring G L ↔ ∃ c : G.Coloring C, ∀ v, c v ∈ L v := Iff.rfl

/-- List homomorphisms to `K₃` coincide with `HasListColoring`. -/
theorem hasListHomomorphism_K3_iff (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasListHomomorphism G LoopGraph.K3 L ↔ HasListColoring G L := by
  constructor
  · rintro ⟨φ, hadj, hmem⟩
    exact ⟨SimpleGraph.Coloring.mk φ (fun h => hadj _ _ h), hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨c, fun _ _ h => c.valid h, hmem⟩

/-- List homomorphisms transfer across target-graph isomorphisms. -/
theorem hasListHomomorphism_iso_iff {C' : Type*} (G : SimpleGraph V) {H₁ : LoopGraph C}
    {H₂ : LoopGraph C'} (e : H₁.Iso H₂) (L : V → Finset C) :
    HasListHomomorphism G H₁ L ↔
      HasListHomomorphism G H₂ (fun v => (L v).map e.toEquiv.toEmbedding) := by
  constructor
  · rintro ⟨φ, hadj, hmem⟩
    refine ⟨fun v => e.toEquiv (φ v), fun u v huv => e.map_rel_iff'.mpr (hadj u v huv),
      fun v => Finset.mem_map.mpr ⟨φ v, hmem v, rfl⟩⟩
  · rintro ⟨ψ, hadj, hmem⟩
    refine ⟨fun v => e.toEquiv.symm (ψ v), fun u v huv => ?_, fun v => ?_⟩
    · have h := hadj u v huv
      rw [← e.map_rel_iff']
      simpa only [Equiv.apply_symm_apply] using h
    · obtain ⟨c, hc, hce⟩ := Finset.mem_map.mp (hmem v)
      have hce' : e.toEquiv c = ψ v := hce
      dsimp only
      rw [← hce', Equiv.symm_apply_apply]
      exact hc

end ListHomomorphism

/-! ### Neighborhood, ball, and domination notation (Section 2) -/

section Neighborhoods

variable {V : Type*}

/-- Open neighborhood $N_G(v)$ of a vertex `v`. -/
def openNeighborhood (G : SimpleGraph V) (v : V) : Set V :=
  {u | G.Adj v u}

/-- Closed neighborhood $N_G[v] = N_G(v) \cup \{v\}$. -/
def closedNeighborhood (G : SimpleGraph V) (v : V) : Set V :=
  openNeighborhood G v ∪ {v}

/-- Closed $p$-ball $N^{\le p}_G[v] = \{u \mid \mathrm{edist}_G(v, u) \le p\}$. -/
def closedBall (G : SimpleGraph V) (p : ℕ) (v : V) : Set V :=
  {u | G.edist v u ≤ p}

/-- Open $p$-ball $N^{\le p}_G(v) = N^{\le p}_G[v] \setminus \{v\}$. -/
def openBall (G : SimpleGraph V) (p : ℕ) (v : V) : Set V :=
  closedBall G p v \ {v}

/-- Open neighborhood of a set $N_G(X) = (\bigcup_{v \in X} N_G(v)) \setminus X$. -/
def setOpenNeighborhood (G : SimpleGraph V) (X : Set V) : Set V :=
  {u | (∃ v ∈ X, G.Adj v u) ∧ u ∉ X}

/-- Closed neighborhood of a set $N_G[X] = N_G(X) \cup X$. -/
def setClosedNeighborhood (G : SimpleGraph V) (X : Set V) : Set V :=
  setOpenNeighborhood G X ∪ X

/-- `X` dominates `Y` in `G` when $Y \subseteq N_G[X]$. -/
def Dominates (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Y ⊆ setClosedNeighborhood G X

@[simp]
theorem mem_openNeighborhood {G : SimpleGraph V} {v u : V} :
    u ∈ openNeighborhood G v ↔ G.Adj v u := Iff.rfl

theorem mem_closedNeighborhood {G : SimpleGraph V} {v u : V} :
    u ∈ closedNeighborhood G v ↔ G.Adj v u ∨ u = v := Iff.rfl

@[simp]
theorem mem_closedBall {G : SimpleGraph V} {p : ℕ} {v u : V} :
    u ∈ closedBall G p v ↔ G.edist v u ≤ p := Iff.rfl

theorem mem_openBall {G : SimpleGraph V} {p : ℕ} {v u : V} :
    u ∈ openBall G p v ↔ G.edist v u ≤ p ∧ u ≠ v := Iff.rfl

theorem mem_setOpenNeighborhood {G : SimpleGraph V} {X : Set V} {u : V} :
    u ∈ setOpenNeighborhood G X ↔ (∃ v ∈ X, G.Adj v u) ∧ u ∉ X := Iff.rfl

theorem mem_setClosedNeighborhood {G : SimpleGraph V} {X : Set V} {u : V} :
    u ∈ setClosedNeighborhood G X ↔ u ∈ X ∨ ∃ v ∈ X, G.Adj v u := by
  simp only [setClosedNeighborhood, Set.mem_union, mem_setOpenNeighborhood]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · by_cases hu : u ∈ X
      · exact Or.inr hu
      · exact Or.inl ⟨h, hu⟩

theorem dominates_iff {G : SimpleGraph V} {X Y : Set V} :
    Dominates G X Y ↔ ∀ y ∈ Y, y ∈ X ∨ ∃ x ∈ X, G.Adj x y := by
  simp only [Dominates, Set.subset_def, mem_setClosedNeighborhood]

theorem openBall_subset_closedBall (G : SimpleGraph V) (p : ℕ) (v : V) :
    openBall G p v ⊆ closedBall G p v :=
  Set.sdiff_subset

theorem self_mem_closedBall (G : SimpleGraph V) (p : ℕ) (v : V) :
    v ∈ closedBall G p v := by
  simp [closedBall]

theorem setClosedNeighborhood_mono {G : SimpleGraph V} {X Y : Set V} (h : X ⊆ Y) :
    setClosedNeighborhood G X ⊆ setClosedNeighborhood G Y := by
  intro u hu
  rw [mem_setClosedNeighborhood] at hu ⊢
  rcases hu with hu | ⟨x, hx, hadj⟩
  · exact Or.inl (h hu)
  · exact Or.inr ⟨x, h hx, hadj⟩

end Neighborhoods

/-! ### Reduction rules and layer structure (Section 2) -/

section LayerStructure

variable {V C : Type*}

/-- An instance `(G, L)` of `List H-Coloring` is *R1-closed* if no singleton-list vertex can
further prune any neighbor's list. -/
def IsR1Closed (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C) : Prop :=
  ∀ v a, L v = {a} → ∀ u, G.Adj v u → ∀ c ∈ L u, H.Adj a c

/-- Characterization of `IsR1Closed`. -/
theorem isR1Closed_iff {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C} :
    IsR1Closed G H L ↔ ∀ v a, L v = {a} → ∀ u, G.Adj v u → ∀ c ∈ L u, H.Adj a c := Iff.rfl

/-- An instance `(G, L)` of `List H-Coloring` is *reduced* if none of R1, R2, R3 apply:
R1-closed, every list is nonempty, and at least one vertex has list size `≥ 3`. -/
def IsReducedH (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C) : Prop :=
  IsR1Closed G H L ∧ (∀ v, (L v).Nonempty) ∧ ∃ v, 3 ≤ (L v).card

/-- Characterization of `IsReducedH`. -/
theorem isReducedH_iff {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C} :
    IsReducedH G H L ↔ IsR1Closed G H L ∧ (∀ v, (L v).Nonempty) ∧ ∃ v, 3 ≤ (L v).card := Iff.rfl

/-- Layer $V_1$: vertices with list size `1`. -/
def layerOne (L : V → Finset C) : Set V :=
  {v | (L v).card = 1}

@[simp]
theorem mem_layerOne {L : V → Finset C} {v : V} : v ∈ layerOne L ↔ (L v).card = 1 := Iff.rfl

/-- Layer $V_2$: vertices with list size `2`. -/
def layerTwo (L : V → Finset C) : Set V :=
  {v | (L v).card = 2}

@[simp]
theorem mem_layerTwo {L : V → Finset C} {v : V} : v ∈ layerTwo L ↔ (L v).card = 2 := Iff.rfl

/-- Layer $V_{\ge 3}$ (denoted $V_3$ in `List 3-Coloring`): vertices with list size at least `3`. -/
def layerHigh (L : V → Finset C) : Set V :=
  {v | 3 ≤ (L v).card}

@[simp]
theorem mem_layerHigh {L : V → Finset C} {v : V} : v ∈ layerHigh L ↔ 3 ≤ (L v).card := Iff.rfl

/-- For `List 3-Coloring`, `layerHigh L` is precisely `{v | (L v).card = 3}`. -/
theorem layerHigh_eq_card_three (L : V → Finset (Fin 3)) :
    layerHigh L = {v | (L v).card = 3} := by
  ext v
  have hle : (L v).card ≤ 3 := (Finset.card_le_univ (L v)).trans (by simp)
  simp only [layerHigh, Set.mem_ofPred_eq]
  omega

end LayerStructure

/-! ### Canonical Turing-machine instances and encodings -/

/-- An instance of arbitrary-color list coloring (`L : V → 2^ℕ`), used for Edwards' theorem
(`thm:edwards`). -/
@[ext]
structure ListNatColoringInstance where
  /-- The underlying graph on natural-number vertex identifiers. -/
  graph : Graph
  /-- Association list assigning each vertex a list of allowed natural-number colors. -/
  lists : List (ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- The list of allowed colors assigned to vertex `v` in a `ListNatColoringInstance` (empty if
absent from `lists`). -/
def ListNatColoringInstance.listOf (I : ListNatColoringInstance) (v : ℕ) : List ℕ :=
  match I.lists.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => []

/-- Characterization of `ListNatColoringInstance.listOf`. -/
theorem ListNatColoringInstance.listOf_eq (I : ListNatColoringInstance) (v : ℕ) :
    I.listOf v = (I.lists.find? (fun p => p.1 == v)).elim [] Prod.snd := by
  unfold ListNatColoringInstance.listOf
  cases I.lists.find? (fun p => p.1 == v) <;> rfl

/-- Canonical binary encoding of `ListNatColoringInstance`. -/
def encListNatColoringInstance : ListNatColoringInstance ↪ List Bool :=
  ⟨fun I => encPair encGraph (encList (encPair encNat (encList encNat))) (I.graph, I.lists),
    by
      intro a b h
      have h' := (encPair encGraph (encList (encPair encNat (encList encNat)))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Evaluation of `encListNatColoringInstance`. -/
theorem encListNatColoringInstance_apply (I : ListNatColoringInstance) :
    encListNatColoringInstance I =
      encPair encGraph (encList (encPair encNat (encList encNat))) (I.graph, I.lists) := by rfl

/-- The decision problem of `ListNatColoringInstance`s where every declared vertex has at most
two distinct allowed colors and a proper list coloring exists (`thm:edwards`). -/
def TwoListColoring : Set ListNatColoringInstance :=
  {I | (∀ v ∈ I.graph.vertices, (I.listOf v).toFinset.card ≤ 2) ∧
    HasListColoring I.graph.induced (fun v => (I.listOf v.1).toFinset)}

/-- Membership characterization for `TwoListColoring`. -/
theorem mem_twoListColoring {I : ListNatColoringInstance} :
    I ∈ TwoListColoring ↔
      (∀ v ∈ I.graph.vertices, (I.listOf v).toFinset.card ≤ 2) ∧
        HasListColoring I.graph.induced (fun v => (I.listOf v.1).toFinset) := Iff.rfl

/-- A canonical finite indexed graph on `Fin n` equipped with a list assignment `Fin n → 2^(Fin q)`
for `List H-Coloring` with a fixed `q`-vertex target graph `H`. -/
@[ext]
structure FinListGraph (q : ℕ) where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Adjacency matrix on `Fin n`. -/
  adj : Fin n → Fin n → Bool
  /-- Symmetry of the adjacency matrix. -/
  adj_symm : ∀ u v, adj u v = adj v u
  /-- Irreflexivity (no self-loops in the input graph `G`). -/
  adj_irrefl : ∀ u, adj u u = false
  /-- List indicator: `list v c = true` iff color `c` belongs to `L(v)`. -/
  list : Fin n → Fin q → Bool

namespace FinListGraph

/-- The `SimpleGraph (Fin I.n)` represented by `I`. -/
@[expose] def toSimpleGraph {q : ℕ} (I : FinListGraph q) : SimpleGraph (Fin I.n) where
  Adj u v := I.adj u v = true
  symm := ⟨fun u v h => by rw [I.adj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [I.adj_irrefl] at h; exact Bool.false_ne_true h⟩

@[simp]
theorem toSimpleGraph_adj {q : ℕ} (I : FinListGraph q) (u v : Fin I.n) :
    I.toSimpleGraph.Adj u v ↔ I.adj u v = true := Iff.rfl

instance instDecidableRelToSimpleGraph {q : ℕ} (I : FinListGraph q) :
    DecidableRel I.toSimpleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (I.adj u v = true))

/-- The finite list `L(v) ⊆ Fin q` assigned to vertex `v`. -/
def listFinset {q : ℕ} (I : FinListGraph q) (v : Fin I.n) : Finset (Fin q) :=
  Finset.univ.filter (fun c => I.list v c = true)

@[simp]
theorem mem_listFinset {q : ℕ} (I : FinListGraph q) (v : Fin I.n) (c : Fin q) :
    c ∈ I.listFinset v ↔ I.list v c = true := by
  simp [listFinset]

/-- Flattened raw Turing-machine state `(n, adjBits, listBits)`. -/
abbrev RawInstance : Type :=
  ℕ × List Bool × List Bool

/-- Standard encoding of `RawInstance` (unary vertex count plus raw adjacency and list bit
vectors). -/
@[expose] def encRaw : RawInstance ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

/-- Flatten a `FinListGraph q` to its canonical `RawInstance`. -/
@[expose] def toRaw {q : ℕ} (I : FinListGraph q) : RawInstance :=
  (I.n,
    (List.finRange I.n).flatMap (fun u => (List.finRange I.n).map (fun v => I.adj u v)),
    (List.finRange I.n).flatMap (fun u => (List.finRange q).map (fun c => I.list u c)))

@[simp]
theorem toRaw_fst {q : ℕ} (I : FinListGraph q) : I.toRaw.1 = I.n := by rfl

private theorem flatMap_finRange_getElem {α : Type*} {n m : ℕ} (f : Fin n → Fin m → α)
    (u : Fin n) (v : Fin m) :
    ((List.finRange n).flatMap
      (fun i => (List.finRange m).map (fun j => f i j)))[u.val * m + v.val]?
      = some (f u v) := by
  have hsplit : List.finRange n =
      (List.finRange n).take u.val ++ (u :: (List.finRange n).drop (u.val + 1)) := by
    have h1 := List.take_append_drop u.val (List.finRange n)
    have h2 : (List.finRange n).drop u.val = u :: (List.finRange n).drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rw [← h2]
    exact h1.symm
  have htake_len :
      (((List.finRange n).take u.val).flatMap
        (fun i => (List.finRange m).map (fun j => f i j))).length = u.val * m := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange n).take u.val).map
        (fun i => ((List.finRange m).map (f i)).length)) =
        List.replicate u.val m := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right (by rw [htake_len]; exact Nat.le_add_right _ _)]
  rw [htake_len, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [v.isLt])]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [v.isLt])]
  simp

/-- Accessing `(toRaw I).2.1` at `u * n + v` recovers `I.adj u v`. -/
theorem toRaw_adj_getD {q : ℕ} (I : FinListGraph q) (u v : Fin I.n) :
    (toRaw I).2.1.getD (u.val * I.n + v.val) false = I.adj u v := by
  rw [List.getD_eq_getElem?_getD, toRaw]
  dsimp only
  rw [flatMap_finRange_getElem]
  rfl

/-- Accessing `(toRaw I).2.2` at `u * q + c` recovers `I.list u c`. -/
theorem toRaw_list_getD {q : ℕ} (I : FinListGraph q) (u : Fin I.n) (c : Fin q) :
    (toRaw I).2.2.getD (u.val * q + c.val) false = I.list u c := by
  rw [List.getD_eq_getElem?_getD, toRaw]
  dsimp only
  rw [flatMap_finRange_getElem]
  rfl

/-- Length of the flattened adjacency bit vector is `I.n * I.n`. -/
theorem toRaw_adj_length {q : ℕ} (I : FinListGraph q) :
    (toRaw I).2.1.length = I.n * I.n := by
  simp [toRaw, List.length_flatMap]

/-- Length of the flattened list bit vector is `I.n * q`. -/
theorem toRaw_list_length {q : ℕ} (I : FinListGraph q) :
    (toRaw I).2.2.length = I.n * q := by
  simp [toRaw, List.length_flatMap]

/-- `toRaw` is injective on `FinListGraph q`. -/
theorem toRaw_injective (q : ℕ) : Function.Injective (@toRaw q) := by
  intro a b h
  have hn : a.n = b.n := congrArg Prod.fst h
  cases a with
  | mk na adja sya ira la =>
    cases b with
    | mk nb adjb syb irb lb =>
      dsimp only at hn
      subst hn
      have hadj : adja = adjb := by
        funext u v
        have h1 := toRaw_adj_getD (FinListGraph.mk na adja sya ira la) u v
        have h2 := toRaw_adj_getD (FinListGraph.mk na adjb syb irb lb) u v
        dsimp only at h1 h2
        rw [← h1, ← h2, h]
      have hlist : la = lb := by
        funext u c
        have h1 := toRaw_list_getD (FinListGraph.mk na adja sya ira la) u c
        have h2 := toRaw_list_getD (FinListGraph.mk na adjb syb irb lb) u c
        dsimp only at h1 h2
        rw [← h1, ← h2, h]
      subst hadj
      subst hlist
      rfl

/-- Canonical binary encoding of `FinListGraph q`, with length `Θ(n² + q n)`. -/
def enc (q : ℕ) : FinListGraph q ↪ List Bool :=
  Function.Embedding.trans ⟨@toRaw q, toRaw_injective q⟩ encRaw

@[simp]
theorem enc_apply {q : ℕ} (I : FinListGraph q) :
    enc q I = encRaw I.toRaw := by
  rfl

/-- Upper bound on the encoded bit-length of `I : FinListGraph q` in terms of `I.n` and `q`. -/
theorem length_enc_le {q : ℕ} (I : FinListGraph q) :
    (enc q I).length ≤ 4 * (I.n * I.n + I.n * q + I.n + 1) := by
  have hfst : I.toRaw.1 = I.n := rfl
  rw [enc_apply, encRaw, length_encPair, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply, encBits_apply, toRaw_adj_length, toRaw_list_length, hfst]
  omega

/-- Lower bound on the encoded bit-length of `I : FinListGraph q`: at least `I.n`. -/
theorem n_le_length_enc {q : ℕ} (I : FinListGraph q) :
    I.n ≤ (enc q I).length := by
  have hfst : I.toRaw.1 = I.n := rfl
  rw [enc_apply, encRaw, length_encPair, encUnary_apply, List.length_replicate, hfst]
  omega

end FinListGraph

/-! ### Decision problems for small-diameter `List H-Coloring` and `List 3-Coloring` -/

/-- `List H-Coloring` restricted to graphs of diameter at most `d`. -/
def ListHColoringDiamLe {q : ℕ} (H : LoopGraph (Fin q)) (d : ℕ) : Set (FinListGraph q) :=
  {I | I.toSimpleGraph.ediam ≤ d ∧ HasListHomomorphism I.toSimpleGraph H I.listFinset}

/-- Membership characterization for `ListHColoringDiamLe`. -/
theorem mem_listHColoringDiamLe {q : ℕ} {H : LoopGraph (Fin q)} {d : ℕ} {I : FinListGraph q} :
    I ∈ ListHColoringDiamLe H d ↔
      I.toSimpleGraph.ediam ≤ d ∧ HasListHomomorphism I.toSimpleGraph H I.listFinset := Iff.rfl

/-- `List H-Coloring` restricted to graphs of exact diameter `d`. -/
def ListHColoringDiamEq {q : ℕ} (H : LoopGraph (Fin q)) (d : ℕ) : Set (FinListGraph q) :=
  {I | I.toSimpleGraph.ediam = d ∧ HasListHomomorphism I.toSimpleGraph H I.listFinset}

/-- Membership characterization for `ListHColoringDiamEq`. -/
theorem mem_listHColoringDiamEq {q : ℕ} {H : LoopGraph (Fin q)} {d : ℕ} {I : FinListGraph q} :
    I ∈ ListHColoringDiamEq H d ↔
      I.toSimpleGraph.ediam = d ∧ HasListHomomorphism I.toSimpleGraph H I.listFinset := Iff.rfl

/-- `List 3-Coloring` restricted to graphs of diameter at most `d`. -/
def ListThreeColoringDiamLe (d : ℕ) : Set (FinListGraph 3) :=
  {I | I.toSimpleGraph.ediam ≤ d ∧ HasListColoring I.toSimpleGraph I.listFinset}

/-- Membership characterization for `ListThreeColoringDiamLe`. -/
theorem mem_listThreeColoringDiamLe {d : ℕ} {I : FinListGraph 3} :
    I ∈ ListThreeColoringDiamLe d ↔
      I.toSimpleGraph.ediam ≤ d ∧ HasListColoring I.toSimpleGraph I.listFinset := Iff.rfl

/-- `List 3-Coloring` restricted to graphs of exact diameter `d`. -/
def ListThreeColoringDiamEq (d : ℕ) : Set (FinListGraph 3) :=
  {I | I.toSimpleGraph.ediam = d ∧ HasListColoring I.toSimpleGraph I.listFinset}

/-- Membership characterization for `ListThreeColoringDiamEq`. -/
theorem mem_listThreeColoringDiamEq {d : ℕ} {I : FinListGraph 3} :
    I ∈ ListThreeColoringDiamEq d ↔
      I.toSimpleGraph.ediam = d ∧ HasListColoring I.toSimpleGraph I.listFinset := Iff.rfl

theorem listThreeColoringDiamLe_eq (d : ℕ) :
    ListThreeColoringDiamLe d = ListHColoringDiamLe LoopGraph.K3 d := by
  ext I
  simp only [ListThreeColoringDiamLe, ListHColoringDiamLe, Set.mem_ofPred_eq,
    hasListHomomorphism_K3_iff]

theorem listThreeColoringDiamEq_eq (d : ℕ) :
    ListThreeColoringDiamEq d = ListHColoringDiamEq LoopGraph.K3 d := by
  ext I
  simp only [ListThreeColoringDiamEq, ListHColoringDiamEq, Set.mem_ofPred_eq,
    hasListHomomorphism_K3_iff]

/-! ### Encoding pullback helper for `ComputableInPolyTime` and `DecidableInTimeO` -/

/-- Pull back a `ComputableInPolyTime` certificate along an embedding whose encoding factors
through `encMid ∘ g`. -/
theorem computableInPolyTime_of_encIn_eq {α β γ : Type*}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β → γ} (hf : ComputableInPolyTime f encB encC) (g : α → β)
    (hg : ∀ a, encB (g a) = encA a) :
    ComputableInPolyTime (f ∘ g) encA encC := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a => ?_⟩
  have h := htm (g a)
  dsimp only at h ⊢
  rw [hg a] at h
  exact h

/-- Transfer a `DecidableInTimeO` bound from `RawInstance` to `FinListGraph q` via `toRaw`. -/
theorem decidableInTimeO_of_raw {q : ℕ} {A : Set (FinListGraph q)}
    {f : FinListGraph.RawInstance → Bool} {t s : FinListGraph.RawInstance → ℕ}
    {T : FinListGraph q → ℝ}
    (hf : ComputableInO f FinListGraph.encRaw encBool t s)
    (hA : ∀ I : FinListGraph q, I ∈ A ↔ f I.toRaw = true)
    (hT : ∀ I : FinListGraph q, (t I.toRaw : ℝ) ≤ T I) :
    DecidableInTimeO A (FinListGraph.enc q) T :=
  DecidableInTimeO.of_computableInO
    (hf.of_encIn_eq FinListGraph.toRaw fun I => (FinListGraph.enc_apply I).symm) hA hT

/-- Transfer membership in `P` from `RawInstance` to `FinListGraph q` via `toRaw`. -/
theorem mem_P_of_raw {q : ℕ} {A : Set (FinListGraph q)}
    {f : FinListGraph.RawInstance → Bool}
    (hf : ComputableInPolyTime f FinListGraph.encRaw encBool)
    (hA : ∀ I : FinListGraph q, I ∈ A ↔ f I.toRaw = true) :
    A ∈ P (FinListGraph.enc q) :=
  ⟨f ∘ FinListGraph.toRaw,
    computableInPolyTime_of_encIn_eq hf FinListGraph.toRaw fun I => (FinListGraph.enc_apply I).symm,
    hA⟩

end Papers.arxiv_2104_13860
