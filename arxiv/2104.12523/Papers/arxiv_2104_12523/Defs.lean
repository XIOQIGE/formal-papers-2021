module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.GromovProduct
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Far-Apart Pairs and Gromov Hyperbolicity (`arXiv:2104.12523`)

Core definitions and basic semantic API for Coudert, Nusser, and Viennot,
*Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity Computation*
(`arXiv:2104.12523`, Sections 2 and 4.1).

## Main definitions

* `Papers.arxiv_2104_12523.ecc`: natural-number eccentricity of a vertex in a simple graph,
  defined via `SimpleGraph.eccent`.
* `Papers.arxiv_2104_12523.IsFar`, `Papers.arxiv_2104_12523.IsFarApart`: $v$-far vertices
  and far-apart vertex pairs (Definition 1, `def:far`, `main.tex:189-191`).
* `Papers.arxiv_2104_12523.farVertices`, `Papers.arxiv_2104_12523.farVerticesAtDist`:
  finite sets $F_v$ and $F_v^d$ of $v$-far vertices.
* `Papers.arxiv_2104_12523.IsShortestPathTree`, `Papers.arxiv_2104_12523.rootedLeaves`:
  shortest-path trees rooted at a vertex and their rooted leaves via `SimpleGraph.IsTree.IsLeaf`.
* `Papers.arxiv_2104_12523.twiceDeltaFour`, `Papers.arxiv_2104_12523.deltaFour`,
  `Papers.arxiv_2104_12523.twiceHyperbolicity`, `Papers.arxiv_2104_12523.hyperbolicity`,
  `Papers.arxiv_2104_12523.IsDeltaHyperbolic`: the four-point condition $\delta(u, v, x, y)$,
  graph hyperbolicity $\delta(G)$, and $\delta$-hyperbolicity (Definition 2, `def:hyperbolic`,
  `main.tex:277-285`).
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

/-! ### Eccentricity Bridge to `SimpleGraph.eccent` -/

section Eccentricity

variable {V : Type*}

/-- Natural-number eccentricity `ecc(u) = max_{v ∈ V} d(u, v)` of a vertex `u` in a simple graph
`G`, defined as the `ℕ` projection of Mathlib's `SimpleGraph.eccent`. -/
noncomputable def ecc (G : SimpleGraph V) (u : V) : ℕ :=
  (G.eccent u).toNat

/-- In a finite connected graph, `SimpleGraph.eccent u` is finite and equals `(ecc G u : ℕ∞)`. -/
theorem coe_ecc_eq_eccent [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    (ecc G u : ℕ∞) = G.eccent u := by
  have hne : G.eccent u ≠ ⊤ := by
    obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
    rw [← hv]
    exact edist_ne_top_iff_reachable.mpr (hconn u v)
  exact ENat.natCast_toNat hne

/-- In a finite connected graph, `G.dist u v ≤ ecc G u` for every `u, v : V`. -/
theorem dist_le_ecc [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ ecc G u := by
  rw [← Nat.cast_le (α := ℕ∞), coe_ecc_eq_eccent hconn u, (hconn u v).coe_dist_eq_edist]
  exact G.edist_le_eccent

/-- In a finite connected graph, every vertex `u` has a vertex `v` attaining `G.dist u v = ecc G u`.
-/
theorem exists_dist_eq_ecc [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    ∃ v : V, G.dist u v = ecc G u := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [(hconn u v).coe_dist_eq_edist, hv, coe_ecc_eq_eccent hconn u]

/-- In a finite connected graph, `ecc G u ≤ k` iff every vertex is at distance at most `k` from `u`.
-/
theorem ecc_le_iff [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {u : V} {k : ℕ} :
    ecc G u ≤ k ↔ ∀ v : V, G.dist u v ≤ k := by
  refine ⟨fun h v ↦ (dist_le_ecc hconn u v).trans h, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_dist_eq_ecc hconn u
  exact hv ▸ h v

/-- In a finite connected graph, `ecc G u ≤ G.diam` for every `u : V`. -/
theorem ecc_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    ecc G u ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  rw [← Nat.cast_le (α := ℕ∞), coe_ecc_eq_eccent hconn u, G.natCast_diam_eq_ediam_iff.mpr hne]
  exact G.eccent_le_ediam

/-- In a finite connected graph, some vertex attains eccentricity equal to `G.diam`. -/
theorem exists_ecc_eq_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ u : V, ecc G u = G.diam := by
  have : Nonempty V := hconn.nonempty
  have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_ediam_of_finite
  refine ⟨u, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [coe_ecc_eq_eccent hconn u, hu, G.natCast_diam_eq_ediam_iff.mpr hne]

/-- In a finite connected graph, `G.dist u v ≤ G.diam` for every `u, v : V`. -/
theorem dist_le_diam_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ G.diam :=
  (dist_le_ecc hconn u v).trans (ecc_le_diam hconn u)

/-- Triangle inequality for eccentricities: `ecc G u ≤ ecc G v + G.dist u v`. -/
theorem ecc_le_ecc_add_dist [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    ecc G u ≤ ecc G v + G.dist u v := by
  rw [ecc_le_iff hconn]
  intro w
  calc
    G.dist u w ≤ G.dist u v + G.dist v w := hconn.dist_triangle
    _ ≤ G.dist u v + ecc G v := Nat.add_le_add_left (dist_le_ecc hconn v w) _
    _ = ecc G v + G.dist u v := Nat.add_comm _ _

/-- Adjacent vertices have eccentricities differing by at most `1`. -/
theorem ecc_le_ecc_add_one_of_adj [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hadj : G.Adj u v) : ecc G u ≤ ecc G v + 1 := by
  simpa [dist_eq_one_iff_adj.mpr hadj] using ecc_le_ecc_add_dist hconn u v

/-- In a finite connected graph on at least two vertices, every vertex has positive eccentricity. -/
theorem ecc_pos_of_nontrivial [Finite V] [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected)
    (u : V) : 0 < ecc G u := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact lt_of_lt_of_le (hconn.pos_dist_of_ne hv.symm) (dist_le_ecc hconn u v)

/-- In a finite connected graph, `ecc G u = G.diam` whenever `G.dist u v = G.diam`. -/
theorem ecc_eq_diam_of_dist_eq_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : G.dist u v = G.diam) : ecc G u = G.diam :=
  le_antisymm (ecc_le_diam hconn u) (h ▸ dist_le_ecc hconn u v)

end Eccentricity

/-! ### Far Vertices, Far-Apart Pairs, and Shortest-Path Trees -/

section FarDefinitions

variable {V : Type*}

/-- **Definition 1** (`def:far`, `main.tex:189-191`): vertex `u` is *$v$-far* (far from `v`) in
`G` if every neighbor `w` of `u` satisfies `G.dist v w ≤ G.dist v u`. -/
def IsFar (G : SimpleGraph V) (v u : V) : Prop :=
  ∀ w : V, G.Adj u w → G.dist v w ≤ G.dist v u

/-- Logical characterization of `IsFar`. -/
theorem isFar_iff {G : SimpleGraph V} {v u : V} :
    IsFar G v u ↔ ∀ w : V, G.Adj u w → G.dist v w ≤ G.dist v u :=
  Iff.rfl

/-- If `u` is $v$-far and `w` is a neighbor of `u`, then `G.dist v w ≤ G.dist v u`. -/
theorem IsFar.dist_le_of_adj {G : SimpleGraph V} {v u w : V} (h : IsFar G v u)
    (hadj : G.Adj u w) : G.dist v w ≤ G.dist v u :=
  h w hadj

/-- **Definition 1** (`def:far`, `main.tex:189-191`): the pair `(u, v)` is *far-apart* in `G` if
`u` is $v$-far and `v` is $u$-far. -/
def IsFarApart (G : SimpleGraph V) (u v : V) : Prop :=
  IsFar G v u ∧ IsFar G u v

/-- Logical characterization of `IsFarApart`. -/
theorem isFarApart_iff {G : SimpleGraph V} {u v : V} :
    IsFarApart G u v ↔ IsFar G v u ∧ IsFar G u v :=
  Iff.rfl

/-- Symmetry of the far-apart relation. -/
theorem IsFarApart.symm {G : SimpleGraph V} {u v : V} (h : IsFarApart G u v) :
    IsFarApart G v u :=
  ⟨h.2, h.1⟩

/-- Commutativity of `IsFarApart`. -/
theorem isFarApart_comm {G : SimpleGraph V} {u v : V} :
    IsFarApart G u v ↔ IsFarApart G v u :=
  ⟨IsFarApart.symm, IsFarApart.symm⟩

/-- In a connected graph on at least two vertices, no vertex is far from itself. -/
theorem not_isFar_self [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    ¬ IsFar G v v := by
  intro hfar
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
  have hpos : 0 < p.length := hp ▸ hconn.pos_dist_of_ne hne.symm
  cases p with
  | nil => simp at hpos
  | @cons _ u _ hadj _ =>
    have hle := hfar.dist_le_of_adj hadj
    rw [dist_self, dist_eq_one_iff_adj.mpr hadj] at hle
    omega

/-- In a nontrivial connected graph, any $v$-far vertex is distinct from `v`. -/
theorem IsFar.ne_of_nontrivial [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected)
    {v u : V} (h : IsFar G v u) : u ≠ v := by
  rintro rfl
  exact not_isFar_self hconn u h

/-- In a nontrivial connected graph, a far-apart pair consists of two distinct vertices. -/
theorem IsFarApart.ne_of_nontrivial [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (h : IsFarApart G u v) : u ≠ v :=
  h.1.ne_of_nontrivial hconn

/-- Shortest-path characterization (`main.tex:186-187`): in a connected graph `G`, vertex `u` is
$v$-far if and only if `u` never lies on a shortest path from `v` to any vertex `w ≠ u`. -/
theorem isFar_iff_forall_ne_dist_add_ne {G : SimpleGraph V} (hconn : G.Connected) {v u : V} :
    IsFar G v u ↔ ∀ w : V, w ≠ u → G.dist v u + G.dist u w ≠ G.dist v w := by
  constructor
  · intro hfar w hne hadd
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
    have hpos : 0 < p.length := hp ▸ hconn.pos_dist_of_ne hne.symm
    cases p with
    | nil => simp at hpos
    | @cons _ z _ hadj q =>
      have hdist_vw : G.dist v w ≤ G.dist v z + q.length :=
        (hconn.dist_triangle (u := v) (v := z) (w := w)).trans
          (Nat.add_le_add_left (dist_le q) _)
      have hfar_z : G.dist v z ≤ G.dist v u := hfar.dist_le_of_adj hadj
      simp only [Walk.length_cons] at hp
      omega
  · intro h w hadj
    by_contra hlt
    push Not at hlt
    have hstep : G.dist v w ≤ G.dist v u + 1 := by
      have := hconn.dist_triangle (u := v) (v := u) (w := w)
      rwa [dist_eq_one_iff_adj.mpr hadj] at this
    have hne : w ≠ u := hadj.ne.symm
    have hadd : G.dist v u + G.dist u w = G.dist v w := by
      rw [dist_eq_one_iff_adj.mpr hadj]
      omega
    exact h w hne hadd

/-- The finite set $F_v$ of all $v$-far vertices in `G`. -/
noncomputable def farVertices (G : SimpleGraph V) [Fintype V] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (IsFar G v)

/-- Membership in `farVertices G v` is equivalent to `IsFar G v u`. -/
@[simp]
theorem mem_farVertices [Fintype V] {G : SimpleGraph V} {v u : V} :
    u ∈ farVertices G v ↔ IsFar G v u := by
  classical
  simp [farVertices]

/-- The finite set $F_v^d$ of all $v$-far vertices at distance `d` from `v`. -/
noncomputable def farVerticesAtDist (G : SimpleGraph V) [Fintype V] (v : V) (d : ℕ) : Finset V := by
  classical
  exact (farVertices G v).filter (fun u ↦ G.dist v u = d)

/-- Membership in `farVerticesAtDist G v d`. -/
theorem mem_farVerticesAtDist [Fintype V] {G : SimpleGraph V} {v u : V} {d : ℕ} :
    u ∈ farVerticesAtDist G v d ↔ IsFar G v u ∧ G.dist v u = d := by
  classical
  simp [farVerticesAtDist]

/-- A spanning subgraph `T` of `G` is a *shortest-path tree rooted at `v`* if `T` is a tree,
`T ≤ G`, and `T.dist v w = G.dist v w` for every vertex `w : V`. -/
def IsShortestPathTree (G : SimpleGraph V) (v : V) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ T ≤ G ∧ ∀ w : V, T.dist v w = G.dist v w

/-- Logical characterization of `IsShortestPathTree`. -/
theorem isShortestPathTree_iff {G : SimpleGraph V} {v : V} {T : SimpleGraph V} :
    IsShortestPathTree G v T ↔ T.IsTree ∧ T ≤ G ∧ ∀ w : V, T.dist v w = G.dist v w :=
  Iff.rfl

/-- A shortest-path tree is a tree. -/
theorem IsShortestPathTree.isTree {G : SimpleGraph V} {v : V} {T : SimpleGraph V}
    (h : IsShortestPathTree G v T) : T.IsTree :=
  h.1

/-- A shortest-path tree is a spanning subgraph of `G`. -/
theorem IsShortestPathTree.le {G : SimpleGraph V} {v : V} {T : SimpleGraph V}
    (h : IsShortestPathTree G v T) : T ≤ G :=
  h.2.1

/-- A shortest-path tree preserves distances from the root `v`. -/
theorem IsShortestPathTree.dist_eq {G : SimpleGraph V} {v : V} {T : SimpleGraph V}
    (h : IsShortestPathTree G v T) (w : V) : T.dist v w = G.dist v w :=
  h.2.2 w

/-- The finite set of rooted leaves of a tree `(T, v)`, i.e., vertices with no children relative to
root `v` (using `SimpleGraph.IsTree.IsLeaf`). -/
noncomputable def rootedLeaves (T : SimpleGraph V) (hT : T.IsTree) (v : V) [Fintype V] :
    Finset V := by
  classical
  exact Finset.univ.filter (hT.IsLeaf v)

/-- Membership in `rootedLeaves T hT v` is equivalent to `hT.IsLeaf v u`. -/
@[simp]
theorem mem_rootedLeaves [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {v u : V} :
    u ∈ rootedLeaves T hT v ↔ hT.IsLeaf v u := by
  classical
  simp [rootedLeaves]

end FarDefinitions

/-! ### Four-Point Condition and Gromov Hyperbolicity -/

section HyperbolicityDefinitions

variable {V : Type*}

/-- First four-point distance sum $S_1 = \mathrm{d}(u, v) + \mathrm{d}(x, y)$. -/
noncomputable def fourPointSum₁ (G : SimpleGraph V) (u v x y : V) : ℕ :=
  G.dist u v + G.dist x y

/-- Semantic formula for `fourPointSum₁`. -/
theorem fourPointSum₁_eq (G : SimpleGraph V) (u v x y : V) :
    fourPointSum₁ G u v x y = G.dist u v + G.dist x y := by
  unfold fourPointSum₁; rfl

/-- Second four-point distance sum $S_2 = \mathrm{d}(u, x) + \mathrm{d}(v, y)$. -/
noncomputable def fourPointSum₂ (G : SimpleGraph V) (u v x y : V) : ℕ :=
  G.dist u x + G.dist v y

/-- Semantic formula for `fourPointSum₂`. -/
theorem fourPointSum₂_eq (G : SimpleGraph V) (u v x y : V) :
    fourPointSum₂ G u v x y = G.dist u x + G.dist v y := by
  unfold fourPointSum₂; rfl

/-- Third four-point distance sum $S_3 = \mathrm{d}(u, y) + \mathrm{d}(v, x)$. -/
noncomputable def fourPointSum₃ (G : SimpleGraph V) (u v x y : V) : ℕ :=
  G.dist u y + G.dist v x

/-- Semantic formula for `fourPointSum₃`. -/
theorem fourPointSum₃_eq (G : SimpleGraph V) (u v x y : V) :
    fourPointSum₃ G u v x y = G.dist u y + G.dist v x := by
  unfold fourPointSum₃; rfl

/-- Twice the four-point hyperbolicity `2 * δ(u, v, x, y)`, equal to the difference between the two
largest sums among `S₁`, `S₂`, and `S₃` (Definition 2, `def:hyperbolic`, `main.tex:280-281`). -/
noncomputable def twiceDeltaFour (G : SimpleGraph V) (u v x y : V) : ℕ :=
  let s₁ := fourPointSum₁ G u v x y
  let s₂ := fourPointSum₂ G u v x y
  let s₃ := fourPointSum₃ G u v x y
  max (s₁ - max s₂ s₃) (max (s₂ - max s₁ s₃) (s₃ - max s₁ s₂))

/-- **Definition 2** (`def:hyperbolic`, `main.tex:277-285`): the four-point hyperbolicity
$\delta(u, v, x, y)$, defined as half the difference between the two largest sums among
$S_1 = \mathrm{d}(u, v) + \mathrm{d}(x, y)$, $S_2 = \mathrm{d}(u, x) + \mathrm{d}(v, y)$, and
$S_3 = \mathrm{d}(u, y) + \mathrm{d}(v, x)$. -/
noncomputable def deltaFour (G : SimpleGraph V) (u v x y : V) : ℝ :=
  (twiceDeltaFour G u v x y : ℝ) / 2

/-- Half-integer representation of `deltaFour`. -/
theorem deltaFour_eq_twiceDeltaFour_div_two (G : SimpleGraph V) (u v x y : V) :
    deltaFour G u v x y = (twiceDeltaFour G u v x y : ℝ) / 2 := by
  unfold deltaFour; rfl

/-- Helper relating the three-way max difference to the gap when the first argument is maximal. -/
private lemma max_sub_eq_of_ge {a b c : ℕ} (hab : b ≤ a) (hac : c ≤ a) :
    max (a - max b c) (max (b - max a c) (c - max a b)) = a - max b c := by
  have hb : b - max a c = 0 := Nat.sub_eq_zero_of_le (hab.trans (le_max_left a c))
  have hc : c - max a b = 0 := Nat.sub_eq_zero_of_le (hac.trans (le_max_left a b))
  rw [hb, hc, max_self, Nat.max_zero]

/-- When `S₁` is a largest sum (`S₂ ≤ S₁` and `S₃ ≤ S₁`), `twiceDeltaFour G u v x y` equals
`S₁ - max S₂ S₃`. -/
theorem twiceDeltaFour_eq_of_sum₁_max {G : SimpleGraph V} {u v x y : V}
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y) :
    twiceDeltaFour G u v x y =
      fourPointSum₁ G u v x y - max (fourPointSum₂ G u v x y) (fourPointSum₃ G u v x y) :=
  max_sub_eq_of_ge h12 h13

/-- Real-valued formula for `deltaFour` when `S₁` is a largest sum. -/
theorem two_mul_deltaFour_eq_of_sum₁_max {G : SimpleGraph V} {u v x y : V}
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y) :
    2 * deltaFour G u v x y =
      (fourPointSum₁ G u v x y : ℝ) -
        max (fourPointSum₂ G u v x y : ℝ) (fourPointSum₃ G u v x y : ℝ) := by
  unfold deltaFour
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), twiceDeltaFour_eq_of_sum₁_max h12 h13]
  have hle : max (fourPointSum₂ G u v x y) (fourPointSum₃ G u v x y) ≤ fourPointSum₁ G u v x y :=
    max_le h12 h13
  rw [Nat.cast_sub hle, Nat.cast_max]

/-- Lower bound: `S₁ - max S₂ S₃ ≤ twiceDeltaFour G u v x y` always holds. -/
theorem sum₁_sub_max_le_twiceDeltaFour (G : SimpleGraph V) (u v x y : V) :
    fourPointSum₁ G u v x y - max (fourPointSum₂ G u v x y) (fourPointSum₃ G u v x y) ≤
      twiceDeltaFour G u v x y :=
  le_max_left _ _

/-- Upper bound characterization of `twiceDeltaFour G u v x y ≤ k`. -/
theorem twiceDeltaFour_le_iff {G : SimpleGraph V} {u v x y : V} {k : ℕ} :
    twiceDeltaFour G u v x y ≤ k ↔
      fourPointSum₁ G u v x y ≤ max (fourPointSum₂ G u v x y) (fourPointSum₃ G u v x y) + k ∧
      fourPointSum₂ G u v x y ≤ max (fourPointSum₁ G u v x y) (fourPointSum₃ G u v x y) + k ∧
      fourPointSum₃ G u v x y ≤ max (fourPointSum₁ G u v x y) (fourPointSum₂ G u v x y) + k := by
  simp only [twiceDeltaFour, max_le_iff, Nat.sub_le_iff_le_add']

/-- `deltaFour` is always nonnegative. -/
theorem deltaFour_nonneg (G : SimpleGraph V) (u v x y : V) : 0 ≤ deltaFour G u v x y := by
  unfold deltaFour
  positivity

/-- Swapping `u` and `v` preserves `twiceDeltaFour`. -/
theorem twiceDeltaFour_swap_left (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G v u x y = twiceDeltaFour G u v x y := by
  unfold twiceDeltaFour fourPointSum₁ fourPointSum₂ fourPointSum₃
  dsimp only
  rw [dist_comm (u := v) (v := u), Nat.add_comm (G.dist v x) (G.dist u y),
    Nat.add_comm (G.dist v y) (G.dist u x)]
  omega

/-- Swapping `x` and `y` preserves `twiceDeltaFour`. -/
theorem twiceDeltaFour_swap_right (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G u v y x = twiceDeltaFour G u v x y := by
  unfold twiceDeltaFour fourPointSum₁ fourPointSum₂ fourPointSum₃
  dsimp only
  rw [dist_comm (u := y) (v := x)]
  omega

/-- Swapping the pairs `(u, v)` and `(x, y)` preserves `twiceDeltaFour`. -/
theorem twiceDeltaFour_swap_pairs (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G x y u v = twiceDeltaFour G u v x y := by
  unfold twiceDeltaFour fourPointSum₁ fourPointSum₂ fourPointSum₃
  dsimp only
  rw [Nat.add_comm (G.dist x y) (G.dist u v),
    dist_comm (u := x) (v := u), dist_comm (u := y) (v := v),
    dist_comm (u := x) (v := v), dist_comm (u := y) (v := u),
    Nat.add_comm (G.dist v x) (G.dist u y)]

/-- Swapping the middle arguments `v` and `x` preserves `twiceDeltaFour`. -/
theorem twiceDeltaFour_swap_mid (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G u x v y = twiceDeltaFour G u v x y := by
  unfold twiceDeltaFour fourPointSum₁ fourPointSum₂ fourPointSum₃
  dsimp only
  rw [dist_comm (u := x) (v := v)]
  omega

/-- Swapping `v` and `y` preserves `twiceDeltaFour`. -/
theorem twiceDeltaFour_swap_two_four (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G u y x v = twiceDeltaFour G u v x y := by
  rw [twiceDeltaFour_swap_right, twiceDeltaFour_swap_mid, twiceDeltaFour_swap_right]

/-- Swapping `u` and `v` preserves `deltaFour`. -/
theorem deltaFour_swap_left (G : SimpleGraph V) (u v x y : V) :
    deltaFour G v u x y = deltaFour G u v x y := by
  simp only [deltaFour, twiceDeltaFour_swap_left]

/-- Swapping `x` and `y` preserves `deltaFour`. -/
theorem deltaFour_swap_right (G : SimpleGraph V) (u v x y : V) :
    deltaFour G u v y x = deltaFour G u v x y := by
  simp only [deltaFour, twiceDeltaFour_swap_right]

/-- Swapping `(u, v)` and `(x, y)` preserves `deltaFour`. -/
theorem deltaFour_swap_pairs (G : SimpleGraph V) (u v x y : V) :
    deltaFour G x y u v = deltaFour G u v x y := by
  simp only [deltaFour, twiceDeltaFour_swap_pairs]

/-- Swapping `v` and `x` preserves `deltaFour`. -/
theorem deltaFour_swap_mid (G : SimpleGraph V) (u v x y : V) :
    deltaFour G u x v y = deltaFour G u v x y := by
  simp only [deltaFour, twiceDeltaFour_swap_mid]

/-- Every four-tuple can be permuted (preserving `twiceDeltaFour`) so that `S₁` is a largest sum. -/
theorem exists_perm_sum₁_max (G : SimpleGraph V) (u v x y : V) :
    ∃ a b c d : V,
      twiceDeltaFour G a b c d = twiceDeltaFour G u v x y ∧
      fourPointSum₂ G a b c d ≤ fourPointSum₁ G a b c d ∧
      fourPointSum₃ G a b c d ≤ fourPointSum₁ G a b c d := by
  set s₁ := fourPointSum₁ G u v x y
  set s₂ := fourPointSum₂ G u v x y
  set s₃ := fourPointSum₃ G u v x y
  by_cases h12 : s₂ ≤ s₁
  · by_cases h13 : s₃ ≤ s₁
    · exact ⟨u, v, x, y, rfl, h12, h13⟩
    · refine ⟨u, y, x, v, twiceDeltaFour_swap_two_four G u v x y, ?_, ?_⟩
      · unfold fourPointSum₁ fourPointSum₂
        rw [dist_comm (u := y) (v := v), dist_comm (u := x) (v := v)]
        exact le_trans h12 (le_of_not_ge h13)
      · unfold fourPointSum₁ fourPointSum₃
        rw [dist_comm (u := y) (v := x), dist_comm (u := x) (v := v)]
        exact le_of_not_ge h13
  · by_cases h23 : s₃ ≤ s₂
    · refine ⟨u, x, v, y, twiceDeltaFour_swap_mid G u v x y, ?_, ?_⟩
      · unfold fourPointSum₁ fourPointSum₂
        exact le_of_not_ge h12
      · unfold fourPointSum₁ fourPointSum₃
        rw [dist_comm (u := x) (v := v)]
        exact h23
    · refine ⟨u, y, x, v, twiceDeltaFour_swap_two_four G u v x y, ?_, ?_⟩
      · unfold fourPointSum₁ fourPointSum₂
        rw [dist_comm (u := y) (v := v), dist_comm (u := x) (v := v)]
        exact le_of_not_ge h23
      · unfold fourPointSum₁ fourPointSum₃
        rw [dist_comm (u := y) (v := x), dist_comm (u := x) (v := v)]
        exact le_trans (le_of_not_ge h12) (le_of_not_ge h23)

/-- Any four-tuple with `u = v` has `twiceDeltaFour = 0` in a connected graph. -/
theorem twiceDeltaFour_self_left {G : SimpleGraph V} (hconn : G.Connected) (u x y : V) :
    twiceDeltaFour G u u x y = 0 := by
  refine Nat.eq_zero_of_le_zero (twiceDeltaFour_le_iff.mpr ?_)
  unfold fourPointSum₁ fourPointSum₂ fourPointSum₃
  rw [dist_self, Nat.zero_add, Nat.add_comm (G.dist u y) (G.dist u x)]
  have htri : G.dist x y ≤ G.dist u x + G.dist u y := by
    rw [dist_comm (u := u) (v := x)]
    exact hconn.dist_triangle
  omega

/-- Any four-tuple formed from a single pair repeated (`u, v, u, v`) has `twiceDeltaFour = 0`. -/
theorem twiceDeltaFour_pair_self {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    twiceDeltaFour G u v u v = 0 := by
  rw [← twiceDeltaFour_swap_mid, twiceDeltaFour_self_left hconn]

/-- Twice the graph hyperbolicity `2 * δ(G)` of a finite simple graph `G`. -/
noncomputable def twiceHyperbolicity (G : SimpleGraph V) [Fintype V] : ℕ :=
  Finset.univ.sup (fun t : V × V × V × V ↦ twiceDeltaFour G t.1 t.2.1 t.2.2.1 t.2.2.2)

/-- **Definition 2** (`def:hyperbolic`, `main.tex:283`): the Gromov hyperbolicity
$\delta(G) = \max_{u, v, x, y \in V} \delta(u, v, x, y)$ of a finite simple graph `G`. -/
noncomputable def hyperbolicity (G : SimpleGraph V) [Fintype V] : ℝ :=
  (twiceHyperbolicity G : ℝ) / 2

/-- Half-integer representation of `hyperbolicity`. -/
theorem hyperbolicity_eq_twiceHyperbolicity_div_two [Fintype V] (G : SimpleGraph V) :
    hyperbolicity G = (twiceHyperbolicity G : ℝ) / 2 := by
  unfold hyperbolicity; rfl

/-- **Definition 2** (`def:hyperbolic`, `main.tex:284`): a finite graph `G` is
*$\delta$-hyperbolic* whenever $\delta \ge \delta(G)$. -/
def IsDeltaHyperbolic (G : SimpleGraph V) [Fintype V] (δ : ℝ) : Prop :=
  hyperbolicity G ≤ δ

/-- Logical characterization of `IsDeltaHyperbolic`. -/
theorem isDeltaHyperbolic_iff [Fintype V] {G : SimpleGraph V} {δ : ℝ} :
    IsDeltaHyperbolic G δ ↔ hyperbolicity G ≤ δ :=
  Iff.rfl

/-- Every four-tuple satisfies `twiceDeltaFour G u v x y ≤ twiceHyperbolicity G`. -/
theorem twiceDeltaFour_le_twiceHyperbolicity [Fintype V] (G : SimpleGraph V) (u v x y : V) :
    twiceDeltaFour G u v x y ≤ twiceHyperbolicity G :=
  Finset.le_sup (f := fun t : V × V × V × V ↦ twiceDeltaFour G t.1 t.2.1 t.2.2.1 t.2.2.2)
    (Finset.mem_univ (u, v, x, y))

/-- Every four-tuple satisfies `deltaFour G u v x y ≤ hyperbolicity G`. -/
theorem deltaFour_le_hyperbolicity [Fintype V] (G : SimpleGraph V) (u v x y : V) :
    deltaFour G u v x y ≤ hyperbolicity G := by
  unfold deltaFour hyperbolicity
  have h : (twiceDeltaFour G u v x y : ℝ) ≤ (twiceHyperbolicity G : ℝ) :=
    Nat.cast_le.mpr (twiceDeltaFour_le_twiceHyperbolicity G u v x y)
  linarith

/-- On a nonempty finite graph, some four-tuple attains `twiceHyperbolicity G`. -/
theorem exists_twiceDeltaFour_eq_twiceHyperbolicity [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u v x y : V, twiceDeltaFour G u v x y = twiceHyperbolicity G := by
  have hne : (Finset.univ : Finset (V × V × V × V)).Nonempty := Finset.univ_nonempty
  obtain ⟨⟨u, v, x, y⟩, -, hmax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne
      (fun t : V × V × V × V ↦ twiceDeltaFour G t.1 t.2.1 t.2.2.1 t.2.2.2)
  exact ⟨u, v, x, y, hmax.symm⟩

/-- On a nonempty finite graph, some four-tuple attains `hyperbolicity G`. -/
theorem exists_deltaFour_eq_hyperbolicity [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u v x y : V, deltaFour G u v x y = hyperbolicity G := by
  obtain ⟨u, v, x, y, h⟩ := exists_twiceDeltaFour_eq_twiceHyperbolicity G
  exact ⟨u, v, x, y, by simp only [deltaFour, hyperbolicity, h]⟩

/-- Graph hyperbolicity is always nonnegative. -/
theorem hyperbolicity_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ hyperbolicity G := by
  unfold hyperbolicity
  positivity

/-- A nonempty finite graph `G` is `δ`-hyperbolic iff every four-tuple satisfies
`deltaFour G u v x y ≤ δ`. -/
theorem isDeltaHyperbolic_iff_forall_deltaFour_le [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {δ : ℝ} : IsDeltaHyperbolic G δ ↔ ∀ u v x y : V, deltaFour G u v x y ≤ δ := by
  constructor
  · intro h u v x y
    exact (deltaFour_le_hyperbolicity G u v x y).trans h
  · intro h
    obtain ⟨u, v, x, y, hmax⟩ := exists_deltaFour_eq_hyperbolicity G
    rw [isDeltaHyperbolic_iff, ← hmax]
    exact h u v x y

/-- Explicit `MetricSpace` on the vertex set of a connected simple graph induced by `G.dist`. -/
@[instance_reducible]
noncomputable def graphMetricSpace {G : SimpleGraph V} (hconn : G.Connected) : MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast hconn.dist_triangle
  eq_of_dist_eq_zero h := hconn.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

/-- Equivalence between Definition 2 (`IsDeltaHyperbolic G δ`) and Gromov's classical four-point
product inequality using Mathlib's `Metric.gromovProduct` on `graphMetricSpace hconn`. -/
theorem isDeltaHyperbolic_iff_gromovProduct [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {δ : ℝ} :
    let _ : MetricSpace V := graphMetricSpace hconn
    IsDeltaHyperbolic G δ ↔
      ∀ w x y z : V,
        min (Metric.gromovProduct w x z) (Metric.gromovProduct w y z) - δ ≤
          Metric.gromovProduct w x y := by
  let _ : MetricSpace V := graphMetricSpace hconn
  have : Nonempty V := hconn.nonempty
  have hdist : ∀ a b : V, Dist.dist a b = (G.dist a b : ℝ) := fun _ _ ↦ rfl
  rw [isDeltaHyperbolic_iff_forall_deltaFour_le]
  constructor
  · intro h w x y z
    have h4 := h w z x y
    have h1 : (fourPointSum₁ G w z x y : ℝ) -
        max (fourPointSum₂ G w z x y : ℝ) (fourPointSum₃ G w z x y : ℝ) ≤
          2 * deltaFour G w z x y := by
      unfold deltaFour
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have hle := sum₁_sub_max_le_twiceDeltaFour G w z x y
      have hsub : (fourPointSum₁ G w z x y : ℝ) -
          max (fourPointSum₂ G w z x y : ℝ) (fourPointSum₃ G w z x y : ℝ) ≤
            ((fourPointSum₁ G w z x y -
              max (fourPointSum₂ G w z x y) (fourPointSum₃ G w z x y) : ℕ) : ℝ) := by
        by_cases hcmp : max (fourPointSum₂ G w z x y) (fourPointSum₃ G w z x y) ≤
            fourPointSum₁ G w z x y
        · rw [Nat.cast_sub hcmp, Nat.cast_max]
        · push Not at hcmp
          have h0 : fourPointSum₁ G w z x y -
              max (fourPointSum₂ G w z x y) (fourPointSum₃ G w z x y) = 0 :=
            Nat.sub_eq_zero_of_le hcmp.le
          rw [h0, Nat.cast_zero]
          have hcmp' : (fourPointSum₁ G w z x y : ℝ) <
              max (fourPointSum₂ G w z x y : ℝ) (fourPointSum₃ G w z x y : ℝ) := by
            rw [← Nat.cast_max]
            exact Nat.cast_lt.mpr hcmp
          linarith
      exact hsub.trans (Nat.cast_le.mpr hle)
    simp only [Metric.gromovProduct_eq, hdist]
    rw [sub_le_iff_le_add, min_le_iff]
    unfold fourPointSum₁ fourPointSum₂ fourPointSum₃ at h1
    push_cast at h1
    have hcomm_zy : (G.dist z y : ℝ) = (G.dist y z : ℝ) := by rw [SimpleGraph.dist_comm]
    have hcomm_zx : (G.dist z x : ℝ) = (G.dist x z : ℝ) := by rw [SimpleGraph.dist_comm]
    rw [hcomm_zy, hcomm_zx] at h1
    rcases le_total ((G.dist w x : ℝ) + (G.dist y z : ℝ))
        ((G.dist w y : ℝ) + (G.dist x z : ℝ)) with hle | hle
    · rw [max_eq_right hle] at h1
      left
      linarith
    · rw [max_eq_left hle] at h1
      right
      linarith
  · intro h u v x y
    obtain ⟨a, b, c, d, heq, h12, h13⟩ := exists_perm_sum₁_max G u v x y
    rw [show deltaFour G u v x y = deltaFour G a b c d by simp only [deltaFour, heq]]
    have h2d := two_mul_deltaFour_eq_of_sum₁_max h12 h13
    have hgp := h a c d b
    simp only [Metric.gromovProduct_eq, hdist] at hgp
    unfold fourPointSum₁ fourPointSum₂ fourPointSum₃ at h2d
    push_cast at h2d
    have hcomm_bc : (G.dist b c : ℝ) = (G.dist c b : ℝ) := by rw [SimpleGraph.dist_comm]
    have hcomm_bd : (G.dist b d : ℝ) = (G.dist d b : ℝ) := by rw [SimpleGraph.dist_comm]
    rw [hcomm_bc, hcomm_bd] at h2d
    rcases le_total ((G.dist a c : ℝ) + (G.dist d b : ℝ))
        ((G.dist a d : ℝ) + (G.dist c b : ℝ)) with hle | hle
    · rw [max_eq_right hle] at h2d
      have hmin : min (((G.dist a c : ℝ) + (G.dist a b : ℝ) - (G.dist c b : ℝ)) / 2)
          (((G.dist a d : ℝ) + (G.dist a b : ℝ) - (G.dist d b : ℝ)) / 2) =
            ((G.dist a c : ℝ) + (G.dist a b : ℝ) - (G.dist c b : ℝ)) / 2 :=
        min_eq_left (by linarith)
      rw [hmin] at hgp
      linarith
    · rw [max_eq_left hle] at h2d
      have hmin : min (((G.dist a c : ℝ) + (G.dist a b : ℝ) - (G.dist c b : ℝ)) / 2)
          (((G.dist a d : ℝ) + (G.dist a b : ℝ) - (G.dist d b : ℝ)) / 2) =
            ((G.dist a d : ℝ) + (G.dist a b : ℝ) - (G.dist d b : ℝ)) / 2 :=
        min_eq_right (by linarith)
      rw [hmin] at hgp
      linarith

end HyperbolicityDefinitions

end Papers.arxiv_2104_12523
