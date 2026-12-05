module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Graph-Theoretic Preliminaries and Local Fractional Metric Dimension

Preliminary constructions, linear-programming dual packing, extremal bounds, and Section 2 bridges
on canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib`, from Shahbaz Ali, Raúl M.
Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally symmetric
planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, formalized in Lean with
standard Lean axioms.

## Main declarations

* **True-twin swap & edge coalescence**: `trueTwinSwapIso`, `edgeCoalesceIso`,
  `EdgeCoalesceVert`, `edgeCoalesce`, `card_edgeCoalesce`.
* **Resolving-neighborhood & dimension bridges**: `nonResolvingNhd`, `nonResolvingFinset`,
  `localResolvingFinset_comm`, `mem_localResolvingFinset_iff_dist`,
  `mem_nonResolvingFinset_iff_dist`, `card_localResolvingFinset_eq_two_iff_isTrueTwin`,
  `Iso.card_localResolvingFinset_eq`, `Iso.minLocalResolvingCard_eq`,
  `isLocalMetricGenerator_of_isMetricGenerator`, `localMetricDim_le_metricDim`.
* **Fractional metric dimension & LP dual packing**: `IsResolvingFn`, `fracMetricDim`,
  `exists_isResolvingFn_sum_eq`, `fracMetricDim_le_of_isResolvingFn`, `Iso.fracMetricDim_eq`,
  `localFracMetricDim_ge_of_edge_weights`, `three_div_two_le_localFracMetricDim_of_triangle`.
* **General bounds & Lemma 2.1 (``)**: `localFracMetricDim_le_fracMetricDim`,
  `div_minLocalResolvingCard_le_half_card`, `localMetricDim_le_card_sub_diam`,
  `localFracMetricDim_eq_half_card_iff_forall_isTrueTwin`, `lemmaBenish`.

## Source correspondence

* `` (Section 2): `trueTwinSwapIso`, `edgeCoalesceIso`,
  `EdgeCoalesceVert`, `edgeCoalesce`, `card_edgeCoalesce`, `nonResolvingNhd`,
  `nonResolvingFinset`, `IsResolvingFn`, `fracMetricDim`, alongside upstream `SimpleGraph`
  declarations `IsTrueTwin`, `localResolvingNeighborhood`, `localResolvingFinset`,
  `minLocalResolvingCard`, `IsLocalMetricGenerator`, `localMetricDim`, `IsLocalResolvingFun`, and
  `localFracMetricDim`.
* ``: `lemmaBenish`, unifying ``
  (`localFracMetricDim_le_fracMetricDim`), ``
  (`SimpleGraph.card_div_sub_localMetricDim_le_localFracMetricDim`,
  `SimpleGraph.localFracMetricDim_le_card_div_minLocalResolvingCard`,
  `div_minLocalResolvingCard_le_half_card`), ``
  (`SimpleGraph.one_le_localFracMetricDim_of_exists_adj`,
  `SimpleGraph.localFracMetricDim_le_localMetricDim`, `localMetricDim_le_card_sub_diam`),
  bipartite characterization (`SimpleGraph.Connected.localFracMetricDim_eq_one_iff_isBipartite`),
  and half-order true-twin characterization
  (`localFracMetricDim_eq_half_card_iff_forall_isTrueTwin`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. True-Twin Swap Automorphism -/

section TrueTwins

variable {V : Type*}

private lemma adj_swap_of_isTrueTwin [DecidableEq V] {G : SimpleGraph V} {u v a b : V}
    (h : G.IsTrueTwin u v) (hab : G.Adj a b) :
    G.Adj (Equiv.swap u v a) (Equiv.swap u v b) := by
  rcases eq_or_ne a u with rfl | hau
  · rcases eq_or_ne b v with rfl | hbv
    · simpa using h.adj.symm
    · have hbu : b ≠ a := hab.ne.symm
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbu hbv]
      exact (h.adj_iff hbu hbv).mp hab
  · rcases eq_or_ne a v with rfl | hav
    · rcases eq_or_ne b u with rfl | hbu
      · simpa using h.adj
      · have hbv : b ≠ a := hab.ne.symm
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hbv]
        exact (h.adj_iff hbu hbv).mpr hab
    · rcases eq_or_ne b u with rfl | hbu
      · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
        exact ((h.adj_iff hau hav).mp hab.symm).symm
      · rcases eq_or_ne b v with rfl | hbv
        · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
          exact ((h.adj_iff hau hav).mpr hab.symm).symm
        · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]
          exact hab

/-- Swapping two true-twin vertices `u` and `v` defines an automorphism of `G`. -/
def trueTwinSwapIso [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : G.IsTrueTwin u v) :
    G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' :=
    ⟨fun hs ↦ by simpa [Equiv.swap_apply_self] using adj_swap_of_isTrueTwin h hs,
      adj_swap_of_isTrueTwin h⟩

@[simp, grind =]
theorem trueTwinSwapIso_apply [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.IsTrueTwin u v) (x : V) : trueTwinSwapIso h x = Equiv.swap u v x := by rfl

end TrueTwins

/-! ### 2. Edge Coalescence via Induced-Subgraph Gluing -/

section EdgeCoalescence

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ v₁ : V₁} {u₂ v₂ : V₂}

/-- The graph isomorphism between the two-vertex induced subgraphs on `{u₁, v₁}` and `{u₂, v₂}`
determined by adjacent pairs `h₁ : G₁.Adj u₁ v₁` and `h₂ : G₂.Adj u₂ v₂`, sending `u₁ ↦ u₂` and
`v₁ ↦ v₂`. -/
noncomputable def edgeCoalesceIso (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    G₁.induce ({u₁, v₁} : Set V₁) ≃g G₂.induce ({u₂, v₂} : Set V₂) := by
  classical
  exact
    { toFun := fun x ↦ if x.1 = u₁ then ⟨u₂, by simp⟩ else ⟨v₂, by simp⟩
      invFun := fun y ↦ if y.1 = u₂ then ⟨u₁, by simp⟩ else ⟨v₁, by simp⟩
      left_inv := by rintro ⟨x, rfl | rfl⟩ <;> simp [h₁.ne.symm, h₂.ne.symm]
      right_inv := by rintro ⟨y, rfl | rfl⟩ <;> simp [h₁.ne.symm, h₂.ne.symm]
      map_rel_iff' := by
        rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ <;> simp [h₁, h₂, h₁.symm, h₂.symm, h₁.ne.symm] }

@[simp, grind =]
theorem edgeCoalesceIso_apply_fst (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    (edgeCoalesceIso h₁ h₂ ⟨u₁, by simp⟩ : V₂) = u₂ := by simp [edgeCoalesceIso]

@[simp, grind =]
theorem edgeCoalesceIso_apply_snd (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    (edgeCoalesceIso h₁ h₂ ⟨v₁, by simp⟩ : V₂) = v₂ := by simp [edgeCoalesceIso, h₁.ne.symm]

/-- The vertex type of the edge coalescence of `G₁` and `G₂` along `u₁v₁` and `u₂v₂`. -/
abbrev EdgeCoalesceVert (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) : Type _ :=
  SimpleGraph.GluingVertex (edgeCoalesceIso h₁ h₂)

/-- The *edge coalescence* of `G₁` and `G₂` obtained by identifying the edges `u₁v₁` and `u₂v₂`
via `SimpleGraph.glue`. -/
noncomputable def edgeCoalesce (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    SimpleGraph (EdgeCoalesceVert h₁ h₂) :=
  SimpleGraph.glue (edgeCoalesceIso h₁ h₂)

theorem edgeCoalesce_def (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    edgeCoalesce h₁ h₂ = SimpleGraph.glue (edgeCoalesceIso h₁ h₂) := by rfl

/-- Vertex-count formula `|V(G₁ · G₂)| + 2 = |V₁| + |V₂|` for edge coalescence. -/
theorem card_edgeCoalesce [Fintype V₁] [Fintype V₂] (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂)
    [Fintype (EdgeCoalesceVert h₁ h₂)] :
    Fintype.card (EdgeCoalesceVert h₁ h₂) + 2 = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  let instS : Fintype ({u₁, v₁} : Set V₁) := inferInstance
  let e : Fin 2 ≃ ({u₁, v₁} : Set V₁) :=
    { toFun := fun i ↦ if i = 0 then ⟨u₁, by simp⟩ else ⟨v₁, by simp⟩
      invFun := fun x ↦ if x.1 = u₁ then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [h₁.ne.symm]
      right_inv := by rintro ⟨x, rfl | rfl⟩ <;> simp [h₁.ne.symm] }
  have hS : @Fintype.card ({u₁, v₁} : Set V₁) instS = 2 := by
    simpa using (@Fintype.card_congr _ _ _ instS e).symm
  have hglue := @SimpleGraph.card_gluingVertex_add _ _ _ _ _ _ (edgeCoalesceIso h₁ h₂) _ _ instS _
  rw [hS] at hglue
  exact hglue

end EdgeCoalescence

/-! ### 3. Resolving Neighborhood and Dimension Bridges -/

section ResolvingBridges

variable {V W : Type*}

/-- Complementary *non-resolving neighborhood*
$\overline{\mathcal{R}}\{v, w\} = V(G) \setminus \mathcal{R}\{v, w\}$. -/
def nonResolvingNhd (G : SimpleGraph V) (v w : V) : Set V := (G.localResolvingNeighborhood v w)ᶜ

theorem nonResolvingNhd_def (G : SimpleGraph V) (v w : V) :
    nonResolvingNhd G v w = (G.localResolvingNeighborhood v w)ᶜ := by rfl

@[simp, grind =]
theorem mem_nonResolvingNhd {G : SimpleGraph V} {v w u : V} :
    u ∈ nonResolvingNhd G v w ↔ G.edist u v = G.edist u w := by
  simp [nonResolvingNhd, SimpleGraph.mem_localResolvingNeighborhood_iff]

/-- Distance characterization of `nonResolvingNhd` on a connected graph. -/
theorem mem_nonResolvingNhd_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    {v w u : V} : u ∈ nonResolvingNhd G v w ↔ G.dist v u = G.dist w u := by
  simp only [nonResolvingNhd, Set.mem_compl_iff, hconn.mem_localResolvingNeighborhood_iff_dist,
    not_not, SimpleGraph.dist_comm]

/-- Finite complementary non-resolving neighborhood
$\overline{\mathcal{R}}\{v, w\} = V(G) \setminus \mathcal{R}\{v, w\}$ as a `Finset V`. -/
noncomputable def nonResolvingFinset [Fintype V] (G : SimpleGraph V) (v w : V) : Finset V := by
  classical exact Finset.univ \ G.localResolvingFinset s(v, w)

theorem nonResolvingFinset_def [Fintype V] (G : SimpleGraph V) (v w : V) :
    nonResolvingFinset G v w =
      let _ := Classical.decEq V
      Finset.univ \ G.localResolvingFinset s(v, w) := by rfl

@[simp, grind =]
theorem mem_nonResolvingFinset [Fintype V] {G : SimpleGraph V} {v w u : V} :
    u ∈ nonResolvingFinset G v w ↔ G.edist u v = G.edist u w := by
  classical
  simp [nonResolvingFinset, SimpleGraph.mem_localResolvingFinset_iff,
    SimpleGraph.edgeLocalResolvingNeighborhood_mk, SimpleGraph.mem_localResolvingNeighborhood_iff]

/-- Distance characterization of `nonResolvingFinset` on a connected graph. -/
theorem mem_nonResolvingFinset_iff_dist [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {v w u : V} :
    u ∈ nonResolvingFinset G v w ↔ G.dist v u = G.dist w u := by
  rw [mem_nonResolvingFinset]
  simpa [nonResolvingNhd] using mem_nonResolvingNhd_iff_dist hconn (v := v) (w := w)

/-- Distance characterization of `G.localResolvingFinset s(v, w)` on a connected graph. -/
theorem mem_localResolvingFinset_iff_dist [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {v w u : V} :
    u ∈ G.localResolvingFinset s(v, w) ↔ G.dist v u ≠ G.dist w u := by
  rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
    hconn.mem_localResolvingNeighborhood_iff_dist, SimpleGraph.dist_comm (u := v),
    SimpleGraph.dist_comm (u := w)]

/-- Symmetry of `G.localResolvingFinset s(v, w)` in its two vertex arguments. -/
theorem localResolvingFinset_comm [Fintype V] (G : SimpleGraph V) (v w : V) :
    G.localResolvingFinset s(v, w) = G.localResolvingFinset s(w, v) := by
  rw [Sym2.eq_swap]

/-- Symmetry of `nonResolvingFinset` in its two vertex arguments. -/
theorem nonResolvingFinset_comm [Fintype V] (G : SimpleGraph V) (v w : V) :
    nonResolvingFinset G v w = nonResolvingFinset G w v := by
  ext u; simp [eq_comm]

/-- Partition of `Fintype.card V` into `localResolvingFinset` and `nonResolvingFinset` sizes. -/
theorem card_localResolvingFinset_add_card_nonResolvingFinset [Fintype V] (G : SimpleGraph V)
    (v w : V) :
    (G.localResolvingFinset s(v, w)).card + (nonResolvingFinset G v w).card = Fintype.card V := by
  classical
  rw [nonResolvingFinset_def, add_comm]
  have h := Finset.card_sdiff_add_card_inter Finset.univ (G.localResolvingFinset s(v, w))
  simpa [Finset.univ_inter, Finset.card_univ] using h

/-- The left endpoint of an edge belongs to `G.localResolvingFinset s(v, w)`. -/
theorem mem_localResolvingFinset_left [Fintype V] {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w) : v ∈ G.localResolvingFinset s(v, w) := by
  rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
  exact G.left_mem_localResolvingNeighborhood h.ne

/-- The right endpoint of an edge belongs to `G.localResolvingFinset s(v, w)`. -/
theorem mem_localResolvingFinset_right [Fintype V] {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w) : w ∈ G.localResolvingFinset s(v, w) := by
  rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk]
  exact G.right_mem_localResolvingNeighborhood h.ne

/-- For adjacent vertices `v` and `w`, `(G.localResolvingFinset s(v, w)).card = 2` iff
`G.IsTrueTwin v w`. -/
theorem card_localResolvingFinset_eq_two_iff_isTrueTwin [Fintype V] {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w) : (G.localResolvingFinset s(v, w)).card = 2 ↔ G.IsTrueTwin v w := by
  classical
  have hsub : ({v, w} : Finset V) ⊆ G.localResolvingFinset s(v, w) := by
    rintro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact mem_localResolvingFinset_left h
    · rw [Finset.mem_singleton.mp hu]; exact mem_localResolvingFinset_right h
  have hpair : ({v, w} : Finset V).card = 2 := Finset.card_pair h.ne
  refine ⟨fun hcard ↦ ?_, fun htwin ↦ ?_⟩
  · have hEq : ({v, w} : Finset V) = G.localResolvingFinset s(v, w) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine SimpleGraph.isTrueTwin_iff.mpr ⟨h, fun u huv huw ↦ ?_⟩
    have hu_not : u ∉ G.localResolvingFinset s(v, w) := by rw [← hEq]; simp [huv, huw]
    rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff, not_not] at hu_not
    rw [← SimpleGraph.edist_eq_one_iff_adj, ← SimpleGraph.edist_eq_one_iff_adj,
      G.edist_comm (u := v), G.edist_comm (u := w), hu_not]
  · suffices G.localResolvingFinset s(v, w) ⊆ {v, w} by
      exact le_antisymm (hpair ▸ Finset.card_le_card this) (hpair ▸ Finset.card_le_card hsub)
    intro u hu
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hf := (trueTwinSwapIso htwin).edist_eq v u
    rw [trueTwinSwapIso_apply, trueTwinSwapIso_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at hf
    rw [SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
      SimpleGraph.mem_localResolvingNeighborhood_iff, G.edist_comm (u := u),
      G.edist_comm (u := u)] at hu
    exact hu hf.symm

/-- Graph isomorphisms preserve the cardinality of `localResolvingFinset`. -/
theorem Iso.card_localResolvingFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (v w : V) :
    (H.localResolvingFinset s(f v, f w)).card = (G.localResolvingFinset s(v, w)).card := by
  simpa [SimpleGraph.localResolvingCard_def] using
    SimpleGraph.Iso.localResolvingCard_map f s(v, w)

/-- Edge upper bound on `G.minLocalResolvingCard`. -/
theorem minLocalResolvingCard_le_of_adj [Fintype V] {G : SimpleGraph V} {v w : V}
    (hadj : G.Adj v w) : G.minLocalResolvingCard ≤ (G.localResolvingFinset s(v, w)).card := by
  simpa [SimpleGraph.localResolvingCard_def] using G.minLocalResolvingCard_le ⟨s(v, w), hadj⟩

/-- Universal lower bound on `G.minLocalResolvingCard`. -/
theorem le_minLocalResolvingCard_of_forall [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hadj : ∃ u w : V, G.Adj u w)
    (hk : ∀ u w : V, G.Adj u w → k ≤ (G.localResolvingFinset s(u, w)).card) :
    k ≤ G.minLocalResolvingCard := by
  obtain ⟨u, w, huw⟩ := hadj
  rw [SimpleGraph.minLocalResolvingCard_def]
  refine le_csInf ⟨_, ⟨s(u, w), huw⟩, rfl⟩ ?_
  rintro _ ⟨⟨e, he⟩, rfl⟩
  induction e with | h a b => exact hk a b he

/-- Graph isomorphisms preserve `minLocalResolvingCard`. -/
theorem Iso.minLocalResolvingCard_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) : G.minLocalResolvingCard = H.minLocalResolvingCard := by
  rw [SimpleGraph.minLocalResolvingCard_def, SimpleGraph.minLocalResolvingCard_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨e, he⟩, rfl⟩
    refine ⟨⟨e.map f, ?_⟩, ?_⟩
    · induction e with | h a b => exact f.map_adj_iff.mpr he
    · exact SimpleGraph.Iso.localResolvingCard_map f e
  · rintro ⟨⟨e, he⟩, rfl⟩
    refine ⟨⟨e.map f.symm, ?_⟩, ?_⟩
    · induction e with | h a b => exact f.symm.map_adj_iff.mpr he
    · exact SimpleGraph.Iso.localResolvingCard_map f.symm e

/-- Every metric generator of `G` is in particular a local metric generator of `G`. -/
theorem isLocalMetricGenerator_of_isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMetricGenerator S) : G.IsLocalMetricGenerator S :=
  fun _ _ hadj ↦ hS hadj.ne

/-- On any finite simple graph, `G.localMetricDim ≤ G.metricDim`. -/
theorem localMetricDim_le_metricDim [Finite V] (G : SimpleGraph V) :
    G.localMetricDim ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  exact (SimpleGraph.localMetricDim_le_of_isLocalMetricGenerator
    (isLocalMetricGenerator_of_isMetricGenerator hS)).trans_eq hcard

end ResolvingBridges

/-! ### 4. Fractional Metric Dimension and Dual Edge-Weight Packing -/

section FractionalMetricDimensions

variable {V W : Type*}

/-- A map `ϑ : V → ℝ` is a *resolving function* of a finite simple graph `G` if `ϑ` takes values
in `[0, 1]` and sums to at least `1` on `G.localResolvingFinset s(v, w)` whenever `v ≠ w`. -/
def IsResolvingFn [Fintype V] (G : SimpleGraph V) (ϑ : V → ℝ) : Prop :=
  (∀ u, 0 ≤ ϑ u ∧ ϑ u ≤ 1) ∧
    ∀ ⦃v w : V⦄, v ≠ w → 1 ≤ ∑ u ∈ G.localResolvingFinset s(v, w), ϑ u

theorem isResolvingFn_def [Fintype V] (G : SimpleGraph V) (ϑ : V → ℝ) :
    IsResolvingFn G ϑ ↔
      (∀ u, 0 ≤ ϑ u ∧ ϑ u ≤ 1) ∧
        ∀ ⦃v w : V⦄, v ≠ w → 1 ≤ ∑ u ∈ G.localResolvingFinset s(v, w), ϑ u := Iff.rfl

/-- Every resolving function of `G` is in particular a local resolving function of `G`. -/
theorem IsResolvingFn.isLocalResolvingFun [Fintype V] {G : SimpleGraph V} {ϑ : V → ℝ}
    (h : IsResolvingFn G ϑ) : G.IsLocalResolvingFun ϑ :=
  (SimpleGraph.isLocalResolvingFun_iff G ϑ).mpr ⟨h.1, fun _ _ hadj ↦ h.2 hadj.ne⟩

/-- The *fractional metric dimension* $\dim_{\mathrm{f}}(G)$ of a finite simple graph `G`. -/
noncomputable def fracMetricDim [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {x : ℝ | ∃ ϑ : V → ℝ, IsResolvingFn G ϑ ∧ ∑ u : V, ϑ u = x}

theorem fracMetricDim_def [Fintype V] (G : SimpleGraph V) :
    fracMetricDim G = sInf {x : ℝ | ∃ ϑ : V → ℝ, IsResolvingFn G ϑ ∧ ∑ u : V, ϑ u = x} := by rfl

private lemma continuous_sum_apply (s : Finset V) :
    Continuous (fun ϑ : V → ℝ ↦ ∑ u ∈ s, ϑ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun ϑ : V → ℝ ↦ ∑ u ∈ insert a s, ϑ u) =
        fun ϑ ↦ ϑ a + ∑ u ∈ s, ϑ u := funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]
    exact (continuous_apply a).add ih

/-- Every finite simple graph attains its fractional metric dimension at an optimal resolving
function. -/
theorem exists_isResolvingFn_sum_eq [Fintype V] (G : SimpleGraph V) :
    ∃ ϑ : V → ℝ, IsResolvingFn G ϑ ∧ ∑ u : V, ϑ u = fracMetricDim G := by
  have hsub : ∀ ϑ, IsResolvingFn G ϑ → ∀ u, 0 ≤ ϑ u ∧ ϑ u ≤ 1 := fun _ h ↦ h.1
  have hne : ∃ ϑ : V → ℝ, IsResolvingFn G ϑ :=
    ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun v w hvw ↦ by
      have hv : v ∈ G.localResolvingFinset s(v, w) := by
        rw [SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk]
        exact G.left_mem_localResolvingNeighborhood hvw
      simpa using (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v, hv⟩) :
        (1 : ℝ) ≤ ((G.localResolvingFinset s(v, w)).card : ℝ))⟩
  have hclosed : IsClosed {ϑ : V → ℝ | IsResolvingFn G ϑ} := by
    have hEq : {ϑ : V → ℝ | IsResolvingFn G ϑ} =
        (⋂ u : V, {ϑ : V → ℝ | 0 ≤ ϑ u} ∩ {ϑ : V → ℝ | ϑ u ≤ 1}) ∩
          ⋂ (v : V) (w : V) (_ : v ≠ w),
            {ϑ : V → ℝ | 1 ≤ ∑ u ∈ G.localResolvingFinset s(v, w), ϑ u} := by
      ext ϑ; simp [IsResolvingFn]
    rw [hEq]
    exact (isClosed_iInter fun u ↦
        (isClosed_le continuous_const (continuous_apply u)).inter
          (isClosed_le (continuous_apply u) continuous_const)).inter
      (isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_sum_apply _))
  have hC : IsCompact {ϑ : V → ℝ | IsResolvingFn G ϑ} :=
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hclosed fun ϑ hϑ u _ ↦ hsub ϑ hϑ u
  obtain ⟨ϑ₀, hϑ₀, hmin⟩ :=
    hC.exists_isMinOn hne (continuous_sum_apply (Finset.univ : Finset V)).continuousOn
  exact ⟨ϑ₀, hϑ₀, le_antisymm
    (le_csInf ⟨_, ϑ₀, hϑ₀, rfl⟩ (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmin hϑ))
    (csInf_le ⟨_, by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmin hϑ⟩ ⟨ϑ₀, hϑ₀, rfl⟩)⟩

/-- Any resolving function `ϑ` gives the upper bound `fracMetricDim G ≤ ∑ u, ϑ u`. -/
theorem fracMetricDim_le_of_isResolvingFn [Fintype V] {G : SimpleGraph V} {ϑ : V → ℝ}
    (h : IsResolvingFn G ϑ) : fracMetricDim G ≤ ∑ u : V, ϑ u :=
  csInf_le ⟨0, by rintro _ ⟨ϑ', hϑ', rfl⟩; exact Finset.sum_nonneg fun u _ ↦ (hϑ'.1 u).1⟩
    ⟨ϑ, h, rfl⟩

private lemma map_localResolvingFinset [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (v w : V) :
    (G.localResolvingFinset s(v, w)).map f.toEquiv.toEmbedding =
      H.localResolvingFinset s(f v, f w) := by
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
    SimpleGraph.mem_localResolvingFinset_iff, SimpleGraph.edgeLocalResolvingNeighborhood_mk,
    SimpleGraph.mem_localResolvingNeighborhood_iff]
  refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ by rwa [f.edist_eq, f.edist_eq], fun h ↦ ⟨f.symm y, ?_,
    f.apply_symm_apply y⟩⟩
  have h1 := f.edist_eq (f.symm y) v; have h2 := f.edist_eq (f.symm y) w
  rw [f.apply_symm_apply] at h1 h2; rwa [← h1, ← h2]

private lemma sum_localResolvingFinset_comp_symm [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (ϑ : V → ℝ) (x y : W) :
    ∑ z ∈ H.localResolvingFinset s(x, y), ϑ (f.symm z) =
      ∑ u ∈ G.localResolvingFinset s(f.symm x, f.symm y), ϑ u := by
  conv_lhs =>
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, ← map_localResolvingFinset f]
  rw [Finset.sum_map]; simp

private lemma isResolvingFn_comp_symm [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) {ϑ : V → ℝ} (h : IsResolvingFn G ϑ) :
    IsResolvingFn H (ϑ ∘ f.symm) :=
  ⟨fun y ↦ h.1 (f.symm y), fun x y hxy ↦
    (sum_localResolvingFinset_comp_symm f ϑ x y).symm ▸ h.2 (f.symm.injective.ne hxy)⟩

/-- Graph isomorphisms preserve the fractional metric dimension. -/
theorem Iso.fracMetricDim_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : fracMetricDim G = fracMetricDim H := by
  refine congrArg sInf (Set.ext fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨ϑ, hϑ, rfl⟩
    exact ⟨ϑ ∘ f.symm, isResolvingFn_comp_symm f hϑ, Equiv.sum_comp f.symm.toEquiv ϑ⟩
  · rintro ⟨ϑ, hϑ, rfl⟩
    exact ⟨ϑ ∘ f, isResolvingFn_comp_symm f.symm hϑ, Equiv.sum_comp f.toEquiv ϑ⟩

/-- Dual linear-programming lower bound for `G.localFracMetricDim` from non-negative edge weights
`y i` packing to at most `1` on every vertex's incident resolving neighborhoods. -/
theorem localFracMetricDim_ge_of_edge_weights {ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (s : Finset ι) (uF vF : ι → V) (y : ι → ℝ)
    (hedges : ∀ i ∈ s, 0 ≤ y i ∧ G.Adj (uF i) (vF i))
    (hpack : ∀ w : V, (∑ i ∈ s with w ∈ G.localResolvingFinset s(uF i, vF i), y i) ≤ 1) :
    ∑ i ∈ s, y i ≤ G.localFracMetricDim := by
  refine G.le_localFracMetricDim_of_forall fun ϑ hϑ ↦ ?_
  have hϑ' := (SimpleGraph.isLocalResolvingFun_iff G ϑ).mp hϑ
  calc
    ∑ i ∈ s, y i
      ≤ ∑ i ∈ s, y i * ∑ w ∈ G.localResolvingFinset s(uF i, vF i), ϑ w :=
        Finset.sum_le_sum fun i hi ↦ le_mul_of_one_le_right (hedges i hi).1 (hϑ'.2 (hedges i hi).2)
    _ = ∑ i ∈ s, ∑ w : V,
          if w ∈ G.localResolvingFinset s(uF i, vF i) then y i * ϑ w else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ w : V, (∑ i ∈ s with w ∈ G.localResolvingFinset s(uF i, vF i), y i) * ϑ w := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ w : V, 1 * ϑ w :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hpack w) (hϑ'.1 w).1
    _ = ∑ w : V, ϑ w := by simp

private lemma edist_le_one_add_of_adj {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) (w : V) :
    G.edist x w ≤ G.edist y w + 1 := by
  calc
    G.edist x w ≤ G.edist x y + G.edist y w := G.edist_triangle
    _ = 1 + G.edist y w := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy]
    _ = G.edist y w + 1 := add_comm _ _

/-- Any finite simple graph containing a triangle `{a, b, c}` satisfies
`3 / 2 ≤ G.localFracMetricDim`. -/
theorem three_div_two_le_localFracMetricDim_of_triangle [Fintype V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (3 : ℝ) / 2 ≤ G.localFracMetricDim := by
  classical
  let uF : Fin 3 → V := ![a, b, c]; let vF : Fin 3 → V := ![b, c, a]
  rw [← (by norm_num : (∑ _i ∈ (Finset.univ : Finset (Fin 3)), (1 / 2 : ℝ)) = 3 / 2)]
  refine localFracMetricDim_ge_of_edge_weights Finset.univ uF vF (fun _ ↦ 1 / 2) ?_ ?_
  · intro i _; refine ⟨by norm_num, ?_⟩; fin_cases i
    · exact hab
    · exact hbc
    · exact hca
  · intro w
    let T : Finset (Fin 3) :=
      Finset.univ.filter fun i ↦ w ∈ G.localResolvingFinset s(uF i, vF i)
    have hT_card : T.card ≤ 2 := by
      by_contra hlt
      have hT : T = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ T) (by simp; omega)
      have hm0 : (0 : Fin 3) ∈ T := by rw [hT]; exact Finset.mem_univ _
      have hm1 : (1 : Fin 3) ∈ T := by rw [hT]; exact Finset.mem_univ _
      have hm2 : (2 : Fin 3) ∈ T := by rw [hT]; exact Finset.mem_univ _
      have h0 : G.edist w a ≠ G.edist w b := by
        simpa [T, uF, vF, SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] using hm0
      have h1 : G.edist w b ≠ G.edist w c := by
        simpa [T, uF, vF, SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] using hm1
      have h2 : G.edist w c ≠ G.edist w a := by
        simpa [T, uF, vF, SimpleGraph.mem_localResolvingFinset_iff,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] using hm2
      have hab1 := edist_le_one_add_of_adj hab w
      have hba1 := edist_le_one_add_of_adj hab.symm w
      have hbc1 := edist_le_one_add_of_adj hbc w
      have hcb1 := edist_le_one_add_of_adj hbc.symm w
      have hca1 := edist_le_one_add_of_adj hca w
      have hac1 := edist_le_one_add_of_adj hca.symm w
      simp only [G.edist_comm (u := w)] at h0 h1 h2
      rcases eq_or_ne (G.edist a w) ⊤ with haT | haT
      · rw [haT] at hab1
        have htop : (⊤ : ℕ∞) ≤ G.edist b w + 1 := hab1
        have hbT : G.edist b w = ⊤ := by
          rcases eq_or_ne (G.edist b w) ⊤ with hb | hb
          · exact hb
          · lift G.edist b w to ℕ using hb with db
            simp at htop
        exact h0 (haT.trans hbT.symm)
      · have hbT : G.edist b w ≠ ⊤ := fun hbT ↦ by
          rw [hbT] at hba1
          have htop : (⊤ : ℕ∞) ≤ G.edist a w + 1 := hba1
          lift G.edist a w to ℕ using haT with da
          simp at htop
        have hcT : G.edist c w ≠ ⊤ := fun hcT ↦ by
          rw [hcT] at hca1
          have htop : (⊤ : ℕ∞) ≤ G.edist a w + 1 := hca1
          lift G.edist a w to ℕ using haT with da
          simp at htop
        lift G.edist a w to ℕ using haT with da
        lift G.edist b w to ℕ using hbT with db
        lift G.edist c w to ℕ using hcT with dc
        norm_cast at h0 h1 h2 hab1 hba1 hbc1 hcb1 hca1 hac1
        omega
    have hcast : (T.card : ℝ) ≤ 2 := Nat.cast_le.mpr hT_card
    have heval : (∑ i ∈ Finset.univ with w ∈ G.localResolvingFinset s(uF i, vF i),
        (1 / 2 : ℝ)) = (T.card : ℝ) * (1 / 2) := by simp [T]
    linarith

end FractionalMetricDimensions

/-! ### 5. Section 2 Extremal Bounds and `` -/

section WalkHelpers

variable {V : Type*}

private lemma dist_le_add_one_of_adj {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) (w : V) :
    G.dist x w ≤ G.dist y w + 1 := by
  by_cases hyw : G.Reachable y w
  · obtain ⟨p, hp⟩ := hyw.exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy p)).trans_eq (by simp [hp])
  · have hxw : ¬ G.Reachable x w := fun h ↦ hyw (hxy.symm.reachable.trans h)
    simp [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hxw)]

private lemma walk_dist_start_getVert_le {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ i : ℕ, i ≤ p.length → G.dist x (p.getVert i) ≤ i
  | 0, _ => by simp
  | i + 1, hi => by
    have hi_lt : i < p.length := by omega
    have hih := walk_dist_start_getVert_le p i hi_lt.le
    have htr : G.dist x (p.getVert (i + 1)) ≤ G.dist x (p.getVert i) + 1 := by
      simpa [SimpleGraph.dist_comm] using
        dist_le_add_one_of_adj (p.adj_getVert_succ hi_lt).symm x
    omega

private lemma walk_dist_getVert_end_le {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ k i : ℕ, i + k = p.length → G.dist (p.getVert i) y ≤ k
  | 0, i, hik => by
    have hi : i = p.length := by omega
    rw [hi, SimpleGraph.Walk.getVert_length, SimpleGraph.dist_self]
  | k + 1, i, hik => by
    have hi_lt : i < p.length := by omega
    have hih := walk_dist_getVert_end_le p k (i + 1) (by omega)
    have htr := dist_le_add_one_of_adj (p.adj_getVert_succ hi_lt) y
    omega

private lemma closedNhdSet_eq_iff {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    insert u (G.neighborSet u) = insert v (G.neighborSet v) ↔ G.IsTrueTwin u v :=
  (and_iff_right huv).symm.trans SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.symm

end WalkHelpers

section GeneralBounds

variable {V : Type*} [Fintype V]

private lemma exists_adj_of_connected_card {G : SimpleGraph V} (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) : ∃ u v : V, G.Adj u v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨u, _, hadj⟩

/-- On any finite simple graph, $\mathrm{ldim}_{\mathrm{f}}(G) \le \dim_{\mathrm{f}}(G)$. -/
theorem localFracMetricDim_le_fracMetricDim (G : SimpleGraph V) :
    G.localFracMetricDim ≤ fracMetricDim G := by
  obtain ⟨ϑ, hϑ, hsum⟩ := exists_isResolvingFn_sum_eq G
  exact (G.localFracMetricDim_le_of_isLocalResolvingFun hϑ.isLocalResolvingFun).trans_eq hsum

/-- Upper bound $\frac{n}{\ell(G)} \le \frac{n}{2}$ on any finite simple graph with at least one
edge. -/
theorem div_minLocalResolvingCard_le_half_card {G : SimpleGraph V} (hadj : ∃ u v : V, G.Adj u v) :
    (Fintype.card V : ℝ) / (G.minLocalResolvingCard : ℝ) ≤ (Fintype.card V : ℝ) / 2 :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_two
    (Nat.ofNat_le_cast.mpr (G.two_le_minLocalResolvingCard hadj))

/-- On any finite connected graph, $\mathrm{ldim}(G) \le |V(G)| - \mathrm{diam}(G)$. -/
theorem localMetricDim_le_card_sub_diam {G : SimpleGraph V} (hconn : G.Connected) :
    G.localMetricDim ≤ Fintype.card V - G.diam := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, y, hxy_diam⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_len⟩ := (hconn x y).exists_walk_length_eq_dist
  set D := G.diam; have hpD : p.length = D := hp_len.trans hxy_diam
  have hgeod : ∀ i : ℕ, i ≤ D → G.dist x (p.getVert i) = i := fun i hi ↦ by
    have := walk_dist_start_getVert_le p i (by omega)
    have := walk_dist_getVert_end_le p (D - i) i (by omega)
    have htri : D ≤ G.dist x (p.getVert i) + G.dist (p.getVert i) y :=
      hxy_diam ▸ hconn.dist_triangle
    omega
  let T : Finset V := (Finset.Icc 1 D).image p.getVert
  have hT_card : T.card = D := by
    rw [Finset.card_image_of_injOn]; · simp
    intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact (hgeod i hi.2).symm.trans (hij ▸ hgeod j hj.2)
  have hx_not_T : x ∉ T := fun hxT ↦ by
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hxT; rw [Finset.mem_Icc] at hi
    have hdi := hgeod i hi.2; rw [hpi, SimpleGraph.dist_self] at hdi; omega
  let S : Finset V := Finset.univ \ T
  have hS_res : G.IsLocalMetricGenerator (S : Set V) :=
    (hconn.isLocalMetricGenerator_iff_dist (S : Set V)).mpr fun v w hadj ↦ by
      by_cases hv : v ∈ S
      · exact ⟨v, hv, by
          rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; decide⟩
      · by_cases hw : w ∈ S
        · exact ⟨w, hw, by
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm, SimpleGraph.dist_self]; decide⟩
        · have hvT : v ∈ T := by
            by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
          have hwT : w ∈ T := by
            by_contra hnot; exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvT
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwT
          rw [Finset.mem_Icc] at hi hj
          refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_T⟩, ?_⟩
          rw [hgeod i hi.2, hgeod j hj.2]
          exact fun hij ↦ hadj.ne (hij ▸ rfl)
  exact (SimpleGraph.localMetricDim_le_of_isLocalMetricGenerator hS_res).trans_eq
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT_card])

/-- On any finite simple graph, $\mathrm{ldim}_{\mathrm{f}}(G) = \frac{|V(G)|}{2}$ if and only if
every vertex in `V` has a true twin vertex. -/
theorem localFracMetricDim_eq_half_card_iff_forall_isTrueTwin (G : SimpleGraph V) :
    G.localFracMetricDim = (Fintype.card V : ℝ) / 2 ↔ ∀ u : V, ∃ v : V, G.IsTrueTwin u v := by
  classical
  refine ⟨fun hdim ↦ ?_, fun htwin ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨u₀, hu₀⟩ := hnot
    let ϑ : V → ℝ := fun x ↦ if x = u₀ then 0 else 1 / 2
    have hres : G.IsLocalResolvingFun ϑ := by
      refine (SimpleGraph.isLocalResolvingFun_iff G ϑ).mpr
        ⟨fun x ↦ by dsimp [ϑ]; split_ifs <;> norm_num, fun v w hadj ↦ ?_⟩
      let R := (G.localResolvingFinset s(v, w)).erase u₀
      have hR_card : 2 ≤ R.card := by
        rcases eq_or_ne u₀ v with rfl | hvu
        · have hne2 : (G.localResolvingFinset s(u₀, w)).card ≠ 2 :=
            mt (card_localResolvingFinset_eq_two_iff_isTrueTwin hadj).mp (hu₀ w)
          have hge2 : 2 ≤ (G.localResolvingFinset s(u₀, w)).card := by
            simpa [SimpleGraph.localResolvingCard_def] using
              G.two_le_localResolvingCard (e := ⟨s(u₀, w), hadj⟩)
          have her := Finset.card_erase_of_mem (mem_localResolvingFinset_left hadj)
          dsimp [R]; omega
        · rcases eq_or_ne u₀ w with rfl | hwu
          · have hne2 : (G.localResolvingFinset s(v, u₀)).card ≠ 2 :=
              localResolvingFinset_comm G v u₀ ▸
                mt (card_localResolvingFinset_eq_two_iff_isTrueTwin hadj.symm).mp (hu₀ v)
            have hge2 : 2 ≤ (G.localResolvingFinset s(v, u₀)).card := by
              simpa [SimpleGraph.localResolvingCard_def] using
                G.two_le_localResolvingCard (e := ⟨s(v, u₀), hadj⟩)
            have her := Finset.card_erase_of_mem (mem_localResolvingFinset_right hadj)
            dsimp [R]; omega
          · have hsub : ({v, w} : Finset V) ⊆ R := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_erase.mpr ⟨hvu.symm, mem_localResolvingFinset_left hadj⟩
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_erase.mpr ⟨hwu.symm, mem_localResolvingFinset_right hadj⟩
            simpa [Finset.card_pair hadj.ne] using Finset.card_le_card hsub
      have hsumR : ∑ x ∈ R, ϑ x = (R.card : ℝ) * (1 / 2) := by
        have hc : ∑ x ∈ R, ϑ x = ∑ _x ∈ R, (1 / 2 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [ϑ, (Finset.mem_erase.mp hx).1]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hle : ∑ x ∈ R, ϑ x ≤ ∑ x ∈ G.localResolvingFinset s(v, w), ϑ x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u₀ _)
          fun x _ _ ↦ by dsimp [ϑ]; split_ifs <;> norm_num
      have : (2 : ℝ) ≤ (R.card : ℝ) := Nat.ofNat_le_cast.mpr hR_card; linarith
    have hsum_ϑ : ∑ x : V, ϑ x = ((Fintype.card V : ℝ) - 1) / 2 := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
      have herase : ∑ x : V, ϑ x = ∑ x ∈ Finset.univ.erase u₀, (1 / 2 : ℝ) := by
        rw [← Finset.sum_erase_add Finset.univ ϑ (Finset.mem_univ u₀)]
        simp only [ϑ, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]; ring
    have := (G.localFracMetricDim_le_of_isLocalResolvingFun hres).trans_eq hsum_ϑ; linarith
  · have hub : G.localFracMetricDim ≤ (Fintype.card V : ℝ) / 2 := by
      let ϑ : V → ℝ := fun _ ↦ 1 / 2
      have hres : G.IsLocalResolvingFun ϑ :=
        (SimpleGraph.isLocalResolvingFun_iff G ϑ).mpr
          ⟨fun _ ↦ by dsimp [ϑ]; norm_num, fun v w hadj ↦ by
            have h2 : (2 : ℝ) ≤ ((G.localResolvingFinset s(v, w)).card : ℝ) := by
              have hcard := G.two_le_localResolvingCard (e := ⟨s(v, w), hadj⟩)
              rw [SimpleGraph.localResolvingCard_def] at hcard
              exact Nat.ofNat_le_cast.mpr hcard
            have hs : ∑ _u ∈ G.localResolvingFinset s(v, w), (1 / 2 : ℝ) =
                ((G.localResolvingFinset s(v, w)).card : ℝ) * (1 / 2) := by simp
            dsimp [ϑ]; linarith⟩
      exact (G.localFracMetricDim_le_of_isLocalResolvingFun hres).trans_eq
        (by simp [ϑ, div_eq_mul_inv])
    refine le_antisymm hub (G.le_localFracMetricDim_of_forall fun ϑ hϑ ↦ ?_)
    have hϑ' := (SimpleGraph.isLocalResolvingFun_iff G ϑ).mp hϑ
    let C : V → Finset V := fun u ↦
      Finset.univ.filter fun v ↦ insert v (G.neighborSet v) = insert u (G.neighborSet u)
    have hC_eq : ∀ {u x : V},
        insert x (G.neighborSet x) = insert u (G.neighborSet u) → C x = C u :=
      fun hEq ↦ by ext z; simp [C, hEq]
    have hC_card_ge : ∀ u : V, 2 ≤ (C u).card := fun u ↦ by
      obtain ⟨v, huv⟩ := htwin u
      have hEq : insert v (G.neighborSet v) = insert u (G.neighborSet u) :=
        (SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.mp huv.symm).2
      have hsub : ({u, v} : Finset V) ⊆ C u := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [C]
        · rw [Finset.mem_singleton.mp hz]; simp [C, hEq]
      simpa [Finset.card_pair huv.ne] using Finset.card_le_card hsub
    have hclass_bound : ∀ u : V, ((C u).card : ℝ) / 2 ≤ ∑ x ∈ C u, ϑ x := fun u ↦ by
      set c := (C u).card; have hc2 := hC_card_ge u; have hc1 : 1 ≤ c := by omega
      have hpair_ge : ∀ x ∈ C u, ∀ y ∈ (C u).erase x, (1 : ℝ) ≤ ϑ x + ϑ y := fun x hx y hy ↦ by
        have htxy := (closedNhdSet_eq_iff (Finset.mem_erase.mp hy).1.symm).mp
          ((Finset.mem_filter.mp hx).2.trans
            (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2.symm)
        have hsub : ({x, y} : Finset V) ⊆ G.localResolvingFinset s(x, y) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
          · exact mem_localResolvingFinset_left htxy.adj
          · rw [Finset.mem_singleton.mp hz]; exact mem_localResolvingFinset_right htxy.adj
        have hR_eq : G.localResolvingFinset s(x, y) = {x, y} :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [(card_localResolvingFinset_eq_two_iff_isTrueTwin htxy.adj).mpr htxy,
              Finset.card_pair htxy.ne])).symm
        simpa [hR_eq, Finset.sum_pair htxy.ne] using hϑ'.2 htxy.adj
      have h1 : ∑ x ∈ C u, ∑ _y ∈ (C u).erase x, (1 : ℝ) ≤
          ∑ x ∈ C u, ∑ y ∈ (C u).erase x, (ϑ x + ϑ y) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair_ge x hx y hy
      have hlhs : (∑ x ∈ C u, ∑ _y ∈ (C u).erase x, (1 : ℝ)) = (c : ℝ) * ((c : ℝ) - 1) := by
        rw [Finset.sum_congr rfl fun x hx ↦ show (∑ _y ∈ (C u).erase x, (1 : ℝ)) = (c : ℝ) - 1 by
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul, mul_one,
            Nat.cast_sub hc1, Nat.cast_one], Finset.sum_const, nsmul_eq_mul]
      have hrhs : (∑ x ∈ C u, ∑ y ∈ (C u).erase x, (ϑ x + ϑ y)) =
          2 * ((c : ℝ) - 1) * ∑ x ∈ C u, ϑ x := by
        have hinner : ∀ x ∈ C u, (∑ y ∈ (C u).erase x, (ϑ x + ϑ y)) =
            ((c : ℝ) - 2) * ϑ x + ∑ y ∈ C u, ϑ y := fun x hx ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hx,
            nsmul_eq_mul, Nat.cast_sub hc1, Nat.cast_one]
          have := Finset.sum_erase_add (C u) ϑ hx; linarith
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]; ring
      rw [hlhs, hrhs] at h1
      have : (2 : ℝ) ≤ (c : ℝ) := Nat.ofNat_le_cast.mpr hc2; nlinarith
    have hdiv_bound : ∀ u : V, (1 / 2 : ℝ) ≤ (∑ x ∈ C u, ϑ x) / ((C u).card : ℝ) := fun u ↦ by
      rw [div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr (by have := hC_card_ge u; omega))]
      have := hclass_bound u; linarith
    calc
      (Fintype.card V : ℝ) / 2 = ∑ _u : V, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ u : V, (∑ x ∈ C u, ϑ x) / ((C u).card : ℝ) := Finset.sum_le_sum fun u _ ↦ hdiv_bound u
      _ = ∑ u : V, ∑ x : V,
            if insert x (G.neighborSet x) = insert u (G.neighborSet u) then
              ϑ x * ((C x).card : ℝ)⁻¹
            else 0 := Finset.sum_congr rfl fun u _ ↦ by
          rw [div_eq_mul_inv, Finset.sum_mul,
            Finset.sum_congr rfl fun x hx ↦ show ϑ x * ((C u).card : ℝ)⁻¹ =
              ϑ x * ((C x).card : ℝ)⁻¹ by rw [hC_eq (Finset.mem_filter.mp hx).2],
            ← Finset.sum_filter]
      _ = ∑ x : V, ∑ u ∈ C x, ϑ x * ((C x).card : ℝ)⁻¹ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [show ∀ u : V,
            (insert x (G.neighborSet x) = insert u (G.neighborSet u)) ↔ u ∈ C x from
              fun u ↦ by simp [C, eq_comm],
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ x : V, ϑ x := Finset.sum_congr rfl fun x _ ↦ by
          have hc_ne : ((C x).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := hC_card_ge x; omega)
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc_ne]

/-- Unified local fractional metric dimension bounds for every finite connected simple graph `G`
of order `n ≥ 2`, relating `G.localFracMetricDim` to `fracMetricDim G`, `G.localMetricDim`,
`G.minLocalResolvingCard`, `G.diam`, bipartiteness, and true-twin existence. -/
theorem lemmaBenish {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.localFracMetricDim ≤ fracMetricDim G ∧
    ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (G.localMetricDim : ℝ) + 1) ≤
        G.localFracMetricDim ∧
      G.localFracMetricDim ≤ (Fintype.card V : ℝ) / (G.minLocalResolvingCard : ℝ) ∧
      (Fintype.card V : ℝ) / (G.minLocalResolvingCard : ℝ) ≤ (Fintype.card V : ℝ) / 2) ∧
    (1 ≤ G.localFracMetricDim ∧
      G.localFracMetricDim ≤ (G.localMetricDim : ℝ) ∧
      G.localMetricDim ≤ Fintype.card V - G.diam) ∧
    (G.localFracMetricDim = 1 ↔ G.IsBipartite) ∧
    (G.localFracMetricDim = (Fintype.card V : ℝ) / 2 ↔
      ∀ u : V, ∃ v : V, G.IsTrueTwin u v) := by
  have hadj := exists_adj_of_connected_card hconn hn
  have hL : G.localMetricDim ≤ Fintype.card V := G.localMetricDim_le_card
  have hcast : (((Fintype.card V - G.localMetricDim + 1 : ℕ) : ℝ)) =
      (Fintype.card V : ℝ) - (G.localMetricDim : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hL, Nat.cast_one]
  refine ⟨localFracMetricDim_le_fracMetricDim G, ?_, ?_,
    hconn.localFracMetricDim_eq_one_iff_isBipartite hn,
    localFracMetricDim_eq_half_card_iff_forall_isTrueTwin G⟩
  · refine ⟨?_, G.localFracMetricDim_le_card_div_minLocalResolvingCard hadj,
      div_minLocalResolvingCard_le_half_card hadj⟩
    simpa [hcast] using G.card_div_sub_localMetricDim_le_localFracMetricDim hadj
  · exact ⟨G.one_le_localFracMetricDim_of_exists_adj hadj,
      G.localFracMetricDim_le_localMetricDim, localMetricDim_le_card_sub_diam hconn⟩

end GeneralBounds

end Papers.arxiv_2105_07808
