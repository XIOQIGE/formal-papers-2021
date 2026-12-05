module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Basic.Countable.Small
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Countable

/-!
# Locally-Regular and `(k, t)`-Regular Graphs: Basic Conditions, Products, and Large Valency

This module formalizes the foundational definitions, necessary conditions, graph-product
constructions, and large-valency existence results for locally-regular and `(k, t)`-regular
simple graphs on arbitrary (possibly infinite) vertex sets from Conder, Schillewaert, and
Verret, *Parameters for certain locally-regular graphs* (`arXiv:2112.00276v1`), proved under
standard Lean axioms.

All simple graphs are permitted to have infinite vertex sets while having finite vertex
valencies; cardinalities of neighbor sets and common-neighbor sets are guarded by explicit
`Set.Finite` witnesses alongside `Set.ncard`.

## Main declarations

- `Papers.arxiv_2112_00276.localGraph`: the induced subgraph `G_v` on `G.neighborSet v`,
  together with neighborhood bijections to `G.commonNeighbors v w.1` and isomorphism bridges.
- `Papers.arxiv_2112_00276.IsValencyRegular`, `Papers.arxiv_2112_00276.IsLocallyRegular`,
  `Papers.arxiv_2112_00276.IsKTRegular`, `Papers.arxiv_2112_00276.ExistsKTRegular`,
  `Papers.arxiv_2112_00276.IsArcTransitive`: core predicates, finite/`LocallyFinite`/SRG
  characterizations, isomorphism invariance, and universe-polymorphic transfer via countable
  connected-component metric balls.
- `Papers.arxiv_2112_00276.isKTRegular_iff_commonNeighbors`,
  `Papers.arxiv_2112_00276.isKTRegular_iff_forall_connectedComponent`,
  `Papers.arxiv_2112_00276.t_add_one_le_and_even_of_isKTRegular`: triangle/common-neighbor
  characterization, connected-component reduction, and Handshaking necessary conditions.
- `Papers.arxiv_2112_00276.IsKTRegular.boxProd`,
  `Papers.arxiv_2112_00276.IsKTRegular.lexProd_bot`,
  `Papers.arxiv_2112_00276.IsKTRegular.tensorProd`: Cartesian, lexicographic, and tensor
  product permanence for `(k, t)`-regularity.
- `Papers.arxiv_2112_00276.isKTRegular_completeGraph_fin`,
  `Papers.arxiv_2112_00276.nonempty_iso_completeGraph_of_connected_isKTRegular_pred`,
  `Papers.arxiv_2112_00276.exists_mul_add_mul_eq_of_coprime`,
  `Papers.arxiv_2112_00276.existsKTRegular_of_even_of_sq_add_le`,
  `Papers.arxiv_2112_00276.existsKTRegular_of_odd_of_even_of_sub_one_sq_le`,
  `Papers.arxiv_2112_00276.existsKTRegular_six_four`,
  `Papers.arxiv_2112_00276.existsKTRegular_eleven_four`: complete-graph classification,
  two-generator Frobenius coin representation, asymptotic existence for fixed `t` and large `k`,
  and sub-threshold constructions for `t = 4`.

## Source correspondence

`main.tex` (Sections 1--3, lines 62--172):
- Section 1 (`Introduction`, lines 65--75, ): `localGraph`,
  `IsValencyRegular`, `IsLocallyRegular`, `IsKTRegular`, `ExistsKTRegular`, `IsArcTransitive`.
- Section 2 (lines 96--130):
  - Common-neighbor and connected-component remarks (lines 99--102):
    `isKTRegular_iff_commonNeighbors`, `isKTRegular_iff_forall_connectedComponent`,
    `existsKTRegular_iff_connected`.
  -  (lines 107--112): `t_add_one_le_and_even_of_isKTRegular`,
    `t_add_one_le_and_even_of_existsKTRegular`.
  -  (line 118): `IsKTRegular.boxProd`, `ExistsKTRegular.add`.
  -  (line 122): `IsKTRegular.lexProd_bot`,
    `IsKTRegular.lexProd_bot_fin`, `IsKTRegular.lexProd_compl_completeGraph_fin`,
    `ExistsKTRegular.mul`.
  -  (line 126): `IsKTRegular.tensorProd`,
    `ExistsKTRegular.mul_prod`.
- Section 3 (lines 133--172):
  -  and uniqueness remark (lines 136--140):
    `isKTRegular_completeGraph_fin`, `isKTRegular_completeGraph_fin_of_two_le`,
    `existsKTRegular_pred`, `nonempty_iso_completeGraph_of_connected_isKTRegular_pred`.
  -  (lines 147--154): `exists_mul_add_mul_eq_of_coprime`,
    `exists_finite_connected_isKTRegular_of_even_of_sq_add_le`,
    `existsKTRegular_of_even_of_sq_add_le`.
  - Odd-`t` proposition (lines 157--163):
    `exists_finite_connected_isKTRegular_of_odd_of_even_of_sub_one_sq_le`,
    `existsKTRegular_of_odd_of_even_of_sub_one_sq_le`.
  - Concluding remark (lines 166--171): `isKTRegular_completeGraph_four_lexProd_bot_two`,
    `existsKTRegular_six_four`, `existsKTRegular_eleven_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open SimpleGraph

/-! ### 1. Core Definitions, Neighborhood Bridges, and Symmetry API -/

section CoreDefs

/-- The **local graph** `G_v` at a vertex `v` of `G`: the subgraph of `G` induced on the open
neighborhood `G.neighborSet v`. -/
def localGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (G.neighborSet v) :=
  G.induce (G.neighborSet v)

/-- Definitional unfolding of `localGraph`. -/
theorem localGraph_def {V : Type*} (G : SimpleGraph V) (v : V) :
    localGraph G v = G.induce (G.neighborSet v) :=
  rfl

/-- Two neighbors `x` and `y` of `v` are adjacent in `localGraph G v` if and only if their
underlying vertices are adjacent in `G`. -/
@[simp, grind =]
theorem localGraph_adj {V : Type*} {G : SimpleGraph V} {v : V} {x y : G.neighborSet v} :
    (localGraph G v).Adj x y ↔ G.Adj x.1 y.1 :=
  Iff.rfl

/-- Canonical bijection between the neighborhood of `w` in `localGraph G v` and the set of common
neighbors `G.commonNeighbors v w.1` in `G`. -/
def localGraphNeighborEquiv {V : Type*} (G : SimpleGraph V) (v : V) (w : G.neighborSet v) :
    (localGraph G v).neighborSet w ≃ G.commonNeighbors v w.1 where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_localGraphNeighborEquiv_apply {V : Type*} (G : SimpleGraph V) (v : V)
    (w : G.neighborSet v) (z : (localGraph G v).neighborSet w) :
    (localGraphNeighborEquiv G v w z : V) = z.1.1 :=
  rfl

@[simp]
theorem coe_localGraphNeighborEquiv_symm_apply {V : Type*} (G : SimpleGraph V) (v : V)
    (w : G.neighborSet v) (z : G.commonNeighbors v w.1) :
    ((localGraphNeighborEquiv G v w).symm z : G.neighborSet v).1 = z.1 :=
  rfl

/-- Pushing `(localGraph G v).neighborSet w` forward along `Subtype.val` recovers
`G.commonNeighbors v w.1`. -/
theorem image_val_neighborSet_localGraph {V : Type*} (G : SimpleGraph V) (v : V)
    (w : G.neighborSet v) :
    Subtype.val '' (localGraph G v).neighborSet w = G.commonNeighbors v w.1 := by
  ext x
  simp [SimpleGraph.mem_commonNeighbors, and_comm]

/-- Finiteness of the neighborhood of `w` in `localGraph G v` is equivalent to finiteness of
`G.commonNeighbors v w.1`. -/
theorem finite_neighborSet_localGraph_iff {V : Type*} {G : SimpleGraph V} {v : V}
    (w : G.neighborSet v) :
    ((localGraph G v).neighborSet w).Finite ↔ (G.commonNeighbors v w.1).Finite := by
  rw [← image_val_neighborSet_localGraph G v w, Set.finite_image_iff Subtype.val_injective.injOn]

/-- The `Set.ncard` of the neighborhood of `w` in `localGraph G v` equals the `Set.ncard` of
`G.commonNeighbors v w.1`. -/
theorem ncard_neighborSet_localGraph {V : Type*} (G : SimpleGraph V) (v : V)
    (w : G.neighborSet v) :
    ((localGraph G v).neighborSet w).ncard = (G.commonNeighbors v w.1).ncard := by
  rw [← image_val_neighborSet_localGraph G v w,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- A simple graph `G` is **valency-regular** of finite degree `k` if every vertex `v` has a
finite open neighborhood of cardinality `k`. -/
def IsValencyRegular {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = k

/-- Definitional unfolding of `IsValencyRegular`. -/
theorem isValencyRegular_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsValencyRegular G k = ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = k :=
  rfl

/-- Logical characterization of `IsValencyRegular`. -/
@[simp, grind =]
theorem isValencyRegular_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsValencyRegular G k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = k :=
  Iff.rfl

/-- Every vertex in a `k`-valency-regular graph has a finite open neighborhood. -/
theorem IsValencyRegular.finite_neighborSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsValencyRegular G k) (v : V) : (G.neighborSet v).Finite :=
  (h v).1

/-- Every vertex in a `k`-valency-regular graph has open neighborhood of cardinality `k`. -/
theorem IsValencyRegular.ncard_neighborSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsValencyRegular G k) (v : V) : (G.neighborSet v).ncard = k :=
  (h v).2

/-- Extended cardinality of every open neighborhood in a `k`-valency-regular graph. -/
theorem IsValencyRegular.encard_neighborSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsValencyRegular G k) (v : V) : (G.neighborSet v).encard = k := by
  rw [← (h.finite_neighborSet v).cast_ncard_eq, h.ncard_neighborSet v]

/-- On a nonempty vertex type, the valency parameter `k` of `IsValencyRegular G k` is unique. -/
theorem IsValencyRegular.unique {V : Type*} [Nonempty V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h₁ : IsValencyRegular G k₁) (h₂ : IsValencyRegular G k₂) : k₁ = k₂ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [← h₁.ncard_neighborSet v, h₂.ncard_neighborSet v]

/-- Noncomputable `LocallyFinite` witness extracted from `IsValencyRegular`. -/
@[instance_reducible]
noncomputable def IsValencyRegular.locallyFinite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsValencyRegular G k) : G.LocallyFinite :=
  fun v ↦ (h.finite_neighborSet v).fintype

/-- On a `LocallyFinite` graph, `IsValencyRegular G k` coincides with `G.IsRegularOfDegree k`. -/
theorem isValencyRegular_iff_isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} : IsValencyRegular G k ↔ G.IsRegularOfDegree k := by
  constructor
  · intro h v
    rw [← G.ncard_neighborSet v]
    exact h.ncard_neighborSet v
  · intro h v
    exact ⟨Set.toFinite _, by rw [G.ncard_neighborSet v, h v]⟩

/-- Any locally finite graph regular of degree `k` satisfies `IsValencyRegular G k`. -/
theorem isValencyRegular_of_isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (h : G.IsRegularOfDegree k) : IsValencyRegular G k :=
  isValencyRegular_iff_isRegularOfDegree.mpr h

/-- A simple graph `G` is **locally-regular** if every local graph `localGraph G v` is regular of
some finite valency `t` (possibly depending on `v`). -/
def IsLocallyRegular {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ t : ℕ, IsValencyRegular (localGraph G v) t

/-- Definitional unfolding of `IsLocallyRegular`. -/
theorem isLocallyRegular_def {V : Type*} (G : SimpleGraph V) :
    IsLocallyRegular G = ∀ v : V, ∃ t : ℕ, IsValencyRegular (localGraph G v) t :=
  rfl

/-- Logical characterization of `IsLocallyRegular`. -/
@[simp, grind =]
theorem isLocallyRegular_iff {V : Type*} {G : SimpleGraph V} :
    IsLocallyRegular G ↔ ∀ v : V, ∃ t : ℕ, IsValencyRegular (localGraph G v) t :=
  Iff.rfl

/-- A simple graph `G` is **`(k, t)`-regular** if `G` is `k`-regular and every local graph
`localGraph G v` is `t`-regular. -/
def IsKTRegular {V : Type*} (G : SimpleGraph V) (k t : ℕ) : Prop :=
  IsValencyRegular G k ∧ ∀ v : V, IsValencyRegular (localGraph G v) t

/-- Definitional unfolding of `IsKTRegular`. -/
theorem isKTRegular_def {V : Type*} (G : SimpleGraph V) (k t : ℕ) :
    IsKTRegular G k t = (IsValencyRegular G k ∧ ∀ v : V, IsValencyRegular (localGraph G v) t) :=
  rfl

/-- Logical characterization of `IsKTRegular`. -/
@[simp, grind =]
theorem isKTRegular_iff {V : Type*} {G : SimpleGraph V} {k t : ℕ} :
    IsKTRegular G k t ↔ IsValencyRegular G k ∧ ∀ v : V, IsValencyRegular (localGraph G v) t :=
  Iff.rfl

/-- Global `k`-regularity projection from `IsKTRegular G k t`. -/
theorem IsKTRegular.isValencyRegular {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) : IsValencyRegular G k :=
  h.1

/-- Local `t`-regularity at vertex `v` from `IsKTRegular G k t`. -/
theorem IsKTRegular.isValencyRegular_localGraph {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) (v : V) : IsValencyRegular (localGraph G v) t :=
  h.2 v

/-- Every `(k, t)`-regular graph is locally-regular. -/
theorem IsKTRegular.isLocallyRegular {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) : IsLocallyRegular G :=
  fun v ↦ ⟨t, h.2 v⟩

/-- Every vertex in a `(k, t)`-regular graph has a finite open neighborhood. -/
theorem IsKTRegular.finite_neighborSet {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) (v : V) : (G.neighborSet v).Finite :=
  h.1.finite_neighborSet v

/-- Every vertex in a `(k, t)`-regular graph has open neighborhood of size `k`. -/
theorem IsKTRegular.ncard_neighborSet {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) (v : V) : (G.neighborSet v).ncard = k :=
  h.1.ncard_neighborSet v

/-- Any two vertices in a `(k, t)`-regular graph have finitely many common neighbors. -/
theorem IsKTRegular.finite_commonNeighbors {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) (u v : V) : (G.commonNeighbors u v).Finite :=
  (h.finite_neighborSet u).subset (G.commonNeighbors_subset_neighborSet_left u v)

/-- Adjacent vertices in a `(k, t)`-regular graph have exactly `t` common neighbors. -/
theorem IsKTRegular.ncard_commonNeighbors {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) {u v : V} (huv : G.Adj u v) : (G.commonNeighbors u v).ncard = t := by
  rw [← ncard_neighborSet_localGraph G u ⟨v, huv⟩]
  exact (h.2 u).ncard_neighborSet ⟨v, huv⟩

/-- The complement `(localGraph G x)ᶜ` of every local graph in a `(k, t)`-regular graph is
`(k - 1 - t)`-regular. -/
theorem IsKTRegular.isValencyRegular_compl_localGraph {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKTRegular G k t) (x : V) :
    IsValencyRegular (localGraph G x)ᶜ (k - 1 - t) := by
  classical
  let _ : Fintype (G.neighborSet x) := (hG.finite_neighborSet x).fintype
  rw [isValencyRegular_iff_isRegularOfDegree]
  have hcard : Fintype.card (G.neighborSet x) = k :=
    (Set.fintypeCard_eq_ncard _).trans (hG.ncard_neighborSet x)
  have hreg : (localGraph G x).IsRegularOfDegree t :=
    isValencyRegular_iff_isRegularOfDegree.mp (hG.isValencyRegular_localGraph x)
  simpa [hcard] using hreg.compl

/-- Finite-graph characterization of `IsKTRegular` in terms of `IsRegularOfDegree k` and
`Fintype.card (G.commonNeighbors u v) = t` on edges. -/
theorem isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k t : ℕ} :
    IsKTRegular G k t ↔
      G.IsRegularOfDegree k ∧ ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = t := by
  rw [isKTRegular_iff, isValencyRegular_iff_isRegularOfDegree]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv ↦ ?_, fun h u ⟨v, huv⟩ ↦ ?_⟩
  · rw [Set.fintypeCard_eq_ncard, ← ncard_neighborSet_localGraph G u ⟨v, huv⟩]
    exact (h u).ncard_neighborSet ⟨v, huv⟩
  · refine ⟨(finite_neighborSet_localGraph_iff _).mpr (Set.toFinite _), ?_⟩
    rw [ncard_neighborSet_localGraph, ← Set.fintypeCard_eq_ncard]
    exact h u v huv

/-- Every strongly regular graph with parameters `(n, k, ℓ, μ)` is `(k, ℓ)`-regular. -/
theorem IsKTRegular.of_isSRGWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) : IsKTRegular G k ℓ :=
  isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors.mpr ⟨h.regular, h.of_adj⟩

/-- A simple graph `G` is **arc-transitive** if its automorphism group acts transitively on
ordered adjacent pairs (arcs). -/
def IsArcTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂

/-- Definitional unfolding of `IsArcTransitive`. -/
theorem isArcTransitive_def {V : Type*} (G : SimpleGraph V) :
    IsArcTransitive G =
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂ :=
  rfl

/-- Logical characterization of `IsArcTransitive`. -/
@[simp, grind =]
theorem isArcTransitive_iff {V : Type*} {G : SimpleGraph V} :
    IsArcTransitive G ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂ :=
  Iff.rfl

/-- Every arc-transitive graph is edge-transitive. -/
theorem IsArcTransitive.isEdgeTransitive {V : Type*} {G : SimpleGraph V}
    (h : IsArcTransitive G) : G.IsEdgeTransitive := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨φ, hu, hv⟩ := h h₁ h₂
  exact ⟨φ, by rw [hu, hv]⟩

/-- Every arc-transitive graph without isolated vertices is vertex-transitive. -/
theorem IsArcTransitive.isVertexTransitive_of_not_isIsolated {V : Type*} {G : SimpleGraph V}
    (h : IsArcTransitive G) (hiso : ∀ v : V, ¬ G.IsIsolated v) : G.IsVertexTransitive := by
  intro u v
  obtain ⟨u', hu'⟩ : ∃ u', G.Adj u u' := by
    by_contra! h0
    exact hiso u h0
  obtain ⟨v', hv'⟩ : ∃ v', G.Adj v v' := by
    by_contra! h0
    exact hiso v h0
  obtain ⟨φ, hu, _⟩ := h hu' hv'
  exact ⟨φ, hu⟩

/-- Every connected arc-transitive graph on at least two vertices is vertex-transitive. -/
theorem IsArcTransitive.isVertexTransitive {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (h : IsArcTransitive G) (hconn : G.Connected) : G.IsVertexTransitive := by
  refine h.isVertexTransitive_of_not_isIsolated fun v hv ↦ ?_
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨u, huv⟩ := (hconn v w).nonempty_neighborSet_left hvw.symm
  exact hv u huv

private lemma isValencyRegular_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {k : ℕ} (h : IsValencyRegular G k) : IsValencyRegular H k := by
  intro w
  have himg : f '' G.neighborSet (f.symm w) = H.neighborSet w := by
    ext z
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hz ↦ ⟨f.symm z, ?_, f.apply_symm_apply z⟩⟩
    · have hx' : H.Adj (f (f.symm w)) (f x) := f.map_rel_iff.mpr hx
      rwa [f.apply_symm_apply, hxz] at hx'
    · exact f.symm.map_rel_iff.mpr hz
  rw [← himg]
  exact ⟨(h (f.symm w)).1.image f,
    (Set.ncard_image_of_injective _ f.injective).trans (h (f.symm w)).2⟩

private lemma isArcTransitive_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : IsArcTransitive G) : IsArcTransitive H := by
  intro u₁ v₁ u₂ v₂ h₁ h₂
  have h₁' : G.Adj (f.symm u₁) (f.symm v₁) := f.symm.map_rel_iff.mpr h₁
  have h₂' : G.Adj (f.symm u₂) (f.symm v₂) := f.symm.map_rel_iff.mpr h₂
  obtain ⟨φ, hu, hv⟩ := h h₁' h₂'
  refine ⟨f.symm.trans (φ.trans f), ?_, ?_⟩ <;> simp [hu, hv]

namespace Iso

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism `localGraph G v ≃g localGraph H (e v)`
on local graphs. -/
def localGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    localGraph G v ≃g localGraph H (e v) where
  toEquiv := e.mapNeighborSet v
  map_rel_iff' := by simp [e.map_rel_iff]

@[simp]
theorem coe_localGraphIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (w : G.neighborSet v) :
    (localGraphIso e v w : W) = e w.1 :=
  rfl

/-- Graph isomorphisms preserve `IsValencyRegular`. -/
theorem isValencyRegular_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : IsValencyRegular G k ↔ IsValencyRegular H k :=
  ⟨isValencyRegular_of_iso e, isValencyRegular_of_iso e.symm⟩

/-- Graph isomorphisms preserve `IsLocallyRegular`. -/
theorem isLocallyRegular_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsLocallyRegular G ↔ IsLocallyRegular H := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h (e.symm w)
    refine ⟨t, ?_⟩
    have ht' := (isValencyRegular_iff (localGraphIso e (e.symm w))).mp ht
    rwa [e.apply_symm_apply] at ht'
  · obtain ⟨t, ht⟩ := h (e v)
    exact ⟨t, (isValencyRegular_iff (localGraphIso e v)).mpr ht⟩

/-- Graph isomorphisms preserve `IsKTRegular`. -/
theorem isKTRegular_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k t : ℕ} : IsKTRegular G k t ↔ IsKTRegular H k t := by
  refine and_congr (isValencyRegular_iff e) ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have ht := (isValencyRegular_iff (localGraphIso e (e.symm w))).mp (h (e.symm w))
    rwa [e.apply_symm_apply] at ht
  · exact (isValencyRegular_iff (localGraphIso e v)).mpr (h (e v))

/-- Graph isomorphisms preserve `IsArcTransitive`. -/
theorem isArcTransitive_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsArcTransitive G ↔ IsArcTransitive H :=
  ⟨isArcTransitive_of_iso e, isArcTransitive_of_iso e.symm⟩

end Iso

/-- On a vertex-transitive graph, checking neighborhood finiteness/cardinality `k` and local
`t`-regularity at a single base vertex `v₀` suffices for `IsKTRegular G k t`. -/
theorem IsKTRegular.of_isVertexTransitive {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hvt : G.IsVertexTransitive) (v₀ : V)
    (hk : (G.neighborSet v₀).Finite ∧ (G.neighborSet v₀).ncard = k)
    (ht : IsValencyRegular (localGraph G v₀) t) : IsKTRegular G k t := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := hvt v₀ v
    have himg : φ '' G.neighborSet v₀ = G.neighborSet (φ v₀) := by
      ext w
      simp only [Set.mem_image, mem_neighborSet]
      exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ φ.map_rel_iff.mpr hx,
        fun hw ↦ ⟨φ.symm w, by simpa using φ.symm.map_rel_iff.mpr hw, φ.apply_symm_apply w⟩⟩
    rw [← himg]
    exact ⟨hk.1.image φ, (Set.ncard_image_of_injective _ φ.injective).trans hk.2⟩
  · obtain ⟨φ, rfl⟩ := hvt v₀ v
    exact (Iso.isValencyRegular_iff (Iso.localGraphIso φ v₀)).mp ht

end CoreDefs

/-! ### 2. Connected Components, Existence Predicate, and Universe Polymorphism -/

section ConnectedComponentsAndExistence

private lemma image_val_neighborSet_induce_supp {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (x : c.supp) :
    Subtype.val '' (G.induce c.supp).neighborSet x = G.neighborSet x.1 := by
  ext y
  constructor
  · rintro ⟨w, hxw, rfl⟩
    exact hxw
  · intro hxy
    exact ⟨⟨y, c.mem_supp_of_adj_mem_supp x.2 hxy⟩, hxy, rfl⟩

private lemma image_val_commonNeighbors_induce_supp {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (x y : c.supp) :
    Subtype.val '' (G.induce c.supp).commonNeighbors x y = G.commonNeighbors x.1 y.1 := by
  ext z
  constructor
  · rintro ⟨w, ⟨hxw, hyw⟩, rfl⟩
    exact ⟨hxw, hyw⟩
  · rintro ⟨hxz, hyz⟩
    exact ⟨⟨z, c.mem_supp_of_adj_mem_supp x.2 hxz⟩, ⟨hxz, hyz⟩, rfl⟩

/-- Equivalent formulation of `IsKTRegular` in terms of vertex valency `k` and every edge lying in
exactly `t` triangles (`(G.commonNeighbors u v).ncard = t`). -/
theorem isKTRegular_iff_commonNeighbors {V : Type*} {G : SimpleGraph V} {k t : ℕ} :
    IsKTRegular G k t ↔
      IsValencyRegular G k ∧ ∀ ⦃u v : V⦄, G.Adj u v → (G.commonNeighbors u v).ncard = t := by
  refine ⟨fun h ↦ ⟨h.isValencyRegular, fun _ _ huv ↦ h.ncard_commonNeighbors huv⟩,
    fun ⟨hk, ht⟩ ↦ ⟨hk, fun u w ↦ ?_⟩⟩
  refine ⟨(finite_neighborSet_localGraph_iff w).mpr
      ((hk.finite_neighborSet u).subset (G.commonNeighbors_subset_neighborSet_left u w.1)), ?_⟩
  rw [ncard_neighborSet_localGraph]
  exact ht w.2

/-- Every connected component of a `(k, t)`-regular graph induces a `(k, t)`-regular graph. -/
theorem IsKTRegular.induce_connectedComponent_supp {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) (c : G.ConnectedComponent) : IsKTRegular (G.induce c.supp) k t := by
  rw [isKTRegular_iff_commonNeighbors]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · have himg := image_val_neighborSet_induce_supp G c x
    exact ⟨(Set.finite_image_iff Subtype.val_injective.injOn).mp
        (himg.symm ▸ h.finite_neighborSet x.1),
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans
        (himg.symm ▸ h.ncard_neighborSet x.1)⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      image_val_commonNeighbors_induce_supp]
    exact h.ncard_commonNeighbors hxy

/-- A simple graph is `(k, t)`-regular if and only if all of its connected components are
`(k, t)`-regular. -/
theorem isKTRegular_iff_forall_connectedComponent {V : Type*} {G : SimpleGraph V} {k t : ℕ} :
    IsKTRegular G k t ↔ ∀ c : G.ConnectedComponent, IsKTRegular (G.induce c.supp) k t := by
  refine ⟨fun h c ↦ h.induce_connectedComponent_supp c, fun hc ↦ ?_⟩
  rw [isKTRegular_iff_commonNeighbors]
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · let c := G.connectedComponentMk v
    let v' : c.supp := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    have himg := image_val_neighborSet_induce_supp G c v'
    rw [← himg]
    exact ⟨((hc c).finite_neighborSet v').image Subtype.val,
      (Set.ncard_image_of_injective _ Subtype.val_injective).trans
        ((hc c).ncard_neighborSet v')⟩
  · let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huv
    rw [← image_val_commonNeighbors_induce_supp G c ⟨u, hu⟩ ⟨v, hv⟩,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (hc c).ncard_commonNeighbors huv

private lemma finite_ball_of_forall_finite_neighborSet {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ v : V, (G.neighborSet v).Finite) (v₀ : V) :
    ∀ n : ℕ, (G.ball v₀ n).Finite
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := finite_ball_of_forall_finite_neighborSet hfin v₀ (m + 1)
    refine (ih.union (ih.biUnion fun u _ ↦ hfin u)).subset fun v hv ↦ ?_
    rw [mem_ball] at hv
    have hle : G.edist v v₀ ≤ ↑(m + 1) := by
      have : (m + 2 : ℕ) = (m + 1 : ℕ) + 1 := rfl
      rw [this, Nat.cast_add, Nat.cast_one] at hv
      exact Order.le_of_lt_add_one hv
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe heq
      cases p with
      | nil => simp at hp
      | @cons _ u _ hadj q =>
        rw [Walk.length_cons, Nat.add_right_cancel_iff] at hp
        refine Or.inr (Set.mem_biUnion ?_ hadj.symm)
        rw [mem_ball]
        exact (edist_le q).trans_lt (by rw [hp]; exact Nat.cast_lt.mpr (Nat.lt_succ_self m))

private lemma countable_connectedComponent_supp_of_forall_finite_neighborSet {V : Type*}
    {G : SimpleGraph V} (hfin : ∀ v : V, (G.neighborSet v).Finite) (v₀ : V) :
    (G.connectedComponentMk v₀).supp.Countable := by
  have hunion : (G.connectedComponentMk v₀).supp = ⋃ n : ℕ, G.ball v₀ n := by
    rw [← G.ball_top]
    ext v
    simp only [mem_ball, Set.mem_iUnion, lt_top_iff_ne_top]
    constructor
    · intro hne
      exact ⟨(G.edist v v₀).toNat + 1,
        by rw [← ENat.natCast_toNat hne]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _)⟩
    · rintro ⟨n, hn⟩
      exact (hn.trans_le (le_top : (n : ℕ∞) ≤ ⊤)).ne
  rw [hunion]
  exact Set.countable_iUnion fun n ↦
    (finite_ball_of_forall_finite_neighborSet hfin v₀ n).countable

/-- Existence of a nonempty `(k, t)`-regular simple graph (in `Type 0`). -/
def ExistsKTRegular (k t : ℕ) : Prop :=
  ∃ (V : Type) (_ : Nonempty V) (G : SimpleGraph V), IsKTRegular G k t

/-- Definitional unfolding of `ExistsKTRegular`. -/
theorem existsKTRegular_def (k t : ℕ) :
    ExistsKTRegular k t = ∃ (V : Type) (_ : Nonempty V) (G : SimpleGraph V), IsKTRegular G k t :=
  rfl

/-- Logical characterization of `ExistsKTRegular`. -/
@[simp, grind =]
theorem existsKTRegular_iff {k t : ℕ} :
    ExistsKTRegular k t ↔ ∃ (V : Type) (_ : Nonempty V) (G : SimpleGraph V), IsKTRegular G k t :=
  Iff.rfl

private noncomputable def shrinkGraphIso {α : Type*} [Small.{0} α] (H : SimpleGraph α) :
    H ≃g H.comap (equivShrink.{0} α).symm where
  toEquiv := equivShrink.{0} α
  map_rel_iff' := by simp

/-- Universe-polymorphic transfer: any nonempty `(k, t)`-regular graph in an arbitrary universe
`Type u` yields a connected `(k, t)`-regular graph in `Type 0` by shrinking one countable
connected component. -/
theorem exists_connected_type_zero_of_isKTRegular {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {k t : ℕ} (h : IsKTRegular G k t) :
    ∃ (W : Type) (H : SimpleGraph W), H.Connected ∧ IsKTRegular H k t := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c := G.connectedComponentMk v₀
  have hcount : Countable c.supp :=
    (countable_connectedComponent_supp_of_forall_finite_neighborSet
      h.finite_neighborSet v₀).to_subtype
  let _ : Small.{0} c.supp := Countable.toSmall c.supp
  let e := shrinkGraphIso (G.induce c.supp)
  have hconn_c : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  refine ⟨Shrink.{0} c.supp, (G.induce c.supp).comap (equivShrink.{0} c.supp).symm, ?_, ?_⟩
  · have hne : Nonempty (Shrink.{0} c.supp) := Nonempty.map e hconn_c.nonempty
    exact ⟨hconn_c.preconnected.map e.toHom e.surjective⟩
  · exact (Iso.isKTRegular_iff e).mp (h.induce_connectedComponent_supp c)

/-- Any nonempty `(k, t)`-regular graph in any universe witnesses `ExistsKTRegular k t`. -/
theorem ExistsKTRegular.of_isKTRegular {V : Type*} [Nonempty V] {G : SimpleGraph V} {k t : ℕ}
    (h : IsKTRegular G k t) : ExistsKTRegular k t := by
  obtain ⟨W, H, hconn, hH⟩ := exists_connected_type_zero_of_isKTRegular h
  exact ⟨W, hconn.nonempty, H, hH⟩

/-- `ExistsKTRegular k t` is equivalent to the existence of a nonempty `(k, t)`-regular graph in
any fixed universe `Type u`. -/
theorem existsKTRegular_iff_univ.{u} {k t : ℕ} :
    ExistsKTRegular k t ↔
      ∃ (V : Type u) (_ : Nonempty V) (G : SimpleGraph V), IsKTRegular G k t := by
  refine ⟨fun ⟨V, hne, G, hG⟩ ↦ ?_, fun ⟨V, _, G, hG⟩ ↦ .of_isKTRegular hG⟩
  let e : G ≃g G.comap Equiv.ulift.{u} :=
    { toEquiv := Equiv.ulift.{u}.symm
      map_rel_iff' := by simp }
  exact ⟨ULift.{u} V, Nonempty.map Equiv.ulift.symm hne, G.comap Equiv.ulift.{u},
    (Iso.isKTRegular_iff e).mp hG⟩

/-- `ExistsKTRegular k t` is equivalent to the existence of a connected `(k, t)`-regular graph. -/
theorem existsKTRegular_iff_connected {k t : ℕ} :
    ExistsKTRegular k t ↔ ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G k t :=
  ⟨fun ⟨_, _, _, hG⟩ ↦ exists_connected_type_zero_of_isKTRegular hG,
    fun ⟨V, G, hconn, hG⟩ ↦ ⟨V, hconn.nonempty, G, hG⟩⟩

end ConnectedComponentsAndExistence

/-! ### 3. Basic Necessary Conditions and Graph-Product Permanence -/

section NecessaryConditionsAndProducts

/-- Necessary conditions for a nonempty `(k, t)`-regular graph with `1 ≤ k`: `t + 1 ≤ k` and
`k * t` is even (so `Even k ∨ Even t`), proved on arbitrary (possibly infinite) vertex sets via
the Handshaking Lemma on a finite local graph. -/
theorem t_add_one_le_and_even_of_isKTRegular {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {k t : ℕ} (hk : 1 ≤ k) (hG : IsKTRegular G k t) :
    t + 1 ≤ k ∧ Even (k * t) ∧ (Even k ∨ Even t) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let W := G.neighborSet v
  let _ : Fintype W := (hG.finite_neighborSet v).fintype
  let H := localGraph G v
  have hcard : Fintype.card W = k := by
    rw [Set.fintypeCard_eq_ncard]
    exact hG.ncard_neighborSet v
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w⟩ := hneW
  have hregH : H.IsRegularOfDegree t :=
    isValencyRegular_iff_isRegularOfDegree.mp (hG.isValencyRegular_localGraph v)
  have hlt : t < k := by
    have := H.degree_lt_card_verts w
    rwa [hregH w, hcard] at this
  have heven : Even (k * t) := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hsum' : ∑ x : W, H.degree x = k * t := by
      simp [hregH.degree_eq, hcard]
    rw [hsum'] at hsum
    exact ⟨H.edgeFinset.card, by omega⟩
  exact ⟨hlt, heven, Nat.even_mul.mp heven⟩

/-- Necessary conditions `t + 1 ≤ k`, `Even (k * t)`, and `Even k ∨ Even t` for
`ExistsKTRegular k t` when `1 ≤ k`. -/
theorem t_add_one_le_and_even_of_existsKTRegular {k t : ℕ} (hk : 1 ≤ k)
    (h : ExistsKTRegular k t) : t + 1 ≤ k ∧ Even (k * t) ∧ (Even k ∨ Even t) := by
  obtain ⟨V, _, G, hG⟩ := h
  exact t_add_one_le_and_even_of_isKTRegular hk hG

/-- If `G` is `(k, t)`-regular and `H` is `(ℓ, t)`-regular, then their Cartesian product `G □ H`
is `(k + ℓ, t)`-regular. -/
theorem IsKTRegular.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k ℓ t : ℕ}
    (hG : IsKTRegular G k t) (hH : IsKTRegular H ℓ t) : IsKTRegular (G □ H) (k + ℓ) t := by
  rw [isKTRegular_iff_commonNeighbors]
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [neighborSet_boxProd]
    have hA : (G.neighborSet p.1 ×ˢ ({p.2} : Set W)).Finite :=
      (hG.finite_neighborSet p.1).prod (Set.finite_singleton p.2)
    have hB : (({p.1} : Set V) ×ˢ H.neighborSet p.2).Finite :=
      (Set.finite_singleton p.1).prod (hH.finite_neighborSet p.2)
    have hdisj :
        Disjoint (G.neighborSet p.1 ×ˢ ({p.2} : Set W))
          (({p.1} : Set V) ×ˢ H.neighborSet p.2) := by
      rw [Set.disjoint_left]
      rintro ⟨u, w⟩ ⟨hu, _⟩ ⟨hu_eq : u = p.1, _⟩
      exact G.loopless.irrefl p.1 (hu_eq ▸ hu)
    refine ⟨hA.union hB, ?_⟩
    rw [Set.ncard_union_eq hdisj hA hB, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton,
      Set.ncard_singleton, hG.ncard_neighborSet p.1, hH.ncard_neighborSet p.2, mul_one, one_mul]
  · rcases p with ⟨v₁, w₁⟩
    rcases q with ⟨v₂, w₂⟩
    rcases hpq with ⟨hv, hw_eq⟩ | ⟨hw, hv_eq⟩
    · dsimp only at hv hw_eq
      subst hw_eq
      have hcn :
          (G □ H).commonNeighbors (v₁, w₁) (v₂, w₁) = G.commonNeighbors v₁ v₂ ×ˢ {w₁} := by
        ext ⟨u, w⟩
        simp only [mem_commonNeighbors, boxProd_adj, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases h1 with ⟨ha1, hw1⟩ | ⟨hb1, hu1⟩
          · rcases h2 with ⟨ha2, _⟩ | ⟨hb2, _⟩
            · exact ⟨⟨ha1, ha2⟩, hw1.symm⟩
            · exact absurd (hw1.symm ▸ hb2) (H.loopless.irrefl w₁)
          · rcases h2 with ⟨_, hw2⟩ | ⟨_, hu2⟩
            · exact absurd (hw2 ▸ hb1) (H.loopless.irrefl w₁)
            · exact absurd (hu1.trans hu2.symm ▸ hv) (G.loopless.irrefl v₁)
        · rintro ⟨⟨h1, h2⟩, rfl⟩
          exact ⟨Or.inl ⟨h1, rfl⟩, Or.inl ⟨h2, rfl⟩⟩
      rw [hcn, Set.ncard_prod, Set.ncard_singleton, mul_one]
      exact hG.ncard_commonNeighbors hv
    · dsimp only at hw hv_eq
      subst hv_eq
      have hcn :
          (G □ H).commonNeighbors (v₁, w₁) (v₁, w₂) = {v₁} ×ˢ H.commonNeighbors w₁ w₂ := by
        ext ⟨u, w⟩
        simp only [mem_commonNeighbors, boxProd_adj, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases h1 with ⟨ha1, hw1⟩ | ⟨hb1, hu1⟩
          · rcases h2 with ⟨_, hw2⟩ | ⟨_, hu2⟩
            · exact absurd (hw1.trans hw2.symm ▸ hw) (H.loopless.irrefl w₁)
            · exact absurd (hu2.symm ▸ ha1) (G.loopless.irrefl v₁)
          · rcases h2 with ⟨ha2, _⟩ | ⟨hb2, _⟩
            · exact absurd (hu1 ▸ ha2) (G.loopless.irrefl v₁)
            · exact ⟨hu1.symm, hb1, hb2⟩
        · rintro ⟨rfl, h1, h2⟩
          exact ⟨Or.inr ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩⟩
      rw [hcn, Set.ncard_prod, Set.ncard_singleton, one_mul]
      exact hH.ncard_commonNeighbors hw

/-- Additive closure of `ExistsKTRegular` in the valency parameter `k` at fixed `t`. -/
theorem ExistsKTRegular.add {k ℓ t : ℕ} (hk : ExistsKTRegular k t) (hℓ : ExistsKTRegular ℓ t) :
    ExistsKTRegular (k + ℓ) t := by
  obtain ⟨V, _, G, hG⟩ := hk
  obtain ⟨W, _, H, hH⟩ := hℓ
  exact ⟨V × W, inferInstance, G □ H, hG.boxProd hH⟩

/-- If `G` is `(k, t)`-regular and `W` is finite, then the lexicographic product
`G.lexProd (⊥ : SimpleGraph W)` with the edgeless graph on `W` is
`(k * Fintype.card W, t * Fintype.card W)`-regular. -/
theorem IsKTRegular.lexProd_bot {V W : Type*} [Fintype W] {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKTRegular G k t) :
    IsKTRegular (G.lexProd (⊥ : SimpleGraph W)) (k * Fintype.card W) (t * Fintype.card W) := by
  rw [isKTRegular_iff_commonNeighbors]
  have hnbhd : ∀ p : V × W,
      (G.lexProd (⊥ : SimpleGraph W)).neighborSet p =
        G.neighborSet p.1 ×ˢ (Set.univ : Set W) := by
    intro p
    ext ⟨u, w⟩
    simp [mem_neighborSet]
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [hnbhd p]
    refine ⟨(hG.finite_neighborSet p.1).prod Set.finite_univ, ?_⟩
    rw [Set.ncard_prod, hG.ncard_neighborSet p.1, Set.ncard_univ, Nat.card_eq_fintype_card]
  · have hpq' : G.Adj p.1 q.1 := by simpa using hpq
    have hcn : (G.lexProd (⊥ : SimpleGraph W)).commonNeighbors p q =
        G.commonNeighbors p.1 q.1 ×ˢ (Set.univ : Set W) := by
      ext ⟨u, w⟩
      simp [mem_commonNeighbors]
    rw [hcn, Set.ncard_prod, hG.ncard_commonNeighbors hpq', Set.ncard_univ,
      Nat.card_eq_fintype_card]

/-- Specialization of `IsKTRegular.lexProd_bot` to `⊥ : SimpleGraph (Fin m)`. -/
theorem IsKTRegular.lexProd_bot_fin {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKTRegular G k t) (m : ℕ) :
    IsKTRegular (G.lexProd (⊥ : SimpleGraph (Fin m))) (k * m) (t * m) := by
  simpa [Fintype.card_fin] using hG.lexProd_bot (W := Fin m)

/-- Specialization of `IsKTRegular.lexProd_bot` to `(completeGraph (Fin m))ᶜ` (`K̄_m`). -/
theorem IsKTRegular.lexProd_compl_completeGraph_fin {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKTRegular G k t) (m : ℕ) :
    IsKTRegular (G.lexProd (completeGraph (Fin m))ᶜ) (k * m) (t * m) := by
  simpa [compl_top] using hG.lexProd_bot_fin m

/-- Multiplicative scaling of `ExistsKTRegular` by a positive integer `m` (`1 ≤ m`). -/
theorem ExistsKTRegular.mul {k t m : ℕ} (hm : 1 ≤ m) (h : ExistsKTRegular k t) :
    ExistsKTRegular (k * m) (t * m) := by
  obtain ⟨V, _, G, hG⟩ := h
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact ⟨V × Fin m, inferInstance, G.lexProd (⊥ : SimpleGraph (Fin m)), hG.lexProd_bot_fin m⟩

/-- If `G` is `(k, s)`-regular and `H` is `(ℓ, t)`-regular, then their tensor product
`G.tensorProd H` is `(k * ℓ, s * t)`-regular. -/
theorem IsKTRegular.tensorProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k ℓ s t : ℕ} (hG : IsKTRegular G k s) (hH : IsKTRegular H ℓ t) :
    IsKTRegular (G.tensorProd H) (k * ℓ) (s * t) := by
  rw [isKTRegular_iff_commonNeighbors]
  have hnbhd : ∀ p : V × W,
      (G.tensorProd H).neighborSet p = G.neighborSet p.1 ×ˢ H.neighborSet p.2 := by
    intro p
    ext ⟨u, w⟩
    simp [mem_neighborSet]
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [hnbhd p]
    refine ⟨(hG.finite_neighborSet p.1).prod (hH.finite_neighborSet p.2), ?_⟩
    rw [Set.ncard_prod, hG.ncard_neighborSet p.1, hH.ncard_neighborSet p.2]
  · obtain ⟨hpq₁, hpq₂⟩ := tensorProd_adj.mp hpq
    have hcn : (G.tensorProd H).commonNeighbors p q =
        G.commonNeighbors p.1 q.1 ×ˢ H.commonNeighbors p.2 q.2 := by
      ext ⟨u, w⟩
      simp [mem_commonNeighbors, and_and_and_comm]
    rw [hcn, Set.ncard_prod, hG.ncard_commonNeighbors hpq₁, hH.ncard_commonNeighbors hpq₂]

/-- Coordinatewise multiplicative closure of `ExistsKTRegular` via tensor products. -/
theorem ExistsKTRegular.mul_prod {k ℓ s t : ℕ} (h₁ : ExistsKTRegular k s)
    (h₂ : ExistsKTRegular ℓ t) : ExistsKTRegular (k * ℓ) (s * t) := by
  obtain ⟨V, _, G, hG⟩ := h₁
  obtain ⟨W, _, H, hH⟩ := h₂
  exact ⟨V × W, inferInstance, G.tensorProd H, hG.tensorProd hH⟩

end NecessaryConditionsAndProducts

/-! ### 4. Complete Graphs, Frobenius Coin Representation, and Large `k` for Fixed `t` -/

section LargeValency

/-- On the single-vertex complete graph `completeGraph (Fin 1)`, every local graph is empty, so
`completeGraph (Fin 1)` is `(0, t)`-regular for every `t : ℕ`. -/
theorem isKTRegular_completeGraph_fin_one (t : ℕ) :
    IsKTRegular (completeGraph (Fin 1)) 0 t := by
  rw [isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors]
  exact ⟨IsRegularOfDegree.top, fun u v huv ↦ absurd (Subsingleton.elim u v) huv⟩

/-- Existence of a `(0, t)`-regular graph (witnessed by `completeGraph (Fin 1)`). -/
theorem existsKTRegular_zero (t : ℕ) : ExistsKTRegular 0 t :=
  ⟨Fin 1, inferInstance, completeGraph (Fin 1), isKTRegular_completeGraph_fin_one t⟩

/-- For every `1 ≤ k`, the complete graph `completeGraph (Fin (k + 1))` is `(k, k - 1)`-regular. -/
theorem isKTRegular_completeGraph_fin {k : ℕ} (hk : 1 ≤ k) :
    IsKTRegular (completeGraph (Fin (k + 1))) k (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors]
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · simpa [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin (m + 2)))
  · simpa [Fintype.card_fin] using (card_commonNeighbors_top (V := Fin (m + 2)) huv)

/-- Specialization of `isKTRegular_completeGraph_fin` to `2 ≤ k`. -/
theorem isKTRegular_completeGraph_fin_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsKTRegular (completeGraph (Fin (k + 1))) k (k - 1) :=
  isKTRegular_completeGraph_fin (by omega)

/-- For every `1 ≤ k`, there exists a `(k, k - 1)`-regular graph. -/
theorem existsKTRegular_pred {k : ℕ} (hk : 1 ≤ k) : ExistsKTRegular k (k - 1) :=
  ⟨Fin (k + 1), inferInstance, completeGraph (Fin (k + 1)), isKTRegular_completeGraph_fin hk⟩

/-- For every `t : ℕ`, there exists a `(t + 1, t)`-regular graph (`K_{t+2}`). -/
theorem existsKTRegular_succ (t : ℕ) : ExistsKTRegular (t + 1) t :=
  existsKTRegular_pred (Nat.succ_pos t)

/-- Uniqueness of `K_{k+1}`: every connected `(k, k - 1)`-regular graph (on an arbitrary, a priori
possibly infinite vertex type) with `1 ≤ k` is isomorphic to `completeGraph (Fin (k + 1))`. -/
theorem nonempty_iso_completeGraph_of_connected_isKTRegular_pred {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hconn : G.Connected) (hG : IsKTRegular G k (k - 1)) :
    Nonempty (G ≃g completeGraph (Fin (k + 1))) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let S : Set V := insert v₀ (G.neighborSet v₀)
  have hfin₀ : (G.neighborSet v₀).Finite := hG.finite_neighborSet v₀
  have hfinS : S.Finite := hfin₀.insert v₀
  have hnotMem₀ : v₀ ∉ G.neighborSet v₀ := G.loopless.irrefl v₀
  have hcardS : S.ncard = k + 1 := by
    rw [Set.ncard_insert_of_notMem hnotMem₀ hfin₀, hG.ncard_neighborSet v₀]
  have hcn_eq : ∀ w ∈ G.neighborSet v₀,
      G.commonNeighbors v₀ w = G.neighborSet v₀ \ {w} := by
    intro w hw
    have hsub : G.commonNeighbors v₀ w ⊆ G.neighborSet v₀ \ {w} := fun z hz ↦
      ⟨hz.1, fun hzw : z = w ↦ G.loopless.irrefl w (hzw ▸ hz.2)⟩
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin₀.sdiff
    have hdiff : (G.neighborSet v₀ \ {w}).ncard + 1 = k := by
      rw [Set.ncard_sdiff_singleton_add_one hw hfin₀, hG.ncard_neighborSet v₀]
    rw [hG.ncard_commonNeighbors hw]
    omega
  have hadjS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with hx0 | hx'
    · subst hx0
      rcases Set.mem_insert_iff.mp hy with hy0 | hy'
      · exact absurd hy0.symm hxy
      · exact hy'
    · rcases Set.mem_insert_iff.mp hy with hy0 | hy'
      · subst hy0
        exact hx'.symm
      · have hy_mem : y ∈ G.commonNeighbors v₀ x := by
          rw [hcn_eq x hx']
          exact ⟨hy', hxy.symm⟩
        exact hy_mem.2
  have hclosedS : ∀ x ∈ S, G.neighborSet x ⊆ S := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx0 | hx'
    · rw [hx0]
      exact Set.subset_insert v₀ _
    · have hsub : S \ {x} ⊆ G.neighborSet x := fun y hy ↦
        hadjS x hx y hy.1 (Ne.symm hy.2)
      have hcard_diff : (S \ {x}).ncard = k := by
        have h1 := Set.ncard_sdiff_singleton_add_one hx hfinS
        have h2 : S.ncard = k + 1 := hcardS
        omega
      have heq : S \ {x} = G.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hsub
          (by rw [hcard_diff, hG.ncard_neighborSet x]) (hG.finite_neighborSet x)
      rw [← heq]
      exact Set.sdiff_subset
  have huniv : S = Set.univ := by
    ext u
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected v₀ u
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj r ih => exact fun ha ↦ ih (hclosedS _ ha hadj)
    exact hwalk p (Set.mem_insert v₀ _)
  have hfinUniv : (Set.univ : Set V).Finite := huniv ▸ hfinS
  have _ : Finite V := Set.finite_univ_iff.mp hfinUniv
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = k + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← huniv, hcardS]
  let e : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcardV
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  simp only [top_adj, ne_eq, e.injective.eq_iff]
  exact ⟨fun h ↦ hadjS x (huniv.symm ▸ trivial) y (huniv.symm ▸ trivial) h, G.ne_of_adj⟩

/-- **Two-coin Frobenius representation theorem** in `ℕ`: if `Nat.Coprime a b` and
`(a - 1) * (b - 1) ≤ n`, then `n = x * a + y * b` for some `x y : ℕ`. -/
theorem exists_mul_add_mul_eq_of_coprime {a b n : ℕ} (hcop : Nat.Coprime a b)
    (hn : (a - 1) * (b - 1) ≤ n) : ∃ x y : ℕ, x * a + y * b = n := by
  rcases le_or_gt a 1 with ha1 | ha2
  · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · have hb1 : b = 1 := (Nat.coprime_zero_left b).mp hcop
      subst hb1
      exact ⟨0, n, by omega⟩
    · have ha_eq : a = 1 := by omega
      subst ha_eq
      exact ⟨n, 0, by omega⟩
  rcases le_or_gt b 1 with hb1 | hb2
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · exact absurd ((Nat.coprime_zero_right a).mp hcop) (by omega)
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      exact ⟨0, n, by omega⟩
  have ha : 0 < a := by omega
  let f : Fin a → Fin a := fun y ↦ ⟨(y.1 * b) % a, Nat.mod_lt _ ha⟩
  have hfinj : Function.Injective f := by
    intro y₁ y₂ hy
    have hmod : y₁.1 * b ≡ y₂.1 * b [MOD a] := congrArg Fin.val hy
    have hmod' : y₁.1 ≡ y₂.1 [MOD a] := hmod.cancel_right_of_coprime hcop.gcd_eq_one
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.2, Nat.mod_eq_of_lt y₂.2] at hmod'
    exact Fin.ext hmod'
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfinj ⟨n % a, Nat.mod_lt _ ha⟩
  have hmod_eq : (y.1 * b) % a = n % a := congrArg Fin.val hy
  have hdiv₁ : a * ((y.1 * b) / a) + n % a = y.1 * b := by
    rw [← hmod_eq]
    exact Nat.div_add_mod (y.1 * b) a
  have hdiv₂ : a * (n / a) + n % a = n := Nat.div_add_mod n a
  have hy_le : y.1 * b ≤ (a - 1) * b :=
    Nat.mul_le_mul_right b (Nat.le_pred_of_lt y.2)
  have hstrict : (a - 1) * b < (a - 1) * (b - 1) + a := by
    have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    nlinarith
  have hlt_q : a * ((y.1 * b) / a) + n % a < a * (n / a + 1) + n % a := by
    calc a * ((y.1 * b) / a) + n % a = y.1 * b := hdiv₁
      _ ≤ (a - 1) * b := hy_le
      _ < (a - 1) * (b - 1) + a := hstrict
      _ ≤ n + a := Nat.add_le_add_right hn a
      _ = (a * (n / a) + n % a) + a := by rw [hdiv₂]
      _ = a * (n / a + 1) + n % a := by ring
  have hq_le : (y.1 * b) / a ≤ n / a := by
    have hmul : a * ((y.1 * b) / a) < a * (n / a + 1) := by omega
    have hlt : (y.1 * b) / a < n / a + 1 := (Nat.mul_lt_mul_left ha).mp hmul
    omega
  refine ⟨n / a - (y.1 * b) / a, y.1, ?_⟩
  calc (n / a - (y.1 * b) / a) * a + y.1 * b
      = (n / a - (y.1 * b) / a) * a + (a * ((y.1 * b) / a) + n % a) := by rw [hdiv₁]
    _ = a * ((n / a - (y.1 * b) / a) + (y.1 * b) / a) + n % a := by ring
    _ = a * (n / a) + n % a := by rw [Nat.sub_add_cancel hq_le]
    _ = n := hdiv₂

private lemma exists_finite_connected_nsmul {a t : ℕ}
    (hG : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G a t) :
    ∀ {x : ℕ}, 1 ≤ x →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G (x * a) t
  | 0, hx => absurd hx (by omega)
  | 1, _ => by simpa using hG
  | x + 2, _ => by
    obtain ⟨V₁, _, G₁, hconn₁, hreg₁⟩ := exists_finite_connected_nsmul hG (Nat.succ_pos x)
    obtain ⟨V₂, _, G₂, hconn₂, hreg₂⟩ := hG
    refine ⟨V₁ × V₂, inferInstance, G₁ □ G₂, hconn₁.boxProd hconn₂, ?_⟩
    have := hreg₁.boxProd hreg₂
    rwa [show (x + 1) * a + a = (x + 2) * a by ring] at this

private lemma exists_finite_connected_linComb {a b k t : ℕ}
    (hA : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G a t)
    (hB : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G b t)
    {x y : ℕ} (hxy : 1 ≤ x + y) (heq : x * a + y * b = k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G k t := by
  subst heq
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy : 1 ≤ y := by omega
    simpa using exists_finite_connected_nsmul hB hy
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · simpa using exists_finite_connected_nsmul hA hx
    · obtain ⟨V₁, _, G₁, hconn₁, hreg₁⟩ := exists_finite_connected_nsmul hA hx
      obtain ⟨V₂, _, G₂, hconn₂, hreg₂⟩ := exists_finite_connected_nsmul hB hy
      exact ⟨V₁ × V₂, inferInstance, G₁ □ G₂, hconn₁.boxProd hconn₂, hreg₁.boxProd hreg₂⟩

private lemma connected_completeGraph_fin (n : ℕ) :
    (completeGraph (Fin (n + 1))).Connected :=
  ⟨fun _ _ ↦ reachable_top⟩

/-- Finite connected witness version of the even-`t` existence theorem: whenever `Even t` and
`t ^ 2 + t ≤ k`, there exists a finite connected `(k, t)`-regular graph. -/
theorem exists_finite_connected_isKTRegular_of_even_of_sq_add_le {k t : ℕ}
    (ht : Even t) (hk : t ^ 2 + t ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G k t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have ht0 : t = 0 := by nlinarith
    subst ht0
    exact ⟨Fin 1, inferInstance, completeGraph (Fin 1), connected_completeGraph_fin 0,
      isKTRegular_completeGraph_fin_one 0⟩
  obtain ⟨s, hs⟩ := ht
  have ht_eq : t = 2 * s := by omega
  subst ht_eq
  have hA : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsKTRegular G (2 * s + 1) (2 * s) :=
    ⟨Fin (2 * s + 2), inferInstance, completeGraph (Fin (2 * s + 2)),
      connected_completeGraph_fin (2 * s + 1),
      isKTRegular_completeGraph_fin (Nat.succ_pos (2 * s))⟩
  have hB : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsKTRegular G (2 * s + 2) (2 * s) := by
    let K := completeGraph (Fin (s + 2))
    have hK_conn : K.Connected := connected_completeGraph_fin (s + 1)
    have hK_reg : IsKTRegular K (s + 1) s := isKTRegular_completeGraph_fin (Nat.succ_pos s)
    refine ⟨Fin (s + 2) × Fin 2, inferInstance, K.lexProd (⊥ : SimpleGraph (Fin 2)),
      hK_conn.lexProd_of_nontrivial _, ?_⟩
    have hlex := hK_reg.lexProd_bot_fin 2
    rwa [show (s + 1) * 2 = 2 * s + 2 by ring, show s * 2 = 2 * s by ring] at hlex
  have hcop : Nat.Coprime (2 * s + 1) (2 * s + 2) := by
    rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * s + 1))
  have hbound : ((2 * s + 1) - 1) * ((2 * s + 2) - 1) ≤ k := by
    rw [show (2 * s + 1) - 1 = 2 * s by omega, show (2 * s + 2) - 1 = 2 * s + 1 by omega]
    nlinarith
  obtain ⟨x, y, hxy_eq⟩ := exists_mul_add_mul_eq_of_coprime hcop hbound
  have hxy_pos : 1 ≤ x + y := by
    by_contra! h0
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    omega
  exact exists_finite_connected_linComb hA hB hxy_pos hxy_eq

/-- If `t` is even and `t ^ 2 + t ≤ k`, then there exists a `(k, t)`-regular graph. -/
theorem existsKTRegular_of_even_of_sq_add_le {k t : ℕ} (ht : Even t) (hk : t ^ 2 + t ≤ k) :
    ExistsKTRegular k t := by
  obtain ⟨V, _, G, hconn, hG⟩ := exists_finite_connected_isKTRegular_of_even_of_sq_add_le ht hk
  exact ⟨V, hconn.nonempty, G, hG⟩

/-- Finite connected witness version of the odd-`t` existence theorem: whenever `Odd t`, `Even k`,
and `(t - 1) ^ 2 ≤ k`, there exists a finite connected `(k, t)`-regular graph. -/
theorem exists_finite_connected_isKTRegular_of_odd_of_even_of_sub_one_sq_le {k t : ℕ}
    (ht : Odd t) (hk_even : Even k) (hk : (t - 1) ^ 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsKTRegular G k t := by
  obtain ⟨s, rfl⟩ := ht
  obtain ⟨m, hm⟩ := hk_even
  have hk_eq : k = 2 * m := by omega
  subst hk_eq
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨Fin 1, inferInstance, completeGraph (Fin 1), connected_completeGraph_fin 0,
      isKTRegular_completeGraph_fin_one (2 * s + 1)⟩
  have hA : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsKTRegular G (2 * s + 2) (2 * s + 1) :=
    ⟨Fin (2 * s + 3), inferInstance, completeGraph (Fin (2 * s + 3)),
      connected_completeGraph_fin (2 * s + 2),
      isKTRegular_completeGraph_fin (Nat.succ_pos (2 * s + 1))⟩
  have hB : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ IsKTRegular G (2 * (2 * s + 1)) (2 * s + 1) := by
    let K := completeGraph (Fin 3)
    have hK_conn : K.Connected := connected_completeGraph_fin 2
    have hK_reg : IsKTRegular K 2 1 := isKTRegular_completeGraph_fin (by omega)
    have _ : Nonempty (Fin (2 * s + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos (2 * s))
    refine ⟨Fin 3 × Fin (2 * s + 1), inferInstance,
      K.lexProd (⊥ : SimpleGraph (Fin (2 * s + 1))), hK_conn.lexProd_of_nontrivial _, ?_⟩
    simpa [one_mul] using hK_reg.lexProd_bot_fin (2 * s + 1)
  have hcop : Nat.Coprime (s + 1) (2 * s + 1) := by
    have h1 : Nat.Coprime (s + 1) s := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left s)
    rw [show 2 * s + 1 = s + (s + 1) by ring]
    exact Nat.coprime_add_self_right.mpr h1
  have hbound : ((s + 1) - 1) * ((2 * s + 1) - 1) ≤ m := by
    simp only [Nat.add_sub_cancel] at hk ⊢
    nlinarith
  obtain ⟨x, y, hxy_eq⟩ := exists_mul_add_mul_eq_of_coprime hcop hbound
  have hxy_pos : 1 ≤ x + y := by
    by_contra! h0
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    omega
  have hxy_eq2 : x * (2 * s + 2) + y * (2 * (2 * s + 1)) = 2 * m := by
    calc x * (2 * s + 2) + y * (2 * (2 * s + 1))
        = 2 * (x * (s + 1) + y * (2 * s + 1)) := by ring
      _ = 2 * m := by rw [hxy_eq]
  exact exists_finite_connected_linComb hA hB hxy_pos hxy_eq2

/-- If `t` is odd, `k` is even, and `(t - 1) ^ 2 ≤ k`, then there exists a `(k, t)`-regular
graph. -/
theorem existsKTRegular_of_odd_of_even_of_sub_one_sq_le {k t : ℕ}
    (ht : Odd t) (hk_even : Even k) (hk : (t - 1) ^ 2 ≤ k) : ExistsKTRegular k t := by
  obtain ⟨V, _, G, hconn, hG⟩ :=
    exists_finite_connected_isKTRegular_of_odd_of_even_of_sub_one_sq_le ht hk_even hk
  exact ⟨V, hconn.nonempty, G, hG⟩

/-- The octahedral graph `(completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 2))` (`K_4[K̄_2]`)
is `(6, 4)`-regular. -/
theorem isKTRegular_completeGraph_four_lexProd_bot_two :
    IsKTRegular ((completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 2))) 6 4 := by
  simpa using (isKTRegular_completeGraph_fin (k := 3) (by omega)).lexProd_bot_fin 2

/-- Existence of a `(6, 4)`-regular graph (`6 < 4 ^ 2 + 4 = 20`). -/
theorem existsKTRegular_six_four : ExistsKTRegular 6 4 :=
  ⟨Fin 4 × Fin 2, inferInstance, (completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 2)),
    isKTRegular_completeGraph_four_lexProd_bot_two⟩

/-- Existence of an `(11, 4)`-regular graph (`11 = 6 + 5 < 4 ^ 2 + 4 = 20`), constructed as the
Cartesian product of `K_4[K̄_2]` and `K_6`. -/
theorem existsKTRegular_eleven_four : ExistsKTRegular 11 4 :=
  existsKTRegular_six_four.add (existsKTRegular_succ 4)

end LargeValency

end Papers.arxiv_2112_00276

end
