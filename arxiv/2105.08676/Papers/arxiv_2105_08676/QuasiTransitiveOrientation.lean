module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Duffy, Todd Mullen, "An
   Analogue of Quasi-Transitivity for Edge-Coloured Graphs", arXiv:2105.08676,
   https://arxiv.org/abs/2105.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08676.EdgePartition

import PaperLib.Combinatorics.Digraph.Connectivity
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Quasi-Transitive Orientations and Ghouila–Houri's Theorem

This module formalizes under standard Lean axioms Section 1 (lines 53–70)
of Christopher Duffy and Todd Mullen, *An Analogue of Quasi-Transitivity for Edge-Coloured Graphs*
(`arXiv:2105.08676v1`): quasi-transitive digraphs and orientations, `P₃` forcing propagation,
uniquely quasi-transitively orientable graphs, and Ghouila–Houri's theorem characterizing
quasi-transitively orientable graphs as comparability graphs (proved in full generality without
finiteness assumptions via finite condensation induction and Tychonoff compactness).

## Main declarations

- `IsQuasiTransitiveDigraph`, `IsQuasiTransitiveOrientationOf`, `QuasiTransitiveOrientation`,
  `IsQuasiTransitivelyOrientable`, `IsUniquelyQTOrientable`
- `IsQuasiTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass`,
  `QuasiTransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass`,
  `QuasiTransitiveOrientation.card_eq_two_of_forall_sameEdgeClass`
- `ghouilaHouri_finite`, `ghouilaHouri`

## Source correspondence

Corresponds to `QT2EC_Publication_ArXiV_May_18,_2021.tex`:
- Section 1, lines 53–70: `IsQuasiTransitiveDigraph`,
  `IsQuasiTransitiveOrientationOf`, `QuasiTransitiveOrientation`,
  `IsQuasiTransitivelyOrientable`, `IsUniquelyQTOrientable`, `ghouilaHouri_finite`,
  `ghouilaHouri` (following the inductive comparability reduction on strongly connected
  quasi-transitive digraphs and Tychonoff compactness on `G.edgeSet → Bool`).

## Formalization Notes

None in the results formalized in this module; see `Papers/arxiv_2105_08676/UniquelyOrientable.lean`
and `README.md#formalization-notes` for the Section 4 partial-orientation discrepancy.
-/

public section

open Function Relation

namespace Papers.arxiv_2105_08676

/-! ### 1. Quasi-Transitive Digraphs and Quasi-Transitive Orientations -/

section QuasiTransitiveDefs

variable {V : Type*}

/-- A digraph `D` is *quasi-transitive* if for any two consecutive arcs `(x, y)` and `(y, z)`,
there is an arc between `x` and `z` (`D.Adj x z ∨ D.Adj z x`). -/
@[expose] def IsQuasiTransitiveDigraph (D : Digraph V) : Prop :=
  ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → D.Adj x z ∨ D.Adj z x
/-- Definitional unfolding of `IsQuasiTransitiveDigraph`. -/
lemma isQuasiTransitiveDigraph_def (D : Digraph V) :
    IsQuasiTransitiveDigraph D =
      ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → D.Adj x z ∨ D.Adj z x := rfl
/-- Logical characterization of `IsQuasiTransitiveDigraph`. -/
@[grind =] theorem isQuasiTransitiveDigraph_iff {D : Digraph V} :
    IsQuasiTransitiveDigraph D ↔
      ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → D.Adj x z ∨ D.Adj z x := .rfl

/-- Every transitive digraph is quasi-transitive. -/
theorem isQuasiTransitiveDigraph_of_isTransitive {D : Digraph V} (h : D.IsTransitive) :
    IsQuasiTransitiveDigraph D := fun _ _ _ hxy hyz ↦ Or.inl (h hxy hyz)
/-- The empty digraph `⊥` is quasi-transitive. -/
@[simp] theorem isQuasiTransitiveDigraph_bot : IsQuasiTransitiveDigraph (⊥ : Digraph V) :=
  fun _ _ _ h _ ↦ h.elim
/-- The converse `D.reverse` of a quasi-transitive digraph is quasi-transitive. -/
theorem IsQuasiTransitiveDigraph.reverse {D : Digraph V} (h : IsQuasiTransitiveDigraph D) :
    IsQuasiTransitiveDigraph D.reverse := fun _ _ _ hxy hyz ↦ h hyz hxy
/-- Arc reversal preserves and reflects quasi-transitivity of a digraph. -/
@[simp] theorem isQuasiTransitiveDigraph_reverse_iff {D : Digraph V} :
    IsQuasiTransitiveDigraph D.reverse ↔ IsQuasiTransitiveDigraph D :=
  ⟨fun h ↦ h.reverse, IsQuasiTransitiveDigraph.reverse⟩
/-- Every induced subdigraph `D.induce S` of a quasi-transitive digraph is quasi-transitive. -/
theorem IsQuasiTransitiveDigraph.induce {D : Digraph V} (h : IsQuasiTransitiveDigraph D)
    (S : Set V) : IsQuasiTransitiveDigraph (D.induce S) :=
  fun _ _ _ hxy hyz ↦ (h (Digraph.induce_adj.mp hxy) (Digraph.induce_adj.mp hyz)).imp
    Digraph.induce_adj.mpr Digraph.induce_adj.mpr

/-- A digraph `D` is a *quasi-transitive orientation* of a simple graph `G` if `D` is an
orientation of `G` and every directed `2`-path `(x, y), (y, z)` spans an edge `G.Adj x z`. -/
@[expose] def IsQuasiTransitiveOrientationOf (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsOrientationOf G ∧ ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → G.Adj x z
/-- Definitional unfolding of `IsQuasiTransitiveOrientationOf`. -/
lemma isQuasiTransitiveOrientationOf_def (D : Digraph V) (G : SimpleGraph V) :
    IsQuasiTransitiveOrientationOf D G =
      (D.IsOrientationOf G ∧ ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → G.Adj x z) := rfl
/-- Logical characterization of `IsQuasiTransitiveOrientationOf`. -/
@[grind =] theorem isQuasiTransitiveOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    IsQuasiTransitiveOrientationOf D G ↔
      D.IsOrientationOf G ∧ ∀ ⦃x y z : V⦄, D.Adj x y → D.Adj y z → G.Adj x z := .rfl
/-- `D` is a quasi-transitive orientation of `G` iff `D` is an orientation of `G` and `D` is a
quasi-transitive digraph. -/
theorem isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph {D : Digraph V}
    {G : SimpleGraph V} :
    IsQuasiTransitiveOrientationOf D G ↔ D.IsOrientationOf G ∧ IsQuasiTransitiveDigraph D :=
  ⟨fun ⟨hD, hadj⟩ ↦ ⟨hD, fun _ _ _ hxy hyz ↦ hD.adj_or_adj_of_adj (hadj hxy hyz)⟩,
    fun ⟨hD, hqt⟩ ↦ ⟨hD, fun _ _ _ hxy hyz ↦
      (hqt hxy hyz).elim hD.adj_of_adj fun hzx ↦ (hD.adj_of_adj hzx).symm⟩⟩

/-- Every transitive orientation of `G` is a quasi-transitive orientation of `G`. -/
theorem isQuasiTransitiveOrientationOf_of_isTransitiveOrientationOf {D : Digraph V}
    {G : SimpleGraph V} (h : D.IsTransitiveOrientationOf G) : IsQuasiTransitiveOrientationOf D G :=
  isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mpr
    ⟨h.1, isQuasiTransitiveDigraph_of_isTransitive h.2⟩
/-- A quasi-transitive orientation of `G` is an orientation of `G`. -/
theorem IsQuasiTransitiveOrientationOf.isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) : D.IsOrientationOf G := h.1
/-- A quasi-transitive orientation of `G` is a quasi-transitive digraph. -/
theorem IsQuasiTransitiveOrientationOf.isQuasiTransitiveDigraph {D : Digraph V}
    {G : SimpleGraph V} (h : IsQuasiTransitiveOrientationOf D G) : IsQuasiTransitiveDigraph D :=
  (isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mp h).2
/-- A quasi-transitive orientation of `G` is asymmetric (`IsOriented`). -/
theorem IsQuasiTransitiveOrientationOf.isOriented {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) : D.IsOriented := h.1.isOriented
/-- Every arc of a quasi-transitive orientation of `G` lies over an edge of `G`. -/
theorem IsQuasiTransitiveOrientationOf.adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) {u v : V} (huv : D.Adj u v) : G.Adj u v :=
  h.1.adj_of_adj huv
/-- Every edge of `G` is oriented in at least one direction in `D`. -/
theorem IsQuasiTransitiveOrientationOf.adj_or_adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) {u v : V} (huv : G.Adj u v) :
    D.Adj u v ∨ D.Adj v u := h.1.adj_or_adj_of_adj huv
/-- Arc reversal preserves and reflects being a quasi-transitive orientation of `G`. -/
@[simp] theorem isQuasiTransitiveOrientationOf_reverse_iff {D : Digraph V} {G : SimpleGraph V} :
    IsQuasiTransitiveOrientationOf D.reverse G ↔ IsQuasiTransitiveOrientationOf D G := by
  simp only [isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph,
    Digraph.isOrientationOf_reverse_iff, isQuasiTransitiveDigraph_reverse_iff]
/-- The converse of a quasi-transitive orientation of `G` is a quasi-transitive orientation of
`G`. -/
theorem IsQuasiTransitiveOrientationOf.reverse {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) : IsQuasiTransitiveOrientationOf D.reverse G :=
  isQuasiTransitiveOrientationOf_reverse_iff.mpr h
/-- The unique quasi-transitive orientation of `⊥` is `⊥`. -/
@[simp] theorem isQuasiTransitiveOrientationOf_bot_iff {D : Digraph V} :
    IsQuasiTransitiveOrientationOf D ⊥ ↔ D = ⊥ := by
  rw [isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph, Digraph.isOrientationOf_bot_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isQuasiTransitiveDigraph_bot⟩⟩
/-- Restricting a quasi-transitive orientation of `G` to `S` gives one of `G.induce S`. -/
theorem IsQuasiTransitiveOrientationOf.induce {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) (S : Set V) :
    IsQuasiTransitiveOrientationOf (D.induce S) (G.induce S) :=
  isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mpr
    ⟨h.1.induce S, h.isQuasiTransitiveDigraph.induce S⟩

/-- `P₃`-forcing lemma for quasi-transitive orientations: if `a ~ b ~ c` is an induced `P₃` in `G`,
then `D.Adj a b ↔ D.Adj c b`. -/
theorem IsQuasiTransitiveOrientationOf.adj_iff_of_p3 {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) : D.Adj a b ↔ D.Adj c b :=
  ⟨fun hDab ↦ (h.adj_or_adj_of_adj hbc).elim (fun hDbc ↦ absurd (h.2 hDab hDbc) hac) id,
    fun hDcb ↦ (h.adj_or_adj_of_adj hab).elim id fun hDba ↦ absurd (h.2 hDcb hDba).symm hac⟩

/-- Dual `P₃`-forcing lemma: under `G.Adj a b`, `G.Adj b c`, `¬ G.Adj a c`,
`D.Adj b a ↔ D.Adj b c`. -/
theorem IsQuasiTransitiveOrientationOf.adj_iff_of_p3_rev {D : Digraph V} {G : SimpleGraph V}
    (h : IsQuasiTransitiveOrientationOf D G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) : D.Adj b a ↔ D.Adj b c := by
  simpa only [Digraph.reverse_adj] using h.reverse.adj_iff_of_p3 hab hbc hac

/-- One-step forcing propagation for quasi-transitive orientations. -/
theorem IsQuasiTransitiveOrientationOf.agreesOnEdge_iff_of_forcingAdj
    {D₁ D₂ : Digraph V} {G : SimpleGraph V} (h₁ : IsQuasiTransitiveOrientationOf D₁ G)
    (h₂ : IsQuasiTransitiveOrientationOf D₂ G) {e f : G.edgeSet} (hef : G.ForcingAdj e f) :
    D₁.AgreesOnEdge D₂ e.1 ↔ D₁.AgreesOnEdge D₂ f.1 := by
  rcases hef with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩; · rfl
  · rw [he, hf, Sym2.eq_swap (a := b) (b := c), h₁.1.agreesOnEdge_mk_iff h₂.1 hab,
      h₁.1.agreesOnEdge_mk_iff h₂.1 hbc.symm, h₁.adj_iff_of_p3 hab hbc hac,
      h₂.adj_iff_of_p3 hab hbc hac]

/-- Path forcing propagation for quasi-transitive orientations along `G.SameEdgeClass`. -/
theorem IsQuasiTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass
    {D₁ D₂ : Digraph V} {G : SimpleGraph V} (h₁ : IsQuasiTransitiveOrientationOf D₁ G)
    (h₂ : IsQuasiTransitiveOrientationOf D₂ G) {e f : G.edgeSet} (hef : G.SameEdgeClass e f) :
    D₁.AgreesOnEdge D₂ e.1 ↔ D₁.AgreesOnEdge D₂ f.1 := by
  induction hef with
  | rel _ _ hrel => exact h₁.agreesOnEdge_iff_of_forcingAdj h₂ hrel
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Bundled *quasi-transitive orientation* of a simple graph `G`. -/
@[ext] structure QuasiTransitiveOrientation (G : SimpleGraph V) where
  /-- The underlying directed graph of the orientation. -/
  toDigraph : Digraph V
  /-- Certification that `toDigraph` is an orientation of `G`. -/
  isOrientationOf : toDigraph.IsOrientationOf G
  /-- Certification that `toDigraph` is quasi-transitive. -/
  isQuasiTransitive : IsQuasiTransitiveDigraph toDigraph

namespace QuasiTransitiveOrientation

variable {G : SimpleGraph V}

/-- `toDigraph` is injective on `QuasiTransitiveOrientation G`. -/
theorem toDigraph_injective : Injective (toDigraph (G := G)) :=
  fun _ _ h ↦ QuasiTransitiveOrientation.ext h
/-- Two quasi-transitive orientations of `G` are equal iff their underlying digraphs are equal. -/
@[simp] theorem toDigraph_inj {ρ₁ ρ₂ : QuasiTransitiveOrientation G} :
    ρ₁.toDigraph = ρ₂.toDigraph ↔ ρ₁ = ρ₂ := toDigraph_injective.eq_iff

variable (G) in
/-- Canonical equivalence between `QuasiTransitiveOrientation G` and the subtype of
quasi-transitive digraph orientations of `G`. -/
@[expose] def equivSubtype :
    QuasiTransitiveOrientation G ≃ {D : Digraph V // IsQuasiTransitiveOrientationOf D G} where
  toFun ρ := ⟨ρ.toDigraph, isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mpr
    ⟨ρ.isOrientationOf, ρ.isQuasiTransitive⟩⟩
  invFun D := ⟨D.1, D.2.1, (isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mp D.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (ρ : QuasiTransitiveOrientation G) :
    (equivSubtype G ρ : Digraph V) = ρ.toDigraph := rfl
@[simp, grind =] theorem equivSubtype_symm_apply
    (D : {D : Digraph V // IsQuasiTransitiveOrientationOf D G}) :
    ((equivSubtype G).symm D).toDigraph = D.1 := rfl

/-- Finiteness instance for `QuasiTransitiveOrientation G` on a `Fintype` vertex type. -/
noncomputable instance instFintype [Fintype V] : Fintype (QuasiTransitiveOrientation G) := by
  classical exact Fintype.ofEquiv _ (equivSubtype G).symm
/-- `Finite` instance for `QuasiTransitiveOrientation G` on a `Finite` vertex type. -/
instance instFinite [Finite V] : Finite (QuasiTransitiveOrientation G) := by
  cases nonempty_fintype V; infer_instance

/-- Bundled proof that `ρ.toDigraph` is a quasi-transitive orientation of `G`. -/
theorem isQuasiTransitiveOrientationOf (ρ : QuasiTransitiveOrientation G) :
    IsQuasiTransitiveOrientationOf ρ.toDigraph G :=
  isQuasiTransitiveOrientationOf_iff_isQuasiTransitiveDigraph.mpr
    ⟨ρ.isOrientationOf, ρ.isQuasiTransitive⟩
/-- Every directed arc of `ρ.toDigraph` lies over an undirected edge of `G`. -/
theorem adj_of_toDigraph_adj (ρ : QuasiTransitiveOrientation G) {u v : V}
    (h : ρ.toDigraph.Adj u v) : G.Adj u v := ρ.isOrientationOf.adj_of_adj h
/-- An undirected edge `G.Adj u v` holds iff `ρ` directs it from `u` to `v` or from `v` to `u`. -/
theorem adj_iff_or_rev (ρ : QuasiTransitiveOrientation G) {u v : V} :
    G.Adj u v ↔ ρ.toDigraph.Adj u v ∨ ρ.toDigraph.Adj v u :=
  ⟨ρ.isOrientationOf.adj_or_adj_of_adj,
    fun h ↦ h.elim ρ.adj_of_toDigraph_adj fun hvu ↦ (ρ.adj_of_toDigraph_adj hvu).symm⟩
/-- A quasi-transitive orientation never contains both `(u, v)` and `(v, u)`. -/
theorem not_adj_symm (ρ : QuasiTransitiveOrientation G) {u v : V} (h : ρ.toDigraph.Adj u v) :
    ¬ ρ.toDigraph.Adj v u := ρ.isOrientationOf.isOriented.not_adj_symm h
/-- Consecutive arcs in `ρ` span an edge of `G`. -/
theorem adj_of_adj_adj (ρ : QuasiTransitiveOrientation G) {x y z : V}
    (hxy : ρ.toDigraph.Adj x y) (hyz : ρ.toDigraph.Adj y z) : G.Adj x z :=
  ρ.isQuasiTransitiveOrientationOf.2 hxy hyz

/-- Convert any transitive orientation of `G` into a `QuasiTransitiveOrientation G`. -/
@[expose] def ofTransitiveOrientation (ρ : G.TransitiveOrientation) :
    QuasiTransitiveOrientation G where
  toDigraph := ρ.toDigraph
  isOrientationOf := ρ.isOrientationOf
  isQuasiTransitive := isQuasiTransitiveDigraph_of_isTransitive ρ.isTransitive
/-- Underlying digraph of `ofTransitiveOrientation ρ`. -/
@[simp, grind =] theorem ofTransitiveOrientation_toDigraph (ρ : G.TransitiveOrientation) :
    (ofTransitiveOrientation ρ).toDigraph = ρ.toDigraph := rfl
/-- Coercion from `G.TransitiveOrientation` to `QuasiTransitiveOrientation G`. -/
instance instCoeTransitiveOrientation :
    Coe G.TransitiveOrientation (QuasiTransitiveOrientation G) := ⟨ofTransitiveOrientation⟩
/-- The inclusion `ofTransitiveOrientation` is injective. -/
theorem ofTransitiveOrientation_injective : Injective (ofTransitiveOrientation (G := G)) :=
  fun _ _ h ↦ SimpleGraph.TransitiveOrientation.toDigraph_injective (congrArg toDigraph h)

/-- Arc-reversed quasi-transitive orientation `ρ.reverse`. -/
@[expose] def reverse (ρ : QuasiTransitiveOrientation G) : QuasiTransitiveOrientation G where
  toDigraph := ρ.toDigraph.reverse
  isOrientationOf := Digraph.isOrientationOf_reverse_iff.mpr ρ.isOrientationOf
  isQuasiTransitive := ρ.isQuasiTransitive.reverse
/-- Underlying digraph of `ρ.reverse`. -/
@[simp, grind =] theorem reverse_toDigraph (ρ : QuasiTransitiveOrientation G) :
    ρ.reverse.toDigraph = ρ.toDigraph.reverse := rfl
/-- Reversing twice recovers `ρ`. -/
@[simp, grind =] theorem reverse_reverse (ρ : QuasiTransitiveOrientation G) :
    ρ.reverse.reverse = ρ := by ext; simp
/-- Arc reversal is an involution on `QuasiTransitiveOrientation G`. -/
theorem reverse_involutive : Involutive (reverse (G := G)) := reverse_reverse
/-- Arc reversal is injective on `QuasiTransitiveOrientation G`. -/
theorem reverse_injective : Injective (reverse (G := G)) := reverse_involutive.injective
/-- Two orientations have equal reverses iff they are equal. -/
@[simp] theorem reverse_inj {ρ₁ ρ₂ : QuasiTransitiveOrientation G} :
    ρ₁.reverse = ρ₂.reverse ↔ ρ₁ = ρ₂ := reverse_injective.eq_iff

variable (G) in
/-- Arc reversal as an involutive self-equivalence on `QuasiTransitiveOrientation G`. -/
@[expose] def reverseEquiv : QuasiTransitiveOrientation G ≃ QuasiTransitiveOrientation G :=
  ⟨reverse, reverse, reverse_reverse, reverse_reverse⟩
@[simp, grind =] theorem reverseEquiv_apply (ρ : QuasiTransitiveOrientation G) :
    reverseEquiv G ρ = ρ.reverse := rfl
@[simp, grind =] theorem reverseEquiv_symm_apply (ρ : QuasiTransitiveOrientation G) :
    (reverseEquiv G).symm ρ = ρ.reverse := rfl
@[simp] theorem reverseEquiv_symm : (reverseEquiv G).symm = reverseEquiv G := rfl

/-- Whenever `G ≠ ⊥`, every quasi-transitive orientation is strictly distinct from its reverse. -/
theorem reverse_ne_self_of_ne_bot (hG : G ≠ ⊥) (ρ : QuasiTransitiveOrientation G) :
    ρ.reverse ≠ ρ := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra hnone; push Not at hnone; exact hG (by ext u v; simp [hnone u v])
  obtain ⟨u, v, huv⟩ := hex; intro heq
  rcases ρ.isOrientationOf.adj_or_adj_of_adj huv with h | h
  · exact ρ.not_adj_symm h (heq ▸ h : ρ.reverse.toDigraph.Adj u v)
  · exact ρ.not_adj_symm h (heq ▸ h : ρ.reverse.toDigraph.Adj v u)

/-- The edgeless graph `⊥` has a unique quasi-transitive orientation, namely `⊥`. -/
noncomputable instance instUniqueBot : Unique (QuasiTransitiveOrientation (⊥ : SimpleGraph V)) where
  default := ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, isQuasiTransitiveDigraph_bot⟩
  uniq ρ := toDigraph_injective (Digraph.isOrientationOf_bot_iff.mp ρ.isOrientationOf)

/-- Bundled forcing propagation along `G.SameEdgeClass` for `QuasiTransitiveOrientation G`. -/
theorem agreesOnEdge_iff_of_sameEdgeClass (ρ₁ ρ₂ : QuasiTransitiveOrientation G)
    {e f : G.edgeSet} (hef : G.SameEdgeClass e f) :
    ρ₁.toDigraph.AgreesOnEdge ρ₂.toDigraph e.1 ↔ ρ₁.toDigraph.AgreesOnEdge ρ₂.toDigraph f.1 :=
  IsQuasiTransitiveOrientationOf.agreesOnEdge_iff_of_sameEdgeClass
    ρ₁.isQuasiTransitiveOrientationOf ρ₂.isQuasiTransitiveOrientationOf hef

/-- If all edges of `G` belong to the same edge class, any two quasi-transitive orientations of `G`
are either equal or reversals of each other. -/
theorem eq_or_eq_reverse_of_forall_sameEdgeClass (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f)
    (ρ₁ ρ₂ : QuasiTransitiveOrientation G) : ρ₂ = ρ₁ ∨ ρ₂ = ρ₁.reverse := by
  by_cases hempty : IsEmpty G.edgeSet
  · left; have hbot : G = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      exact fun huv ↦ hempty.false ⟨s(u, v), huv⟩
    subst hbot; exact Subsingleton.elim _ _
  · obtain ⟨e₀⟩ := not_isEmpty_iff.mp hempty
    rcases ρ₁.isOrientationOf.agreesOnEdge_or_reverse ρ₂.isOrientationOf e₀.2 with h | h
    · exact Or.inl <| toDigraph_injective (ρ₁.isOrientationOf.eq_of_forall_agreesOnEdge
        ρ₂.isOrientationOf fun e he ↦
          (ρ₁.agreesOnEdge_iff_of_sameEdgeClass ρ₂ (hall e₀ ⟨e, he⟩)).mp h).symm
    · exact Or.inr <| by
        rw [← reverse_reverse ρ₂, reverse_inj]
        exact toDigraph_injective (ρ₁.isOrientationOf.eq_of_forall_agreesOnEdge
          ρ₂.reverse.isOrientationOf fun e he ↦
            (ρ₁.agreesOnEdge_iff_of_sameEdgeClass ρ₂.reverse (hall e₀ ⟨e, he⟩)).mp h).symm

/-- If all edges of `G` lie in one edge class, `G ≠ ⊥`, and `G` admits a quasi-transitive
orientation, then `Nat.card (QuasiTransitiveOrientation G) = 2`. -/
theorem card_eq_two_of_forall_sameEdgeClass (hall : ∀ e f : G.edgeSet, G.SameEdgeClass e f)
    (hG : G ≠ ⊥) (ρ₀ : QuasiTransitiveOrientation G) :
    Nat.card (QuasiTransitiveOrientation G) = 2 := by
  let f : Bool → QuasiTransitiveOrientation G := fun b ↦ if b then ρ₀ else ρ₀.reverse
  have hbij : Bijective f := ⟨fun a b hab ↦ by
      cases a <;> cases b <;> first | rfl | exact absurd hab (ρ₀.reverse_ne_self_of_ne_bot hG) |
        exact absurd hab.symm (ρ₀.reverse_ne_self_of_ne_bot hG),
    fun ρ ↦ (eq_or_eq_reverse_of_forall_sameEdgeClass hall ρ₀ ρ).elim
      (fun h ↦ ⟨true, h.symm⟩) (fun h ↦ ⟨false, h.symm⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (by simp)

end QuasiTransitiveOrientation

/-- A simple graph `G` is *quasi-transitively orientable* if it admits at least one
quasi-transitive orientation. -/
@[expose] def IsQuasiTransitivelyOrientable (G : SimpleGraph V) : Prop :=
  Nonempty (QuasiTransitiveOrientation G)
/-- Definitional unfolding of `IsQuasiTransitivelyOrientable`. -/
lemma isQuasiTransitivelyOrientable_def (G : SimpleGraph V) :
    IsQuasiTransitivelyOrientable G = Nonempty (QuasiTransitiveOrientation G) := rfl
/-- Logical characterization of `IsQuasiTransitivelyOrientable`. -/
@[grind =] theorem isQuasiTransitivelyOrientable_iff {G : SimpleGraph V} :
    IsQuasiTransitivelyOrientable G ↔ ∃ D : Digraph V, IsQuasiTransitiveOrientationOf D G :=
  ⟨fun ⟨ρ⟩ ↦ ⟨ρ.toDigraph, ρ.isQuasiTransitiveOrientationOf⟩,
    fun ⟨D, hD⟩ ↦ ⟨(QuasiTransitiveOrientation.equivSubtype G).symm ⟨D, hD⟩⟩⟩
/-- Every comparability graph is quasi-transitively orientable. -/
theorem isQuasiTransitivelyOrientable_of_isComparabilityGraph {G : SimpleGraph V}
    (h : G.IsComparabilityGraph) : IsQuasiTransitivelyOrientable G :=
  let ⟨ρ⟩ := h; ⟨QuasiTransitiveOrientation.ofTransitiveOrientation ρ⟩

/-- A simple graph `G` is *uniquely quasi-transitively orientable* if it admits exactly two
quasi-transitive orientations. -/
@[expose] def IsUniquelyQTOrientable (G : SimpleGraph V) : Prop :=
  Nat.card (QuasiTransitiveOrientation G) = 2
/-- Definitional unfolding of `IsUniquelyQTOrientable`. -/
lemma isUniquelyQTOrientable_def (G : SimpleGraph V) :
    IsUniquelyQTOrientable G = (Nat.card (QuasiTransitiveOrientation G) = 2) := rfl
/-- Logical characterization of `IsUniquelyQTOrientable`. -/
@[grind =] theorem isUniquelyQTOrientable_iff {G : SimpleGraph V} :
    IsUniquelyQTOrientable G ↔ Nat.card (QuasiTransitiveOrientation G) = 2 := .rfl
/-- Every uniquely quasi-transitively orientable graph is quasi-transitively orientable. -/
theorem IsUniquelyQTOrientable.isQuasiTransitivelyOrientable {G : SimpleGraph V}
    (h : IsUniquelyQTOrientable G) : IsQuasiTransitivelyOrientable G := by
  by_contra hemp; rw [isQuasiTransitivelyOrientable_def, not_nonempty_iff] at hemp
  have h0 : Nat.card (QuasiTransitiveOrientation G) = 0 := Nat.card_of_isEmpty
  rw [isUniquelyQTOrientable_iff, h0] at h; omega

end QuasiTransitiveDefs

/-! ### 2. Ghouila–Houri's Theorem -/

section GhouilaHouri

private lemma qt_scc_adj_out {V : Type*} {D : Digraph V} (hQT : IsQuasiTransitiveDigraph D)
    {x u v : V} (hneq : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ x ≠
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
    (hxu : D.Adj x u) (huv : ReflTransGen D.Adj u v) : D.Adj x v := by
  induction huv with
  | refl => exact hxu
  | @tail w z huw hwz ih =>
    rcases hQT ih hwz with hxz | hzx
    · exact hxz
    · exact absurd (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr
        ⟨.single hxu, (huw.tail hwz).tail hzx⟩) hneq

private lemma qt_scc_adj_in {V : Type*} {D : Digraph V} (hQT : IsQuasiTransitiveDigraph D)
    {x u v : V} (hneq : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ x ≠
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
    (hux : D.Adj u x) (hvu : ReflTransGen D.Adj v u) : D.Adj v x := by
  have hneq' : @Quiver.StronglyConnectedComponent.mk V ⟨D.reverse.AdjHom⟩ x ≠
      @Quiver.StronglyConnectedComponent.mk V ⟨D.reverse.AdjHom⟩ u := fun heq ↦ hneq <| by
    simp only [Digraph.stronglyConnectedComponent_mk_eq_mk_iff,
      Digraph.reflTransGen_reverse_iff] at heq ⊢
    exact ⟨heq.2, heq.1⟩
  exact qt_scc_adj_out hQT.reverse hneq' hux (Digraph.reflTransGen_reverse_iff.mpr hvu)

private lemma qt_condensation_adj_all {V : Type*} {D : Digraph V}
    (hQT : IsQuasiTransitiveDigraph D) {q₁ q₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩}
    (hq : D.condensation.Adj q₁ q₂) {u v : V}
    (hu : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u = q₁)
    (hv : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v = q₂) : D.Adj u v := by
  obtain ⟨hne, a, b, ha, hb, hab⟩ := hq
  have hav : D.Adj a v := qt_scc_adj_out hQT (by rw [ha, hb]; exact hne) hab
    (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp (hb.trans hv.symm)).1
  exact qt_scc_adj_in hQT (by rw [hv, ha]; exact hne.symm) hav
    (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp (hu.trans ha.symm)).1

private lemma qt_condensation_isTransitive {V : Type*} {D : Digraph V}
    (hQT : IsQuasiTransitiveDigraph D) : D.condensation.IsTransitive := by
  intro q₁ q₂ q₃ h₁₂ h₂₃
  have hacyc := Digraph.isAcyclic_condensation D
  have hne13 : q₁ ≠ q₃ := fun h ↦ by subst h; exact hacyc.isOriented.not_adj_symm h₁₂ h₂₃
  obtain ⟨u₁, hu₁⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ q₁
  obtain ⟨u₂, hu₂⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ q₂
  obtain ⟨u₃, hu₃⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ q₃
  rcases hQT (qt_condensation_adj_all hQT h₁₂ hu₁ hu₂)
      (qt_condensation_adj_all hQT h₂₃ hu₂ hu₃) with hd13 | hd31
  · exact ⟨hne13, u₁, u₃, hu₁, hu₃, hd13⟩
  · exact absurd (hacyc q₁ (((TransGen.single h₁₂).tail h₂₃).tail
      ⟨hne13.symm, u₃, u₁, hu₃, hu₁, hd31⟩)) id

private lemma exists_connected_induce_compl_singleton {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ x : V, (H.induce ({x}ᶜ : Set V)).Connected := by
  classical
  obtain ⟨r⟩ := hH.nonempty
  obtain ⟨x, _, hxmax⟩ := Finset.univ.exists_max_image (fun y : V ↦ H.dist r y)
    ⟨r, Finset.mem_univ r⟩
  have hxr : x ≠ r := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hyr⟩ := exists_ne r
    have hpos : 0 < H.dist r y := hH.pos_dist_of_ne hyr.symm
    have hle := hxmax y (Finset.mem_univ y)
    intro heq; subst heq; simp only [SimpleGraph.dist_self] at hle; omega
  refine ⟨x, { nonempty := ⟨⟨r, hxr.symm⟩⟩, preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_ }⟩
  suffices hreach : ∀ w (hw : w ∈ ({x}ᶜ : Set V)),
      (H.induce ({x}ᶜ : Set V)).Reachable ⟨r, hxr.symm⟩ ⟨w, hw⟩ from
    (hreach u hu).symm.trans (hreach v hv)
  intro w hw; obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist r w
  have hx_not : x ∉ p.support := fun hmem ↦ by
    have hwx : w ≠ x := hw
    have hle1 : H.dist r x ≤ (p.takeUntil x hmem).length := SimpleGraph.dist_le _
    have hpos2 : 0 < (p.dropUntil x hmem).length := by
      cases hq : p.dropUntil x hmem with
      | nil => exact absurd rfl hwx.symm
      | cons _ _ => exact Nat.succ_pos _
    have hsum : (p.takeUntil x hmem).length + (p.dropUntil x hmem).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, p.take_spec hmem]
    have hle_max := hxmax w (Finset.mem_univ w); omega
  exact ⟨p.induce ({x}ᶜ : Set V) fun z hz hzx ↦ hx_not (hzx ▸ hz)⟩

private lemma ghouilaHouri_ind_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V), Fintype.card V = n →
      D.IsOriented → IsQuasiTransitiveDigraph D →
      D.toSimpleGraphInclusive.IsComparabilityGraph ∧
        (2 ≤ n → D.IsStronglyConnected → ¬ (D.toSimpleGraphInclusive)ᶜ.Connected) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro V _ D hcard hOri hQT; classical
  let G := D.toSimpleGraphInclusive; have hDG : D.IsOrientationOf G := ⟨hOri, rfl⟩
  have hstep2 : 2 ≤ n → D.IsStronglyConnected → ¬ Gᶜ.Connected := by
    intro hn2 hstrong hGc
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      have hpair : ∀ z : V, z = a ∨ z = b := fun z ↦ by
        have hmem : z ∈ ({a, b} : Finset V) := (Finset.eq_univ_of_card _
          (by rw [Finset.card_pair hab, hcard])) ▸ Finset.mem_univ z
        simpa using hmem
      have hGzb : G.Adj a b := by
        cases hstrong a b with
        | refl => exact (hab rfl).elim
        | @tail z _ _ hzb =>
          rcases hpair z with rfl | rfl
          · exact hDG.adj_of_adj hzb
          · exact (hOri.isLoopless.ne_of_adj hzb rfl).elim
      obtain ⟨p⟩ := hGc a b
      cases p with | nil => exact hab rfl | @cons _ w _ haw _ =>
        rcases hpair w with rfl | rfl
        · exact haw.1 rfl
        · exact haw.2 hGzb
    · obtain ⟨x, hxconn⟩ := exists_connected_induce_compl_singleton hGc (by omega)
      let S : Set V := {x}ᶜ; let D' := D.induce S; let G' := D'.toSimpleGraphInclusive
      have hD'G' : D'.IsOrientationOf G' := ⟨hOri.induce S, rfl⟩
      have hG'_eq : G' = G.induce S := (hDG.induce S).2
      have hG'c_eq : G'ᶜ = (Gᶜ).induce S := by
        ext ⟨a, _⟩ ⟨b, _⟩; simp [hG'_eq, SimpleGraph.compl_adj, Subtype.ext_iff]
      have hcardS : Fintype.card S = n - 1 := by
        have hlt := Fintype.card_subtype_compl (fun z : V ↦ z = x)
        have h1 : Fintype.card {z : V // z = x} = 1 := Fintype.card_unique
        change Fintype.card {z : V // ¬ z = x} = Fintype.card V - Fintype.card {z : V // z = x}
          at hlt
        rw [hcard, h1] at hlt; exact hlt
      have hnot_strong : ¬ D'.IsStronglyConnected := fun hs ↦
        (ih (n - 1) (by omega) D' hcardS (hOri.induce S) (hQT.induce S)).2 (by omega) hs
          (hG'c_eq ▸ hxconn)
      let SCC := @Quiver.StronglyConnectedComponent S ⟨D'.AdjHom⟩
      let mk : S → SCC := @Quiver.StronglyConnectedComponent.mk S ⟨D'.AdjHom⟩
      have hmk_surj : Surjective mk :=
        @Quiver.StronglyConnectedComponent.mk_surjective S ⟨D'.AdjHom⟩
      have : Nontrivial SCC := nontrivial_iff.mpr <| by
        by_contra hall; push Not at hall
        exact hnot_strong fun u v ↦
          (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp (hall (mk u) (mk v))).1
      let Q := D'.condensation
      have hQacyc : Q.IsAcyclic := Digraph.isAcyclic_condensation D'
      have hQtrans : Q.IsTransitive := qt_condensation_isTransitive (hQT.induce S)
      let L : Set SCC := {q | ∃ u : S, mk u = q ∧ D.Adj x u.1}
      let R : Set SCC := {q | ∃ u : S, mk u = q ∧ D.Adj u.1 x}
      have hsource_L : ∀ q, Q.IsSource q → q ∈ L := fun q hq ↦ by
        let T : Set V := {v | ∃ u : S, mk u = q ∧ v = u.1}; obtain ⟨u₀, hu₀⟩ := hmk_surj q
        obtain ⟨w, ⟨w', hw', rfl⟩, y, hyT, hdyw⟩ :=
          hstrong.reverse.exists_adj_mem_notMem (⟨u₀.1, u₀, hu₀, rfl⟩ : T.Nonempty) fun h ↦ by
            obtain ⟨u, _, hxu⟩ : x ∈ T := h ▸ Set.mem_univ x; exact u.2 (hxu.symm : u.1 = x)
        change D.Adj y w'.1 at hdyw; by_cases hyx : y = x
        · subst hyx; exact ⟨w', hw', hdyw⟩
        · exact absurd (hq (mk ⟨y, hyx⟩) ⟨fun heq ↦ hyT ⟨⟨y, hyx⟩, heq, rfl⟩,
            ⟨y, hyx⟩, w', rfl, hw', Digraph.induce_adj.mpr hdyw⟩) id
      have hsink_R : ∀ q, Q.IsSink q → q ∈ R := fun q hq ↦ by
        let T : Set V := {v | ∃ u : S, mk u = q ∧ v = u.1}; obtain ⟨u₀, hu₀⟩ := hmk_surj q
        obtain ⟨w, ⟨w', hw', rfl⟩, y, hyT, hdw⟩ :=
          hstrong.exists_adj_mem_notMem (⟨u₀.1, u₀, hu₀, rfl⟩ : T.Nonempty) fun h ↦ by
            obtain ⟨u, _, hxu⟩ : x ∈ T := h ▸ Set.mem_univ x; exact u.2 (hxu.symm : u.1 = x)
        by_cases hyx : y = x
        · subst hyx; exact ⟨w', hw', hdw⟩
        · exact absurd (hq (mk ⟨y, hyx⟩) ⟨fun heq ↦ hyT ⟨⟨y, hyx⟩, heq.symm, rfl⟩,
            w', ⟨y, hyx⟩, hw', rfl, Digraph.induce_adj.mpr hdw⟩) id
      have hLR_adj : ∀ {q₁ q₂ : SCC}, q₁ ∈ L → q₂ ∈ R → q₁ ≠ q₂ →
          ∀ {a b : S}, mk a = q₁ → mk b = q₂ → G'.Adj a b := by
        intro q₁ q₂ ⟨u₁, hu₁, hxu₁⟩ ⟨u₂, hu₂, hu₂x⟩ hne a b ha hb
        rcases hQT hu₂x hxu₁ with h21 | h12
        · exact (hD'G'.adj_of_adj (qt_condensation_adj_all (hQT.induce S)
            ⟨hne.symm, u₂, u₁, hu₂, hu₁, Digraph.induce_adj.mpr h21⟩ hb ha)).symm
        · exact hD'G'.adj_of_adj (qt_condensation_adj_all (hQT.induce S)
            ⟨hne, u₁, u₂, hu₁, hu₂, Digraph.induce_adj.mpr h12⟩ ha hb)
      have hL_or_R : ∀ q : SCC, q ∈ L ∨ q ∈ R := fun q ↦ by
        let T : Set SCC := {p | ReflTransGen Q.Adj p q}
        have : Nonempty T := ⟨⟨q, .refl⟩⟩; have : Finite T := Subtype.finite
        obtain ⟨p₀, hp₀⟩ := (hQacyc.induce T).exists_isSource
        have hq₀L : p₀.1 ∈ L := hsource_L p₀.1 fun r hrQ ↦
          hp₀ ⟨r, (ReflTransGen.single hrQ).trans p₀.2⟩ (Digraph.induce_adj.mpr hrQ)
        rcases reflTransGen_iff_eq_or_transGen.mp p₀.2 with heq | htr
        · exact Or.inl (heq ▸ hq₀L)
        · have hQpq : Q.Adj p₀.1 q := by
            induction htr with
            | single hadj => exact hadj
            | tail _ hadj ih => exact hQtrans ih hadj
          obtain ⟨w₀, hw₀, hxw₀⟩ := hq₀L; obtain ⟨u, hu⟩ := hmk_surj q
          rcases hQT hxw₀ (Digraph.induce_adj.mp (qt_condensation_adj_all (hQT.induce S)
            hQpq hw₀ hu)) with hxu | hux
          exacts [Or.inl ⟨u, hu, hxu⟩, Or.inr ⟨u, hu, hux⟩]
      have hcut_G'c : ∀ {A : Set S}, A.Nonempty → A ≠ Set.univ →
          ∃ a ∈ A, ∃ b ∉ A, G'ᶜ.Adj a b := fun {A} ⟨a, ha⟩ hAnu ↦ by
        obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr hAnu
        obtain ⟨p⟩ := (hG'c_eq ▸ hxconn) a b
        induction p with
        | nil => exact (hb ha).elim
        | @cons u w _ hadj _ ih =>
          by_cases hw : w ∈ A
          · exact ih hw hb
          · exact ⟨u, ha, w, hw, hadj⟩
      by_cases hLR : (L ∩ R).Nonempty
      · obtain ⟨q, hqL, hqR⟩ := hLR
        let A : Set S := {u | mk u = q}; obtain ⟨u₀, hu₀⟩ := hmk_surj q
        have hAnu : A ≠ Set.univ := fun h ↦ by
          obtain ⟨q', hq'⟩ := exists_ne q; obtain ⟨v₀, hv₀⟩ := hmk_surj q'
          have hv₀A : v₀ ∈ A := h ▸ Set.mem_univ v₀; exact hq' (hv₀.symm.trans hv₀A)
        obtain ⟨a, ha, b, hb, hGc_ab⟩ := hcut_G'c ⟨u₀, hu₀⟩ hAnu
        have ha' : mk a = q := ha
        have hne_ab : mk a ≠ mk b := fun h ↦ hb (by change mk b = q; exact h.symm.trans ha')
        rcases hL_or_R (mk b) with hbL | hbR
        · exact hGc_ab.2 (hLR_adj hbL hqR (by simpa [ha'] using hne_ab.symm) rfl ha').symm
        · exact hGc_ab.2 (hLR_adj hqL hbR (by simpa [ha'] using hne_ab) ha' rfl)
      · have hdisj : Disjoint L R :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hLR)
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨y₀, hy₀⟩ := exists_ne x; have : Nonempty SCC := ⟨mk ⟨y₀, hy₀⟩⟩
        obtain ⟨q₀, hq₀⟩ := hQacyc.exists_isSource; obtain ⟨q₁, hq₁⟩ := hQacyc.exists_isSink
        let A : Set S := {u | mk u ∈ L}
        obtain ⟨u₀, hu₀⟩ := hmk_surj q₀; obtain ⟨u₁, hu₁⟩ := hmk_surj q₁
        have hAne : A.Nonempty := ⟨u₀, by change mk u₀ ∈ L; rw [hu₀]; exact hsource_L q₀ hq₀⟩
        have hAnu : A ≠ Set.univ := fun h ↦ by
          have hu₁A : u₁ ∈ A := h ▸ Set.mem_univ u₁
          exact Set.disjoint_left.mp hdisj hu₁A (by rw [hu₁]; exact hsink_R q₁ hq₁)
        obtain ⟨a, ha, b, hb, hGc_ab⟩ := hcut_G'c hAne hAnu
        exact hGc_ab.2 (hLR_adj ha ((hL_or_R (mk b)).resolve_left hb)
          (fun h ↦ hb (by change mk b ∈ L; rw [← h]; exact ha)) rfl rfl)
  refine ⟨?_, hstep2⟩
  have hglue : ∀ {I : Type u} (f : V → I) (R : I → I → Prop),
      (∀ ⦃i j⦄, R i j → ¬ R j i) → (∀ ⦃i j k⦄, R i j → R j k → R i k) →
      (∀ ⦃u v⦄, R (f u) (f v) → G.Adj u v) →
      (∀ ⦃u v⦄, f u ≠ f v → G.Adj u v → R (f u) (f v) ∨ R (f v) (f u)) →
      (∀ i : I, (G.induce {v | f v = i}).IsComparabilityGraph) →
      G.IsComparabilityGraph := fun {I} f R hRasym hRtrans hRadj hRcomp hfib ↦ by
    let T : ∀ i : I, (G.induce {v | f v = i}).TransitiveOrientation :=
      fun i ↦ Classical.choice (hfib i)
    let D_tr : Digraph V := ⟨fun u v ↦ (∃ (i : I) (hu : f u = i) (hv : f v = i),
      (T i).toDigraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨ R (f u) (f v)⟩
    refine SimpleGraph.isComparabilityGraph_iff.mpr ⟨D_tr, ?_, ?_⟩
    · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
      · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false,
          not_and, D_tr]
        rintro (⟨i, hu, hv, huv⟩ | h1) (⟨j, hv', hu', hvu⟩ | h2)
        · obtain rfl : i = j := hu.symm.trans hu'; exact (T i).not_adj_symm huv hvu
        · exact hRasym (by rwa [hv, hu] at h2) (by rwa [hv, hu] at h2)
        · exact hRasym (by rwa [hu', hv'] at h1) (by rwa [hu', hv'] at h1)
        · exact hRasym h1 h2
      · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D_tr]
        refine ⟨?_, fun huv ↦ ?_⟩
        · rintro ((⟨i, _, _, huv⟩ | hR) | (⟨i, _, _, hvu⟩ | hR))
          exacts [(T i).adj_of_toDigraph_adj huv, hRadj hR,
            ((T i).adj_of_toDigraph_adj hvu).symm, (hRadj hR).symm]
        · by_cases hsame : f u = f v
          · rcases (T (f u)).isOrientationOf.adj_or_adj_of_adj (SimpleGraph.induce_adj.mpr huv :
              (G.induce {w | f w = f u}).Adj ⟨u, rfl⟩ ⟨v, hsame.symm⟩) with h1 | h2
            exacts [Or.inl (Or.inl ⟨f u, rfl, hsame.symm, h1⟩),
              Or.inr (Or.inl ⟨f u, hsame.symm, rfl, h2⟩)]
          · exact (hRcomp hsame huv).imp Or.inr Or.inr
    · intro a b c hab hbc
      rcases hab with ⟨ia, ha, hb₁, hab'⟩ | h1 <;> rcases hbc with ⟨ib, hb₂, hc, hbc'⟩ | h2
      · obtain rfl : ia = ib := hb₁.symm.trans hb₂
        exact Or.inl ⟨ia, ha, hc, (T ia).trans hab' hbc'⟩
      · exact Or.inr (by rw [ha, ← hb₁]; exact h2)
      · exact Or.inr (by rw [hc, ← hb₂]; exact h1)
      · exact Or.inr (hRtrans h1 h2)
  have hlt_card : ∀ (p : V → Prop) [DecidablePred p], (∃ w, ¬ p w) →
      Fintype.card {v : V // p v} < n := fun p _ ⟨w, hw⟩ ↦ by
    have hpos : 0 < Fintype.card {z : V // ¬ p z} := Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
    have hsub := Fintype.card_subtype_compl p; have hle := Fintype.card_subtype_le p; omega
  by_cases hstrong : D.IsStronglyConnected
  · by_cases hn2 : 2 ≤ n
    · have hnotGc : ¬ Gᶜ.Connected := hstep2 hn2 hstrong
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have : Nontrivial Gᶜ.ConnectedComponent := nontrivial_iff.mpr <| by
        by_contra hall; push Not at hall
        exact hnotGc ⟨fun u v ↦ SimpleGraph.ConnectedComponent.eq.mp (hall _ _)⟩
      refine hglue Gᶜ.connectedComponentMk WellOrderingRel (fun _ _ h ↦ asymm h)
        (fun _ _ _ h₁ h₂ ↦ trans_of WellOrderingRel h₁ h₂) (fun u v hwo ↦ ?_)
        (fun u v hne _ ↦ (trichotomous_of WellOrderingRel _ _).elim Or.inl
          (fun h ↦ (h.elim (fun heq ↦ (hne heq).elim) Or.inr))) (fun c ↦ ?_)
      · have hne_c : Gᶜ.connectedComponentMk u ≠ Gᶜ.connectedComponentMk v :=
          ne_of_irrefl (r := WellOrderingRel) hwo
        have huv_ne : u ≠ v := fun h ↦ hne_c (congrArg _ h)
        have hnc : ¬ Gᶜ.Adj u v := fun hadj ↦
          hne_c (SimpleGraph.ConnectedComponent.sound hadj.reachable)
        simpa [SimpleGraph.compl_adj, huv_ne] using hnc
      · have hc_nu : c.supp ≠ Set.univ := fun h ↦ by
          obtain ⟨d, hdc⟩ := exists_ne c; obtain ⟨w, hw⟩ := d.nonempty_supp
          exact hdc (SimpleGraph.ConnectedComponent.eq_of_common_vertex hw (h ▸ Set.mem_univ w))
        have hm := (Fintype.card_congr (Equiv.refl c.supp)).trans_lt
          (hlt_card (fun z : V ↦ z ∈ c.supp) (Set.nonempty_compl.mpr hc_nu))
        change (G.induce c.supp).IsComparabilityGraph
        simpa only [(hDG.induce c.supp).2] using (ih _ hm (D.induce c.supp) rfl
          (hOri.induce c.supp) (hQT.induce c.supp)).1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hbot : G = ⊥ := by ext u v; simp [Subsingleton.elim u v]
      change G.IsComparabilityGraph
      rw [hbot]; exact ⟨SimpleGraph.TransitiveOrientation.instUniqueBot.default⟩
  · let SCC := @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩
    let mk : V → SCC := @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩
    let Q := D.condensation
    have hQacyc : Q.IsAcyclic := Digraph.isAcyclic_condensation D
    have hQtrans : Q.IsTransitive := qt_condensation_isTransitive hQT
    refine hglue mk Q.Adj (fun _ _ h ↦ hQacyc.isOriented.not_adj_symm h)
      (fun _ _ _ h₁ h₂ ↦ hQtrans h₁ h₂)
      (fun u v hq ↦ hDG.adj_of_adj (qt_condensation_adj_all hQT hq rfl rfl))
      (fun u v hne huv ↦ (hDG.adj_or_adj_of_adj huv).imp
        (fun h ↦ ⟨hne, u, v, rfl, rfl, h⟩) (fun h ↦ ⟨Ne.symm hne, v, u, rfl, rfl, h⟩))
      (fun q ↦ ?_)
    have hnu : {v : V | mk v = q} ≠ Set.univ := fun h ↦ hstrong fun u v ↦
      (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp
        ((by change u ∈ {v | mk v = q}; rw [h]; exact Set.mem_univ u : mk u = q).trans
          (by change v ∈ {v | mk v = q}; rw [h]; exact Set.mem_univ v : mk v = q).symm)).1
    have hm := (Fintype.card_congr (Equiv.refl _)).trans_lt
      (hlt_card (fun z : V ↦ mk z = q) (Set.nonempty_compl.mpr hnu))
    simpa only [(hDG.induce {v : V | mk v = q}).2] using (ih _ hm
      (D.induce {v : V | mk v = q}) rfl (hOri.induce _) (hQT.induce _)).1

/-- **Ghouila–Houri's theorem (finite case)**: a finite simple graph admits a quasi-transitive
orientation if and only if it is a comparability graph. -/
theorem ghouilaHouri_finite {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsQuasiTransitivelyOrientable G ↔ G.IsComparabilityGraph := by
  refine ⟨fun ⟨ρ⟩ ↦ ?_, isQuasiTransitivelyOrientable_of_isComparabilityGraph⟩
  cases nonempty_fintype V
  have hG : ρ.toDigraph.toSimpleGraphInclusive = G := ρ.isOrientationOf.2
  rw [← hG]
  exact (ghouilaHouri_ind_aux (Fintype.card V) ρ.toDigraph rfl
    ρ.isOrientationOf.isOriented ρ.isQuasiTransitive).1

/-- **Ghouila–Houri's theorem (arbitrary vertex types)**: a simple graph on an arbitrary (possibly
infinite) vertex type admits a quasi-transitive orientation if and only if it is a comparability
graph, proved by reducing to finite induced subgraphs and applying Tychonoff compactness on
`G.edgeSet → Bool`. -/
theorem ghouilaHouri {V : Type*} {G : SimpleGraph V} :
    IsQuasiTransitivelyOrientable G ↔ G.IsComparabilityGraph := by
  refine ⟨fun ⟨ρ⟩ ↦ ?_, isQuasiTransitivelyOrientable_of_isComparabilityGraph⟩
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let orientOfFn : (G.edgeSet → Bool) → Digraph V := fun φ ↦
    ⟨fun u v ↦ ∃ h : G.Adj u v, φ ⟨s(u, v), h⟩ = decide (u < v)⟩
  have horient : ∀ φ, (orientOfFn φ).IsOrientationOf G := fun φ ↦ by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false,
        not_and, orientOfFn]
      rintro ⟨huv, h1⟩ ⟨hvu, h2⟩
      rw [(Subtype.ext Sym2.eq_swap : (⟨s(v, u), hvu⟩ : G.edgeSet) = ⟨s(u, v), huv⟩)] at h2
      rcases lt_or_gt_of_ne huv.ne with hlt | hgt
      · rw [decide_eq_true hlt] at h1; rw [decide_eq_false (lt_asymm hlt)] at h2
        exact Bool.false_ne_true (h2.symm.trans h1)
      · rw [decide_eq_false (lt_asymm hgt)] at h1; rw [decide_eq_true hgt] at h2
        exact Bool.false_ne_true (h1.symm.trans h2)
    · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
        orientOfFn]
      refine ⟨fun h ↦ h.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨h, _⟩ ↦ h.symm), fun huv ↦ ?_⟩
      have he : (⟨s(v, u), huv.symm⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ := Subtype.ext Sym2.eq_swap
      rcases lt_or_gt_of_ne huv.ne with hlt | hgt <;> cases hφ : φ ⟨s(u, v), huv⟩
      · exact Or.inr ⟨huv.symm, by rw [he, hφ, decide_eq_false (lt_asymm hlt)]⟩
      · exact Or.inl ⟨huv, by rw [hφ, decide_eq_true hlt]⟩
      · exact Or.inl ⟨huv, by rw [hφ, decide_eq_false (lt_asymm hgt)]⟩
      · exact Or.inr ⟨huv.symm, by rw [he, hφ, decide_eq_true hgt]⟩
  have hisClopen_adj : ∀ u v : V, IsClopen {φ : G.edgeSet → Bool | (orientOfFn φ).Adj u v} :=
    fun u v ↦ by
    by_cases huv : G.Adj u v
    · rw [show {φ : G.edgeSet → Bool | (orientOfFn φ).Adj u v} =
          (fun φ ↦ φ ⟨s(u, v), huv⟩) ⁻¹' {decide (u < v)} by
        ext φ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, orientOfFn]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩]
      exact ⟨(isClosed_discrete _).preimage (continuous_apply _),
        (isOpen_discrete _).preimage (continuous_apply _)⟩
    · rw [show {φ : G.edgeSet → Bool | (orientOfFn φ).Adj u v} = ∅ by
        ext φ; simp [orientOfFn, huv]]
      exact ⟨isClosed_empty, isOpen_empty⟩
  let F : (V × V × V) → Set (G.edgeSet → Bool) := fun ⟨x, y, z⟩ ↦
    {φ | (orientOfFn φ).Adj x y → (orientOfFn φ).Adj y z → (orientOfFn φ).Adj x z}
  have hF_closed : ∀ t : V × V × V, IsClosed (F t) := fun ⟨x, y, z⟩ ↦ by
    rw [show F (x, y, z) = {φ | (orientOfFn φ).Adj x y}ᶜ ∪
        {φ | (orientOfFn φ).Adj y z}ᶜ ∪ {φ | (orientOfFn φ).Adj x z} by
      dsimp only [F]; ext φ; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h1 : (orientOfFn φ).Adj x y <;> by_cases h2 : (orientOfFn φ).Adj y z <;>
        simp [h1, h2]]
    exact (((hisClopen_adj x y).2.isClosed_compl.union
      (hisClopen_adj y z).2.isClosed_compl).union (hisClopen_adj x z).1)
  have hfin : ∀ u : Finset (V × V × V), (Set.univ ∩ ⋂ t ∈ u, F t).Nonempty := fun u ↦ by
    let S : Finset V := u.biUnion fun ⟨x, y, z⟩ ↦ {x, y, z}
    obtain ⟨ρS⟩ := ghouilaHouri_finite.mp ⟨⟨ρ.toDigraph.induce (S : Set V),
      ρ.isOrientationOf.induce (S : Set V), ρ.isQuasiTransitive.induce (S : Set V)⟩⟩
    let fSym : V → V → Bool := fun a b ↦
      if h : a ∈ S ∧ b ∈ S then
        if a < b then decide (ρS.toDigraph.Adj ⟨a, h.1⟩ ⟨b, h.2⟩)
        else decide (ρS.toDigraph.Adj ⟨b, h.2⟩ ⟨a, h.1⟩)
      else true
    have hfSym : ∀ a b : V, fSym a b = fSym b a := fun a b ↦ by
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp only [fSym, ha, hb, and_self, ↓reduceDIte, and_false, false_and]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      exacts [by simp [hlt, lt_asymm hlt], rfl, by simp [hgt, lt_asymm hgt]]
    let φ : G.edgeSet → Bool := fun e ↦ Sym2.lift ⟨fSym, hfSym⟩ e.1
    have hmatch : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S),
        (orientOfFn φ).Adj a b ↔ ρS.toDigraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} ha hb ↦ by
      have hφ_eq : ∀ hab : G.Adj a b, φ ⟨s(a, b), hab⟩ =
          if a < b then decide (ρS.toDigraph.Adj ⟨a, ha⟩ ⟨b, hb⟩)
          else decide (ρS.toDigraph.Adj ⟨b, hb⟩ ⟨a, ha⟩) := fun _ ↦ by
        change fSym a b = _; simp [fSym, ha, hb]
      refine ⟨fun ⟨hab, h⟩ ↦ ?_, fun hab' ↦ ?_⟩
      · rw [hφ_eq hab] at h; rcases lt_or_gt_of_ne hab.ne with hlt | hgt
        · rw [decide_eq_true hlt] at h; simp only [hlt, ↓reduceIte] at h; exact of_decide_eq_true h
        · rw [decide_eq_false (lt_asymm hgt)] at h; simp only [lt_asymm hgt, ↓reduceIte] at h
          exact (ρS.isOrientationOf.adj_or_adj_of_adj
            (SimpleGraph.induce_adj.mpr hab)).resolve_right (of_decide_eq_false h)
      · have hab : G.Adj a b := ρS.adj_of_toDigraph_adj hab'
        refine ⟨hab, ?_⟩; rw [hφ_eq hab]; rcases lt_or_gt_of_ne hab.ne with hlt | hgt
        exacts [by simp [hlt, hab'], by simp [lt_asymm hgt, ρS.not_adj_symm hab']]
    refine ⟨φ, Set.mem_univ _, Set.mem_iInter₂.mpr fun ⟨x, y, z⟩ ht hxy hyz ↦ ?_⟩
    have hx : x ∈ S := Finset.mem_biUnion.mpr ⟨_, ht, by simp⟩
    have hy : y ∈ S := Finset.mem_biUnion.mpr ⟨_, ht, by simp⟩
    have hz : z ∈ S := Finset.mem_biUnion.mpr ⟨_, ht, by simp⟩
    exact (hmatch hx hz).mpr (ρS.trans ((hmatch hx hy).mp hxy) ((hmatch hy hz).mp hyz))
  obtain ⟨φ, -, hφ⟩ := isCompact_univ.inter_iInter_nonempty F hF_closed hfin
  exact SimpleGraph.isComparabilityGraph_iff.mpr
    ⟨orientOfFn φ, horient φ, fun x y z hxy hyz ↦ Set.mem_iInter.mp hφ (x, y, z) hxy hyz⟩

end GhouilaHouri

end Papers.arxiv_2105_08676
