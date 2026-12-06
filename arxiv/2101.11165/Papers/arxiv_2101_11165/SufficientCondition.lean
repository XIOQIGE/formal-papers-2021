module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner,
   "$\ell$-covering $k$-hypergraphs are quasi-eulerian", arXiv:2101.11165 (v1),
   https://arxiv.org/abs/2101.11165. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.LovaszParityFactor
public import PaperLib.Combinatorics.Hypergraph.Eulerian

import Mathlib.Tactic.Linarith

/-!
# Sufficient Condition for Quasi-Eulerian Uniform Multi-Hypergraphs

This module formalizes Section 4 of Mateja Šajna and Andrew Wagner,
*"$\ell$-covering $k$-hypergraphs are quasi-eulerian"* (`arXiv:2101.11165v1`). Given a finite
multi-hypergraph `H : MultiHypergraph V E` of order `n = #H.verts` and size `m = #H.edges`, we
construct the loop-augmented Levi incidence multigraph `augmentedLeviGraph H` (`G^*`) by appending
`r = 2 * (m + n) ^ 2` loops to every vertex node `Sum.inl v` of `H.leviGraph`, together with its
edge-vertex deletion `augmentedLeviDelete H X` (`G^* - X`), establish simple-graph isomorphism,
reachability, component-count, and isolated-vertex bridges to `H.deleteEdges X`, and prove the
Lovász `(g, f)`-factor relaxation criterion for `H` to be quasi-Eulerian.

## Main declarations

* `Papers.arxiv_2101_11165.loopCount`, `Papers.arxiv_2101_11165.AugEdge`,
  `Papers.arxiv_2101_11165.augmentedLeviGraph`: the loop multiplicity
  `2 * (#H.edges + #H.verts) ^ 2` and the loop-augmented Levi incidence multigraph `G^*` over
  `H.verts ⊕ H.edges`, with vertex-set, finiteness, loop-set, and vertex/edge valency formulas
  (`degree_augmentedLeviGraph_inl`, `degree_augmentedLeviGraph_inr`).
* `Papers.arxiv_2101_11165.augmentedLeviDelete`: edge-vertex deletion `G^* - X`, together with
  simple-graph isomorphisms (`toSimpleGraphAugmentedLeviGraphIso`,
  `toSimpleGraphAugmentedLeviDeleteInduceIso`, `toSimpleGraphAugmentedLeviDeleteIso`), reachability
  bridges (`augmentedLeviDelete_reachable_iff`, `augmentedLeviDelete_reachable_inl_iff`),
  isolated-vertex characterization
  (`vertexSet_connectedComponentOf_augmentedLeviDelete_inl_eq_singleton_iff`),
  and component-count identities (`componentCount_augmentedLeviDelete_eq`,
  `componentCount_augmentedLeviDelete_eq_of_isUniform`).
* `Papers.arxiv_2101_11165.relaxCap`,
  `Papers.arxiv_2101_11165.satisfiesLovaszGFCondition_augmentedLeviGraph`,
  `Papers.arxiv_2101_11165.hasFFactor_augmentedLeviGraph`,
  `Papers.arxiv_2101_11165.isQuasiEulerian_of_no_cutEdges_of_forall_two_mul_div_le`: the target
  even capacity `f` (`r` on `v`-vertices and `2` on `e`-vertices), verification of Lovász's barrier
  inequality `0 ≤ γ(S, T)` across all disjoint subsets `S, T`, existence of an `f`-factor of `G^*`,
  and loop-deletion extraction of a quasi-Eulerian Levi subgraph of `H`.

## Source correspondence

* `main.tex` (`arXiv:2101.11165v1`, Section 4 *"A sufficient condition"*,
  lines 218–303):
  * `main.tex:226-232` (`Theorem 4.1`): imported via
    `Graph.hasGFParityFactor_iff_lovasz` and `Graph.hasFFactor_of_tutte` from
    `PaperLib.Combinatorics.GraphFactor.LovaszParityFactor`.
  * `main.tex:237, 243`: `loopCount`, `AugEdge`, `augmentedLeviGraph`, `augmentedLeviDelete`, and
    `relaxCap`.
  * `main.tex:236-302` (`Proposition 4.2`):
    `isQuasiEulerian_of_no_cutEdges_of_forall_two_mul_div_le` (proved unconditionally with respect
    to connectivity in the `S = ∅, #T = 1` case by bounding `q(∅, {e}) ≤ 1` directly from
    `¬ H.IsCutEdge e`, and handling `k = 3` directly from cut-edge-freeness alongside the `4 ≤ k`
    floor-division margin estimate).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11165

open MultiHypergraph Graph
open scoped Finset Graph

universe u v

/-! ### Loop-Augmented Levi Incidence Multigraph `G^*` -/

section AugmentedLeviGraph

variable {V : Type u} {E : Type v}

/-- The number `r = 2 * (#H.edges + #H.verts) ^ 2` of loops appended to each vertex node of
`H.leviGraph` to form the augmented incidence multigraph `augmentedLeviGraph H`. -/
def loopCount (H : MultiHypergraph V E) : ℕ :=
  2 * (#H.edges + #H.verts) ^ 2

theorem loopCount_def (H : MultiHypergraph V E) :
    loopCount H = 2 * (#H.edges + #H.verts) ^ 2 := (rfl)

/-- `loopCount H` is always even. -/
theorem even_loopCount (H : MultiHypergraph V E) : Even (loopCount H) :=
  ⟨(#H.edges + #H.verts) ^ 2, by rw [loopCount_def, two_mul]⟩

/-- Edge-label type for `augmentedLeviGraph H`: `Sum.inl (v, e)` represents a non-loop incidence
edge between `Sum.inl v` and `Sum.inr e`, and `Sum.inr (v, j)` represents the `j`-th loop at
`Sum.inl v`. -/
abbrev AugEdge (H : MultiHypergraph V E) : Type (max u v) :=
  (H.verts × H.edges) ⊕ (H.verts × Fin (loopCount H))

/-- The loop-augmented Levi incidence multigraph `G^*` of `H`, obtained from `H.leviGraph` by
appending `loopCount H` loops at every vertex node `Sum.inl v` (`v : H.verts`). -/
def augmentedLeviGraph (H : MultiHypergraph V E) : Graph (H.verts ⊕ H.edges) (AugEdge H) where
  vertexSet := Set.univ
  edgeSet := {b | match b with
    | Sum.inl (v, e) => (v : V) ∈ H.inc (e : E)
    | Sum.inr _ => True}
  IsLink b x y := match b with
    | Sum.inl (v, e) =>
      (v : V) ∈ H.inc (e : E) ∧
        ((x = Sum.inl v ∧ y = Sum.inr e) ∨ (x = Sum.inr e ∧ y = Sum.inl v))
    | Sum.inr (v, _) => x = Sum.inl v ∧ y = Sum.inl v
  isLink_symm b _ := ⟨fun x y h ↦ by
    rcases b with ⟨v, e⟩ | ⟨v, j⟩
    · exact ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
    · exact ⟨h.2, h.1⟩⟩
  eq_or_eq_of_isLink_of_isLink b x₁ y₁ x₂ y₂ h₁ h₂ := by
    rcases b with ⟨v, e⟩ | ⟨v, j⟩
    · rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact .inl (h₁.1.trans h₂.1.symm)
  edge_mem_iff_exists_isLink b := by
    rcases b with ⟨v, e⟩ | ⟨v, j⟩
    · exact ⟨fun h ↦ ⟨Sum.inl v, Sum.inr e, h, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    · exact ⟨fun _ ↦ ⟨Sum.inl v, Sum.inl v, rfl, rfl⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem vertexSet_augmentedLeviGraph (H : MultiHypergraph V E) :
    V(augmentedLeviGraph H) = Set.univ := (rfl)

/-- Every vertex or hyperedge node belongs to `V(augmentedLeviGraph H)`. -/
theorem mem_vertexSet_augmentedLeviGraph (H : MultiHypergraph V E) (x : H.verts ⊕ H.edges) :
    x ∈ V(augmentedLeviGraph H) :=
  Set.mem_univ x

@[simp, grind =]
theorem mem_edgeSet_augmentedLeviGraph_inl (H : MultiHypergraph V E) (v : H.verts) (e : H.edges) :
    (Sum.inl (v, e) : AugEdge H) ∈ E(augmentedLeviGraph H) ↔ (v : V) ∈ H.inc (e : E) := Iff.rfl

@[simp]
theorem mem_edgeSet_augmentedLeviGraph_inr (H : MultiHypergraph V E) (v : H.verts)
    (j : Fin (loopCount H)) :
    (Sum.inr (v, j) : AugEdge H) ∈ E(augmentedLeviGraph H) := trivial

@[simp, grind =]
theorem augmentedLeviGraph_isLink_inl (H : MultiHypergraph V E) (v : H.verts) (e : H.edges)
    (x y : H.verts ⊕ H.edges) :
    (augmentedLeviGraph H).IsLink (Sum.inl (v, e)) x y ↔
      (v : V) ∈ H.inc (e : E) ∧
        ((x = Sum.inl v ∧ y = Sum.inr e) ∨ (x = Sum.inr e ∧ y = Sum.inl v)) := Iff.rfl

@[simp, grind =]
theorem augmentedLeviGraph_isLink_inr (H : MultiHypergraph V E) (v : H.verts)
    (j : Fin (loopCount H)) (x y : H.verts ⊕ H.edges) :
    (augmentedLeviGraph H).IsLink (Sum.inr (v, j)) x y ↔
      x = Sum.inl v ∧ y = Sum.inl v := Iff.rfl

/-- The vertex set of `augmentedLeviGraph H` is finite. -/
theorem finite_vertexSet_augmentedLeviGraph (H : MultiHypergraph V E) :
    Finite V(augmentedLeviGraph H) := inferInstance

/-- The edge set of `augmentedLeviGraph H` is finite. -/
theorem finite_edgeSet_augmentedLeviGraph (H : MultiHypergraph V E) :
    Finite E(augmentedLeviGraph H) := inferInstance

private lemma eq_of_augmentedLeviGraph_isLink_of_ne {H : MultiHypergraph V E}
    {b₁ b₂ : AugEdge H} {x y : H.verts ⊕ H.edges} (hne : x ≠ y)
    (h₁ : (augmentedLeviGraph H).IsLink b₁ x y) (h₂ : (augmentedLeviGraph H).IsLink b₂ x y) :
    b₁ = b₂ := by
  rcases b₁ with ⟨v₁, e₁⟩ | ⟨v₁, j₁⟩
  · rcases b₂ with ⟨v₂, e₂⟩ | ⟨v₂, j₂⟩
    · rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂.2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> cases h₃ <;> cases h₄ <;> rfl
    · exact False.elim (hne (h₂.1.trans h₂.2.symm))
  · exact False.elim (hne (h₁.1.trans h₁.2.symm))

private lemma augmentedLeviGraph_inc_inl_iff (H : MultiHypergraph V E) (v : H.verts)
    (b : AugEdge H) :
    (augmentedLeviGraph H).Inc b (Sum.inl v) ↔
      (∃ e : H.edges, b = Sum.inl (v, e) ∧ (v : V) ∈ H.inc (e : E)) ∨
        ∃ j : Fin (loopCount H), b = Sum.inr (v, j) := by
  rcases b with ⟨u, e⟩ | ⟨u, j⟩
  · constructor
    · rintro ⟨_, hinc, ⟨hu, _⟩ | ⟨hfalse, _⟩⟩
      · cases Sum.inl.inj hu
        exact .inl ⟨e, rfl, hinc⟩
      · cases hfalse
    · rintro (⟨e', heq, hinc⟩ | ⟨_, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact ⟨Sum.inr e, hinc, .inl ⟨rfl, rfl⟩⟩
      · cases heq
  · constructor
    · rintro ⟨_, hu, _⟩
      cases Sum.inl.inj hu
      exact .inr ⟨j, rfl⟩
    · rintro (⟨_, heq, _⟩ | ⟨j', heq⟩)
      · cases heq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        exact ⟨Sum.inl u, rfl, rfl⟩

private lemma augmentedLeviGraph_loop_inl_iff (H : MultiHypergraph V E) (v : H.verts)
    (b : AugEdge H) :
    b ∈ (augmentedLeviGraph H).loopSet (Sum.inl v) ↔
      ∃ j : Fin (loopCount H), b = Sum.inr (v, j) := by
  rw [mem_loopSet, ← isLink_self_iff]
  rcases b with ⟨u, e⟩ | ⟨u, j⟩
  · refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ by cases h⟩
    rcases h.2 with ⟨_, hfalse⟩ | ⟨hfalse, _⟩ <;> cases hfalse
  · refine ⟨fun h ↦ ?_, fun ⟨j', heq⟩ ↦ ?_⟩
    · cases Sum.inl.inj h.1
      exact ⟨j, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
      exact ⟨rfl, rfl⟩

private def augLoopInlEquiv (H : MultiHypergraph V E) (v : H.verts) :
    Fin (loopCount H) ≃ (augmentedLeviGraph H).loopSet (Sum.inl v) where
  toFun j := ⟨Sum.inr (v, j), (augmentedLeviGraph_loop_inl_iff H v _).mpr ⟨j, rfl⟩⟩
  invFun b := by
    rcases b with ⟨⟨u, e⟩ | ⟨u, j⟩, hb⟩
    · exact False.elim (by
        obtain ⟨_, heq⟩ := (augmentedLeviGraph_loop_inl_iff H v _).mp hb
        cases heq)
    · exact j
  left_inv _ := rfl
  right_inv := fun ⟨b, hb⟩ ↦ by
    rcases b with ⟨u, e⟩ | ⟨u, j⟩
    · obtain ⟨_, heq⟩ := (augmentedLeviGraph_loop_inl_iff H v _).mp hb
      cases heq
    · obtain ⟨j', heq⟩ := (augmentedLeviGraph_loop_inl_iff H v _).mp hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
      rfl

private def augIncInlEquiv (H : MultiHypergraph V E) (v : H.verts) :
    H.incEdges v.1 ⊕ Fin (loopCount H) ≃ (augmentedLeviGraph H).incidenceSet (Sum.inl v) where
  toFun
    | Sum.inl e =>
      have he := mem_incEdges_iff.mp e.2
      ⟨Sum.inl (v, ⟨e.1, he.1⟩),
        (augmentedLeviGraph_inc_inl_iff H v _).mpr (.inl ⟨⟨e.1, he.1⟩, rfl, he.2⟩)⟩
    | Sum.inr j =>
      ⟨Sum.inr (v, j), (augmentedLeviGraph_inc_inl_iff H v _).mpr (.inr ⟨j, rfl⟩)⟩
  invFun b := by
    rcases b with ⟨⟨u, e⟩ | ⟨u, j⟩, hb⟩
    · have hinc : (v : V) ∈ H.inc e.1 := by
        rcases (augmentedLeviGraph_inc_inl_iff H v _).mp hb with ⟨e', heq, hv⟩ | ⟨_, heq⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq); exact hv
        · cases heq
      exact Sum.inl ⟨e.1, mem_incEdges_iff.mpr ⟨e.2, hinc⟩⟩
    · exact Sum.inr j
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨b, hb⟩ ↦ by
    rcases b with ⟨u, e⟩ | ⟨u, j⟩
    · rcases (augmentedLeviGraph_inc_inl_iff H v _).mp hb with ⟨e', heq, _⟩ | ⟨_, heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq); rfl
      · cases heq
    · rcases (augmentedLeviGraph_inc_inl_iff H v _).mp hb with ⟨_, heq, _⟩ | ⟨j', heq⟩
      · cases heq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq); rfl

/-- At every vertex node `Sum.inl v`, the multigraph valency in `augmentedLeviGraph H` equals
`H.degree v.1 + 2 * loopCount H` (each of the `loopCount H` loops contributes `2` to valency). -/
theorem degree_augmentedLeviGraph_inl (H : MultiHypergraph V E) (v : H.verts) :
    (augmentedLeviGraph H).degree (Sum.inl v) = H.degree v.1 + 2 * loopCount H := by
  rw [(augmentedLeviGraph H).degree_eq_ncard_add_ncard_of_finite (Sum.inl v),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (augIncInlEquiv H v).symm, Nat.card_congr (augLoopInlEquiv H v).symm,
    Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_coe, ← H.degree_def v.1,
    Nat.card_fin]
  omega

/-- No edge node `Sum.inr e` has any loops in `augmentedLeviGraph H`. -/
@[simp]
theorem loopSet_augmentedLeviGraph_inr (H : MultiHypergraph V E) (e : H.edges) :
    (augmentedLeviGraph H).loopSet (Sum.inr e) = ∅ := by
  ext b
  rw [mem_loopSet, ← isLink_self_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rcases b with ⟨v, e'⟩ | ⟨v, j⟩
  · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩ <;> cases h
  · rintro ⟨h, _⟩; cases h

private lemma augmentedLeviGraph_inc_inr_iff (H : MultiHypergraph V E) (e : H.edges)
    (b : AugEdge H) :
    (augmentedLeviGraph H).Inc b (Sum.inr e) ↔
      ∃ v : H.verts, b = Sum.inl (v, e) ∧ (v : V) ∈ H.inc (e : E) := by
  rcases b with ⟨v, e'⟩ | ⟨v, j⟩
  · constructor
    · rintro ⟨_, hinc, ⟨hfalse, _⟩ | ⟨he', _⟩⟩
      · cases hfalse
      · cases Sum.inr.inj he'
        exact ⟨v, rfl, hinc⟩
    · rintro ⟨v', heq, hinc⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      exact ⟨Sum.inl v, hinc, .inr ⟨rfl, rfl⟩⟩
  · constructor
    · rintro ⟨_, h, _⟩; cases h
    · rintro ⟨_, h, _⟩; cases h

private def augIncInrEquiv (H : MultiHypergraph V E) (e : H.edges) :
    H.inc e.1 ≃ (augmentedLeviGraph H).incidenceSet (Sum.inr e) where
  toFun v :=
    let hv : H.verts := ⟨v.1, H.inc_subset_verts e.2 v.2⟩
    ⟨Sum.inl (hv, e), (augmentedLeviGraph_inc_inr_iff H e _).mpr ⟨hv, rfl, v.2⟩⟩
  invFun b := by
    rcases b with ⟨⟨v, e'⟩ | ⟨v, j⟩, hb⟩
    · have hv : (v : V) ∈ H.inc e.1 := by
        obtain ⟨v', heq, hinc⟩ := (augmentedLeviGraph_inc_inr_iff H e _).mp hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        exact hinc
      exact ⟨v.1, hv⟩
    · exact False.elim (by
        obtain ⟨_, heq, _⟩ := (augmentedLeviGraph_inc_inr_iff H e _).mp hb
        cases heq)
  left_inv _ := rfl
  right_inv := fun ⟨b, hb⟩ ↦ by
    rcases b with ⟨v, e'⟩ | ⟨v, j⟩
    · obtain ⟨v', heq, _⟩ := (augmentedLeviGraph_inc_inr_iff H e _).mp hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
      rfl
    · obtain ⟨_, heq, _⟩ := (augmentedLeviGraph_inc_inr_iff H e _).mp hb
      cases heq

/-- At every edge node `Sum.inr e`, the multigraph valency in `augmentedLeviGraph H` equals the
hyperedge cardinality `#(H.inc e.1)`. -/
theorem degree_augmentedLeviGraph_inr (H : MultiHypergraph V E) (e : H.edges) :
    (augmentedLeviGraph H).degree (Sum.inr e) = #(H.inc e.1) := by
  rw [(augmentedLeviGraph H).degree_eq_ncard_add_ncard_of_finite (Sum.inr e),
    loopSet_augmentedLeviGraph_inr, Set.ncard_empty, add_zero, ← Nat.card_coe_set_eq,
    Nat.card_congr (augIncInrEquiv H e).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Explicit simple-graph isomorphism between `(augmentedLeviGraph H).toSimpleGraph` and
`H.leviGraph` (forgetting loops at `v`-vertices). -/
def toSimpleGraphAugmentedLeviGraphIso (H : MultiHypergraph V E) :
    (augmentedLeviGraph H).toSimpleGraph ≃g H.leviGraph where
  toFun x := x.1
  invFun x := ⟨x, mem_vertexSet_augmentedLeviGraph H x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change H.leviGraph.Adj a.1 b.1 ↔ (augmentedLeviGraph H).toSimpleGraph.Adj a b
    rw [toSimpleGraph_adj]
    refine ⟨fun hadj ↦ ⟨fun h ↦ H.leviGraph.ne_of_adj hadj (congrArg Subtype.val h), ?_⟩,
      fun ⟨hne, c, hc⟩ ↦ ?_⟩
    · rcases a with ⟨u | e, _⟩ <;> rcases b with ⟨v | f, _⟩
      · exact False.elim hadj
      · exact ⟨Sum.inl (u, f), hadj, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (v, e), hadj, .inr ⟨rfl, rfl⟩⟩
      · exact False.elim hadj
    · rcases c with ⟨v, e⟩ | ⟨v, j⟩
      · rcases hc.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact (H.leviGraph_adj_inl_inr v e).mpr hc.1
        · rw [ha, hb]; exact (H.leviGraph_adj_inr_inl e v).mpr hc.1
      · exact False.elim (hne (Subtype.ext (hc.1.trans hc.2.symm)))

end AugmentedLeviGraph

/-! ### Edge-Vertex Deletion `G^* - X` and Connectivity / Component Bridges -/

section AugmentedLeviDelete

variable {V : Type u} {E : Type v}

/-- Edge-vertex deletion `G^* - X`: the multigraph obtained from `augmentedLeviGraph H` by deleting
the edge nodes `{Sum.inr e | (e : E) ∈ X}`. -/
def augmentedLeviDelete (H : MultiHypergraph V E) (X : Finset E) :
    Graph (H.verts ⊕ H.edges) (AugEdge H) :=
  (augmentedLeviGraph H).deleteVerts {w | ∃ e : H.edges, w = Sum.inr e ∧ (e : E) ∈ X}

theorem augmentedLeviDelete_def (H : MultiHypergraph V E) (X : Finset E) :
    augmentedLeviDelete H X =
      (augmentedLeviGraph H).deleteVerts {w | ∃ e : H.edges, w = Sum.inr e ∧ (e : E) ∈ X} :=
  (rfl)

/-- The retained vertex set of `augmentedLeviDelete H X` coincides with `H.leviKeepSet X`. -/
theorem vertexSet_augmentedLeviDelete (H : MultiHypergraph V E) (X : Finset E) :
    V(augmentedLeviDelete H X) = H.leviKeepSet X := by
  ext w
  simp [augmentedLeviDelete_def, vertexSet_deleteVerts, leviKeepSet_def]

@[simp]
theorem mem_vertexSet_augmentedLeviDelete_inl (H : MultiHypergraph V E) (X : Finset E)
    (v : H.verts) :
    Sum.inl v ∈ V(augmentedLeviDelete H X) := by
  rw [vertexSet_augmentedLeviDelete]
  exact H.mem_leviKeepSet_inl X v

@[simp, grind =]
theorem mem_vertexSet_augmentedLeviDelete_inr_iff (H : MultiHypergraph V E) (X : Finset E)
    (e : H.edges) :
    Sum.inr e ∈ V(augmentedLeviDelete H X) ↔ (e : E) ∉ X := by
  rw [vertexSet_augmentedLeviDelete, H.mem_leviKeepSet_inr_iff X e]

/-- Explicit simple-graph isomorphism between `(augmentedLeviDelete H X).toSimpleGraph` and the
induced subgraph `H.leviGraph.induce (H.leviKeepSet X)`. -/
def toSimpleGraphAugmentedLeviDeleteInduceIso (H : MultiHypergraph V E) (X : Finset E) :
    (augmentedLeviDelete H X).toSimpleGraph ≃g H.leviGraph.induce (H.leviKeepSet X) where
  toFun x := ⟨x.1, vertexSet_augmentedLeviDelete H X ▸ x.2⟩
  invFun x := ⟨x.1, (vertexSet_augmentedLeviDelete H X).symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change H.leviGraph.Adj a.1 b.1 ↔ (augmentedLeviDelete H X).toSimpleGraph.Adj a b
    rw [toSimpleGraph_adj]
    have ha_not : ¬ ∃ e : H.edges, a.1 = Sum.inr e ∧ (e : E) ∈ X :=
      fun ⟨e, ha, heX⟩ ↦ (mem_vertexSet_augmentedLeviDelete_inr_iff H X e).mp (ha ▸ a.2) heX
    have hb_not : ¬ ∃ e : H.edges, b.1 = Sum.inr e ∧ (e : E) ∈ X :=
      fun ⟨e, hb, heX⟩ ↦ (mem_vertexSet_augmentedLeviDelete_inr_iff H X e).mp (hb ▸ b.2) heX
    refine ⟨fun hadj ↦ ⟨fun h ↦ H.leviGraph.ne_of_adj hadj (congrArg Subtype.val h), ?_⟩,
      fun ⟨hne, c, hc⟩ ↦ ?_⟩
    · rcases a with ⟨u | e, _⟩ <;> rcases b with ⟨v | f, _⟩
      · exact False.elim hadj
      · exact ⟨Sum.inl (u, f), (deleteVerts_isLink _ _).mpr
          ⟨⟨hadj, .inl ⟨rfl, rfl⟩⟩, ha_not, hb_not⟩⟩
      · exact ⟨Sum.inl (v, e), (deleteVerts_isLink _ _).mpr
          ⟨⟨hadj, .inr ⟨rfl, rfl⟩⟩, ha_not, hb_not⟩⟩
      · exact False.elim hadj
    · have hcG := ((deleteVerts_isLink _ _).mp hc).1
      rcases c with ⟨v, e⟩ | ⟨v, j⟩
      · rcases hcG.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact (H.leviGraph_adj_inl_inr v e).mpr hcG.1
        · rw [ha, hb]; exact (H.leviGraph_adj_inr_inl e v).mpr hcG.1
      · exact False.elim (hne (Subtype.ext (hcG.1.trans hcG.2.symm)))

/-- Explicit simple-graph isomorphism between `(augmentedLeviDelete H X).toSimpleGraph` and
`(H.deleteEdges X).leviGraph`. -/
def toSimpleGraphAugmentedLeviDeleteIso (H : MultiHypergraph V E) (X : Finset E) :
    (augmentedLeviDelete H X).toSimpleGraph ≃g (H.deleteEdges X).leviGraph :=
  (toSimpleGraphAugmentedLeviDeleteInduceIso H X).trans (H.leviGraphInduceKeepSetIso X)

/-- Two retained vertices are reachable in `augmentedLeviDelete H X` if and only if they are
reachable in `H.leviGraph.induce (H.leviKeepSet X)`. -/
theorem augmentedLeviDelete_reachable_iff (H : MultiHypergraph V E) (X : Finset E)
    (x y : V(augmentedLeviDelete H X)) :
    (augmentedLeviDelete H X).Reachable x.1 y.1 ↔
      (H.leviGraph.induce (H.leviKeepSet X)).Reachable
        ⟨x.1, vertexSet_augmentedLeviDelete H X ▸ x.2⟩
        ⟨y.1, vertexSet_augmentedLeviDelete H X ▸ y.2⟩ := by
  rw [← toSimpleGraph_connectedComponentMk_eq_iff (z := x) (w := y),
    SimpleGraph.ConnectedComponent.eq]
  exact ((toSimpleGraphAugmentedLeviDeleteInduceIso H X).reachable_iff (u := x) (v := y)).symm

/-- Two vertex nodes `Sum.inl u` and `Sum.inl v` are reachable in `augmentedLeviDelete H X` if and
only if `u.1` and `v.1` satisfy `(H.deleteEdges X).VertReachable u.1 v.1`. -/
theorem augmentedLeviDelete_reachable_inl_iff (H : MultiHypergraph V E) (X : Finset E)
    (u v : H.verts) :
    (augmentedLeviDelete H X).Reachable (Sum.inl u) (Sum.inl v) ↔
      (H.deleteEdges X).VertReachable u.1 v.1 := by
  rw [augmentedLeviDelete_reachable_iff H X
    ⟨Sum.inl u, mem_vertexSet_augmentedLeviDelete_inl H X u⟩
    ⟨Sum.inl v, mem_vertexSet_augmentedLeviDelete_inl H X v⟩,
    ← H.vertReachable_deleteEdges_iff_leviGraph_induce_reachable X u v]

/-- A vertex node `Sum.inl v` forms a singleton connected component `{Sum.inl v}` in
`augmentedLeviDelete H X` if and only if `v.1` has degree `0` in `H.deleteEdges X` (i.e. `v.1` lies
in no hyperedge of `H.edges \ X`). -/
theorem vertexSet_connectedComponentOf_augmentedLeviDelete_inl_eq_singleton_iff
    (H : MultiHypergraph V E) (X : Finset E) (v : H.verts) :
    V(((augmentedLeviDelete H X).connectedComponentOf (Sum.inl v)
      (mem_vertexSet_augmentedLeviDelete_inl H X v)).1) = {Sum.inl v} ↔
      (H.deleteEdges X).degree v.1 = 0 := by
  have hv := mem_vertexSet_augmentedLeviDelete_inl H X v
  rw [MultiHypergraph.degree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hsing e he
    have he' := mem_incEdges_iff.mp he
    have heH := (mem_deleteEdges_edges_iff.mp he'.1).1
    have heX := (mem_deleteEdges_edges_iff.mp he'.1).2
    have hvinc : v.1 ∈ H.inc e := deleteEdges_inc_of_notMem heX ▸ he'.2
    have hlink : (augmentedLeviDelete H X).IsLink (Sum.inl (v, ⟨e, heH⟩))
        (Sum.inl v) (Sum.inr ⟨e, heH⟩) := by
      refine (deleteVerts_isLink _ _).mpr ⟨⟨hvinc, .inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨e', h, hX⟩; cases Sum.inr.inj h; exact heX hX
    have hmem : Sum.inr ⟨e, heH⟩ ∈
        V(((augmentedLeviDelete H X).connectedComponentOf (Sum.inl v) hv).1) :=
      (mem_vertexSet_connectedComponentOf_iff hv).mpr hlink.reachable
    rw [hsing, Set.mem_singleton_iff] at hmem
    cases hmem
  · intro hno
    ext w
    rw [mem_vertexSet_connectedComponentOf_iff hv, Set.mem_singleton_iff]
    refine ⟨fun hreach ↦ ?_, fun h ↦ h.symm ▸ Graph.Reachable.refl hv⟩
    have hw : w ∈ V(augmentedLeviDelete H X) := hreach.right_mem
    have hreach' := (augmentedLeviDelete_reachable_iff H X ⟨Sum.inl v, hv⟩ ⟨w, hw⟩).mp hreach
    obtain ⟨p⟩ := hreach'
    cases p with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      rcases y with ⟨u | e, hy⟩
      · exact False.elim hadj
      · have heX : (e : E) ∉ X := (H.mem_leviKeepSet_inr_iff X e).mp hy
        have he_mem : e.1 ∈ (H.deleteEdges X).incEdges v.1 :=
          mem_incEdges_iff.mpr ⟨mem_deleteEdges_edges_iff.mpr ⟨e.2, heX⟩,
            (deleteEdges_inc_of_notMem heX).symm ▸ hadj⟩
        exact False.elim (hno e.1 he_mem)

private noncomputable def leviGraphConnectedComponentEquiv (H' : MultiHypergraph V E)
    (hne : ∀ e ∈ H'.edges, (H'.inc e).Nonempty) :
    H'.components ≃ H'.leviGraph.ConnectedComponent := by
  let f : H'.components → H'.leviGraph.ConnectedComponent := fun C ↦
    let hC := H'.nonempty_of_mem_components C.2
    H'.leviGraph.connectedComponentMk
      (Sum.inl ⟨hC.choose, H'.subset_verts_of_mem_components C.2 hC.choose_spec⟩)
  refine Equiv.ofBijective f ⟨fun C₁ C₂ heq ↦ ?_, fun K ↦ ?_⟩
  · have hC₁ := H'.nonempty_of_mem_components C₁.2
    have hC₂ := H'.nonempty_of_mem_components C₂.2
    have hu₁V := H'.subset_verts_of_mem_components C₁.2 hC₁.choose_spec
    have hu₂V := H'.subset_verts_of_mem_components C₂.2 hC₂.choose_spec
    have hr : H'.VertReachable hC₁.choose hC₂.choose :=
      (H'.vertReachable_iff_leviGraph_reachable ⟨_, hu₁V⟩ ⟨_, hu₂V⟩).mpr
        (SimpleGraph.ConnectedComponent.exact heq)
    have hcomp₁ := H'.componentOf_eq_of_mem_components C₁.2 hC₁.choose_spec
    have hcomp₂ := H'.componentOf_eq_of_mem_components C₂.2 hC₂.choose_spec
    have hmid := (H'.componentOf_eq_componentOf_iff hu₁V).mpr hr
    exact Subtype.ext (hcomp₁.symm.trans (hmid.trans hcomp₂))
  · refine K.ind fun w ↦ ?_
    have hfrom_inl (u : H'.verts) :
        ∃ C : H'.components, f C = H'.leviGraph.connectedComponentMk (Sum.inl u) := by
      let C : H'.components := ⟨H'.componentOf u.1, H'.mem_components_iff.mpr ⟨u.1, u.2, rfl⟩⟩
      refine ⟨C, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      have hC := H'.nonempty_of_mem_components C.2
      have hu₀ : H'.VertReachable u.1 hC.choose := H'.mem_componentOf_iff.mp hC.choose_spec
      exact (H'.vertReachable_iff_leviGraph_reachable
        ⟨hC.choose, H'.subset_verts_of_mem_components C.2 hC.choose_spec⟩ u).mp hu₀.symm
    rcases w with u | e
    · exact hfrom_inl u
    · obtain ⟨v, hv⟩ := hne e.1 e.2
      let u : H'.verts := ⟨v, H'.inc_subset_verts e.2 hv⟩
      obtain ⟨C, hC⟩ := hfrom_inl u
      have hadj : H'.leviGraph.Adj (Sum.inl u) (Sum.inr e) :=
        (H'.leviGraph_adj_inl_inr u e).mpr hv
      exact ⟨C, hC.trans (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)⟩

/-- Whenever every remaining hyperedge `e ∈ H.edges \ X` is nonempty, every connected component of
`augmentedLeviDelete H X` (`G^* - X`) contains a `v`-vertex, and the number of connected components
of `augmentedLeviDelete H X` equals `(H.deleteEdges X).componentCount`. -/
theorem componentCount_augmentedLeviDelete_eq (H : MultiHypergraph V E) (X : Finset E)
    (hne : ∀ e ∈ H.edges, e ∉ X → (H.inc e).Nonempty) :
    (augmentedLeviDelete H X).componentCount = (H.deleteEdges X).componentCount := by
  have hne' : ∀ e ∈ (H.deleteEdges X).edges, ((H.deleteEdges X).inc e).Nonempty := by
    intro e he
    obtain ⟨heH, heX⟩ := mem_deleteEdges_edges_iff.mp he
    rw [deleteEdges_inc_of_notMem heX]
    exact hne e heH heX
  rw [Graph.componentCount_eq_natCard_toSimpleGraph,
    Nat.card_congr (toSimpleGraphAugmentedLeviDeleteIso H X).connectedComponentEquiv,
    Nat.card_congr (leviGraphConnectedComponentEquiv (H.deleteEdges X) hne').symm,
    Nat.card_eq_fintype_card, Fintype.card_coe, MultiHypergraph.componentCount_def]

/-- For any `k`-uniform multi-hypergraph `H` with `1 ≤ k`, the component count of
`augmentedLeviDelete H X` equals `(H.deleteEdges X).componentCount` for every `X : Finset E`. -/
theorem componentCount_augmentedLeviDelete_eq_of_isUniform {H : MultiHypergraph V E} {k : ℕ}
    (hk : 1 ≤ k) (hunif : H.IsUniform k) (X : Finset E) :
    (augmentedLeviDelete H X).componentCount = (H.deleteEdges X).componentCount :=
  componentCount_augmentedLeviDelete_eq H X fun e he _ ↦
    Finset.card_pos.mp (by have := hunif e he; omega)

end AugmentedLeviDelete

/-! ### Lovász Relaxation Criterion for Quasi-Eulerian Multi-Hypergraphs -/

section SufficientCondition

variable {V : Type u} {E : Type v}

/-- Target vertex capacity `f : V(augmentedLeviGraph H) → ℕ` in the Lovász relaxation proof:
`loopCount H` (`2 * (#H.edges + #H.verts) ^ 2`) on every vertex node `Sum.inl v`, and `2` on every
edge node `Sum.inr e`. -/
def relaxCap (H : MultiHypergraph V E) (x : V(augmentedLeviGraph H)) : ℕ :=
  match x.1 with
  | Sum.inl _ => loopCount H
  | Sum.inr _ => 2

@[simp, grind =]
theorem relaxCap_inl (H : MultiHypergraph V E) (v : H.verts)
    (hv : Sum.inl v ∈ V(augmentedLeviGraph H)) :
    relaxCap H ⟨Sum.inl v, hv⟩ = loopCount H := (rfl)

@[simp, grind =]
theorem relaxCap_inr (H : MultiHypergraph V E) (e : H.edges)
    (he : Sum.inr e ∈ V(augmentedLeviGraph H)) :
    relaxCap H ⟨Sum.inr e, he⟩ = 2 := (rfl)

/-- `relaxCap H x` is even at every vertex `x` of `augmentedLeviGraph H`. -/
theorem even_relaxCap (H : MultiHypergraph V E) (x : V(augmentedLeviGraph H)) :
    Even (relaxCap H x) := by
  rcases x with ⟨v | e, hx⟩
  · exact even_loopCount H
  · exact ⟨1, rfl⟩

private lemma betweenEdgeCount_augmentedLeviGraph_le (H : MultiHypergraph V E)
    {S T : Finset V(augmentedLeviGraph H)} (hST : Disjoint S T) :
    (augmentedLeviGraph H).betweenEdgeCount
      (Subtype.val '' (S : Set V(augmentedLeviGraph H)))
      (Subtype.val '' (T : Set V(augmentedLeviGraph H))) ≤ #H.verts * #H.edges := by
  let S' := Subtype.val '' (S : Set V(augmentedLeviGraph H))
  let T' := Subtype.val '' (T : Set V(augmentedLeviGraph H))
  have hST' : Disjoint S' T' :=
    (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST)
  have hsub : (augmentedLeviGraph H).betweenEdgeSet S' T' ⊆
      Set.range (fun p : H.verts × H.edges ↦ (Sum.inl p : AugEdge H)) := by
    intro b hb
    obtain ⟨x, hxS, y, hyT, hl⟩ := ((augmentedLeviGraph H).mem_betweenEdgeSet_iff S' T' b).mp hb
    rcases b with p | ⟨v, j⟩
    · exact ⟨p, rfl⟩
    · have hxy : x = y := hl.1.trans hl.2.symm
      exact False.elim (Set.disjoint_left.mp hST' hxS (hxy ▸ hyT))
  have hcard : (Set.range (fun p : H.verts × H.edges ↦ (Sum.inl p : AugEdge H))).ncard =
      #H.verts * #H.edges := by
    rw [← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofInjective _ Sum.inl_injective).symm,
      Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe]
  rw [betweenEdgeCount_def, ← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma lovaszOddCompCount_augmentedLeviGraph_le (H : MultiHypergraph V E)
    (S T : Finset V(augmentedLeviGraph H)) :
    (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T ≤ #H.verts + #H.edges := by
  let U := Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
    Subtype.val '' (T : Set V(augmentedLeviGraph H))
  have huniv : (Set.univ : Set (H.verts ⊕ H.edges)).ncard = #H.verts + #H.edges := by
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe]
  calc (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T
      ≤ ((augmentedLeviGraph H).deleteVerts U).componentCount :=
          lovaszOddCompCount_le_componentCount _ S T
    _ ≤ V((augmentedLeviGraph H).deleteVerts U).ncard := componentCount_le_ncard_vertexSet
    _ ≤ (Set.univ : Set (H.verts ⊕ H.edges)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = #H.verts + #H.edges := huniv

private lemma betweenEdgeCount_inr_eq_zero (H : MultiHypergraph V E)
    {S T : Finset V(augmentedLeviGraph H)}
    (hS : ∀ x ∈ S, ∃ e : H.edges, x.1 = Sum.inr e)
    (hT : ∀ y ∈ T, ∃ e : H.edges, y.1 = Sum.inr e) :
    (augmentedLeviGraph H).betweenEdgeCount
      (Subtype.val '' (S : Set V(augmentedLeviGraph H)))
      (Subtype.val '' (T : Set V(augmentedLeviGraph H))) = 0 := by
  have hempty : (augmentedLeviGraph H).betweenEdgeSet
      (Subtype.val '' (S : Set V(augmentedLeviGraph H)))
      (Subtype.val '' (T : Set V(augmentedLeviGraph H))) = ∅ := by
    ext b
    simp only [(augmentedLeviGraph H).mem_betweenEdgeSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hl⟩
    obtain ⟨e₁, hx₁⟩ := hS x (Finset.mem_coe.mp hx)
    obtain ⟨e₂, hy₂⟩ := hT y (Finset.mem_coe.mp hy)
    rw [hx₁, hy₂] at hl
    rcases b with ⟨v, e⟩ | ⟨v, j⟩
    · rcases hl.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    · cases hl.1
  rw [betweenEdgeCount_def, hempty, Set.ncard_empty]

private lemma lovaszOddCompCount_singleton_inr_le_one {H : MultiHypergraph V E}
    (hncut : ∀ e, ¬ H.IsCutEdge e) (e : H.edges) :
    (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) ∅
      {⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩} ≤ 1 := by
  let y₀ : V(augmentedLeviGraph H) :=
    ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩
  let U := Subtype.val '' ((∅ : Finset V(augmentedLeviGraph H)) : Set V(augmentedLeviGraph H)) ∪
    Subtype.val '' (({y₀} : Finset V(augmentedLeviGraph H)) : Set V(augmentedLeviGraph H))
  have hU_eq : U = {w | ∃ e' : H.edges, w = Sum.inr e' ∧ (e' : E) ∈ ({e.1} : Finset E)} := by
    ext w
    simp only [U, y₀, Finset.coe_empty, Set.image_empty, Set.empty_union, Finset.coe_singleton,
      Set.image_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hw ↦ ⟨e, hw, rfl⟩, fun ⟨e', hw, he'⟩ ↦ hw.trans (congrArg Sum.inr (Subtype.ext he'))⟩
  have hsub : ((augmentedLeviGraph H).lovaszOddCompSet (relaxCap H) ∅ {y₀}).Subsingleton := by
    intro C₁ hC₁ C₂ hC₂
    have hex_inc (C : ((augmentedLeviGraph H).deleteVerts U).ConnectedComponent)
        (hC : C ∈ (augmentedLeviGraph H).lovaszOddCompSet (relaxCap H) ∅ {y₀}) :
        ∃ u : H.verts, Sum.inl u ∈ V(C.1) ∧ u.1 ∈ H.inc e.1 := by
      have hodd := (mem_lovaszOddCompSet_iff_of_even (fun v _ _ ↦ even_relaxCap H v) C).mp hC
      obtain ⟨m, hm⟩ := hodd
      rw [betweenEdgeCount_def] at hm
      have hpos : 0 < ((augmentedLeviGraph H).betweenEdgeSet V(C.1)
          (Subtype.val '' (({y₀} : Finset V(augmentedLeviGraph H)) :
            Set V(augmentedLeviGraph H)))).ncard := by
        omega
      obtain ⟨b, hb⟩ := (Set.ncard_pos ((augmentedLeviGraph H).finite_betweenEdgeSet _ _)).mp hpos
      obtain ⟨x, hxC, y, hy, hl⟩ := ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb
      have hy_eq : y = Sum.inr e := by simpa [y₀] using hy
      rw [hy_eq] at hl
      rcases b with ⟨u, e'⟩ | ⟨u, j⟩
      · rcases hl.2 with ⟨rfl, he'⟩ | ⟨_, hfalse⟩
        · cases Sum.inr.inj he'
          exact ⟨u, hxC, hl.1⟩
        · cases hfalse
      · cases hl.2
    obtain ⟨u₁, hu₁C, hu₁⟩ := hex_inc C₁ hC₁
    obtain ⟨u₂, hu₂C, hu₂⟩ := hex_inc C₂ hC₂
    have hvr : (H.deleteEdges {e.1}).VertReachable u₁.1 u₂.1 :=
      H.vertReachable_deleteEdges_singleton_of_not_isCutEdge e.2 (hncut e.1) hu₁ hu₂
    have hreach : ((augmentedLeviGraph H).deleteVerts U).Reachable (Sum.inl u₁) (Sum.inl u₂) := by
      rw [hU_eq, ← augmentedLeviDelete_def]
      exact (augmentedLeviDelete_reachable_inl_iff H {e.1} u₁ u₂).mpr hvr
    have h₁ := C₁.eq_connectedComponentOf hu₁C
    have h₂ := C₂.eq_connectedComponentOf hu₂C
    rw [h₁, h₂]
    exact (((augmentedLeviGraph H).deleteVerts U).connectedComponentOf_eq_connectedComponentOf_iff
      (C₁.property.le.vertexSet_mono hu₁C) (C₂.property.le.vertexSet_mono hu₂C)).mpr hreach
  have hfin : Finite ((augmentedLeviGraph H).lovaszOddCompSet (relaxCap H) ∅ {y₀}) :=
    Set.toFinite _
  rw [lovaszOddCompCount_def, Set.ncard_le_one_iff_subsingleton]
  exact hsub

private lemma two_le_betweenEdgeCount_add_of_mem_lovaszOddCompSet {H : MultiHypergraph V E}
    {k : ℕ} (hk : 2 ≤ k) (hunif : H.IsUniform k) (hncut : ∀ e, ¬ H.IsCutEdge e)
    {S T : Finset V(augmentedLeviGraph H)}
    (hS : ∀ x ∈ S, ∃ e : H.edges, x.1 = Sum.inr e)
    (hT : ∀ y ∈ T, ∃ e : H.edges, y.1 = Sum.inr e)
    {C : ((augmentedLeviGraph H).deleteVerts
      (Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
        Subtype.val '' (T : Set V(augmentedLeviGraph H)))).ConnectedComponent}
    (hC : C ∈ (augmentedLeviGraph H).lovaszOddCompSet (relaxCap H) S T) :
    2 ≤ (augmentedLeviGraph H).betweenEdgeCount V(C.1)
        (Subtype.val '' (S : Set V(augmentedLeviGraph H))) +
      (augmentedLeviGraph H).betweenEdgeCount V(C.1)
        (Subtype.val '' (T : Set V(augmentedLeviGraph H))) := by
  let S' := Subtype.val '' (S : Set V(augmentedLeviGraph H))
  let T' := Subtype.val '' (T : Set V(augmentedLeviGraph H))
  let U := S' ∪ T'
  have hodd := (mem_lovaszOddCompSet_iff_of_even (fun v _ _ ↦ even_relaxCap H v) C).mp hC
  have hT_pos : 1 ≤ (augmentedLeviGraph H).betweenEdgeCount V(C.1) T' := by
    obtain ⟨m, hm⟩ := hodd
    change (augmentedLeviGraph H).betweenEdgeCount V(C.1) T' = 2 * m + 1 at hm
    omega
  by_contra hlt
  change ¬ 2 ≤ (augmentedLeviGraph H).betweenEdgeCount V(C.1) S' +
    (augmentedLeviGraph H).betweenEdgeCount V(C.1) T' at hlt
  have hS0 : ((augmentedLeviGraph H).betweenEdgeSet V(C.1) S').ncard = 0 := by
    rw [← betweenEdgeCount_def]; omega
  have hT1 : ((augmentedLeviGraph H).betweenEdgeSet V(C.1) T').ncard = 1 := by
    rw [← betweenEdgeCount_def]; omega
  have hS_emp : (augmentedLeviGraph H).betweenEdgeSet V(C.1) S' = ∅ :=
    (Set.ncard_eq_zero (hs := (augmentedLeviGraph H).finite_betweenEdgeSet _ _)).mp hS0
  obtain ⟨b₀, hb₀_eq⟩ := Set.ncard_eq_one.mp hT1
  have hb₀_mem : b₀ ∈ (augmentedLeviGraph H).betweenEdgeSet V(C.1) T' :=
    hb₀_eq ▸ Set.mem_singleton b₀
  obtain ⟨x₀, hx₀C, _, ⟨y₀, hy₀T, rfl⟩, hl₀⟩ :=
    ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b₀).mp hb₀_mem
  obtain ⟨e₀, hy₀_eq⟩ := hT y₀ (Finset.mem_coe.mp hy₀T)
  rw [hy₀_eq] at hl₀
  obtain ⟨v₀, rfl, rfl, hv₀_inc⟩ :
      ∃ v₀ : H.verts, b₀ = Sum.inl (v₀, e₀) ∧ x₀ = Sum.inl v₀ ∧ v₀.1 ∈ H.inc e₀.1 := by
    rcases b₀ with ⟨v₀, e'⟩ | ⟨v₀, j⟩
    · rcases hl₀.2 with ⟨rfl, he'⟩ | ⟨_, hfalse⟩
      · cases Sum.inr.inj he'
        exact ⟨v₀, rfl, rfl, hl₀.1⟩
      · cases hfalse
    · cases hl₀.2
  have hcard_e₀ : 1 < #(H.inc e₀.1) := by have := hunif e₀.1 e₀.2; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_e₀
  obtain ⟨w₀, hw₀_inc, hw₀_ne⟩ : ∃ w₀ ∈ H.inc e₀.1, w₀ ≠ v₀.1 := by
    by_cases hav : a = v₀.1
    · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
    · exact ⟨a, ha, hav⟩
  let w : H.verts := ⟨w₀, H.inc_subset_verts e₀.2 hw₀_inc⟩
  have hw_notC : Sum.inl w ∉ V(C.1) := fun hwC ↦ by
    have hbw : (Sum.inl (w, e₀) : AugEdge H) ∈ (augmentedLeviGraph H).betweenEdgeSet V(C.1) T' :=
      ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ _).mpr
        ⟨Sum.inl w, hwC, y₀.1, ⟨y₀, hy₀T, rfl⟩, hy₀_eq ▸ ⟨hw₀_inc, .inl ⟨rfl, rfl⟩⟩⟩
    rw [hb₀_eq, Set.mem_singleton_iff] at hbw
    exact hw₀_ne (congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj hbw)).1)
  have hvr : (H.deleteEdges {e₀.1}).VertReachable v₀.1 w.1 :=
    H.vertReachable_deleteEdges_singleton_of_not_isCutEdge e₀.2 (hncut e₀.1) hv₀_inc hw₀_inc
  obtain ⟨_, _, hrel⟩ := ((H.deleteEdges {e₀.1}).vertReachable_def v₀.1 w.1).mp hvr
  have hstay : ∀ {z : V} (hz : z ∈ H.verts),
      Relation.ReflTransGen (H.deleteEdges {e₀.1}).Adj v₀.1 z → Sum.inl ⟨z, hz⟩ ∈ V(C.1) := by
    intro z hz hrz
    induction hrz with
    | refl => exact hx₀C
    | @tail z₁ z₂ _ hadj ih =>
      obtain ⟨e', he', hz₁, hz₂⟩ := ((H.deleteEdges {e₀.1}).adj_def z₁ z₂).mp hadj
      obtain ⟨he'H, he'ne⟩ := mem_deleteEdges_edges_iff.mp he'
      rw [deleteEdges_inc_of_notMem he'ne] at hz₁ hz₂
      let u₁ : H.verts := ⟨z₁, H.inc_subset_verts he'H hz₁⟩
      let u₂ : H.verts := ⟨z₂, hz⟩
      let e₁ : H.edges := ⟨e', he'H⟩
      have hu₁C : Sum.inl u₁ ∈ V(C.1) := ih u₁.2
      have hu₁U : Sum.inl u₁ ∉ U := by
        rintro (⟨s, hs, h⟩ | ⟨t, ht, h⟩)
        · obtain ⟨_, hs'⟩ := hS s (Finset.mem_coe.mp hs); rw [hs'] at h; cases h
        · obtain ⟨_, ht'⟩ := hT t (Finset.mem_coe.mp ht); rw [ht'] at h; cases h
      have hu₂U : Sum.inl u₂ ∉ U := by
        rintro (⟨s, hs, h⟩ | ⟨t, ht, h⟩)
        · obtain ⟨_, hs'⟩ := hS s (Finset.mem_coe.mp hs); rw [hs'] at h; cases h
        · obtain ⟨_, ht'⟩ := hT t (Finset.mem_coe.mp ht); rw [ht'] at h; cases h
      by_cases he₁U : Sum.inr e₁ ∈ U
      · rcases he₁U with he₁S | he₁T
        · have hmemS : (Sum.inl (u₁, e₁) : AugEdge H) ∈
              (augmentedLeviGraph H).betweenEdgeSet V(C.1) S' :=
            ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ _).mpr
              ⟨Sum.inl u₁, hu₁C, Sum.inr e₁, he₁S, hz₁, .inl ⟨rfl, rfl⟩⟩
          rw [hS_emp] at hmemS
          exact False.elim hmemS
        · have hmemT : (Sum.inl (u₁, e₁) : AugEdge H) ∈
              (augmentedLeviGraph H).betweenEdgeSet V(C.1) T' :=
            ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ _).mpr
              ⟨Sum.inl u₁, hu₁C, Sum.inr e₁, he₁T, hz₁, .inl ⟨rfl, rfl⟩⟩
          rw [hb₀_eq, Set.mem_singleton_iff] at hmemT
          have he_eq : e' = e₀.1 := congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj hmemT)).2
          exact False.elim (he'ne (Finset.mem_singleton.mpr he_eq))
      · have hl₁ : ((augmentedLeviGraph H).deleteVerts U).IsLink
            (Sum.inl (u₁, e₁)) (Sum.inl u₁) (Sum.inr e₁) :=
          (deleteVerts_isLink _ U).mpr ⟨⟨hz₁, .inl ⟨rfl, rfl⟩⟩, hu₁U, he₁U⟩
        have hl₂ : ((augmentedLeviGraph H).deleteVerts U).IsLink
            (Sum.inl (u₂, e₁)) (Sum.inr e₁) (Sum.inl u₂) :=
          (deleteVerts_isLink _ U).mpr ⟨⟨hz₂, .inr ⟨rfl, rfl⟩⟩, he₁U, hu₂U⟩
        have he₁C : Sum.inr e₁ ∈ V(C.1) :=
          (C.property.isClosedSubgraph.mem_iff_of_isLink hl₁).mp hu₁C
        exact (C.property.isClosedSubgraph.mem_iff_of_isLink hl₂).mp he₁C
  exact hw_notC (hstay w.2 hrel)

private lemma ncard_biUnion_finset_aux {ι : Type*} {γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hd : (s : Set ι).PairwiseDisjoint f) (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hfx := hf x (Finset.mem_insert_self x s)
    have hfs := s.finite_toSet.biUnion fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hdx : Disjoint (f x) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hd (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ hx (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hx, Set.ncard_union_eq hdx hfx hfs,
      ih (hd.subset (by simp)) (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_comp_betweenEdgeCount_le_sum_degree (H : MultiHypergraph V E)
    {S T A : Finset V(augmentedLeviGraph H)}
    (hAU : Subtype.val '' (A : Set V(augmentedLeviGraph H)) ⊆
      Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
        Subtype.val '' (T : Set V(augmentedLeviGraph H)))
    (𝒞 : Finset ((augmentedLeviGraph H).deleteVerts
      (Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
        Subtype.val '' (T : Set V(augmentedLeviGraph H)))).ConnectedComponent) :
    ∑ C ∈ 𝒞, (augmentedLeviGraph H).betweenEdgeCount V(C.1)
        (Subtype.val '' (A : Set V(augmentedLeviGraph H))) ≤
      ∑ a ∈ A, (augmentedLeviGraph H).degree a.1 := by
  let U := Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
    Subtype.val '' (T : Set V(augmentedLeviGraph H))
  let A' := Subtype.val '' (A : Set V(augmentedLeviGraph H))
  have hVC_sub (C : ((augmentedLeviGraph H).deleteVerts U).ConnectedComponent) :
      V(C.1) ⊆ V(augmentedLeviGraph H) \ U := by
    have hle := C.property.le.vertexSet_mono
    rwa [vertexSet_deleteVerts] at hle
  have hdisjWA : Disjoint (V(augmentedLeviGraph H) \ U) A' :=
    Set.disjoint_left.mpr fun _ hx hxA ↦ hx.2 (hAU hxA)
  have hdisjC : (𝒞 : Set ((augmentedLeviGraph H).deleteVerts U).ConnectedComponent).PairwiseDisjoint
      fun C ↦ (augmentedLeviGraph H).betweenEdgeSet V(C.1) A' :=
    fun C₁ _ C₂ _ hne ↦ Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
      obtain ⟨x₁, hx₁, _, _, hl₁⟩ := ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb₁
      obtain ⟨x₂, hx₂, y₂, hy₂, hl₂⟩ := ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb₂
      rcases (augmentedLeviGraph H).eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
      · exact hne (ConnectedComponent.eq_of_mem_of_mem hx₁ (h ▸ hx₂))
      · exact Set.disjoint_left.mp hdisjWA (hVC_sub C₁ hx₁) (h ▸ hy₂)
  have hsub₁ : (⋃ C ∈ 𝒞, (augmentedLeviGraph H).betweenEdgeSet V(C.1) A') ⊆
      (augmentedLeviGraph H).betweenEdgeSet (V(augmentedLeviGraph H) \ U) A' := by
    intro b hb
    obtain ⟨C, -, hbC⟩ := Set.mem_iUnion₂.mp hb
    exact betweenEdgeSet_mono le_rfl (hVC_sub C) Set.Subset.rfl hbC
  have hle₁ : ∑ C ∈ 𝒞, (augmentedLeviGraph H).betweenEdgeCount V(C.1) A' ≤
      (augmentedLeviGraph H).betweenEdgeCount (V(augmentedLeviGraph H) \ U) A' := by
    have h := Set.ncard_le_ncard hsub₁ ((augmentedLeviGraph H).finite_betweenEdgeSet _ _)
    have hbi := ncard_biUnion_finset_aux 𝒞
      (fun C ↦ (augmentedLeviGraph H).betweenEdgeSet V(C.1) A') hdisjC
      (fun _ _ ↦ (augmentedLeviGraph H).finite_betweenEdgeSet _ _)
    rw [hbi, ← betweenEdgeCount_def] at h
    rwa [Finset.sum_congr rfl fun C _ ↦ ((augmentedLeviGraph H).betweenEdgeCount_def _ _).symm] at h
  have hunionA : (augmentedLeviGraph H).betweenEdgeSet A' (V(augmentedLeviGraph H) \ U) =
      ⋃ a ∈ A, (augmentedLeviGraph H).betweenEdgeSet {a.1} (V(augmentedLeviGraph H) \ U) := by
    ext b
    simp only [(augmentedLeviGraph H).mem_betweenEdgeSet_iff, A', Set.mem_image, Finset.mem_coe,
      exists_exists_and_eq_and, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff, exists_eq_left]
  calc ∑ C ∈ 𝒞, (augmentedLeviGraph H).betweenEdgeCount V(C.1) A'
      ≤ (augmentedLeviGraph H).betweenEdgeCount (V(augmentedLeviGraph H) \ U) A' := hle₁
    _ = (augmentedLeviGraph H).betweenEdgeCount A' (V(augmentedLeviGraph H) \ U) :=
          (augmentedLeviGraph H).betweenEdgeCount_symm _ _
    _ = ∑ a ∈ A, ((augmentedLeviGraph H).betweenEdgeSet {a.1}
          (V(augmentedLeviGraph H) \ U)).ncard := by
          rw [betweenEdgeCount_def, hunionA]
          exact ncard_biUnion_finset_aux A
            (fun a ↦ (augmentedLeviGraph H).betweenEdgeSet {a.1} (V(augmentedLeviGraph H) \ U))
            (fun a₁ ha₁ a₂ _ hne ↦ Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
              obtain ⟨_, rfl, _, _, hl₁⟩ :=
                ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb₁
              obtain ⟨_, rfl, y₂, hy₂, hl₂⟩ :=
                ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb₂
              rcases (augmentedLeviGraph H).eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
              · exact hne (Subtype.ext h)
              · exact Set.disjoint_left.mp hdisjWA hy₂ (h ▸ ⟨a₁, ha₁, rfl⟩))
            (fun _ _ ↦ (augmentedLeviGraph H).finite_betweenEdgeSet _ _)
    _ ≤ ∑ a ∈ A, (augmentedLeviGraph H).degree a.1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hsub_a : (augmentedLeviGraph H).betweenEdgeSet {a.1}
              (V(augmentedLeviGraph H) \ U) ⊆ (augmentedLeviGraph H).incidenceSet a.1 := by
            intro b hb
            obtain ⟨_, rfl, y, _, hl⟩ := ((augmentedLeviGraph H).mem_betweenEdgeSet_iff _ _ b).mp hb
            exact ⟨y, hl⟩
          have hle_a := Set.ncard_le_ncard hsub_a ((augmentedLeviGraph H).finite_incidenceSet a.1)
          rw [(augmentedLeviGraph H).degree_eq_ncard_add_ncard_of_finite a.1]
          omega

/-- For any `k`-uniform multi-hypergraph `H` (`3 ≤ k`) without cut edges satisfying
`2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X` for every `X ⊆ H.edges` with
`2 ≤ #X`, `augmentedLeviGraph H` satisfies Lovász's `(f, f)`-factor barrier condition for
`f = relaxCap H`. -/
theorem satisfiesLovaszGFCondition_augmentedLeviGraph
    {H : MultiHypergraph V E} {k : ℕ}
    (hk : 3 ≤ k) (hunif : H.IsUniform k)
    (hncut : ∀ e, ¬ H.IsCutEdge e)
    (hX : ∀ X : Finset E, X ⊆ H.edges → 2 ≤ #X →
      2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X) :
    (augmentedLeviGraph H).SatisfiesLovaszGFCondition (relaxCap H) (relaxCap H) := by
  classical
  rw [satisfiesLovaszGFCondition_iff]
  intro S T hST
  have hdeg_ge (x : V(augmentedLeviGraph H)) :
      0 ≤ ((augmentedLeviGraph H).degree x.1 : ℤ) - (relaxCap H x : ℤ) := by
    rcases x with ⟨v | e, hx⟩
    · rw [degree_augmentedLeviGraph_inl H v, relaxCap_inl]
      omega
    · rw [degree_augmentedLeviGraph_inr H e, hunif e.1 e.2, relaxCap_inr]
      omega
  by_cases hV : ∃ v : H.verts,
      (⟨Sum.inl v, mem_vertexSet_augmentedLeviGraph H (Sum.inl v)⟩ :
        V(augmentedLeviGraph H)) ∈ S ∨
      (⟨Sum.inl v, mem_vertexSet_augmentedLeviGraph H (Sum.inl v)⟩ :
        V(augmentedLeviGraph H)) ∈ T
  · -- Case 1: `(S ∪ T) ∩ V ≠ ∅`
    have hsum_ge : (loopCount H : ℤ) ≤
        (∑ x ∈ S, (relaxCap H x : ℤ)) +
          ∑ y ∈ T, (((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ)) := by
      obtain ⟨v, hvS | hvT⟩ := hV
      · have hS_ge : (loopCount H : ℤ) ≤ ∑ x ∈ S, (relaxCap H x : ℤ) := by
          have h := Finset.single_le_sum
            (f := fun x : V(augmentedLeviGraph H) ↦ (relaxCap H x : ℤ))
            (fun _ _ ↦ Nat.cast_nonneg _) hvS
          simpa using h
        have hT_ge : 0 ≤ ∑ y ∈ T, (((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ)) :=
          Finset.sum_nonneg fun y _ ↦ hdeg_ge y
        linarith
      · have hS_ge : 0 ≤ ∑ x ∈ S, (relaxCap H x : ℤ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hT_ge : (loopCount H : ℤ) ≤
            ∑ y ∈ T, (((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ)) := by
          have h := Finset.single_le_sum
            (f := fun y : V(augmentedLeviGraph H) ↦
              ((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ))
            (fun y _ ↦ hdeg_ge y) hvT
          rw [degree_augmentedLeviGraph_inl H v, relaxCap_inl] at h
          omega
        linarith
    have hε := betweenEdgeCount_augmentedLeviGraph_le H hST
    have hq := lovaszOddCompCount_augmentedLeviGraph_le H S T
    have hquad : #H.verts * #H.edges + (#H.verts + #H.edges) ≤ (#H.edges + #H.verts) ^ 2 := by
      have hn : #H.verts ≤ #H.verts ^ 2 := Nat.le_self_pow (by decide) _
      have hm : #H.edges ≤ #H.edges ^ 2 := Nat.le_self_pow (by decide) _
      nlinarith
    have hεq : ((augmentedLeviGraph H).betweenEdgeCount
          (Subtype.val '' (S : Set V(augmentedLeviGraph H)))
          (Subtype.val '' (T : Set V(augmentedLeviGraph H))) : ℤ) +
        ((augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T : ℤ) ≤
        ((#H.edges + #H.verts) ^ 2 : ℤ) := by
      exact_mod_cast (Nat.add_le_add hε hq).trans hquad
    rw [lovaszMargin_def]
    have hr : (loopCount H : ℤ) = 2 * ((#H.edges + #H.verts) ^ 2 : ℤ) := by
      rw [loopCount_def]; push_cast; rfl
    linarith
  · -- Case 2: `(S ∪ T)` contains only `e`-vertices
    have hS_inr : ∀ x ∈ S, ∃ e : H.edges, x.1 = Sum.inr e := by
      intro x hx
      rcases x with ⟨v | e, hx'⟩
      · exact False.elim (hV ⟨v, .inl hx⟩)
      · exact ⟨e, rfl⟩
    have hT_inr : ∀ y ∈ T, ∃ e : H.edges, y.1 = Sum.inr e := by
      intro y hy
      rcases y with ⟨v | e, hy'⟩
      · exact False.elim (hV ⟨v, .inr hy⟩)
      · exact ⟨e, rfl⟩
    have hε0 := betweenEdgeCount_inr_eq_zero H hS_inr hT_inr
    have hsumS : ∑ x ∈ S, (relaxCap H x : ℤ) = 2 * (#S : ℤ) := by
      have hterm : ∀ x ∈ S, (relaxCap H x : ℤ) = 2 := by
        intro x hx
        obtain ⟨e, he⟩ := hS_inr x hx
        have hx_eq : x = ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩ :=
          Subtype.ext he
        rw [hx_eq, relaxCap_inr]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsumT : ∑ y ∈ T, (((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ)) =
        (#T : ℤ) * ((k : ℤ) - 2) := by
      have hterm : ∀ y ∈ T,
          (((augmentedLeviGraph H).degree y.1 : ℤ) - (relaxCap H y : ℤ)) = (k : ℤ) - 2 := by
        intro y hy
        obtain ⟨e, he⟩ := hT_inr y hy
        have hy_eq : y = ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩ :=
          Subtype.ext he
        rw [hy_eq, degree_augmentedLeviGraph_inr H e, hunif e.1 e.2, relaxCap_inr]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hT_emp : T = ∅
    · subst hT_emp
      have hq0 : (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S ∅ = 0 :=
        lovaszOddCompCount_empty_right_of_even fun v _ ↦ even_relaxCap H v
      rw [lovaszMargin_def, hsumS, hε0, hq0]
      simp
    · by_cases hcard2 : #(S ∪ T) < 2
      · have hT_pos : 0 < #T := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT_emp)
        have hunion_card : #(S ∪ T) = #S + #T := Finset.card_union_of_disjoint hST
        have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hT_one : #T = 1 := by omega
        subst hS_emp
        obtain ⟨y₀, rfl⟩ := Finset.card_eq_one.mp hT_one
        obtain ⟨e, hy₀_eq⟩ := hT_inr y₀ (Finset.mem_singleton_self y₀)
        have hy₀ : y₀ = ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩ :=
          Subtype.ext hy₀_eq
        subst hy₀
        have hq1 := lovaszOddCompCount_singleton_inr_le_one hncut e
        rw [lovaszMargin_def, hsumS, hsumT, hε0]
        simp only [Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
        omega
      · push Not at hcard2
        by_cases hk4 : 4 ≤ k
        · let inrVert : H.edges ↪ V(augmentedLeviGraph H) :=
            ⟨fun e ↦ ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩,
              fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩
          let X₀ : Finset H.edges := Finset.univ.filter fun e ↦ inrVert e ∈ S ∪ T
          let X : Finset E := X₀.map ⟨Subtype.val, Subtype.val_injective⟩
          have hX₀_map : X₀.map inrVert = S ∪ T := by
            ext x
            simp only [X₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨e, he, hxe⟩ ↦ hxe ▸ he, fun hx ↦ ?_⟩
            rcases Finset.mem_union.mp hx with hxS | hxT
            · obtain ⟨e, he⟩ := hS_inr x hxS
              have hxe : inrVert e = x := Subtype.ext he.symm
              exact ⟨e, hxe ▸ hx, hxe⟩
            · obtain ⟨e, he⟩ := hT_inr x hxT
              have hxe : inrVert e = x := Subtype.ext he.symm
              exact ⟨e, hxe ▸ hx, hxe⟩
          have hX_sub : X ⊆ H.edges := by
            intro e he
            obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp he
            exact e'.2
          have hcard_union : #(S ∪ T) = #S + #T := Finset.card_union_of_disjoint hST
          have hX_card : #X = #S + #T := by
            rw [Finset.card_map, ← Finset.card_map inrVert, hX₀_map, hcard_union]
          have hU_eq : Subtype.val '' (S : Set V(augmentedLeviGraph H)) ∪
              Subtype.val '' (T : Set V(augmentedLeviGraph H)) =
              {w | ∃ e : H.edges, w = Sum.inr e ∧ (e : E) ∈ X} := by
            ext w
            simp only [← Set.image_union, ← Finset.coe_union, ← hX₀_map, Finset.coe_map,
              Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and, inrVert,
              Function.Embedding.coeFn_mk, Set.mem_ofPred_eq, X, Finset.mem_map,
              Subtype.coe_injective.eq_iff, exists_eq_right]
            exact ⟨fun ⟨e, he, hw⟩ ↦ ⟨e, hw.symm, he⟩, fun ⟨e, hw, he⟩ ↦ ⟨e, he, hw.symm⟩⟩
          have hq_comp : (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T ≤
              (augmentedLeviDelete H X).componentCount := by
            have h := lovaszOddCompCount_le_componentCount
              (G := augmentedLeviGraph H) (relaxCap H) S T
            rwa [hU_eq, ← augmentedLeviDelete_def] at h
          have hq_deg : (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T ≤ k * #T := by
            have h := lovaszOddCompCount_le_sum_degree_of_even
              (G := augmentedLeviGraph H) (f := relaxCap H) (S := S) (T := T)
              (fun v _ _ ↦ even_relaxCap H v)
            have hdegT : ∑ y ∈ T, (augmentedLeviGraph H).degree y.1 = #T * k := by
              have hterm : ∀ y ∈ T, (augmentedLeviGraph H).degree y.1 = k := by
                intro y hy
                obtain ⟨e, he⟩ := hT_inr y hy
                rw [he, degree_augmentedLeviGraph_inr H e, hunif e.1 e.2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
            rw [hdegT, mul_comm] at h
            exact h
          let c := (augmentedLeviDelete H X).componentCount
          let t := (c + 3) / k
          have h2t : 2 * t ≤ #S + #T := by
            rw [← hX_card]
            exact hX X hX_sub (by omega)
          have hdiv := Nat.div_add_mod (c + 3) k
          have hmod := Nat.mod_lt (c + 3) (by omega : 0 < k)
          have hc_nat : c + 4 ≤ k * t + k := by
            change c + 4 ≤ k * ((c + 3) / k) + k
            omega
          have hc_le : (c : ℤ) + 4 ≤ (k : ℤ) * (t : ℤ) + (k : ℤ) := by
            exact_mod_cast hc_nat
          rw [lovaszMargin_def, hsumS, hsumT, hε0]
          simp only [Nat.cast_zero, sub_zero]
          by_cases hTt : t + 1 ≤ #T
          · have hk4_int : 4 ≤ (k : ℤ) := by omega
            have hTt_int : (t : ℤ) + 1 ≤ (#T : ℤ) := by omega
            have hq_int :
                ((augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T : ℤ) ≤ (c : ℤ) := by
              exact_mod_cast hq_comp
            have h2t_int : 4 * (t : ℤ) ≤ 2 * ((#S : ℤ) + (#T : ℤ)) := by omega
            nlinarith
          · have hq_int : ((augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T : ℤ) ≤
                (k : ℤ) * (#T : ℤ) := by
              exact_mod_cast hq_deg
            have hTt_int : (#T : ℤ) ≤ (t : ℤ) := by omega
            have h2t_int : 4 * (t : ℤ) ≤ 2 * ((#S : ℤ) + (#T : ℤ)) := by omega
            nlinarith
        · -- Case `k = 3`: cut-edge-freeness directly yields `3 * q(S, T) ≤ 6 * #S + 3 * #T`
          have hk3 : k = 3 := by omega
          subst hk3
          let hfinOdd : ((augmentedLeviGraph H).lovaszOddCompSet (relaxCap H) S T).Finite :=
            Set.toFinite _
          have h3_each : ∀ C ∈ hfinOdd.toFinset,
              3 ≤ 2 * (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                    (Subtype.val '' (S : Set V(augmentedLeviGraph H))) +
                  (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                    (Subtype.val '' (T : Set V(augmentedLeviGraph H))) := by
            intro C hC
            have hC' := hfinOdd.mem_toFinset.mp hC
            have hodd := (mem_lovaszOddCompSet_iff_of_even
              (fun v _ _ ↦ even_relaxCap H v) C).mp hC'
            have h2 := two_le_betweenEdgeCount_add_of_mem_lovaszOddCompSet
              (by decide : 2 ≤ 3) hunif hncut hS_inr hT_inr hC'
            obtain ⟨m, hm⟩ := hodd
            omega
          have hdegS : ∑ x ∈ S, (augmentedLeviGraph H).degree x.1 = 3 * #S := by
            have hterm : ∀ x ∈ S, (augmentedLeviGraph H).degree x.1 = 3 := by
              intro x hx; obtain ⟨e, he⟩ := hS_inr x hx
              rw [he, degree_augmentedLeviGraph_inr H e, hunif e.1 e.2]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
          have hdegT : ∑ y ∈ T, (augmentedLeviGraph H).degree y.1 = 3 * #T := by
            have hterm : ∀ y ∈ T, (augmentedLeviGraph H).degree y.1 = 3 := by
              intro y hy; obtain ⟨e, he⟩ := hT_inr y hy
              rw [he, degree_augmentedLeviGraph_inr H e, hunif e.1 e.2]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
          have hsumS_le := sum_comp_betweenEdgeCount_le_sum_degree H
            (S := S) (T := T) (A := S) Set.subset_union_left hfinOdd.toFinset
          have hsumT_le := sum_comp_betweenEdgeCount_le_sum_degree H
            (S := S) (T := T) (A := T) Set.subset_union_right hfinOdd.toFinset
          rw [hdegS] at hsumS_le
          rw [hdegT] at hsumT_le
          have h3q : 3 * (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T ≤
              6 * #S + 3 * #T := by
            calc 3 * (augmentedLeviGraph H).lovaszOddCompCount (relaxCap H) S T
                = 3 * hfinOdd.toFinset.card := by
                    rw [lovaszOddCompCount_def, Set.ncard_eq_toFinset_card _ hfinOdd]
              _ = ∑ _ ∈ hfinOdd.toFinset, 3 := by simp [mul_comm]
              _ ≤ ∑ C ∈ hfinOdd.toFinset,
                    (2 * (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                        (Subtype.val '' (S : Set V(augmentedLeviGraph H))) +
                      (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                        (Subtype.val '' (T : Set V(augmentedLeviGraph H)))) :=
                    Finset.sum_le_sum h3_each
              _ = 2 * (∑ C ∈ hfinOdd.toFinset,
                    (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                      (Subtype.val '' (S : Set V(augmentedLeviGraph H)))) +
                    ∑ C ∈ hfinOdd.toFinset,
                      (augmentedLeviGraph H).betweenEdgeCount V(C.1)
                        (Subtype.val '' (T : Set V(augmentedLeviGraph H))) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ ≤ 2 * (3 * #S) + 3 * #T := by omega
              _ = 6 * #S + 3 * #T := by omega
          rw [lovaszMargin_def, hsumS, hsumT, hε0]
          omega

/-- For any `k`-uniform multi-hypergraph `H` (`3 ≤ k`) without cut edges satisfying
`2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X` for every `X ⊆ H.edges` with
`2 ≤ #X`, `augmentedLeviGraph H` admits an `f`-factor for `f = relaxCap H`. -/
theorem hasFFactor_augmentedLeviGraph
    {H : MultiHypergraph V E} {k : ℕ}
    (hk : 3 ≤ k) (hunif : H.IsUniform k)
    (hncut : ∀ e, ¬ H.IsCutEdge e)
    (hX : ∀ X : Finset E, X ⊆ H.edges → 2 ≤ #X →
      2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X) :
    (augmentedLeviGraph H).HasFFactor (relaxCap H) :=
  hasFFactor_of_tutte (satisfiesLovaszGFCondition_augmentedLeviGraph hk hunif hncut hX)

private def loopDeletedSimpleGraph {H : MultiHypergraph V E}
    (F : Graph (H.verts ⊕ H.edges) (AugEdge H)) : SimpleGraph (H.verts ⊕ H.edges) where
  Adj x y := x ≠ y ∧ F.Adj x y
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma loopDeletedSimpleGraph_le_leviGraph {H : MultiHypergraph V E}
    {F : Graph (H.verts ⊕ H.edges) (AugEdge H)} (hFG : F ≤ augmentedLeviGraph H) :
    loopDeletedSimpleGraph F ≤ H.leviGraph := by
  rintro x y ⟨hne, b, hb⟩
  have hbG := hb.mono hFG
  rcases b with ⟨v, e⟩ | ⟨v, j⟩
  · rcases hbG.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (H.leviGraph_adj_inl_inr v e).mpr hbG.1
    · exact (H.leviGraph_adj_inr_inl e v).mpr hbG.1
  · exact False.elim (hne (hbG.1.trans hbG.2.symm))

private noncomputable def nonloopIncEquivNeighborSet {H : MultiHypergraph V E}
    {F : Graph (H.verts ⊕ H.edges) (AugEdge H)} (hFG : F ≤ augmentedLeviGraph H)
    (x : H.verts ⊕ H.edges) :
    ↥(F.incidenceSet x \ F.loopSet x) ≃ ↥((loopDeletedSimpleGraph F).neighborSet x) := by
  let f : ↥(F.incidenceSet x \ F.loopSet x) → ↥((loopDeletedSimpleGraph F).neighborSet x) :=
    fun b ↦
      let hinc : F.Inc b.1 x := (F.mem_incidenceSet x b.1).mp b.2.1
      ⟨hinc.choose, ⟨fun hxy ↦ by
          have hl : F.IsLink b.1 x x := by
            have hs := hinc.choose_spec
            rwa [← hxy] at hs
          exact b.2.2 ((F.mem_loopSet x b.1).mpr (isLink_self_iff.mp hl)),
        b.1, hinc.choose_spec⟩⟩
  refine Equiv.ofBijective f ⟨fun b₁ b₂ heq ↦ ?_, fun y ↦ ?_⟩
  · have hinc₁ : F.Inc b₁.1 x := (F.mem_incidenceSet x b₁.1).mp b₁.2.1
    have hinc₂ : F.Inc b₂.1 x := (F.mem_incidenceSet x b₂.1).mp b₂.2.1
    have hy_eq : (f b₁).1 = (f b₂).1 := congrArg Subtype.val heq
    have hl₁ : F.IsLink b₁.1 x (f b₁).1 := hinc₁.choose_spec
    have hl₂ : F.IsLink b₂.1 x (f b₁).1 := hy_eq ▸ hinc₂.choose_spec
    exact Subtype.ext
      (eq_of_augmentedLeviGraph_isLink_of_ne (f b₁).2.1 (hl₁.mono hFG) (hl₂.mono hFG))
  · obtain ⟨y₀, hne, b, hb⟩ := y
    have hmem : b ∈ F.incidenceSet x \ F.loopSet x := by
      refine ⟨(F.mem_incidenceSet x b).mpr ⟨y₀, hb⟩, fun hloop ↦ ?_⟩
      have hl : F.IsLink b x x := isLink_self_iff.mpr ((F.mem_loopSet x b).mp hloop)
      rcases F.eq_or_eq_of_isLink_of_isLink hb.symm hl with hyx | hyx <;> exact hne hyx.symm
    let b' : ↥(F.incidenceSet x \ F.loopSet x) := ⟨b, hmem⟩
    refine ⟨b', Subtype.ext ?_⟩
    have hinc : F.Inc b x := (F.mem_incidenceSet x b).mp hmem.1
    have hl' : F.IsLink b x (f b').1 := hinc.choose_spec
    rcases F.eq_or_eq_of_isLink_of_isLink hl'.symm hb with hfx | hfy
    · exact False.elim ((f b').2.1 hfx.symm)
    · exact hfy

private lemma ncard_neighborSet_loopDeletedSimpleGraph {H : MultiHypergraph V E}
    {F : Graph (H.verts ⊕ H.edges) (AugEdge H)} (hFG : F ≤ augmentedLeviGraph H)
    (x : H.verts ⊕ H.edges) :
    ((loopDeletedSimpleGraph F).neighborSet x).ncard + 2 * (F.loopSet x).ncard = F.degree x := by
  have hfinF : Finite E(F) :=
    (Set.toFinite E(augmentedLeviGraph H)).subset hFG.edgeSet_mono |>.to_subtype
  have hfinInc : (F.incidenceSet x).Finite := F.finite_incidenceSet x
  have hbij : ((loopDeletedSimpleGraph F).neighborSet x).ncard =
      (F.incidenceSet x \ F.loopSet x).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (nonloopIncEquivNeighborSet hFG x).symm
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset (F.loopSet_subset_incidenceSet x) hfinInc
  rw [F.degree_eq_ncard_add_ncard hfinInc, hbij]
  omega

/-- Let `k ≥ 3`, and let `H` be a `k`-uniform multi-hypergraph with no cut edges. Let `G^*` be
`augmentedLeviGraph H` (obtained from `H.leviGraph` by appending `2 * (#H.edges + #H.verts) ^ 2`
loops to every `v`-vertex). If for every `X ⊆ H.edges` with `2 ≤ #X` we have
`2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X`, then `H` is quasi-Eulerian. -/
theorem isQuasiEulerian_of_no_cutEdges_of_forall_two_mul_div_le
    {H : MultiHypergraph V E} {k : ℕ}
    (hk : 3 ≤ k) (hunif : H.IsUniform k)
    (hncut : ∀ e, ¬ H.IsCutEdge e)
    (hX : ∀ X : Finset E, X ⊆ H.edges → 2 ≤ #X →
      2 * (((augmentedLeviDelete H X).componentCount + 3) / k) ≤ #X) :
    H.IsQuasiEulerian := by
  obtain ⟨F, hF⟩ := hasFFactor_iff.mp (hasFFactor_augmentedLeviGraph hk hunif hncut hX)
  obtain ⟨hFG, hFdeg⟩ := isFFactor_iff_degree.mp hF
  refine H.isQuasiEulerian_iff_exists_leviGraph_le.mpr
    ⟨loopDeletedSimpleGraph F, loopDeletedSimpleGraph_le_leviGraph hFG.le, fun e ↦ ?_, fun v ↦ ?_⟩
  · have hloop_sub : F.loopSet (Sum.inr e) ⊆ (augmentedLeviGraph H).loopSet (Sum.inr e) :=
      fun _ hb ↦ hb.mono hFG.le
    rw [loopSet_augmentedLeviGraph_inr] at hloop_sub
    have hloop_emp : F.loopSet (Sum.inr e) = ∅ := Set.eq_empty_of_subset hloop_sub rfl
    have hdeg := ncard_neighborSet_loopDeletedSimpleGraph hFG.le (Sum.inr e)
    rw [hloop_emp, Set.ncard_empty,
      hFdeg ⟨Sum.inr e, mem_vertexSet_augmentedLeviGraph H (Sum.inr e)⟩, relaxCap_inr] at hdeg
    omega
  · have hdeg := ncard_neighborSet_loopDeletedSimpleGraph hFG.le (Sum.inl v)
    rw [hFdeg ⟨Sum.inl v, mem_vertexSet_augmentedLeviGraph H (Sum.inl v)⟩, relaxCap_inl] at hdeg
    obtain ⟨m, hm⟩ := even_loopCount H
    exact ⟨m - (F.loopSet (Sum.inl v)).ncard, by omega⟩

end SufficientCondition

end Papers.arxiv_2101_11165
