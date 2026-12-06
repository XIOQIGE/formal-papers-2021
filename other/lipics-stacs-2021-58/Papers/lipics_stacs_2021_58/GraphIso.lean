module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2021_58.Resolution
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graph Isomorphism CNF Encodings, CFI Graphs, and Multipedes

This module formalizes Sections 2.2, 2.3, and 2.4 of Pascal Schweitzer and Constantin Seebach,
*Resolution with Symmetry Rule Applied to Linear Equations* (STACS 2021,
`doi:10.4230/LIPIcs.STACS.2021.58`).

## Main definitions

* `Papers.lipics_stacs_2021_58.ColoredGraph`, `ColoredIso`, `ColoredAut`, `individualize`:
  colored graphs, color-preserving isomorphisms, automorphisms, and vertex individualization
  (Section 2.2, Definition 7).
* `Papers.lipics_stacs_2021_58.isoFormula`: CNF formula `F(G₁, G₂)` encoding graph
  isomorphism (Definition 8).
* `Papers.lipics_stacs_2021_58.EvenSubset`, `CFIGadgetVertex`, `cfiGadget`: the CFI gadget
  `X_N` (Definition 9).
* `Papers.lipics_stacs_2021_58.CFIVertex`, `cfiGraph`, `twistedCfiGraph`: CFI graphs `X(G)`
  and twisted CFI graphs `X̃(G)` (Definitions 11 and 12).
* `Papers.lipics_stacs_2021_58.MultipedeVertex`, `multipedeGraph`, `bipartiteMatrix`:
  multipede graphs `MP(G)` and their incidence matrices `M(G)` over `ZMod 2` (Definition 14).

## Main results

* `Papers.lipics_stacs_2021_58.clauseSetSat_isoFormula_iff`: `F(G₁, G₂)` is satisfiable iff
  `G₁` and `G₂` are isomorphic colored graphs (when `|V₁| = |V₂|`).
* `Papers.lipics_stacs_2021_58.isSymmetry_rightAutRenaming`: every automorphism of `G₂`
  induces a global symmetry of `F(G₁, G₂)`.
* `Papers.lipics_stacs_2021_58.cfiGadgetAutEquiv` and `lemma_10`: `X_N` has `2^{|N| - 1}`
  automorphisms, uniquely determined by even subsets of `N` (Lemma 10).
* `Papers.lipics_stacs_2021_58.isEmpty_coloredIso_cfi_twisted`: `X(G) ≇ X̃(G)` whenever
  `G` has an edge.
* `Papers.lipics_stacs_2021_58.multipedeAutEquiv` and `multipede_asymmetric_iff`:
  `Aut(MP(G)) ≃ ker(M(G))` over `ZMod 2`.
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL Matrix

/-! ### Colored graphs and isomorphisms (Section 2.2, Definition 7) -/

/-- A simple graph equipped with a vertex coloring into `C`. -/
@[ext]
structure ColoredGraph (V C : Type*) where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Vertex coloring function. -/
  color : V → C

/-- A color-preserving graph isomorphism between two colored graphs (Definition 7). -/
@[ext]
structure ColoredIso {V₁ V₂ C : Type*} (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C) where
  /-- Underlying simple-graph isomorphism. -/
  toIso : G₁.graph ≃g G₂.graph
  /-- Preservation of vertex colors. -/
  map_color : ∀ v : V₁, G₂.color (toIso v) = G₁.color v

/-- Color-preserving automorphism of a colored graph (Definition 7). -/
abbrev ColoredAut {V C : Type*} (G : ColoredGraph V C) := ColoredIso G G

/-- Identity color-preserving automorphism. -/
def ColoredAut.refl {V C : Type*} (G : ColoredGraph V C) : ColoredAut G where
  toIso := SimpleGraph.Iso.refl
  map_color _ := rfl

/-- Individualizing a vertex `v` in a colored graph `G` creates `G_v` with color `(f(v), true)`
on `v` and `(f(v'), false)` on all `v' ≠ v` (Section 2.2). -/
def individualize {V C : Type*} [DecidableEq V] (G : ColoredGraph V C) (v : V) :
    ColoredGraph V (C × Bool) where
  graph := G.graph
  color u := (G.color u, decide (u = v))

/-- Underlying graph of `individualize G v` is `G.graph`. -/
@[simp]
theorem individualize_graph {V C : Type*} [DecidableEq V] (G : ColoredGraph V C) (v : V) :
    (individualize G v).graph = G.graph := by rfl

/-- Decidability of adjacency in `individualize G v`. -/
instance instDecidableRelIndividualize {V C : Type*} [DecidableEq V] (G : ColoredGraph V C)
    [DecidableRel G.graph.Adj] (v : V) : DecidableRel (individualize G v).graph.Adj :=
  inferInstanceAs (DecidableRel G.graph.Adj)

/-- Coloring of `individualize G v`. -/
@[simp]
theorem individualize_color {V C : Type*} [DecidableEq V] (G : ColoredGraph V C) (v u : V) :
    (individualize G v).color u = (G.color u, decide (u = v)) := by rfl

/-- `G` is asymmetric iff its only color-preserving automorphism is the identity. -/
def IsAsymmetric {V C : Type*} (G : ColoredGraph V C) : Prop :=
  Subsingleton (ColoredAut G)

/-- Characterization of `IsAsymmetric`. -/
theorem isAsymmetric_iff {V C : Type*} (G : ColoredGraph V C) :
    IsAsymmetric G ↔ Subsingleton (ColoredAut G) := by rfl

/-! ### CNF encoding of Graph Isomorphism (Definition 8) -/

/-- Type 1 clause for vertex `v₁ ∈ V₁`: `⋁_{v₂ : color(v₂) = color(v₁)} x_{v₁, v₂}`. -/
def isoType1Clause {V₁ V₂ C : Type*} [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq C]
    (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C) (v₁ : V₁) : SetClause (V₁ × V₂) :=
  (Finset.univ.filter (fun v₂ => G₁.color v₁ = G₂.color v₂)).image
    (fun v₂ => (((v₁, v₂), true) : Literal (V₁ × V₂)))

/-- Membership in `isoType1Clause G₁ G₂ v₁`. -/
theorem mem_isoType1Clause {V₁ V₂ C : Type*} [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq C] (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C) (v₁ : V₁)
    (l : Literal (V₁ × V₂)) :
    l ∈ isoType1Clause G₁ G₂ v₁ ↔
      ∃ v₂ : V₂, G₁.color v₁ = G₂.color v₂ ∧ (((v₁, v₂), true) : Literal (V₁ × V₂)) = l := by
  simp only [isoType1Clause, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An automorphism `β` of `G₂` induces a variable-permuting literal renaming on `V₁ × V₂`. -/
def rightAutRenaming (V₁ : Type*) {V₂ C : Type*} {G₂ : ColoredGraph V₂ C} (β : ColoredAut G₂) :
    LiteralRenaming (V₁ × V₂) :=
  LiteralRenaming.ofVarEquiv (Equiv.prodCongr (Equiv.refl V₁) β.toIso.toEquiv)

/-- Evaluation of `rightAutRenaming V₁ β` on any literal. -/
@[simp]
theorem rightAutRenaming_apply {V₁ V₂ C : Type*} {G₂ : ColoredGraph V₂ C}
    (β : ColoredAut G₂) (l : Literal (V₁ × V₂)) :
    (rightAutRenaming V₁ β).toEquiv l = ((l.1.1, β.toIso l.1.2), l.2) := by
  rcases l with ⟨⟨v₁, v₂⟩, b⟩
  simp [rightAutRenaming]

section IsoFormula

variable {V₁ V₂ C : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [DecidableEq C]

/-- Type 1 clauses `T₁` of `F(G₁, G₂)` (Definition 8). -/
def isoType1 (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C) : ClauseSet (V₁ × V₂) :=
  Finset.univ.image (isoType1Clause G₁ G₂)

/-- Type 2 clauses `T₂` of `F(G₁, G₂)` (Definition 8): at most one `v₁` maps to each `v₂`. -/
def isoType2 (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C) : ClauseSet (V₁ × V₂) :=
  ((Finset.univ : Finset (V₂ × V₁ × V₁)).filter fun t =>
    t.2.1 ≠ t.2.2 ∧ G₁.color t.2.1 = G₂.color t.1 ∧ G₁.color t.2.2 = G₂.color t.1).image
    fun t => {(((t.2.1, t.1), false) : Literal (V₁ × V₂)), (((t.2.2, t.1), false) : Literal _)}

/-- Type 3 clauses `T₃` of `F(G₁, G₂)` (Definition 8): adjacency preservation. -/
def isoType3 (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj] : ClauseSet (V₁ × V₂) :=
  ((Finset.univ : Finset ((V₁ × V₁) × (V₂ × V₂))).filter fun t =>
    t.1.1 ≠ t.1.2 ∧ t.2.1 ≠ t.2.2 ∧
      G₁.color t.1.1 = G₂.color t.2.1 ∧ G₁.color t.1.2 = G₂.color t.2.2 ∧
      (decide (G₁.graph.Adj t.1.1 t.1.2) ≠ decide (G₂.graph.Adj t.2.1 t.2.2))).image
    fun t => {(((t.1.1, t.2.1), false) : Literal (V₁ × V₂)),
      (((t.1.2, t.2.2), false) : Literal _)}

/-- The graph-isomorphism CNF formula `F(G₁, G₂) = T₁ ∧ T₂ ∧ T₃` (Definition 8), restricted
to color-compatible variables `x_{u, v}` with `color(u) = color(v)`. -/
def isoFormula (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj] : ClauseSet (V₁ × V₂) :=
  isoType1 G₁ G₂ ∪ isoType2 G₁ G₂ ∪ isoType3 G₁ G₂

/-- Every Type 1 clause belongs to `isoFormula G₁ G₂`. -/
theorem isoType1Clause_mem_isoFormula (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj] (v₁ : V₁) :
    isoType1Clause G₁ G₂ v₁ ∈ isoFormula G₁ G₂ :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ v₁)))

/-- Membership criterion for a Type 2 clause in `isoFormula G₁ G₂`. -/
theorem type2_mem_isoFormula (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj]
    {v₂ : V₂} {v₁ v₁' : V₁} (hne : v₁ ≠ v₁')
    (hc₁ : G₁.color v₁ = G₂.color v₂) (hc₂ : G₁.color v₁' = G₂.color v₂) :
    ({(((v₁, v₂), false) : Literal (V₁ × V₂)), (((v₁', v₂), false) : Literal _)} :
      SetClause (V₁ × V₂)) ∈ isoFormula G₁ G₂ := by
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.2 ⟨(v₂, v₁, v₁'),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hc₁, hc₂⟩, rfl⟩

/-- Membership criterion for a Type 3 clause in `isoFormula G₁ G₂`. -/
theorem type3_mem_isoFormula (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj]
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂)
    (hc₁ : G₁.color u₁ = G₂.color u₂) (hc₂ : G₁.color v₁ = G₂.color v₂)
    (hadj : decide (G₁.graph.Adj u₁ v₁) ≠ decide (G₂.graph.Adj u₂ v₂)) :
    ({(((u₁, u₂), false) : Literal (V₁ × V₂)), (((v₁, v₂), false) : Literal _)} :
      SetClause (V₁ × V₂)) ∈ isoFormula G₁ G₂ := by
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_image.2 ⟨((u₁, v₁), (u₂, v₂)),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hne₁, hne₂, hc₁, hc₂, hadj⟩, rfl⟩

/-- When `|V₁| = |V₂|`, `F(G₁, G₂)` is satisfiable iff `G₁` and `G₂` are isomorphic colored
graphs (Section 2.2, Definition 8). -/
theorem clauseSetSat_isoFormula_iff (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    ClauseSetSat (isoFormula G₁ G₂) ↔ Nonempty (ColoredIso G₁ G₂) := by
  rw [clauseSetSat_iff]
  constructor
  · rintro ⟨α, hα⟩
    have hex : ∀ v₁ : V₁, ∃ v₂ : V₂, G₁.color v₁ = G₂.color v₂ ∧ α (v₁, v₂) = true := by
      intro v₁
      obtain ⟨l, hl, hval⟩ := hα _ (isoType1Clause_mem_isoFormula G₁ G₂ v₁)
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨v₂, (Finset.mem_filter.1 hv₂).2, hval⟩
    choose f hfcol hfval using hex
    have hinj : Function.Injective f := by
      intro v₁ v₁' heq
      by_contra hne
      have hmem := type2_mem_isoFormula G₁ G₂ (v₂ := f v₁) hne (hfcol v₁) (heq ▸ hfcol v₁')
      obtain ⟨l, hl, hval⟩ := hα _ hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Bool.false_ne_true (hval.symm.trans (hfval v₁))
      · exact Bool.false_ne_true (hval.symm.trans (heq ▸ hfval v₁'))
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
    let e : V₁ ≃ V₂ := Equiv.ofBijective f hbij
    refine ⟨⟨⟨e, ?_⟩, fun v => (hfcol v).symm⟩⟩
    intro u v
    by_contra hiff
    have hadj : decide (G₁.graph.Adj u v) ≠ decide (G₂.graph.Adj (e u) (e v)) := by
      intro hdec
      exact hiff (by simpa [decide_eq_decide] using hdec.symm)
    have huv_ne : u ≠ v := by
      rintro rfl
      simp at hadj
    have hmem := type3_mem_isoFormula G₁ G₂ huv_ne (e.injective.ne huv_ne) (hfcol u) (hfcol v)
      hadj
    obtain ⟨l, hl, hval⟩ := hα _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Bool.false_ne_true (hval.symm.trans (hfval u))
    · exact Bool.false_ne_true (hval.symm.trans (hfval v))
  · rintro ⟨φ⟩
    refine ⟨fun p => decide (φ.toIso p.1 = p.2), ?_⟩
    intro c hc
    rcases Finset.mem_union.1 hc with hc12 | hc3
    · rcases Finset.mem_union.1 hc12 with hc1 | hc2
      · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hc1
        refine ⟨((v₁, φ.toIso v₁), true), ?_, by simp⟩
        exact Finset.mem_image.2
          ⟨φ.toIso v₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, (φ.map_color v₁).symm⟩, rfl⟩
      · obtain ⟨⟨v₂, v₁, v₁'⟩, hflt, rfl⟩ := Finset.mem_image.1 hc2
        have hne : v₁ ≠ v₁' := (Finset.mem_filter.1 hflt).2.1
        by_cases h1 : φ.toIso v₁ = v₂
        · refine ⟨((v₁', v₂), false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          simp only [decide_eq_false_iff_not]
          intro h2
          exact hne (φ.toIso.injective (h1.trans h2.symm))
        · exact ⟨((v₁, v₂), false), Finset.mem_insert_self _ _, by simp [h1]⟩
    · obtain ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, hflt, rfl⟩ := Finset.mem_image.1 hc3
      have hadj := (Finset.mem_filter.1 hflt).2.2.2.2.2
      by_cases hu : φ.toIso u₁ = u₂
      · refine ⟨((v₁, v₂), false), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        simp only [decide_eq_false_iff_not]
        intro hv
        apply hadj
        rw [← hu, ← hv, decide_eq_decide]
        exact (φ.toIso.map_rel_iff).symm
      · exact ⟨((u₁, u₂), false), Finset.mem_insert_self _ _, by simp [hu]⟩

/-- Every color-preserving automorphism `β ∈ Aut(G₂)` induces a global symmetry of `F(G₁, G₂)`. -/
theorem isSymmetry_rightAutRenaming (G₁ : ColoredGraph V₁ C) (G₂ : ColoredGraph V₂ C)
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj] (β : ColoredAut G₂) :
    (rightAutRenaming V₁ β).IsSymmetry (isoFormula G₁ G₂) := by
  rw [LiteralRenaming.isSymmetry_iff]
  intro c hc
  obtain ⟨c', hc', rfl⟩ := ((rightAutRenaming V₁ β).mem_mapClauseSet _ c).1 hc
  rcases Finset.mem_union.1 hc' with hc12 | hc3
  · rcases Finset.mem_union.1 hc12 with hc1 | hc2
    · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hc1
      have heq : (rightAutRenaming V₁ β).mapClause (isoType1Clause G₁ G₂ v₁) =
          isoType1Clause G₁ G₂ v₁ := by
        ext ⟨⟨u₁, u₂⟩, b⟩
        simp only [LiteralRenaming.mem_mapClause, rightAutRenaming_apply, isoType1Clause,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨v₂, hcol, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨β.toIso v₂, hcol.trans (β.map_color v₂).symm, ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨v₂, hcol, ⟨rfl, rfl⟩, rfl⟩
          refine ⟨((v₁, β.toIso.symm v₂), true), ⟨β.toIso.symm v₂, ?_, rfl⟩, by simp⟩
          rw [← β.map_color (β.toIso.symm v₂), RelIso.apply_symm_apply]
          exact hcol
      rw [heq]
      exact isoType1Clause_mem_isoFormula G₁ G₂ v₁
    · obtain ⟨⟨v₂, v₁, v₁'⟩, hflt, rfl⟩ := Finset.mem_image.1 hc2
      obtain ⟨-, hne, hc₁, hc₂⟩ := Finset.mem_filter.1 hflt
      have heq : (rightAutRenaming V₁ β).mapClause
          ({(((v₁, v₂), false) : Literal _), (((v₁', v₂), false) : Literal _)} : SetClause _) =
          {(((v₁, β.toIso v₂), false) : Literal _),
            (((v₁', β.toIso v₂), false) : Literal _)} := by
        ext l
        simp only [LiteralRenaming.mem_mapClause, rightAutRenaming_apply,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨_, Or.inr rfl, rfl⟩
      rw [heq]
      exact type2_mem_isoFormula G₁ G₂ hne (hc₁.trans (β.map_color v₂).symm)
        (hc₂.trans (β.map_color v₂).symm)
  · obtain ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, hflt, rfl⟩ := Finset.mem_image.1 hc3
    obtain ⟨-, hne₁, hne₂, hc₁, hc₂, hadj⟩ := Finset.mem_filter.1 hflt
    have heq : (rightAutRenaming V₁ β).mapClause
        ({(((u₁, u₂), false) : Literal _), (((v₁, v₂), false) : Literal _)} : SetClause _) =
        {(((u₁, β.toIso u₂), false) : Literal _), (((v₁, β.toIso v₂), false) : Literal _)} := by
      ext l
      simp only [LiteralRenaming.mem_mapClause, rightAutRenaming_apply,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, rfl⟩
    rw [heq]
    refine type3_mem_isoFormula G₁ G₂ hne₁ (β.toIso.injective.ne hne₂)
      (hc₁.trans (β.map_color u₂).symm) (hc₂.trans (β.map_color v₂).symm) ?_
    simpa only [β.toIso.map_rel_iff] using hadj

end IsoFormula

/-! ### Even subsets and the CFI gadget `X_N` (Section 2.3, Definition 9 & Lemma 10) -/

/-- Even-cardinality finite subsets of `N`. -/
abbrev EvenSubset (N : Type*) := { S : Finset N // Even S.card }

/-- Symmetric difference preserves even cardinality. -/
theorem even_card_symmDiff {N : Type*} [DecidableEq N] {S T : Finset N}
    (hS : Even S.card) (hT : Even T.card) : Even (symmDiff S T).card := by
  have hcard : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
    have h1 : (symmDiff S T).card + (S ∩ T).card = (S ∪ T).card := by
      have hd : Disjoint (symmDiff S T) (S ∩ T) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_symmDiff] at hx1
        rw [Finset.mem_inter] at hx2
        exact hx1.elim (fun h => h.2 hx2.2) (fun h => h.2 hx2.1)
      have hu : symmDiff S T ∪ (S ∩ T) = S ∪ T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have h2 := Finset.card_union_add_card_inter S T
    omega
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  refine ⟨a + b - (S ∩ T).card, ?_⟩
  omega

/-- Symmetric difference on `EvenSubset N`. -/
def EvenSubset.symmDiff {N : Type*} [DecidableEq N] (S T : EvenSubset N) : EvenSubset N :=
  ⟨_root_.symmDiff S.1 T.1, even_card_symmDiff S.2 T.2⟩

/-- Underlying finset of `S.symmDiff T`. -/
@[simp]
theorem EvenSubset.val_symmDiff {N : Type*} [DecidableEq N] (S T : EvenSubset N) :
    (S.symmDiff T).1 = _root_.symmDiff S.1 T.1 := by
  rfl

/-- The empty even subset. -/
def EvenSubset.empty (N : Type*) : EvenSubset N := ⟨∅, ⟨0, rfl⟩⟩

/-- Underlying finset of `EvenSubset.empty N`. -/
@[simp]
theorem EvenSubset.val_empty (N : Type*) : (EvenSubset.empty N).1 = ∅ := by
  rfl

/-- Cardinality of `EvenSubset N` is `2 ^ (|N| - 1)` for nonempty finite `N`. -/
theorem card_evenSubset {N : Type*} [Fintype N] [Nonempty N] :
    Fintype.card (EvenSubset N) = 2 ^ (Fintype.card N - 1) := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty N›
  let lift : Finset { w : N // w ≠ w₀ } → Finset N :=
    fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_not : ∀ T, w₀ ∉ lift T := by
    intro T hmem
    obtain ⟨x, -, hxw⟩ := Finset.mem_map.1 hmem
    exact x.2 hxw
  have hlift_sub : ∀ S : Finset N, lift ((S.erase w₀).subtype (· ≠ w₀)) = S.erase w₀ := by
    intro S
    ext x
    simp only [lift, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
      Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ⟨_, hyS⟩, rfl⟩
      exact ⟨hy, hyS⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨x, hx, ⟨hx, hxS⟩, rfl⟩
  let e : EvenSubset N ≃ Finset { w : N // w ≠ w₀ } :=
    { toFun := fun S => (S.1.erase w₀).subtype (· ≠ w₀)
      invFun := fun T =>
        if h : Even (lift T).card then ⟨lift T, h⟩
        else ⟨insert w₀ (lift T), by
          rw [Finset.card_insert_of_notMem (hlift_not T)]
          exact Nat.even_add_one.2 h⟩
      left_inv := fun S => by
        apply Subtype.ext
        dsimp only
        by_cases h : Even (lift ((S.1.erase w₀).subtype (· ≠ w₀))).card
        · rw [dite_eq_left h]
          dsimp only
          rw [hlift_sub]
          by_cases hw : w₀ ∈ S.1
          · exfalso
            rw [hlift_sub] at h
            have hc := Finset.card_erase_add_one hw
            have hodd : ¬ Even ((S.1.erase w₀).card + 1) := by
              rw [Nat.even_add_one]
              exact not_not.2 h
            rw [hc] at hodd
            exact hodd S.2
          · exact Finset.erase_eq_of_notMem hw
        · rw [dite_eq_right h]
          dsimp only
          rw [hlift_sub]
          by_cases hw : w₀ ∈ S.1
          · exact Finset.insert_erase hw
          · exfalso
            rw [hlift_sub, Finset.erase_eq_of_notMem hw] at h
            exact h S.2
      right_inv := fun T => by
        ext ⟨x, hx⟩
        dsimp only
        by_cases h : Even (lift T).card
        · rw [dite_eq_left h]
          simp [lift, hx]
        · rw [dite_eq_right h]
          simp [lift, hx] }
  rw [Fintype.card_congr e, Fintype.card_finset, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq w₀]

/-- Vertices of the CFI gadget `X_N` (Definition 9): `a_w`, `b_w` for `w ∈ N`, and `m_S` for
even `S ⊆ N`. -/
inductive CFIGadgetVertex (N : Type*) : Type _
  /-- Vertex `a_w`. -/
  | a (w : N)
  /-- Vertex `b_w`. -/
  | b (w : N)
  /-- Middle vertex `m_S` for `S ⊆ N` of even cardinality. -/
  | m (S : EvenSubset N)
  deriving DecidableEq

/-- Colors of the CFI gadget `X_N` (Definition 9). -/
inductive CFIGadgetColor (N : Type*) : Type _
  /-- Color `c_w` shared by `a_w` and `b_w`. -/
  | pair (w : N)
  /-- Color `m` shared by all middle vertices `m_S`. -/
  | mid
  deriving DecidableEq

/-- Adjacency predicate of `X_N` (Definition 9). -/
def cfiGadgetAdj {N : Type*} : CFIGadgetVertex N → CFIGadgetVertex N → Prop
  | .m S, .a w => w ∈ S.1
  | .a w, .m S => w ∈ S.1
  | .m S, .b w => w ∉ S.1
  | .b w, .m S => w ∉ S.1
  | _, _ => False

/-- The CFI gadget `X_N` as a colored simple graph (Definition 9). -/
def cfiGadget (N : Type*) : ColoredGraph (CFIGadgetVertex N) (CFIGadgetColor N) where
  graph :=
    { Adj := cfiGadgetAdj
      symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h => by cases x <;> exact h⟩ }
  color
    | .a w => .pair w
    | .b w => .pair w
    | .m _ => .mid

/-- Construct the automorphism of `X_N` determined by an even subset `T ⊆ N` (Lemma 10):
swaps `a_w ↔ b_w` for `w ∈ T` and maps `m_S ↦ m_{S △ T}`. -/
def cfiGadgetAutOfEven {N : Type*} [DecidableEq N] (T : EvenSubset N) :
    ColoredAut (cfiGadget N) where
  toIso :=
    { toFun
        | .a w => if w ∈ T.1 then .b w else .a w
        | .b w => if w ∈ T.1 then .a w else .b w
        | .m S => .m (S.symmDiff T)
      invFun
        | .a w => if w ∈ T.1 then .b w else .a w
        | .b w => if w ∈ T.1 then .a w else .b w
        | .m S => .m (S.symmDiff T)
      left_inv := fun x => by
        cases x with
        | a w => by_cases h : w ∈ T.1 <;> simp [h]
        | b w => by_cases h : w ∈ T.1 <;> simp [h]
        | m S =>
          simp only [CFIGadgetVertex.m.injEq]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right T.1 S.1)
      right_inv := fun x => by
        cases x with
        | a w => by_cases h : w ∈ T.1 <;> simp [h]
        | b w => by_cases h : w ∈ T.1 <;> simp [h]
        | m S =>
          simp only [CFIGadgetVertex.m.injEq]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right T.1 S.1)
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;> simp only [cfiGadget, cfiGadgetAdj, Equiv.coe_fn_mk]
        · rename_i w₁ w₂
          by_cases h1 : w₁ ∈ T.1 <;> by_cases h2 : w₂ ∈ T.1 <;> simp [h1, h2]
        · rename_i w₁ w₂
          by_cases h1 : w₁ ∈ T.1 <;> by_cases h2 : w₂ ∈ T.1 <;> simp [h1, h2]
        · rename_i w S
          by_cases hw : w ∈ T.1 <;> simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff]
        · rename_i w₁ w₂
          by_cases h1 : w₁ ∈ T.1 <;> by_cases h2 : w₂ ∈ T.1 <;> simp [h1, h2]
        · rename_i w₁ w₂
          by_cases h1 : w₁ ∈ T.1 <;> by_cases h2 : w₂ ∈ T.1 <;> simp [h1, h2]
        · rename_i w S
          by_cases hw : w ∈ T.1 <;> simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff]
        · rename_i S w
          by_cases hw : w ∈ T.1 <;> simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff]
        · rename_i S w
          by_cases hw : w ∈ T.1 <;> simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff] }
  map_color := fun x => by
    cases x with
    | a w =>
      change (cfiGadget N).color (if w ∈ T.1 then .b w else .a w) = .pair w
      split_ifs <;> rfl
    | b w =>
      change (cfiGadget N).color (if w ∈ T.1 then .a w else .b w) = .pair w
      split_ifs <;> rfl
    | m S => rfl

/-- Characterization of the automorphism group of `X_N`: `Aut(X_N) ≃ EvenSubset N` (Lemma 10). -/
def cfiGadgetAutEquiv {N : Type*} [DecidableEq N] :
    ColoredAut (cfiGadget N) ≃ EvenSubset N where
  toFun φ :=
    match φ.toIso (.m (.empty N)) with
    | .m T => T
    | _ => .empty N
  invFun := cfiGadgetAutOfEven
  left_inv φ := by
    have hcol := φ.map_color (.m (.empty N))
    cases hT : φ.toIso (.m (.empty N)) with
    | a w => rw [hT] at hcol; cases hcol
    | b w => rw [hT] at hcol; cases hcol
    | m T =>
      have hpair : ∀ w : N,
          (φ.toIso (.a w) = .a w ∧ φ.toIso (.b w) = .b w) ∨
          (φ.toIso (.a w) = .b w ∧ φ.toIso (.b w) = .a w) := by
        intro w
        have hca := φ.map_color (.a w)
        have hcb := φ.map_color (.b w)
        have hne : φ.toIso (.a w) ≠ φ.toIso (.b w) := fun h => by
          have := φ.toIso.injective h
          cases this
        cases ha : φ.toIso (.a w) <;> cases hb : φ.toIso (.b w) <;>
          (rw [ha] at hca hne; rw [hb] at hcb hne; dsimp [cfiGadget] at hca hcb)
        · cases hca; cases hcb; exact (hne rfl).elim
        · cases hca; cases hcb; exact Or.inl ⟨rfl, rfl⟩
        · cases hcb
        · cases hca; cases hcb; exact Or.inr ⟨rfl, rfl⟩
        · cases hca; cases hcb; exact (hne rfl).elim
        · cases hcb
        · cases hca
        · cases hca
        · cases hca
      have ha_eq : ∀ w : N, φ.toIso (.a w) = if w ∈ T.1 then .b w else .a w := by
        intro w
        have hadj : (cfiGadget N).graph.Adj (φ.toIso (.m (.empty N))) (φ.toIso (.a w)) ↔
            (cfiGadget N).graph.Adj (.m (.empty N)) (.a w) := φ.toIso.map_rel_iff
        rw [hT] at hadj
        have hempty : ¬ (cfiGadget N).graph.Adj (.m (.empty N)) (.a w) := by
          simp [cfiGadget, cfiGadgetAdj]
        rcases hpair w with ⟨ha, _⟩ | ⟨ha, _⟩
        · rw [ha] at hadj ⊢
          have hnot : w ∉ T.1 := fun hw => hempty (hadj.1 hw)
          simp [hnot]
        · rw [ha] at hadj ⊢
          have hmem : w ∈ T.1 := by
            by_contra hnot
            exact hempty (hadj.1 hnot)
          simp [hmem]
      have hb_eq : ∀ w : N, φ.toIso (.b w) = if w ∈ T.1 then .a w else .b w := by
        intro w
        rcases hpair w with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 := ha_eq w
          rw [ha] at h1
          by_cases hw : w ∈ T.1
          · simp [hw] at h1
          · simp [hw, hb]
        · have h1 := ha_eq w
          rw [ha] at h1
          by_cases hw : w ∈ T.1
          · simp [hw, hb]
          · simp [hw] at h1
      apply ColoredIso.ext
      apply RelIso.ext
      intro x
      dsimp only
      rw [hT]
      cases x with
      | a w => exact (ha_eq w).symm
      | b w => exact (hb_eq w).symm
      | m S =>
        have hcm := φ.map_color (.m S)
        cases hS : φ.toIso (.m S) with
        | a w => rw [hS] at hcm; cases hcm
        | b w => rw [hS] at hcm; cases hcm
        | m S' =>
          simp only [cfiGadgetAutOfEven, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
            CFIGadgetVertex.m.injEq]
          apply Subtype.ext
          ext w
          have hadj := φ.toIso.map_rel_iff (a := .m S) (b := .a w)
          rw [hS, ha_eq w] at hadj
          by_cases hw : w ∈ T.1
          · simp only [hw, ↓reduceIte, cfiGadget, cfiGadgetAdj, EvenSubset.val_symmDiff,
              Finset.mem_symmDiff] at hadj ⊢
            tauto
          · simp only [hw, ↓reduceIte, cfiGadget, cfiGadgetAdj, EvenSubset.val_symmDiff,
              Finset.mem_symmDiff] at hadj ⊢
            tauto
  right_inv T := by
    apply Subtype.ext
    change (symmDiff (∅ : Finset N) T.1) = T.1
    exact bot_symmDiff T.1

/-- **Lemma 10 ([4, 6.1])**: for any nonempty finite set `N`, `X_N` has exactly `2^{|N| - 1}`
automorphisms. -/
theorem lemma_10 {N : Type*} [Fintype N] [Nonempty N] :
    Nat.card (ColoredAut (cfiGadget N)) = 2 ^ (Fintype.card N - 1) := by
  classical
  rw [Nat.card_congr cfiGadgetAutEquiv, Nat.card_eq_fintype_card, card_evenSubset]

/-! ### CFI graphs `X(G)` and `X̃(G)` (Section 2.3, Definitions 11 & 12) -/

/-- Edges of `G` incident with vertex `v` (`E_G(v)` in Section 2.2). -/
abbrev IncEdge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  { e : Sym2 V // e ∈ G.edgeFinset ∧ v ∈ e }

/-- Vertices of the CFI graph `X(G)` and twisted CFI graph `X̃(G)` (Definitions 11 & 12). -/
inductive CFIVertex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _
  /-- Port vertex `a_e^v`. -/
  | a (v : V) (e : IncEdge G v)
  /-- Port vertex `b_e^v`. -/
  | b (v : V) (e : IncEdge G v)
  /-- Middle vertex `m_S^v` for an even subset `S ⊆ E_G(v)`. -/
  | m (v : V) (S : EvenSubset (IncEdge G v))
  deriving DecidableEq

/-- `CFIVertex G` is finite for finite `V`. -/
instance instFintypeCFIVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fintype (CFIVertex G) :=
  Fintype.ofEquiv
    (((v : V) × IncEdge G v) ⊕ ((v : V) × IncEdge G v) ⊕
      ((v : V) × EvenSubset (IncEdge G v)))
    { toFun
        | .inl ⟨v, e⟩ => .a v e
        | .inr (.inl ⟨v, e⟩) => .b v e
        | .inr (.inr ⟨v, S⟩) => .m v S
      invFun
        | .a v e => .inl ⟨v, e⟩
        | .b v e => .inr (.inl ⟨v, e⟩)
        | .m v S => .inr (.inr ⟨v, S⟩)
      left_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Vertex colors of `X(G)` and `X̃(G)`. -/
inductive CFIColor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _
  /-- Color `c_e^v` shared by `a_e^v` and `b_e^v`. -/
  | pair (v : V) (e : IncEdge G v)
  /-- Color `m^v` shared by all middle vertices of gadget `v`. -/
  | mid (v : V)
  deriving DecidableEq

/-- Adjacency of the CFI graph over `G` with edge twist function `twist : Sym2 V → Bool`. -/
@[expose]
def cfiAdj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) : CFIVertex G → CFIVertex G → Prop
  | .m v S, .a v' e => ∃ h : v' = v, h ▸ e ∈ S.1
  | .a v' e, .m v S => ∃ h : v' = v, h ▸ e ∈ S.1
  | .m v S, .b v' e => ∃ h : v' = v, h ▸ e ∉ S.1
  | .b v' e, .m v S => ∃ h : v' = v, h ▸ e ∉ S.1
  | .a u eu, .a v ev => u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false
  | .b u eu, .b v ev => u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false
  | .a u eu, .b v ev => u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true
  | .b u eu, .a v ev => u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true
  | .m _ _, .m _ _ => False

/-- Decidability of `cfiAdj`. -/
instance instDecidableRelCfiAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (twist : Sym2 V → Bool) :
    DecidableRel (cfiAdj G twist) := fun x y =>
  match x, y with
  | .m v S, .a v' e => inferInstanceAs (Decidable (∃ h : v' = v, h ▸ e ∈ S.1))
  | .a v' e, .m v S => inferInstanceAs (Decidable (∃ h : v' = v, h ▸ e ∈ S.1))
  | .m v S, .b v' e => inferInstanceAs (Decidable (∃ h : v' = v, h ▸ e ∉ S.1))
  | .b v' e, .m v S => inferInstanceAs (Decidable (∃ h : v' = v, h ▸ e ∉ S.1))
  | .a u eu, .a v ev => inferInstanceAs (Decidable (u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false))
  | .b u eu, .b v ev => inferInstanceAs (Decidable (u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false))
  | .a u eu, .b v ev => inferInstanceAs (Decidable (u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true))
  | .b u eu, .a v ev => inferInstanceAs (Decidable (u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true))
  | .m _ _, .m _ _ => isFalse id

/-- CFI graph over `G` with twist indicators `twist : Sym2 V → Bool`. -/
def cfiGraphWithTwist {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) : ColoredGraph (CFIVertex G) (CFIColor G) where
  graph :=
    { Adj := cfiAdj G twist
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp only [cfiAdj] at h ⊢
        all_goals first
          | exact h
          | exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
      loopless := ⟨fun x h => by
        cases x <;> simp only [cfiAdj] at h
        · exact h.1 rfl
        · exact h.1 rfl⟩ }
  color
    | .a v e => .pair v e
    | .b v e => .pair v e
    | .m v _ => .mid v

/-- The untwisted CFI graph `X(G)` (Definition 11). -/
def cfiGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ColoredGraph (CFIVertex G) (CFIColor G) :=
  cfiGraphWithTwist G (fun _ => false)

/-- The twisted CFI graph `X̃(G)` obtained by twisting edge `e₀` (Definition 12). -/
def twistedCfiGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e₀ : Sym2 V) : ColoredGraph (CFIVertex G) (CFIColor G) :=
  cfiGraphWithTwist G (fun e => decide (e = e₀))

/-- Adjacency in `cfiGraphWithTwist` agrees with `cfiAdj`. -/
theorem cfiGraphWithTwist_adj_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (x y : CFIVertex G) :
    (cfiGraphWithTwist G twist).graph.Adj x y ↔ cfiAdj G twist x y := by
  rfl

/-- Decidability of adjacency in `cfiGraphWithTwist`. -/
instance instDecidableRelCfiGraphWithTwist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (twist : Sym2 V → Bool) :
    DecidableRel (cfiGraphWithTwist G twist).graph.Adj :=
  fun x y =>
    @decidable_of_iff _ _ (cfiGraphWithTwist_adj_iff G twist x y).symm
      (instDecidableRelCfiAdj G twist x y)

/-- `cfiGraph` adjacency equals `cfiGraphWithTwist (fun _ ↦ false)` adjacency. -/
@[simp]
theorem cfiGraph_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : CFIVertex G) :
    (cfiGraph G).graph.Adj x y ↔ (cfiGraphWithTwist G (fun _ => false)).graph.Adj x y := by rfl

/-- `twistedCfiGraph` adjacency equals `cfiGraphWithTwist (fun e ↦ decide (e = e₀))` adjacency. -/
@[simp]
theorem twistedCfiGraph_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e₀ : Sym2 V) (x y : CFIVertex G) :
    (twistedCfiGraph G e₀).graph.Adj x y ↔
      (cfiGraphWithTwist G (fun e => decide (e = e₀))).graph.Adj x y := by rfl

/-- Decidability of adjacency in `cfiGraph`. -/
instance instDecidableRelCfiGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (cfiGraph G).graph.Adj :=
  fun x y =>
    @decidable_of_iff _ _ (cfiGraph_adj G x y).symm
      (instDecidableRelCfiGraphWithTwist G (fun _ => false) x y)

/-- Decidability of adjacency in `twistedCfiGraph`. -/
instance instDecidableRelTwistedCfiGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e₀ : Sym2 V) :
    DecidableRel (twistedCfiGraph G e₀).graph.Adj :=
  fun x y =>
    @decidable_of_iff _ _ (twistedCfiGraph_adj G e₀ x y).symm
      (instDecidableRelCfiGraphWithTwist G (fun e => decide (e = e₀)) x y)

/-- Color of `a v e` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_color_a {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (v : V) (e : IncEdge G v) :
    (cfiGraphWithTwist G twist).color (.a v e) = .pair v e := by rfl

/-- Color of `b v e` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_color_b {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (v : V) (e : IncEdge G v) :
    (cfiGraphWithTwist G twist).color (.b v e) = .pair v e := by rfl

/-- Color of `m v S` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_color_m {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (v : V) (S : EvenSubset (IncEdge G v)) :
    (cfiGraphWithTwist G twist).color (.m v S) = .mid v := by rfl

/-- Color of vertices in `cfiGraph G`. -/
@[simp]
theorem cfiGraph_color {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : CFIVertex G) :
    (cfiGraph G).color x = (cfiGraphWithTwist G (fun _ => false)).color x := by rfl

/-- Color of vertices in `twistedCfiGraph G e₀`. -/
@[simp]
theorem twistedCfiGraph_color {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e₀ : Sym2 V) (x : CFIVertex G) :
    (twistedCfiGraph G e₀).color x =
      (cfiGraphWithTwist G (fun e => decide (e = e₀))).color x := by rfl

/-- Adjacency of `m v S` and `a v e` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_m_a {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (v : V) (S : EvenSubset (IncEdge G v)) (e : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.m v S) (.a v e) ↔ e ∈ S.1 := by
  simp [cfiGraphWithTwist, cfiAdj]

/-- Adjacency of `m v S` and `b v e` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_m_b {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (v : V) (S : EvenSubset (IncEdge G v)) (e : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.m v S) (.b v e) ↔ e ∉ S.1 := by
  simp [cfiGraphWithTwist, cfiAdj]

/-- Adjacency of `a u eu` and `a v ev` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_a_a {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (u v : V) (eu : IncEdge G u) (ev : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.a u eu) (.a v ev) ↔
      u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false := by
  rfl

/-- Adjacency of `a u eu` and `b v ev` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_a_b {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (u v : V) (eu : IncEdge G u) (ev : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.a u eu) (.b v ev) ↔
      u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true := by
  rfl

/-- Adjacency of `b u eu` and `a v ev` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_b_a {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (u v : V) (eu : IncEdge G u) (ev : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.b u eu) (.a v ev) ↔
      u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = true := by
  rfl

/-- Adjacency of `b u eu` and `b v ev` in `cfiGraphWithTwist`. -/
@[simp]
theorem cfiGraphWithTwist_adj_b_b {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (u v : V) (eu : IncEdge G u) (ev : IncEdge G v) :
    (cfiGraphWithTwist G twist).graph.Adj (.b u eu) (.b v ev) ↔
      u ≠ v ∧ eu.1 = ev.1 ∧ twist eu.1 = false := by
  rfl

/-- Every Eulerian edge subset `C` of `G` (even degree at every vertex) yields an automorphism
of `cfiGraphWithTwist G twist` swapping `a_e^v ↔ b_e^v` for `e ∈ C`. -/
def cfiEulerAut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (twist : Sym2 V → Bool) (C : Finset (Sym2 V))
    (hC : ∀ v : V, Even ((Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C)).card) :
    ColoredAut (cfiGraphWithTwist G twist) where
  toIso :=
    { toFun
        | .a v e => if e.1 ∈ C then .b v e else .a v e
        | .b v e => if e.1 ∈ C then .a v e else .b v e
        | .m v S =>
          .m v (S.symmDiff ⟨(Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C), hC v⟩)
      invFun
        | .a v e => if e.1 ∈ C then .b v e else .a v e
        | .b v e => if e.1 ∈ C then .a v e else .b v e
        | .m v S =>
          .m v (S.symmDiff ⟨(Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C), hC v⟩)
      left_inv := fun x => by
        cases x with
        | a v e => by_cases h : e.1 ∈ C <;> simp [h]
        | b v e => by_cases h : e.1 ∈ C <;> simp [h]
        | m v S =>
          simp only [CFIVertex.m.injEq, heq_eq_eq, true_and]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right _ S.1)
      right_inv := fun x => by
        cases x with
        | a v e => by_cases h : e.1 ∈ C <;> simp [h]
        | b v e => by_cases h : e.1 ∈ C <;> simp [h]
        | m v S =>
          simp only [CFIVertex.m.injEq, heq_eq_eq, true_and]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right _ S.1)
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;> simp only [cfiGraphWithTwist, cfiAdj, Equiv.coe_fn_mk]
        all_goals first
          | (rename_i u eu v ev; by_cases h1 : eu.1 ∈ C <;> by_cases h2 : ev.1 ∈ C <;>
              simp only [h1, h2, ↓reduceIte] <;>
              exact ⟨fun ⟨hne, heq, ht⟩ => by rw [heq] at h1; simp_all,
                fun ⟨hne, heq, ht⟩ => by rw [heq] at h1; simp_all⟩)
          | (rename_i u eu v S; by_cases h1 : eu.1 ∈ C <;> simp only [h1, ↓reduceIte] <;>
              exact ⟨fun ⟨h, hm⟩ => by
                  cases h; refine ⟨rfl, ?_⟩; simp [Finset.mem_symmDiff, h1] at hm ⊢; tauto,
                fun ⟨h, hm⟩ => by
                  cases h; refine ⟨rfl, ?_⟩; simp [Finset.mem_symmDiff, h1] at hm ⊢; tauto⟩)
          | (rename_i v S u eu; by_cases h1 : eu.1 ∈ C <;> simp only [h1, ↓reduceIte] <;>
              exact ⟨fun ⟨h, hm⟩ => by
                  cases h; refine ⟨rfl, ?_⟩; simp [Finset.mem_symmDiff, h1] at hm ⊢; tauto,
                fun ⟨h, hm⟩ => by
                  cases h; refine ⟨rfl, ?_⟩; simp [Finset.mem_symmDiff, h1] at hm ⊢; tauto⟩) }
  map_color := fun x => by
    cases x with
    | a v e =>
      change (cfiGraphWithTwist G twist).color (if e.1 ∈ C then .b v e else .a v e) = .pair v e
      split_ifs <;> rfl
    | b v e =>
      change (cfiGraphWithTwist G twist).color (if e.1 ∈ C then .a v e else .b v e) = .pair v e
      split_ifs <;> rfl
    | m v S => rfl

/-- Evaluation of `cfiEulerAut` on `.a v e`. -/
@[simp]
theorem cfiEulerAut_apply_a {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (twist : Sym2 V → Bool) (C : Finset (Sym2 V))
    (hC : ∀ v : V, Even ((Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C)).card)
    (v : V) (e : IncEdge G v) :
    (cfiEulerAut G twist C hC).toIso (.a v e) = if e.1 ∈ C then .b v e else .a v e := by
  rfl

/-- Evaluation of `cfiEulerAut` on `.b v e`. -/
@[simp]
theorem cfiEulerAut_apply_b {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (twist : Sym2 V → Bool) (C : Finset (Sym2 V))
    (hC : ∀ v : V, Even ((Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C)).card)
    (v : V) (e : IncEdge G v) :
    (cfiEulerAut G twist C hC).toIso (.b v e) = if e.1 ∈ C then .a v e else .b v e := by
  rfl

/-- For any graph `G` with an edge `e₀`, `X(G)` and `X̃(G)` are non-isomorphic colored graphs
(Section 2.3, [4, Lemma 6.2]). -/
theorem isEmpty_coloredIso_cfi_twisted {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    IsEmpty (ColoredIso (cfiGraph G) (twistedCfiGraph G e₀)) := by
  refine ⟨fun φ => ?_⟩
  let s : (v : V) → IncEdge G v → ZMod 2 :=
    fun v e => if φ.toIso (.a v e) = .b v e then 1 else 0
  have hpair : ∀ (v : V) (e : IncEdge G v),
      φ.toIso (.a v e) = .a v e ∨ φ.toIso (.a v e) = .b v e := by
    intro v e
    have hcol := φ.map_color (.a v e)
    cases h : φ.toIso (.a v e) with
    | a v' e' =>
      rw [h] at hcol
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
        CFIColor.pair.injEq] at hcol
      rcases hcol with ⟨rfl, heq⟩
      have he' : e' = e := eq_of_heq heq
      exact Or.inl (by rw [he'])
    | b v' e' =>
      rw [h] at hcol
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
        cfiGraphWithTwist_color_b, CFIColor.pair.injEq] at hcol
      rcases hcol with ⟨rfl, heq⟩
      have he' : e' = e := eq_of_heq heq
      exact Or.inr (by rw [he'])
    | m v' S' =>
      rw [h] at hcol
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
        cfiGraphWithTwist_color_m] at hcol
      cases hcol
  have hvsum : ∀ v : V, ∑ e : IncEdge G v, s v e = 0 := by
    intro v
    have hcm := φ.map_color (.m v (.empty _))
    cases h : φ.toIso (.m v (.empty _)) with
    | a v' e' =>
      rw [h] at hcm
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
        cfiGraphWithTwist_color_m] at hcm
      cases hcm
    | b v' e' =>
      rw [h] at hcm
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_b,
        cfiGraphWithTwist_color_m] at hcm
      cases hcm
    | m v' T =>
      rw [h] at hcm
      simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_m,
        CFIColor.mid.injEq] at hcm
      cases hcm
      have hs_eq : ∀ e : IncEdge G v, s v e = if e ∈ T.1 then 1 else 0 := by
        intro e
        have hadj := φ.toIso.map_rel_iff (a := .m v (.empty _)) (b := .a v e)
        rw [h] at hadj
        have hempty : ¬ (cfiGraph G).graph.Adj (.m v (.empty _)) (.a v e) := by
          simp
        rcases hpair v e with ha | hb
        · rw [ha] at hadj
          have hnot : e ∉ T.1 := fun he => hempty (hadj.1 (by simpa using he))
          simp [s, ha, hnot]
        · rw [hb] at hadj
          have hmem : e ∈ T.1 := by
            by_contra hnot
            exact hempty (hadj.1 (by simpa using hnot))
          simp [s, hb, hmem]
      simp_rw [hs_eq]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun e : IncEdge G v => e ∈ T.1)).card = T.1.card := by
        congr 1
        ext e
        simp
      rw [hcard]
      obtain ⟨k, hk⟩ := T.2
      rw [hk, Nat.cast_add]
      exact CharTwo.add_self_eq_zero _
  have htotal_zero : ∑ v : V, ∑ e : IncEdge G v, s v e = 0 := by
    simp [hvsum]
  have hedge : ∀ (e : Sym2 V) (he : e ∈ G.edgeFinset) (u v : V) (huv : u ≠ v) (heuv : e = s(u, v)),
      s u ⟨e, he, heuv ▸ Sym2.mem_mk_left u v⟩ + s v ⟨e, he, heuv ▸ Sym2.mem_mk_right u v⟩ =
        if e = e₀ then 1 else 0 := by
    intro e he u v huv heuv
    set eu : IncEdge G u := ⟨e, he, heuv ▸ Sym2.mem_mk_left u v⟩
    set ev : IncEdge G v := ⟨e, he, heuv ▸ Sym2.mem_mk_right u v⟩
    have hadj_base : (cfiGraph G).graph.Adj (.a u eu) (.a v ev) := ⟨huv, rfl, rfl⟩
    have hadj_img : (twistedCfiGraph G e₀).graph.Adj (φ.toIso (.a u eu)) (φ.toIso (.a v ev)) :=
      φ.toIso.map_rel_iff.2 hadj_base
    rcases hpair u eu with hu | hu <;> rcases hpair v ev with hv | hv <;>
      rw [hu, hv] at hadj_img
    · rw [twistedCfiGraph_adj, cfiGraphWithTwist_adj_a_a] at hadj_img
      have hne : e ≠ e₀ := by simpa [eu] using hadj_img.2.2
      simp [s, hu, hv, hne]
    · rw [twistedCfiGraph_adj, cfiGraphWithTwist_adj_a_b] at hadj_img
      have heq : e = e₀ := by simpa [eu] using hadj_img.2.2
      simp [s, hu, hv, heq]
    · rw [twistedCfiGraph_adj, cfiGraphWithTwist_adj_b_a] at hadj_img
      have heq : e = e₀ := by simpa [eu] using hadj_img.2.2
      simp [s, hu, hv, heq]
    · rw [twistedCfiGraph_adj, cfiGraphWithTwist_adj_b_b] at hadj_img
      have hne : e ≠ e₀ := by simpa [eu] using hadj_img.2.2
      simp only [s, hu, hv, ↓reduceIte, hne]
      exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  have hdouble :
      ∑ v : V, ∑ e : IncEdge G v, s v e =
        ∑ e ∈ G.edgeFinset, if e = e₀ then (1 : ZMod 2) else 0 := by
    let term : V → Sym2 V → ZMod 2 :=
      fun v e => if h : e ∈ G.edgeFinset ∧ v ∈ e then s v ⟨e, h⟩ else 0
    have h1 : ∑ v : V, ∑ e : IncEdge G v, s v e =
        ∑ v : V, ∑ e ∈ G.edgeFinset, term v e := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_subset (Finset.filter_subset (fun e : Sym2 V => v ∈ e) G.edgeFinset)]
      · refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _
          exact Finset.mem_filter.2 ⟨e.2.1, e.2.2⟩
        · intro e₁ _ e₂ _ h
          exact Subtype.ext h
        · intro e he
          obtain ⟨heG, hve⟩ := Finset.mem_filter.1 he
          exact ⟨⟨e, heG, hve⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          dsimp only [term]
          rw [dite_eq_left e.2]
      · intro e he hnot
        have hv : v ∉ e := fun hv => hnot (Finset.mem_filter.2 ⟨he, hv⟩)
        simp [term, hv]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj_uv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have huv : u ≠ v := G.ne_of_adj hadj_uv
      have hsum2 : ∑ w : V, term w s(u, v) =
          s u ⟨s(u, v), he, Sym2.mem_mk_left u v⟩ + s v ⟨s(u, v), he, Sym2.mem_mk_right u v⟩ := by
        rw [← Finset.sum_subset (s₁ := {u, v}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair huv]
          simp [term, hadj_uv]
        · intro w _ hw
          have hnot : w ∉ s(u, v) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            simpa [Sym2.mem_iff] using hw
          simp [term, hnot]
      rw [hsum2]
      exact hedge s(u, v) he u v huv rfl
  rw [hdouble, Finset.sum_ite_eq' G.edgeFinset e₀] at htotal_zero
  simp [he₀] at htotal_zero

/-! ### Multipede graphs `MP(G)` (Section 2.4, Definition 14) -/

/-- Bipartite graph `G = (V, W, E)` viewed as a `SimpleGraph (V ⊕ W)`. -/
def bipartiteSimpleGraph {V W : Type*} (adj : V → W → Prop) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl v, .inr w => adj v w
    | .inr w, .inl v => adj v w
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Adjacency in `bipartiteSimpleGraph adj` from `V` to `W`. -/
@[simp]
theorem bipartiteSimpleGraph_adj_inl_inr {V W : Type*} (adj : V → W → Prop) (v : V) (w : W) :
    (bipartiteSimpleGraph adj).Adj (.inl v) (.inr w) ↔ adj v w := by rfl

/-- Adjacency in `bipartiteSimpleGraph adj` from `W` to `V`. -/
@[simp]
theorem bipartiteSimpleGraph_adj_inr_inl {V W : Type*} (adj : V → W → Prop) (w : W) (v : V) :
    (bipartiteSimpleGraph adj).Adj (.inr w) (.inl v) ↔ adj v w := by rfl

/-- The incidence matrix `M(G) ∈ 𝔽₂^{V × W}` of a bipartite graph (Section 2.4). -/
def bipartiteMatrix {V W : Type*} (adj : V → W → Prop) [DecidableRel adj] : Matrix V W (ZMod 2) :=
  Matrix.of fun v w => if adj v w then 1 else 0

/-- Entrywise evaluation of `bipartiteMatrix adj`. -/
@[simp]
theorem bipartiteMatrix_apply {V W : Type*} (adj : V → W → Prop) [DecidableRel adj] (v : V)
    (w : W) : bipartiteMatrix adj v w = if adj v w then 1 else 0 := by rfl

/-- Vertices of the multipede graph `MP(G)` (Definition 14). -/
inductive MultipedeVertex {V W : Type*} (adj : V → W → Prop) : Type _
  /-- Foot vertex `a_w` for `w ∈ W`. -/
  | a (w : W)
  /-- Foot vertex `b_w` for `w ∈ W`. -/
  | b (w : W)
  /-- Middle vertex `m_S^v` for `v ∈ V` and even `S ⊆ N_G(v)`. -/
  | m (v : V) (S : EvenSubset { w : W // adj v w })
  deriving DecidableEq

/-- `MultipedeVertex adj` is finite for finite `V, W`. -/
instance instFintypeMultipedeVertex {V W : Type*} [Fintype V] [Fintype W]
    (adj : V → W → Prop) [DecidableRel adj] : Fintype (MultipedeVertex adj) :=
  Fintype.ofEquiv
    (W ⊕ W ⊕ ((v : V) × EvenSubset { w : W // adj v w }))
    { toFun
        | .inl w => .a w
        | .inr (.inl w) => .b w
        | .inr (.inr ⟨v, S⟩) => .m v S
      invFun
        | .a w => .inl w
        | .b w => .inr (.inl w)
        | .m v S => .inr (.inr ⟨v, S⟩)
      left_inv x := by rcases x with _ | _ | ⟨_, _⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Vertex colors of `MP(G)` (Definition 14). -/
inductive MultipedeColor (V W : Type*) : Type _
  /-- Color `c_w` shared by foot pair `a_w, b_w`. -/
  | foot (w : W)
  /-- Color `m^v` shared by all middle vertices of gadget `v`. -/
  | mid (v : V)
  deriving DecidableEq

/-- Adjacency predicate of `MP(G)` (Definition 14). -/
@[expose]
def multipedeAdj {V W : Type*} (adj : V → W → Prop) :
    MultipedeVertex adj → MultipedeVertex adj → Prop
  | .m v S, .a w => ∃ h : adj v w, ⟨w, h⟩ ∈ S.1
  | .a w, .m v S => ∃ h : adj v w, ⟨w, h⟩ ∈ S.1
  | .m v S, .b w => ∃ h : adj v w, ⟨w, h⟩ ∉ S.1
  | .b w, .m v S => ∃ h : adj v w, ⟨w, h⟩ ∉ S.1
  | _, _ => False

/-- Decidability of `multipedeAdj`. -/
instance instDecidableRelMultipedeAdj {V W : Type*} [DecidableEq W]
    (adj : V → W → Prop) [DecidableRel adj] : DecidableRel (multipedeAdj adj) := fun x y =>
  match x, y with
  | .m v S, .a w => inferInstanceAs (Decidable (∃ h : adj v w, ⟨w, h⟩ ∈ S.1))
  | .a w, .m v S => inferInstanceAs (Decidable (∃ h : adj v w, ⟨w, h⟩ ∈ S.1))
  | .m v S, .b w => inferInstanceAs (Decidable (∃ h : adj v w, ⟨w, h⟩ ∉ S.1))
  | .b w, .m v S => inferInstanceAs (Decidable (∃ h : adj v w, ⟨w, h⟩ ∉ S.1))
  | .a _, .a _ => isFalse id
  | .a _, .b _ => isFalse id
  | .b _, .a _ => isFalse id
  | .b _, .b _ => isFalse id
  | .m _ _, .m _ _ => isFalse id

/-- The multipede graph `MP(G)` as a colored simple graph (Definition 14). -/
def multipedeGraph {V W : Type*} (adj : V → W → Prop) :
    ColoredGraph (MultipedeVertex adj) (MultipedeColor V W) where
  graph :=
    { Adj := multipedeAdj adj
      symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h => by cases x <;> exact h⟩ }
  color
    | .a w => .foot w
    | .b w => .foot w
    | .m v _ => .mid v

/-- Adjacency in `multipedeGraph` agrees with `multipedeAdj`. -/
theorem multipedeGraph_adj_iff {V W : Type*} (adj : V → W → Prop)
    (x y : MultipedeVertex adj) :
    (multipedeGraph adj).graph.Adj x y ↔ multipedeAdj adj x y := by
  rfl

/-- Decidability of adjacency in `multipedeGraph`. -/
instance instDecidableRelMultipedeGraph {V W : Type*} [DecidableEq W]
    (adj : V → W → Prop) [DecidableRel adj] :
    DecidableRel (multipedeGraph adj).graph.Adj :=
  fun x y =>
    @decidable_of_iff _ _ (multipedeGraph_adj_iff adj x y).symm
      (instDecidableRelMultipedeAdj adj x y)

/-- Color of `.a w` in `multipedeGraph`. -/
@[simp]
theorem multipedeGraph_color_a {V W : Type*} (adj : V → W → Prop) (w : W) :
    (multipedeGraph adj).color (.a w) = .foot w := by rfl

/-- Color of `.b w` in `multipedeGraph`. -/
@[simp]
theorem multipedeGraph_color_b {V W : Type*} (adj : V → W → Prop) (w : W) :
    (multipedeGraph adj).color (.b w) = .foot w := by rfl

/-- Color of `.m v S` in `multipedeGraph`. -/
@[simp]
theorem multipedeGraph_color_m {V W : Type*} (adj : V → W → Prop) (v : V)
    (S : EvenSubset { w : W // adj v w }) :
    (multipedeGraph adj).color (.m v S) = .mid v := by rfl

/-- Adjacency of `.m v S` and `.a w` in `multipedeGraph`. -/
@[simp]
theorem multipedeGraph_adj_m_a {V W : Type*} (adj : V → W → Prop) (v : V)
    (S : EvenSubset { w : W // adj v w }) (w : W) :
    (multipedeGraph adj).graph.Adj (.m v S) (.a w) ↔ ∃ h : adj v w, ⟨w, h⟩ ∈ S.1 := by rfl

/-- Adjacency of `.m v S` and `.b w` in `multipedeGraph`. -/
@[simp]
theorem multipedeGraph_adj_m_b {V W : Type*} (adj : V → W → Prop) (v : V)
    (S : EvenSubset { w : W // adj v w }) (w : W) :
    (multipedeGraph adj).graph.Adj (.m v S) (.b w) ↔ ∃ h : adj v w, ⟨w, h⟩ ∉ S.1 := by rfl

/-- Helper: `(bipartiteMatrix adj *ᵥ y) v = 0` iff the support of `y` on `N_G(v)` has even
cardinality. -/
theorem bipartiteMatrix_mulVec_eq_zero_iff {V W : Type*} [Fintype W]
    (adj : V → W → Prop) [DecidableRel adj] (y : W → ZMod 2) (v : V) :
    (bipartiteMatrix adj *ᵥ y) v = 0 ↔
      Even ((Finset.univ : Finset { w : W // adj v w }).filter (fun w => y w.1 = 1)).card := by
  have hsum : (bipartiteMatrix adj *ᵥ y) v =
      (((Finset.univ : Finset { w : W // adj v w }).filter
        (fun w => y w.1 = 1)).card : ZMod 2) := by
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ w : W, bipartiteMatrix adj v w * y w =
        ∑ w : W, if adj v w ∧ y w = 1 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [bipartiteMatrix, Matrix.of_apply]
      by_cases hadj : adj v w
      · have hy : y w = 0 ∨ y w = 1 := by
          generalize y w = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hy with h0 | h1
        · simp [hadj, h0]
        · simp [hadj, h1]
      · simp [hadj]
    rw [h1, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.1 hw).2.1⟩) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.2⟩
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro w hw
      exact ⟨w.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.1 hw).2⟩, rfl⟩
  rw [hsum, ZMod.natCast_eq_zero_iff_even]

/-- Automorphism of `MP(G)` constructed from a vector `y ∈ ker(M(G))` (Section 2.4). -/
def multipedeAutOfKer {V W : Type*} [Fintype W] [DecidableEq W]
    (adj : V → W → Prop) [DecidableRel adj]
    (y : W → ZMod 2) (hy : bipartiteMatrix adj *ᵥ y = 0) :
    ColoredAut (multipedeGraph adj) where
  toIso :=
    { toFun
        | .a w => if y w = 1 then .b w else .a w
        | .b w => if y w = 1 then .a w else .b w
        | .m v S =>
          .m v (S.symmDiff ⟨(Finset.univ.filter (fun w : { w : W // adj v w } => y w.1 = 1)),
            (bipartiteMatrix_mulVec_eq_zero_iff adj y v).1 (congrFun hy v)⟩)
      invFun
        | .a w => if y w = 1 then .b w else .a w
        | .b w => if y w = 1 then .a w else .b w
        | .m v S =>
          .m v (S.symmDiff ⟨(Finset.univ.filter (fun w : { w : W // adj v w } => y w.1 = 1)),
            (bipartiteMatrix_mulVec_eq_zero_iff adj y v).1 (congrFun hy v)⟩)
      left_inv := fun x => by
        cases x with
        | a w => by_cases h : y w = 1 <;> simp [h]
        | b w => by_cases h : y w = 1 <;> simp [h]
        | m v S =>
          simp only [MultipedeVertex.m.injEq, heq_eq_eq, true_and]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right _ S.1)
      right_inv := fun x => by
        cases x with
        | a w => by_cases h : y w = 1 <;> simp [h]
        | b w => by_cases h : y w = 1 <;> simp [h]
        | m v S =>
          simp only [MultipedeVertex.m.injEq, heq_eq_eq, true_and]
          exact Subtype.ext (symmDiff_symmDiff_cancel_right _ S.1)
      map_rel_iff' := by
        intro x yv
        cases x <;> cases yv <;> simp only [multipedeGraph, multipedeAdj, Equiv.coe_fn_mk]
        all_goals first
          | (rename_i w₁ w₂; by_cases h1 : y w₁ = 1 <;> by_cases h2 : y w₂ = 1 <;> simp [h1, h2])
          | (rename_i w v S; by_cases hw : y w = 1 <;>
              simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff])
          | (rename_i v S w; by_cases hw : y w = 1 <;>
              simp [hw, EvenSubset.val_symmDiff, Finset.mem_symmDiff]) }
  map_color := fun x => by
    cases x with
    | a w =>
      change (multipedeGraph adj).color (if y w = 1 then .b w else .a w) = .foot w
      split_ifs <;> rfl
    | b w =>
      change (multipedeGraph adj).color (if y w = 1 then .a w else .b w) = .foot w
      split_ifs <;> rfl
    | m v S => rfl

/-- Automorphisms of `MP(G)` are in bijection with `ker(M(G))` over `ZMod 2` (Section 2.4). -/
def multipedeAutEquiv {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    (adj : V → W → Prop) [DecidableRel adj] :
    ColoredAut (multipedeGraph adj) ≃ { y : W → ZMod 2 // bipartiteMatrix adj *ᵥ y = 0 } where
  toFun φ :=
    ⟨fun w => if φ.toIso (.a w) = .b w then 1 else 0, by
      ext v
      rw [Pi.zero_apply, bipartiteMatrix_mulVec_eq_zero_iff]
      have hcm := φ.map_color (.m v (.empty _))
      cases h : φ.toIso (.m v (.empty _)) with
      | a w =>
        rw [h] at hcm
        simp only [multipedeGraph_color_a, multipedeGraph_color_m] at hcm
        cases hcm
      | b w =>
        rw [h] at hcm
        simp only [multipedeGraph_color_b, multipedeGraph_color_m] at hcm
        cases hcm
      | m v' T =>
        rw [h] at hcm
        simp only [multipedeGraph_color_m, MultipedeColor.mid.injEq] at hcm
        cases hcm
        have hflt : Finset.univ.filter (fun w : { w : W // adj v w } =>
            (if φ.toIso (.a w.1) = .b w.1 then (1 : ZMod 2) else 0) = 1) = T.1 := by
          ext ⟨w, hw⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff,
            zero_ne_one, imp_false, not_not]
          have hca := φ.map_color (.a w)
          have hadj := φ.toIso.map_rel_iff (a := .m v (.empty _)) (b := .a w)
          rw [h] at hadj
          have hempty : ¬ (multipedeGraph adj).graph.Adj (.m v (.empty _)) (.a w) := by
            simp
          cases ha : φ.toIso (.a w) with
          | a w' =>
            rw [ha] at hca hadj
            simp only [multipedeGraph_color_a, MultipedeColor.foot.injEq] at hca
            cases hca
            have hnot : (⟨w, hw⟩ : { w : W // adj v w }) ∉ T.1 :=
              fun hm => hempty (hadj.1 ⟨hw, hm⟩)
            simp [hnot]
          | b w' =>
            rw [ha] at hca hadj
            simp only [multipedeGraph_color_a, multipedeGraph_color_b,
              MultipedeColor.foot.injEq] at hca
            cases hca
            have hmem : (⟨w, hw⟩ : { w : W // adj v w }) ∈ T.1 := by
              by_contra hnot
              exact hempty (hadj.1 ⟨hw, hnot⟩)
            simp [hmem]
          | m _ _ =>
            rw [ha] at hca
            simp only [multipedeGraph_color_a, multipedeGraph_color_m] at hca
            cases hca
        rw [hflt]
        exact T.2⟩
  invFun y := multipedeAutOfKer adj y.1 y.2
  left_inv φ := by
    let y : W → ZMod 2 := fun w => if φ.toIso (.a w) = .b w then 1 else 0
    have hpair : ∀ w : W,
        (φ.toIso (.a w) = .a w ∧ φ.toIso (.b w) = .b w) ∨
        (φ.toIso (.a w) = .b w ∧ φ.toIso (.b w) = .a w) := by
      intro w
      have hca := φ.map_color (.a w)
      have hcb := φ.map_color (.b w)
      have hne : φ.toIso (.a w) ≠ φ.toIso (.b w) := fun h => by
        have := φ.toIso.injective h
        cases this
      cases ha : φ.toIso (.a w) <;> cases hb : φ.toIso (.b w) <;>
        (rw [ha] at hca hne; rw [hb] at hcb hne; dsimp [multipedeGraph] at hca hcb)
      · cases hca; cases hcb; exact (hne rfl).elim
      · cases hca; cases hcb; exact Or.inl ⟨rfl, rfl⟩
      · cases hcb
      · cases hca; cases hcb; exact Or.inr ⟨rfl, rfl⟩
      · cases hca; cases hcb; exact (hne rfl).elim
      · cases hcb
      · cases hca
      · cases hca
      · cases hca
    have ha_eq : ∀ w : W, φ.toIso (.a w) = if y w = 1 then .b w else .a w := by
      intro w
      rcases hpair w with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [y, ha]
    have hb_eq : ∀ w : W, φ.toIso (.b w) = if y w = 1 then .a w else .b w := by
      intro w
      rcases hpair w with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [y, ha, hb]
    apply ColoredIso.ext
    apply RelIso.ext
    intro x
    cases x with
    | a w => exact (ha_eq w).symm
    | b w => exact (hb_eq w).symm
    | m v S =>
      have hcm := φ.map_color (.m v S)
      cases hS : φ.toIso (.m v S) with
      | a _ =>
        rw [hS] at hcm
        simp only [multipedeGraph_color_a, multipedeGraph_color_m] at hcm
        cases hcm
      | b _ =>
        rw [hS] at hcm
        simp only [multipedeGraph_color_b, multipedeGraph_color_m] at hcm
        cases hcm
      | m v' S' =>
        rw [hS] at hcm
        simp only [multipedeGraph_color_m, MultipedeColor.mid.injEq] at hcm
        cases hcm
        simp only [multipedeAutOfKer, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
          MultipedeVertex.m.injEq, heq_eq_eq, true_and]
        apply Subtype.ext
        ext ⟨w, hw⟩
        have hadj := φ.toIso.map_rel_iff (a := .m v S) (b := .a w)
        rw [hS, ha_eq w] at hadj
        by_cases hy : y w = 1
        · simp only [hy, ↓reduceIte, multipedeGraph_adj_m_b, multipedeGraph_adj_m_a,
            EvenSubset.val_symmDiff, Finset.mem_symmDiff, Finset.mem_filter,
            Finset.mem_univ, true_and] at hadj ⊢
          constructor
          · rintro (⟨_, hbad⟩ | ⟨_, hnotS⟩)
            · exact (hbad hy).elim
            · by_contra hmem
              exact hnotS (hadj.1 ⟨hw, hmem⟩).2
          · intro hmem
            refine Or.inr ⟨hy, fun hSmem => ?_⟩
            exact (hadj.2 ⟨hw, hSmem⟩).2 hmem
        · simp only [hy, ↓reduceIte, multipedeGraph_adj_m_a,
            EvenSubset.val_symmDiff, Finset.mem_symmDiff, Finset.mem_filter,
            Finset.mem_univ, true_and] at hadj ⊢
          constructor
          · rintro (⟨hSmem, _⟩ | ⟨hbad, _⟩)
            · exact (hadj.2 ⟨hw, hSmem⟩).2
            · exact (hy hbad).elim
          · intro hmem
            exact Or.inl ⟨(hadj.1 ⟨hw, hmem⟩).2, hy⟩
  right_inv y := by
    apply Subtype.ext
    ext w
    dsimp only [multipedeAutOfKer, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    have hy : y.1 w = 0 ∨ y.1 w = 1 := by
      generalize y.1 w = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hy with h0 | h1
    · simp [h0]
    · simp [h1]

/-- `MP(G)` is asymmetric iff `M(G) y = 0` has only the trivial solution `y = 0` (Section 2.4). -/
theorem multipede_asymmetric_iff {V W : Type*} [Fintype W]
    (adj : V → W → Prop) [DecidableRel adj] :
    IsAsymmetric (multipedeGraph adj) ↔
      ∀ y : W → ZMod 2, bipartiteMatrix adj *ᵥ y = 0 → y = 0 := by
  classical
  rw [isAsymmetric_iff]
  constructor
  · intro hsub y hy
    have h1 : (multipedeAutEquiv adj).symm ⟨y, hy⟩ = (multipedeAutEquiv adj).symm ⟨0, by simp⟩ :=
      Subsingleton.elim _ _
    have h2 := (multipedeAutEquiv adj).symm.injective h1
    exact congrArg Subtype.val h2
  · intro hker
    refine ⟨fun φ₁ φ₂ => ?_⟩
    apply (multipedeAutEquiv adj).injective
    apply Subtype.ext
    rw [hker _ (multipedeAutEquiv adj φ₁).2, hker _ (multipedeAutEquiv adj φ₂).2]

end Papers.lipics_stacs_2021_58
