/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PositionalGame.Duration
public import PaperLib.Combinatorics.SimpleGraph.TriangleFactor

/-!
# Waiter–Client Triangle-Factor Game Board, Family, and Extremal Connected Bound

This module sets up the canonical ground board and winning family for the unbiased Waiter–Client
triangle-factor game played on the edges of the complete graph $K_n$, and links the canonical
connected triangle-factor edge-count inequality and rigidity theorem from
`PaperLib.Combinatorics.SimpleGraph.TriangleFactor`.

## Main declarations

* `Papers.«arxiv-2103.00066».clientGraph`: the simple graph on `Fin n` formed by Client's claimed
  subset `S` of `(completeGraph (Fin n)).edgeSet`, with `clientGraph_def`, `clientGraph_adj`,
  `mem_edgeFinset_clientGraph_iff`, `clientGraph_edgeFinset`, `card_edgeFinset_clientGraph`,
  `clientGraph_empty`, `clientGraph_insert`, and `clientGraph_mono`.
* `Papers.«arxiv-2103.00066».triangleFactorFamily`: the winning family of edge sets `S` whose
  `clientGraph S` contains a $K_3$-factor (`SimpleGraph.HasTriangleFactor`), with
  `triangleFactorFamily_def`, `mem_triangleFactorFamily_iff`, `isUpperSet_triangleFactorFamily`,
  `empty_notMem_triangleFactorFamily`, `univ_mem_triangleFactorFamily`,
  `isNontrivialUpperSet_triangleFactorFamily`, `three_dvd_of_mem_triangleFactorFamily`, and
  `pickerWins_triangleFactorFamily_three_dvd`.
* `Papers.«arxiv-2103.00066».triangleFactor_minEdges_and_cycles`: connected graphs with a triangle
  factor satisfy $4 |V(G)| \le 3 |E(G)| + 3$, and at equality the triangle factor is unique and
  its triangles are the only simple cycles of $G$.

## Source correspondence

Corresponds to Section 1 (setup) and Section 2 of `finalversion.tex`:

* Abstract & Section 1 (lines 76–98): `Papers.«arxiv-2103.00066».clientGraph`,
  `Papers.«arxiv-2103.00066».triangleFactorFamily`.
* Observation 2.1 (lines 123–125):
  `Papers.«arxiv-2103.00066».triangleFactor_minEdges_and_cycles`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### Client's Graph and Triangle-Factor Winning Family -/

section BoardAndFamily

variable {n : ℕ}

/-- The simple graph on `Fin n` whose edges are Client's claimed subset `S` of the edge set of
the complete graph `K_n`. -/
def clientGraph (S : Finset (completeGraph (Fin n)).edgeSet) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (S.image Subtype.val : Set (Sym2 (Fin n)))

/-- Decidable adjacency relation for `Papers.«arxiv-2103.00066».clientGraph`. -/
instance (S : Finset (completeGraph (Fin n)).edgeSet) : DecidableRel (clientGraph S).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ∈ S.image Subtype.val) (by
    simp only [clientGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_comm])

/-- Definitional expansion of `Papers.«arxiv-2103.00066».clientGraph`. -/
theorem clientGraph_def (S : Finset (completeGraph (Fin n)).edgeSet) :
    clientGraph S = SimpleGraph.fromEdgeSet (S.image Subtype.val : Set (Sym2 (Fin n))) := rfl

/-- Adjacency characterization for `Papers.«arxiv-2103.00066».clientGraph`. -/
@[simp, grind =]
theorem clientGraph_adj (S : Finset (completeGraph (Fin n)).edgeSet) (u v : Fin n) :
    (clientGraph S).Adj u v ↔ ∃ e ∈ S, e.1 = s(u, v) := by
  simp only [clientGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, hes⟩, _⟩
    exact ⟨e, he, hes⟩
  · rintro ⟨e, he, hes⟩
    have hne : u ≠ v := by
      have hnd : ¬e.1.IsDiag := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e.2
      rwa [hes, Sym2.mk_isDiag_iff] at hnd
    exact ⟨⟨e, he, hes⟩, hne⟩

/-- Edge-finset membership in `Papers.«arxiv-2103.00066».clientGraph`. -/
theorem mem_edgeFinset_clientGraph_iff (S : Finset (completeGraph (Fin n)).edgeSet)
    (e : Sym2 (Fin n)) :
    e ∈ (clientGraph S).edgeFinset ↔ ∃ e' ∈ S, e'.1 = e := by
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset]
  exact clientGraph_adj S u v

/-- The edge finset of `clientGraph S` equals `S.image Subtype.val`. -/
theorem clientGraph_edgeFinset (S : Finset (completeGraph (Fin n)).edgeSet) :
    (clientGraph S).edgeFinset = S.image Subtype.val := by
  ext e
  rw [mem_edgeFinset_clientGraph_iff, Finset.mem_image]

/-- The number of edges in `clientGraph S` equals `S.card`. -/
@[simp]
theorem card_edgeFinset_clientGraph (S : Finset (completeGraph (Fin n)).edgeSet) :
    (clientGraph S).edgeFinset.card = S.card := by
  rw [clientGraph_edgeFinset, Finset.card_image_of_injective S Subtype.val_injective]

/-- The empty edge subset produces the edgeless graph `⊥` on `Fin n`. -/
@[simp]
theorem clientGraph_empty : clientGraph (∅ : Finset (completeGraph (Fin n)).edgeSet) = ⊥ := by
  ext u v
  simp

/-- Inserting an edge `e` into `S` adjoins `e.1` to `clientGraph S`. -/
@[simp]
theorem clientGraph_insert (e : (completeGraph (Fin n)).edgeSet)
    (S : Finset (completeGraph (Fin n)).edgeSet) :
    clientGraph (insert e S) =
      clientGraph S ⊔ SimpleGraph.fromEdgeSet ({e.1} : Set (Sym2 (Fin n))) := by
  ext u v
  have hne_imp : e.1 = s(u, v) → u ≠ v := by
    intro hes
    have hnd : ¬e.1.IsDiag := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e.2
    rwa [hes, Sym2.mk_isDiag_iff] at hnd
  simp only [clientGraph_adj, Finset.mem_insert, exists_eq_or_imp, SimpleGraph.sup_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (he | h)
    · exact Or.inr ⟨he.symm, hne_imp he⟩
    · exact Or.inl h
  · rintro (h | ⟨h, _⟩)
    · exact Or.inr h
    · exact Or.inl h.symm

/-- Subsets of claimed edges yield spanning subgraphs under
`Papers.«arxiv-2103.00066».clientGraph`. -/
theorem clientGraph_mono {S₁ S₂ : Finset (completeGraph (Fin n)).edgeSet} (hSub : S₁ ⊆ S₂) :
    clientGraph S₁ ≤ clientGraph S₂ := by
  intro u v huv
  rw [clientGraph_adj] at huv ⊢
  obtain ⟨e, he, hes⟩ := huv
  exact ⟨e, hSub he, hes⟩

/-- All claimed elements give the complete graph `completeGraph (Fin n)`. -/
@[simp]
theorem clientGraph_univ :
    clientGraph (Finset.univ : Finset (completeGraph (Fin n)).edgeSet) = completeGraph (Fin n) := by
  ext u v
  simp only [clientGraph_adj, Finset.mem_univ, true_and, top_adj]
  constructor
  · rintro ⟨e, hes⟩
    have hnd : ¬e.1.IsDiag := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e.2
    rwa [hes, Sym2.mk_isDiag_iff] at hnd
  · intro huv
    exact ⟨⟨s(u, v), huv⟩, rfl⟩

/-- The winning family of edge sets of $K_n$ whose induced Client graph contains a $K_3$-factor
(collection of pairwise vertex-disjoint triangles covering all `n` vertices). -/
def triangleFactorFamily (n : ℕ) : Set (Finset (completeGraph (Fin n)).edgeSet) :=
  {S | (clientGraph S).HasTriangleFactor}

/-- Definitional expansion of `Papers.«arxiv-2103.00066».triangleFactorFamily`. -/
theorem triangleFactorFamily_def (n : ℕ) :
    triangleFactorFamily n = {S : Finset (completeGraph (Fin n)).edgeSet |
      (clientGraph S).HasTriangleFactor} := rfl

/-- Membership characterization for `Papers.«arxiv-2103.00066».triangleFactorFamily`. -/
@[simp, grind =]
theorem mem_triangleFactorFamily_iff (n : ℕ) (S : Finset (completeGraph (Fin n)).edgeSet) :
    S ∈ triangleFactorFamily n ↔ (clientGraph S).HasTriangleFactor := Iff.rfl

/-- `triangleFactorFamily n` is upward closed under edge addition. -/
theorem isUpperSet_triangleFactorFamily (n : ℕ) : IsUpperSet (triangleFactorFamily n) :=
  fun _ _ hSub hS ↦ hS.mono (clientGraph_mono hSub)

/-- When `0 < n`, the empty edge set is not in `triangleFactorFamily n`. -/
theorem empty_notMem_triangleFactorFamily {n : ℕ} (hn : 0 < n) :
    (∅ : Finset (completeGraph (Fin n)).edgeSet) ∉ triangleFactorFamily n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [mem_triangleFactorFamily_iff, clientGraph_empty]
  exact SimpleGraph.not_hasTriangleFactor_bot

/-- When `3 ∣ n`, the full edge set `Finset.univ` belongs to `triangleFactorFamily n`. -/
theorem univ_mem_triangleFactorFamily {n : ℕ} (hDiv : 3 ∣ n) :
    (Finset.univ : Finset (completeGraph (Fin n)).edgeSet) ∈ triangleFactorFamily n := by
  classical
  rw [mem_triangleFactorFamily_iff, clientGraph_univ]
  obtain ⟨m, rfl⟩ := hDiv
  let block : Fin m → Finset (Fin (3 * m)) := fun j ↦
    Finset.image (fun k : Fin 3 ↦ ⟨3 * j.1 + k.1, by omega⟩) Finset.univ
  refine ⟨Finset.univ.image block, ?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨j, _, rfl⟩ := ht
    refine ⟨fun x _ y _ hxy ↦ hxy, ?_⟩
    rw [Finset.card_image_of_injective _ fun a b h ↦ by
      have hv : 3 * j.1 + a.1 = 3 * j.1 + b.1 := congrArg Fin.val h
      exact Fin.ext (by omega)]
    exact Finset.card_fin 3
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at ht₁ ht₂
    obtain ⟨j₁, _, rfl⟩ := ht₁
    obtain ⟨j₂, _, rfl⟩ := ht₂
    have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg block h)
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [block, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨k₁, rfl⟩ := hx₁
    obtain ⟨k₂, hk⟩ := hx₂
    have hv : 3 * j₂.1 + k₂.1 = 3 * j₁.1 + k₁.1 := congrArg Fin.val hk
    exact hjne (Fin.ext (by omega))
  · intro v
    let j : Fin m := ⟨v.1 / 3, Nat.div_lt_of_lt_mul v.2⟩
    let k : Fin 3 := ⟨v.1 % 3, Nat.mod_lt v.1 (by omega)⟩
    refine ⟨block j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Fin.ext ?_⟩
    change 3 * (v.1 / 3) + v.1 % 3 = v.1
    omega

/-- When `0 < n` and `3 ∣ n`, `triangleFactorFamily n` is a nontrivial upper set. -/
theorem isNontrivialUpperSet_triangleFactorFamily {n : ℕ} (hn : 0 < n) (hDiv : 3 ∣ n) :
    BooleanFunction.IsNontrivialUpperSet (triangleFactorFamily n) :=
  ⟨isUpperSet_triangleFactorFamily n, empty_notMem_triangleFactorFamily hn,
    univ_mem_triangleFactorFamily hDiv⟩

/-- Any winning edge set in `triangleFactorFamily n` forces `3 ∣ n`. -/
theorem three_dvd_of_mem_triangleFactorFamily {n : ℕ}
    {S : Finset (completeGraph (Fin n)).edgeSet} (hS : S ∈ triangleFactorFamily n) :
    3 ∣ n := by
  simpa using hS.three_dvd_card

/-- If Waiter wins the unbiased triangle-factor game on `K_n`, then `3` divides `n`. -/
theorem pickerWins_triangleFactorFamily_three_dvd {n : ℕ}
    (hWin : PickerWins 2 (triangleFactorFamily n)) : 3 ∣ n := by
  classical
  have hSub : (triangleFactorFamily n).Nonempty := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨∅, ⟨∅, ?_, by simp, fun v ↦ Fin.elim0 v⟩⟩
      intro t ht
      exact absurd ht (Finset.notMem_empty t)
    · have hfin : (Finset.univ : Finset (completeGraph (Fin n)).edgeSet) ∈
          triangleFactorFamily n := by
        have hEnd :
            (Finset.univ \ (Finset.univ ∪ (∅ : Finset (completeGraph (Fin n)).edgeSet))).card <
              2 := by
          simp
        exact isUpperSet_triangleFactorFamily n (Finset.subset_univ _)
          ((pickerWins_one_iff (triangleFactorFamily n)).mp
            (hWin.anti_bias (isUpperSet_triangleFactorFamily n) (by omega) (by omega)))
      exact ⟨_, hfin⟩
  obtain ⟨S, hS⟩ := hSub
  exact three_dvd_of_mem_triangleFactorFamily hS

end BoardAndFamily

/-- **Minimal edge count and equality characterization for connected graphs with a triangle
factor**: any finite connected simple graph `G` admitting a triangle factor satisfies
`4 * |V(G)| ≤ 3 * |E(G)| + 3`; moreover, when equality `3 * |E(G)| + 3 = 4 * |V(G)|` holds,
the triangle factor is unique and the `3`-cliques of that factor are precisely the simple
cycles of `G`. -/
theorem triangleFactor_minEdges_and_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hConn : G.Connected) (hFac : G.HasTriangleFactor) :
    4 * Fintype.card V ≤ 3 * G.edgeFinset.card + 3 ∧
      (3 * G.edgeFinset.card + 3 = 4 * Fintype.card V →
        ∃! T : Finset (Finset V), G.IsTriangleFactor T ∧
          (∀ γ : SimpleCycle G, ∃ t ∈ T, γ.edges = triangleEdges t) ∧
          (∀ γ : SimpleCycle G, γ.length = 3) ∧
          (∀ t ∈ T, ∃ γ : SimpleCycle G, γ.edges = triangleEdges t)) := by
  refine ⟨hConn.four_mul_card_le_three_mul_card_edgeFinset_add_three hFac, fun hEq ↦ ?_⟩
  obtain ⟨T, hT, hUniq⟩ := hConn.existsUnique_isTriangleFactor_of_card_edgeFinset_eq hFac hEq
  have hcyc := hConn.simpleCycle_edges_mem_triangleFactor_of_card_edgeFinset_eq hT hEq
  refine ⟨T, ⟨hT, hcyc.1, hcyc.2, fun t ht ↦
    exists_simpleCycle_edges_eq_triangleEdges (hT.1 t ht)⟩, ?_⟩
  rintro T' ⟨hT', _⟩
  exact hUniq T' hT'

end Papers.arxiv_2103_00066
