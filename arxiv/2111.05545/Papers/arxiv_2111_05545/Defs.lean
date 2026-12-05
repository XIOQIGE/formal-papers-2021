module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.Alliance
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidthDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.EliminationDepth
public import PaperLib.Computability.Complexity.ChordDiagram

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen

/-!
# Defensive Alliances in Graphs: Preliminaries, Structural Parameters, and Decision Problems

Formalizes Section 1 (Definitions 1–6, the `Defensive Alliance` problem box ``, and
the generalized `r`-alliance notions of Section 1.2) and the `Defensive Alliance^F` problem box
(``, Section 5) of Ajinkya Gaikwad and Soumen Maity, *"Defensive Alliances in Graphs"*
(`arXiv:2111.05545`, Theor. Comput. Sci. 928 (2022), 136–150), together with `NP` membership,
structural parameter transfer reductions, finite-graph isomorphism bridges, and concrete yes/no
benchmark instances used across Sections 2–5, all under standard Lean axioms.

## Source correspondence (`October2021DA.tex`, `arXiv:2111.05545`)

* Definition 1 (`L106–110`): `IsProtectedIn`, `IsDefensiveAlliance`.
* Problem `Defensive Alliance` (``, `L118–124`): `DefensiveAllianceInstance`,
  `encDefensiveAlliance`, `DefensiveAlliance`, `mem_defensiveAlliance_iff`,
  `defensiveAlliance_mem_NP`, plus bipartite restriction `BipartiteDAInstance`,
  `BipartiteDefensiveAlliance` and circle-graph restriction `CircleDAInstance`,
  `CircleDefensiveAlliance`.
* Definition 2 (`L140–143`): `IsFeedbackVertexSet`, `feedbackVertexNumber`, `fvsParam`.
* Definitions 3–4 (`L146–157`): `IsTreeDecomposition`, `IsTreeDecompositionOfWidthLe`,
  `treewidthNumber`, `treewidthParam`.
* Definition 5 (`L161–164`): `IsPathDecomposition`, `IsPathDecompositionOfWidthLe`,
  `pathwidthNumber`, `pathwidthParam`.
* Definition 6 (`L168–178`): `EliminationForest`, `treedepthNumber`, `treedepthParam`.
* Clique-width (`L128`, `L834`), vertex cover number (`L129`, `L858`), and vertex-deletion number
  into trees of height at most two (`L277–280`): `cliqueWidthNumber`, `cliqueWidthParam`,
  `vertexCoverParam`, `IsTreeHeightTwoDeletionSet`, `treeHeightTwoDeletionNumber`,
  `treeHeightTwoDeletionParam`, `fptReducible_of_param_le`, `fptReducible_bipartite_to_general`.
* Section 1.2 (`L202–209`): `IsDefensiveRAlliance`, `IsGlobalDefensiveRAlliance`,
  `IsOffensiveRAlliance`, `IsOffensiveAlliance`, `IsGlobalOffensiveRAlliance`.
* Problem `Defensive Alliance^F` (``, `L1235–1243`): `ForbiddenDAInstance`,
  `encForbiddenDA`, `ForbiddenDefensiveAlliance`, `ChordForbiddenDAInstance`,
  `ChordForbiddenDefensiveAlliance`, `CircleForbiddenDAInstance`,
  `CircleForbiddenDefensiveAlliance`, and their `NP` membership theorems.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Section 1 definitions (Definitions 1–6 and Section 1.2 `r`-alliances) -/

/-- **Definition 1** (`October2021DA.tex`, L106–110): vertex `v` is *protected* in `S ⊆ V(G)` when
`v ∈ S` and `d_{Sᶜ}(v) ≤ d_S(v) + 1` (i.e. `v` has at least as many closed-neighborhood members in
`S` as open neighbors in `V(G) \ S`). -/
abbrev IsProtectedIn {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  PaperLib.SimpleGraph.IsProtectedIn G S v

/-- **Definition 1** (`October2021DA.tex`, L106–110): a nonempty subset `S ⊆ V(G)` is a *defensive
alliance* in `G` if every vertex `v ∈ S` is protected in `S`. -/
abbrev IsDefensiveAlliance {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsDefensiveAlliance G S

/-- **Section 1.2** (`October2021DA.tex`, L202–204): a nonempty subset `S ⊆ V(G)` is a *defensive
`r`-alliance* (`r ∈ ℤ`) if `d_S(v) ≥ d_{Sᶜ}(v) + r` for every `v ∈ S` (so `r = -1` recovers
`IsDefensiveAlliance`). -/
abbrev IsDefensiveRAlliance {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsDefensiveRAlliance G r S

/-- **Section 1.2** (`October2021DA.tex`, L204–205): a defensive `r`-alliance is *global* if it is
also a dominating set of `G`. -/
abbrev IsGlobalDefensiveRAlliance {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℤ)
    (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsGlobalDefensiveRAlliance G r S

/-- **Section 1.2** (`October2021DA.tex`, L205–208): a nonempty subset `S ⊆ V(G)` is an *offensive
`r`-alliance* if `d_S(v) ≥ d_{Sᶜ}(v) + r` for every boundary vertex `v ∈ N_G(S) \ S`. -/
abbrev IsOffensiveRAlliance {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℤ) (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsOffensiveRAlliance G r S

/-- **Section 1.2** (`October2021DA.tex`, L207–208): an *offensive alliance* is an offensive
`1`-alliance. -/
abbrev IsOffensiveAlliance {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsOffensiveAlliance G S

/-- **Section 1.2** (`October2021DA.tex`, L208–209): a *global offensive `r`-alliance* satisfies
`d_S(v) ≥ d_{Sᶜ}(v) + r` for every `v ∈ V(G) \ S`. -/
abbrev IsGlobalOffensiveRAlliance {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℤ)
    (S : Set V) : Prop :=
  PaperLib.SimpleGraph.IsGlobalOffensiveRAlliance G r S

/-- **Definition 2** (`October2021DA.tex`, L140–143): `S ⊆ V(G)` is a *feedback vertex set* of `G`
if `G - S` (`G.induce Sᶜ`) is acyclic (a forest). -/
abbrev IsFeedbackVertexSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsFeedbackVertexSet S

/-- **Definition 2** (`October2021DA.tex`, L140–143): the `ℕ`-valued feedback vertex set number
`fvs(G)` of a finite simple graph `G`. -/
noncomputable def feedbackVertexNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, G.IsFeedbackVertexSet S ∧ (Set.toFinite S).toFinset.card ≤ k}

/-- Every height-`≤ h` forest deletion set is a feedback vertex set, so
`feedbackVertexNumber G ≤ forestHeightDeletionNum G h`. -/
theorem feedbackVertexNumber_le_forestHeightDeletionNum {V : Type*} [Finite V]
    (G : SimpleGraph V) (h : ℕ) :
    feedbackVertexNumber G ≤ PaperLib.SimpleGraph.forestHeightDeletionNum G h := by
  obtain ⟨D, hD, hcard⟩ := PaperLib.SimpleGraph.exists_isForestHeightDeletionSet G h
  rw [Set.ncard_eq_toFinset_card D (Set.toFinite D)] at hcard
  have hmem : (Set.toFinite D).toFinset.card ∈
      {k : ℕ | ∃ S : Set V, G.IsFeedbackVertexSet S ∧ (Set.toFinite S).toFinset.card ≤ k} :=
    ⟨D, hD.isAcyclic, le_rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

/-- **Definition 3** (`October2021DA.tex`, L146–154): `(T, X)` is a *tree decomposition* of `G`. -/
abbrev IsTreeDecomposition {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) : Prop :=
  G.IsTreeDecomposition T X

/-- **Definition 4** (`October2021DA.tex`, L155–157): `(T, X)` is a tree decomposition of `G` of
width at most `k` (`max_t |X_t| - 1 ≤ k`). -/
abbrev IsTreeDecompositionOfWidthLe {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (k : ℕ) : Prop :=
  G.IsTreeDecompositionOfWidthLe T X k

/-- **Definition 4** (`October2021DA.tex`, L155–157): the *treewidth* `tw(G)` of a finite simple
graph `G`. -/
noncomputable abbrev treewidthNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  G.treewidth

/-- **Definition 5** (`October2021DA.tex`, L161–164): `X : Fin m → Set V` is a *path decomposition*
of `G`. -/
abbrev IsPathDecomposition {V : Type*} (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) : Prop :=
  G.IsPathDecomposition X

/-- **Definition 5** (`October2021DA.tex`, L161–164): `X : Fin m → Set V` is a path decomposition
of `G` of width at most `k`. -/
abbrev IsPathDecompositionOfWidthLe {V : Type*} (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V)
    (k : ℕ) : Prop :=
  G.IsPathDecompositionOfWidthLe X k

/-- **Definition 5** (`October2021DA.tex`, L161–164): the *pathwidth* `pw(G)` of a finite simple
graph `G`. -/
noncomputable abbrev pathwidthNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  G.pathwidth

/-- **Definition 6** (`October2021DA.tex`, L168–178): the *treedepth* `td(G)` of a finite simple
graph `G` (minimum maximum vertex-depth of a rooted elimination forest `F` with `G ≤ F.closure`). -/
noncomputable abbrev treedepthNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.eliminationDepth G

/-- The *clique-width* `cw(G)` of a finite simple graph `G` (`October2021DA.tex`, L128, L834). -/
noncomputable abbrev cliqueWidthNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  G.cliqueWidth

/-- **Section 2 parameter** (`October2021DA.tex`, L277–280, L824–833): `D ⊆ V(G)` is a vertex
deletion set of `G` into trees of height at most `2` when every connected component of `G - D` is a
rooted tree of edge-height at most `2`. -/
abbrev IsTreeHeightTwoDeletionSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  PaperLib.SimpleGraph.IsForestHeightDeletionSet G 2 D

/-- **Section 2 parameter** (`October2021DA.tex`, L277–280): the minimum size of a vertex deletion
set of `G` into trees of height at most `2`. -/
noncomputable abbrev treeHeightTwoDeletionNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.forestHeightDeletionNum G 2

/-- Structural inequality `cw(G) ≤ 3 · 2^{η₂(G)}` combining
`cliqueWidth_le_of_feedbackVertexNum` and `feedbackVertexNum_toNat_le_forestHeightDeletionNum`. -/
theorem cliqueWidthNumber_le_of_treeHeightTwoDeletionNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    cliqueWidthNumber G ≤ 3 * 2 ^ treeHeightTwoDeletionNumber G :=
  (PaperLib.SimpleGraph.cliqueWidth_le_of_feedbackVertexNum G).trans
    (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_right (by decide)
        (PaperLib.SimpleGraph.feedbackVertexNum_toNat_le_forestHeightDeletionNum G 2)))

/-! ### 2. `Defensive Alliance` decision problem, encodings, and `NP` membership -/

/-- An instance `(graph, k)` of the **`Defensive Alliance`** decision problem
(`October2021DA.tex`, ``, L118–124). -/
@[ext]
structure DefensiveAllianceInstance where
  /-- Input undirected graph `G`. -/
  graph : Graph
  /-- Cardinality upper bound `k` on the defensive alliance (`1 ≤ |S| ≤ k`). -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `DefensiveAllianceInstance` (framed `encGraph` and binary `encNat`). -/
enc_structure encDefensiveAlliance : DefensiveAllianceInstance where
  graph : encGraph,
  k : encNat

/-- Polynomial-time constructor lemma for `DefensiveAllianceInstance`. -/
@[fun_prop]
theorem computableInPolyTime_defensiveAllianceMk {α : Type} {enc : α ↪ List Bool}
    {g : α → Graph} {k : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a ↦ (⟨g a, k a⟩ : DefensiveAllianceInstance))
      enc encDefensiveAlliance :=
  encDefensiveAlliance_mk_polyTime hg hk

/-- Polynomial-time `graph` projection for `DefensiveAllianceInstance`. -/
@[fun_prop]
theorem computableInPolyTime_defensiveAllianceGraph :
    ComputableInPolyTime DefensiveAllianceInstance.graph encDefensiveAlliance encGraph :=
  encDefensiveAlliance_graph_polyTime id'

/-- Polynomial-time `k` projection for `DefensiveAllianceInstance`. -/
@[fun_prop]
theorem computableInPolyTime_defensiveAllianceK :
    ComputableInPolyTime DefensiveAllianceInstance.k encDefensiveAlliance encNat :=
  encDefensiveAlliance_k_polyTime id'

/-- The **`Defensive Alliance`** language (`October2021DA.tex`, ``, L118–124): pairs
`(G, k)` such that the simple graph induced by `G` contains a defensive alliance `S` of cardinality
`1 ≤ |S| ≤ k` (nonemptiness of `S` automatically enforces `1 ≤ |S|` and hence `1 ≤ k`). -/
@[expose] def DefensiveAlliance : Set DefensiveAllianceInstance :=
  { I | ∃ S : Set {v // v ∈ I.graph.vertices},
      IsDefensiveAlliance I.graph.induced S ∧ S.ncard ≤ I.k }

/-- Explicit equivalence with the verbatim `1 ≤ k ∧ 1 ≤ |S| ≤ k` formulation of ``. -/
theorem mem_defensiveAlliance_iff (I : DefensiveAllianceInstance) :
    I ∈ DefensiveAlliance ↔
      1 ≤ I.k ∧ ∃ S : Set {v // v ∈ I.graph.vertices},
        IsDefensiveAlliance I.graph.induced S ∧ 1 ≤ S.ncard ∧ S.ncard ≤ I.k := by
  refine ⟨fun ⟨S, hDA, hle⟩ ↦ ?_, fun ⟨_, S, hDA, _, hle⟩ ↦ ⟨S, hDA, hle⟩⟩
  have h1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hDA.nonempty
  exact ⟨h1.trans hle, S, hDA, h1, hle⟩

/-- Transport `DefensiveAlliance` membership along any graph isomorphism `H ≃g G.induced`. -/
theorem mem_defensiveAlliance_iff_of_iso {V : Type*} {H : SimpleGraph V}
    {G : Graph} (e : H ≃g G.induced) (k : ℕ) :
    (⟨G, k⟩ : DefensiveAllianceInstance) ∈ DefensiveAlliance ↔
      ∃ S : Set V, IsDefensiveAlliance H S ∧ S.ncard ≤ k := by
  constructor
  · rintro ⟨T, hDA, hle⟩
    refine ⟨e.symm '' T, (e.symm.isDefensiveAlliance_image_iff T).mpr hDA, ?_⟩
    rwa [Set.ncard_image_of_injective T e.symm.injective]
  · rintro ⟨S, hDA, hle⟩
    refine ⟨e '' S, (e.isDefensiveAlliance_image_iff S).mpr hDA, ?_⟩
    rwa [Set.ncard_image_of_injective S e.injective]

/-- Computable Boolean check that `v` is protected in the nodup vertex list `S` inside `G` (given
its deduplicated vertex list `V = G.distinctVertices`):
`|(V.filter (adj v)) \ S| ≤ |(V.filter (adj v)) ∩ S| + 1`. -/
private def isProtectedListBool (G : Graph) (S : List ℕ) (v : ℕ) : Bool :=
  let intDeg := (G.distinctVertices.filter fun u ↦ G.adjBool v u && decide (u ∈ S)).length
  let extDeg := (G.distinctVertices.filter fun u ↦ G.adjBool v u && !decide (u ∈ S)).length
  decide (extDeg ≤ intDeg + 1)

/-- Computable Boolean check that a subset `S ⊆ V(G)` forms a defensive alliance in `G.induced`. -/
def isDefensiveAllianceBool (G : Graph) (S : List ℕ) : Bool :=
  !S.isEmpty && S.all (isProtectedListBool G S)

private lemma isProtectedListBool_eq_true_iff (G : Graph) {S : List ℕ}
    (hSV : ∀ u ∈ S, u ∈ G.vertices) {v : ℕ} (hvS : v ∈ S) :
    isProtectedListBool G S v = true ↔
      IsProtectedIn G.induced {u | u.1 ∈ S} ⟨v, hSV v hvS⟩ := by
  classical
  simp only [isProtectedListBool, decide_eq_true_eq]
  rw [IsProtectedIn, PaperLib.SimpleGraph.isProtectedIn_iff_ncard]
  simp only [Set.mem_ofPred_eq, hvS, true_and]
  let Vd := G.distinctVertices
  have hnd : Vd.Nodup := G.nodup_distinctVertices
  let lin := Vd.filter fun u ↦ G.adjBool v u && decide (u ∈ S)
  let lext := Vd.filter fun u ↦ G.adjBool v u && !decide (u ∈ S)
  have hin_eq : lin.length =
      (G.induced.neighborSet ⟨v, hSV v hvS⟩ ∩ {u | u.1 ∈ S}).ncard := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    let T := G.induced.neighborSet ⟨v, hSV v hvS⟩ ∩ {u | u.1 ∈ S}
    rw [← Set.ncard_image_of_injective T Subtype.val_injective]
    have hset : Subtype.val '' T = (lin.toFinset : Set ℕ) := by
      ext u
      simp only [T, lin, Set.mem_image, Subtype.exists, Set.mem_inter_iff,
        SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_ofPred_eq, Finset.mem_coe,
        List.mem_toFinset, List.mem_filter, Vd, Graph.mem_distinctVertices,
        Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq]
      exact ⟨fun ⟨_, huV, ⟨hadj, huS⟩, rfl⟩ ↦ ⟨huV, hadj, huS⟩,
        fun ⟨huV, hadj, huS⟩ ↦ ⟨u, huV, ⟨hadj, huS⟩, rfl⟩⟩
    rw [hset, Set.ncard_coe_finset]
  have hext_eq : lext.length =
      (G.induced.neighborSet ⟨v, hSV v hvS⟩ \ {u | u.1 ∈ S}).ncard := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    let T := G.induced.neighborSet ⟨v, hSV v hvS⟩ \ {u | u.1 ∈ S}
    rw [← Set.ncard_image_of_injective T Subtype.val_injective]
    have hset : Subtype.val '' T = (lext.toFinset : Set ℕ) := by
      ext u
      simp only [T, lext, Set.mem_image, Subtype.exists, Set.mem_sdiff,
        SimpleGraph.mem_neighborSet, Graph.induced_adj, Set.mem_ofPred_eq, Finset.mem_coe,
        List.mem_toFinset, List.mem_filter, Vd, Graph.mem_distinctVertices,
        Bool.and_eq_true, Graph.adjBool_eq_true_iff, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun ⟨_, huV, ⟨hadj, huS⟩, rfl⟩ ↦ ⟨huV, hadj, huS⟩,
        fun ⟨huV, hadj, huS⟩ ↦ ⟨u, huV, ⟨hadj, huS⟩, rfl⟩⟩
    rw [hset, Set.ncard_coe_finset]
  rw [hin_eq, hext_eq]

/-- Exact characterization of `isDefensiveAllianceBool G S = true`. -/
theorem isDefensiveAllianceBool_eq_true_iff (G : Graph) {S : List ℕ}
    (hSV : ∀ u ∈ S, u ∈ G.vertices) :
    isDefensiveAllianceBool G S = true ↔
      IsDefensiveAlliance G.induced {u | u.1 ∈ S} := by
  simp only [isDefensiveAllianceBool, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, PaperLib.SimpleGraph.isDefensiveAlliance_iff]
  constructor
  · rintro ⟨hne, hall⟩
    obtain ⟨v, hvS⟩ := List.exists_mem_of_ne_nil S hne
    exact ⟨⟨⟨v, hSV v hvS⟩, hvS⟩, fun ⟨u, _⟩ huS ↦
      (isProtectedListBool_eq_true_iff G hSV huS).mp (hall u huS)⟩
  · rintro ⟨⟨⟨v, _⟩, hvS⟩, hall⟩
    exact ⟨List.ne_nil_of_mem hvS, fun u huS ↦
      (isProtectedListBool_eq_true_iff G hSV huS).mpr (hall (v := ⟨u, hSV u huS⟩) huS)⟩

private lemma computableInPolyTime_isProtectedListBool :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ isProtectedListBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  have hdv : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.1.1.distinctVertices)
      encP (encList encNat) := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun x : ((Graph × List ℕ) × ℕ) × ℕ ↦ x.1.1.1.adjBool x.1.2 x.2 && decide (x.2 ∈ x.1.1.2))
      (encPair encP encNat) encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun x : ((Graph × List ℕ) × ℕ) × ℕ ↦ x.1.1.1.adjBool x.1.2 x.2 && !decide (x.2 ∈ x.1.1.2))
      (encPair encP encNat) encBool := by fun_prop
  have hl1 := (length_list encNat).comp
    (filterWithInput (test := fun p u ↦ p.1.1.adjBool p.2 u && decide (u ∈ p.1.2)) hdv hc1)
  have hl2 := (length_list encNat).comp
    (filterWithInput (test := fun p u ↦ p.1.1.adjBool p.2 u && !decide (u ∈ p.1.2)) hdv hc2)
  exact unary_le' hl2 (unary_add' hl1 (const 1))

/-- `isDefensiveAllianceBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isDefensiveAllianceBool :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ isDefensiveAllianceBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isDefensiveAllianceBool
  have hall : ComputableInPolyTime
      (fun p : Graph × List ℕ ↦ p.2.all (isProtectedListBool p.1 p.2))
      (encPair encGraph (encList encNat)) encBool :=
    allWithInput (by fun_prop) computableInPolyTime_isProtectedListBool
  fun_prop

private lemma mem_defensiveAlliance_iff_finset (I : DefensiveAllianceInstance) :
    I ∈ DefensiveAlliance ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
        IsDefensiveAlliance I.graph.induced {u | u.1 ∈ S} ∧ S.card ≤ I.k := by
  classical
  constructor
  · rintro ⟨T, hDA, hle⟩
    let S : Finset ℕ := T.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
    have hset : ({u : {v // v ∈ I.graph.vertices} | u.1 ∈ S} : Set _) = T := by
      ext u; simp [S]
    refine ⟨S, fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      hset.symm ▸ hDA, ?_⟩
    simpa [S, Set.ncard_eq_toFinset_card'] using hle
  · rintro ⟨S, hSV, hDA, hle⟩
    let T : Set {v // v ∈ I.graph.vertices} := {u | u.1 ∈ S}
    have hcard : T.ncard = S.card := by
      rw [← Set.ncard_image_of_injective T Subtype.val_injective]
      have himg : Subtype.val '' T = (S : Set ℕ) := by
        ext v; simp only [T, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun ⟨_, _, hvS, rfl⟩ ↦ hvS, fun hvS ↦ ⟨v, hSV v hvS, hvS, rfl⟩⟩
      rw [himg, Set.ncard_coe_finset]
    exact ⟨T, hDA, hcard.symm ▸ hle⟩

/-- **`Defensive Alliance` belongs to `NP`**. -/
theorem defensiveAlliance_mem_NP : DefensiveAlliance ∈ NP encDefensiveAlliance := by
  have hset : DefensiveAlliance = {I | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
      (IsDefensiveAlliance I.graph.induced {u | u.1 ∈ S} ∧ S.card ≤ I.k)} :=
    Set.ext fun I ↦ mem_defensiveAlliance_iff_finset I
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun I : DefensiveAllianceInstance ↦ I.graph.vertices)
    (check := fun y ↦ decide (y.2.length ≤ y.1.k) && isDefensiveAllianceBool y.1.graph y.2)
    (by fun_prop) (by
      have hlen : ComputableInPolyTime (fun y : DefensiveAllianceInstance × List ℕ ↦ y.2.length)
          (encPair encDefensiveAlliance (encList encNat)) encNat :=
        unary_to_binary.comp ((length_list encNat).comp (snd _ _))
      have hle := binary_le' hlen ((encDefensiveAlliance_k_polyTime id').comp (fst _ _))
      have hda := computableInPolyTime_isDefensiveAllianceBool.comp
        (((encDefensiveAlliance_graph_polyTime id').comp (fst _ _)).prod (snd _ _))
      fun_prop)
    fun I l hl hsub ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isDefensiveAllianceBool_eq_true_iff _ hsub,
    List.mem_toFinset, List.toFinset_card_of_nodup hl, and_comm]

/-! ### 3. Bipartite restriction and structural parameterizations (Theorems 1, 2, 3, 5) -/

/-- Instance carrier for **`Defensive Alliance` restricted to bipartite graphs** (Theorems 1 & 2,
`October2021DA.tex`, L277–280, L834–846). -/
@[ext]
structure BipartiteDAInstance where
  /-- Underlying `Defensive Alliance` instance `(G, k)`. -/
  base : DefensiveAllianceInstance
  /-- Proof that the induced simple graph of `G` is bipartite. -/
  isBipartite : base.graph.induced.IsBipartite

/-- Binary encoding of `BipartiteDAInstance` inherited from `encDefensiveAlliance`. -/
@[expose] def encBipartiteDA : BipartiteDAInstance ↪ List Bool where
  toFun I := encDefensiveAlliance I.base
  inj' _ _ h := BipartiteDAInstance.ext (encDefensiveAlliance.injective h)

/-- **`Defensive Alliance` restricted to bipartite graphs**. -/
@[expose] def BipartiteDefensiveAlliance : Set BipartiteDAInstance :=
  { I | I.base ∈ DefensiveAlliance }

/-- Polynomial-time inclusion `BipartiteDAInstance.base` into `DefensiveAllianceInstance`. -/
@[fun_prop]
theorem computableInPolyTime_bipartiteDABase :
    ComputableInPolyTime BipartiteDAInstance.base encBipartiteDA encDefensiveAlliance :=
  of_eq fun _ ↦ rfl

/-- `BipartiteDefensiveAlliance` belongs to `NP`. -/
theorem bipartiteDA_mem_NP : BipartiteDefensiveAlliance ∈ NP encBipartiteDA :=
  PolyTimeReducible.mem_NP
    ⟨BipartiteDAInstance.base, computableInPolyTime_bipartiteDABase, fun _ ↦ Iff.rfl⟩
    defensiveAlliance_mem_NP

/-- Parameter for Theorem 1 (`October2021DA.tex`, L277–280): vertex-deletion number into trees of
height at most `2`. -/
@[expose] noncomputable def treeHeightTwoDeletionParam (I : DefensiveAllianceInstance) : ℕ :=
  treeHeightTwoDeletionNumber I.graph.induced

/-- Bipartite version of `treeHeightTwoDeletionParam`. -/
@[expose] noncomputable def bipartiteTreeHeightTwoDeletionParam (I : BipartiteDAInstance) : ℕ :=
  treeHeightTwoDeletionParam I.base

/-- Parameter `fvs(G)` (Theorem 2, `October2021DA.tex`, L834–835). -/
@[expose] noncomputable def fvsParam (I : DefensiveAllianceInstance) : ℕ :=
  feedbackVertexNumber I.graph.induced

/-- Bipartite parameter `fvs(G)` (Theorem 2). -/
@[expose] noncomputable def bipartiteFvsParam (I : BipartiteDAInstance) : ℕ := fvsParam I.base

/-- Parameter `tw(G)` (Theorem 2, `October2021DA.tex`, L834–835). -/
@[expose] noncomputable def treewidthParam (I : DefensiveAllianceInstance) : ℕ :=
  treewidthNumber I.graph.induced

/-- Bipartite parameter `tw(G)` (Theorem 2). -/
@[expose] noncomputable def bipartiteTreewidthParam (I : BipartiteDAInstance) : ℕ :=
  treewidthParam I.base

/-- Parameter `cw(G)` (Theorem 2, `October2021DA.tex`, L834–835). -/
@[expose] noncomputable def cliqueWidthParam (I : DefensiveAllianceInstance) : ℕ :=
  cliqueWidthNumber I.graph.induced

/-- Bipartite parameter `cw(G)` (Theorem 2). -/
@[expose] noncomputable def bipartiteCliqueWidthParam (I : BipartiteDAInstance) : ℕ :=
  cliqueWidthParam I.base

/-- Parameter `pw(G)` (Theorem 2, `October2021DA.tex`, L834–835). -/
@[expose] noncomputable def pathwidthParam (I : DefensiveAllianceInstance) : ℕ :=
  pathwidthNumber I.graph.induced

/-- Bipartite parameter `pw(G)` (Theorem 2). -/
@[expose] noncomputable def bipartitePathwidthParam (I : BipartiteDAInstance) : ℕ :=
  pathwidthParam I.base

/-- Parameter `td(G)` (Theorem 2, `October2021DA.tex`, L834–835). -/
@[expose] noncomputable def treedepthParam (I : DefensiveAllianceInstance) : ℕ :=
  treedepthNumber I.graph.induced

/-- Bipartite parameter `td(G)` (Theorem 2). -/
@[expose] noncomputable def bipartiteTreedepthParam (I : BipartiteDAInstance) : ℕ :=
  treedepthParam I.base

/-- Parameter `vc(G)` (Theorem 3, `October2021DA.tex`, L858–861): minimum vertex cover number of
the input graph `G`. -/
@[expose] noncomputable def vertexCoverParam (I : DefensiveAllianceInstance) : ℕ :=
  I.graph.vertexCoverNum

/-- Size measure `n = |V(G)|` (Theorem 5, `October2021DA.tex`, L1146–1148): number of distinct
vertices of the input graph `G`. -/
@[expose] def vertexCountMeasure (I : DefensiveAllianceInstance) : ℕ :=
  I.graph.distinctVertices.length

/-- Identity FPT reduction whenever `κ₂ I ≤ g (κ₁ I)`. -/
theorem fptReducible_of_param_le {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {κ₁ κ₂ : α → ℕ} {g : ℕ → ℕ} (hle : ∀ x : α, κ₂ x ≤ g (κ₁ x)) :
    FPTReducible enc enc κ₁ κ₂ L L :=
  FPTReducible.of_computableInPolyTime id' (h := g) hle (fun _ ↦ Iff.rfl)

/-- Parameter-preserving inclusion FPT reduction from `BipartiteDefensiveAlliance` to
`DefensiveAlliance` for any graph parameter `κ : DefensiveAllianceInstance → ℕ`. -/
theorem fptReducible_bipartite_to_general (κ : DefensiveAllianceInstance → ℕ) :
    FPTReducible encBipartiteDA encDefensiveAlliance (fun I ↦ κ I.base) κ
      BipartiteDefensiveAlliance DefensiveAlliance :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_bipartiteDABase
    (h := id) (fun _ ↦ le_rfl) (fun _ ↦ Iff.rfl)

/-! ### 4. `Defensive Alliance^F` and circle-graph variants (Section 5: Lemma 1 & Theorem 6) -/

/-- Instance `(G, V_□, k)` of **`Defensive Alliance^F`** (`October2021DA.tex`, ``,
L1235–1243): a graph `G`, a set (list) `forbidden` of forbidden vertices `V_□ ⊆ V(G)`, and a budget
`k : ℕ`. -/
@[ext]
structure ForbiddenDAInstance where
  /-- Input graph `G`. -/
  graph : Graph
  /-- Forbidden vertex subset `V_□` (no vertex of `S` may appear in `forbidden`). -/
  forbidden : List ℕ
  /-- Cardinality upper bound `k` on the defensive alliance `S`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Named binary encoding of finite vertex lists `List ℕ` (for `enc_structure`). -/
abbrev encNatListDA : List ℕ ↪ List Bool := encList encNat

/-- Binary encoding of `ForbiddenDAInstance`. -/
enc_structure encForbiddenDA : ForbiddenDAInstance where
  graph : encGraph,
  forbidden : encNatListDA,
  k : encNat

/-- Polynomial-time constructor for `ForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_forbiddenDAMk {α : Type} {enc : α ↪ List Bool}
    {g : α → Graph} {fb : α → List ℕ} {k : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hf : ComputableInPolyTime fb enc (encList encNat))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a ↦ (⟨g a, fb a, k a⟩ : ForbiddenDAInstance))
      enc encForbiddenDA :=
  encForbiddenDA_mk_polyTime hg hf hk

/-- The **`Defensive Alliance^F`** language (`October2021DA.tex`, ``, L1235–1243):
triples `(G, V_□, k)` admitting a defensive alliance `S ⊆ V(G) \ V_□` with `1 ≤ |S| ≤ k`. -/
@[expose] def ForbiddenDefensiveAlliance : Set ForbiddenDAInstance :=
  { I | ∃ S : Set {v // v ∈ I.graph.vertices},
      IsDefensiveAlliance I.graph.induced S ∧ S.ncard ≤ I.k ∧
      ∀ u ∈ S, u.1 ∉ I.forbidden }

/-- **`Defensive Alliance^F` belongs to `NP`**. -/
theorem forbiddenDA_mem_NP : ForbiddenDefensiveAlliance ∈ NP encForbiddenDA := by
  classical
  have hchk : ComputableInPolyTime
      (fun y : ForbiddenDAInstance × List ℕ ↦
        decide (y.2.length ≤ y.1.k) && isDefensiveAllianceBool y.1.graph y.2 &&
          y.2.all fun v ↦ !decide (v ∈ y.1.forbidden))
      (encPair encForbiddenDA (encList encNat)) encBool := by
    let encY := encPair encForbiddenDA (encList encNat)
    have hall : ComputableInPolyTime
        (fun y : ForbiddenDAInstance × List ℕ ↦ y.2.all fun v ↦ !decide (v ∈ y.1.forbidden))
        encY encBool :=
      allWithInput (snd _ _) (by
        have hf : ComputableInPolyTime
            (fun p : (ForbiddenDAInstance × List ℕ) × ℕ ↦ p.1.1.forbidden)
            (encPair encY encNat) (encList encNat) :=
          (encForbiddenDA_forbidden_polyTime id').comp ((fst _ _).comp (fst encY encNat))
        have hmem := decide_mem hf (snd encY encNat); fun_prop)
    have hda := computableInPolyTime_isDefensiveAllianceBool.comp
      (((encForbiddenDA_graph_polyTime id').comp (fst _ _)).prod (snd _ _))
    have hk := binary_le' (unary_to_binary.comp ((length_list encNat).comp (snd _ _)))
      ((encForbiddenDA_k_polyTime id').comp (fst _ _))
    fun_prop
  have hset : ForbiddenDefensiveAlliance = {I | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ I.graph.vertices) ∧
      (S.card ≤ I.k ∧ IsDefensiveAlliance I.graph.induced {u | u.1 ∈ S} ∧
        ∀ v ∈ S, v ∉ I.forbidden)} := by
    ext I; constructor
    · rintro ⟨T, hDA, hle, hfb⟩
      let S : Finset ℕ := T.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
      have heq : ({u : {v // v ∈ I.graph.vertices} | u.1 ∈ S} : Set _) = T := by ext u; simp [S]
      refine ⟨S, fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
        ⟨by simpa [S, Set.ncard_eq_toFinset_card'] using hle, heq.symm ▸ hDA,
         fun v hv ↦ by obtain ⟨u, hu, rfl⟩ :=
           Finset.mem_map.mp hv; exact hfb u (by simpa using hu)⟩⟩
    · rintro ⟨S, hSV, hle, hDA, hfb⟩
      let T : Set {v // v ∈ I.graph.vertices} := {u | u.1 ∈ S}
      have hcard : T.ncard = S.card := by
        rw [← Set.ncard_image_of_injective T Subtype.val_injective]
        have : Subtype.val '' T = (S : Set ℕ) := by
          ext v; simp only [T, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun h ↦ ⟨v, hSV v h, h, rfl⟩⟩
        rw [this, Set.ncard_coe_finset]
      exact ⟨T, hDA, hcard.symm ▸ hle, fun u hu ↦ hfb u.1 hu⟩
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun I : ForbiddenDAInstance ↦ I.graph.vertices)
    (by have hg : ComputableInPolyTime ForbiddenDAInstance.graph encForbiddenDA encGraph :=
          encForbiddenDA_graph_polyTime id'; fun_prop) hchk fun I l hl hsub ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isDefensiveAllianceBool_eq_true_iff _ hsub,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_toFinset,
    List.toFinset_card_of_nodup hl, and_assoc]

/-- Explicit chord-diagram instance `(D, V_□, k)` of `Defensive Alliance^F` on circle graphs
(Lemma 1, `October2021DA.tex`, ``, L1244–1246). -/
@[ext]
structure ChordForbiddenDAInstance where
  /-- Explicit chord diagram `D` realizing the circle graph. -/
  diagram : ChordDiagram
  /-- Forbidden chord indices `V_□ ⊆ {0, …, |D| - 1}`. -/
  forbidden : List ℕ
  /-- Cardinality upper bound `k` on the defensive alliance `S`. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `ChordForbiddenDAInstance`. -/
enc_structure encChordForbiddenDA : ChordForbiddenDAInstance where
  diagram : encChordDiagram,
  forbidden : encNatListDA,
  k : encNat

/-- Polynomial-time `chords` projection for `ChordForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDAChords :
    ComputableInPolyTime (fun I : ChordForbiddenDAInstance ↦ I.diagram.chords)
      encChordForbiddenDA encChordList :=
  (encChordDiagram_chords_polyTime id').comp (encChordForbiddenDA_diagram_polyTime id')

/-- Polynomial-time `diagram` projection for `ChordForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDADiagram :
    ComputableInPolyTime ChordForbiddenDAInstance.diagram encChordForbiddenDA encChordDiagram :=
  encChordForbiddenDA_diagram_polyTime id'

/-- Polynomial-time `forbidden` projection for `ChordForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDAForbidden :
    ComputableInPolyTime ChordForbiddenDAInstance.forbidden encChordForbiddenDA (encList encNat) :=
  encChordForbiddenDA_forbidden_polyTime id'

/-- Polynomial-time `k` projection for `ChordForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDAK :
    ComputableInPolyTime ChordForbiddenDAInstance.k encChordForbiddenDA encNat :=
  encChordForbiddenDA_k_polyTime id'

/-- Polynomial-time constructor for `ChordForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDAMk {α : Type} {enc : α ↪ List Bool}
    {c : α → List (ℕ × ℕ)} {fb : α → List ℕ} {k : α → ℕ}
    (hc : ComputableInPolyTime c enc encChordList)
    (hf : ComputableInPolyTime fb enc (encList encNat))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a ↦ (⟨⟨c a⟩, fb a, k a⟩ : ChordForbiddenDAInstance))
      enc encChordForbiddenDA :=
  encChordForbiddenDA_mk_polyTime (encChordDiagram_mk_polyTime hc) hf hk

/-- **`Defensive Alliance^F` on explicit valid chord diagrams**. -/
@[expose] def ChordForbiddenDefensiveAlliance : Set ChordForbiddenDAInstance :=
  { I | I.diagram.WellFormed ∧
      (⟨I.diagram.toGraph, I.forbidden, I.k⟩ : ForbiddenDAInstance) ∈ ForbiddenDefensiveAlliance }

/-- Clean `Fin`-indexed characterization of `ChordForbiddenDefensiveAlliance`. -/
theorem mem_chordForbiddenDA_iff (I : ChordForbiddenDAInstance) :
    I ∈ ChordForbiddenDefensiveAlliance ↔
      I.diagram.WellFormed ∧ ∃ S : Set (Fin I.diagram.chords.length),
        IsDefensiveAlliance I.diagram.toSimpleGraph S ∧ S.ncard ≤ I.k ∧
        ∀ i ∈ S, i.1 ∉ I.forbidden := by
  refine and_congr_right fun _ ↦ ?_
  let e : I.diagram.toGraph.induced ≃g I.diagram.toSimpleGraph := I.diagram.inducedIso
  constructor
  · rintro ⟨T, hDA, hle, hfb⟩
    refine ⟨e '' T, (e.isDefensiveAlliance_image_iff T).mpr hDA,
      by rwa [Set.ncard_image_of_injective T e.injective], ?_⟩
    rintro i ⟨u, huT, rfl⟩; exact hfb u huT
  · rintro ⟨S, hDA, hle, hfb⟩
    refine ⟨e.symm '' S, (e.symm.isDefensiveAlliance_image_iff S).mpr hDA,
      by rwa [Set.ncard_image_of_injective S e.symm.injective], ?_⟩
    rintro u ⟨i, hiS, rfl⟩; exact hfb i hiS

/-- `ChordForbiddenDefensiveAlliance` belongs to `NP`. -/
theorem chordForbiddenDA_mem_NP :
    ChordForbiddenDefensiveAlliance ∈ NP encChordForbiddenDA := by
  classical
  have hchk : ComputableInPolyTime
      (fun y : ChordForbiddenDAInstance × List ℕ ↦
        (y.1.diagram.isValidBool && decide (y.2.length ≤ y.1.k)) &&
          isDefensiveAllianceBool y.1.diagram.toGraph y.2 &&
          y.2.all fun v ↦ !decide (v ∈ y.1.forbidden))
      (encPair encChordForbiddenDA (encList encNat)) encBool := by
    let encY := encPair encChordForbiddenDA (encList encNat)
    have hD : ComputableInPolyTime (fun y : ChordForbiddenDAInstance × List ℕ ↦ y.1.diagram)
        encY encChordDiagram := computableInPolyTime_chordForbiddenDADiagram.comp (fst _ _)
    have hv := ChordDiagram.computableInPolyTime_isValidBool.comp hD
    have hG := ChordDiagram.computableInPolyTime_toGraph.comp hD
    have hk := binary_le' (unary_to_binary.comp ((length_list encNat).comp (snd _ _)))
      (computableInPolyTime_chordForbiddenDAK.comp (fst _ _))
    have hda := computableInPolyTime_isDefensiveAllianceBool.comp (hG.prod (snd _ _))
    have hall : ComputableInPolyTime
        (fun y : ChordForbiddenDAInstance × List ℕ ↦ y.2.all fun v ↦ !decide (v ∈ y.1.forbidden))
        encY encBool :=
      allWithInput (snd _ _) (by
        have hf : ComputableInPolyTime
            (fun p : (ChordForbiddenDAInstance × List ℕ) × ℕ ↦ p.1.1.forbidden)
            (encPair encY encNat) (encList encNat) :=
          computableInPolyTime_chordForbiddenDAForbidden.comp ((fst _ _).comp (fst encY encNat))
        have hmem := decide_mem hf (snd encY encNat); fun_prop)
    fun_prop
  have hset : ChordForbiddenDefensiveAlliance = {I | ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ I.diagram.toGraph.vertices) ∧
      ((I.diagram.isValidBool = true ∧ S.card ≤ I.k) ∧
        IsDefensiveAlliance I.diagram.toGraph.induced {u | u.1 ∈ S} ∧
        ∀ v ∈ S, v ∉ I.forbidden)} := by
    ext I
    change (I.diagram.WellFormed ∧
      ∃ T : Set {v // v ∈ I.diagram.toGraph.vertices},
        IsDefensiveAlliance I.diagram.toGraph.induced T ∧ T.ncard ≤ I.k ∧
        ∀ u ∈ T, u.1 ∉ I.forbidden) ↔ _
    rw [← ChordDiagram.isValidBool_eq_true_iff]
    constructor
    · rintro ⟨hv, T, hDA, hle, hfb⟩
      let S : Finset ℕ := T.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
      have heq : ({u : {v // v ∈ I.diagram.toGraph.vertices} | u.1 ∈ S} : Set _) = T := by
        ext u; simp [S]
      exact ⟨S, fun v h ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h; exact u.2,
        ⟨hv, by simpa [S, Set.ncard_eq_toFinset_card'] using hle⟩, heq.symm ▸ hDA,
        fun v h ↦ by obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h; exact hfb u (by simpa using hu)⟩
    · rintro ⟨S, hSV, ⟨hv, hle⟩, hDA, hfb⟩
      let T : Set {v // v ∈ I.diagram.toGraph.vertices} := {u | u.1 ∈ S}
      have hc : T.ncard = S.card := by
        rw [← Set.ncard_image_of_injective T Subtype.val_injective]
        have : Subtype.val '' T = (S : Set ℕ) := by
          ext v; simp only [T, Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun h ↦ ⟨v, hSV v h, h, rfl⟩⟩
        rw [this, Set.ncard_coe_finset]
      exact ⟨hv, T, hDA, hc.symm ▸ hle, fun u hu ↦ hfb u.1 hu⟩
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun I : ChordForbiddenDAInstance ↦ I.diagram.toGraph.vertices)
    (by fun_prop) hchk fun I l hl hsub ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isDefensiveAllianceBool_eq_true_iff _ hsub,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_toFinset,
    List.toFinset_card_of_nodup hl, and_assoc]

/-- Instance carrier for **`Defensive Alliance^F` restricted to circle graphs** (Lemma 1,
`October2021DA.tex`, ``, L1244–1246). -/
@[ext]
structure CircleForbiddenDAInstance where
  /-- Underlying `Defensive Alliance^F` instance `(G, V_□, k)`. -/
  base : ForbiddenDAInstance
  /-- Proof that the induced simple graph of `G` is a circle graph. -/
  isCircle : IsCircleGraph base.graph.induced

/-- Binary encoding of `CircleForbiddenDAInstance` inherited from `encForbiddenDA`. -/
@[expose] def encCircleForbiddenDA : CircleForbiddenDAInstance ↪ List Bool where
  toFun I := encForbiddenDA I.base
  inj' _ _ h := CircleForbiddenDAInstance.ext (encForbiddenDA.injective h)

/-- Polynomial-time inclusion `CircleForbiddenDAInstance.base` into `ForbiddenDAInstance`. -/
@[fun_prop]
theorem computableInPolyTime_circleForbiddenDABase :
    ComputableInPolyTime CircleForbiddenDAInstance.base encCircleForbiddenDA encForbiddenDA :=
  of_eq fun _ ↦ rfl

/-- **`Defensive Alliance^F` restricted to circle graphs** (Lemma 1). -/
@[expose] def CircleForbiddenDefensiveAlliance : Set CircleForbiddenDAInstance :=
  { I | I.base ∈ ForbiddenDefensiveAlliance }

/-- **`Defensive Alliance^F` on circle graphs belongs to `NP`**. -/
theorem circleForbiddenDA_mem_NP :
    CircleForbiddenDefensiveAlliance ∈ NP encCircleForbiddenDA :=
  PolyTimeReducible.mem_NP
    ⟨CircleForbiddenDAInstance.base, computableInPolyTime_circleForbiddenDABase, fun _ ↦ Iff.rfl⟩
    forbiddenDA_mem_NP

/-- Instance carrier for **`Defensive Alliance` restricted to circle graphs** (Theorem 6,
`October2021DA.tex`, ``, L1226–1228). -/
@[ext]
structure CircleDAInstance where
  /-- Underlying `Defensive Alliance` instance `(G, k)`. -/
  base : DefensiveAllianceInstance
  /-- Proof that the induced simple graph of `G` is a circle graph. -/
  isCircle : IsCircleGraph base.graph.induced

/-- Binary encoding of `CircleDAInstance` inherited from `encDefensiveAlliance`. -/
@[expose] def encCircleDA : CircleDAInstance ↪ List Bool where
  toFun I := encDefensiveAlliance I.base
  inj' _ _ h := CircleDAInstance.ext (encDefensiveAlliance.injective h)

/-- Polynomial-time inclusion `CircleDAInstance.base` into `DefensiveAllianceInstance`. -/
@[fun_prop]
theorem computableInPolyTime_circleDABase :
    ComputableInPolyTime CircleDAInstance.base encCircleDA encDefensiveAlliance :=
  of_eq fun _ ↦ rfl

/-- **`Defensive Alliance` restricted to circle graphs** (Theorem 6). -/
@[expose] def CircleDefensiveAlliance : Set CircleDAInstance :=
  { I | I.base ∈ DefensiveAlliance }

/-- **`Defensive Alliance` on circle graphs belongs to `NP`** (`October2021DA.tex`, L1231–1233). -/
theorem circleDA_mem_NP : CircleDefensiveAlliance ∈ NP encCircleDA :=
  PolyTimeReducible.mem_NP
    ⟨CircleDAInstance.base, computableInPolyTime_circleDABase, fun _ ↦ Iff.rfl⟩
    defensiveAlliance_mem_NP

/-! ### 5. Finite graph encoding bridge and canonical yes/no benchmark instances -/

/-- Build a graph isomorphism `H ≃g G.induced` from an injective vertex coding `code : V → ℕ` whose
range is `{v | v ∈ G.vertices}` and that preserves and reflects adjacency into `G.toSimpleGraph`. -/
noncomputable def isoInducedOfCode {V : Type*} {H : SimpleGraph V} {G : Graph} (code : V → ℕ)
    (hinj : Function.Injective code)
    (hmem : ∀ x : ℕ, x ∈ G.vertices ↔ ∃ v : V, code v = x)
    (hadj : ∀ u v : V, G.toSimpleGraph.Adj (code u) (code v) ↔ H.Adj u v) :
    H ≃g G.induced :=
  let e : V ≃ {x // x ∈ G.vertices} :=
    Equiv.ofBijective (fun v ↦ ⟨code v, (hmem (code v)).mpr ⟨v, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ ↦ let ⟨v, hv⟩ := (hmem x).mp hx; ⟨v, Subtype.ext hv⟩⟩
  { toEquiv := e
    map_rel_iff' := @fun u v ↦ hadj u v }

/-- Any `2`-coloring `col : V → Bool` with `H.Adj u v → col u ≠ col v` certifies `H.IsBipartite`. -/
theorem isBipartite_of_boolColoring {V : Type*} {H : SimpleGraph V} (col : V → Bool)
    (hcol : ∀ ⦃u v : V⦄, H.Adj u v → col u ≠ col v) : H.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v ↦ if col v then (1 : Fin 2) else 0) fun {u v} hadj heq ↦ by
    have hne := hcol hadj
    cases hu : col u <;> cases hv : col v <;> simp_all⟩

/-- Vertex cover upper bound for `G : Graph` via an isomorphism `e : H ≃g G.induced`. -/
theorem graph_vertexCoverNum_le_of_iso {V : Type*} [Finite V] {H : SimpleGraph V} {G : Graph}
    (e : H ≃g G.induced) {C : Set V} (hC : H.IsVertexCover C) :
    G.vertexCoverNum ≤ C.ncard := by
  have hC' : G.induced.IsVertexCover (e '' C) := by
    intro u v hadj
    have hadjH : H.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr hadj
    rcases hC hadjH with hu | hv
    · exact .inl ⟨e.symm u, hu, e.apply_symm_apply u⟩
    · exact .inr ⟨e.symm v, hv, e.apply_symm_apply v⟩
  have hle : G.induced.vertexCoverNum ≤ ((e '' C).ncard : ℕ∞) := by
    have hec : (e '' C).encard = ((e '' C).ncard : ℕ∞) :=
      (Set.toFinite (e '' C)).cast_ncard_eq.symm
    exact hec ▸ hC'.vertexCoverNum_le
  rw [Set.ncard_image_of_injective C e.injective] at hle
  exact ENat.toNat_le_of_le_natCast hle

/-- Canonical `1`-vertex edgeless graph `K₁`. -/
@[expose] def k1Graph : Graph := ⟨[0], []⟩

/-- Canonical `4`-cycle graph `C₄` (realized as the crossing graph of `4` chords). -/
@[expose] def c4ChordDiagram : ChordDiagram := ⟨[(0, 3), (1, 6), (4, 7), (2, 5)]⟩

/-- Explicit `Graph` representation of `C₄` (`c4ChordDiagram.toGraph`). -/
@[expose] def c4Graph : Graph := c4ChordDiagram.toGraph

/-- Canonical `Defensive Alliance` yes-instance `(K₁, 1)`. -/
@[expose] def daYesInstance : DefensiveAllianceInstance := ⟨k1Graph, 1⟩

/-- Canonical `Defensive Alliance` no-instance `(C₄, 1)` (minimum alliance size is `2`). -/
@[expose] def daNoInstance : DefensiveAllianceInstance := ⟨c4Graph, 1⟩

/-- `c4ChordDiagram` is a valid `4`-chord diagram. -/
theorem c4ChordDiagram_isValid : c4ChordDiagram.WellFormed :=
  ⟨by decide, by decide⟩

/-- Exact adjacency characterization in `c4ChordDiagram.toSimpleGraph`: cyclic `4`-cycle
`0 — 1 — 2 — 3 — 0`. -/
theorem c4ChordDiagram_adj_iff (i j : Fin c4ChordDiagram.chords.length) :
    c4ChordDiagram.toSimpleGraph.Adj i j ↔
      (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1 := by
  change chordsCross c4ChordDiagram.chords[i.1] c4ChordDiagram.chords[j.1] = true ↔ _
  rw [chordsCross_eq_true_iff]
  have h : ∀ a b : Fin 4,
      ((c4ChordDiagram.chords[a.1].1 < c4ChordDiagram.chords[b.1].1 ∧
        c4ChordDiagram.chords[b.1].1 < c4ChordDiagram.chords[a.1].2 ∧
        c4ChordDiagram.chords[a.1].2 < c4ChordDiagram.chords[b.1].2) ∨
       (c4ChordDiagram.chords[b.1].1 < c4ChordDiagram.chords[a.1].1 ∧
        c4ChordDiagram.chords[a.1].1 < c4ChordDiagram.chords[b.1].2 ∧
        c4ChordDiagram.chords[b.1].2 < c4ChordDiagram.chords[a.1].2)) ↔
      ((a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1) := by decide
  exact h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩

/-- `k1Graph.induced` is bipartite. -/
theorem k1Graph_isBipartite : k1Graph.induced.IsBipartite :=
  isBipartite_of_boolColoring (fun _ ↦ false) fun _ _ h ↦ by
    change k1Graph.toSimpleGraph.Adj _ _ at h; rw [Graph.toSimpleGraph_adj] at h
    simp [k1Graph] at h

/-- `c4Graph.induced` is bipartite (parity coloring `i ↦ i % 2 == 1`). -/
theorem c4Graph_isBipartite : c4Graph.induced.IsBipartite := by
  let e : c4ChordDiagram.toSimpleGraph ≃g c4Graph.induced := c4ChordDiagram.inducedIso.symm
  exact isBipartite_of_boolColoring (fun u ↦ decide ((e.symm u).1 % 2 = 1)) fun u v hadj ↦ by
    have h := (c4ChordDiagram_adj_iff (e.symm u) (e.symm v)).mp (e.symm.map_rel_iff.mpr hadj)
    have hpar : ∀ a b : Fin 4, ((a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1) →
        decide (a.1 % 2 = 1) ≠ decide (b.1 % 2 = 1) := by decide
    exact hpar ⟨(e.symm u).1, (e.symm u).2⟩ ⟨(e.symm v).1, (e.symm v).2⟩ h

/-- `k1Graph.induced` is a circle graph. -/
theorem k1Graph_isCircle : IsCircleGraph k1Graph.induced := by
  have hbot : k1Graph.induced = ⊥ := by
    ext u v; simp only [SimpleGraph.bot_adj, iff_false]
    intro h; change k1Graph.toSimpleGraph.Adj _ _ at h; rw [Graph.toSimpleGraph_adj] at h
    simp [k1Graph] at h
  rw [hbot]; exact isCircleGraph_bot

/-- `c4Graph.induced` is a circle graph. -/
theorem c4Graph_isCircle : IsCircleGraph c4Graph.induced :=
  c4ChordDiagram_isValid.isCircleGraph_induced

private lemma subsingleton_k1Vertices : Subsingleton {v // v ∈ k1Graph.vertices} :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
    have h1 : a = 0 := by simpa [k1Graph] using ha
    have h2 : b = 0 := by simpa [k1Graph] using hb
    exact h1.trans h2.symm)⟩

/-- `daYesInstance ∈ DefensiveAlliance`. -/
theorem daYesInstance_mem : daYesInstance ∈ DefensiveAlliance := by
  change ∃ S : Set {v // v ∈ k1Graph.vertices}, IsDefensiveAlliance k1Graph.induced S ∧ S.ncard ≤ 1
  have : Nonempty {v // v ∈ k1Graph.vertices} := ⟨⟨0, by simp [k1Graph]⟩⟩
  have : Subsingleton {v // v ∈ k1Graph.vertices} := subsingleton_k1Vertices
  have : Finite {v // v ∈ k1Graph.vertices} := Finite.of_subsingleton
  exact ⟨Set.univ, PaperLib.SimpleGraph.isDefensiveAlliance_univ _,
    Set.ncard_le_one_of_subsingleton Set.univ⟩

/-- `daNoInstance ∉ DefensiveAlliance`: every vertex of `C₄` has degree `2`, so no subset of size
at most `1` is a defensive alliance. -/
theorem daNoInstance_not_mem : daNoInstance ∉ DefensiveAlliance := by
  rw [daNoInstance, c4Graph, mem_defensiveAlliance_iff_of_iso c4ChordDiagram.inducedIso.symm]
  rintro ⟨S, hDA, hle⟩
  obtain ⟨v, hvS⟩ := hDA.nonempty
  have hdeg := hDA.neighborSet_ncard_lt_two_mul_ncard hvS
  have h2 : 2 ≤ (c4ChordDiagram.toSimpleGraph.neighborSet v).ncard := by
    let u₁ : Fin c4ChordDiagram.chords.length := ⟨(v.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let u₂ : Fin c4ChordDiagram.chords.length := ⟨(v.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
    have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₁, u₂] at this; omega
    have hsub : ({u₁, u₂} : Set _) ⊆ c4ChordDiagram.toSimpleGraph.neighborSet v := by
      rintro x (rfl | rfl)
      · exact (c4ChordDiagram_adj_iff v u₁).mpr (.inl rfl)
      · exact (c4ChordDiagram_adj_iff v u₂).mpr (.inr (by have : v.1 < 4 := v.2; dsimp [u₂]; omega))
    exact Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Non-vacuity on `C₄`: the adjacent pair `{0, 1}` is a genuine size-`2` defensive alliance in
`C₄` (each vertex has `1` neighbor inside `S` and `1 ≤ 1 + 1` neighbor outside `S`), so the minimum
defensive alliance size of `C₄` is strictly `2`. -/
theorem c4Graph_two_mem : (⟨c4Graph, 2⟩ : DefensiveAllianceInstance) ∈ DefensiveAlliance := by
  classical
  rw [c4Graph, mem_defensiveAlliance_iff_of_iso c4ChordDiagram.inducedIso.symm]
  let v0 : Fin c4ChordDiagram.chords.length := ⟨0, by decide⟩
  let v1 : Fin c4ChordDiagram.chords.length := ⟨1, by decide⟩
  let v2 : Fin c4ChordDiagram.chords.length := ⟨2, by decide⟩
  let v3 : Fin c4ChordDiagram.chords.length := ⟨3, by decide⟩
  let S : Finset (Fin c4ChordDiagram.chords.length) := {v0, v1}
  have hSc : (S : Set (Fin c4ChordDiagram.chords.length)).ncard ≤ 2 :=
    (Set.ncard_coe_finset S).trans_le Finset.card_le_two
  refine ⟨(S : Set _),
    (PaperLib.SimpleGraph.isDefensiveAlliance_coe_iff_card_neighborFinset _ S).mpr
    ⟨⟨v0, by simp [S]⟩, fun v hv ↦ ?_⟩, hSc⟩
  have h1 : (c4ChordDiagram.toSimpleGraph.neighborFinset v \ S).card = 1 := by
    rw [Finset.card_eq_one]
    have hmem {a b} : a ∈ c4ChordDiagram.toSimpleGraph.neighborFinset b ↔
        (b.1 + 1) % 4 = a.1 ∨ (a.1 + 1) % 4 = b.1 :=
      (c4ChordDiagram.toSimpleGraph.mem_neighborFinset b a).trans (c4ChordDiagram_adj_iff b a)
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · refine ⟨v3, Finset.ext fun x ↦ ?_⟩
      simp only [Finset.mem_sdiff, hmem, S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have : x.1 < 4 := x.2; dsimp [v0, v1, v3]; omega
    · obtain rfl := Finset.mem_singleton.mp hv1
      refine ⟨v2, Finset.ext fun x ↦ ?_⟩
      simp only [Finset.mem_sdiff, hmem, S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have : x.1 < 4 := x.2; dsimp [v0, v1, v2]; omega
  omega

/-- `treeHeightTwoDeletionParam daYesInstance = 0`. -/
theorem daYesInstance_treeHeightTwoDeletion :
    treeHeightTwoDeletionParam daYesInstance = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have : Subsingleton {v // v ∈ k1Graph.vertices} := subsingleton_k1Vertices
  have : Finite {v // v ∈ k1Graph.vertices} := Finite.of_subsingleton
  have hD : k1Graph.induced.IsForestHeightDeletionSet 2 ∅ :=
    PaperLib.SimpleGraph.IsForestOfHeightLe.mono (h₁ := 1) (h₂ := 2)
      (PaperLib.SimpleGraph.isForestOfHeightLe_one_of_starCenters id (fun _ ↦ rfl) fun u v ↦ by
        have huv : u = v := Subsingleton.elim u v; subst huv
        exact ⟨fun h ↦ (h.ne rfl).elim, fun h ↦ (h.1 rfl).elim⟩) (by omega)
  change k1Graph.induced.forestHeightDeletionNum 2 ≤ 0
  simpa using hD.forestHeightDeletionNum_le

/-- `treeHeightTwoDeletionParam daNoInstance ≤ 1`: deleting vertex `0` from `C₄` leaves the path
`1 — 2 — 3`, a star of height `1 ≤ 2` centered at `2`. -/
theorem daNoInstance_treeHeightTwoDeletion_le :
    treeHeightTwoDeletionParam daNoInstance ≤ 1 := by
  change c4ChordDiagram.toGraph.induced.forestHeightDeletionNum 2 ≤ 1
  rw [← c4ChordDiagram.inducedIso.symm.forestHeightDeletionNum_eq 2]
  let z0 : Fin c4ChordDiagram.chords.length := ⟨0, by decide⟩
  let D : Set (Fin c4ChordDiagram.chords.length) := {z0}
  have hD : c4ChordDiagram.toSimpleGraph.IsForestHeightDeletionSet 2 D := by
    let two : (Dᶜ : Set _) := ⟨⟨2, by decide⟩, by simp [D, z0, Fin.ext_iff]⟩
    refine PaperLib.SimpleGraph.IsForestOfHeightLe.mono (h₁ := 1) (h₂ := 2)
      (PaperLib.SimpleGraph.isForestOfHeightLe_one_of_starCenters (fun _ ↦ two)
        (fun _ ↦ rfl) fun u v ↦ ?_) (by omega)
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    have hu0 : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
    have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
    have hu4 : u.1 < 4 := u.2; have hv4 : v.1 < 4 := v.2
    change c4ChordDiagram.toSimpleGraph.Adj u v ↔
      (⟨u, hu⟩ : (Dᶜ : Set _)) ≠ ⟨v, hv⟩ ∧ (two = ⟨v, hv⟩ ∨ two = ⟨u, hu⟩)
    simp only [c4ChordDiagram_adj_iff, ne_eq, Subtype.mk.injEq, Fin.ext_iff, two]; omega
  exact hD.forestHeightDeletionNum_le.trans (by rw [Set.ncard_singleton])

/-- Bipartite yes- and no-instances for preprocessing edge cases in Section 2. -/
def bipDAYes : BipartiteDAInstance := ⟨daYesInstance, k1Graph_isBipartite⟩

/-- Bipartite no-instance `(C₄, 1)` for preprocessing edge cases in Section 2. -/
def bipDANo : BipartiteDAInstance := ⟨daNoInstance, c4Graph_isBipartite⟩

/-- Vertex-cover bounds for `daYesInstance` (`vc = 0`) and `daNoInstance` (`vc ≤ 2`). -/
theorem daYesInstance_vertexCover_le : vertexCoverParam daYesInstance ≤ 0 := by
  have : Subsingleton {v // v ∈ k1Graph.vertices} := subsingleton_k1Vertices
  have : Finite {v // v ∈ k1Graph.vertices} := Finite.of_subsingleton
  have hC : k1Graph.induced.IsVertexCover ∅ := fun u v h ↦
    (h.ne (Subsingleton.elim u v)).elim
  change k1Graph.vertexCoverNum ≤ 0
  simpa using graph_vertexCoverNum_le_of_iso SimpleGraph.Iso.refl hC

/-- `vertexCoverParam daNoInstance ≤ 2` (`{0, 2}` covers every edge of `C₄`). -/
theorem daNoInstance_vertexCover_le : vertexCoverParam daNoInstance ≤ 2 := by
  let C : Finset (Fin c4ChordDiagram.chords.length) := {⟨0, by decide⟩, ⟨2, by decide⟩}
  have hC : c4ChordDiagram.toSimpleGraph.IsVertexCover (C : Set _) := fun u v hadj ↦ by
    rw [c4ChordDiagram_adj_iff] at hadj
    have : u.1 < 4 := u.2; have : v.1 < 4 := v.2
    simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.ext_iff]; omega
  have hle := graph_vertexCoverNum_le_of_iso c4ChordDiagram.inducedIso.symm hC
  have hcard : (C : Set (Fin c4ChordDiagram.chords.length)).ncard ≤ 2 :=
    (Set.ncard_coe_finset C).trans_le Finset.card_le_two
  exact hle.trans hcard

/-- Vertex counts of `daYesInstance` (`1`) and `daNoInstance` (`4`). -/
theorem daYesInstance_vertexCount : vertexCountMeasure daYesInstance = 1 := by
  classical
  have hnd : k1Graph.vertices.Nodup := by simp [k1Graph]
  have h1 : k1Graph.distinctVertices.length = k1Graph.vertices.toFinset.card := by
    rw [← List.toFinset_card_of_nodup k1Graph.nodup_distinctVertices]
    exact congrArg Finset.card (Finset.ext fun x ↦ by simp [Graph.mem_distinctVertices])
  rw [vertexCountMeasure, daYesInstance, h1, List.toFinset_card_of_nodup hnd]; rfl

/-- `vertexCountMeasure daNoInstance = 4`. -/
theorem daNoInstance_vertexCount : vertexCountMeasure daNoInstance = 4 := by
  classical
  have hnd : c4Graph.vertices.Nodup := List.nodup_range
  have h1 : c4Graph.distinctVertices.length = c4Graph.vertices.toFinset.card := by
    rw [← List.toFinset_card_of_nodup c4Graph.nodup_distinctVertices]
    exact congrArg Finset.card (Finset.ext fun x ↦ by simp [Graph.mem_distinctVertices])
  rw [vertexCountMeasure, daNoInstance, h1, List.toFinset_card_of_nodup hnd]; rfl

/-- Canonical valid chord `Defensive Alliance^F` yes-instance `(K₁, ∅, 1)`. -/
@[expose] def chordForbiddenDAYes : ChordForbiddenDAInstance := ⟨⟨[(0, 1)]⟩, [], 1⟩

/-- Canonical valid chord `Defensive Alliance^F` no-instance `(C₄, ∅, 1)`. -/
@[expose] def chordForbiddenDANo : ChordForbiddenDAInstance := ⟨c4ChordDiagram, [], 1⟩

/-- `chordForbiddenDAYes ∈ ChordForbiddenDefensiveAlliance`. -/
theorem chordForbiddenDAYes_mem : chordForbiddenDAYes ∈ ChordForbiddenDefensiveAlliance := by
  rw [mem_chordForbiddenDA_iff]
  refine ⟨⟨by decide, by decide⟩,
    Set.univ, ?_, ?_, by simp [chordForbiddenDAYes]⟩
  · have : Nonempty (Fin chordForbiddenDAYes.diagram.chords.length) := ⟨⟨0, by decide⟩⟩
    exact PaperLib.SimpleGraph.isDefensiveAlliance_univ _
  · have : Subsingleton (Fin chordForbiddenDAYes.diagram.chords.length) :=
      ⟨fun a b ↦ Fin.ext (by have h1 : a.1 < 1 := a.2; have h2 : b.1 < 1 := b.2; omega)⟩
    exact Set.ncard_le_one_of_subsingleton Set.univ

/-- `chordForbiddenDANo ∉ ChordForbiddenDefensiveAlliance`. -/
theorem chordForbiddenDANo_not_mem : chordForbiddenDANo ∉ ChordForbiddenDefensiveAlliance := by
  rw [mem_chordForbiddenDA_iff]
  rintro ⟨_, S, hDA, hle, _⟩
  exact daNoInstance_not_mem
    ((mem_defensiveAlliance_iff_of_iso c4ChordDiagram.inducedIso.symm 1).mpr ⟨S, hDA, hle⟩)

end Papers.arxiv_2111_05545
