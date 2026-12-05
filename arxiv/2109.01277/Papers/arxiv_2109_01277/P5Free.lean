module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao and Songling Shan,
   "Erdős–Gyárfás Conjecture for P_8-free graphs", arXiv:2109.01277,
   https://arxiv.org/abs/2109.01277. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01277.GraphTools
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# The Erdős–Gyárfás Conjecture for $P_5$-Free Graphs

This module formalizes Section 2 of Gao and Shan (`arXiv:2109.01277`): every finite $P_5$-free
simple graph with minimum degree at least `3` contains a `4`-cycle.

## Main declarations

* `Papers.arxiv_2109_01277.IsCutSet`, `Papers.arxiv_2109_01277.isCutSet_def`,
  `Papers.arxiv_2109_01277.isCutSet_iff`,
  `Papers.arxiv_2109_01277.isCutSet_iff_two_le_natCard_connectedComponent`,
  `Papers.arxiv_2109_01277.exists_isMinCutSet_of_ne_top`,
  `Papers.arxiv_2109_01277.exists_isMinCutSet_of_connected_ne_top`.
* `Papers.arxiv_2109_01277.IsMinCutSet`, `Papers.arxiv_2109_01277.isMinCutSet_def`,
  `Papers.arxiv_2109_01277.isMinCutSet_iff`,
  `Papers.arxiv_2109_01277.IsMinCutSet.nonempty_of_connected`.
* `Papers.arxiv_2109_01277.IsCNC`, `Papers.arxiv_2109_01277.isCNC_def`,
  `Papers.arxiv_2109_01277.isCNC_iff`.
* Claim 2.1:
  * `Papers.arxiv_2109_01277.exists_adj_mem_component_of_isMinCutSet` (i),
  * `Papers.arxiv_2109_01277.subsingleton_not_isCNC_of_isMinCutSet`,
    `Papers.arxiv_2109_01277.natCard_isCNC_ge_sub_one_of_isMinCutSet` (ii),
  * `Papers.arxiv_2109_01277.natCard_component_le_two_of_isCNC` (iii),
  * `Papers.arxiv_2109_01277.two_le_card_isMinCutSet`,
    `Papers.arxiv_2109_01277.isVertexConnected_two_of_p5Free`,
    `Papers.arxiv_2109_01277.two_le_vertexConnectivity_of_p5Free` (iv),
  * `Papers.arxiv_2109_01277.natCard_component_eq_one_of_common_isCNC` (v),
  * `Papers.arxiv_2109_01277.subsingleton_common_isCNC` (vi),
  * `Papers.arxiv_2109_01277.natCard_components_le_three_of_isMinCutSet`,
    `Papers.arxiv_2109_01277.existsUnique_common_isCNC_of_natCard_eq_three` (vii),
  * `Papers.arxiv_2109_01277.exists_nonadj_pair_mem_isMinCutSet` (viii).
* Claim 2.2: `Papers.arxiv_2109_01277.natCard_components_eq_two_of_isMinCutSet`.
* Theorem 1.1:
  `isContained_cycleGraph_four_of_connected_isInducedSubgraphFree_pathGraph_five`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isInducedSubgraphFree_pathGraph_five`.

## Source correspondence

* `cycle.tex`:
  * Section 2 (lines 127–134): `Papers.arxiv_2109_01277.IsCutSet`,
    `Papers.arxiv_2109_01277.IsMinCutSet`, `Papers.arxiv_2109_01277.IsCNC`,
    `Papers.arxiv_2109_01277.exists_isMinCutSet_of_connected_ne_top`.
  * Section 2, Claim 2.1 (lines 136–183): items (i)–(viii).
  * Section 2, Claim 2.2 (lines 187–191):
    `Papers.arxiv_2109_01277.natCard_components_eq_two_of_isMinCutSet`.
  * Section 1 & Section 2, Theorem 1.1 (lines 115–116, 129–134, 193–201):
    `isContained_cycleGraph_four_of_connected_isInducedSubgraphFree_pathGraph_five`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isInducedSubgraphFree_pathGraph_five`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01277

open SimpleGraph

/-! ### 1. Cut Sets, Minimum Cut Sets, and Complete Neighborhood Components -/

section CutSets

variable {V : Type*}

/-- A finite vertex subset `S` is a **cut-set** of `G` if deleting `S` leaves a graph `G - S`
that is not preconnected. -/
def IsCutSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ (G.induce (S : Set V)ᶜ).Preconnected

/-- Definitional equality for `Papers.arxiv_2109_01277.IsCutSet`. -/
theorem isCutSet_def (G : SimpleGraph V) (S : Finset V) :
    IsCutSet G S = ¬ (G.induce (S : Set V)ᶜ).Preconnected := rfl

/-- Logical characterization of `Papers.arxiv_2109_01277.IsCutSet`. -/
@[simp, grind =]
theorem isCutSet_iff (G : SimpleGraph V) (S : Finset V) :
    IsCutSet G S ↔ ¬ (G.induce (S : Set V)ᶜ).Preconnected := Iff.rfl

/-- On a finite vertex type, `S` is a cut-set of `G` if and only if `G - S` has at least two
connected components. -/
theorem isCutSet_iff_two_le_natCard_connectedComponent [Finite V]
    (G : SimpleGraph V) (S : Finset V) :
    IsCutSet G S ↔ 2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent := by
  rw [isCutSet_iff, ← subsingleton_connectedComponent_iff, not_subsingleton_iff_nontrivial,
    ← Finite.one_lt_card_iff_nontrivial]
  omega

/-- A finite vertex subset `S` is a **minimum cut-set** of `G` if it is a cut-set of minimum
cardinality among all cut-sets of `G`. -/
def IsMinCutSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsCutSet G S ∧ ∀ T : Finset V, IsCutSet G T → S.card ≤ T.card

/-- Definitional equality for `Papers.arxiv_2109_01277.IsMinCutSet`. -/
theorem isMinCutSet_def (G : SimpleGraph V) (S : Finset V) :
    IsMinCutSet G S = (IsCutSet G S ∧ ∀ T : Finset V, IsCutSet G T → S.card ≤ T.card) := rfl

/-- Logical characterization of `Papers.arxiv_2109_01277.IsMinCutSet`. -/
@[simp, grind =]
theorem isMinCutSet_iff (G : SimpleGraph V) (S : Finset V) :
    IsMinCutSet G S ↔ IsCutSet G S ∧ ∀ T : Finset V, IsCutSet G T → S.card ≤ T.card := Iff.rfl

/-- Every minimum cut-set of a connected graph is nonempty. -/
theorem IsMinCutSet.nonempty_of_connected {G : SimpleGraph V} {S : Finset V}
    (hconn : G.Connected) (hS : IsMinCutSet G S) : S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  refine hS.1 fun u v ↦ ?_
  obtain ⟨p⟩ := hconn u.1 v.1
  exact ⟨p.induce ((∅ : Finset V) : Set V)ᶜ fun _ _ ↦ by simp⟩

/-- Every finite non-complete graph has a minimum cut-set. -/
theorem exists_isMinCutSet_of_ne_top [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) : ∃ S : Finset V, IsMinCutSet G S := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne
  let S₀ : Finset V := Finset.univ \ {u, v}
  have huS₀ : u ∈ (S₀ : Set V)ᶜ := by simp [S₀]
  have hvS₀ : v ∈ (S₀ : Set V)ᶜ := by simp [S₀]
  have hcut₀ : IsCutSet G S₀ := by
    rw [isCutSet_iff]
    intro hpre
    obtain ⟨p⟩ := hpre ⟨u, huS₀⟩ ⟨v, hvS₀⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hadj _ =>
      have hw : w.1 ∈ (S₀ : Set V)ᶜ := w.2
      simp only [S₀, Finset.coe_sdiff, Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_and, not_not] at hw
      rcases hw with hwu | hwv
      · exact G.loopless.irrefl u (by have hadj' : G.Adj u w.1 := hadj; rwa [hwu] at hadj')
      · exact hnadj (by have hadj' : G.Adj u w.1 := hadj; rwa [hwv] at hadj')
  have hex : ∃ n : ℕ, ∃ T : Finset V, IsCutSet G T ∧ T.card = n := ⟨S₀.card, S₀, hcut₀, rfl⟩
  obtain ⟨T, hTcut, hTcard⟩ := Nat.find_spec hex
  exact ⟨T, hTcut, fun T' hT' ↦ hTcard ▸ Nat.find_min' hex ⟨T', hT', rfl⟩⟩

/-- Every finite connected non-complete graph has a nonempty minimum cut-set. -/
theorem exists_isMinCutSet_of_connected_ne_top [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊤) : ∃ S : Finset V, IsMinCutSet G S ∧ S.Nonempty := by
  obtain ⟨S, hS⟩ := exists_isMinCutSet_of_ne_top hne
  exact ⟨S, hS, hS.nonempty_of_connected hconn⟩

/-- For a vertex `x` and a finite vertex subset `S` of `G`, a connected component `D` of `G - S`
is a **complete neighborhood component (CNC)** of `x` if `x` is adjacent in `G` to every vertex
of `D`. -/
def IsCNC (G : SimpleGraph V) (S : Finset V) (x : V)
    (D : (G.induce (S : Set V)ᶜ).ConnectedComponent) : Prop :=
  ∀ u : ↥(S : Set V)ᶜ, u ∈ D → G.Adj x u.1

/-- Definitional equality for `Papers.arxiv_2109_01277.IsCNC`. -/
theorem isCNC_def (G : SimpleGraph V) (S : Finset V) (x : V)
    (D : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    IsCNC G S x D = (∀ u : ↥(S : Set V)ᶜ, u ∈ D → G.Adj x u.1) := rfl

/-- Logical characterization of `Papers.arxiv_2109_01277.IsCNC`. -/
@[simp, grind =]
theorem isCNC_iff (G : SimpleGraph V) (S : Finset V) (x : V)
    (D : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    IsCNC G S x D ↔ ∀ u : ↥(S : Set V)ᶜ, u ∈ D → G.Adj x u.1 := Iff.rfl

end CutSets

/-! ### 2. Private Helpers for Components, Degrees, and Induced $C_4$ / $P_5$ Contradictions -/

section Helpers

private lemma ne_and_not_adj_of_ne_component {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {D₁ D₂ : (G.induce (S : Set V)ᶜ).ConnectedComponent} (hD : D₁ ≠ D₂)
    {u v : ↥(S : Set V)ᶜ} (hu : u ∈ D₁) (hv : v ∈ D₂) :
    u.1 ≠ v.1 ∧ ¬ G.Adj u.1 v.1 := by
  have hne : u ≠ v := fun heq ↦ hD (ConnectedComponent.eq_of_common_vertex hu (heq ▸ hv))
  refine ⟨fun heq ↦ hne (Subtype.ext heq), fun hadj ↦ hD ?_⟩
  exact ConnectedComponent.eq_of_common_vertex
    ((D₁.mem_supp_congr_adj (show (G.induce (S : Set V)ᶜ).Adj u v from hadj)).mp hu) hv

private lemma ne_of_mem_sdiff_of_mem {V : Type*} {S : Finset V} {u : ↥(S : Set V)ᶜ} {x : V}
    (hx : x ∈ S) : u.1 ≠ x :=
  fun heq ↦ u.2 (heq ▸ hx)

private lemma nodup_five {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩

private lemma exists_other_component {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hcut : IsCutSet G S) (D : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    ∃ D' : (G.induce (S : Set V)ᶜ).ConnectedComponent, D' ≠ D := by
  rw [isCutSet_iff, ← subsingleton_connectedComponent_iff, not_subsingleton_iff_nontrivial] at hcut
  exact exists_ne D

private lemma card_neighborFinset_sdiff_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (S : Finset V)
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent} {u : ↥(S : Set V)ᶜ} (hu : u ∈ D) :
    (G.neighborFinset u.1 \ S).card ≤ Nat.card D.supp - 1 := by
  classical
  have hfinD : Fintype D.supp := Fintype.ofFinite D.supp
  let u' : D.supp := ⟨u, hu⟩
  let f : ↑(G.neighborFinset u.1 \ S) → {z : D.supp // z ≠ u'} := fun ⟨w, hw⟩ ↦ by
    have hws : w ∈ (S : Set V)ᶜ := (Finset.mem_sdiff.mp hw).2
    have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp (Finset.mem_sdiff.mp hw).1
    have hwD : (⟨w, hws⟩ : ↥(S : Set V)ᶜ) ∈ D :=
      (D.mem_supp_congr_adj (show (G.induce (S : Set V)ᶜ).Adj u ⟨w, hws⟩ from hadj)).mp hu
    exact ⟨⟨⟨w, hws⟩, hwD⟩, fun heq ↦ hadj.ne (congrArg (fun z : D.supp ↦ z.1.1) heq).symm⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z : {z : D.supp // z ≠ u'} ↦ z.1.1.1) hab)
  have hle : Fintype.card ↑(G.neighborFinset u.1 \ S) ≤ Fintype.card {z : D.supp // z ≠ u'} :=
    Fintype.card_le_of_injective f hinj
  have hsub : Fintype.card {z : D.supp // z ≠ u'} = Fintype.card D.supp - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Fintype.card_coe] at hle
  rw [Nat.card_eq_fintype_card]
  omega

private lemma degree_split_of_mem_component {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (hdeg : 3 ≤ G.minDegree) (S : Finset V)
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent} {u : ↥(S : Set V)ᶜ} (hu : u ∈ D) :
    3 ≤ (G.neighborFinset u.1 ∩ S).card + (G.neighborFinset u.1 \ S).card ∧
      (G.neighborFinset u.1 \ S).card ≤ Nat.card D.supp - 1 := by
  have hsum : (G.neighborFinset u.1 ∩ S).card + (G.neighborFinset u.1 \ S).card =
      G.degree u.1 := by
    rw [Finset.card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]
  have hdu := three_le_degree_of_three_le_minDegree hdeg u.1
  exact ⟨by omega, card_neighborFinset_sdiff_le G S hu⟩

private lemma card_univ_ge_four_of_three_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree) :
    4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := nonempty_of_one_le_minDegree (by omega : 1 ≤ G.minDegree)
  have hv : 3 ≤ G.degree v := three_le_degree_of_three_le_minDegree hdeg v
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

private lemma card_filter_eq_natCard {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {a : α // p a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Helpers

/-! ### 3. Claim 2.1: Neighborhood Structure Around a Minimum Cut Set -/

section Claim1

/-- For any minimum cut-set `S` of `G`, every vertex `x ∈ S` has at least one neighbor in
every connected component `D` of `G - S`. -/
theorem exists_adj_mem_component_of_isMinCutSet {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : IsMinCutSet G S) {x : V} (hx : x ∈ S)
    (D : (G.induce (S : Set V)ᶜ).ConnectedComponent) :
    ∃ u : ↥(S : Set V)ᶜ, u ∈ D ∧ G.Adj x u.1 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨D', hD'⟩ := exists_other_component hS.1 D
  obtain ⟨u₀, hu₀⟩ := D.nonempty_supp
  obtain ⟨v₀, hv₀⟩ := D'.nonempty_supp
  let T : Finset V := S.erase x
  have hT_sub : (S : Set V)ᶜ ⊆ (T : Set V)ᶜ := fun _ hw hmem ↦ hw (Finset.mem_of_mem_erase hmem)
  let A : Set ↥(T : Set V)ᶜ :=
    {w : ↥(T : Set V)ᶜ | ∃ hw : w.1 ∈ (S : Set V)ᶜ, (⟨w.1, hw⟩ : ↥(S : Set V)ᶜ) ∈ D}
  have hstep : ∀ {a b : ↥(T : Set V)ᶜ},
      (G.induce (T : Set V)ᶜ).Adj a b → a ∈ A → b ∈ A := by
    rintro a b hadj ⟨haS, haD⟩
    by_cases hbx : b.1 = x
    · exact (hno ⟨a.1, haS⟩ haD (hbx ▸ hadj.symm)).elim
    · have hbS : b.1 ∈ (S : Set V)ᶜ := by
        intro hb
        exact b.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbx, hb⟩))
      refine ⟨hbS, ?_⟩
      exact (D.mem_supp_congr_adj
        (show (G.induce (S : Set V)ᶜ).Adj ⟨a.1, haS⟩ ⟨b.1, hbS⟩ from hadj)).mp haD
  have hwalk : ∀ {a b : ↥(T : Set V)ᶜ},
      (G.induce (T : Set V)ᶜ).Walk a b → a ∈ A → b ∈ A := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hstep hadj ha)
  have hT_cut : IsCutSet G T := by
    rw [isCutSet_iff]
    intro hpre
    obtain ⟨p⟩ := hpre ⟨u₀.1, hT_sub u₀.2⟩ ⟨v₀.1, hT_sub v₀.2⟩
    obtain ⟨hvS, hvD⟩ := hwalk p ⟨u₀.2, hu₀⟩
    have hvD' : v₀ ∈ D := hvD
    exact hD' (ConnectedComponent.eq_of_common_vertex hv₀ hvD')
  have hcard : S.card ≤ T.card := hS.2 T hT_cut
  have hlt : T.card < S.card := Finset.card_erase_lt_of_mem hx
  omega

/-- For any vertex `x` in a minimum cut-set `S` of a $P_5$-free simple graph `G`, `x` has at
most one non-CNC in `G - S`. -/
theorem subsingleton_not_isCNC_of_isMinCutSet {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {S : Finset V} (hS : IsMinCutSet G S)
    {x : V} (hx : x ∈ S) :
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent | ¬ IsCNC G S x D}.Subsingleton := by
  intro D₁ hD₁ D₂ hD₂
  by_contra hne
  simp only [Set.mem_ofPred_eq, isCNC_iff, not_forall] at hD₁ hD₂
  obtain ⟨u₁, hu₁D, hnu₁⟩ := hD₁
  obtain ⟨u₂, hu₂D, hnu₂⟩ := hD₂
  obtain ⟨w₁, hw₁D, hxw₁⟩ := exists_adj_mem_component_of_isMinCutSet hS hx D₁
  obtain ⟨w₂, hw₂D, hxw₂⟩ := exists_adj_mem_component_of_isMinCutSet hS hx D₂
  let T₁ : Set D₁ := {z : D₁ | G.Adj x z.1.1}
  let T₂ : Set D₂ := {z : D₂ | G.Adj x z.1.1}
  obtain ⟨x₁, p₁, hx₁T, _, _, hp₁len, hp₁only⟩ := exists_shortest_path_to_set
    D₁.connected_toSimpleGraph (u := ⟨u₁, hu₁D⟩) (T := T₁) hnu₁ ⟨⟨w₁, hw₁D⟩, hxw₁⟩
  obtain ⟨x₂, p₂, hx₂T, _, _, hp₂len, hp₂only⟩ := exists_shortest_path_to_set
    D₂.connected_toSimpleGraph (u := ⟨u₂, hu₂D⟩) (T := T₂) hnu₂ ⟨⟨w₂, hw₂D⟩, hxw₂⟩
  have hnp₁ : ¬ p₁.Nil := Walk.not_nil_iff_lt_length.mpr hp₁len
  have hnp₂ : ¬ p₂.Nil := Walk.not_nil_iff_lt_length.mpr hp₂len
  let y₁ : D₁ := p₁.penultimate
  let y₂ : D₂ := p₂.penultimate
  have hy₁x₁ : G.Adj y₁.1.1 x₁.1.1 :=
    (D₁.toSimpleGraph_adj y₁.2 x₁.2).mp (p₁.adj_penultimate hnp₁)
  have hx₂y₂ : G.Adj x₂.1.1 y₂.1.1 :=
    ((D₂.toSimpleGraph_adj y₂.2 x₂.2).mp (p₂.adj_penultimate hnp₂)).symm
  have hny₁ : ¬ G.Adj x y₁.1.1 := fun hadj ↦ hy₁x₁.ne <|
    congrArg (fun z : D₁ ↦ z.1.1) (hp₁only y₁ (p₁.getVert_mem_support _) hadj)
  have hny₂ : ¬ G.Adj x y₂.1.1 := fun hadj ↦ hx₂y₂.ne.symm <|
    congrArg (fun z : D₂ ↦ z.1.1) (hp₂only y₂ (p₂.getVert_mem_support _) hadj)
  obtain ⟨hy₁x₂_ne, hny₁x₂⟩ := ne_and_not_adj_of_ne_component hne y₁.2 x₂.2
  obtain ⟨hy₁y₂_ne, hny₁y₂⟩ := ne_and_not_adj_of_ne_component hne y₁.2 y₂.2
  obtain ⟨hx₁x₂_ne, hnx₁x₂⟩ := ne_and_not_adj_of_ne_component hne x₁.2 x₂.2
  obtain ⟨hx₁y₂_ne, hnx₁y₂⟩ := ne_and_not_adj_of_ne_component hne x₁.2 y₂.2
  have hnd : [y₁.1.1, x₁.1.1, x, x₂.1.1, y₂.1.1].Nodup := nodup_five
    hy₁x₁.ne (ne_of_mem_sdiff_of_mem hx) hy₁x₂_ne hy₁y₂_ne
    (ne_of_mem_sdiff_of_mem hx) hx₁x₂_ne hx₁y₂_ne
    (ne_of_mem_sdiff_of_mem hx).symm (ne_of_mem_sdiff_of_mem hx).symm hx₂y₂.ne
  exact not_isInducedSubgraphFree_pathGraph_five_of_adj hnd
    hy₁x₁ hx₁T.symm hx₂T hx₂y₂
    (fun h ↦ hny₁ h.symm) hny₁x₂ hny₁y₂ hnx₁x₂ hnx₁y₂ hny₂ hfree

/-- For any vertex `x` in a minimum cut-set `S` of a finite $P_5$-free simple graph `G`, at
least `c(G - S) - 1` connected components of `G - S` are CNCs of `x`. -/
theorem natCard_isCNC_ge_sub_one_of_isMinCutSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {S : Finset V} (hS : IsMinCutSet G S)
    {x : V} (hx : x ∈ S) :
    Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent - 1 ≤
      Nat.card {D : (G.induce (S : Set V)ᶜ).ConnectedComponent // IsCNC G S x D} := by
  classical
  have hfin : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  have hsub := subsingleton_not_isCNC_of_isMinCutSet hfree hS hx
  have hle : (Finset.univ.filter fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦
      ¬ IsCNC G S x D).card ≤ 1 :=
    Finset.card_le_one.mpr fun D₁ h₁ D₂ h₂ ↦
      hsub (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent))
    (p := IsCNC G S x)
  have htot : (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent).card =
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hcard_sub := card_filter_eq_natCard (IsCNC G S x)
  omega

/-- In a finite $C_4$-free simple graph `G`, every CNC `D` of a vertex `x` with respect to a
finite vertex subset `S` has at most `2` vertices. -/
theorem natCard_component_le_two_of_isCNC {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoC4 : ¬ cycleGraph 4 ⊑ G) {S : Finset V} {x : V}
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent} (hCNC : IsCNC G S x D) :
    Nat.card D.supp ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ Nat.card D.supp := by omega
  by_cases htop : D.toSimpleGraph = ⊤
  · have hfinD : Fintype D.supp := Fintype.ofFinite D.supp
    let T : Finset V := insert x (Finset.univ.image fun u : D.supp ↦ u.1.1)
    have hx_not : x ∉ Finset.univ.image (fun u : D.supp ↦ u.1.1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro u hu
      exact G.loopless.irrefl x (hu ▸ hCNC u.1 u.2)
    have hinj : Function.Injective (fun u : D.supp ↦ u.1.1) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hTcard : 4 ≤ T.card := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    have hTclique : G.IsClique (T : Set V) := by
      intro a ha b hb hab
      simp only [T, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at ha hb
      rcases ha with rfl | ⟨u, rfl⟩ <;> rcases hb with rfl | ⟨v, rfl⟩
      · exact (hab rfl).elim
      · exact hCNC v.1 v.2
      · exact (hCNC u.1 u.2).symm
      · have huv : u ≠ v := fun heq ↦ hab (congrArg (fun z : D.supp ↦ z.1.1) heq)
        have hadj : D.toSimpleGraph.Adj u v := by
          rw [htop, top_adj]
          exact huv
        exact (D.toSimpleGraph_adj u.2 v.2).mp hadj
    exact hnoC4 (isContained_cycleGraph_four_of_isNClique hTclique hTcard)
  · obtain ⟨a, b, c, hab, hbc, hac, _⟩ :=
      exists_induced_p3_of_connected_ne_top D.connected_toSimpleGraph htop
    have hab' : G.Adj a.1.1 b.1.1 := (D.toSimpleGraph_adj a.2 b.2).mp hab
    have hbc' : G.Adj b.1.1 c.1.1 := (D.toSimpleGraph_adj b.2 c.2).mp hbc
    have hxb_ne : x ≠ b.1.1 := (hCNC b.1 b.2).ne
    have hac_ne : a.1.1 ≠ c.1.1 := fun heq ↦ hac (Subtype.ext (Subtype.ext heq))
    exact hnoC4 (isContained_cycleGraph_four_of_adj (hCNC a.1 a.2) hab' hbc'
      (hCNC c.1 c.2).symm hxb_ne hac_ne)

private lemma exists_cnc_of_two_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {S : Finset V} (hS : IsMinCutSet G S)
    (h2 : 2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent) {x : V} (hx : x ∈ S) :
    ∃ D : (G.induce (S : Set V)ᶜ).ConnectedComponent, IsCNC G S x D := by
  have hge := natCard_isCNC_ge_sub_one_of_isMinCutSet hfree hS hx
  have hpos : 0 < Nat.card {D : (G.induce (S : Set V)ᶜ).ConnectedComponent // IsCNC G S x D} := by
    omega
  obtain ⟨⟨D, hD⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨D, hD⟩

/-- In a finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`,
every minimum cut-set has cardinality at least `2`. -/
theorem two_le_card_isMinCutSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) {S : Finset V} (hS : IsMinCutSet G S) :
    2 ≤ S.card := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty_of_connected hconn
  have hcomp2 : 2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent :=
    (isCutSet_iff_two_le_natCard_connectedComponent G S).mp hS.1
  obtain ⟨D, hCNC⟩ := exists_cnc_of_two_le_natCard hfree hS hcomp2 hx
  have hDle : Nat.card D.supp ≤ 2 := natCard_component_le_two_of_isCNC hnoC4 hCNC
  obtain ⟨u, huD⟩ := D.nonempty_supp
  obtain ⟨hsum, hsdiff_le⟩ := degree_split_of_mem_component G hdeg S huD
  have hinter : 2 ≤ (G.neighborFinset u.1 ∩ S).card := by omega
  exact hinter.trans (Finset.card_le_card Finset.inter_subset_right)

/-- Every finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`
is `2`-vertex-connected. -/
theorem isVertexConnected_two_of_p5Free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) : G.IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have h4 : 4 ≤ Fintype.card V := card_univ_ge_four_of_three_le_minDegree hdeg
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : 3 ≤ Fintype.card V)
  · by_cases htop : G = ⊤
    · have h4 : 4 ≤ Fintype.card V := card_univ_ge_four_of_three_le_minDegree hdeg
      have hcl : G.IsClique (Finset.univ : Finset V) := by
        subst htop
        simp [isClique_iff]
      exact (hnoC4 (isContained_cycleGraph_four_of_isNClique hcl (by simpa using h4))).elim
    · obtain ⟨S, hS, -⟩ := exists_isMinCutSet_of_connected_ne_top hconn htop
      have h2le : 2 ≤ S.card := two_le_card_isMinCutSet hconn hfree hnoC4 hdeg hS
      have hfin : s.Finite := Set.toFinite s
      let T : Finset V := hfin.toFinset
      have hTs : (T : Set V) = s := hfin.coe_toFinset
      have hTcard : T.card < 2 := by
        rw [← hTs, Set.encard_coe_eq_coe_finsetCard] at hs
        exact_mod_cast hs
      by_contra hnot
      have hTcut : IsCutSet G T := by
        rw [isCutSet_iff, hTs]
        exact hnot
      have hle := hS.2 T hTcut
      omega

/-- Every finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`
has vertex connectivity at least `2`. -/
theorem two_le_vertexConnectivity_of_p5Free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) : (2 : ℕ∞) ≤ G.vertexConnectivity := by
  have hne : Nonempty V := hconn.nonempty
  exact_mod_cast (isVertexConnected_iff_le_vertexConnectivity (G := G) 2).mp
    (isVertexConnected_two_of_p5Free hconn hfree hnoC4 hdeg)

/-- In a finite $C_4$-free simple graph `G`, any common CNC `D` of two distinct vertices `x`
and `y` with respect to a finite vertex subset `S` has cardinality `1`. -/
theorem natCard_component_eq_one_of_common_isCNC {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoC4 : ¬ cycleGraph 4 ⊑ G) {S : Finset V} {x y : V} (hxy : x ≠ y)
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent}
    (hxD : IsCNC G S x D) (hyD : IsCNC G S y D) :
    Nat.card D.supp = 1 := by
  have hpos : 0 < Nat.card D.supp := by
    have hne : Nonempty D.supp := D.nonempty_supp.to_subtype
    exact Finite.card_pos
  by_contra hne1
  have hgt : 1 < Nat.card D.supp := by omega
  have hnt : Nontrivial D.supp := Finite.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ := exists_pair_ne D.supp
  have huv' : u.1 ≠ v.1 := fun heq ↦ huv (Subtype.ext (Subtype.ext heq))
  exact hnoC4 (isContained_cycleGraph_four_of_adj (hxD u hu) (hyD u hu).symm
    (hyD v hv) (hxD v hv).symm hxy huv')

/-- In a $C_4$-free simple graph `G`, two distinct vertices `x` and `y` have at most one
common CNC in `G - S` for any finite vertex subset `S`. -/
theorem subsingleton_common_isCNC {V : Type*} {G : SimpleGraph V}
    (hnoC4 : ¬ cycleGraph 4 ⊑ G) {S : Finset V} {x y : V} (hxy : x ≠ y) :
    {D : (G.induce (S : Set V)ᶜ).ConnectedComponent |
      IsCNC G S x D ∧ IsCNC G S y D}.Subsingleton := by
  rintro D₁ ⟨hx₁, hy₁⟩ D₂ ⟨hx₂, hy₂⟩
  by_contra hne
  obtain ⟨u₁, hu₁⟩ := D₁.nonempty_supp
  obtain ⟨u₂, hu₂⟩ := D₂.nonempty_supp
  obtain ⟨hu_ne, _⟩ := ne_and_not_adj_of_ne_component hne hu₁ hu₂
  exact hnoC4 (isContained_cycleGraph_four_of_adj (hx₁ u₁ hu₁) (hy₁ u₁ hu₁).symm
    (hy₂ u₂ hu₂) (hx₂ u₂ hu₂).symm hxy hu_ne)

private lemma card_common_isCNC_bounds {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    {S : Finset V} (hS : IsMinCutSet G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent - 2 ≤
      Nat.card {D : (G.induce (S : Set V)ᶜ).ConnectedComponent //
        IsCNC G S x D ∧ IsCNC G S y D} ∧
    Nat.card {D : (G.induce (S : Set V)ᶜ).ConnectedComponent //
      IsCNC G S x D ∧ IsCNC G S y D} ≤ 1 := by
  classical
  have hfin : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  have hsubx := subsingleton_not_isCNC_of_isMinCutSet hfree hS hx
  have hsuby := subsingleton_not_isCNC_of_isMinCutSet hfree hS hy
  have hsubc := subsingleton_common_isCNC hnoC4 hxy (S := S)
  let fx := Finset.univ.filter
    (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ ¬ IsCNC G S x D)
  let fy := Finset.univ.filter
    (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ ¬ IsCNC G S y D)
  let fc := Finset.univ.filter
    (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ IsCNC G S x D ∧ IsCNC G S y D)
  let fnc := Finset.univ.filter
    (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ ¬ (IsCNC G S x D ∧ IsCNC G S y D))
  have hfx : fx.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hsubx (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hfy : fy.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hsuby (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hfc : fc.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hsubc (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hfnc_sub : fnc ⊆ fx ∪ fy := fun D hD ↦ by
    simp only [fnc, fx, fy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or] at hD ⊢; exact hD
  have hfnc : fnc.card ≤ 2 :=
    (Finset.card_le_card hfnc_sub).trans ((Finset.card_union_le fx fy).trans (by omega))
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent))
    (p := fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ IsCNC G S x D ∧ IsCNC G S y D)
  have htot : (Finset.univ : Finset (G.induce (S : Set V)ᶜ).ConnectedComponent).card =
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hcard_fc : fc.card = Nat.card {D : (G.induce (S : Set V)ᶜ).ConnectedComponent //
      IsCNC G S x D ∧ IsCNC G S y D} := card_filter_eq_natCard _
  change fc.card + fnc.card = _ at hsum
  omega

/-- In a finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`,
deleting any minimum cut-set `S` leaves at most `3` connected components. -/
theorem natCard_components_le_three_of_isMinCutSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) {S : Finset V} (hS : IsMinCutSet G S) :
    Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent ≤ 3 := by
  have hle := two_le_card_isMinCutSet hconn hfree hnoC4 hdeg hS
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hlow, hup⟩ := card_common_isCNC_bounds hfree hnoC4 hS hx hy hxy
  omega

/-- In a finite `{P₅, C₄}`-free simple graph `G`, if deleting a minimum cut-set `S` leaves
exactly `3` connected components, then any two distinct vertices `x, y ∈ S` have a unique
common CNC in `G - S`. -/
theorem existsUnique_common_isCNC_of_natCard_eq_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    {S : Finset V} (hS : IsMinCutSet G S)
    (hcard : Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent = 3)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃! D : (G.induce (S : Set V)ᶜ).ConnectedComponent, IsCNC G S x D ∧ IsCNC G S y D := by
  classical
  have hfin : Fintype (G.induce (S : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hlow, hup⟩ := card_common_isCNC_bounds hfree hnoC4 hS hx hy hxy
  rw [hcard] at hlow
  have hcard_fc := card_filter_eq_natCard
    (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦ IsCNC G S x D ∧ IsCNC G S y D)
  have h1 : (Finset.univ.filter fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦
      IsCNC G S x D ∧ IsCNC G S y D).card = 1 := by omega
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp h1
  have hmemD : D ∈ Finset.univ.filter (fun D : (G.induce (S : Set V)ᶜ).ConnectedComponent ↦
      IsCNC G S x D ∧ IsCNC G S y D) := by rw [hD]; exact Finset.mem_singleton_self D
  refine ⟨D, (Finset.mem_filter.mp hmemD).2, fun D' hD' ↦ ?_⟩
  have hmem : D' ∈ ({D} : Finset _) := hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ D', hD'⟩
  exact Finset.mem_singleton.mp hmem

/-- In a finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`,
every minimum cut-set `S` contains a pair of distinct nonadjacent vertices. -/
theorem exists_nonadj_pair_mem_isMinCutSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) {S : Finset V} (hS : IsMinCutSet G S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty_of_connected hconn
  have hcomp2 : 2 ≤ Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent :=
    (isCutSet_iff_two_le_natCard_connectedComponent G S).mp hS.1
  obtain ⟨D, hCNC⟩ := exists_cnc_of_two_le_natCard hfree hS hcomp2 hx
  have hDle : Nat.card D.supp ≤ 2 := natCard_component_le_two_of_isCNC hnoC4 hCNC
  obtain ⟨u, huD⟩ := D.nonempty_supp
  let NS := G.neighborFinset u.1 ∩ S
  by_cases hNS3 : 3 ≤ NS.card
  · by_contra hclique
    push Not at hclique
    have hu_not : u.1 ∉ NS := fun h ↦ u.2 (Finset.mem_inter.mp h).2
    have hcl : G.IsClique ((insert u.1 NS : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact (G.mem_neighborFinset u.1 b).mp (Finset.mem_inter.mp hb).1
      · exact ((G.mem_neighborFinset u.1 a).mp (Finset.mem_inter.mp ha).1).symm
      · exact hclique a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab
    have hcard4 : 4 ≤ (insert u.1 NS).card := by
      rw [Finset.card_insert_of_notMem hu_not]
      omega
    exact hnoC4 (isContained_cycleGraph_four_of_isNClique hcl hcard4)
  · obtain ⟨hsum, hsdiff_le⟩ := degree_split_of_mem_component G hdeg S huD
    have hNS2 : 2 ≤ NS.card := by
      dsimp only [NS]
      omega
    have hsdiff_pos : 1 ≤ (G.neighborFinset u.1 \ S).card := by
      dsimp only [NS] at hNS3
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hsdiff_pos
    rw [Finset.mem_sdiff, G.mem_neighborFinset] at hv
    have hvD : (⟨v, hv.2⟩ : ↥(S : Set V)ᶜ) ∈ D :=
      (D.mem_supp_congr_adj (show (G.induce (S : Set V)ᶜ).Adj u ⟨v, hv.2⟩ from hv.1)).mp huD
    have hxv : G.Adj x v := hCNC ⟨v, hv.2⟩ hvD
    have hxNS : x ∈ NS :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 x).mpr (hCNC u huD).symm, hx⟩
    have herase_pos : 0 < (NS.erase x).card := by
      rw [Finset.card_erase_of_mem hxNS]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp herase_pos
    rw [Finset.mem_erase] at hy
    have hyS : y ∈ S := (Finset.mem_inter.mp hy.2).2
    have huy : G.Adj u.1 y := (G.mem_neighborFinset u.1 y).mp (Finset.mem_inter.mp hy.2).1
    refine ⟨x, hx, y, hyS, hy.1.symm, fun hadj ↦ hnoC4 ?_⟩
    exact isContained_cycleGraph_four_of_adj huy.symm hv.1 hxv.symm hadj
      (ne_of_mem_sdiff_of_mem (u := ⟨v, hv.2⟩) hyS).symm (ne_of_mem_sdiff_of_mem hx)

end Claim1

/-! ### 4. Claim 2.2: Exactly Two Components After Deleting a Minimum Cut Set -/

section Claim2

private lemma not_adj_of_cnc_of_common_cnc {V : Type*} {G : SimpleGraph V}
    (hnoC4 : ¬ cycleGraph 4 ⊑ G) {S : Finset V} {x y : V} (hxy : x ≠ y)
    {D₁ D₂ : (G.induce (S : Set V)ᶜ).ConnectedComponent} (hD : D₁ ≠ D₂)
    (hx₁ : IsCNC G S x D₁) (hy₁ : IsCNC G S y D₁) (hx₂ : IsCNC G S x D₂)
    {u₁ u₂ : ↥(S : Set V)ᶜ} (hu₁ : u₁ ∈ D₁) (hu₂ : u₂ ∈ D₂) :
    ¬ G.Adj y u₂.1 := by
  intro hyu₂
  obtain ⟨hne, _⟩ := ne_and_not_adj_of_ne_component hD hu₁ hu₂
  exact hnoC4 (isContained_cycleGraph_four_of_adj (hx₁ u₁ hu₁) (hy₁ u₁ hu₁).symm
    hyu₂ (hx₂ u₂ hu₂).symm hxy hne)

/-- In a finite connected `{P₅, C₄}`-free simple graph `G` with minimum degree at least `3`,
deleting any minimum cut-set `S` leaves exactly `2` connected components. -/
theorem natCard_components_eq_two_of_isMinCutSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) {S : Finset V} (hS : IsMinCutSet G S) :
    Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent = 2 := by
  classical
  have h2le := (isCutSet_iff_two_le_natCard_connectedComponent G S).mp hS.1
  have hle3 := natCard_components_le_three_of_isMinCutSet hconn hfree hnoC4 hdeg hS
  by_contra hne2
  have h3 : Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent = 3 := by omega
  obtain ⟨x, hx, y, hy, hxy, hnxy⟩ :=
    exists_nonadj_pair_mem_isMinCutSet hconn hfree hnoC4 hdeg hS
  obtain ⟨D₁, ⟨hx₁, hy₁⟩, huniq⟩ :=
    existsUnique_common_isCNC_of_natCard_eq_three hfree hnoC4 hS h3 hx hy hxy
  have pick_other_cnc : ∀ {z : V}, z ∈ S → IsCNC G S z D₁ →
      ∃ D : (G.induce (S : Set V)ᶜ).ConnectedComponent, IsCNC G S z D ∧ D ≠ D₁ :=
    fun {z} hz hzD₁ ↦ by
      have hsub := natCard_isCNC_ge_sub_one_of_isMinCutSet hfree hS hz
      have hnt : Nontrivial {D : (G.induce (S : Set V)ᶜ).ConnectedComponent // IsCNC G S z D} :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨D, hDz⟩, hneD⟩ := exists_ne
        (⟨D₁, hzD₁⟩ : {D : (G.induce (S : Set V)ᶜ).ConnectedComponent // IsCNC G S z D})
      exact ⟨D, hDz, fun heq ↦ hneD (Subtype.ext heq)⟩
  obtain ⟨D₂, hx₂, hD₂₁⟩ := pick_other_cnc hx hx₁
  obtain ⟨D₃, hy₃, hD₃₁⟩ := pick_other_cnc hy hy₁
  have hD₂₃ : D₂ ≠ D₃ := fun heq ↦ hD₂₁ (huniq D₂ ⟨hx₂, heq ▸ hy₃⟩)
  obtain ⟨u₁, hu₁⟩ := D₁.nonempty_supp
  obtain ⟨u₂, hu₂⟩ := D₂.nonempty_supp
  obtain ⟨u₃, hu₃⟩ := D₃.nonempty_supp
  have hnu₃x : ¬ G.Adj u₃.1 x := fun h ↦
    not_adj_of_cnc_of_common_cnc hnoC4 hxy.symm hD₃₁.symm hy₁ hx₁ hy₃ hu₁ hu₃ h.symm
  have hnyu₂ : ¬ G.Adj y u₂.1 :=
    not_adj_of_cnc_of_common_cnc hnoC4 hxy hD₂₁.symm hx₁ hy₁ hx₂ hu₁ hu₂
  obtain ⟨h31_ne, hn31⟩ := ne_and_not_adj_of_ne_component hD₃₁ hu₃ hu₁
  obtain ⟨h32_ne, hn32⟩ := ne_and_not_adj_of_ne_component hD₂₃.symm hu₃ hu₂
  obtain ⟨h12_ne, hn12⟩ := ne_and_not_adj_of_ne_component hD₂₁.symm hu₁ hu₂
  have hnd : [u₃.1, y, u₁.1, x, u₂.1].Nodup := nodup_five
    (ne_of_mem_sdiff_of_mem hy) h31_ne (ne_of_mem_sdiff_of_mem hx) h32_ne
    (ne_of_mem_sdiff_of_mem hy).symm hxy.symm (ne_of_mem_sdiff_of_mem hy).symm
    (ne_of_mem_sdiff_of_mem hx) h12_ne (ne_of_mem_sdiff_of_mem hx).symm
  exact not_isInducedSubgraphFree_pathGraph_five_of_adj hnd
    (hy₃ u₃ hu₃).symm (hy₁ u₁ hu₁) (hx₁ u₁ hu₁).symm (hx₂ u₂ hu₂)
    hn31 hnu₃x hn32 (fun h ↦ hnxy h.symm) hnyu₂ hn12 hfree

end Claim2

/-! ### 5. Theorem 1.1: $C_4$ Containment in $P_5$-Free Graphs -/

section MainTheorem

private lemma not_top_of_not_isContained_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnoC4 : ¬ cycleGraph 4 ⊑ G)
    (hdeg : 3 ≤ G.minDegree) : G ≠ ⊤ := by
  intro htop
  have h4 := card_univ_ge_four_of_three_le_minDegree hdeg
  have hcl : G.IsClique (Finset.univ : Finset V) := by
    subst htop
    simp [isClique_iff]
  exact hnoC4 (isContained_cycleGraph_four_of_isNClique hcl (by simpa using h4))

private lemma adj_of_common_cnc_bridge {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {S : Finset V} {D₁ D₂ : (G.induce (S : Set V)ᶜ).ConnectedComponent} (hD : D₁ ≠ D₂)
    {u : ↥(S : Set V)ᶜ} (hu : u ∈ D₁) {a₁ b₁ : ↥(S : Set V)ᶜ} (ha₁ : a₁ ∈ D₂) (hb₁ : b₁ ∈ D₂)
    {a z : V} (hzS : z ∈ S) (haS : a ∈ S) (hza : z ≠ a)
    (hzu : G.Adj u.1 z) (hau : G.Adj a u.1) (haa₁ : G.Adj a a₁.1)
    (ha₁b₁ : G.Adj a₁.1 b₁.1) (hna_b₁ : ¬ G.Adj a b₁.1)
    (hnza₁ : ¬ G.Adj z a₁.1) (hnzb₁ : ¬ G.Adj z b₁.1) :
    G.Adj z a := by
  by_contra hnza
  obtain ⟨hua₁_ne, hnua₁⟩ := ne_and_not_adj_of_ne_component hD hu ha₁
  obtain ⟨hub₁_ne, hnub₁⟩ := ne_and_not_adj_of_ne_component hD hu hb₁
  have hnd : [z, u.1, a, a₁.1, b₁.1].Nodup := nodup_five
    (ne_of_mem_sdiff_of_mem hzS).symm hza (ne_of_mem_sdiff_of_mem hzS).symm
    (ne_of_mem_sdiff_of_mem hzS).symm
    (ne_of_mem_sdiff_of_mem haS) hua₁_ne hub₁_ne
    (ne_of_mem_sdiff_of_mem haS).symm (ne_of_mem_sdiff_of_mem haS).symm ha₁b₁.ne
  exact not_isInducedSubgraphFree_pathGraph_five_of_adj hnd
    hzu.symm hau.symm haa₁ ha₁b₁
    hnza hnza₁ hnzb₁ hnua₁ hnub₁ hna_b₁ hfree

/-- Every finite connected $P_5$-free simple graph with minimum degree at least `3` contains
a `4`-cycle. -/
theorem isContained_cycleGraph_four_of_connected_isInducedSubgraphFree_pathGraph_five
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    (hdeg : 3 ≤ G.minDegree) : cycleGraph 4 ⊑ G := by
  classical
  by_contra hnoC4
  have htop : G ≠ ⊤ := not_top_of_not_isContained_cycleGraph_four hnoC4 hdeg
  obtain ⟨S, hS, -⟩ := exists_isMinCutSet_of_connected_ne_top hconn htop
  obtain ⟨x, hx, y, hy, hxy, hnxy⟩ :=
    exists_nonadj_pair_mem_isMinCutSet hconn hfree hnoC4 hdeg hS
  have h2 := natCard_components_eq_two_of_isMinCutSet hconn hfree hnoC4 hdeg hS
  by_cases hcomm : ∃ D : (G.induce (S : Set V)ᶜ).ConnectedComponent,
      IsCNC G S x D ∧ IsCNC G S y D
  · obtain ⟨D₁, hxD₁, hyD₁⟩ := hcomm
    have hD1_card : Nat.card D₁.supp = 1 :=
      natCard_component_eq_one_of_common_isCNC hnoC4 hxy hxD₁ hyD₁
    have hnt : Nontrivial (G.induce (S : Set V)ᶜ).ConnectedComponent :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨D₂, hD₂₁⟩ := exists_ne D₁
    obtain ⟨u, huD₁⟩ := D₁.nonempty_supp
    obtain ⟨x₁, hx₁D₂, hxx₁⟩ := exists_adj_mem_component_of_isMinCutSet hS hx D₂
    obtain ⟨y₁, hy₁D₂, hyy₁⟩ := exists_adj_mem_component_of_isMinCutSet hS hy D₂
    have not_adj_other : ∀ {a b : V} {w : ↥(S : Set V)ᶜ}, w ∈ D₂ → a ≠ b →
        G.Adj a u.1 → G.Adj b u.1 → G.Adj a w.1 → ¬ G.Adj b w.1 :=
      fun {a b w} hw hab hau hbu haw hbw ↦ by
        obtain ⟨hu_ne, _⟩ := ne_and_not_adj_of_ne_component hD₂₁.symm huD₁ hw
        exact hnoC4 (isContained_cycleGraph_four_of_adj hau hbu.symm hbw haw.symm hab hu_ne)
    have hnyx₁ : ¬ G.Adj y x₁.1 := not_adj_other hx₁D₂ hxy (hxD₁ u huD₁) (hyD₁ u huD₁) hxx₁
    have hnxy₁ : ¬ G.Adj x y₁.1 := not_adj_other hy₁D₂ hxy.symm (hyD₁ u huD₁) (hxD₁ u huD₁) hyy₁
    have hx₁y₁_ne : x₁.1 ≠ y₁.1 := fun heq ↦ hnyx₁ (heq ▸ hyy₁)
    have hx₁y₁_adj : G.Adj x₁.1 y₁.1 := by
      by_contra hnx₁y₁
      obtain ⟨hux₁_ne, hnux₁⟩ := ne_and_not_adj_of_ne_component hD₂₁.symm huD₁ hx₁D₂
      obtain ⟨huy₁_ne, hnuy₁⟩ := ne_and_not_adj_of_ne_component hD₂₁.symm huD₁ hy₁D₂
      have hnd : [x₁.1, x, u.1, y, y₁.1].Nodup := nodup_five
        (ne_of_mem_sdiff_of_mem hx) hux₁_ne.symm (ne_of_mem_sdiff_of_mem hy) hx₁y₁_ne
        (ne_of_mem_sdiff_of_mem hx).symm hxy (ne_of_mem_sdiff_of_mem hx).symm
        (ne_of_mem_sdiff_of_mem hy) huy₁_ne (ne_of_mem_sdiff_of_mem hy).symm
      exact not_isInducedSubgraphFree_pathGraph_five_of_adj hnd
        hxx₁.symm (hxD₁ u huD₁) (hyD₁ u huD₁).symm hyy₁
        (fun h ↦ hnux₁ h.symm) (fun h ↦ hnyx₁ h.symm) hnx₁y₁ hnxy hnxy₁ hnuy₁ hfree
    obtain ⟨hsum, hsdiff_le⟩ := degree_split_of_mem_component G hdeg S huD₁
    let NS := G.neighborFinset u.1 ∩ S
    have hNS3 : 3 ≤ NS.card := by dsimp only [NS]; omega
    have hxNS : x ∈ NS :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 x).mpr (hxD₁ u huD₁).symm, hx⟩
    have hyNS : y ∈ NS :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 y).mpr (hyD₁ u huD₁).symm, hy⟩
    have hcard_er : 0 < ((NS.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyNS⟩),
        Finset.card_erase_of_mem hxNS]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_inter, G.mem_neighborFinset] at hz
    rcases hz with ⟨hzy, hzx, huz, hzS⟩
    have hnzx₁ : ¬ G.Adj z x₁.1 :=
      not_adj_other hx₁D₂ hzx.symm (hxD₁ u huD₁) huz.symm hxx₁
    have hnzy₁ : ¬ G.Adj z y₁.1 :=
      not_adj_other hy₁D₂ hzy.symm (hyD₁ u huD₁) huz.symm hyy₁
    have hzx_adj : G.Adj z x :=
      adj_of_common_cnc_bridge hfree hD₂₁.symm huD₁ hx₁D₂ hy₁D₂ hzS hx hzx huz
        (hxD₁ u huD₁) hxx₁ hx₁y₁_adj hnxy₁ hnzx₁ hnzy₁
    have hzy_adj : G.Adj z y :=
      adj_of_common_cnc_bridge hfree hD₂₁.symm huD₁ hy₁D₂ hx₁D₂ hzS hy hzy huz
        (hyD₁ u huD₁) hyy₁ hx₁y₁_adj.symm hnyx₁ hnzy₁ hnzx₁
    exact hnoC4 (isContained_cycleGraph_four_of_adj (hxD₁ u huD₁) (hyD₁ u huD₁).symm
      hzy_adj.symm hzx_adj hxy (ne_of_mem_sdiff_of_mem hzS))
  · push Not at hcomm
    obtain ⟨D₁, hxD₁⟩ := exists_cnc_of_two_le_natCard hfree hS (by omega) hx
    obtain ⟨D₂, hyD₂⟩ := exists_cnc_of_two_le_natCard hfree hS (by omega) hy
    have hD₁₂ : D₁ ≠ D₂ := fun heq ↦ hcomm D₁ hxD₁ (heq ▸ hyD₂)
    obtain ⟨y₁, hy₁D, hyy₁⟩ := exists_adj_mem_component_of_isMinCutSet hS hy D₁
    obtain ⟨x₁, hx₁D, hxx₁⟩ := exists_adj_mem_component_of_isMinCutSet hS hx D₂
    obtain ⟨hy₁x₁_ne, _⟩ := ne_and_not_adj_of_ne_component hD₁₂ hy₁D hx₁D
    exact hnoC4 (isContained_cycleGraph_four_of_adj (hxD₁ y₁ hy₁D) hyy₁.symm
      (hyD₂ x₁ hx₁D) hxx₁.symm hxy hy₁x₁_ne)

/-- Every finite $P_5$-free simple graph with minimum degree at least `3` contains a
`4`-cycle. -/
theorem isContained_cycleGraph_four_of_isInducedSubgraphFree_pathGraph_five
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) (hdeg : 3 ≤ G.minDegree) :
    cycleGraph 4 ⊑ G := by
  classical
  obtain ⟨v⟩ := nonempty_of_one_le_minDegree (by omega : 1 ≤ G.minDegree)
  let C := G.connectedComponentMk v
  have hfinC : Fintype C := Fintype.ofFinite C
  exact ConnectedComponent.isContained_of_toSimpleGraph C
    (isContained_cycleGraph_four_of_connected_isInducedSubgraphFree_pathGraph_five
      C.connected_toSimpleGraph (ConnectedComponent.isInducedSubgraphFree_toSimpleGraph hfree C)
      (ConnectedComponent.three_le_minDegree_toSimpleGraph hdeg C))

end MainTheorem

end Papers.arxiv_2109_01277
