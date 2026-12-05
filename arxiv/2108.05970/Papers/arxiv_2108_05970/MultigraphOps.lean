module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Tom Gur, Igor Shinkar,
   "Derandomization of Cell Sampling", arXiv:2108.05970, https://arxiv.org/abs/2108.05970.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05970.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Multigraph Subgraph, Contraction, and Cut-Degree Operations

Helper operations on `Combinatorics.Multigraph` supporting the proofs of Lemmas 5 and 6 of
Alexander Golovnev, Tom Gur, and Igor Shinkar, *Derandomization of Cell Sampling*
(`arXiv:2108.05970`):

* `restrictSym2`, `induceMultigraph`: induced submultigraph `G[U]` on a finite vertex subset.
* `contractSubset`, `contractSubset_card_verts`, `liftContractSet`: contracting a vertex subset
  `C` into a single vertex while removing edges with both endpoints in `C`.
* `cutEdges`, `sum_vertexDegree_eq_two_mul_spanned_add_cut`: cut-edge set and subset
  handshaking identity `∑ w ∈ P, deg_G(w) = 2 * |E(G[P])| + |cut(P, Pᶜ)|`.
* `card_verts_sub_one_le_card_edges_of_connected`: every connected finite multigraph has at
  least `|V| - 1` edges.
-/

public section

namespace Papers.arxiv_2108_05970

open Finset
open scoped BigOperators

section Ops

variable {V E : Type*}

/-- Restrict an unordered pair `z : Sym2 V` whose elements lie in `U` to `Sym2 U`. -/
noncomputable def restrictSym2 {U : Finset V} (z : Sym2 V) (hz : ∀ v ∈ z, v ∈ U) : Sym2 U := by
  classical
  have hne : U.Nonempty := by
    induction z using Sym2.ind with
    | _ a b => exact ⟨a, hz a (Sym2.mem_mk_left a b)⟩
  exact z.map fun v ↦ if hv : v ∈ U then ⟨v, hv⟩ else ⟨hne.choose, hne.choose_spec⟩

/-- Evaluating `restrictSym2` on a pair `s(a, b)`. -/
theorem restrictSym2_mk {U : Finset V} {a b : V} (h : ∀ v ∈ s(a, b), v ∈ U) :
    restrictSym2 s(a, b) h =
      s(⟨a, h a (Sym2.mem_mk_left a b)⟩, ⟨b, h b (Sym2.mem_mk_right a b)⟩) := by
  classical
  simp [restrictSym2, h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)]

/-- Membership characterization for `restrictSym2`. -/
theorem mem_restrictSym2_iff {U : Finset V} {z : Sym2 V} (hz : ∀ v ∈ z, v ∈ U) {u : U} :
    u ∈ restrictSym2 z hz ↔ u.1 ∈ z := by
  induction z using Sym2.ind with
  | _ a b =>
    rw [restrictSym2_mk]
    simp only [Sym2.mem_iff, Subtype.ext_iff]

/-- The induced submultigraph `G[U]` on vertex subset `U : Finset V`. -/
noncomputable def induceMultigraph (G : Combinatorics.Multigraph V E) [Fintype E]
    (U : Finset V) : Combinatorics.Multigraph U (spannedEdges G U) where
  ends e := restrictSym2 (G.ends e.1) (mem_spannedEdges_iff.mp e.2)

/-- Membership in the endpoints of an edge of `induceMultigraph G U`. -/
theorem mem_induceMultigraph_ends_iff [Fintype E] {G : Combinatorics.Multigraph V E}
    {U : Finset V} {e : spannedEdges G U} {u : U} :
    u ∈ (induceMultigraph G U).ends e ↔ u.1 ∈ G.ends e.1 :=
  mem_restrictSym2_iff (mem_spannedEdges_iff.mp e.2)

/-- Endpoint pair of an edge in `induceMultigraph G U`. -/
theorem induceMultigraph_ends_eq [Fintype E] (G : Combinatorics.Multigraph V E)
    (U : Finset V) (e : spannedEdges G U) :
    (induceMultigraph G U).ends e = restrictSym2 (G.ends e.1) (mem_spannedEdges_iff.mp e.2) := by
  rfl

/-- Incidence count of an edge in `induceMultigraph G U` matches its incidence count in `G`. -/
theorem induceMultigraph_edgeIncidenceCount [Fintype E] (G : Combinatorics.Multigraph V E)
    (U : Finset V) (u : U) (e : spannedEdges G U) :
    (induceMultigraph G U).edgeIncidenceCount u e = G.edgeIncidenceCount u.1 e.1 := by
  classical
  rcases G.exists_isLink e.1 with ⟨a, b, hab⟩
  have hmem : ∀ w ∈ s(a, b), w ∈ U := hab.ends_eq ▸ mem_spannedEdges_iff.mp e.2
  have hlink : (induceMultigraph G U).IsLink e
      ⟨a, hmem a (Sym2.mem_mk_left a b)⟩ ⟨b, hmem b (Sym2.mem_mk_right a b)⟩ := by
    rw [Combinatorics.Multigraph.isLink_iff]
    simp only [induceMultigraph]
    have heq : restrictSym2 (G.ends e.1) (mem_spannedEdges_iff.mp e.2) =
        restrictSym2 s(a, b) hmem := by
      congr 1; exact hab.ends_eq
    rw [heq, restrictSym2_mk]
  rw [(induceMultigraph G U).edgeIncidenceCount_of_isLink hlink u,
    G.edgeIncidenceCount_of_isLink hab u.1]
  simp only [Subtype.ext_iff]

/-- Vertex degree in `induceMultigraph G U` equals the sum of incidence counts over
`spannedEdges G U`. -/
theorem induceMultigraph_vertexDegree [Fintype E] (G : Combinatorics.Multigraph V E)
    (U : Finset V) (u : U) :
    (induceMultigraph G U).vertexDegree u =
      ∑ e ∈ spannedEdges G U, G.edgeIncidenceCount u.1 e := by
  rw [Combinatorics.Multigraph.vertexDegree_def]
  simp_rw [induceMultigraph_edgeIncidenceCount]
  exact Finset.sum_coe_sort (spannedEdges G U) fun e ↦ G.edgeIncidenceCount u.1 e

/-- Spanned edge counts in `induceMultigraph G U` match spanned edge counts in `G`. -/
theorem induceMultigraph_spannedEdgeCount [Fintype E] (G : Combinatorics.Multigraph V E)
    (U : Finset V) (S : Finset U) :
    spannedEdgeCount (induceMultigraph G U) S =
      spannedEdgeCount G (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  rw [spannedEdgeCount_eq_card, spannedEdgeCount_eq_card]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rw [mem_spannedEdges_iff] at he ⊢
    intro v hv
    have hvU : v ∈ U := mem_spannedEdges_iff.mp e.2 v hv
    have hmem : (⟨v, hvU⟩ : U) ∈ S :=
      he ⟨v, hvU⟩ ((mem_restrictSym2_iff (mem_spannedEdges_iff.mp e.2)).mpr hv)
    exact Finset.mem_map.mpr ⟨⟨v, hvU⟩, hmem, rfl⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    rw [mem_spannedEdges_iff] at he
    have heU : e ∈ spannedEdges G U := by
      rw [mem_spannedEdges_iff]
      intro v hv
      rcases Finset.mem_map.mp (he v hv) with ⟨u, _, rfl⟩
      exact u.2
    refine ⟨⟨e, heU⟩, ?_, rfl⟩
    rw [mem_spannedEdges_iff]
    intro u hu
    have huv : u.1 ∈ G.ends e := (mem_induceMultigraph_ends_iff (e := ⟨e, heU⟩)).mp hu
    rcases Finset.mem_map.mp (he u.1 huv) with ⟨w, hwS, hwu⟩
    have : w = u := Subtype.ext hwu
    exact this ▸ hwS

/-- Projection collapsing a vertex subset `C` to `none` and keeping `V \ C` as `some ⟨u, hu⟩`. -/
noncomputable def contractProj (C : Finset V) (u : V) : Option {w : V // w ∉ C} := by
  classical
  exact if h : u ∈ C then none else some ⟨u, h⟩

/-- `contractProj C u = none` iff `u ∈ C`. -/
theorem contractProj_eq_none_iff {C : Finset V} {u : V} :
    contractProj C u = none ↔ u ∈ C := by
  classical
  simp only [contractProj]
  split_ifs with h <;> simp [h]

/-- `contractProj C u = some w` iff `u = w.1`. -/
theorem contractProj_eq_some_iff {C : Finset V} {u : V} {w : {x : V // x ∉ C}} :
    contractProj C u = some w ↔ u = w.1 := by
  classical
  simp only [contractProj]
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    exact w.2 h
  · simp [Subtype.ext_iff]

/-- Contract a vertex subset `C : Finset V` into a single vertex `none`, deleting all edges
with both endpoints in `C`. -/
noncomputable def contractSubset [Fintype E] (G : Combinatorics.Multigraph V E)
    (C : Finset V) :
    Combinatorics.Multigraph (Option {u : V // u ∉ C}) {e : E // e ∉ spannedEdges G C} where
  ends e := (G.ends e.1).map (contractProj C)

/-- Number of vertices after contracting `C`: `|V| - |C| + 1`. -/
theorem contractSubset_card_verts [Fintype V] [DecidableEq V] (C : Finset V) :
    Fintype.card (Option {u : V // u ∉ C}) = Fintype.card V - C.card + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]

/-- Number of edges after contracting `C`: `|E| - spannedEdgeCount G C`. -/
theorem contractSubset_card_edges [Fintype E] [DecidableEq E] (G : Combinatorics.Multigraph V E)
    (C : Finset V) :
    Fintype.card {e : E // e ∉ spannedEdges G C} = Fintype.card E - spannedEdgeCount G C := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, spannedEdgeCount_eq_card]

/-- Uncontracted vertices preserve their exact degree under `contractSubset`. -/
theorem contractSubset_vertexDegree_some [Fintype E] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (C : Finset V) (w : {u : V // u ∉ C}) :
    (contractSubset G C).vertexDegree (some w) = G.vertexDegree w.1 := by
  classical
  rw [Combinatorics.Multigraph.vertexDegree_def, Combinatorics.Multigraph.vertexDegree_def]
  have hinc : ∀ e : {e : E // e ∉ spannedEdges G C},
      (contractSubset G C).edgeIncidenceCount (some w) e = G.edgeIncidenceCount w.1 e.1 := by
    intro e
    rcases G.exists_isLink e.1 with ⟨a, b, hab⟩
    have hlink : (contractSubset G C).IsLink e (contractProj C a) (contractProj C b) := by
      rw [Combinatorics.Multigraph.isLink_iff]
      simp [contractSubset, hab.ends_eq]
    rw [(contractSubset G C).edgeIncidenceCount_of_isLink hlink (some w),
      G.edgeIncidenceCount_of_isLink hab w.1]
    simp only [contractProj_eq_some_iff]
  simp_rw [hinc]
  have hsum : ∑ e : {e : E // e ∉ spannedEdges G C}, G.edgeIncidenceCount w.1 e.1 =
      ∑ e ∈ (spannedEdges G C)ᶜ, G.edgeIncidenceCount w.1 e := by
    refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e _; exact Finset.mem_compl.mpr e.2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, Finset.mem_compl.mp he⟩, Finset.mem_univ _, rfl⟩
  rw [hsum]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  have heC : e ∈ spannedEdges G C := by simpa using he
  rw [G.edgeIncidenceCount_eq_zero_iff]
  intro hw_mem
  exact w.2 (mem_spannedEdges_iff.mp heC w.1 hw_mem)

/-- The contracted vertex `none` has degree `≥ 1` whenever some edge crosses out of `C`. -/
theorem contractSubset_vertexDegree_none_pos [Fintype E] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (C : Finset V)
    (hcross : ∃ e : E, (∃ u ∈ C, u ∈ G.ends e) ∧ (∃ w ∉ C, w ∈ G.ends e)) :
    1 ≤ (contractSubset G C).vertexDegree none := by
  obtain ⟨e, ⟨u, huC, hue⟩, ⟨w, hwC, hwe⟩⟩ := hcross
  have he_not : e ∉ spannedEdges G C := fun h ↦ hwC (mem_spannedEdges_iff.mp h w hwe)
  have hpos : 0 < (contractSubset G C).vertexDegree none := by
    rw [Combinatorics.Multigraph.vertexDegree_pos_iff,
      Combinatorics.Multigraph.not_isIsolated_iff]
    refine ⟨⟨e, he_not⟩, ?_⟩
    simp only [contractSubset, Sym2.mem_map]
    exact ⟨u, hue, contractProj_eq_none_iff.mpr huC⟩
  omega

/-- Lift a vertex subset `S'` of `contractSubset G C` back to `V` by replacing `none` with `C`. -/
noncomputable def liftContractSet (C : Finset V)
    (S' : Finset (Option {u : V // u ∉ C})) : Finset V := by
  classical
  exact C ∪ S'.biUnion fun o ↦ match o with | none => ∅ | some u => {u.1}

/-- Cardinality of `liftContractSet C S'`. -/
theorem card_liftContractSet [DecidableEq V] (C : Finset V)
    (S' : Finset (Option {u : V // u ∉ C})) :
    (liftContractSet C S').card = C.card + S'.card - (if none ∈ S' then 1 else 0) := by
  classical
  let T : Finset V := S'.biUnion fun o ↦ match o with | none => ∅ | some u => {u.1}
  have hdisj : Disjoint C T := by
    rw [Finset.disjoint_right]
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨o, _, hxo⟩
    cases o with
    | none => simp at hxo
    | some u => rw [Finset.mem_singleton.mp hxo]; exact u.2
  have hcardT : T.card = (S'.erase none).card := by
    refine Finset.card_bij (fun x hx ↦
      some ⟨x, fun hxC ↦ Finset.disjoint_left.mp hdisj hxC hx⟩) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨o, ho, hxo⟩
      cases o with
      | none => simp at hxo
      | some u =>
        rw [Finset.mem_erase]
        refine ⟨by simp, ?_⟩
        have hxu : x = u.1 := Finset.mem_singleton.mp hxo
        have hxnot : x ∉ C := fun hxC ↦ Finset.disjoint_left.mp hdisj hxC hx
        have hsub : (⟨x, hxnot⟩ : {w : V // w ∉ C}) = u := Subtype.ext hxu
        simpa [hsub] using ho
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val (Option.some.inj h)
    · intro o ho
      rw [Finset.mem_erase] at ho
      cases o with
      | none => exact absurd rfl ho.1
      | some u =>
        have huT : u.1 ∈ T := Finset.mem_biUnion.mpr ⟨some u, ho.2, Finset.mem_singleton_self _⟩
        exact ⟨u.1, huT, rfl⟩
  have hl_eq : liftContractSet C S' = C ∪ T := by
    ext x
    simp [liftContractSet, T]
  rw [hl_eq, Finset.card_union_of_disjoint hdisj, hcardT]
  by_cases hnone : none ∈ S'
  · simp only [hnone, ↓reduceIte, Finset.card_erase_of_mem hnone]
    have h1 : 1 ≤ S'.card := Finset.card_pos.mpr ⟨none, hnone⟩
    omega
  · simp only [hnone, ↓reduceIte, Finset.erase_eq_of_notMem hnone]
    omega

/-- Spanned edges in `G` under `liftContractSet C S'` include all edges spanned by `C` plus all
edges spanned by `S'` in `contractSubset G C`. -/
theorem liftContractSet_spannedEdgeCount [Fintype E] [DecidableEq E]
    (G : Combinatorics.Multigraph V E) (C : Finset V)
    (S' : Finset (Option {u : V // u ∉ C})) :
    spannedEdgeCount G C + spannedEdgeCount (contractSubset G C) S' ≤
      spannedEdgeCount G (liftContractSet C S') := by
  classical
  let E₂ : Finset E := (spannedEdges (contractSubset G C) S').map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint (spannedEdges G C) E₂ := by
    rw [Finset.disjoint_right]
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    exact e'.2
  have hsub : spannedEdges G C ∪ E₂ ⊆ spannedEdges G (liftContractSet C S') := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact spannedEdges_mono (by simp [liftContractSet]) h1
    · rcases Finset.mem_map.mp h2 with ⟨e', he', rfl⟩
      rw [mem_spannedEdges_iff] at he' ⊢
      intro v hv
      simp only [liftContractSet, Finset.mem_union]
      by_cases hvC : v ∈ C
      · exact Or.inl hvC
      · have hproj : some ⟨v, hvC⟩ ∈ (contractSubset G C).ends e' := by
          simp only [contractSubset, Sym2.mem_map]
          exact ⟨v, hv, contractProj_eq_some_iff.mpr rfl⟩
        have hmemS' : some ⟨v, hvC⟩ ∈ S' := he' _ hproj
        exact Or.inr (Finset.mem_biUnion.mpr ⟨some ⟨v, hvC⟩, hmemS', Finset.mem_singleton_self v⟩)
  have hcard : (spannedEdges G C ∪ E₂).card =
      spannedEdgeCount G C + spannedEdgeCount (contractSubset G C) S' := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
      spannedEdgeCount_eq_card, spannedEdgeCount_eq_card]
  rw [← hcard, spannedEdgeCount_eq_card]
  exact Finset.card_le_card hsub

/-- The finset of edges of `G` with one endpoint in `P` and one endpoint outside `P`. -/
noncomputable def cutEdges [Fintype E] (G : Combinatorics.Multigraph V E)
    (P : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ (∃ u ∈ P, u ∈ G.ends e) ∧ (∃ w ∉ P, w ∈ G.ends e)

/-- Membership characterization for `cutEdges G P`. -/
theorem mem_cutEdges_iff [Fintype E] {G : Combinatorics.Multigraph V E} {P : Finset V} {e : E} :
    e ∈ cutEdges G P ↔ (∃ u ∈ P, u ∈ G.ends e) ∧ (∃ w ∉ P, w ∈ G.ends e) := by
  classical
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Subset handshaking identity:
`∑ w ∈ P, deg_G(w) = 2 * spannedEdgeCount G P + (cutEdges G P).card`. -/
theorem sum_vertexDegree_eq_two_mul_spanned_add_cut [Fintype E]
    (G : Combinatorics.Multigraph V E) (P : Finset V) :
    ∑ w ∈ P, G.vertexDegree w = 2 * spannedEdgeCount G P + (cutEdges G P).card := by
  classical
  simp_rw [Combinatorics.Multigraph.vertexDegree_def]
  rw [Finset.sum_comm]
  have hterm : ∀ e : E,
      ∑ w ∈ P, G.edgeIncidenceCount w e =
        (if e ∈ spannedEdges G P then 2 else 0) + (if e ∈ cutEdges G P then 1 else 0) := by
    intro e
    rcases G.exists_isLink e with ⟨a, b, hab⟩
    simp_rw [G.edgeIncidenceCount_of_isLink hab]
    rw [Finset.sum_add_distrib]
    have ha_sum : ∑ w ∈ P, (if a = w then (1 : ℕ) else 0) = if a ∈ P then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    have hb_sum : ∑ w ∈ P, (if b = w then (1 : ℕ) else 0) = if b ∈ P then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    rw [ha_sum, hb_sum]
    have hsp : e ∈ spannedEdges G P ↔ a ∈ P ∧ b ∈ P := mem_spannedEdges_of_isLink hab
    have hct : e ∈ cutEdges G P ↔ (a ∈ P ∧ b ∉ P) ∨ (b ∈ P ∧ a ∉ P) := by
      rw [mem_cutEdges_iff, hab.ends_eq]
      constructor
      · rintro ⟨⟨u, huP, hu⟩, ⟨w, hwP, hw⟩⟩
        rw [Sym2.mem_iff] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · exact absurd huP hwP
        · exact Or.inl ⟨huP, hwP⟩
        · exact Or.inr ⟨huP, hwP⟩
        · exact absurd huP hwP
      · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
        · exact ⟨⟨a, ha, Sym2.mem_mk_left a b⟩, ⟨b, hb, Sym2.mem_mk_right a b⟩⟩
        · exact ⟨⟨b, hb, Sym2.mem_mk_right a b⟩, ⟨a, ha, Sym2.mem_mk_left a b⟩⟩
    by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
    · have h1 : e ∈ spannedEdges G P := hsp.mpr ⟨ha, hb⟩
      have h2 : e ∉ cutEdges G P := by rw [hct]; simp [ha, hb]
      simp [ha, hb, h1, h2]
    · have h1 : e ∉ spannedEdges G P := by rw [hsp]; simp [ha, hb]
      have h2 : e ∈ cutEdges G P := hct.mpr (Or.inl ⟨ha, hb⟩)
      simp [ha, hb, h1, h2]
    · have h1 : e ∉ spannedEdges G P := by rw [hsp]; simp [ha, hb]
      have h2 : e ∈ cutEdges G P := hct.mpr (Or.inr ⟨hb, ha⟩)
      simp [ha, hb, h1, h2]
    · have h1 : e ∉ spannedEdges G P := by rw [hsp]; simp [ha, hb]
      have h2 : e ∉ cutEdges G P := by rw [hct]; simp [ha, hb]
      simp [ha, hb, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm _ 2, mul_one]
  have h1 : (Finset.univ.filter fun e : E ↦ e ∈ spannedEdges G P) = spannedEdges G P := by
    ext e; simp
  have h2 : (Finset.univ.filter fun e : E ↦ e ∈ cutEdges G P) = cutEdges G P := by
    ext e; simp
  rw [h1, h2, spannedEdgeCount_eq_card]

/-- Every connected finite multigraph has at least `|V| - 1` edges. -/
theorem card_verts_sub_one_le_card_edges_of_connected [Fintype V] [Fintype E]
    (G : Combinatorics.Multigraph V E) (hconn : G.toSimpleGraph.Connected) :
    Fintype.card V - 1 ≤ Fintype.card E := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hparent : ∀ u : {w : V // w ≠ v₀},
      ∃ e : E, ∃ p : V, G.IsLink e p u.1 ∧
        G.toSimpleGraph.dist v₀ p + 1 = G.toSimpleGraph.dist v₀ u.1 := by
    rintro ⟨u, hu⟩
    have hr := hconn v₀ u
    have hpos : 0 < G.toSimpleGraph.dist v₀ u := hr.pos_dist_of_ne hu.symm
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have hex : ∃ w' : G.toSimpleGraph.Walk u v₀, w'.length = G.toSimpleGraph.dist v₀ u :=
      ⟨w.reverse, by simpa using hw⟩
    obtain ⟨w', hw'⟩ := hex
    cases w' with
    | nil => exact absurd rfl hu
    | @cons _ p _ hadj w'' =>
      rw [SimpleGraph.Walk.length_cons] at hw'
      have hdp_le : G.toSimpleGraph.dist v₀ p ≤ w''.length := by
        simpa using SimpleGraph.dist_le w''.reverse
      have hdu_le : G.toSimpleGraph.dist v₀ u ≤ G.toSimpleGraph.dist v₀ p + 1 := by
        have htri := hconn.dist_triangle (u := v₀) (v := p) (w := u)
        have hadj1 : G.toSimpleGraph.dist p u = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      have hdp : G.toSimpleGraph.dist v₀ p + 1 = G.toSimpleGraph.dist v₀ u := by omega
      obtain ⟨_, e, he⟩ := (G.adj_iff).mp ((G.toSimpleGraph_adj).mp hadj.symm)
      exact ⟨e, p, (G.isLink_iff).mpr he, hdp⟩
  let f : {w : V // w ≠ v₀} → E := fun u ↦ (hparent u).choose
  have hinj : Function.Injective f := by
    intro u₁ u₂ hEq
    obtain ⟨p₁, hl₁, hd₁⟩ := (hparent u₁).choose_spec
    obtain ⟨p₂, hl₂, hd₂⟩ := (hparent u₂).choose_spec
    have hends : s(p₁, u₁.1) = s(p₂, u₂.1) := by
      rw [← hl₁.ends_eq, ← hl₂.ends_eq]; exact congrArg G.ends hEq
    rcases Sym2.eq_iff.mp hends with ⟨_, hu⟩ | ⟨hpu1, hpu2⟩
    · exact Subtype.ext hu
    · exfalso
      rw [hpu1] at hd₁
      rw [← hpu2] at hd₂
      omega
  have hle := Fintype.card_le_of_injective f hinj
  have hcard_eq : Fintype.card {w : V // w = v₀} = 1 := Fintype.card_unique
  have hcard : Fintype.card {w : V // w ≠ v₀} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, hcard_eq]
  omega

end Ops

end Papers.arxiv_2108_05970
