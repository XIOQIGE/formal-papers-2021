module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.SteinerTrees

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Preprocessing: Seed Trees and Graph Simplification

This module formalizes the preprocessing techniques of Section 4.1 (`main.tex:771-789`) of Yuya
Sasaki's *Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram*
(`arXiv:2104.06696`):

- **Seed tree selection (`main.tex:775-777`)**: `isMinimalSteinerTree_of_le` proves that every
  minimal Steiner tree of a subgraph (such as the union of seed trees) is a minimal Steiner tree
  of the original graph with identical cost.
- **Loop deletion (`main.tex:788`)**: `not_mem_isSteinerTree_diag` shows that self-loops never
  appear in any Steiner tree.
- **Series-parallel degree-2 contraction (`main.tex:787`)**: `contractDegreeTwoEquiv` and
  `contractDegreeTwo_cost_eq` establish a cost-preserving bijection between minimal Steiner trees
  before and after contracting a degree-2 non-terminal vertex `v` into an edge of summed weight
  `c s(v, a) + c s(v, b)`.
-/

public section

namespace Papers.arxiv_2104_06696

open SimpleGraph

section Preprocessing

variable {V : Type*}

/-- Loop deletion (`main.tex:788`): no diagonal (self-loop) `s(v, v)` ever belongs to any
Steiner tree of a graph `G`. -/
theorem not_mem_isSteinerTree_diag {G : SimpleGraph V} {T : Finset V} {S : Finset (Sym2 V)}
    (hS : IsSteinerTree G T S) (v : V) : s(v, v) ∉ S :=
  fun h ↦ G.not_isDiag_of_mem_edgeSet (hS.subset_edgeSet h) rfl

variable [DecidableEq V]

/-- Seed-tree union monotonicity (`main.tex:775-777`): any minimal Steiner tree of a subgraph
`H ≤ G` (such as the union of seed trees) is a minimal Steiner tree of `G` with the same cost. -/
theorem isMinimalSteinerTree_of_le {H G : SimpleGraph V} (hHG : H ≤ G) {T : Finset V}
    {S : Finset (Sym2 V)} (hS : IsMinimalSteinerTree H T S) :
    IsMinimalSteinerTree G T S := by
  refine ⟨⟨hS.isSteinerTree.subset_edgeSet.trans (SimpleGraph.edgeSet_mono hHG),
    hS.isSteinerTree.isTree⟩, fun e heS hGe ↦ ?_⟩
  exact hS.not_erase e heS
    ⟨(Finset.coe_subset.mpr (Finset.erase_subset e S)).trans hS.isSteinerTree.subset_edgeSet,
      hGe.isTree⟩

/-- Graph obtained by deleting vertex `v` (of degree 2 with non-adjacent neighbors `a, b`)
and adding the contracted edge `s(a, b)` (`main.tex:787`). -/
def contractDegreeTwoGraph (G : SimpleGraph V) (a b : V) (v : V) : SimpleGraph V :=
  (G.deleteEdges {e | v ∈ e}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

/-- Cost function on the contracted graph assigning `c s(v, a) + c s(v, b)` to the new edge
`s(a, b)` (`main.tex:787`). -/
@[expose] def contractDegreeTwoCost {W : Type*} [AddCommMonoid W] (c : Sym2 V → W)
    (v a b : V) (e : Sym2 V) : W :=
  if e = s(a, b) then c s(v, a) + c s(v, b) else c e

/-- Forward edge-set map for degree-2 contraction: replaces `{s(v, a), s(v, b)}` by `s(a, b)`
when `v` is used, and leaves `S` unchanged otherwise. -/
@[expose] def contractEdges (v a b : V) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if s(v, a) ∈ S then insert s(a, b) ((S.erase s(v, a)).erase s(v, b)) else S

/-- Inverse edge-set map for degree-2 contraction: expands `s(a, b)` back into
`s(v, a)` and `s(v, b)`. -/
@[expose] def expandEdges (v a b : V) (S' : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if s(a, b) ∈ S' then insert s(v, a) (insert s(v, b) (S'.erase s(a, b))) else S'

/-- Forward direction of degree-2 contraction (`main.tex:787`): preserves minimal Steiner trees
and left-inverts under `expandEdges`. -/
theorem contractDegreeTwo_forward {G : SimpleGraph V} {T : Finset V}
    (hT : 2 ≤ T.card) {v a b : V} (hvT : v ∉ T) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnab : ¬ G.Adj a b)
    (hdeg2 : ∀ w, G.Adj v w → w = a ∨ w = b)
    {S : Finset (Sym2 V)} (hS : IsMinimalSteinerTree G T S) :
    IsMinimalSteinerTree (contractDegreeTwoGraph G a b v) T (contractEdges v a b S) ∧
      expandEdges v a b (contractEdges v a b S) = S := by
  classical
  have hleaves :=
    (isMinimalSteinerTree_iff_leaves_subset_terminals hT hS.isSteinerTree).mp hS
  have hv_ne_a : v ≠ a := hva.ne
  have hv_ne_b : v ≠ b := hvb.ne
  have he_ab_not_S : s(a, b) ∉ S := fun h ↦ hnab (hS.isSteinerTree.subset_edgeSet h)
  have he_ne_va_vb : s(v, a) ≠ s(v, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hv_ne_b h1
  have hv_edges : ∀ e ∈ S, v ∈ e → e = s(v, a) ∨ e = s(v, b) := by
    intro e heS hve
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := hS.isSteinerTree.subset_edgeSet heS
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · rcases hdeg2 y hxy with rfl | rfl <;> simp
      · rcases hdeg2 x hxy.symm with rfl | rfl
        · left; exact Sym2.eq_swap
        · right; exact Sym2.eq_swap
  have hva_iff_hvb : s(v, a) ∈ S ↔ s(v, b) ∈ S := by
    constructor
    · intro haS
      by_contra hbS
      have hfilt : S.filter (v ∈ ·) = {s(v, a)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heS, hve⟩
          rcases hv_edges e heS hve with rfl | rfl
          · rfl
          · exact absurd heS hbS
        · rintro rfl; exact ⟨haS, by simp⟩
      have hdeg1 : incidentCount S v = 1 := by
        rw [incidentCount_eq_card_filter, hfilt, Finset.card_singleton]
      exact hvT (hleaves v hdeg1)
    · intro hbS
      by_contra haS
      have hfilt : S.filter (v ∈ ·) = {s(v, b)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heS, hve⟩
          rcases hv_edges e heS hve with rfl | rfl
          · exact absurd heS haS
          · rfl
        · rintro rfl; exact ⟨hbS, by simp⟩
      have hdeg1 : incidentCount S v = 1 := by
        rw [incidentCount_eq_card_filter, hfilt, Finset.card_singleton]
      exact hvT (hleaves v hdeg1)
  have hG'_edge : ∀ e ∈ S, v ∉ e → e ∈ (contractDegreeTwoGraph G a b v).edgeSet := by
    intro e heS hve
    induction e using Sym2.ind with
    | _ x y =>
      left
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hS.isSteinerTree.subset_edgeSet heS, hve⟩
  have hab_G' : s(a, b) ∈ (contractDegreeTwoGraph G a b v).edgeSet := by
    right
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨rfl, hab⟩
  by_cases haS : s(v, a) ∈ S
  · have hbS : s(v, b) ∈ S := hva_iff_hvb.mp haS
    let S₀ := (S.erase s(v, a)).erase s(v, b)
    have hce : contractEdges v a b S = insert s(a, b) S₀ := by simp [contractEdges, haS, S₀]
    have hS₀_no_v : ∀ e ∈ S₀, v ∉ e := by
      intro e he hve
      have h1 := Finset.mem_erase.mp he
      have h2 := Finset.mem_erase.mp h1.2
      rcases hv_edges e h2.2 hve with rfl | rfl
      · exact h2.1 rfl
      · exact h1.1 rfl
    have hab_not_S₀ : s(a, b) ∉ S₀ := fun h ↦
      he_ab_not_S (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hS'_sub : ((insert s(a, b) S₀ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        (contractDegreeTwoGraph G a b v).edgeSet := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_insert] at he
      rcases he with rfl | he₀
      · exact hab_G'
      · exact hG'_edge e (Finset.erase_subset _ _ (Finset.erase_subset _ _ he₀)) (hS₀_no_v e he₀)
    have hexpand : expandEdges v a b (contractEdges v a b S) = S := by
      rw [hce]
      simp only [expandEdges, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hab_not_S₀]
      ext e
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, _, heS⟩) <;> assumption
      · intro heS
        by_cases h1 : e = s(v, a)
        · exact Or.inl h1
        · by_cases h2 : e = s(v, b)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, heS⟩)
    have hS_eq : S = insert s(v, a) (insert s(v, b) S₀) := by
      rw [← hexpand, hce]; simp [expandEdges, hab_not_S₀]
    have hva_not : s(v, a) ∉ insert s(v, b) S₀ := by
      simp only [S₀, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨he_ne_va_vb, fun h ↦ h.2.1 rfl⟩
    have hvb_not : s(v, b) ∉ S₀ := Finset.notMem_erase _ _
    have hVsub : treeVerts T (insert s(a, b) S₀) = treeVerts T S \ {v} := by
      ext x
      constructor
      · rintro (hxT | ⟨e, he, hxe⟩)
        · exact ⟨Or.inl hxT, fun hxv ↦ hvT (hxv ▸ hxT)⟩
        · rcases Finset.mem_insert.mp he with rfl | he₀
          · rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact ⟨mem_treeVerts_of_mem_edge haS (by simp), hv_ne_a.symm⟩
            · exact ⟨mem_treeVerts_of_mem_edge hbS (by simp), hv_ne_b.symm⟩
          · exact ⟨mem_treeVerts_of_mem_edge
              (Finset.erase_subset _ _ (Finset.erase_subset _ _ he₀)) hxe,
              fun hxv ↦ hS₀_no_v e he₀ (hxv ▸ hxe)⟩
      · rintro ⟨hxT | ⟨e, heS, hxe⟩, hxv⟩
        · exact Or.inl hxT
        · by_cases h1 : e = s(v, a)
          · subst h1
            rcases Sym2.mem_iff.mp hxe with hxv' | hxa
            · exact absurd hxv' hxv
            · exact Or.inr ⟨s(a, b), Finset.mem_insert_self _ _, hxa ▸ by simp⟩
          · by_cases h2 : e = s(v, b)
            · subst h2
              rcases Sym2.mem_iff.mp hxe with hxv' | hxb
              · exact absurd hxv' hxv
              · exact Or.inr ⟨s(a, b), Finset.mem_insert_self _ _, hxb ▸ by simp⟩
            · exact Or.inr ⟨e, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, heS⟩⟩), hxe⟩
    have hdeg_eq : ∀ x, x ≠ v → incidentCount (insert s(a, b) S₀) x = incidentCount S x := by
      intro x hxv
      rw [incidentCount_insert hab_not_S₀ x, hS_eq, incidentCount_insert hva_not x,
        incidentCount_insert hvb_not x]
      by_cases hxa : x = a
      · rw [hxa]; simp [hv_ne_a.symm, hab]
      · by_cases hxb : x = b
        · rw [hxb]; simp [hv_ne_b.symm, hab.symm]
        · simp [hxv, hxa, hxb]
    let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    let H' := SimpleGraph.fromEdgeSet ((insert s(a, b) S₀ : Finset (Sym2 V)) : Set (Sym2 V))
    have hconn' : (H'.induce (treeVerts T (insert s(a, b) S₀))).Connected := by
      have hTne : Nonempty (treeVerts T (insert s(a, b) S₀)) := by
        obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact ⟨⟨t₁, mem_treeVerts_of_mem_terminals ht₁⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have hx' : x.1 ∈ treeVerts T S \ {v} := by rw [← hVsub]; exact x.2
      have hy' : y.1 ∈ treeVerts T S \ {v} := by rw [← hVsub]; exact y.2
      obtain ⟨w⟩ := hS.isSteinerTree.isTree.connected ⟨x.1, hx'.1⟩ ⟨y.1, hy'.1⟩
      let p := w.toPath
      have hlift : ∀ (n : ℕ) {u₁ u₂ : treeVerts T S} (q : (H.induce (treeVerts T S)).Walk u₁ u₂),
          q.length ≤ n → q.IsPath → (hu1v : u₁.1 ≠ v) → (hu2v : u₂.1 ≠ v) →
          (H'.induce (treeVerts T (insert s(a, b) S₀))).Reachable
            ⟨u₁.1, by rw [hVsub]; exact ⟨u₁.2, hu1v⟩⟩
            ⟨u₂.1, by rw [hVsub]; exact ⟨u₂.2, hu2v⟩⟩ := by
        intro n
        induction n with
        | zero =>
          intro u₁ u₂ q hlen _ _ _
          cases q with
          | nil => exact Reachable.refl _
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro u₁ u₂ q hlen hqp hu1v hu2v
          cases q with
          | nil => exact Reachable.refl _
          | @cons _ x₂ _ hx12 q' =>
            by_cases hx2v : x₂.1 = v
            · cases q' with
              | nil => exact absurd hx2v hu2v
              | @cons _ y₂ _ hy12 q'' =>
                have h1 : s(u₁.1, v) ∈ S :=
                  hx2v ▸ (fromEdgeSet_adj_iff_of_subset hS.isSteinerTree.subset_edgeSet).mp hx12
                have h2 : s(v, y₂.1) ∈ S :=
                  hx2v ▸ (fromEdgeSet_adj_iff_of_subset hS.isSteinerTree.subset_edgeSet).mp hy12
                have hy2v : y₂.1 ≠ v := fun h ↦ hy12.ne (Subtype.ext (hx2v.trans h.symm))
                have hu1y2 : u₁.1 ≠ y₂.1 := by
                  intro h
                  have hnd := hqp.support_nodup
                  rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  have heq : y₂ = u₁ := Subtype.ext h.symm
                  exact hnd.1 (Or.inr (heq ▸ Walk.start_mem_support q''))
                have hu1_ab : u₁.1 = a ∨ u₁.1 = b := by
                  rcases hv_edges _ h1 (by simp) with hEq | hEq
                  · rcases Sym2.eq_iff.mp hEq with ⟨h', _⟩ | ⟨h', _⟩
                    · exact absurd h' hu1v
                    · exact Or.inl h'
                  · rcases Sym2.eq_iff.mp hEq with ⟨h', _⟩ | ⟨h', _⟩
                    · exact absurd h' hu1v
                    · exact Or.inr h'
                have hy2_ab : y₂.1 = a ∨ y₂.1 = b := by
                  rcases hv_edges _ h2 (by simp) with hEq | hEq
                  · rcases Sym2.eq_iff.mp hEq with ⟨_, h'⟩ | ⟨_, h'⟩
                    · exact Or.inl h'
                    · exact absurd h' hy2v
                  · rcases Sym2.eq_iff.mp hEq with ⟨_, h'⟩ | ⟨_, h'⟩
                    · exact Or.inr h'
                    · exact absurd h' hy2v
                have hadj_ab : H'.Adj u₁.1 y₂.1 := by
                  rw [fromEdgeSet_adj_iff_of_subset hS'_sub]
                  rcases hu1_ab with hu1 | hu1 <;> rcases hy2_ab with hy2 | hy2
                  · exact absurd (hu1.trans hy2.symm) hu1y2
                  · rw [hu1, hy2]; exact Finset.mem_insert_self _ _
                  · rw [hu1, hy2, Sym2.eq_swap]; exact Finset.mem_insert_self _ _
                  · exact absurd (hu1.trans hy2.symm) hu1y2
                have hstep : (H'.induce (treeVerts T (insert s(a, b) S₀))).Adj
                    ⟨u₁.1, by rw [hVsub]; exact ⟨u₁.2, hu1v⟩⟩
                    ⟨y₂.1, by rw [hVsub]; exact ⟨y₂.2, hy2v⟩⟩ := hadj_ab
                have hlen'' : q''.length ≤ n := by
                  simp only [Walk.length_cons] at hlen; omega
                exact hstep.reachable.trans (ih q'' hlen'' hqp.of_cons.of_cons hy2v hu2v)
            · have heS : s(u₁.1, x₂.1) ∈ S :=
                (fromEdgeSet_adj_iff_of_subset hS.isSteinerTree.subset_edgeSet).mp hx12
              have he_no_v : v ∉ s(u₁.1, x₂.1) := by
                intro hv
                rcases Sym2.mem_iff.mp hv with h | h
                · exact hu1v h.symm
                · exact hx2v h.symm
              have hne1 : s(u₁.1, x₂.1) ≠ s(v, a) := fun h ↦ he_no_v (h ▸ by simp)
              have hne2 : s(u₁.1, x₂.1) ≠ s(v, b) := fun h ↦ he_no_v (h ▸ by simp)
              have heS' : s(u₁.1, x₂.1) ∈ insert s(a, b) S₀ :=
                Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, heS⟩⟩)
              have hstep : (H'.induce (treeVerts T (insert s(a, b) S₀))).Adj
                  ⟨u₁.1, by rw [hVsub]; exact ⟨u₁.2, hu1v⟩⟩
                  ⟨x₂.1, by rw [hVsub]; exact ⟨x₂.2, hx2v⟩⟩ :=
                (fromEdgeSet_adj_iff_of_subset hS'_sub).mpr heS'
              have hlen' : q'.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
              exact hstep.reachable.trans (ih q' hlen' hqp.of_cons hx2v hu2v)
      exact hlift p.1.length p.1 le_rfl p.2 hx'.2 hy'.2
    have _ : Finite (treeVerts T S) := (finite_treeVerts T S).to_subtype
    have _ : Finite (treeVerts T (insert s(a, b) S₀)) :=
      (finite_treeVerts T (insert s(a, b) S₀)).to_subtype
    have hK_card : S.card + 1 = Nat.card (treeVerts T S) := by
      have := hS.isSteinerTree.isTree.ncard_edgeSet_add_one
      rwa [ncard_edgeSet_induce_treeVerts T hS.isSteinerTree.subset_edgeSet] at this
    have hS'_card : (insert s(a, b) S₀).card + 1 = S.card := by
      rw [Finset.card_insert_of_notMem hab_not_S₀, hS_eq, Finset.card_insert_of_notMem hva_not,
        Finset.card_insert_of_notMem hvb_not]
    have hV_card : Nat.card (treeVerts T (insert s(a, b) S₀)) + 1 = Nat.card (treeVerts T S) := by
      rw [hVsub]
      have hv_mem : v ∈ treeVerts T S := mem_treeVerts_of_mem_edge haS (by simp)
      have hfinS : (treeVerts T S).Finite := finite_treeVerts T S
      have h1 : (treeVerts T S \ {v}).ncard + 1 = (treeVerts T S).ncard :=
        Set.ncard_sdiff_singleton_add_one hv_mem hfinS
      simpa [Set.ncard_def, Nat.card_coe_set_eq] using h1
    have hK'_tree : (H'.induce (treeVerts T (insert s(a, b) S₀))).IsTree := by
      apply isTree_of_connected_of_ncard_edgeSet hconn'
      rw [ncard_edgeSet_induce_treeVerts T hS'_sub]
      omega
    have htree' : IsSteinerTree (contractDegreeTwoGraph G a b v) T (insert s(a, b) S₀) :=
      ⟨hS'_sub, hK'_tree⟩
    refine ⟨?_, hexpand⟩
    rw [hce, isMinimalSteinerTree_iff_leaves_subset_terminals hT htree']
    intro x hxdeg
    have hxv : x ≠ v := by
      intro h
      rw [h] at hxdeg
      have hv0 : incidentCount (insert s(a, b) S₀) v = 0 := by
        rw [incidentCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he₀
        · simp [hv_ne_a, hv_ne_b]
        · exact hS₀_no_v e he₀
      omega
    exact hleaves x ((hdeg_eq x hxv).symm.trans hxdeg)
  · have hbS : s(v, b) ∉ S := fun h ↦ haS (hva_iff_hvb.mpr h)
    have hS_no_v : ∀ e ∈ S, v ∉ e := by
      intro e heS hve
      rcases hv_edges e heS hve with rfl | rfl
      · exact haS heS
      · exact hbS heS
    have hce : contractEdges v a b S = S := by simp [contractEdges, haS]
    have hS_sub' : (S : Set (Sym2 V)) ⊆ (contractDegreeTwoGraph G a b v).edgeSet :=
      fun e he ↦ hG'_edge e he (hS_no_v e he)
    have htree' : IsSteinerTree (contractDegreeTwoGraph G a b v) T S :=
      ⟨hS_sub', hS.isSteinerTree.isTree⟩
    rw [hce]
    refine ⟨?_, by simp [expandEdges, he_ab_not_S]⟩
    rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT htree']
    exact hleaves

/-- Cost preservation of degree-2 contraction (`main.tex:787`): contracting a minimal Steiner
tree preserves its total cost exactly. -/
theorem contractDegreeTwo_cost_eq {W : Type*} [AddCommMonoid W] {G : SimpleGraph V} {T : Finset V}
    (hT : 2 ≤ T.card) {v a b : V} (hvT : v ∉ T) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnab : ¬ G.Adj a b)
    (hdeg2 : ∀ w, G.Adj v w → w = a ∨ w = b)
    (c : Sym2 V → W) {S : Finset (Sym2 V)} (hS : IsMinimalSteinerTree G T S) :
    steinerCost (contractDegreeTwoCost c v a b) (contractEdges v a b S) = steinerCost c S := by
  have hleaves :=
    (isMinimalSteinerTree_iff_leaves_subset_terminals hT hS.isSteinerTree).mp hS
  have he_ab_not_S : s(a, b) ∉ S := fun h ↦ hnab (hS.isSteinerTree.subset_edgeSet h)
  have he_ne_va_vb : s(v, a) ≠ s(v, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hvb.ne h1
  have hv_edges : ∀ e ∈ S, v ∈ e → e = s(v, a) ∨ e = s(v, b) := by
    intro e heS hve
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := hS.isSteinerTree.subset_edgeSet heS
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · rcases hdeg2 y hxy with rfl | rfl <;> simp
      · rcases hdeg2 x hxy.symm with rfl | rfl
        · left; exact Sym2.eq_swap
        · right; exact Sym2.eq_swap
  by_cases haS : s(v, a) ∈ S
  · have hbS : s(v, b) ∈ S := by
      by_contra hbS
      have hfilt : S.filter (v ∈ ·) = {s(v, a)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heS, hve⟩
          rcases hv_edges e heS hve with rfl | rfl
          · rfl
          · exact absurd heS hbS
        · rintro rfl; exact ⟨haS, by simp⟩
      have hdeg1 : incidentCount S v = 1 := by
        rw [incidentCount_eq_card_filter, hfilt, Finset.card_singleton]
      exact hvT (hleaves v hdeg1)
    let S₀ := (S.erase s(v, a)).erase s(v, b)
    have hce : contractEdges v a b S = insert s(a, b) S₀ := by simp [contractEdges, haS, S₀]
    have hab_not_S₀ : s(a, b) ∉ S₀ := fun h ↦
      he_ab_not_S (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hva_not : s(v, a) ∉ insert s(v, b) S₀ := by
      simp only [S₀, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨he_ne_va_vb, fun h ↦ h.2.1 rfl⟩
    have hvb_not : s(v, b) ∉ S₀ := Finset.notMem_erase _ _
    have hS_eq : S = insert s(v, a) (insert s(v, b) S₀) := by
      ext e
      simp only [S₀, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro heS
        by_cases h1 : e = s(v, a)
        · exact Or.inl h1
        · by_cases h2 : e = s(v, b)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, heS⟩)
      · rintro (rfl | rfl | ⟨_, _, heS⟩) <;> assumption
    rw [hce, steinerCost_insert _ hab_not_S₀]
    have hS₀_eq : steinerCost (contractDegreeTwoCost c v a b) S₀ = steinerCost c S₀ := by
      rw [steinerCost_eq_sum, steinerCost_eq_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(a, b) := fun h ↦ hab_not_S₀ (h ▸ he)
      simp [contractDegreeTwoCost, hne]
    rw [hS₀_eq, show contractDegreeTwoCost c v a b s(a, b) = c s(v, a) + c s(v, b) by
      simp [contractDegreeTwoCost]]
    conv_rhs => rw [hS_eq]
    rw [steinerCost_insert _ hva_not, steinerCost_insert _ hvb_not, add_assoc]
  · simp only [contractEdges, haS, ↓reduceIte]
    rw [steinerCost_eq_sum, steinerCost_eq_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e ≠ s(a, b) := fun h ↦ he_ab_not_S (h ▸ he)
    simp [contractDegreeTwoCost, hne]

/-- Backward direction of degree-2 contraction (`main.tex:787`): expanding a minimal Steiner
tree of the contracted graph recovers a minimal Steiner tree of `G` and left-inverts under
`contractEdges`. -/
theorem contractDegreeTwo_backward {G : SimpleGraph V} {T : Finset V}
    (hT : 2 ≤ T.card) {v a b : V} (hvT : v ∉ T) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b)
    {S' : Finset (Sym2 V)} (hS' : IsMinimalSteinerTree (contractDegreeTwoGraph G a b v) T S') :
    IsMinimalSteinerTree G T (expandEdges v a b S') ∧
      contractEdges v a b (expandEdges v a b S') = S' := by
  classical
  have hleaves' :=
    (isMinimalSteinerTree_iff_leaves_subset_terminals hT hS'.isSteinerTree).mp hS'
  have hv_ne_a : v ≠ a := hva.ne
  have hv_ne_b : v ≠ b := hvb.ne
  have hS'_no_v : ∀ e ∈ S', v ∉ e := by
    intro e heS' hve
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (contractDegreeTwoGraph G a b v).Adj x y :=
        hS'.isSteinerTree.subset_edgeSet heS'
      rcases hadj with hdel | hfrom
      · rw [SimpleGraph.deleteEdges_adj] at hdel
        exact hdel.2 hve
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hfrom
        have hvab : v ∈ s(a, b) := hfrom.1 ▸ hve
        rcases Sym2.mem_iff.mp hvab with h | h
        · exact hv_ne_a h
        · exact hv_ne_b h
  have hG_of_ne : ∀ e ∈ S', e ≠ s(a, b) → e ∈ G.edgeSet := by
    intro e heS' hne
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (contractDegreeTwoGraph G a b v).Adj x y :=
        hS'.isSteinerTree.subset_edgeSet heS'
      rcases hadj with hdel | hfrom
      · rw [SimpleGraph.deleteEdges_adj] at hdel
        exact hdel.1
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hfrom
        exact absurd hfrom.1 hne
  have he_ne_va_vb : s(v, a) ≠ s(v, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hv_ne_b h1
  by_cases habS' : s(a, b) ∈ S'
  · let S₀ := S'.erase s(a, b)
    have hexp : expandEdges v a b S' = insert s(v, a) (insert s(v, b) S₀) := by
      simp [expandEdges, habS', S₀]
    have hva_not_S₀ : s(v, a) ∉ S₀ := fun h ↦
      hS'_no_v s(v, a) (Finset.erase_subset _ _ h) (by simp)
    have hvb_not_S₀ : s(v, b) ∉ S₀ := fun h ↦
      hS'_no_v s(v, b) (Finset.erase_subset _ _ h) (by simp)
    have hva_not_ins : s(v, a) ∉ insert s(v, b) S₀ := by
      simp [he_ne_va_vb, hva_not_S₀]
    have hcontract : contractEdges v a b (expandEdges v a b S') = S' := by
      rw [hexp]
      simp only [contractEdges, Finset.mem_insert_self, ↓reduceIte,
        Finset.erase_insert hva_not_ins, Finset.erase_insert hvb_not_S₀, S₀,
        Finset.insert_erase habS']
    have hS_sub : ((insert s(v, a) (insert s(v, b) S₀) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        G.edgeSet := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at he
      rcases he with rfl | rfl | he₀
      · exact hva
      · exact hvb
      · obtain ⟨hne, heS'⟩ := Finset.mem_erase.mp he₀
        exact hG_of_ne e heS' hne
    have hVeq : treeVerts T (insert s(v, a) (insert s(v, b) S₀)) = insert v (treeVerts T S') := by
      ext x
      constructor
      · rintro (hxT | ⟨e, he, hxe⟩)
        · exact Or.inr (Or.inl hxT)
        · rcases Finset.mem_insert.mp he with rfl | he1
          · rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (mem_treeVerts_of_mem_edge habS' (by simp))
          · rcases Finset.mem_insert.mp he1 with rfl | he₀
            · rcases Sym2.mem_iff.mp hxe with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (mem_treeVerts_of_mem_edge habS' (by simp))
            · exact Or.inr (mem_treeVerts_of_mem_edge (Finset.erase_subset _ _ he₀) hxe)
      · rintro (hxv | hxT | ⟨e, heS', hxe⟩)
        · exact Or.inr ⟨s(v, a), Finset.mem_insert_self _ _, hxv ▸ by simp⟩
        · exact Or.inl hxT
        · by_cases hEq : e = s(a, b)
          · subst hEq
            rcases Sym2.mem_iff.mp hxe with hxa | hxb
            · exact Or.inr ⟨s(v, a), Finset.mem_insert_self _ _, hxa ▸ by simp⟩
            · exact Or.inr ⟨s(v, b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                hxb ▸ by simp⟩
          · exact Or.inr ⟨e, Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, heS'⟩)), hxe⟩
    have hv_not_VS' : v ∉ treeVerts T S' := by
      rintro (hvT' | ⟨e, heS', hve⟩)
      · exact hvT hvT'
      · exact hS'_no_v e heS' hve
    let H := SimpleGraph.fromEdgeSet
      ((insert s(v, a) (insert s(v, b) S₀) : Finset (Sym2 V)) : Set (Sym2 V))
    have ha_in : a ∈ treeVerts T (insert s(v, a) (insert s(v, b) S₀)) :=
      mem_treeVerts_of_mem_edge (Finset.mem_insert_self _ _) (by simp)
    have hb_in : b ∈ treeVerts T (insert s(v, a) (insert s(v, b) S₀)) :=
      mem_treeVerts_of_mem_edge (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp)
    have hv_in : v ∈ treeVerts T (insert s(v, a) (insert s(v, b) S₀)) :=
      mem_treeVerts_of_mem_edge (Finset.mem_insert_self _ _) (by simp)
    have hstep_va : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Adj
        ⟨v, hv_in⟩ ⟨a, ha_in⟩ :=
      (fromEdgeSet_adj_iff_of_subset hS_sub).mpr (Finset.mem_insert_self _ _)
    have hstep_vb : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Adj
        ⟨v, hv_in⟩ ⟨b, hb_in⟩ :=
      (fromEdgeSet_adj_iff_of_subset hS_sub).mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hreach_ab : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Reachable
        ⟨a, ha_in⟩ ⟨b, hb_in⟩ :=
      hstep_va.symm.reachable.trans hstep_vb.reachable
    have hconn : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Connected := by
      have hne : Nonempty (treeVerts T (insert s(v, a) (insert s(v, b) S₀))) := ⟨⟨v, hv_in⟩⟩
      have hlift_old : ∀ x y : treeVerts T S',
          (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Reachable
            ⟨x.1, by rw [hVeq]; exact Or.inr x.2⟩ ⟨y.1, by rw [hVeq]; exact Or.inr y.2⟩ := by
        intro x y
        obtain ⟨w⟩ := hS'.isSteinerTree.isTree.connected x y
        induction w with
        | nil => exact Reachable.refl _
        | @cons p₁ p₂ _ hp12 r ih =>
          have heS' : s(p₁.1, p₂.1) ∈ S' :=
            (fromEdgeSet_adj_iff_of_subset hS'.isSteinerTree.subset_edgeSet).mp hp12
          have hstep : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Reachable
              ⟨p₁.1, by rw [hVeq]; exact Or.inr p₁.2⟩ ⟨p₂.1, by rw [hVeq]; exact Or.inr p₂.2⟩ := by
            by_cases hEq : s(p₁.1, p₂.1) = s(a, b)
            · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have e1 : (⟨p₁.1, by rw [hVeq]; exact Or.inr p₁.2⟩ :
                    treeVerts T (insert s(v, a) (insert s(v, b) S₀))) = ⟨a, ha_in⟩ := Subtype.ext h1
                have e2 : (⟨p₂.1, by rw [hVeq]; exact Or.inr p₂.2⟩ :
                    treeVerts T (insert s(v, a) (insert s(v, b) S₀))) = ⟨b, hb_in⟩ := Subtype.ext h2
                rw [e1, e2]; exact hreach_ab
              · have e1 : (⟨p₁.1, by rw [hVeq]; exact Or.inr p₁.2⟩ :
                    treeVerts T (insert s(v, a) (insert s(v, b) S₀))) = ⟨b, hb_in⟩ := Subtype.ext h1
                have e2 : (⟨p₂.1, by rw [hVeq]; exact Or.inr p₂.2⟩ :
                    treeVerts T (insert s(v, a) (insert s(v, b) S₀))) = ⟨a, ha_in⟩ := Subtype.ext h2
                rw [e1, e2]; exact hreach_ab.symm
            · have he_in : s(p₁.1, p₂.1) ∈ insert s(v, a) (insert s(v, b) S₀) :=
                Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, heS'⟩))
              have hadj : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Adj
                  ⟨p₁.1, by rw [hVeq]; exact Or.inr p₁.2⟩
                  ⟨p₂.1, by rw [hVeq]; exact Or.inr p₂.2⟩ :=
                (fromEdgeSet_adj_iff_of_subset hS_sub).mpr he_in
              exact hadj.reachable
          exact hstep.trans ih
      refine ⟨fun x y ↦ ?_⟩
      have ha_old : a ∈ treeVerts T S' := mem_treeVerts_of_mem_edge habS' (by simp)
      have hx_mem : x.1 ∈ insert v (treeVerts T S') := by rw [← hVeq]; exact x.2
      have hy_mem : y.1 ∈ insert v (treeVerts T S') := by rw [← hVeq]; exact y.2
      have hx_to_a : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Reachable
          x ⟨a, ha_in⟩ := by
        rcases hx_mem with hxv | hx'
        · have hxEq : x = ⟨v, hv_in⟩ := Subtype.ext hxv
          rw [hxEq]; exact hstep_va.reachable
        · exact hlift_old ⟨x.1, hx'⟩ ⟨a, ha_old⟩
      have hy_to_a : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).Reachable
          y ⟨a, ha_in⟩ := by
        rcases hy_mem with hyv | hy'
        · have hyEq : y = ⟨v, hv_in⟩ := Subtype.ext hyv
          rw [hyEq]; exact hstep_va.reachable
        · exact hlift_old ⟨y.1, hy'⟩ ⟨a, ha_old⟩
      exact hx_to_a.trans hy_to_a.symm
    have _ : Finite (treeVerts T S') := (finite_treeVerts T S').to_subtype
    have _ : Finite (treeVerts T (insert s(v, a) (insert s(v, b) S₀))) :=
      (finite_treeVerts T (insert s(v, a) (insert s(v, b) S₀))).to_subtype
    have hK'_card : S'.card + 1 = Nat.card (treeVerts T S') := by
      have := hS'.isSteinerTree.isTree.ncard_edgeSet_add_one
      rwa [ncard_edgeSet_induce_treeVerts T hS'.isSteinerTree.subset_edgeSet] at this
    have hS_card : (insert s(v, a) (insert s(v, b) S₀)).card = S'.card + 1 := by
      rw [Finset.card_insert_of_notMem hva_not_ins, Finset.card_insert_of_notMem hvb_not_S₀,
        Finset.card_erase_of_mem habS']
      have hpos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨s(a, b), habS'⟩
      omega
    have hV_card :
        Nat.card (treeVerts T (insert s(v, a) (insert s(v, b) S₀))) =
          Nat.card (treeVerts T S') + 1 := by
      rw [hVeq]
      have hfin' : (treeVerts T S').Finite := finite_treeVerts T S'
      have h1 : (insert v (treeVerts T S')).ncard = (treeVerts T S').ncard + 1 :=
        Set.ncard_insert_of_notMem hv_not_VS' hfin'
      simpa [Set.ncard_def, Nat.card_coe_set_eq] using h1
    have hK_tree : (H.induce (treeVerts T (insert s(v, a) (insert s(v, b) S₀)))).IsTree := by
      apply isTree_of_connected_of_ncard_edgeSet hconn
      rw [ncard_edgeSet_induce_treeVerts T hS_sub]
      omega
    have htree : IsSteinerTree G T (insert s(v, a) (insert s(v, b) S₀)) := ⟨hS_sub, hK_tree⟩
    refine ⟨?_, hcontract⟩
    rw [hexp, isMinimalSteinerTree_iff_leaves_subset_terminals hT htree]
    intro x hxdeg
    have hxv : x ≠ v := by
      intro h
      rw [h] at hxdeg
      have hv2 : incidentCount (insert s(v, a) (insert s(v, b) S₀)) v = 2 := by
        rw [incidentCount_insert hva_not_ins, incidentCount_insert hvb_not_S₀]
        have hv0 : incidentCount S₀ v = 0 := by
          rw [incidentCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he
          exact hS'_no_v e (Finset.erase_subset _ _ he)
        simp [hv0]
      omega
    have hdeg_eq : incidentCount (insert s(v, a) (insert s(v, b) S₀)) x = incidentCount S' x := by
      have hS'_eq : S' = insert s(a, b) S₀ := (Finset.insert_erase habS').symm
      have hab_not_S₀ : s(a, b) ∉ S₀ := Finset.notMem_erase _ _
      rw [incidentCount_insert hva_not_ins, incidentCount_insert hvb_not_S₀, hS'_eq,
        incidentCount_insert hab_not_S₀]
      by_cases hxa : x = a
      · rw [hxa]; simp [hv_ne_a.symm, hab]
      · by_cases hxb : x = b
        · rw [hxb]; simp [hv_ne_b.symm, hab.symm]
        · simp [hxv, hxa, hxb]
    exact hleaves' x (hdeg_eq ▸ hxdeg)
  · have hexp : expandEdges v a b S' = S' := by simp [expandEdges, habS']
    have hS'_subG : (S' : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
      hG_of_ne e he (fun h ↦ habS' (h ▸ he))
    have htree : IsSteinerTree G T S' := ⟨hS'_subG, hS'.isSteinerTree.isTree⟩
    have hva_not : s(v, a) ∉ S' := fun h ↦ hS'_no_v s(v, a) h (by simp)
    rw [hexp]
    refine ⟨?_, by simp [contractEdges, hva_not]⟩
    rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT htree]
    exact hleaves'

/-- Cost-preserving bijection (`main.tex:787`) between minimal Steiner trees of `G` and those of
the degree-2-contracted graph `contractDegreeTwoGraph G a b v`. -/
def contractDegreeTwoEquiv {G : SimpleGraph V} {T : Finset V}
    (hT : 2 ≤ T.card) {v a b : V} (hvT : v ∉ T) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnab : ¬ G.Adj a b)
    (hdeg2 : ∀ w, G.Adj v w → w = a ∨ w = b) :
    {S : Finset (Sym2 V) // IsMinimalSteinerTree G T S} ≃
      {S' : Finset (Sym2 V) // IsMinimalSteinerTree (contractDegreeTwoGraph G a b v) T S'} where
  toFun s := ⟨contractEdges v a b s.1,
    (contractDegreeTwo_forward hT hvT hab hva hvb hnab hdeg2 s.2).1⟩
  invFun s' := ⟨expandEdges v a b s'.1,
    (contractDegreeTwo_backward hT hvT hab hva hvb s'.2).1⟩
  left_inv s := Subtype.ext (contractDegreeTwo_forward hT hvT hab hva hvb hnab hdeg2 s.2).2
  right_inv s' := Subtype.ext (contractDegreeTwo_backward hT hvT hab hva hvb s'.2).2

end Preprocessing

end Papers.arxiv_2104_06696
