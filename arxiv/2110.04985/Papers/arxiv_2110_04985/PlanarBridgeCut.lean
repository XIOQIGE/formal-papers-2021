module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Papers.arxiv_2110_04985.EdgeReplaceable
public import Papers.arxiv_2110_04985.VertexReplaceable

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Planar Bridge Partitions, Composition Swaps, and Forward Planarity Converses

Provides the bridge-cut planarity criterion, the symmetry isomorphisms `vertexCompSwapIso` and
`edgeCompSwapIso`, and the four repaired one-sided forward planarity converses for Erratum #1
(`arXiv:2110.04985v1`, Section 2 Remark L159), under standard Lean axioms.

## Main declarations

* `isBridge_of_cut`: Boolean vertex-partition criterion for bridge edges.
* `isTopologicallyPlanar_of_bridge_partition`: degree-`≤ 3` graphs whose inter-part edges are
  bridges and whose parts each contain at most `8` edges are topologically planar.
* `vertexCompSwapIso`, `edgeCompSwapIso`: symmetry isomorphisms `H ∘ G ≃g G ∘ H` and
  `H ◇ G ≃g G ◇ H`.
* `isTopologicallyPlanar_left_of_vertexComp_connected_compl`,
  `isTopologicallyPlanar_right_of_vertexComp_connected_compl`,
  `isTopologicallyPlanar_left_of_edgeComp_not_isBridge`,
  `isTopologicallyPlanar_right_of_edgeComp_not_isBridge`: repaired forward planarity implications
  under connected punctured factor / non-bridge edge hypotheses (Erratum #1).

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2 Remark (L159), repairing the forward planarity direction (Erratum #1).

## Formalization Notes

Erratum #1 (Section 2, L159): the unguarded forward planarity claim fails when `H \ {v}` is
disconnected or `e₂` is a bridge; this module supplies the repaired one-sided forward planarity
theorems (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

section PlanarBridgeCut

private lemma k33_adj_inl_inr (i j : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) := Or.inl ⟨rfl, rfl⟩

private lemma k33_adj_inr_inl (j i : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr j) (.inl i) := Or.inr ⟨rfl, rfl⟩

private lemma sym2_eq_of_mem_of_ne {V : Type*} {a b x₁ x₂ : V}
    (hx₁ : x₁ ∈ (s(a, b) : Set V)) (hx₂ : x₂ ∈ (s(a, b) : Set V)) (hne : x₁ ≠ x₂) :
    s(x₁, x₂) = s(a, b) := by
  rcases (by simpa using hx₁ : x₁ = a ∨ x₁ = b) with h1 | h1 <;>
    rcases (by simpa using hx₂ : x₂ = a ∨ x₂ = b) with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact (hne (h1.trans h2.symm)).elim

/-- If a Boolean partition `S` of `V` has `S u ≠ S v` and every edge crossing `S` equals
`s(u, v)`, then `s(u, v)` is a bridge of `G`. -/
theorem isBridge_of_cut {V : Type*} {G : SimpleGraph V} (S : V → Bool) {u v : V}
    (hcut : ∀ ⦃x y : V⦄, G.Adj x y → S x ≠ S y → s(x, y) = s(u, v))
    (hne : S u ≠ S v) : G.IsBridge s(u, v) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  suffices ∀ {a b : V}, (G.deleteEdges {s(u, v)}).Walk a b → S a = S b from hne (this p)
  intro a b w
  induction w with
  | nil => rfl
  | @cons a c b h _ ih =>
    rcases deleteEdges_adj.mp h with ⟨hac, hne_e⟩
    exact (by_contra fun hSc ↦ hne_e (hcut hac hSc)).trans ih

private lemma not_isTopologicalMinor_k5_of_degree_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3) :
    ¬ IsTopologicalMinor (completeGraph (Fin 5)) G := by
  rintro ⟨g, hg⟩
  have h4 : (completeGraph (Fin 5)).degree (0 : Fin 5) = 4 := by decide
  have hle := hg.degree_le (0 : Fin 5); have h3 := hdeg (g 0); omega

private lemma k33_paths_disjoint_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {g : Fin 3 ⊕ Fin 3 → V} (hg_inj : Function.Injective g)
    {P : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
      G.Walk (g u) (g v)}
    (hP_disj : ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₁ v₁)
      (h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂))
    ⦃a₁ b₁ a₂ b₂ : Fin 3 ⊕ Fin 3⦄
    (h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a₁ b₁)
    (h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    Disjoint (P h₁).edges.toFinset (P h₂).edges.toFinset := by
  rw [Finset.disjoint_left]; intro e he₁ he₂
  rw [List.mem_toFinset] at he₁ he₂
  induction e using Sym2.ind with | h x y =>
  have hxy : x ≠ y := ((P h₁).adj_of_mem_edges he₁).ne
  obtain ⟨hx1, hx2⟩ := hP_disj h₁ h₂ hne x
    ((P h₁).fst_mem_support_of_mem_edges he₁) ((P h₂).fst_mem_support_of_mem_edges he₂)
  obtain ⟨hy1, hy2⟩ := hP_disj h₁ h₂ hne y
    ((P h₁).snd_mem_support_of_mem_edges he₁) ((P h₂).snd_mem_support_of_mem_edges he₂)
  have h1 := sym2_eq_of_mem_of_ne (by simpa using hx1) (by simpa using hy1) hxy
  have h2 := sym2_eq_of_mem_of_ne (by simpa using hx2) (by simpa using hy2) hxy
  rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hne (by rw [hg_inj e1, hg_inj e2])
  · exact hne (by rw [hg_inj e1, hg_inj e2, Sym2.eq_swap])

/-- A finite simple graph of maximum degree at most `3` whose vertex set partitions into blocks
separated solely by bridges and each spanning at most `8` edges is topologically planar. -/
theorem isTopologicallyPlanar_of_bridge_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3)
    {k : ℕ} (part : V → Fin k)
    (hbr : ∀ ⦃x y : V⦄, G.Adj x y → part x ≠ part y → G.IsBridge s(x, y))
    (hcard : ∀ i : Fin k,
      (G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, part z = i)).card ≤ 8) :
    G.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar, isKuratowskiPlanar_iff]
  refine ⟨not_isTopologicalMinor_k5_of_degree_le_three hdeg, ?_⟩
  rintro ⟨g, hg_inj, P, _, hP_path, _, hP_disj⟩
  have hdisj : ∀ ⦃a₁ b₁ a₂ b₂ : Fin 3 ⊕ Fin 3⦄
      (h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a₁ b₁)
      (h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a₂ b₂), s(a₁, b₁) ≠ s(a₂, b₂) →
      Disjoint (P h₁).edges.toFinset (P h₂).edges.toFinset :=
    fun _ _ _ _ h₁ h₂ hne ↦ k33_paths_disjoint_edges hg_inj hP_disj h₁ h₂ hne
  have hno_br : ∀ (i j : Fin 3)
      (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j)) {x y : V},
      s(x, y) ∈ (P h).edges → part x = part y := by
    intro i j h x y hmem; by_contra hne_p
    have hbr_xy := hbr ((P h).adj_of_mem_edges hmem) hne_p
    have hi' : i + 1 ≠ i := by clear * - i; revert i; decide
    have hj' : j + 1 ≠ j := by clear * - j; revert j; decide
    have lift_del : ∀ {a b : V} (w : G.Walk a b), s(x, y) ∉ w.edges →
        (G.deleteEdges {s(x, y)}).Reachable a b := by
      intro a b w hw
      induction w with
      | nil => exact .refl _
      | @cons a z b hadj _ ih =>
        rw [Walk.edges_cons, List.mem_cons] at hw
        exact (Adj.reachable (deleteEdges_adj.mpr
          ⟨hadj, fun h' ↦ hw (Or.inl (Set.mem_singleton_iff.mp h').symm)⟩)).trans
          (ih fun h' ↦ hw (Or.inr h'))
    have hsplit : ∀ {a b : V} (w : G.Walk a b), w.edges.Nodup → s(x, y) ∈ w.edges →
        ((G.deleteEdges {s(x, y)}).Reachable a x ∧ (G.deleteEdges {s(x, y)}).Reachable y b) ∨
        ((G.deleteEdges {s(x, y)}).Reachable a y ∧ (G.deleteEdges {s(x, y)}).Reachable x b) := by
      intro a b w hnd hm
      induction w with
      | nil => simp at hm
      | @cons a z b hadj rest ih =>
        rw [Walk.edges_cons, List.nodup_cons] at hnd; rw [Walk.edges_cons, List.mem_cons] at hm
        rcases hm with heq | hm'
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨.refl _, lift_del rest (fun h' ↦ hnd.1 (heq ▸ h'))⟩
          · exact Or.inr ⟨.refl _, lift_del rest (fun h' ↦ hnd.1 (heq ▸ h'))⟩
        · have haz : (G.deleteEdges {s(x, y)}).Adj a z :=
            deleteEdges_adj.mpr ⟨hadj, fun h' ↦ hnd.1 ((Set.mem_singleton_iff.mp h') ▸ hm')⟩
          rcases ih hnd.2 hm' with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · exact Or.inl ⟨haz.reachable.trans r1, r2⟩
          · exact Or.inr ⟨haz.reachable.trans r1, r2⟩
    have hnm : ∀ {u v} (q : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v),
        s(u, v) ≠ s(.inl i, .inr j) → s(x, y) ∉ (P q).edges := fun q hne hm' ↦
      Finset.disjoint_left.mp (hdisj h q hne.symm) (List.mem_toFinset.mpr hmem)
        (List.mem_toFinset.mpr hm')
    have r_back : (G.deleteEdges {s(x, y)}).Reachable (g (.inr j)) (g (.inl i)) :=
      (lift_del (P (k33_adj_inr_inl j (i + 1))) (hnm _ (by rw [Sym2.eq_swap]; simp [hi']))).trans
        ((lift_del (P (k33_adj_inl_inr (i + 1) (j + 1))) (hnm _ (by simp [hi']))).trans
          (lift_del (P (k33_adj_inr_inl (j + 1) i)) (hnm _ (by rw [Sym2.eq_swap]; simp [hj']))))
    exact isBridge_iff.mp hbr_xy (by
      rcases hsplit (P h) (hP_path h).isTrail.edges_nodup hmem with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact (r2.trans (r_back.trans r1)).symm
      · exact r2.trans (r_back.trans r1))
  have hpw : ∀ {a b : V} (w : G.Walk a b),
      (∀ {x y : V}, s(x, y) ∈ w.edges → part x = part y) → part a = part b := by
    intro a b w hw
    induction w with
    | nil => rfl
    | @cons _ _ _ _ _ ih => exact (hw (by simp)).trans (ih fun h ↦ hw (List.mem_cons_of_mem _ h))
  let i₀ := part (g (.inl 0))
  have hpr : ∀ j : Fin 3, part (g (.inr j)) = i₀ := fun j ↦
    (hpw (P (k33_adj_inl_inr 0 j)) fun h ↦ hno_br 0 j _ h).symm
  have hpl : ∀ i : Fin 3, part (g (.inl i)) = i₀ := fun i ↦
    (hpw (P (k33_adj_inl_inr i 0)) fun h ↦ hno_br i 0 _ h).trans (hpr 0)
  let E : Fin 3 × Fin 3 → Finset (Sym2 V) := fun p ↦ (P (k33_adj_inl_inr p.1 p.2)).edges.toFinset
  have hE_disj : ∀ p q : Fin 3 × Fin 3, p ≠ q → Disjoint (E p) (E q) := fun p q hpq ↦
    hdisj _ _ fun heq ↦ hpq (by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1)
  have hE_sub : Finset.univ.biUnion E ⊆ G.edgeFinset.filter (fun e ↦ ∀ z ∈ e, part z = i₀) := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨⟨i, j⟩, _, hep⟩
    let w := P (k33_adj_inl_inr i j); have hew : e ∈ w.edges := List.mem_toFinset.mp hep
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (w.edges_subset_edgeSet hew), ?_⟩
    induction e using Sym2.ind with | h x y =>
    have hxs := w.fst_mem_support_of_mem_edges hew
    have hpx : part x = i₀ := (hpw (w.takeUntil x hxs) fun hab ↦ hno_br i j _ (by
      have hm : s(_, _) ∈ ((w.takeUntil x hxs).append (w.dropUntil x hxs)).edges :=
        Walk.edges_append .. ▸ List.mem_append_left _ hab
      rwa [Walk.take_spec w hxs] at hm)).symm.trans (hpl i)
    intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hpx
    · exact (hno_br i j _ hew).symm.trans hpx
  have h9 : 9 ≤ (Finset.univ.biUnion E).card := by
    rw [Finset.card_biUnion fun p _ q _ hpq ↦ hE_disj p q hpq]
    calc 9 = ∑ _p : Fin 3 × Fin 3, 1 := by decide
      _ ≤ ∑ p : Fin 3 × Fin 3, (E p).card := Finset.sum_le_sum fun p _ ↦ by
        have hne_e : (P (k33_adj_inl_inr p.1 p.2)).edges ≠ [] := by
          have hne_v : g (.inl p.1) ≠ g (.inr p.2) := hg_inj.ne (by simp)
          intro hempty
          exact hne_v (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, hempty]; rfl))
        exact Finset.one_le_card.mpr ⟨_, List.mem_toFinset.mpr (List.head_mem hne_e)⟩
  have hle8 := (Finset.card_le_card hE_sub).trans (hcard i₀); omega

/-- Symmetry graph isomorphism `vertexComp H G v u f.symm ≃g vertexComp G H u v f`. -/
@[expose] def vertexCompSwapIso {W₁ W₂ : Type*} (G : SimpleGraph W₁) (H : SimpleGraph W₂)
    (u : W₁) (v : W₂) (f : G.neighborSet u ≃ H.neighborSet v) :
    vertexComp H G v u f.symm ≃g vertexComp G H u v f where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (y | x) (y' | x')
    · exact Iff.rfl
    · exact (vertexComp_adj_inr_inl G H u v f y x').trans
        ((vertexComp_adj_inl_inr_iff_symm G H u v f x' y).trans
          (vertexComp_adj_inl_inr H G v u f.symm y x').symm)
    · exact (vertexComp_adj_inl_inr G H u v f x y').trans
        ((vertexComp_adj_inl_inr_iff_symm G H u v f x y').trans
          (vertexComp_adj_inr_inl H G v u f.symm x y').symm)
    · exact Iff.rfl

/-- Symmetry graph isomorphism `edgeComp H G e₂ e₁ f.symm ≃g edgeComp G H e₁ e₂ f`. -/
@[expose] def edgeCompSwapIso {W₁ W₂ : Type*} (G : SimpleGraph W₁) (H : SimpleGraph W₂)
    (e₁ : Sym2 W₁) (e₂ : Sym2 W₂) (f : (e₁ : Set W₁) ≃ (e₂ : Set W₂)) :
    edgeComp H G e₂ e₁ f.symm ≃g edgeComp G H e₁ e₂ f where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (y | x) (y' | x')
    · exact Iff.rfl
    · exact (edgeComp_adj_inr_inl G H e₁ e₂ f y x').trans
        ((edgeComp_adj_inl_inr_iff_symm G H e₁ e₂ f x' y).trans
          (edgeComp_adj_inl_inr H G e₂ e₁ f.symm y x').symm)
    · exact (edgeComp_adj_inl_inr G H e₁ e₂ f x y').trans
        ((edgeComp_adj_inl_inr_iff_symm G H e₁ e₂ f x y').trans
          (edgeComp_adj_inr_inl H G e₂ e₁ f.symm x y').symm)
    · exact Iff.rfl

private lemma minor_left_of_vertexComp_connected_compl {W₁ W₂ : Type*}
    {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    (u : W₁) (v : W₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hconn : (H.induce ({v} : Set W₂)ᶜ).Connected) :
    IsMinor G (vertexComp G H u v f) := by
  classical
  let J := vertexComp G H u v f
  let B : W₁ → Set (↥({u} : Set W₁)ᶜ ⊕ ↥({v} : Set W₂)ᶜ) := fun w ↦
    if hw : w = u then Set.range Sum.inr else {.inl ⟨w, hw⟩}
  refine (isMinor_iff G J).mpr ⟨B, (isMinorModel_iff G J B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w; dsimp [B]; split_ifs with hw
    · obtain ⟨y₀⟩ := hconn.nonempty; exact ⟨.inr y₀, y₀, rfl⟩
    · exact ⟨.inl ⟨w, hw⟩, rfl⟩
  · intro w
    by_cases hw : w = u
    · subst hw; dsimp [B]; rw [dite_eq_left rfl]
      obtain ⟨y₀⟩ := hconn.nonempty
      let emb : H.induce ({v} : Set W₂)ᶜ →g J.induce (Set.range Sum.inr) :=
        ⟨fun y ↦ ⟨.inr y, y, rfl⟩, fun h ↦ h⟩
      have _ : Nonempty ↥(Set.range (Sum.inr : ↥({v} : Set W₂)ᶜ → ↥({w} : Set W₁)ᶜ ⊕ _)) :=
        ⟨emb y₀⟩
      exact Connected.mk fun ⟨_, y₁, rfl⟩ ⟨_, y₂, rfl⟩ ↦ (hconn y₁ y₂).map emb
    · dsimp [B]; rw [dite_eq_right hw]
      have _ : Nonempty ↥({(.inl ⟨w, hw⟩ : ↥({u} : Set W₁)ᶜ ⊕ ↥({v} : Set W₂)ᶜ)} : Set _) :=
        ⟨⟨.inl ⟨w, hw⟩, rfl⟩⟩
      exact Connected.mk fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rw [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
  · intro w₁ w₂ hne; change Disjoint (B w₁) (B w₂); rw [Set.disjoint_left]; intro z hz1 hz2
    dsimp [B] at hz1 hz2; split_ifs at hz1 hz2 with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · rcases hz1 with ⟨_, rfl⟩; simp at hz2
    · rcases hz2 with ⟨_, rfl⟩; simp at hz1
    · rw [Set.mem_singleton_iff] at hz1 hz2
      exact hne (Subtype.mk.inj (Sum.inl.inj (hz1.symm.trans hz2)))
  · intro w₁ w₂ hadj
    by_cases hw1 : w₁ = u
    · subst hw1; have hw2 : w₂ ≠ w₁ := hadj.ne.symm
      let y : ↥({v} : Set W₂)ᶜ := ⟨(f ⟨w₂, hadj⟩).1,
        (H.ne_of_adj ((H.mem_neighborSet v _).mp (f ⟨w₂, hadj⟩).2)).symm⟩
      exact ⟨.inr y, by simp [B], .inl ⟨w₂, hw2⟩, by simp [B, hw2],
        (vertexComp_adj_inr_inl ..).mpr ⟨hadj, rfl⟩⟩
    · by_cases hw2 : w₂ = u
      · subst hw2
        let y : ↥({v} : Set W₂)ᶜ := ⟨(f ⟨w₁, hadj.symm⟩).1,
          (H.ne_of_adj ((H.mem_neighborSet v _).mp (f ⟨w₁, hadj.symm⟩).2)).symm⟩
        exact ⟨.inl ⟨w₁, hw1⟩, by simp [B, hw1], .inr y, by simp [B],
          (vertexComp_adj_inl_inr ..).mpr ⟨hadj.symm, rfl⟩⟩
      · exact ⟨.inl ⟨w₁, hw1⟩, by simp [B, hw1], .inl ⟨w₂, hw2⟩, by simp [B, hw2], hadj⟩

private lemma minor_left_of_edgeComp_not_isBridge {W₁ W₂ : Type*}
    {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    {e₁ : Sym2 W₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 W₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set W₁) ≃ (e₂ : Set W₂)) (hnb : ¬ H.IsBridge e₂) :
    IsMinor G (edgeComp G H e₁ e₂ f) := by
  classical
  induction e₁ using Sym2.ind with | h u₁ u₂ =>
  induction e₂ using Sym2.ind with | h a₂ b₂ =>
  have _ := he₂; have hadj₁ : G.Adj u₁ u₂ := G.mem_edgeSet.mp he₁
  have hu₁ : u₁ ∈ (s(u₁, u₂) : Set W₁) := Sym2.mem_mk_left u₁ u₂
  have hu₂ : u₂ ∈ (s(u₁, u₂) : Set W₁) := Sym2.mem_mk_right u₁ u₂
  let v₁ := (f ⟨u₁, hu₁⟩).1; let v₂ := (f ⟨u₂, hu₂⟩).1
  have hv_ne : v₁ ≠ v₂ := fun h ↦ hadj₁.ne (Subtype.mk.inj (f.injective (Subtype.ext h)))
  have he₂_eq := sym2_eq_of_mem_of_ne (f ⟨u₁, hu₁⟩).2 (f ⟨u₂, hu₂⟩).2 hv_ne
  have hreach : (H.deleteEdges {s(a₂, b₂)}).Reachable v₁ v₂ := by
    have hnb' : ¬ H.IsBridge s(v₁, v₂) := he₂_eq ▸ hnb
    have hr := isBridge_iff.not_left.mp hnb'
    rwa [he₂_eq] at hr
  let pH := hreach.some; let J := edgeComp G H s(u₁, u₂) s(a₂, b₂) f
  let S_u : Set (W₁ ⊕ W₂) := insert (.inl u₁) (Sum.inr '' {w : W₂ | w ∈ pH.support})
  let B : W₁ → Set (W₁ ⊕ W₂) := fun w ↦ if w = u₁ then S_u else {.inl w}
  refine (isMinor_iff G J).mpr ⟨B, (isMinorModel_iff G J B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w; dsimp [B]; split_ifs with hw
    · exact ⟨.inl u₁, Set.mem_insert _ _⟩
    · exact ⟨.inl w, rfl⟩
  · intro w
    by_cases hw : w = u₁
    · subst hw; dsimp [B]; rw [ite_eq_left rfl]
      have h0 : (.inl w : W₁ ⊕ W₂) ∈ S_u := Set.mem_insert _ _
      have _ : Nonempty ↥S_u := ⟨⟨.inl w, h0⟩⟩
      have hbase : ∀ z (hz : z ∈ S_u), (J.induce S_u).Reachable ⟨.inl w, h0⟩ ⟨z, hz⟩ := by
        rintro z (rfl | ⟨y, hy, rfl⟩)
        · exact .refl _
        · have hr0 : (J.induce S_u).Adj ⟨.inl w, h0⟩
              ⟨.inr v₁, Or.inr ⟨v₁, pH.start_mem_support, rfl⟩⟩ := ⟨hu₁, rfl⟩
          let emb : (H.deleteEdges {s(a₂, b₂)}).induce {t | t ∈ pH.support} →g J.induce S_u :=
            ⟨fun t ↦ ⟨.inr t.1, Or.inr ⟨t.1, t.2, rfl⟩⟩,
              fun {a b} h ↦
                (edgeComp_adj_inr_inr G H s(w, u₂) s(a₂, b₂) f a.1 b.1).mpr
                  (deleteEdges_adj.mp h)⟩
          exact hr0.reachable.trans
            ⟨((pH.takeUntil y hy).induce _
              fun _ hm ↦ pH.support_takeUntil_subset_support hy hm).map emb⟩
      exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hbase x hx).symm.trans (hbase y hy)
    · dsimp [B]; rw [ite_eq_right hw]
      have _ : Nonempty ↥({(.inl w : W₁ ⊕ W₂)} : Set _) := ⟨⟨.inl w, rfl⟩⟩
      exact Connected.mk fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rw [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
  · intro w₁ w₂ hne; change Disjoint (B w₁) (B w₂); rw [Set.disjoint_left]; intro z hz1 hz2
    dsimp [B] at hz1 hz2; split_ifs at hz1 hz2 with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · rw [Set.mem_singleton_iff] at hz2; subst hz2
      rcases hz1 with h | ⟨_, _, h⟩; exacts [hne (h1.trans (Sum.inl.inj h).symm), by cases h]
    · rw [Set.mem_singleton_iff] at hz1; subst hz1
      rcases hz2 with h | ⟨_, _, h⟩; exacts [hne ((Sum.inl.inj h).trans h2.symm), by cases h]
    · rw [Set.mem_singleton_iff] at hz1 hz2; exact hne (Sum.inl.inj (hz1.symm.trans hz2))
  · intro w₁ w₂ hadj
    by_cases hse : s(w₁, w₂) = s(u₁, u₂)
    · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inr v₂, by simp [B, S_u, pH.end_mem_support], .inl w₂, by simp [B, hadj.ne.symm],
          ⟨hu₂, rfl⟩⟩
      · exact ⟨.inl w₁, by simp [B, hadj.ne], .inr v₂, by simp [B, S_u, pH.end_mem_support],
          ⟨hu₂, rfl⟩⟩
    · exact ⟨.inl w₁, by dsimp [B]; split_ifs with h <;> simp [S_u, h],
        .inl w₂, by dsimp [B]; split_ifs with h <;> simp [S_u, h], hadj, hse⟩

/-- **Erratum #1 repaired converse (vertex composition, left factor)**: if `vertexComp G H u v f`
is planar and `H \ {v}` is connected, then `G` is planar. -/
theorem isTopologicallyPlanar_left_of_vertexComp_connected_compl {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hp : (vertexComp G H u v f).IsTopologicallyPlanar)
    (hH_conn : (H.induce ({v} : Set V₂)ᶜ).Connected) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr
    (((isTopologicallyPlanar_iff_isWagnerPlanar _).mp hp).of_isMinor
      (minor_left_of_vertexComp_connected_compl u v f hH_conn))

/-- **Erratum #1 repaired converse (vertex composition, right factor)**: if `vertexComp G H u v f`
is planar and `G \ {u}` is connected, then `H` is planar. -/
theorem isTopologicallyPlanar_right_of_vertexComp_connected_compl {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hp : (vertexComp G H u v f).IsTopologicallyPlanar)
    (hG_conn : (G.induce ({u} : Set V₁)ᶜ).Connected) : H.IsTopologicallyPlanar :=
  isTopologicallyPlanar_left_of_vertexComp_connected_compl v u f.symm
    ((vertexCompSwapIso G H u v f).isTopologicallyPlanar_iff.mpr hp) hG_conn

/-- **Erratum #1 repaired converse (edge composition, left factor)**: if `edgeComp G H e₁ e₂ f`
is planar, `e₁ ∈ G.edgeSet`, `e₂ ∈ H.edgeSet`, and `e₂` is not a bridge of `H`, then `G` is
planar. -/
theorem isTopologicallyPlanar_left_of_edgeComp_not_isBridge {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    (hp : (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar)
    (hnb : ¬ H.IsBridge e₂) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr
    (((isTopologicallyPlanar_iff_isWagnerPlanar _).mp hp).of_isMinor
      (minor_left_of_edgeComp_not_isBridge he₁ he₂ f hnb))

/-- **Erratum #1 repaired converse (edge composition, right factor)**: if `edgeComp G H e₁ e₂ f`
is planar, `e₁ ∈ G.edgeSet`, `e₂ ∈ H.edgeSet`, and `e₁` is not a bridge of `G`, then `H` is
planar. -/
theorem isTopologicallyPlanar_right_of_edgeComp_not_isBridge {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    (hp : (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar)
    (hnb : ¬ G.IsBridge e₁) : H.IsTopologicallyPlanar :=
  isTopologicallyPlanar_left_of_edgeComp_not_isBridge he₂ he₁ f.symm
    ((edgeCompSwapIso G H e₁ e₂ f).isTopologicallyPlanar_iff.mpr hp) hnb

end PlanarBridgeCut

end Papers.arxiv_2110_04985
