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
public import Papers.arxiv_2110_04985.PlanarBridgeCut
public import Papers.arxiv_2110_04985.VertexReplaceable

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Planarity of Cubic Vertex and Edge Compositions

Formalizes the backward planarity theorems (`isTopologicallyPlanar_vertexComp`,
`isTopologicallyPlanar_edgeComp`) and repaired Erratum #1 equivalences
(`isTopologicallyPlanar_vertexComp_iff_of_connected_compl`,
`isTopologicallyPlanar_edgeComp_iff_of_not_isBridge`) for finite `3`-regular graphs from
`CospecpaperCambridge_revised3.tex` (`arXiv:2110.04985v1`, Section 2 Remark L159), under standard
Lean axioms.

## Main declarations

* `isTopologicallyPlanar_vertexComp`: `G.IsTopologicallyPlanar → H.IsTopologicallyPlanar →
  (vertexComp G H u v f).IsTopologicallyPlanar` (for `3`-regular `G, H`).
* `isTopologicallyPlanar_edgeComp`: `G.IsTopologicallyPlanar → H.IsTopologicallyPlanar →
  (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar` (for `3`-regular `G, H`).
* `isTopologicallyPlanar_vertexComp_iff_of_connected_compl`: two-sided planarity equivalence when
  both `G \ {u}` and `H \ {v}` are connected (Erratum #1).
* `isTopologicallyPlanar_edgeComp_iff_of_not_isBridge`: two-sided planarity equivalence when
  neither `e₁` nor `e₂` is a bridge (Erratum #1).

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2 Remark (L159), with Erratum #1 connectivity/non-bridge guards.

## Formalization Notes

Erratum #1 (Section 2, L159): the backward planarity direction holds unconditionally for finite
`3`-regular graphs, whereas the forward direction requires connected punctured factors `G \ {u}`,
`H \ {v}` or non-bridge edges `e₁`, `e₂` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph
open scoped List

section CubicPlanarity

private lemma sym2_eq_of_mem_of_ne {V : Type*} {a b x₁ x₂ : V}
    (hx₁ : x₁ ∈ (s(a, b) : Set V)) (hx₂ : x₂ ∈ (s(a, b) : Set V)) (hne : x₁ ≠ x₂) :
    s(x₁, x₂) = s(a, b) := by
  rcases (by simpa using hx₁ : x₁ = a ∨ x₁ = b) with h1 | h1 <;>
    rcases (by simpa using hx₂ : x₂ = a ∨ x₂ = b) with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact (hne (h1.trans h2.symm)).elim

private def isCrossSym2 {W₁ W₂ : Type*} : Sym2 (W₁ ⊕ W₂) → Bool :=
  Sym2.lift ⟨fun a b ↦ a.isLeft != b.isLeft, fun a b ↦ by cases a <;> cases b <;> rfl⟩

@[simp]
private lemma isCrossSym2_mk {W₁ W₂ : Type*} (a b : W₁ ⊕ W₂) :
    isCrossSym2 s(a, b) = (a.isLeft != b.isLeft) := rfl

private lemma even_countP_isCrossSym2_walk {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {a b : W₁ ⊕ W₂} (w : J.Walk a b) :
    Even (w.edges.countP (fun e ↦ isCrossSym2 e)) ↔ a.isLeft = b.isLeft := by
  induction w with
  | nil => simp
  | @cons a c b _ _ ih =>
    rw [Walk.edges_cons, List.countP_cons]
    rcases a with _ | _ <;> rcases c with _ | _ <;> rcases b with _ | _ <;>
      simp_all [Nat.even_add_one]

private lemma card_neighborSet_preimage_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (u : V)
    [Fintype ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V)ᶜ)] :
    Fintype.card ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V)ᶜ) ≤ 3 := by
  rw [Fintype.card_congr
    { toFun := fun a ↦ (⟨a.1.1, a.2⟩ : G.neighborSet u)
      invFun := fun b ↦ ⟨⟨b.1, (G.ne_of_adj ((G.mem_neighborSet u b.1).mp b.2)).symm⟩, b.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }, G.card_neighborSet_eq_degree, hG.degree_eq u]

private lemma card_sym2_set_le_two {V : Type*} (u₁ u₂ : V) [Fintype (s(u₁, u₂) : Set V)] :
    Fintype.card (s(u₁, u₂) : Set V) ≤ 2 := by
  classical
  have hsub : (Finset.univ.image (Subtype.val : (s(u₁, u₂) : Set V) → V)) ⊆ {u₁, u₂} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; simpa using a.2
  calc Fintype.card (s(u₁, u₂) : Set V)
      = (Finset.univ.image (Subtype.val : (s(u₁, u₂) : Set V) → V)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    _ ≤ ({u₁, u₂} : Finset V).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le u₁ {u₂}

private lemma k33_adj_inl_inr (i j : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) := Or.inl ⟨rfl, rfl⟩

private lemma k33_adj_inr_inl (j i : Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr j) (.inl i) := Or.inr ⟨rfl, rfl⟩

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

private lemma connected_image_of_adj_or_eq {U V : Type*} {J : SimpleGraph U} {G : SimpleGraph V}
    (π : U → V) (hπ : ∀ ⦃a b : U⦄, J.Adj a b → π a = π b ∨ G.Adj (π a) (π b))
    {S : Set U} (hS : (J.induce S).Connected) : (G.induce (π '' S)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hS.nonempty
  have _ : Nonempty ↥(π '' S) := ⟨⟨π x₀, x₀, hx₀, rfl⟩⟩
  refine Connected.mk fun ⟨_, x₁, hx₁, rfl⟩ ⟨_, x₂, hx₂, rfl⟩ ↦ ?_
  obtain ⟨w⟩ := hS ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  suffices ∀ {a b : ↥S}, (J.induce S).Walk a b →
      (G.induce (π '' S)).Reachable ⟨π a.1, a.1, a.2, rfl⟩ ⟨π b.1, b.1, b.2, rfl⟩ from this w
  intro a b p
  induction p with
  | nil => exact .refl _
  | @cons a c b hadj _ ih =>
    rcases hπ hadj with heq | hadjG
    · exact (show (⟨π a.1, a.1, a.2, rfl⟩ : ↥(π '' S)) = ⟨π c.1, c.1, c.2, rfl⟩ from
        Subtype.ext heq) ▸ ih
    · exact (Adj.reachable (show (G.induce (π '' S)).Adj ⟨π a.1, a.1, a.2, rfl⟩
        ⟨π c.1, c.1, c.2, rfl⟩ from hadjG)).trans ih

private lemma minorModel_of_directed_paths {W U : Type*} {H : SimpleGraph W} {J : SimpleGraph U}
    {g : W → U} (hmod : IsTopologicalMinorModel H J g) (dir : Sym2 W → W)
    (hdir : ∀ ⦃u v : W⦄, H.Adj u v → dir s(u, v) ∈ s(u, v)) :
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → J.Walk (g u) (g v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse ∧ (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), g w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂)) ∧
      IsMinorModel H J (fun w ↦ {x : U | x = g w ∨
        ∃ (v : W) (h : H.Adj w v), dir s(w, v) = w ∧ x ∈ (P h).support.dropLast}) := by
  rcases hmod with ⟨hg_inj, P, hP_symm, hP_path, hP_avoid, hP_disj⟩
  let B : W → Set U := fun w ↦ {x : U | x = g w ∨
    ∃ (v : W) (h : H.Adj w v), dir s(w, v) = w ∧ x ∈ (P h).support.dropLast}
  refine ⟨P, fun _ _ h ↦ ⟨hP_symm h, hP_path h⟩, hP_avoid, hP_disj, ?_⟩
  refine (isMinorModel_iff H J B).mpr ⟨fun w ↦ ⟨g w, Or.inl rfl⟩, fun w ↦ ?_,
    fun w₁ w₂ hne ↦ ?_, fun u v huv ↦ ?_⟩
  · have _ : Nonempty ↥(B w) := ⟨⟨g w, Or.inl rfl⟩⟩
    have hbase : ∀ x (hx : x ∈ B w), (J.induce (B w)).Reachable ⟨g w, Or.inl rfl⟩ ⟨x, hx⟩ := by
      rintro x (rfl | ⟨v, h, hd, hxdl⟩)
      · exact .refl _
      · suffices ∀ {a b : U} (p : J.Walk a b) (hp : ¬ p.Nil)
            (hs : ∀ y ∈ p.support.dropLast, y ∈ B w) {z : U} (hz : z ∈ p.support.dropLast),
            (J.induce (B w)).Reachable ⟨a, hs a (by
              cases p with
              | nil => exact (hp .nil).elim
              | cons _ q =>
                simp [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil])⟩
              ⟨z, hs z hz⟩ from
          this (P h) (fun hn ↦ hg_inj.ne h.ne hn.eq) (fun y hy ↦ Or.inr ⟨v, h, hd, hy⟩) hxdl
        intro a b p
        induction p with
        | nil => intro hp; exact (hp .nil).elim
        | @cons a c b hadj q ih =>
          intro _ hs z hz
          have hq_ne := q.support_ne_nil
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne, List.mem_cons] at hz
          rcases hz with rfl | hzq
          · exact .refl _
          · have hq_nn : ¬ q.Nil := fun hn ↦ by simp [Walk.nil_iff_support_eq.mp hn] at hzq
            have hs_q : ∀ y ∈ q.support.dropLast, y ∈ B w := fun y hy ↦ hs y (by
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne]; exact .tail _ hy)
            have hc_dl : c ∈ q.support.dropLast := by
              cases q with
              | nil => exact (hq_nn .nil).elim
              | cons _ r =>
                simp [Walk.support_cons, List.dropLast_cons_of_ne_nil r.support_ne_nil]
            have ha_dl : a ∈ (Walk.cons hadj q).support.dropLast := by
              simp [Walk.support_cons, List.dropLast_cons_of_ne_nil hq_ne]
            exact (Adj.reachable (show (J.induce (B w)).Adj ⟨a, hs a ha_dl⟩
              ⟨c, hs_q c hc_dl⟩ from hadj)).trans (ih hq_nn hs_q hzq)
    exact Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hbase x hx).symm.trans (hbase y hy)
  · change Disjoint (B w₁) (B w₂); rw [Set.disjoint_left]
    have mem_dl : ∀ {a b : U} {p : J.Walk a b} (hp : p.IsPath) {z : U},
        z ∈ p.support.dropLast → z ∈ p.support ∧ z ≠ b := fun {a b p} hp {z} hz ↦
      ⟨List.dropLast_subset _ hz, fun hzb ↦ by
        subst hzb; have hnd := hp.support_nodup
        rw [← List.dropLast_append_getLast p.support_ne_nil, Walk.getLast_support] at hnd
        exact (List.disjoint_of_nodup_append hnd hz) (List.mem_singleton_self z)⟩
    rintro z (rfl | ⟨v₁, h₁, hd₁, hdl₁⟩) (heq | ⟨v₂, h₂, hd₂, hdl₂⟩)
    · exact hne (hg_inj heq)
    · obtain ⟨hzs, hzne⟩ := mem_dl (hP_path h₂) hdl₂
      exact (hP_avoid h₂ w₁ hzs).elim hne fun h ↦ hzne (congrArg g h)
    · obtain ⟨hzs, hzne⟩ := mem_dl (hP_path h₁) hdl₁
      exact (hP_avoid h₁ w₂ (heq ▸ hzs)).elim (hne ∘ Eq.symm)
        fun h ↦ hzne (heq.trans (congrArg g h))
    · obtain ⟨hzs₁, hzne₁⟩ := mem_dl (hP_path h₁) hdl₁
      obtain ⟨hzs₂, hzne₂⟩ := mem_dl (hP_path h₂) hdl₂
      have he_ne : s(w₁, v₁) ≠ s(w₂, v₂) := fun heq ↦ hne (hd₁ ▸ hd₂ ▸ congrArg dir heq)
      obtain ⟨he₁, he₂⟩ := hP_disj h₁ h₂ he_ne z hzs₁ hzs₂
      exact hne (hg_inj ((he₁.resolve_right hzne₁).symm.trans (he₂.resolve_right hzne₂)))
  · rcases Sym2.mem_iff.mp (hdir huv) with hdu | hdv
    · have hnn : ¬ (P huv).Nil := fun hn ↦ hg_inj.ne huv.ne hn.eq
      exact ⟨(P huv).penultimate,
        Or.inr ⟨v, huv, hdu, Walk.penultimate_mem_dropLast_support hnn⟩,
        g v, Or.inl rfl, Walk.adj_penultimate hnn⟩
    · have hdv' : dir s(v, u) = v := by rwa [Sym2.eq_swap]
      have hnn : ¬ (P huv.symm).Nil := fun hn ↦ hg_inj.ne huv.symm.ne hn.eq
      exact ⟨g u, Or.inl rfl, (P huv.symm).penultimate,
        Or.inr ⟨u, huv.symm, hdv', Walk.penultimate_mem_dropLast_support hnn⟩,
        (Walk.adj_penultimate hnn).symm⟩

private lemma k33_cut_structure (side : Fin 3 ⊕ Fin 3 → Bool)
    (hcut : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p ↦ side (.inl p.1) != side (.inr p.2)).card ≤ 3) :
    (∀ w, side w = true) ∨ (∀ w, side w = false) ∨
    (∃ w₀, side w₀ = false ∧ ∀ w ≠ w₀, side w = true) ∨
    (∃ w₀, side w₀ = true ∧ ∀ w ≠ w₀, side w = false) := by
  revert side hcut; decide

private lemma k33_cut_structure_two (side : Fin 3 ⊕ Fin 3 → Bool)
    (hcut : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p ↦ side (.inl p.1) != side (.inr p.2)).card ≤ 2) :
    (∀ w, side w = true) ∨ (∀ w, side w = false) := by
  revert side hcut; decide

private lemma minor_proj_of_single_bad_branch {W U V : Type*} {H : SimpleGraph W}
    {J : SimpleGraph U} {G : SimpleGraph V} {B : W → Set U} (hB : IsMinorModel H J B)
    (π : U → V) (hπ : ∀ ⦃a b : U⦄, J.Adj a b → π a = π b ∨ G.Adj (π a) (π b))
    (u₀ : V) (hfib : ∀ x y : U, π x = π y → x = y ∨ (π x = u₀ ∧ π y = u₀))
    (w₀ : W) (hbad : ∀ w : W, w ≠ w₀ → ∀ x ∈ B w, π x ≠ u₀) :
    IsMinor H G := by
  refine (isMinor_iff H G).mpr ⟨fun w ↦ π '' B w, (isMinorModel_iff H G _).mpr
    ⟨fun w ↦ let ⟨x, hx⟩ := hB.nonempty w; ⟨π x, x, hx, rfl⟩,
     fun w ↦ connected_image_of_adj_or_eq π hπ (hB.connected w), fun w₁ w₂ hne ↦ ?_,
     fun w₁ w₂ hadj ↦ ?_⟩⟩
  · change Disjoint (π '' B w₁) (π '' B w₂); rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    rcases hfib x₁ x₂ heq.symm with rfl | ⟨hu₁, hu₂⟩
    · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
    · by_cases hw₁ : w₁ = w₀
      · subst hw₁; exact hbad w₂ hne.symm x₂ hx₂ hu₂
      · exact hbad w₁ hw₁ x₁ hx₁ hu₁
  · obtain ⟨x₁, hx₁, x₂, hx₂, hadjJ⟩ := hB.exists_adj hadj
    rcases hπ hadjJ with heq | hadjG
    · exfalso; rcases hfib x₁ x₂ heq with rfl | ⟨hu₁, hu₂⟩
      · exact Set.disjoint_left.mp (hB.disjoint hadj.ne) hx₁ hx₂
      · by_cases hw₁ : w₁ = w₀
        · subst hw₁; exact hbad w₂ hadj.ne.symm x₂ hx₂ hu₂
        · exact hbad w₁ hw₁ x₁ hx₁ hu₁
    · exact ⟨π x₁, ⟨x₁, hx₁, rfl⟩, π x₂, ⟨x₂, hx₂, rfl⟩, hadjG⟩

private lemma k33_cross_edges_bound {W₁ W₂ : Type*} {G' : SimpleGraph W₁} {H' : SimpleGraph W₂}
    {S₁ : Set W₁} {S₂ : Set W₂} (φ : S₁ ≃ S₂) [Fintype S₁]
    {g : Fin 3 ⊕ Fin 3 → W₁ ⊕ W₂}
    (P : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
      (G'.matchingJoin H' φ).Walk (g u) (g v))
    (hg_inj : Function.Injective g)
    (hP_path : ∀ ⦃u v⦄ (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v), (P h).IsPath)
    (hP_disj : ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₁ v₁)
      (h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = g u₁ ∨ z = g v₁) ∧ (z = g u₂ ∨ z = g v₂)) :
    (∑ p : Fin 3 × Fin 3,
      ((P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e))) ≤
        Fintype.card S₁ := by
  classical
  let Ec : Fin 3 × Fin 3 → Finset (Sym2 (W₁ ⊕ W₂)) := fun p ↦
    ((P (k33_adj_inl_inr p.1 p.2)).edges.filter fun e ↦ isCrossSym2 e).toFinset
  have hdisj : ∀ p q : Fin 3 × Fin 3, p ≠ q → Disjoint (Ec p) (Ec q) := fun p q hpq ↦ by
    refine Finset.disjoint_of_subset_left (fun e he ↦ List.mem_toFinset.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp he)).1) (Finset.disjoint_of_subset_right
        (fun e he ↦ List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp he)).1)
        (k33_paths_disjoint_edges hg_inj hP_disj _ _ fun heq ↦ hpq (by
          rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, _⟩
          · exact Prod.ext (Sum.inl.inj a) (Sum.inr.inj b)
          · cases a)))
  let emb : S₁ → Sym2 (W₁ ⊕ W₂) := fun x ↦ s(.inl x.1, .inr (φ x).1)
  have hsub : Finset.univ.biUnion Ec ⊆ Finset.univ.image emb := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨p, _, hep⟩
    rw [List.mem_toFinset, List.mem_filter] at hep
    have hm := (P (k33_adj_inl_inr p.1 p.2)).edges_subset_edgeSet hep.1
    induction e using Sym2.ind with | h a b =>
    have hadj := (G'.matchingJoin H' φ).mem_edgeSet.mp hm
    rcases a with x | y <;> rcases b with x' | y'
    · simp at hep
    · rcases (matchingJoin_adj_inl_inr ..).mp hadj with ⟨hx, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
    · rcases (matchingJoin_adj_inr_inl ..).mp hadj with ⟨hx, rfl⟩
      rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨⟨x', hx⟩, Finset.mem_univ _, rfl⟩
    · simp at hep
  have hce : ∀ p, (Ec p).card =
      (P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e) := fun p ↦ by
    dsimp [Ec]
    rw [List.toFinset_card_of_nodup ((hP_path _).isTrail.edges_nodup.filter _),
      ← List.countP_eq_length_filter]
  calc ∑ p : Fin 3 × Fin 3, (P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e)
      = (Finset.univ.biUnion Ec).card := by
        rw [Finset.card_biUnion fun p _ q _ h ↦ hdisj p q h]
        exact Finset.sum_congr rfl fun p _ ↦ (hce p).symm
    _ ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
    _ ≤ Fintype.card S₁ := Finset.card_image_le.trans (by simp)

private lemma k33_cut_card_le {W₁ W₂ : Type*} {G' : SimpleGraph W₁} {H' : SimpleGraph W₂}
    {S₁ : Set W₁} {S₂ : Set W₂} (φ : S₁ ≃ S₂) [Fintype S₁] {g : Fin 3 ⊕ Fin 3 → W₁ ⊕ W₂}
    (hmod : IsTopologicalMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
      (G'.matchingJoin H' φ) g) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p ↦ (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft).card ≤ Fintype.card S₁ := by
  rcases hmod with ⟨hg_inj, P, _, hP_path, _, hP_disj⟩
  calc ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
        fun p ↦ (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft).card
      = ∑ _p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
          (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft), 1 := by simp
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
          (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft),
          (P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e) :=
        Finset.sum_le_sum fun p hp ↦ by
          by_contra h0
          have hev := (even_countP_isCrossSym2_walk (P (k33_adj_inl_inr p.1 p.2))).mp
            (by rw [Nat.eq_zero_of_not_pos h0]; exact Even.zero)
          have hne := (Finset.mem_filter.mp hp).2; rw [hev] at hne; simp at hne
    _ ≤ Fintype.card S₁ := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
        (k33_cross_edges_bound φ P hg_inj hP_path hP_disj)

private lemma walk_no_inr_of_inl_of_countP_zero {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {a b : W₁ ⊕ W₂} (w : J.Walk a b) (ha : a.isLeft = true)
    (h0 : w.edges.countP (fun e ↦ isCrossSym2 e) = 0) :
    ∀ z ∈ w.support, z.isLeft = true := by
  induction w with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons a c b _ _ ih =>
    rw [Walk.edges_cons, List.countP_cons] at h0
    have hc : c.isLeft = true := by rcases a with _ | _ <;> rcases c with _ | _ <;> simp_all
    intro z hz; rcases List.mem_cons.mp hz with rfl | hzr
    · exact ha
    · rw [isCrossSym2_mk, ha, hc] at h0; exact ih hc (by simpa using h0) z hzr

private lemma k33_support_left_of_zero {W₁ W₂ : Type*} {J : SimpleGraph (W₁ ⊕ W₂)}
    {g : Fin 3 ⊕ Fin 3 → W₁ ⊕ W₂}
    {P : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v →
      J.Walk (g u) (g v)}
    (hP_symm : ∀ ⦃u v⦄ (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v),
      P h.symm = (P h).reverse)
    {w v' : Fin 3 ⊕ Fin 3} (hv' : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w v')
    (hzero : ∀ i j, s(.inl i, .inr j) = s(w, v') →
      (g (.inl i)).isLeft = true ∧
      (P (k33_adj_inl_inr i j)).edges.countP (fun e ↦ isCrossSym2 e) = 0)
    {z : W₁ ⊕ W₂} (hz : z ∈ (P hv').support) : z.isLeft = true := by
  rcases w with i | j <;> rcases v' with i' | j'
  · simp at hv'
  · obtain ⟨hl, h0⟩ := hzero i j' rfl
    exact walk_no_inr_of_inl_of_countP_zero _ hl h0 z hz
  · obtain ⟨hl, h0⟩ := hzero i' j Sym2.eq_swap
    have hr := hP_symm (k33_adj_inl_inr i' j)
    have hz' : z ∈ (P (k33_adj_inl_inr i' j)).support := by
      have hv_eq : hv' = (k33_adj_inl_inr i' j).symm := Subsingleton.elim _ _
      rw [hv_eq, hr, Walk.support_reverse, List.mem_reverse] at hz; exact hz
    exact walk_no_inr_of_inl_of_countP_zero _ hl h0 z hz'
  · simp at hv'

private lemma minor_k33_vertexComp_left {W₁ W₂ : Type*} [Fintype W₁]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (u : W₁) (v : W₂) (f : G.neighborSet u ≃ H.neighborSet v)
    {g : Fin 3 ⊕ Fin 3 → ↥({u} : Set W₁)ᶜ ⊕ ↥({v} : Set W₂)ᶜ}
    (hmod : IsTopologicalMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
      (vertexComp G H u v f) g)
    (hcase : (∀ w, (g w).isLeft = true) ∨
      ∃ w₀, (g w₀).isLeft = false ∧ ∀ w ≠ w₀, (g w).isLeft = true) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  let φ := vertexCompJoinEquiv G H u v f
  have hmod' : IsTopologicalMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
      ((G.induce ({u} : Set W₁)ᶜ).matchingJoin (H.induce ({v} : Set W₂)ᶜ) φ) g :=
    vertexComp_eq_matchingJoin G H u v f ▸ hmod
  let π : ↥({u} : Set W₁)ᶜ ⊕ ↥({v} : Set W₂)ᶜ → W₁ := Sum.elim Subtype.val (fun _ ↦ u)
  have hπ : ∀ ⦃a b⦄,
      ((G.induce ({u} : Set W₁)ᶜ).matchingJoin (H.induce ({v} : Set W₂)ᶜ) φ).Adj a b →
      π a = π b ∨ G.Adj (π a) (π b) := by
    intro a b hab
    rw [← vertexComp_eq_matchingJoin] at hab
    rcases a with x | y <;> rcases b with x' | y'
    · exact Or.inr hab
    · exact Or.inr hab.1.symm
    · exact Or.inr hab.1
    · exact Or.inl rfl
  have hfib : ∀ x y, π x = π y → x = y ∨ (π x = u ∧ π y = u) := by
    rintro (x | y) (x' | y') heq
    · exact Or.inl (congrArg Sum.inl (Subtype.ext heq))
    · exact (x.2 heq).elim
    · exact (x'.2 heq.symm).elim
    · exact Or.inr ⟨rfl, rfl⟩
  have hπ_ne : ∀ z : ↥({u} : Set W₁)ᶜ ⊕ ↥({v} : Set W₂)ᶜ, z.isLeft = true → π z ≠ u := by
    rintro (x | _) h; exacts [x.2, Bool.noConfusion h]
  rcases hcase with hall | ⟨w₀, hw₀, hrest⟩
  · let dir : Sym2 (Fin 3 ⊕ Fin 3) → Fin 3 ⊕ Fin 3 := fun e ↦ (Quot.out e).1
    obtain ⟨P, hP_sp, _, hP_disj, hB⟩ :=
      minorModel_of_directed_paths hmod' dir (fun _ _ _ ↦ Sym2.out_fst_mem _)
    have hsum := (k33_cross_edges_bound φ P hmod'.1 (fun _ _ h ↦ (hP_sp h).2) hP_disj).trans
      (card_neighborSet_preimage_le hG u)
    have heven : ∀ p : Fin 3 × Fin 3,
        Even ((P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e)) := fun p ↦ by
      rw [even_countP_isCrossSym2_walk, hall, hall]
    by_cases hex : ∃ p₀ : Fin 3 × Fin 3,
        0 < (P (k33_adj_inl_inr p₀.1 p₀.2)).edges.countP (fun e ↦ isCrossSym2 e)
    · obtain ⟨p₀, hp₀⟩ := hex
      have huniq : ∀ q : Fin 3 × Fin 3, q ≠ p₀ →
          (P (k33_adj_inl_inr q.1 q.2)).edges.countP (fun e ↦ isCrossSym2 e) = 0 := fun q hq ↦ by
        by_contra hnz; obtain ⟨k₁, hk₁⟩ := heven p₀; obtain ⟨k₂, hk₂⟩ := heven q
        have hsub2 :=
          (Finset.sum_le_sum_of_subset (Finset.subset_univ ({p₀, q} : Finset _))).trans hsum
        rw [Finset.sum_pair hq.symm] at hsub2; omega
      refine minor_proj_of_single_bad_branch hB π hπ u hfib (dir s(.inl p₀.1, .inr p₀.2))
        fun w hw z hz ↦ hπ_ne z ?_
      rcases hz with rfl | ⟨v', hv', hdir_w, hdl⟩
      · exact hall w
      · exact k33_support_left_of_zero (fun _ _ h ↦ (hP_sp h).1) hv'
          (fun i j hij ↦ ⟨hall _, huniq (i, j) fun h ↦ hw (hdir_w ▸ hij ▸ congrArg dir (by
            rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]))⟩)
          (List.dropLast_subset _ hdl)
    · push Not at hex
      refine minor_proj_of_single_bad_branch hB π hπ u hfib (.inl 0) fun w _ z hz ↦ hπ_ne z ?_
      rcases hz with rfl | ⟨v', hv', _, hdl⟩
      · exact hall w
      · exact k33_support_left_of_zero (fun _ _ h ↦ (hP_sp h).1) hv'
          (fun i j _ ↦ ⟨hall _, Nat.eq_zero_of_le_zero (hex (i, j))⟩) (List.dropLast_subset _ hdl)
  · let dir : Sym2 (Fin 3 ⊕ Fin 3) → Fin 3 ⊕ Fin 3 := fun e ↦
      if w₀ ∈ e then w₀ else (Quot.out e).1
    obtain ⟨P, hP_sp, _, hP_disj, hB⟩ := minorModel_of_directed_paths hmod' dir fun a b _ ↦ by
      dsimp [dir]; split_ifs with h; exacts [h, Sym2.out_fst_mem _]
    have hsum := (k33_cross_edges_bound φ P hmod'.1 (fun _ _ h ↦ (hP_sp h).2) hP_disj).trans
      (card_neighborSet_preimage_le hG u)
    have hzero : ∀ p : Fin 3 × Fin 3, w₀ ∉ s((.inl p.1 : Fin 3 ⊕ Fin 3), .inr p.2) →
        (P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e) = 0 := by
      intro p hp_not
      let S_inc : Finset (Fin 3 × Fin 3) :=
        Finset.univ.filter fun r ↦ w₀ ∈ s((.inl r.1 : Fin 3 ⊕ Fin 3), .inr r.2)
      have hcard_inc : S_inc.card = 3 := by clear * - w₀; revert w₀; decide
      have h3_le : 3 ≤ ∑ r ∈ S_inc,
          (P (k33_adj_inl_inr r.1 r.2)).edges.countP (fun e ↦ isCrossSym2 e) := by
        calc 3 = ∑ _r ∈ S_inc, 1 := by simp [hcard_inc]
          _ ≤ _ := Finset.sum_le_sum fun r hr ↦ by
            by_contra h0
            have hev := (even_countP_isCrossSym2_walk (P (k33_adj_inl_inr r.1 r.2))).mp
              (by rw [Nat.eq_zero_of_not_pos h0]; exact Even.zero)
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hr).2 with rfl | rfl
            · rw [hw₀, hrest (.inr r.2) (by simp)] at hev; cases hev
            · rw [hrest (.inl r.1) (by simp), hw₀] at hev; cases hev
      have hp_not_S : p ∉ S_inc := fun hm ↦ hp_not (Finset.mem_filter.mp hm).2
      have hle := (Finset.sum_le_sum_of_subset (Finset.subset_univ (insert p S_inc))).trans hsum
      rw [Finset.sum_insert hp_not_S] at hle; omega
    refine minor_proj_of_single_bad_branch hB π hπ u hfib w₀ fun w hw z hz ↦ hπ_ne z ?_
    rcases hz with rfl | ⟨v', hv', hdir_w, hdl⟩
    · exact hrest w hw
    · have hnot : w₀ ∉ s(w, v') := fun hm ↦ hw (by
        dsimp [dir] at hdir_w; rw [ite_eq_left hm] at hdir_w; exact hdir_w.symm)
      exact k33_support_left_of_zero (fun _ _ h ↦ (hP_sp h).1) hv'
        (fun i j hij ↦ ⟨hrest (.inl i) fun h ↦ hnot (hij ▸ h ▸ Sym2.mem_mk_left _ _),
          hzero (i, j) (hij ▸ hnot)⟩) (List.dropLast_subset _ hdl)

/-- **Planarity sufficient condition (`←`) for cubic vertex composition** (Remark L159): if `G`
and `H` are finite `3`-regular planar graphs, then `vertexComp G H u v f` is planar. -/
theorem isTopologicallyPlanar_vertexComp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hpG : G.IsTopologicallyPlanar) (hpH : H.IsTopologicallyPlanar) :
    (vertexComp G H u v f).IsTopologicallyPlanar := by
  classical
  have hreg := isRegularOfDegree_vertexComp hG hH u v f
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar, isKuratowskiPlanar_iff]
  refine ⟨not_isTopologicalMinor_k5_of_degree_le_three (fun z ↦ (hreg.degree_eq z).le), ?_⟩
  rintro ⟨g, hmod⟩
  have hcut3 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p ↦ (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft).card ≤ 3 :=
    (k33_cut_card_le (vertexCompJoinEquiv G H u v f)
      (vertexComp_eq_matchingJoin G H u v f ▸ hmod)).trans (card_neighborSet_preimage_le hG u)
  have swap_mod := hmod.comp (vertexCompSwapIso G H u v f).symm.toCopy.isTopologicalMinorModel
  have hswap_l : ∀ w, (((vertexCompSwapIso G H u v f).symm.toCopy ∘ g) w).isLeft =
      !(g w).isLeft := fun w ↦ by
    change (Equiv.sumComm _ _ (g w)).isLeft = !(g w).isLeft
    cases g w <;> rfl
  rcases k33_cut_structure (fun w ↦ (g w).isLeft) hcut3 with
    hallL | hallR | h51L | ⟨w₀, hw₀, hrest⟩
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpG).2
      (minor_k33_vertexComp_left hG u v f hmod (Or.inl hallL))
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar H).mp hpH).2
      (minor_k33_vertexComp_left hH v u f.symm swap_mod
        (Or.inl fun w ↦ by rw [hswap_l, hallR w]; rfl))
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpG).2
      (minor_k33_vertexComp_left hG u v f hmod (Or.inr h51L))
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar H).mp hpH).2
      (minor_k33_vertexComp_left hH v u f.symm swap_mod
        (Or.inr ⟨w₀, by rw [hswap_l, hw₀]; rfl,
          fun w hw ↦ by rw [hswap_l, hrest w hw]; rfl⟩))

private lemma minor_k33_edgeComp_left {W₁ W₂ : Type*}
    {G : SimpleGraph W₁} {H : SimpleGraph W₂}
    {e₁ : Sym2 W₁} (he₁ : e₁ ∈ G.edgeSet) (e₂ : Sym2 W₂) (f : (e₁ : Set W₁) ≃ (e₂ : Set W₂))
    {g : Fin 3 ⊕ Fin 3 → W₁ ⊕ W₂}
    (hmod : IsTopologicalMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
      (edgeComp G H e₁ e₂ f) g)
    (hall : ∀ w, (g w).isLeft = true) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  induction e₁ using Sym2.ind with | h u₁ u₂ =>
  have hadj₁ : G.Adj u₁ u₂ := G.mem_edgeSet.mp he₁
  have hmod' : IsTopologicalMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
      ((G.deleteEdges {s(u₁, u₂)}).matchingJoin (H.deleteEdges {e₂}) f) g :=
    edgeComp_eq_matchingJoin G H s(u₁, u₂) e₂ f ▸ hmod
  let π : W₁ ⊕ W₂ → W₁ := Sum.elim id (fun _ ↦ u₁)
  have hπ : ∀ ⦃a b⦄, ((G.deleteEdges {s(u₁, u₂)}).matchingJoin (H.deleteEdges {e₂}) f).Adj a b →
      π a = π b ∨ G.Adj (π a) (π b) := by
    intro a b hab
    rw [← edgeComp_eq_matchingJoin] at hab
    rcases a with x | y <;> rcases b with x' | y'
    · exact Or.inr hab.1
    · rcases (by simpa using hab.1 : x = u₁ ∨ x = u₂) with rfl | rfl
      exacts [Or.inl rfl, Or.inr hadj₁.symm]
    · rcases (by simpa using hab.1 : x' = u₁ ∨ x' = u₂) with rfl | rfl
      exacts [Or.inl rfl, Or.inr hadj₁]
    · exact Or.inl rfl
  have hfib : ∀ x y, π x = π y → x = y ∨ (π x = u₁ ∧ π y = u₁) := by
    rintro (x | y) (x' | y') heq
    · exact Or.inl (congrArg Sum.inl heq)
    · exact Or.inr ⟨heq, rfl⟩
    · exact Or.inr ⟨rfl, heq.symm⟩
    · exact Or.inr ⟨rfl, rfl⟩
  let dir : Sym2 (Fin 3 ⊕ Fin 3) → Fin 3 ⊕ Fin 3 := fun e ↦
    if h : ∃ w ∈ e, g w = .inl u₁ then h.choose else (Quot.out e).1
  obtain ⟨P, hP_sp, hP_avoid, hP_disj, hB⟩ :=
    minorModel_of_directed_paths hmod' dir fun a b _ ↦ by
      dsimp [dir]; split_ifs with h; exacts [h.choose_spec.1, Sym2.out_fst_mem _]
  let _ : Fintype (s(u₁, u₂) : Set W₁) := Fintype.ofFinset {u₁, u₂} (fun x ↦ by simp)
  have hsum := (k33_cross_edges_bound f P hmod'.1 (fun _ _ h ↦ (hP_sp h).2) hP_disj).trans
    (card_sym2_set_le_two u₁ u₂)
  have heven : ∀ p : Fin 3 × Fin 3,
      Even ((P (k33_adj_inl_inr p.1 p.2)).edges.countP (fun e ↦ isCrossSym2 e)) := fun p ↦ by
    rw [even_countP_isCrossSym2_walk, hall, hall]
  by_cases hex : ∃ p₀ : Fin 3 × Fin 3,
      0 < (P (k33_adj_inl_inr p₀.1 p₀.2)).edges.countP (fun e ↦ isCrossSym2 e)
  · obtain ⟨p₀, hp₀⟩ := hex
    have huniq : ∀ q : Fin 3 × Fin 3, q ≠ p₀ →
        (P (k33_adj_inl_inr q.1 q.2)).edges.countP (fun e ↦ isCrossSym2 e) = 0 := fun q hq ↦ by
      by_contra hnz; obtain ⟨k₁, hk₁⟩ := heven p₀; obtain ⟨k₂, hk₂⟩ := heven q
      have hsub2 :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ ({p₀, q} : Finset _))).trans hsum
      rw [Finset.sum_pair hq.symm] at hsub2; omega
    have hu₁_supp : Sum.inl u₁ ∈ (P (k33_adj_inl_inr p₀.1 p₀.2)).support := by
      let w := P (k33_adj_inl_inr p₀.1 p₀.2)
      obtain ⟨k, hk⟩ := heven p₀
      have hge2 : 2 ≤ w.edges.countP (fun e ↦ isCrossSym2 e) := by
        have hk' : w.edges.countP (fun e ↦ isCrossSym2 e) = k + k := hk
        have hp₀' : 0 < w.edges.countP (fun e ↦ isCrossSym2 e) := hp₀
        omega
      by_contra hu₁_not
      have hle1 : (w.edges.filter fun e ↦ isCrossSym2 e).toFinset ⊆
          {s(.inl u₂, .inr (f ⟨u₂, Sym2.mem_mk_right u₁ u₂⟩).1)} := by
        intro e he; rw [List.mem_toFinset, List.mem_filter] at he
        have hm := w.edges_subset_edgeSet he.1
        induction e using Sym2.ind with | h a b =>
        have hadj :=
          ((G.deleteEdges {s(u₁, u₂)}).matchingJoin (H.deleteEdges {e₂}) f).mem_edgeSet.mp hm
        rcases a with x | y <;> rcases b with x' | y'
        · simp at he
        · rcases (matchingJoin_adj_inl_inr ..).mp hadj with ⟨hx, rfl⟩
          rcases (by simpa using hx : x = u₁ ∨ x = u₂) with rfl | rfl
          · exact (hu₁_not (w.fst_mem_support_of_mem_edges he.1)).elim
          · simp
        · rcases (matchingJoin_adj_inr_inl ..).mp hadj with ⟨hx, rfl⟩
          rcases (by simpa using hx : x' = u₁ ∨ x' = u₂) with rfl | rfl
          · exact (hu₁_not (w.snd_mem_support_of_mem_edges he.1)).elim
          · rw [Sym2.eq_swap]; simp
        · simp at he
      have h1 : (w.edges.filter fun e ↦ isCrossSym2 e).toFinset.card ≤ 1 :=
        (Finset.card_le_card hle1).trans (Finset.card_singleton _).le
      rw [List.toFinset_card_of_nodup ((hP_sp _).2.isTrail.edges_nodup.filter _),
        ← List.countP_eq_length_filter] at h1; omega
    let e₀ : Sym2 (Fin 3 ⊕ Fin 3) := s(.inl p₀.1, .inr p₀.2)
    refine minor_proj_of_single_bad_branch hB π hπ u₁ hfib (dir e₀) fun w hw z hz hπz ↦ ?_
    have hzl : z.isLeft = true := by
      rcases hz with rfl | ⟨v', hv', hdir_w, hdl⟩
      · exact hall w
      · exact k33_support_left_of_zero (fun _ _ h ↦ (hP_sp h).1) hv'
          (fun i j hij ↦ ⟨hall _, huniq (i, j) fun h ↦ hw (hdir_w ▸ hij ▸ congrArg dir (by
            rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]))⟩) (List.dropLast_subset _ hdl)
    have hz_eq : z = .inl u₁ := by
      rcases z with x | _; exacts [congrArg Sum.inl hπz, by cases hzl]
    subst hz_eq
    have hgw_contra : g w = .inl u₁ → w ∈ e₀ → False := fun hgw hw_mem ↦ by
      have hex_e₀ : ∃ w' ∈ e₀, g w' = .inl u₁ := ⟨w, hw_mem, hgw⟩
      have hd_eq : dir e₀ = hex_e₀.choose := dite_eq_left hex_e₀
      exact hw (hmod'.1 (hgw.trans hex_e₀.choose_spec.2.symm) ▸ hd_eq.symm)
    rcases hz with hgw | ⟨v', hv', hdir_w, hdl⟩
    · exact hgw_contra hgw.symm (by
        rcases hP_avoid (k33_adj_inl_inr p₀.1 p₀.2) w (hgw ▸ hu₁_supp) with rfl | rfl <;>
          simp [e₀])
    · have he_ne : s(w, v') ≠ e₀ := fun heq ↦ hw (hdir_w.symm.trans (congrArg dir heq))
      obtain ⟨hend₁, hend₂⟩ := hP_disj hv' (k33_adj_inl_inr p₀.1 p₀.2) he_ne _
        (List.dropLast_subset _ hdl) hu₁_supp
      have hne_gv : (.inl u₁ : W₁ ⊕ W₂) ≠ g v' := fun heq ↦ by
        have hnd := (hP_sp hv').2.support_nodup
        rw [← List.dropLast_append_getLast (P hv').support_ne_nil, Walk.getLast_support] at hnd
        exact (List.disjoint_of_nodup_append hnd hdl) (heq ▸ List.mem_singleton_self _)
      have hgw : g w = .inl u₁ := (hend₁.resolve_right hne_gv).symm
      exact hgw_contra hgw (by
        rcases hend₂ with h1 | h2
        · obtain rfl := hmod'.1 (hgw.trans h1); simp [e₀]
        · obtain rfl := hmod'.1 (hgw.trans h2); simp [e₀])
  · push Not at hex
    have hleft_all : ∀ w z, z ∈ ({x | x = g w ∨ ∃ (v' : Fin 3 ⊕ Fin 3)
        (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w v'),
        dir s(w, v') = w ∧ x ∈ (P h).support.dropLast} : Set _) → z.isLeft = true := by
      rintro w z (rfl | ⟨v', hv', _, hdl⟩)
      · exact hall w
      · exact k33_support_left_of_zero (fun _ _ h ↦ (hP_sp h).1) hv'
          (fun i j _ ↦ ⟨hall _, Nat.eq_zero_of_le_zero (hex (i, j))⟩)
          (List.dropLast_subset _ hdl)
    by_cases hex_u : ∃ w₀, (.inl u₁ : W₁ ⊕ W₂) ∈ ({x | x = g w₀ ∨ ∃ (v' : Fin 3 ⊕ Fin 3)
        (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₀ v'),
        dir s(w₀, v') = w₀ ∧ x ∈ (P h).support.dropLast} : Set _)
    · obtain ⟨w₀, hw₀⟩ := hex_u
      refine minor_proj_of_single_bad_branch hB π hπ u₁ hfib w₀ fun w hw z hz hπz ↦ ?_
      rcases z with x | y
      · dsimp [π] at hπz; subst hπz; exact Set.disjoint_left.mp (hB.disjoint hw) hz hw₀
      · exact Bool.noConfusion (hleft_all w _ hz)
    · refine minor_proj_of_single_bad_branch hB π hπ u₁ hfib (.inl 0) fun w _ z hz hπz ↦ ?_
      rcases z with x | y
      · dsimp [π] at hπz; subst hπz; exact hex_u ⟨w, hz⟩
      · exact Bool.noConfusion (hleft_all w _ hz)

/-- **Planarity sufficient condition (`←`) for cubic edge composition** (Remark L159): if `G` and
`H` are finite `3`-regular planar graphs with `e₁ ∈ G.edgeSet` and `e₂ ∈ H.edgeSet`, then
`edgeComp G H e₁ e₂ f` is planar. -/
theorem isTopologicallyPlanar_edgeComp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    (hpG : G.IsTopologicallyPlanar) (hpH : H.IsTopologicallyPlanar) :
    (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar := by
  classical
  have hreg := isRegularOfDegree_edgeComp hG hH he₁ he₂ f
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar, isKuratowskiPlanar_iff]
  refine ⟨not_isTopologicalMinor_k5_of_degree_le_three (fun z ↦ (hreg.degree_eq z).le), ?_⟩
  rintro ⟨g, hmod⟩
  have hcut2 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      fun p ↦ (g (.inl p.1)).isLeft != (g (.inr p.2)).isLeft).card ≤ 2 := by
    induction e₁ using Sym2.ind with | h u₁ u₂ =>
    exact (k33_cut_card_le f (edgeComp_eq_matchingJoin G H s(u₁, u₂) e₂ f ▸ hmod)).trans
      (card_sym2_set_le_two u₁ u₂)
  have swap_mod := hmod.comp (edgeCompSwapIso G H e₁ e₂ f).symm.toCopy.isTopologicalMinorModel
  have hswap_l : ∀ w, (((edgeCompSwapIso G H e₁ e₂ f).symm.toCopy ∘ g) w).isLeft =
      !(g w).isLeft := fun w ↦ by
    change (Equiv.sumComm _ _ (g w)).isLeft = !(g w).isLeft
    cases g w <;> rfl
  rcases k33_cut_structure_two (fun w ↦ (g w).isLeft) hcut2 with hallL | hallR
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpG).2
      (minor_k33_edgeComp_left he₁ e₂ f hmod hallL)
  · exact ((isTopologicallyPlanar_iff_isWagnerPlanar H).mp hpH).2
      (minor_k33_edgeComp_left he₂ e₁ f.symm swap_mod
        fun w ↦ by rw [hswap_l, hallR w]; rfl)

/-- **Erratum #1 repaired planarity equivalence (vertex composition)**: for finite `3`-regular
graphs `G` and `H` such that `G \ {u}` and `H \ {v}` are both connected, `vertexComp G H u v f`
is planar if and only if both `G` and `H` are planar. -/
theorem isTopologicallyPlanar_vertexComp_iff_of_connected_compl {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (hG_conn : (G.induce ({u} : Set V₁)ᶜ).Connected)
    (hH_conn : (H.induce ({v} : Set V₂)ᶜ).Connected) :
    (vertexComp G H u v f).IsTopologicallyPlanar ↔
      G.IsTopologicallyPlanar ∧ H.IsTopologicallyPlanar :=
  ⟨fun hp ↦ ⟨isTopologicallyPlanar_left_of_vertexComp_connected_compl u v f hp hH_conn,
      isTopologicallyPlanar_right_of_vertexComp_connected_compl u v f hp hG_conn⟩,
    fun ⟨hpG, hpH⟩ ↦ isTopologicallyPlanar_vertexComp hG hH u v f hpG hpH⟩

/-- **Erratum #1 repaired planarity equivalence (edge composition)**: for finite `3`-regular
graphs `G` and `H` with non-bridge edges `e₁ ∈ G.edgeSet` and `e₂ ∈ H.edgeSet`,
`edgeComp G H e₁ e₂ f` is planar if and only if both `G` and `H` are planar. -/
theorem isTopologicallyPlanar_edgeComp_iff_of_not_isBridge {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    (hnb₁ : ¬ G.IsBridge e₁) (hnb₂ : ¬ H.IsBridge e₂) :
    (edgeComp G H e₁ e₂ f).IsTopologicallyPlanar ↔
      G.IsTopologicallyPlanar ∧ H.IsTopologicallyPlanar :=
  ⟨fun hp ↦ ⟨isTopologicallyPlanar_left_of_edgeComp_not_isBridge he₁ he₂ f hp hnb₂,
      isTopologicallyPlanar_right_of_edgeComp_not_isBridge he₁ he₂ f hp hnb₁⟩,
    fun ⟨hpG, hpH⟩ ↦ isTopologicallyPlanar_edgeComp hG hH he₁ he₂ f hpG hpH⟩

end CubicPlanarity

end Papers.arxiv_2110_04985
