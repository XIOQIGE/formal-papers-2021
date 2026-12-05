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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2110_04985.EdgeReplaceable
public import Papers.arxiv_2110_04985.VertexReplaceable

/-!
# Bipartiteness of Cubic Vertex and Edge Compositions

Formalizes the bipartiteness equivalence from the Section 2 remark (L159) of
`CospecpaperCambridge_revised3.tex` (`arXiv:2110.04985v1`) for both vertex compositions
`vertexComp G H u v f` and edge compositions `edgeComp G H e₁ e₂ f` of finite `3`-regular
graphs (`vertexComp_isBipartite_iff`, `edgeComp_isBipartite_iff`), under standard Lean axioms.

## Main declarations

* `vertexComp_isBipartite_iff`:
  `(vertexComp G H u v f).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite`.
* `edgeComp_isBipartite_iff`: `(edgeComp G H e₁ e₂ f).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2 Remark (L159).

## Formalization Notes

None for the bipartiteness claim in Section 2, L159.
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

section CubicBipartite

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma fin2_eq_of_ne {a b z : Fin 2} (hab : a ≠ b) (hz : z ≠ b) : a = z := by
  revert a b z hab hz; decide

private lemma defect_eq_add_eq {W : Type*} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (P : W → Prop) [DecidablePred P] (hd : ∀ x : W, J.degree x + (if P x then 1 else 0) = 3)
    (c : J.Coloring (Fin 2)) :
    ∃ s₀ s₁ : ℕ,
      (((Finset.univ.filter fun x ↦ c x = 0).filter P).card : ℤ) -
          (((Finset.univ.filter fun x ↦ c x ≠ 0).filter P).card : ℤ) =
        3 * ((s₀ : ℤ) - (s₁ : ℤ)) ∧
      ((Finset.univ.filter fun x ↦ c x = 0).filter P).card +
          ((Finset.univ.filter fun x ↦ c x ≠ 0).filter P).card =
        (Finset.univ.filter P).card := by
  classical
  let S := Finset.univ.filter fun x : W ↦ c x = 0
  let T := Finset.univ.filter fun x : W ↦ c x ≠ 0
  have hbw : J.IsBipartiteWith (S : Set W) (T : Set W) :=
    ⟨Set.disjoint_left.mpr fun _ hS hT ↦ (Finset.mem_filter.mp hT).2 (Finset.mem_filter.mp hS).2,
      fun {x y} hxy ↦ by
        have hne := c.valid hxy
        by_cases hcx : c x = 0
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcy ↦ hne (hcx.trans hcy.symm)⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by_contra fun hcy ↦ hne (fin2_eq_of_ne hcx hcy)⟩⟩⟩
  have hsum := isBipartiteWith_sum_degrees_eq hbw
  have hpart : ∀ U : Finset W, (∑ x ∈ U, J.degree x) + (U.filter P).card = 3 * U.card := fun U ↦ by
    have h1 : ∑ x ∈ U, (J.degree x + if P x then 1 else 0) = ∑ _x ∈ U, 3 :=
      Finset.sum_congr rfl fun x _ ↦ hd x
    rwa [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const, smul_eq_mul,
      mul_comm] at h1
  have hS := hpart S; have hT := hpart T
  have hunion : S ∪ T = Finset.univ := Finset.ext fun _ ↦ by
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hdisj : Disjoint (S.filter P) (T.filter P) := Finset.disjoint_left.mpr fun _ hS hT ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  refine ⟨S.card, T.card, ?_, ?_⟩
  · change ((S.filter P).card : ℤ) - ((T.filter P).card : ℤ) = 3 * ((S.card : ℤ) - (T.card : ℤ))
    omega
  · change (S.filter P).card + (T.filter P).card = (Finset.univ.filter P).card
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]

private lemma bipartite_extend_compl_of_regular_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (u : V)
    (c : (G.induce ({u} : Set V)ᶜ).Coloring (Fin 2)) : G.IsBipartite := by
  classical
  let P : ↥({u} : Set V)ᶜ → Prop := fun x ↦ G.Adj u x.1
  have hdeg : ∀ x : ↥({u} : Set V)ᶜ,
      (G.induce ({u} : Set V)ᶜ).degree x + (if P x then 1 else 0) = 3 := fun x ↦ by
    have hv := degree_vertexComp_inl G G u u (.refl _) x
    have heq : (vertexComp G G u u (.refl _)).degree (.inl x) =
        ((G.induce ({u} : Set V)ᶜ).matchingJoin (G.induce ({u} : Set V)ᶜ)
          (vertexCompJoinEquiv G G u u (.refl _))).degree (.inl x) := by
      simp only [← card_neighborFinset_eq_degree]; congr 1; ext; simp [vertexComp_eq_matchingJoin]
    rw [heq, degree_matchingJoin_inl] at hv; simpa [P, hG.degree_eq x.1] using hv
  obtain ⟨s₀, s₁, hdiff, hadd⟩ := defect_eq_add_eq (G.induce ({u} : Set V)ᶜ) P hdeg c
  have htot : (Finset.univ.filter P).card = 3 := by
    rw [← hG.degree_eq u, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ (G.mem_neighborFinset u x.1).mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun y hy ↦ ⟨⟨y, (G.ne_of_adj ((G.mem_neighborFinset u y).mp hy)).symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset u y).mp hy⟩, rfl⟩
  set A := (Finset.univ.filter fun x ↦ c x = 0).filter P
  set B := (Finset.univ.filter fun x ↦ c x ≠ 0).filter P
  have hcol : ∃ k : Fin 2, ∀ x : ↥({u} : Set V)ᶜ, P x → c x ≠ k := by
    rcases (show A.card = 0 ∨ B.card = 0 by omega) with ha0 | hb0
    · refine ⟨0, fun x hx hc0 ↦ ?_⟩
      have hm : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, hx⟩
      exact absurd (Finset.card_pos.mpr ⟨x, hm⟩) (by omega)
    · refine ⟨1, fun x hx hc1 ↦ ?_⟩
      have hm : x ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc1]; decide⟩, hx⟩
      exact absurd (Finset.card_pos.mpr ⟨x, hm⟩) (by omega)
  obtain ⟨k, hk⟩ := hcol
  refine ⟨Coloring.mk (fun v ↦ if hv : v = u then k else c ⟨v, hv⟩) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x = u
  · subst hx; have hy : y ≠ x := hxy.ne.symm
    simp only [↓reduceDIte, hy]; exact fun h ↦ hk ⟨y, hy⟩ hxy h.symm
  · by_cases hy : y = u
    · subst hy; simp only [hx, ↓reduceDIte]; exact hk ⟨x, hx⟩ hxy.symm
    · simp only [hx, hy, ↓reduceDIte]; exact c.valid hxy

private lemma bipartite_extend_deleteEdge_of_regular_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (c : (G.deleteEdges {e}).Coloring (Fin 2)) :
    G.IsBipartite := by
  classical
  let P : V → Prop := fun x ↦ x ∈ (e : Set V)
  have hdeg : ∀ x : V, (G.deleteEdges {e}).degree x + (if P x then 1 else 0) = 3 := fun x ↦ by
    have hv := degree_edgeComp_inl G G he e (.refl _) x
    have heq : (edgeComp G G e e (.refl _)).degree (.inl x) =
        ((G.deleteEdges {e}).matchingJoin (G.deleteEdges {e})
          (Equiv.refl (e : Set V))).degree (.inl x) := by
      simp only [← card_neighborFinset_eq_degree]; congr 1; ext; simp [edgeComp_eq_matchingJoin]
    rw [heq, degree_matchingJoin_inl] at hv; simpa [P, hG.degree_eq x] using hv
  obtain ⟨s₀, s₁, hdiff, hadd⟩ := defect_eq_add_eq (G.deleteEdges {e}) P hdeg c
  set A := (Finset.univ.filter fun x ↦ c x = 0).filter P
  set B := (Finset.univ.filter fun x ↦ c x ≠ 0).filter P
  have hne_diag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  induction e using Sym2.ind with | h u₁ u₂ =>
  have hu12 : u₁ ≠ u₂ := Sym2.mk_isDiag_iff.not.mp hne_diag
  have htot : (Finset.univ.filter P).card = 2 := by
    rw [(show (Finset.univ : Finset V).filter P = {u₁, u₂} from Finset.ext fun _ ↦ by simp [P]),
      Finset.card_pair hu12]
  have hcu_ne : c u₁ ≠ c u₂ := fun hce ↦ by
    by_cases hc0 : c u₁ = 0
    · have h2 : 2 ≤ A.card := Finset.card_pair hu12 ▸ Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, by simp [P]⟩
        · obtain rfl := Finset.mem_singleton.mp hx2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce.symm.trans hc0⟩, by simp [P]⟩
      omega
    · have h2 : 2 ≤ B.card := Finset.card_pair hu12 ▸ Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, by simp [P]⟩
        · obtain rfl := Finset.mem_singleton.mp hx2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce ▸ hc0⟩, by simp [P]⟩
      omega
  refine ⟨Coloring.mk c fun {x y} hxy ↦ ?_⟩
  by_cases hse : s(x, y) = s(u₁, u₂)
  · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hcu_ne, hcu_ne.symm]
  · exact c.valid (deleteEdges_adj.mpr ⟨hxy, hse⟩)

private lemma align_valid_same {W : Type*} {J : SimpleGraph W} (c : J.Coloring (Fin 2))
    (w₀ : W) (k₀ k₁ : Fin 2) (hk : k₀ ≠ k₁) {x y : W} (hxy : J.Adj x y) :
    (if c x = c w₀ then k₀ else k₁) ≠ (if c y = c w₀ then k₀ else k₁) := by
  have hne := c.valid hxy
  split_ifs with h1 h2 h2
  · exact (hne (h1.trans h2.symm)).elim
  · exact hk
  · exact hk.symm
  · exact (hne (fin2_eq_of_ne h1 h2)).elim

private lemma sym2_eq_of_mem_of_ne {V : Type*} {a b x₁ x₂ : V}
    (hx₁ : x₁ ∈ (s(a, b) : Set V)) (hx₂ : x₂ ∈ (s(a, b) : Set V)) (hne : x₁ ≠ x₂) :
    s(x₁, x₂) = s(a, b) := by
  rcases (by simpa using hx₁ : x₁ = a ∨ x₁ = b) with h1 | h1 <;>
    rcases (by simpa using hx₂ : x₂ = a ∨ x₂ = b) with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact (hne (h1.trans h2.symm)).elim

/-- **Bipartiteness of cubic vertex composition** (Remark L159): for finite `3`-regular graphs
`G` and `H` (connectedness is not needed), `(vertexComp G H u v f).IsBipartite` holds if and only
if both `G` and `H` are bipartite. -/
theorem vertexComp_isBipartite_iff {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v) :
    (vertexComp G H u v f).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite := by
  classical
  refine ⟨fun ⟨c⟩ ↦ ⟨bipartite_extend_compl_of_regular_three hG u
      (Coloring.mk (fun x ↦ c (.inl x)) fun hxy ↦ c.valid hxy),
    bipartite_extend_compl_of_regular_three hH v
      (Coloring.mk (fun y ↦ c (.inr y)) fun hyz ↦ c.valid hyz)⟩, ?_⟩
  rintro ⟨⟨cG⟩, ⟨cH⟩⟩
  let gG : V₁ → Fin 2 := fun x ↦ if cG x = cG u then 0 else 1
  let gH : V₂ → Fin 2 := fun y ↦ if cH y = cH v then 1 else 0
  refine ⟨Coloring.mk (Sum.elim (fun x ↦ gG x.1) (fun y ↦ gH y.1)) fun {p q} hpq ↦ ?_⟩
  rcases p with x | y <;> rcases q with x' | y'
  · exact align_valid_same cG u 0 1 (by decide) hpq
  · rcases hpq with ⟨hx, hfx⟩; dsimp [gG, gH]
    rw [ite_eq_right (cG.valid hx.symm),
      ite_eq_right (cH.valid ((H.mem_neighborSet v y'.1).mp (hfx ▸ (f ⟨x.1, hx⟩).2)).symm)]
    decide
  · rcases hpq with ⟨hx, hfx⟩; dsimp [gG, gH]
    rw [ite_eq_right (cH.valid ((H.mem_neighborSet v y.1).mp (hfx ▸ (f ⟨x'.1, hx⟩).2)).symm),
      ite_eq_right (cG.valid hx.symm)]
    decide
  · exact align_valid_same cH v 1 0 (by decide) hpq

/-- **Bipartiteness of cubic edge composition** (Remark L159): for finite `3`-regular graphs `G`
and `H` with `e₁ ∈ G.edgeSet` and `e₂ ∈ H.edgeSet` (connectedness is not needed),
`(edgeComp G H e₁ e₂ f).IsBipartite` holds if and only if both `G` and `H` are bipartite. -/
theorem edgeComp_isBipartite_iff {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree 3) (hH : H.IsRegularOfDegree 3)
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    (edgeComp G H e₁ e₂ f).IsBipartite ↔ G.IsBipartite ∧ H.IsBipartite := by
  classical
  refine ⟨fun ⟨c⟩ ↦ ⟨bipartite_extend_deleteEdge_of_regular_three hG he₁
      (Coloring.mk (fun u ↦ c (.inl u)) fun {x y} hxy ↦
        c.valid ((edgeComp_adj_inl_inl G H e₁ e₂ f x y).mpr (deleteEdges_adj.mp hxy))),
    bipartite_extend_deleteEdge_of_regular_three hH he₂
      (Coloring.mk (fun v ↦ c (.inr v)) fun {x y} hxy ↦
        c.valid ((edgeComp_adj_inr_inr G H e₁ e₂ f x y).mpr (deleteEdges_adj.mp hxy)))⟩, ?_⟩
  rintro ⟨⟨cG⟩, ⟨cH⟩⟩
  induction e₁ using Sym2.ind with | h u₁ u₂ =>
  induction e₂ using Sym2.ind with | h a₂ b₂ =>
  have hu1 : u₁ ∈ (s(u₁, u₂) : Set V₁) := Sym2.mem_mk_left u₁ u₂
  have hu2 : u₂ ∈ (s(u₁, u₂) : Set V₁) := Sym2.mem_mk_right u₁ u₂
  have hadj1 : G.Adj u₁ u₂ := G.mem_edgeSet.mp he₁
  let v₁ := (f ⟨u₁, hu1⟩).1; let v₂ := (f ⟨u₂, hu2⟩).1
  have hv12_ne : v₁ ≠ v₂ := fun hv ↦ hadj1.ne (Subtype.mk.inj (f.injective (Subtype.ext hv)))
  have hadj2 : H.Adj v₁ v₂ :=
    H.mem_edgeSet.mp ((sym2_eq_of_mem_of_ne (f ⟨u₁, hu1⟩).2 (f ⟨u₂, hu2⟩).2 hv12_ne).symm ▸ he₂)
  let gG : V₁ → Fin 2 := fun x ↦ if cG x = cG u₁ then 0 else 1
  let gH : V₂ → Fin 2 := fun y ↦ if cH y = cH v₁ then 1 else 0
  refine ⟨Coloring.mk (Sum.elim gG gH) fun {p q} hpq ↦ ?_⟩
  rcases p with x | y <;> rcases q with x' | y'
  · exact align_valid_same cG u₁ 0 1 (by decide) hpq.1
  · rcases hpq with ⟨hx, rfl⟩
    rcases (by simpa using hx : x = u₁ ∨ x = u₂) with hxu | hxu
    · subst x; dsimp [gG, gH, v₁]; simp
    · subst x; change (if cG u₂ = cG u₁ then (0 : Fin 2) else 1) ≠ if cH v₂ = cH v₁ then 1 else 0
      rw [ite_eq_right (cG.valid hadj1.symm), ite_eq_right (cH.valid hadj2.symm)]; decide
  · rcases hpq with ⟨hx, rfl⟩
    rcases (by simpa using hx : x' = u₁ ∨ x' = u₂) with hxu | hxu
    · subst x'; dsimp [gG, gH, v₁]; simp
    · subst x'; change (if cH v₂ = cH v₁ then (1 : Fin 2) else 0) ≠ if cG u₂ = cG u₁ then 0 else 1
      rw [ite_eq_right (cH.valid hadj2.symm), ite_eq_right (cG.valid hadj1.symm)]; decide
  · exact align_valid_same cH v₁ 1 0 (by decide) hpq.1

end CubicBipartite

end Papers.arxiv_2110_04985
