module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A heuristic for listing
   almost-clique minimal separators of a graph", arXiv:2108.07551,
   https://arxiv.org/abs/2108.07551. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07551.SafeSeparators

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Algorithms 1 and 2 Correctness and Non-Degenerate Witnesses

This module formalizes the correctness of Algorithms 1 and 2, the minimal-triangulation heuristic
`A(H, G)`, and unconditional non-degenerate intended-domain witnesses for Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`).

## Main definitions

* `IsAlmostCliqueFillSequence`: valid finite preprocessing traces of Algorithm 1 (`alg:tw-acs`,
  `main.tex:251-269`) iteratively filling pairwise non-crossing families of almost-clique minimal
  separators.
* `greedyNonCrossing`: greedy selection of pairwise non-crossing almost-clique minimal separators
  from a candidate list (modelling the scan in Algorithm 2, `main.tex:288-299`).

## Main results

* `isComponentOf_fillClique_of_not_crosses`, `fillClique_preserves_noncrossing`: filling a
  non-crossing separator preserves components, full components, minimal-separator status,
  almost-clique minimal-separator status, and pairwise non-crossing.
* `treewidth_fillCliques_noncrossing_almostCliqueMinSeps`,
  `treewidth_fillCliques_triangAlmostCliqueMinSeps`, `algorithm1_correctness`: soundness of
  Algorithm 1 (`alg:tw-acs`, `main.tex:251-269, 681-684`) and the minimal-triangulation heuristic
  `A(H, G)` (`main.tex:335-338`).
* `isAlmostCliqueMinimalSeparator_iff_exists_cliqueMinimalSeparator_delete`,
  `greedyNonCrossing_maximal`: completeness of Algorithm 2 (`alg:list-acs`, `main.tex:273-301`).
* `witness_cycleGraph_four_almostClique_and_heuristic`,
  `witness_diamondGraph_cliqueSeparatorDecomp`: unconditional non-degenerate intended-domain
  witnesses on `C_4` and `diamondGraph`.
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

/-! ### Algorithms 1 and 2 Correctness -/

section Algorithms

variable {V : Type*}

/-- If `S₂` does not cross `S₁` in `G`, then filling `S₁` into a clique preserves all connected
components of `G \ S₂`. -/
theorem isComponentOf_fillClique_of_not_crosses {G : SimpleGraph V} {S₁ S₂ C : Set V}
    (hnc : ¬ Crosses G S₂ S₁) :
    IsComponentOf (fillClique G S₁) S₂ᶜ C ↔ IsComponentOf G S₂ᶜ C := by
  have hsame_comp : ∀ u ∈ S₁, ∀ v ∈ S₁, ∀ (hu₂ : u ∉ S₂) (hv₂ : v ∉ S₂),
      (G.induce S₂ᶜ).Reachable ⟨u, hu₂⟩ ⟨v, hv₂⟩ := by
    intro u hu v hv hu₂ hv₂
    by_contra hnreach
    apply hnc
    rw [crosses_iff]
    refine ⟨u, hu, v, hv, ?_⟩
    rw [isVertexSep_iff_not_reachable_induce_compl]
    exact ⟨hu₂, hv₂, hnreach⟩
  have hno_cross_edge : ∀ D : Set V, IsComponentOf G S₂ᶜ D →
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ S₂ᶜ \ D → ¬ (fillClique G S₁).Adj x y := by
    intro D hD x hx y hy hadj
    rw [fillClique_adj_iff] at hadj
    rcases hadj with hG | ⟨_, hx₁, hy₁⟩
    · exact hD.not_adj hx hy hG
    · have hreach := hsame_comp x hx₁ y hy₁ (hD.subset hx) hy.1
      have hyD : y ∈ D := by
        rw [hD.eq_componentOf hx, mem_componentOf_iff (hD.subset hx)]
        exact ⟨hy.1, hreach⟩
      exact hy.2 hyD
  constructor
  · intro hC
    obtain ⟨x₀, hx₀C⟩ := hC.nonempty
    let D := componentOf G S₂ᶜ x₀ (hC.subset hx₀C)
    have hD := isComponentOf_componentOf G S₂ᶜ (hC.subset hx₀C)
    have hD_in_fill : IsComponentOf (fillClique G S₁) S₂ᶜ D := by
      rw [isComponentOf_iff]
      refine ⟨hD.subset, ?_, hno_cross_edge D hD⟩
      have : Nonempty D := hD.connected.nonempty
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := hD.connected.preconnected a b
      let f : G.induce D →g (fillClique G S₁).induce D := ⟨id, fun h ↦ le_fillClique G S₁ h⟩
      exact ⟨p.map f⟩
    have heq : C = D :=
      (hC.eq_or_disjoint hD_in_fill).resolve_right
        (Set.not_disjoint_iff.mpr ⟨x₀, hx₀C, self_mem_componentOf G S₂ᶜ (hC.subset hx₀C)⟩)
    exact heq ▸ hD
  · intro hC
    rw [isComponentOf_iff]
    refine ⟨hC.subset, ?_, hno_cross_edge C hC⟩
    have : Nonempty C := hC.connected.nonempty
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hC.connected.preconnected a b
    let f : G.induce C →g (fillClique G S₁).induce C := ⟨id, fun h ↦ le_fillClique G S₁ h⟩
    exact ⟨p.map f⟩

/-- If `S₂` does not cross `S₁` in `G`, then filling `S₁` preserves full components of `S₂`,
minimal-separator status of `S₂`, almost-clique minimal-separator status of `S₂`, and
non-crossing with any third set `S₃`. -/
theorem fillClique_preserves_noncrossing {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hnc : ¬ Crosses G S₂ S₁) :
    (∀ C : Set V, IsFullComponent G S₂ C → IsFullComponent (fillClique G S₁) S₂ C) ∧
    (IsMinimalSeparator G S₂ → IsMinimalSeparator (fillClique G S₁) S₂) ∧
    (IsAlmostCliqueMinimalSeparator G S₂ →
      IsAlmostCliqueMinimalSeparator (fillClique G S₁) S₂) ∧
    (∀ S₃ : Set V, ¬ Crosses G S₂ S₃ → ¬ Crosses (fillClique G S₁) S₂ S₃) := by
  have hfull : ∀ C : Set V, IsFullComponent G S₂ C → IsFullComponent (fillClique G S₁) S₂ C := by
    intro C hC
    have hcomp : IsComponentOf (fillClique G S₁) S₂ᶜ C :=
      (isComponentOf_fillClique_of_not_crosses hnc).mpr hC.isComponentOf
    refine isFullComponent_iff.mpr ⟨hcomp, ?_⟩
    apply Set.Subset.antisymm hcomp.externalNeighborhood_subset
    intro s hs
    have hsG : s ∈ externalNeighborhood G C := hC.externalNeighborhood_eq.symm ▸ hs
    rw [mem_externalNeighborhood_iff] at hsG ⊢
    exact ⟨hsG.1, hsG.2.choose, hsG.2.choose_spec.1, le_fillClique G S₁ hsG.2.choose_spec.2⟩
  have hmin : IsMinimalSeparator G S₂ → IsMinimalSeparator (fillClique G S₁) S₂ := by
    intro hS₂
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hS₂
    rw [isMinimalSeparator_iff_exists_two_fullComponents]
    exact ⟨C₁, C₂, hfull C₁ hC₁, hfull C₂ hC₂, hne⟩
  have hac : IsAlmostCliqueMinimalSeparator G S₂ →
      IsAlmostCliqueMinimalSeparator (fillClique G S₁) S₂ := by
    intro hS₂
    obtain ⟨hac_S₂, hm⟩ := isAlmostCliqueMinimalSeparator_iff.mp hS₂
    obtain ⟨q, hq, hcl⟩ := isAlmostClique_iff.mp hac_S₂
    exact isAlmostCliqueMinimalSeparator_iff.mpr
      ⟨isAlmostClique_iff.mpr ⟨q, hq, hcl.mono (le_fillClique G S₁)⟩, hmin hm⟩
  have hnc3 : ∀ S₃ : Set V, ¬ Crosses G S₂ S₃ → ¬ Crosses (fillClique G S₁) S₂ S₃ := by
    intro S₃ hnc3 hcross
    apply hnc3
    rw [crosses_iff] at hcross ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hcross
    refine ⟨a, ha, b, hb, ?_⟩
    rw [isVertexSep_iff] at hab ⊢
    refine ⟨hab.1, hab.2.1, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwS₂⟩ := hab.2.2 (p.map (Hom.ofLE (le_fillClique G S₁)))
    have hsupp : ∀ {x y : V} (q : G.Walk x y),
        (q.map (Hom.ofLE (le_fillClique G S₁))).support = q.support := by
      intro x y q
      induction q with
      | nil => rfl
      | cons _ r ih => simp [Walk.map_cons, ih]
    rw [hsupp] at hw
    exact ⟨w, hw, hwS₂⟩
  exact ⟨hfull, hmin, hac, hnc3⟩

/-- **Core Algorithm 1 round invariant (`main.tex:261-263, 681-684`)**:
Filling any family `ℱ` of pairwise non-crossing almost-clique minimal separators of a finite
graph `G` preserves treewidth: `tw(G ∪ ⋃_{S ∈ ℱ} K(S)) = tw(G)`. -/
theorem treewidth_fillCliques_noncrossing_almostCliqueMinSeps [Finite V] {G : SimpleGraph V}
    {ℱ : Set (Set V)}
    (hac : ∀ S ∈ ℱ, IsAlmostCliqueMinimalSeparator G S)
    (hnc : IsPairwiseNonCrossing G ℱ) :
    (fillCliques G ℱ).treewidth = G.treewidth := by
  classical
  let ℱfin : Finset (Set V) := (Set.toFinite ℱ).toFinset
  have hEq : (ℱfin : Set (Set V)) = ℱ := Set.Finite.coe_toFinset _
  rw [← hEq]
  have haux : ∀ (s : Finset (Set V)) (H : SimpleGraph V),
      (∀ S ∈ s, IsAlmostCliqueMinimalSeparator H S) →
      IsPairwiseNonCrossing H (s : Set (Set V)) →
      (fillCliques H (s : Set (Set V))).treewidth = H.treewidth := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro H _ _
      simp
    | @insert S s hSnot ih =>
      intro H hs_ac hs_nc
      have hS_ac : IsAlmostCliqueMinimalSeparator H S := hs_ac S (Finset.mem_insert_self S s)
      have hH'_tw : (fillClique H S).treewidth = H.treewidth :=
        ((isSafeSeparator_iff.mp (cor_almost_clique_sep_safe hS_ac)).2).symm
      have hcomm : fillCliques H (insert S (s : Set (Set V))) =
          fillCliques (fillClique H S) (s : Set (Set V)) := by
        ext u v
        simp only [fillCliques_adj_iff, fillClique_adj_iff, Set.mem_insert_iff]
        constructor
        · rintro (hH | ⟨hne, U, rfl | hU, hu, hv⟩)
          · exact Or.inl (Or.inl hH)
          · exact Or.inl (Or.inr ⟨hne, hu, hv⟩)
          · exact Or.inr ⟨hne, U, hU, hu, hv⟩
        · rintro ((hH | ⟨hne, hu, hv⟩) | ⟨hne, U, hU, hu, hv⟩)
          · exact Or.inl hH
          · exact Or.inr ⟨hne, S, Or.inl rfl, hu, hv⟩
          · exact Or.inr ⟨hne, U, Or.inr hU, hu, hv⟩
      rw [Finset.coe_insert, hcomm]
      have hs_ac' : ∀ U ∈ s, IsAlmostCliqueMinimalSeparator (fillClique H S) U := by
        intro U hU
        have hncUS : ¬ Crosses H U S :=
          (isPairwiseNonCrossing_iff.mp hs_nc) U (Finset.mem_insert_of_mem hU) S
            (Finset.mem_insert_self S s)
        exact (fillClique_preserves_noncrossing hncUS).2.2.1
          (hs_ac U (Finset.mem_insert_of_mem hU))
      have hs_nc' : IsPairwiseNonCrossing (fillClique H S) (s : Set (Set V)) := by
        rw [isPairwiseNonCrossing_iff]
        intro U hU W hW
        have hncUS : ¬ Crosses H U S :=
          (isPairwiseNonCrossing_iff.mp hs_nc) U (Finset.mem_insert_of_mem hU) S
            (Finset.mem_insert_self S s)
        have hncUW : ¬ Crosses H U W :=
          (isPairwiseNonCrossing_iff.mp hs_nc) U (Finset.mem_insert_of_mem hU) W
            (Finset.mem_insert_of_mem hW)
        exact (fillClique_preserves_noncrossing hncUS).2.2.2 W hncUW
      rw [ih (fillClique H S) hs_ac' hs_nc', hH'_tw]
  exact haux ℱfin G (fun S hS ↦ hac S (hEq ▸ Finset.mem_coe.mpr hS)) (hEq.symm ▸ hnc)

/-- **Heuristic round soundness (`main.tex:335-338`)**:
For any minimal triangulation `H` of a finite graph `G`, filling the heuristic family
`A(H, G)` into cliques preserves treewidth: `tw(G ∪ ⋃_{S ∈ A(H, G)} K(S)) = tw(G)`. -/
theorem treewidth_fillCliques_triangAlmostCliqueMinSeps [Finite V] {G H : SimpleGraph V}
    (hmin : IsMinimalTriangulation G H) :
    (fillCliques G (triangAlmostCliqueMinSeps G H)).treewidth = G.treewidth :=
  have h := triangAlmostCliqueMinSeps_noncrossing hmin
  treewidth_fillCliques_noncrossing_almostCliqueMinSeps h.1 h.2

/-- A valid finite preprocessing trace of Algorithm 1 (`alg:tw-acs`, `main.tex:251-269`):
iteratively filling pairwise non-crossing families of almost-clique minimal separators. -/
inductive IsAlmostCliqueFillSequence : SimpleGraph V → SimpleGraph V → Prop
  | refl (G : SimpleGraph V) : IsAlmostCliqueFillSequence G G
  | step {G G₁ : SimpleGraph V} (ℱ : Set (Set V))
      (hac : ∀ S ∈ ℱ, IsAlmostCliqueMinimalSeparator G S)
      (hnc : IsPairwiseNonCrossing G ℱ)
      (hrest : IsAlmostCliqueFillSequence (fillCliques G ℱ) G₁) :
      IsAlmostCliqueFillSequence G G₁

/-- Every preprocessing trace of Algorithm 1 preserves treewidth. -/
theorem IsAlmostCliqueFillSequence.treewidth_eq [Finite V] {G G₁ : SimpleGraph V}
    (h : IsAlmostCliqueFillSequence G G₁) : G₁.treewidth = G.treewidth := by
  induction h with
  | refl _ => rfl
  | step ℱ hac hnc _ ih =>
    rw [ih, treewidth_fillCliques_noncrossing_almostCliqueMinSeps hac hnc]

/-- **Correctness of Algorithm 1 (`alg:tw-acs`, `main.tex:251-269, 681-684`)**:
After any sequence of rounds filling pairwise non-crossing almost-clique minimal separators
(in particular using `A(H, G)` from minimal triangulations) to obtain `G'`, and constructing
any finite clique-separator decomposition `(T, X)` of `G'`, `tw(G)` equals the maximum of
`tw(G'[X i])` over all atoms `G'[X i]` of `(T, X)`. -/
theorem algorithm1_correctness [Finite V] {I : Type*} [Finite I]
    {G G' : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hseq : IsAlmostCliqueFillSequence G G')
    (hCSD : IsCliqueSeparatorDecomp G' T X) :
    G.treewidth = ⨆ i : I, (G'.induce (X i)).treewidth := by
  rw [← hseq.treewidth_eq, prop_clique_dec hCSD]

/-- **Algorithm 2 characterization (`alg:list-acs`, `main.tex:273-301`)**:
`R ⊆ V` is an almost-clique minimal separator of `G` if and only if there exist `v : V` and a
clique minimal separator `S` of `G \ {v}` such that `R = insert v (Subtype.val '' S)` is a
minimal separator of `G`. -/
theorem isAlmostCliqueMinimalSeparator_iff_exists_cliqueMinimalSeparator_delete
    {G : SimpleGraph V} {R : Set V} :
    IsAlmostCliqueMinimalSeparator G R ↔
      ∃ (v : V) (S : Set ({v}ᶜ : Set V)),
        IsCliqueMinimalSeparator (G.induce ({v}ᶜ : Set V)) S ∧
        R = insert v (Subtype.val '' S) ∧
        IsMinimalSeparator G R := by
  constructor
  · intro hR
    obtain ⟨hac_R, hRmin⟩ := isAlmostCliqueMinimalSeparator_iff.mp hR
    obtain ⟨v, hvR, hvcl⟩ := isAlmostClique_iff.mp hac_R
    let S : Set ({v}ᶜ : Set V) := {x | x.1 ∈ R}
    have hReq : R = insert v (Subtype.val '' S) := by
      ext u
      simp only [Set.mem_insert_iff, Set.mem_image, S, Set.mem_ofPred_eq]
      constructor
      · intro huR
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨⟨u, huv⟩, huR, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact hvR
        · exact hx
    have hScl : (G.induce ({v}ᶜ : Set V)).IsClique S :=
      fun x hx y hy hne ↦ hvcl ⟨hx, x.2⟩ ⟨hy, y.2⟩ (fun h ↦ hne (Subtype.ext h))
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hRmin
    have hlift_full : ∀ C : Set V, IsFullComponent G R C →
        IsFullComponent (G.induce ({v}ᶜ : Set V)) S (Subtype.val ⁻¹' C) := by
      intro C hC
      have hC_sub_vc : C ⊆ ({v}ᶜ : Set V) := fun x hx hxv ↦ hC.isComponentOf.subset hx (hxv ▸ hvR)
      have hcomp : IsComponentOf (G.induce ({v}ᶜ : Set V)) Sᶜ (Subtype.val ⁻¹' C) := by
        rw [isComponentOf_iff]
        refine ⟨fun x hx hxS ↦ hC.isComponentOf.subset hx hxS, ?_, fun x hx y hy hadj ↦
          hC.isComponentOf.not_adj hx ⟨hy.1, hy.2⟩ hadj⟩
        obtain ⟨x₀, hx₀⟩ := hC.isComponentOf.nonempty
        have : Nonempty (Subtype.val ⁻¹' C : Set ({v}ᶜ : Set V)) :=
          ⟨⟨⟨x₀, hC_sub_vc hx₀⟩, hx₀⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨p⟩ := hC.isComponentOf.connected.preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
        let f : G.induce C →g (G.induce ({v}ᶜ : Set V)).induce (Subtype.val ⁻¹' C) :=
          ⟨fun z ↦ ⟨⟨z.1, hC_sub_vc z.2⟩, z.2⟩, fun h ↦ h⟩
        exact ⟨(p.map f).copy (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl))⟩
      refine isFullComponent_iff.mpr ⟨hcomp, ?_⟩
      apply Set.Subset.antisymm hcomp.externalNeighborhood_subset
      intro s hsS
      have hsN : s.1 ∈ externalNeighborhood G C := hC.externalNeighborhood_eq.symm ▸ hsS
      obtain ⟨hsC, u, huC, hus⟩ := mem_externalNeighborhood_iff.mp hsN
      exact mem_externalNeighborhood_iff.mpr ⟨hsC, ⟨u, hC_sub_vc huC⟩, huC, hus⟩
    have hne' : (Subtype.val ⁻¹' C₁ : Set ({v}ᶜ : Set V)) ≠ Subtype.val ⁻¹' C₂ := by
      intro heq
      have hdisj := (hC₁.isComponentOf.eq_or_disjoint hC₂.isComponentOf).resolve_left hne
      obtain ⟨x, hx₁⟩ := hC₁.isComponentOf.nonempty
      have hxv : x ≠ v := fun h ↦ hC₁.isComponentOf.subset hx₁ (h ▸ hvR)
      have hx₂ : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ (Subtype.val ⁻¹' C₂ : Set ({v}ᶜ : Set V)) :=
        heq ▸ hx₁
      exact Set.disjoint_left.mp hdisj hx₁ hx₂
    have hSmin : IsMinimalSeparator (G.induce ({v}ᶜ : Set V)) S :=
      isMinimalSeparator_iff_exists_two_fullComponents.mpr
        ⟨_, _, hlift_full C₁ hC₁, hlift_full C₂ hC₂, hne'⟩
    exact ⟨v, S, isCliqueMinimalSeparator_iff.mpr ⟨hSmin, hScl⟩, hReq, hRmin⟩
  · rintro ⟨v, S, hS, rfl, hRmin⟩
    have hScl : (G.induce ({v}ᶜ : Set V)).IsClique S := (isCliqueMinimalSeparator_iff.mp hS).2
    refine isAlmostCliqueMinimalSeparator_iff.mpr
      ⟨isAlmostClique_iff.mpr ⟨v, Set.mem_insert _ _, ?_⟩, hRmin⟩
    intro x hx y hy hxy
    have hxS : x ∈ Subtype.val '' S := hx.1.resolve_left hx.2
    have hyS : y ∈ Subtype.val '' S := hy.1.resolve_left hy.2
    obtain ⟨x', hx', rfl⟩ := hxS
    obtain ⟨y', hy', rfl⟩ := hyS
    exact hScl hx' hy' (fun h ↦ hxy (congrArg Subtype.val h))

/-- Single greedy step inserting `S` into `acc` iff `S` is an almost-clique minimal separator
that does not cross any member of `acc`. -/
private noncomputable def greedyNonCrossingStep (G : SimpleGraph V) (acc : Set (Set V))
    (S : Set V) : Set (Set V) :=
  @ite _ (IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R)
    (Classical.propDecidable _) (insert S acc) acc

private theorem greedyNonCrossingStep_of_pos {G : SimpleGraph V} {acc : Set (Set V)} {S : Set V}
    (h : IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R) :
    greedyNonCrossingStep G acc S = insert S acc := by
  unfold greedyNonCrossingStep
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ False.elim (hn h)

private theorem greedyNonCrossingStep_of_neg {G : SimpleGraph V} {acc : Set (Set V)} {S : Set V}
    (h : ¬ (IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R)) :
    greedyNonCrossingStep G acc S = acc := by
  unfold greedyNonCrossingStep
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp ↦ False.elim (h hp)

/-- Greedy selection of pairwise non-crossing minimal separators from a candidate list
(modelling the scan in Algorithm 2, `main.tex:288-299`). -/
noncomputable def greedyNonCrossing (G : SimpleGraph V) (L : List (Set V)) : Set (Set V) :=
  L.foldl (greedyNonCrossingStep G) ∅

/-- Helper invariant for `greedyNonCrossing`: starting from any pairwise non-crossing set `acc`
of almost-clique minimal separators, folding over `L` yields a superset of `acc` that remains
pairwise non-crossing and cannot be extended by any member of `L`. -/
private theorem greedyNonCrossing_foldl_spec (G : SimpleGraph V) (L : List (Set V)) :
    ∀ acc : Set (Set V),
      (∀ S ∈ acc, IsAlmostCliqueMinimalSeparator G S) →
      IsPairwiseNonCrossing G acc →
      let res := L.foldl (greedyNonCrossingStep G) acc
      acc ⊆ res ∧
      (∀ S ∈ res, IsAlmostCliqueMinimalSeparator G S) ∧
      IsPairwiseNonCrossing G res ∧
      (∀ S ∈ L, IsAlmostCliqueMinimalSeparator G S → (∀ R ∈ res, ¬ Crosses G S R) → S ∈ res) := by
  induction L with
  | nil =>
    intro acc hac hnc
    exact ⟨Set.Subset.refl _, hac, hnc, fun _ hmem ↦ by simp at hmem⟩
  | cons S L ih =>
    intro acc hac hnc
    let acc' : Set (Set V) := greedyNonCrossingStep G acc S
    have hsub1 : acc ⊆ acc' := by
      by_cases h : IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R
      · rw [show acc' = insert S acc from greedyNonCrossingStep_of_pos h]
        exact Set.subset_insert _ _
      · rw [show acc' = acc from greedyNonCrossingStep_of_neg h]
    have hac' : ∀ U ∈ acc', IsAlmostCliqueMinimalSeparator G U := by
      intro U hU
      by_cases h : IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R
      · rw [show acc' = insert S acc from greedyNonCrossingStep_of_pos h, Set.mem_insert_iff] at hU
        rcases hU with rfl | hU
        · exact h.1
        · exact hac U hU
      · rw [show acc' = acc from greedyNonCrossingStep_of_neg h] at hU
        exact hac U hU
    have hnc' : IsPairwiseNonCrossing G acc' := by
      by_cases h : IsAlmostCliqueMinimalSeparator G S ∧ ∀ R ∈ acc, ¬ Crosses G S R
      · rw [show acc' = insert S acc from greedyNonCrossingStep_of_pos h,
          isPairwiseNonCrossing_iff]
        intro A hA B hB
        simp only [Set.mem_insert_iff] at hA hB
        rcases hA with rfl | hA <;> rcases hB with rfl | hB
        · intro hcross
          rw [crosses_iff] at hcross
          obtain ⟨a, ha, _, _, hab⟩ := hcross
          exact hab.1 ha
        · exact h.2 B hB
        · intro hcross
          have hsymm := (crosses_comm_of_isMinimalSeparator
            (isAlmostCliqueMinimalSeparator_iff.mp (hac A hA)).2
            (isAlmostCliqueMinimalSeparator_iff.mp h.1).2).mp hcross
          exact h.2 A hA hsymm
        · exact (isPairwiseNonCrossing_iff.mp hnc) A hA B hB
      · rw [show acc' = acc from greedyNonCrossingStep_of_neg h]
        exact hnc
    obtain ⟨hsub2, hres_ac, hres_nc, hres_max⟩ := ih acc' hac' hnc'
    refine ⟨hsub1.trans hsub2, hres_ac, hres_nc, fun U hU hUac hU_nc ↦ ?_⟩
    simp only [List.mem_cons] at hU
    rcases hU with rfl | hUL
    · have hcond : IsAlmostCliqueMinimalSeparator G U ∧ ∀ R ∈ acc, ¬ Crosses G U R :=
        ⟨hUac, fun R hR ↦ hU_nc R (hsub2 (hsub1 hR))⟩
      have hmem_acc' : U ∈ acc' := by
        rw [show acc' = insert U acc from greedyNonCrossingStep_of_pos hcond]
        exact Set.mem_insert U acc
      exact hsub2 hmem_acc'
    · exact hres_max U hUL hUac hU_nc

/-- **Correctness of Algorithm 2 (`alg:list-acs`, `main.tex:278-301`)**:
If `L` enumerates all almost-clique minimal separators of `G` (for instance via
`isAlmostCliqueMinimalSeparator_iff_exists_cliqueMinimalSeparator_delete`), then
`greedyNonCrossing G L` is an inclusion-maximal set of pairwise non-crossing almost-clique
minimal separators of `G`. -/
theorem greedyNonCrossing_maximal {G : SimpleGraph V} {L : List (Set V)}
    (hcover : ∀ S : Set V, IsAlmostCliqueMinimalSeparator G S → S ∈ L) :
    Maximal (fun ℱ : Set (Set V) ↦
      (∀ S ∈ ℱ, IsAlmostCliqueMinimalSeparator G S) ∧ IsPairwiseNonCrossing G ℱ)
      (greedyNonCrossing G L) := by
  have hspec := greedyNonCrossing_foldl_spec G L ∅ (fun _ h ↦ False.elim h)
    (isPairwiseNonCrossing_iff.mpr fun _ h ↦ False.elim h)
  refine ⟨⟨hspec.2.1, hspec.2.2.1⟩, fun ℱ hℱ hsub S hSℱ ↦ ?_⟩
  exact hspec.2.2.2 S (hcover S (hℱ.1 S hSℱ)) (hℱ.1 S hSℱ)
    (fun R hR ↦ (isPairwiseNonCrossing_iff.mp hℱ.2) S hSℱ R (hsub hR))

end Algorithms

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness on `cycleGraph 4` (`C_4`):
`S = {1, 3}` is a **non-clique** almost-clique minimal separator of `C_4`, `{0, 2}` and `{1, 3}`
are crossing minimal separators, `H = fillClique (cycleGraph 4) {1, 3}` is a minimal triangulation
of `C_4` (isomorphic to `diamondGraph`), `S ∈ A(H, C_4)`, and `tw(C_4) = 2 = tw(H)`. -/
theorem witness_cycleGraph_four_almostClique_and_heuristic :
    let G := cycleGraph 4
    let S : Set (Fin 4) := {1, 3}
    let R : Set (Fin 4) := {0, 2}
    let H := fillClique G S
    ¬ G.IsClique S ∧
    IsAlmostCliqueMinimalSeparator G S ∧
    IsMinimalSeparator G R ∧
    Crosses G S R ∧
    IsMinorSafeSeparator G S ∧
    IsSafeSeparator G S ∧
    IsMinimalTriangulation G H ∧
    S ∈ triangAlmostCliqueMinSeps G H ∧
    G.treewidth = 2 ∧
    H.treewidth = 2 := by
  intro G S R H
  have hminS_pair := isMinVertexSep_cycleGraph_four
  have hminS : IsMinimalSeparator G S := isMinimalSeparator_iff.mpr ⟨0, 2, hminS_pair.1⟩
  have hnclS : ¬ G.IsClique S := hminS_pair.2
  have hacS : IsAlmostCliqueMinimalSeparator G S := by
    refine isAlmostCliqueMinimalSeparator_iff.mpr
      ⟨isAlmostClique_iff.mpr ⟨1, by simp [S], ?_⟩, hminS⟩
    intro x hx y hy hne
    have hx3 : x = 3 := by
      simp only [S, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact hx.1.resolve_left hx.2
    have hy3 : y = 3 := by
      simp only [S, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      exact hy.1.resolve_left hy.2
    exact False.elim (hne (hx3.trans hy3.symm))
  have hcross : Crosses G S R :=
    crosses_iff.mpr ⟨0, by simp [R], 2, by simp [R], hminS_pair.1.1⟩
  have hminR : IsMinimalSeparator G R := by
    rw [isMinimalSeparator_iff_exists_two_fullComponents]
    have hcomp1 : IsComponentOf G Rᶜ ({1} : Set (Fin 4)) := by
      rw [isComponentOf_iff]
      refine ⟨fun x hx ↦ by simp [R, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
      · have : Nonempty ({(1 : Fin 4)} : Set (Fin 4)) := ⟨⟨1, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
      · intro x hx y hy hadj
        rw [Set.mem_singleton_iff] at hx; subst hx
        fin_cases y <;> simp [G, R, cycleGraph_adj] at hy hadj
    have hcomp3 : IsComponentOf G Rᶜ ({3} : Set (Fin 4)) := by
      rw [isComponentOf_iff]
      refine ⟨fun x hx ↦ by simp [R, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
      · have : Nonempty ({(3 : Fin 4)} : Set (Fin 4)) := ⟨⟨3, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
      · intro x hx y hy hadj
        rw [Set.mem_singleton_iff] at hx; subst hx
        fin_cases y <;> simp [G, R, cycleGraph_adj] at hy hadj
    have hN1 : externalNeighborhood G ({1} : Set (Fin 4)) = R := by
      ext v
      rw [mem_externalNeighborhood_iff]
      simp only [G, R, cycleGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left]
      fin_cases v <;> decide
    have hN3 : externalNeighborhood G ({3} : Set (Fin 4)) = R := by
      ext v
      rw [mem_externalNeighborhood_iff]
      simp only [G, R, cycleGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left]
      fin_cases v <;> decide
    exact ⟨{1}, {3}, isFullComponent_iff.mpr ⟨hcomp1, hN1⟩,
      isFullComponent_iff.mpr ⟨hcomp3, hN3⟩, by
        intro h
        have : (1 : Fin 4) ∈ ({3} : Set (Fin 4)) := h ▸ rfl
        exact absurd this (by decide)⟩
  -- `H = fillClique C_4 {1, 3}` is isomorphic to `diamondGraph` via `Equiv.swap 2 3`.
  have hH_iso : H ≃g diamondGraph :=
    { toEquiv := Equiv.swap (2 : Fin 4) 3
      map_rel_iff' := by
        intro u v
        simp only [H, G, S, fillClique_adj_iff, cycleGraph_adj, diamondGraph_adj,
          Equiv.swap_apply_def, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases u <;> fin_cases v <;> decide }
  have hH_chordal : H.IsChordal := hH_iso.isChordal_iff.mpr isChordal_diamondGraph
  have hmin_triang : IsMinimalTriangulation G H := by
    rw [isMinimalTriangulation_iff]
    refine ⟨isTriangulation_iff.mpr ⟨le_fillClique G S, hH_chordal⟩, ?_⟩
    intro H' hT' hle
    rw [isTriangulation_iff] at hT'
    by_cases h13 : H'.Adj 1 3
    · apply le_antisymm hle
      intro u v huv
      rw [fillClique_adj_iff] at huv
      rcases huv with hG | ⟨hne, hu, hv⟩
      · exact hT'.1 hG
      · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (hne rfl)
        · exact h13
        · exact h13.symm
        · exact False.elim (hne rfl)
    · exfalso
      have hH'_eq : H' = G := by
        apply le_antisymm _ hT'.1
        intro u v huv
        have hdiam := hle huv
        rw [fillClique_adj_iff] at hdiam
        rcases hdiam with hG | ⟨hne, hu, hv⟩
        · exact hG
        · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact False.elim (hne rfl)
          · exact False.elim (h13 huv)
          · exact False.elim (h13 huv.symm)
          · exact False.elim (hne rfl)
      have hG_ch : G.IsChordal := hH'_eq ▸ hT'.2
      exact not_isChordal_cycleGraph_four hG_ch
  have hS_in_H : IsMinimalSeparator H S := by
    rw [isMinimalSeparator_iff_exists_two_fullComponents]
    have hcomp0 : IsComponentOf H Sᶜ ({0} : Set (Fin 4)) := by
      rw [isComponentOf_iff]
      refine ⟨fun x hx ↦ by simp [S, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
      · have : Nonempty ({(0 : Fin 4)} : Set (Fin 4)) := ⟨⟨0, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
      · intro x hx y hy hadj
        rw [Set.mem_singleton_iff] at hx; subst hx
        rw [fillClique_adj_iff] at hadj
        revert hy hadj
        simp only [G, S, cycleGraph_adj, Set.mem_sdiff, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases y <;> decide
    have hcomp2 : IsComponentOf H Sᶜ ({2} : Set (Fin 4)) := by
      rw [isComponentOf_iff]
      refine ⟨fun x hx ↦ by simp [S, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
      · have : Nonempty ({(2 : Fin 4)} : Set (Fin 4)) := ⟨⟨2, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
      · intro x hx y hy hadj
        rw [Set.mem_singleton_iff] at hx; subst hx
        rw [fillClique_adj_iff] at hadj
        revert hy hadj
        simp only [G, S, cycleGraph_adj, Set.mem_sdiff, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases y <;> decide
    have hN0 : externalNeighborhood H ({0} : Set (Fin 4)) = S := by
      ext v
      rw [mem_externalNeighborhood_iff]
      simp only [H, G, S, fillClique_adj_iff, cycleGraph_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_left]
      fin_cases v <;> decide
    have hN2 : externalNeighborhood H ({2} : Set (Fin 4)) = S := by
      ext v
      rw [mem_externalNeighborhood_iff]
      simp only [H, G, S, fillClique_adj_iff, cycleGraph_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_eq_left]
      fin_cases v <;> decide
    exact ⟨{0}, {2}, isFullComponent_iff.mpr ⟨hcomp0, hN0⟩,
      isFullComponent_iff.mpr ⟨hcomp2, hN2⟩, by
        intro h
        have : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := h ▸ rfl
        exact absurd this (by decide)⟩
  have hsafeS : IsSafeSeparator G S := cor_almost_clique_sep_safe hacS
  have htwH : H.treewidth = 2 := by
    rw [← (isSafeSeparator_iff.mp hsafeS).2, treewidth_cycleGraph_four]
  refine ⟨hnclS, hacS, hminR, hcross, prop_almost_clique_sep hacS, hsafeS,
    hmin_triang, mem_triangAlmostCliqueMinSeps_iff.mpr ⟨hacS, hS_in_H⟩,
    treewidth_cycleGraph_four, htwH⟩

/-- Unconditional non-degenerate witness of a clique-separator decomposition on `diamondGraph`:
`T = K_2` with bags `X_0 = {0, 1, 2}` and `X_1 = {1, 2, 3}` is a clique-separator decomposition
of `diamondGraph` with clique minimal separator `{1, 2}` and complete `K_3` atoms. -/
theorem witness_diamondGraph_cliqueSeparatorDecomp :
    ∃ (T : SimpleGraph (Fin 2)) (X : Fin 2 → Set (Fin 4)),
      IsCliqueSeparatorDecomp diamondGraph T X ∧
      InducesSeparator T X ({1, 2} : Set (Fin 4)) ∧
      diamondGraph.treewidth = 2 := by
  let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  let X : Fin 2 → Set (Fin 4) := ![({0, 1, 2} : Set (Fin 4)), ({1, 2, 3} : Set (Fin 4))]
  have hT : T.IsTree := by
    refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · fin_cases a <;> fin_cases b
      · exact Reachable.refl _
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Reachable.refl _
    · intro v c hc
      have hlen := hc.three_le_length
      have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := by
        simpa using hc.support_nodup.length_le_card
      have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      have htail : c.support.tail.length = c.length := by simp [Walk.length_support]
      omega
  have hTD : diamondGraph.IsTreeDecomposition T X := by
    rw [isTreeDecomposition_iff]
    refine ⟨hT, ?_, ?_, ?_⟩
    · ext v; fin_cases v <;> simp [X]
    · intro u v huv
      rw [diamondGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp at huv
      · exact ⟨0, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨0, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
    · intro v
      fin_cases v
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp [X] at ha hb
        exact Reachable.refl _
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b
        · exact Reachable.refl _
        · exact Adj.reachable (show T.Adj 0 1 by decide)
        · exact Adj.reachable (show T.Adj 1 0 by decide)
        · exact Reachable.refl _
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b
        · exact Reachable.refl _
        · exact Adj.reachable (show T.Adj 0 1 by decide)
        · exact Adj.reachable (show T.Adj 1 0 by decide)
        · exact Reachable.refl _
      · intro ⟨a, ha⟩ ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp [X] at ha hb
        exact Reachable.refl _
  have hcms : IsCliqueMinimalSeparator diamondGraph ({1, 2} : Set (Fin 4)) := by
    rw [isCliqueMinimalSeparator_iff]
    refine ⟨isMinimalSeparator_iff.mpr ⟨0, 3, isMinVertexSep_diamondGraph⟩, ?_⟩
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hne rfl)
    · rw [diamondGraph_adj]; decide
    · rw [diamondGraph_adj]; decide
    · exact False.elim (hne rfl)
  have hcsd : IsCliqueSeparatorDecomp diamondGraph T X := by
    rw [isCliqueSeparatorDecomp_iff]
    refine ⟨hTD, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [T] at hij
      · have hinter : X 0 ∩ X 1 = ({1, 2} : Set (Fin 4)) := by
          ext v; fin_cases v <;> simp [X]
        simpa [hinter] using hcms
      · have hinter : X 1 ∩ X 0 = ({1, 2} : Set (Fin 4)) := by
          ext v; fin_cases v <;> simp [X]
        simpa [hinter] using hcms
    · intro i ⟨S, hS⟩
      obtain ⟨a, b, hab⟩ := isSeparator_iff_exists_isVertexSep.mp (isCliqueSeparator_iff.mp hS).1
      have hadj : (diamondGraph.induce (X i)).Adj a b := by
        rw [induce_adj, diamondGraph_adj]
        have hne : a.1 ≠ b.1 := fun h ↦ hab.ne (Subtype.ext h)
        fin_cases i
        · have ha := a.2; have hb := b.2
          simp only [X] at ha hb
          rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> simp_all
        · have ha := a.2; have hb := b.2
          simp only [X] at ha hb
          rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;> simp_all
      exact hab.not_adj hadj
  refine ⟨T, X, hcsd, inducesSeparator_iff.mpr ⟨0, 1, by decide, by
    ext v; fin_cases v <;> simp [X]⟩, ?_⟩
  rw [isChordal_diamondGraph.treewidth_eq_cliqueNum_sub_one, cliqueNum_diamondGraph]

end NonVacuityWitnesses

end Papers.arxiv_2108_07551
