module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TrapTreeFunnel

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bose Balanced Vertical Chord Cutting on `TrapTreeRegion`

This module proves `TrapTreeRegion.exists_balancedChordCut`: for every `TrapTreeRegion` `R` and
every finite point set `S : Finset ↥R.region` with `2 ≤ S.card`, there exists a vertical chord
`ℓ = (R.trap τ).chord xℓ` (`xℓ ∈ [(R.trap τ).xL, (R.trap τ).xR]`) partitioning `R` into `t ≤ 3`
geodesically convex child `TrapTreeRegion`s whose strict parts `(child i).region \ ℓ` are pairwise
disjoint, separated by `ℓ`, and each contain at most `2 * S.card / 3` points of `S`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Balanced Vertical Chord Cut Structure and Separation Helper -/

section BalancedCutCore

/-- Result of Bose's balanced vertical chord cutting on a `TrapTreeRegion` `R` for a finite point
set `S : Finset ↥R.region`. -/
structure BalancedChordCut (R : TrapTreeRegion) (S : Finset ↥R.region) where
  /-- The trapezoid vertex of `R` through which the vertical cutting chord passes. -/
  τ : R.V
  /-- The x-coordinate of the vertical cutting chord inside `R.trap τ`. -/
  xℓ : ℝ
  hxℓ : xℓ ∈ Set.Icc (R.trap τ).xL (R.trap τ).xR
  /-- Number of child `TrapTreeRegion`s produced by the vertical chord cut (at most `3`). -/
  t : ℕ
  ht : t ≤ 3
  /-- The child `TrapTreeRegion`s obtained by cutting `R` along `(R.trap τ).chord xℓ`. -/
  child : Fin t → TrapTreeRegion
  child_subset : ∀ i, (child i).region ⊆ R.region
  child_geodesicDist : ∀ i (p q : ↥(child i).region),
    geodesicDist (child i).region p q =
      geodesicDist R.region ⟨p.1, child_subset i p.2⟩ ⟨q.1, child_subset i q.2⟩
  strict_disjoint : Pairwise fun i j ↦
    Disjoint ((child i).region \ (R.trap τ).chord xℓ) ((child j).region \ (R.trap τ).chord xℓ)
  strict_card_le : ∀ i (T : Finset ↥R.region),
    (∀ p, p ∈ T → p ∈ S ∧ p.1 ∈ (child i).region \ (R.trap τ).chord xℓ) →
    T.card ≤ 2 * S.card / 3
  separates : ∀ p q : ↥R.region,
    (∃ i, p.1 ∈ (child i).region \ (R.trap τ).chord xℓ ∧
          q.1 ∈ (child i).region \ (R.trap τ).chord xℓ) ∨
    (∀ γ : ℝ → ↥R.region, ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ∈ (R.trap τ).chord xℓ)

/-- Generic builder for `strict_disjoint` and `separates` from a finite cover of `R.region` by
child `TrapTreeRegion`s whose pairwise intersections lie inside a chord `ℓ`. -/
private lemma strict_disjoint_and_separates {R : TrapTreeRegion} {ℓ : Set ℂ} {t : ℕ}
    (child : Fin t → TrapTreeRegion)
    (hcov : (⋃ i, (child i).region) = R.region)
    (hinter : ∀ i j, i ≠ j → (child i).region ∩ (child j).region ⊆ ℓ) :
    (Pairwise fun i j ↦ Disjoint ((child i).region \ ℓ) ((child j).region \ ℓ)) ∧
    (∀ p q : ↥R.region,
      (∃ i, p.1 ∈ (child i).region \ ℓ ∧ q.1 ∈ (child i).region \ ℓ) ∨
      (∀ γ : ℝ → ↥R.region, ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
        ∃ s ∈ Set.Icc (0 : ℝ) 1, (γ s).1 ∈ ℓ)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    exact hzi.2 (hinter i j hij ⟨hzi.1, hzj.1⟩)
  · intro p q
    by_cases hpℓ : p.1 ∈ ℓ
    · exact Or.inr fun γ _ h0 _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one, h0.symm ▸ hpℓ⟩
    · by_cases hqℓ : q.1 ∈ ℓ
      · exact Or.inr fun γ _ _ h1 ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one, h1.symm ▸ hqℓ⟩
      · have hp_in : p.1 ∈ ⋃ i, (child i).region := hcov.symm ▸ p.2
        obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp_in
        by_cases hqi : q.1 ∈ (child i).region
        · exact Or.inl ⟨i, ⟨hpi, hpℓ⟩, ⟨hqi, hqℓ⟩⟩
        · right
          intro γ hγ h0 h1
          let A : Set ↥R.region := {x | x.1 ∈ (child i).region}
          let B : Set ↥R.region := {x | ∃ j : Fin t, j ≠ i ∧ x.1 ∈ (child j).region}
          let L : Set ↥R.region := {x | x.1 ∈ ℓ}
          have hA : IsClosed A :=
            (child i).isCompact_region.isClosed.preimage continuous_subtype_val
          have hB : IsClosed B := by
            have hBeq : B = ⋃ j : {j : Fin t // j ≠ i},
                {x : ↥R.region | x.1 ∈ (child j.1).region} := by
              ext x; simp [B]
            rw [hBeq]
            exact isClosed_iUnion_of_finite fun j ↦
              (child j.1).isCompact_region.isClosed.preimage continuous_subtype_val
          have hAB : A ∪ B = Set.univ := by
            ext x
            simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            have hx_in : x.1 ∈ ⋃ j, (child j).region := by rw [hcov]; exact x.2
            obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx_in
            by_cases hji : j = i
            · exact Or.inl (hji ▸ hxj)
            · exact Or.inr ⟨j, hji, hxj⟩
          have hAB_inter : A ∩ B ⊆ L := by
            rintro x ⟨hxA, j, hji, hxj⟩
            exact hinter i j hji.symm ⟨hxA, hxj⟩
          have hpA : γ 0 ∈ A := by change (γ 0).1 ∈ (child i).region; rw [h0]; exact hpi
          have hqB : γ 1 ∈ B := by
            have hq_in : q.1 ∈ ⋃ j, (child j).region := hcov.symm ▸ q.2
            obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hq_in
            have hji : j ≠ i := fun h ↦ hqi (h ▸ hqj)
            change ∃ j', j' ≠ i ∧ (γ 1).1 ∈ (child j').region
            rw [h1]; exact ⟨j, hji, hqj⟩
          exact exists_mem_separator_of_closed_cover hA hB hAB hAB_inter hγ hpA hqB

/-- Two distinct neighbors `u₁ ≠ u₂` of `τ` in tree `R.graph` have disjoint branch components in
`R.graph \ {s(u₁, τ)}` and `R.graph \ {s(u₂, τ)}`. -/
private lemma disjoint_branch_components (R : TrapTreeRegion) {τ u₁ u₂ : R.V}
    (h1 : R.graph.Adj u₁ τ) (h2 : R.graph.Adj u₂ τ) (hne : u₁ ≠ u₂) :
    Disjoint {w | (R.graph.deleteEdges {s(u₁, τ)}).Reachable u₁ w}
             {w | (R.graph.deleteEdges {s(u₂, τ)}).Reachable u₂ w} := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have hnot1 : ¬ (R.graph.deleteEdges {s(u₁, τ)}).Reachable u₁ τ :=
    SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph h1)
  have hnot2 : ¬ (R.graph.deleteEdges {s(u₂, τ)}).Reachable u₂ τ :=
    SimpleGraph.isBridge_iff.mp (isBridge_of_isTree R.isTree_graph h2)
  have hτu2 : (R.graph.deleteEdges {s(u₁, τ)}).Adj τ u₂ := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨h2.symm, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨hτu1, _⟩ | ⟨_, hu2u1⟩
    · exact h1.ne hτu1.symm
    · exact hne hu2u1.symm
  obtain ⟨p⟩ := hw2
  have hnoτ : τ ∉ p.support := fun hτ ↦ hnot2 ⟨p.takeUntil τ hτ⟩
  have hreach2 : (R.graph.deleteEdges {s(u₁, τ)}).Reachable u₂ w := by
    refine ⟨p.transfer _ fun e he ↦ ?_⟩
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
    refine ⟨SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le {s(u₂, τ)})
      (p.edges_subset_edgeSet he), ?_⟩
    intro heq; rw [Set.mem_singleton_iff] at heq; subst heq
    exact hnoτ (SimpleGraph.Walk.snd_mem_support_of_mem_edges p he)
  exact hnot1 (hw1.trans (hreach2.symm.trans hτu2.symm.reachable))

/-- Any branch `u` of `τ` (`R.graph.Adj u τ`) lies inside the `τ`-side of any OTHER neighbor `u'`
of `τ` (`u' ≠ u`). -/
private lemma branch_subset_other_tau_side (R : TrapTreeRegion) {τ u u' : R.V}
    (hu : R.graph.Adj u τ) (hu' : R.graph.Adj u' τ) (hne : u ≠ u') :
    {w | (R.graph.deleteEdges {s(u, τ)}).Reachable u w} ⊆
      {w | (R.graph.deleteEdges {s(u', τ)}).Reachable τ w} := by
  intro w hw
  have hcomp := tree_deleteEdge_components R.isTree_graph hu'
  have hmem : w ∈ {w | (R.graph.deleteEdges {s(u', τ)}).Reachable u' w} ∪
      {w | (R.graph.deleteEdges {s(u', τ)}).Reachable τ w} :=
    hcomp.2.1.symm ▸ Set.mem_univ w
  exact hmem.resolve_left fun hw' ↦
    Set.disjoint_left.mp (disjoint_branch_components R hu hu' hne) hw hw'

/-- Every vertex of `insert τ (R.rightSideVerts τ)` lies on the `τ`-side of every left neighbor
`u` of `τ`. -/
private lemma insert_rightSideVerts_subset_tau_side (R : TrapTreeRegion) {τ u : R.V}
    (hu : R.rightAdj u τ) :
    insert τ (R.rightSideVerts τ) ⊆
      {w | (R.graph.deleteEdges {s(u, τ)}).Reachable τ w} := by
  intro w hw
  rcases hw with rfl | hwR
  · exact SimpleGraph.Reachable.refl _
  · obtain ⟨v, hv, hwv⟩ := (R.mem_rightSideVerts_iff τ w).mp hwR
    have hne : v ≠ u := fun h ↦ R.rightAdj_asymm hu (h ▸ hv)
    have hsymm : R.graph.deleteEdges {s(v, τ)} = R.graph.deleteEdges {s(τ, v)} := by
      rw [Sym2.eq_swap]
    exact branch_subset_other_tau_side R ((R.graph_adj_iff v τ).mpr (Or.inr hv))
      ((R.graph_adj_iff u τ).mpr (Or.inl hu)) hne (hsymm.symm ▸ hwv)

/-- Every vertex of `insert τ (R.leftSideVerts τ)` lies on the `τ`-side of every right neighbor
`v` of `τ`. -/
private lemma insert_leftSideVerts_subset_tau_side (R : TrapTreeRegion) {τ v : R.V}
    (hv : R.rightAdj τ v) :
    insert τ (R.leftSideVerts τ) ⊆
      {w | (R.graph.deleteEdges {s(τ, v)}).Reachable τ w} := by
  intro w hw
  rcases hw with rfl | hwL
  · exact SimpleGraph.Reachable.refl _
  · obtain ⟨u, hu, hwu⟩ := (R.mem_leftSideVerts_iff τ w).mp hwL
    have hne : u ≠ v := fun h ↦ R.rightAdj_asymm hu (h ▸ hv)
    have hsymm : R.graph.deleteEdges {s(v, τ)} = R.graph.deleteEdges {s(τ, v)} := by
      rw [Sym2.eq_swap]
    have h1 := branch_subset_other_tau_side R ((R.graph_adj_iff u τ).mpr (Or.inl hu))
      ((R.graph_adj_iff v τ).mpr (Or.inr hv)) hne hwu
    rwa [hsymm] at h1

private lemma geodesicDist_eq_of_region_eq {R₁ R₂ R : TrapTreeRegion}
    (h : R₁ = R₂) (hsub₁ : R₁.region ⊆ R.region) (hsub₂ : R₂.region ⊆ R.region)
    (hgeo : ∀ p q : ↥R₂.region,
      geodesicDist R₂.region p q = geodesicDist R.region ⟨p.1, hsub₂ p.2⟩ ⟨q.1, hsub₂ q.2⟩) :
    ∀ p q : ↥R₁.region,
      geodesicDist R₁.region p q = geodesicDist R.region ⟨p.1, hsub₁ p.2⟩ ⟨q.1, hsub₁ q.2⟩ := by
  subst h; exact hgeo

/-- Helper: boundary cut at `xL` of `τ` splitting into the `≤ 2` left branches plus
`insert τ (R.rightSideVerts τ)`. -/
private lemma build_left_boundary_cut (R : TrapTreeRegion) (S : Finset ↥R.region)
    (owner : ↥R.region → R.V) (howner : ∀ p : ↥R.region, p.1 ∈ (R.trap (owner p)).toSet)
    (τ : R.V)
    (hbranch_small : ∀ u : R.V, R.rightAdj u τ → ∀ T : Finset ↥R.region,
      (∀ p ∈ T, p ∈ S ∧ (R.graph.deleteEdges {s(u, τ)}).Reachable u (owner p)) →
      T.card ≤ 2 * S.card / 3)
    (hright_small : ∀ T : Finset ↥R.region,
      (∀ p ∈ T, p ∈ S ∧ owner p ∈ insert τ (R.rightSideVerts τ) ∧
        p.1 ∉ (R.trap τ).chord (R.trap τ).xL) →
      T.card ≤ 2 * S.card / 3) :
    Nonempty (BalancedChordCut R S) := by
  classical
  let LN : Finset R.V := Finset.univ.filter (fun u ↦ R.rightAdj u τ)
  have hLN_card : LN.card ≤ 2 := by
    have heq : {u : R.V | R.rightAdj u τ} = (LN : Set R.V) := by ext u; simp [LN]
    have hle := R.leftDeg_le_two τ
    rwa [heq, Set.ncard_coe_finset] at hle
  let eL : Fin LN.card ≃ LN := (Fintype.equivFinOfCardEq (Fintype.card_coe LN)).symm
  let R_right : TrapTreeRegion :=
    R.induceSubtree (insert τ (R.rightSideVerts τ)) (R.connected_insert_rightSideVerts τ)
  let child : Fin (LN.card + 1) → TrapTreeRegion := fun i ↦
    if h : i.1 < LN.card then
      let u := (eL ⟨i.1, h⟩).1
      have hu : R.rightAdj u τ := (Finset.mem_filter.mp (eL ⟨i.1, h⟩).2).2
      R.edgeSide ((R.graph_adj_iff u τ).mpr (Or.inl hu))
    else R_right
  let ℓ : Set ℂ := (R.trap τ).chord (R.trap τ).xL
  have hR_right_sub : R_right.region ⊆ R.region := by
    rw [R.region_induceSubtree]
    intro z hz; obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hz
    exact R.trap_subset_region w hw
  have hchild_sub : ∀ i, (child i).region ⊆ R.region := by
    intro i; dsimp only [child]; split_ifs with h
    · exact R.edgeSide_subset _
    · exact hR_right_sub
  have hcov : (⋃ i, (child i).region) = R.region := by
    apply Set.Subset.antisymm (Set.iUnion_subset hchild_sub)
    intro z hz
    obtain ⟨w, hzw⟩ := (R.mem_region_iff z).mp hz
    have hmem : w ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
      (R.left_union_self_union_right τ).symm ▸ Set.mem_univ w
    rw [Set.mem_iUnion]
    rcases hmem with (hwL | rfl) | hwR
    · obtain ⟨u, hu, hwu⟩ := (R.mem_leftSideVerts_iff τ w).mp hwL
      have huLN : u ∈ LN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      let idx := eL.symm ⟨u, huLN⟩
      refine ⟨idx.castSucc, ?_⟩
      dsimp only [child]
      simp only [Fin.val_castSucc, idx.2, ↓reduceDIte]
      have heq : (eL ⟨idx.1, idx.2⟩).1 = u := by
        have h1 : (⟨idx.1, idx.2⟩ : Fin LN.card) = idx := Fin.ext rfl
        rw [h1]; exact congrArg Subtype.val (eL.apply_symm_apply ⟨u, huLN⟩)
      rw [R.region_edgeSide]
      exact Set.mem_iUnion₂.mpr ⟨w, by simpa [heq] using hwu, hzw⟩
    · refine ⟨Fin.last LN.card, ?_⟩
      dsimp only [child]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      rw [R.region_induceSubtree]
      exact Set.mem_iUnion₂.mpr ⟨w, Set.mem_insert _ _, hzw⟩
    · refine ⟨Fin.last LN.card, ?_⟩
      dsimp only [child]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      rw [R.region_induceSubtree]
      exact Set.mem_iUnion₂.mpr ⟨w, Set.mem_insert_of_mem _ hwR, hzw⟩
  have hinter : ∀ i j, i ≠ j → (child i).region ∩ (child j).region ⊆ ℓ := by
    have hleft_inter_right : ∀ (u : R.V) (hu : R.rightAdj u τ),
        (R.edgeSide ((R.graph_adj_iff u τ).mpr (Or.inl hu))).region ∩ R_right.region ⊆ ℓ := by
      intro u hu z ⟨hzL, hzR⟩
      have hadj : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
      have hz_symm : z ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_induceSubtree] at hzR
        rw [R.region_edgeSide]
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hzR
        have hsymm : R.graph.deleteEdges {s(τ, u)} = R.graph.deleteEdges {s(u, τ)} := by
          rw [Sym2.eq_swap]
        exact Set.mem_iUnion₂.mpr ⟨w, hsymm ▸ insert_rightSideVerts_subset_tau_side R hu hw, hzw⟩
      have hport : z ∈ R.portal u τ := (R.edgeSide_inter hadj).subset ⟨hzL, hz_symm⟩
      exact R.portal_subset_chord_left hu hport
    have hleft_inter_left : ∀ (u₁ u₂ : R.V) (hu₁ : R.rightAdj u₁ τ) (hu₂ : R.rightAdj u₂ τ),
        u₁ ≠ u₂ →
        (R.edgeSide ((R.graph_adj_iff u₁ τ).mpr (Or.inl hu₁))).region ∩
        (R.edgeSide ((R.graph_adj_iff u₂ τ).mpr (Or.inl hu₂))).region ⊆ ℓ := by
      intro u₁ u₂ hu₁ hu₂ hne z ⟨hz1, hz2⟩
      have h1 : R.graph.Adj u₁ τ := (R.graph_adj_iff u₁ τ).mpr (Or.inl hu₁)
      have h2 : R.graph.Adj u₂ τ := (R.graph_adj_iff u₂ τ).mpr (Or.inl hu₂)
      have hz_symm : z ∈ (R.edgeSide h1.symm).region := by
        rw [R.region_edgeSide] at hz2 ⊢
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hz2
        have hsymm : R.graph.deleteEdges {s(τ, u₁)} = R.graph.deleteEdges {s(u₁, τ)} := by
          rw [Sym2.eq_swap]
        exact Set.mem_iUnion₂.mpr ⟨w, hsymm ▸ branch_subset_other_tau_side R h2 h1 hne.symm hw, hzw⟩
      exact R.portal_subset_chord_left hu₁ ((R.edgeSide_inter h1).subset ⟨hz1, hz_symm⟩)
    intro i j hij
    dsimp only [child]
    by_cases hi : i.1 < LN.card <;> by_cases hj : j.1 < LN.card
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (eL ⟨i.1, hi⟩).1 ≠ (eL ⟨j.1, hj⟩).1 := fun h ↦ by
        have hfin : (⟨i.1, hi⟩ : Fin LN.card) = ⟨j.1, hj⟩ := eL.injective (Subtype.ext h)
        have hval : i.1 = j.1 := congrArg (fun x : Fin LN.card ↦ x.1) hfin
        exact hij (Fin.ext hval)
      exact hleft_inter_left _ _ (Finset.mem_filter.mp (eL ⟨i.1, hi⟩).2).2
        (Finset.mem_filter.mp (eL ⟨j.1, hj⟩).2).2 hne
    · simp only [hi, hj, ↓reduceDIte]
      exact hleft_inter_right _ (Finset.mem_filter.mp (eL ⟨i.1, hi⟩).2).2
    · simp only [hi, hj, ↓reduceDIte]
      rw [Set.inter_comm]
      exact hleft_inter_right _ (Finset.mem_filter.mp (eL ⟨j.1, hj⟩).2).2
    · exfalso; exact hij (Fin.ext (by omega))
  have hR_right_geo : ∀ p q : ↥R_right.region,
      geodesicDist R_right.region p q =
        geodesicDist R.region ⟨p.1, hR_right_sub p.2⟩ ⟨q.1, hR_right_sub q.2⟩ := by
    let BL : Set ℂ := ⋃ u : LN,
      (R.edgeSide ((R.graph_adj_iff u.1 τ).mpr (Or.inl (Finset.mem_filter.mp u.2).2))).region
    have hBL_closed : IsClosed BL :=
      isClosed_iUnion_of_finite fun u ↦ (R.edgeSide _).isCompact_region.isClosed
    have hunion : R_right.region ∪ BL = R.region := by
      apply Set.Subset.antisymm
      · exact Set.union_subset hR_right_sub (Set.iUnion_subset fun _ ↦ R.edgeSide_subset _)
      · intro z hz
        rw [← hcov, Set.mem_iUnion] at hz
        obtain ⟨i, hzi⟩ := hz
        dsimp only [child] at hzi
        by_cases hi : i.1 < LN.card
        · simp only [hi, ↓reduceDIte] at hzi
          exact Or.inr (Set.mem_iUnion.mpr ⟨eL ⟨i.1, hi⟩, hzi⟩)
        · simp only [hi, ↓reduceDIte] at hzi
          exact Or.inl hzi
    have hRB_inter : R_right.region ∩ BL ⊆ ℓ := by
      rintro z ⟨hzR, hzB⟩
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp hzB
      have hu : R.rightAdj u.1 τ := (Finset.mem_filter.mp u.2).2
      have hadj : R.graph.Adj u.1 τ := (R.graph_adj_iff u.1 τ).mpr (Or.inl hu)
      have hz_symm : z ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_induceSubtree] at hzR
        rw [R.region_edgeSide]
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hzR
        have hsymm : R.graph.deleteEdges {s(τ, u.1)} = R.graph.deleteEdges {s(u.1, τ)} := by
          rw [Sym2.eq_swap]
        exact Set.mem_iUnion₂.mpr ⟨w, hsymm ▸ insert_rightSideVerts_subset_tau_side R hu hw, hzw⟩
      exact R.portal_subset_chord_left hu ((R.edgeSide_inter hadj).subset ⟨hzu, hz_symm⟩)
    have hℓ_sub : ℓ ⊆ R_right.region := by
      rw [R.region_induceSubtree]
      intro z hz
      exact Set.mem_iUnion₂.mpr ⟨τ, Set.mem_insert _ _,
        (R.trap τ).chord_subset_toSet (Set.left_mem_Icc.mpr (R.trap τ).hx.le) hz⟩
    exact geodesicDist_eq_of_convex_separator R_right.isCompact_region.isClosed hBL_closed
      hunion hRB_inter ((R.trap τ).convex_chord _) hℓ_sub
      R_right.intrinsicEDist_ne_top R.intrinsicEDist_ne_top R.exists_geodesicCurve
  obtain ⟨hdisj, hsep⟩ := strict_disjoint_and_separates child hcov hinter
  refine ⟨⟨τ, (R.trap τ).xL, Set.left_mem_Icc.mpr (R.trap τ).hx.le, LN.card + 1, by omega,
    child, hchild_sub, ?_, hdisj, ?_, hsep⟩⟩
  · intro i
    by_cases hi : i.1 < LN.card
    · have hu : R.rightAdj (eL ⟨i.1, hi⟩).1 τ := (Finset.mem_filter.mp (eL ⟨i.1, hi⟩).2).2
      exact geodesicDist_eq_of_region_eq (by simp [child, hi]) _ _
        (R.geodesicDist_edgeSide ((R.graph_adj_iff _ τ).mpr (Or.inl hu)))
    · exact geodesicDist_eq_of_region_eq (by simp [child, hi]) _ _ hR_right_geo
  · intro i T hT
    dsimp only [child] at hT
    by_cases hi : i.1 < LN.card
    · simp only [hi, ↓reduceDIte] at hT
      let u := (eL ⟨i.1, hi⟩).1
      have hu : R.rightAdj u τ := (Finset.mem_filter.mp (eL ⟨i.1, hi⟩).2).2
      refine hbranch_small u hu T fun p hp ↦ ?_
      obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
      refine ⟨hpS, ?_⟩
      have hadj : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
      have hcomp := tree_deleteEdge_components R.isTree_graph hadj
      have hmem : owner p ∈ {w | (R.graph.deleteEdges {s(u, τ)}).Reachable u w} ∪
          {w | (R.graph.deleteEdges {s(u, τ)}).Reachable τ w} :=
        hcomp.2.1.symm ▸ Set.mem_univ _
      refine hmem.resolve_right fun hτ ↦ hp_notℓ ?_
      have hsymm : R.graph.deleteEdges {s(τ, u)} = R.graph.deleteEdges {s(u, τ)} := by
        rw [Sym2.eq_swap]
      have hp_symm : p.1 ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_edgeSide]
        exact Set.mem_iUnion₂.mpr ⟨owner p, hsymm ▸ hτ, howner p⟩
      exact R.portal_subset_chord_left hu ((R.edgeSide_inter hadj).subset ⟨hp_in, hp_symm⟩)
    · simp only [hi, ↓reduceDIte] at hT
      refine hright_small T fun p hp ↦ ?_
      obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
      refine ⟨hpS, ?_, hp_notℓ⟩
      have hmem : owner p ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
        (R.left_union_self_union_right τ).symm ▸ Set.mem_univ _
      rcases hmem with (hwL | hτ) | hwR
      · exfalso; apply hp_notℓ
        obtain ⟨u, hu, hwu⟩ := (R.mem_leftSideVerts_iff τ (owner p)).mp hwL
        have hadj : R.graph.Adj u τ := (R.graph_adj_iff u τ).mpr (Or.inl hu)
        have hp_u : p.1 ∈ (R.edgeSide hadj).region := by
          rw [R.region_edgeSide]
          exact Set.mem_iUnion₂.mpr ⟨owner p, hwu, howner p⟩
        have hp_symm : p.1 ∈ (R.edgeSide hadj.symm).region := by
          rw [R.region_induceSubtree] at hp_in
          rw [R.region_edgeSide]
          obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hp_in
          have hsymm : R.graph.deleteEdges {s(τ, u)} = R.graph.deleteEdges {s(u, τ)} := by
            rw [Sym2.eq_swap]
          exact Set.mem_iUnion₂.mpr
            ⟨w, hsymm ▸ insert_rightSideVerts_subset_tau_side R hu hw, hzw⟩
        exact R.portal_subset_chord_left hu ((R.edgeSide_inter hadj).subset ⟨hp_u, hp_symm⟩)
      · exact Set.mem_insert_iff.mpr (Or.inl hτ)
      · exact Set.mem_insert_of_mem _ hwR

/-- Symmetric helper: boundary cut at `xR` of `τ` splitting into the `≤ 2` right branches plus
`insert τ (R.leftSideVerts τ)`. -/
private lemma build_right_boundary_cut (R : TrapTreeRegion) (S : Finset ↥R.region)
    (owner : ↥R.region → R.V) (howner : ∀ p : ↥R.region, p.1 ∈ (R.trap (owner p)).toSet)
    (τ : R.V)
    (hbranch_small : ∀ v : R.V, R.rightAdj τ v → ∀ T : Finset ↥R.region,
      (∀ p ∈ T, p ∈ S ∧ (R.graph.deleteEdges {s(τ, v)}).Reachable v (owner p)) →
      T.card ≤ 2 * S.card / 3)
    (hleft_small : ∀ T : Finset ↥R.region,
      (∀ p ∈ T, p ∈ S ∧ owner p ∈ insert τ (R.leftSideVerts τ) ∧
        p.1 ∉ (R.trap τ).chord (R.trap τ).xR) →
      T.card ≤ 2 * S.card / 3) :
    Nonempty (BalancedChordCut R S) := by
  classical
  let RN : Finset R.V := Finset.univ.filter (fun v ↦ R.rightAdj τ v)
  have hRN_card : RN.card ≤ 2 := by
    have heq : {v : R.V | R.rightAdj τ v} = (RN : Set R.V) := by ext v; simp [RN]
    have hle := R.rightDeg_le_two τ
    rwa [heq, Set.ncard_coe_finset] at hle
  let eR : Fin RN.card ≃ RN := (Fintype.equivFinOfCardEq (Fintype.card_coe RN)).symm
  let R_left : TrapTreeRegion :=
    R.induceSubtree (insert τ (R.leftSideVerts τ)) (R.connected_insert_leftSideVerts τ)
  let child : Fin (RN.card + 1) → TrapTreeRegion := fun i ↦
    if h : i.1 < RN.card then
      let v := (eR ⟨i.1, h⟩).1
      have hv : R.rightAdj τ v := (Finset.mem_filter.mp (eR ⟨i.1, h⟩).2).2
      R.edgeSide ((R.graph_adj_iff v τ).mpr (Or.inr hv))
    else R_left
  let ℓ : Set ℂ := (R.trap τ).chord (R.trap τ).xR
  have hR_left_sub : R_left.region ⊆ R.region := by
    rw [R.region_induceSubtree]
    intro z hz; obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hz
    exact R.trap_subset_region w hw
  have hchild_sub : ∀ i, (child i).region ⊆ R.region := by
    intro i; dsimp only [child]; split_ifs with h
    · exact R.edgeSide_subset _
    · exact hR_left_sub
  have hcov : (⋃ i, (child i).region) = R.region := by
    apply Set.Subset.antisymm (Set.iUnion_subset hchild_sub)
    intro z hz
    obtain ⟨w, hzw⟩ := (R.mem_region_iff z).mp hz
    have hmem : w ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
      (R.left_union_self_union_right τ).symm ▸ Set.mem_univ w
    rw [Set.mem_iUnion]
    rcases hmem with (hwL | rfl) | hwR
    · refine ⟨Fin.last RN.card, ?_⟩
      dsimp only [child]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      rw [R.region_induceSubtree]
      exact Set.mem_iUnion₂.mpr ⟨w, Set.mem_insert_of_mem _ hwL, hzw⟩
    · refine ⟨Fin.last RN.card, ?_⟩
      dsimp only [child]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      rw [R.region_induceSubtree]
      exact Set.mem_iUnion₂.mpr ⟨w, Set.mem_insert _ _, hzw⟩
    · obtain ⟨v, hv, hwv⟩ := (R.mem_rightSideVerts_iff τ w).mp hwR
      have hvRN : v ∈ RN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      let idx := eR.symm ⟨v, hvRN⟩
      refine ⟨idx.castSucc, ?_⟩
      dsimp only [child]
      simp only [Fin.val_castSucc, idx.2, ↓reduceDIte]
      have heq : (eR ⟨idx.1, idx.2⟩).1 = v := by
        have h1 : (⟨idx.1, idx.2⟩ : Fin RN.card) = idx := Fin.ext rfl
        rw [h1]; exact congrArg Subtype.val (eR.apply_symm_apply ⟨v, hvRN⟩)
      rw [R.region_edgeSide]
      have hsymm : R.graph.deleteEdges {s(v, τ)} = R.graph.deleteEdges {s(τ, v)} := by
        rw [Sym2.eq_swap]
      exact Set.mem_iUnion₂.mpr ⟨w, by simpa [heq, hsymm] using hwv, hzw⟩
  have hinter : ∀ i j, i ≠ j → (child i).region ∩ (child j).region ⊆ ℓ := by
    have hright_inter_left : ∀ (v : R.V) (hv : R.rightAdj τ v),
        (R.edgeSide ((R.graph_adj_iff v τ).mpr (Or.inr hv))).region ∩ R_left.region ⊆ ℓ := by
      intro v hv z ⟨hzR, hzL⟩
      have hadj : R.graph.Adj v τ := (R.graph_adj_iff v τ).mpr (Or.inr hv)
      have hz_symm : z ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_induceSubtree] at hzL
        rw [R.region_edgeSide]
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hzL
        exact Set.mem_iUnion₂.mpr ⟨w, insert_leftSideVerts_subset_tau_side R hv hw, hzw⟩
      have hport : z ∈ R.portal τ v := by
        rw [R.portal_comm]
        exact (R.edgeSide_inter hadj).subset ⟨hzR, hz_symm⟩
      exact R.portal_subset_chord_right hv hport
    have hright_inter_right : ∀ (v₁ v₂ : R.V) (hv₁ : R.rightAdj τ v₁) (hv₂ : R.rightAdj τ v₂),
        v₁ ≠ v₂ →
        (R.edgeSide ((R.graph_adj_iff v₁ τ).mpr (Or.inr hv₁))).region ∩
        (R.edgeSide ((R.graph_adj_iff v₂ τ).mpr (Or.inr hv₂))).region ⊆ ℓ := by
      intro v₁ v₂ hv₁ hv₂ hne z ⟨hz1, hz2⟩
      have h1 : R.graph.Adj v₁ τ := (R.graph_adj_iff v₁ τ).mpr (Or.inr hv₁)
      have h2 : R.graph.Adj v₂ τ := (R.graph_adj_iff v₂ τ).mpr (Or.inr hv₂)
      have hz_symm : z ∈ (R.edgeSide h1.symm).region := by
        rw [R.region_edgeSide] at hz2 ⊢
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hz2
        have hsymm : R.graph.deleteEdges {s(τ, v₁)} = R.graph.deleteEdges {s(v₁, τ)} := by
          rw [Sym2.eq_swap]
        exact Set.mem_iUnion₂.mpr ⟨w, hsymm ▸ branch_subset_other_tau_side R h2 h1 hne.symm hw, hzw⟩
      have hport : z ∈ R.portal τ v₁ := by
        rw [R.portal_comm]
        exact (R.edgeSide_inter h1).subset ⟨hz1, hz_symm⟩
      exact R.portal_subset_chord_right hv₁ hport
    intro i j hij
    dsimp only [child]
    by_cases hi : i.1 < RN.card <;> by_cases hj : j.1 < RN.card
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (eR ⟨i.1, hi⟩).1 ≠ (eR ⟨j.1, hj⟩).1 := fun h ↦ by
        have hfin : (⟨i.1, hi⟩ : Fin RN.card) = ⟨j.1, hj⟩ := eR.injective (Subtype.ext h)
        have hval : i.1 = j.1 := congrArg (fun x : Fin RN.card ↦ x.1) hfin
        exact hij (Fin.ext hval)
      exact hright_inter_right _ _ (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).2
        (Finset.mem_filter.mp (eR ⟨j.1, hj⟩).2).2 hne
    · simp only [hi, hj, ↓reduceDIte]
      exact hright_inter_left _ (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).2
    · simp only [hi, hj, ↓reduceDIte]
      rw [Set.inter_comm]
      exact hright_inter_left _ (Finset.mem_filter.mp (eR ⟨j.1, hj⟩).2).2
    · exfalso; exact hij (Fin.ext (by omega))
  have hR_left_geo : ∀ p q : ↥R_left.region,
      geodesicDist R_left.region p q =
        geodesicDist R.region ⟨p.1, hR_left_sub p.2⟩ ⟨q.1, hR_left_sub q.2⟩ := by
    let BR : Set ℂ := ⋃ v : RN,
      (R.edgeSide ((R.graph_adj_iff v.1 τ).mpr (Or.inr (Finset.mem_filter.mp v.2).2))).region
    have hBR_closed : IsClosed BR :=
      isClosed_iUnion_of_finite fun v ↦ (R.edgeSide _).isCompact_region.isClosed
    have hunion : R_left.region ∪ BR = R.region := by
      apply Set.Subset.antisymm
      · exact Set.union_subset hR_left_sub (Set.iUnion_subset fun _ ↦ R.edgeSide_subset _)
      · intro z hz
        rw [← hcov, Set.mem_iUnion] at hz
        obtain ⟨i, hzi⟩ := hz
        dsimp only [child] at hzi
        by_cases hi : i.1 < RN.card
        · simp only [hi, ↓reduceDIte] at hzi
          exact Or.inr (Set.mem_iUnion.mpr ⟨eR ⟨i.1, hi⟩, hzi⟩)
        · simp only [hi, ↓reduceDIte] at hzi
          exact Or.inl hzi
    have hRB_inter : R_left.region ∩ BR ⊆ ℓ := by
      rintro z ⟨hzL, hzB⟩
      obtain ⟨v, hzv⟩ := Set.mem_iUnion.mp hzB
      have hv : R.rightAdj τ v.1 := (Finset.mem_filter.mp v.2).2
      have hadj : R.graph.Adj v.1 τ := (R.graph_adj_iff v.1 τ).mpr (Or.inr hv)
      have hz_symm : z ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_induceSubtree] at hzL
        rw [R.region_edgeSide]
        obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hzL
        exact Set.mem_iUnion₂.mpr ⟨w, insert_leftSideVerts_subset_tau_side R hv hw, hzw⟩
      have hport : z ∈ R.portal τ v.1 := by
        rw [R.portal_comm]; exact (R.edgeSide_inter hadj).subset ⟨hzv, hz_symm⟩
      exact R.portal_subset_chord_right hv hport
    have hℓ_sub : ℓ ⊆ R_left.region := by
      rw [R.region_induceSubtree]
      intro z hz
      exact Set.mem_iUnion₂.mpr ⟨τ, Set.mem_insert _ _,
        (R.trap τ).chord_subset_toSet (Set.right_mem_Icc.mpr (R.trap τ).hx.le) hz⟩
    exact geodesicDist_eq_of_convex_separator R_left.isCompact_region.isClosed hBR_closed
      hunion hRB_inter ((R.trap τ).convex_chord _) hℓ_sub
      R_left.intrinsicEDist_ne_top R.intrinsicEDist_ne_top R.exists_geodesicCurve
  obtain ⟨hdisj, hsep⟩ := strict_disjoint_and_separates child hcov hinter
  refine ⟨⟨τ, (R.trap τ).xR, Set.right_mem_Icc.mpr (R.trap τ).hx.le, RN.card + 1, by omega,
    child, hchild_sub, ?_, hdisj, ?_, hsep⟩⟩
  · intro i
    by_cases hi : i.1 < RN.card
    · have hv : R.rightAdj τ (eR ⟨i.1, hi⟩).1 := (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).2
      exact geodesicDist_eq_of_region_eq (by simp [child, hi]) _ _
        (R.geodesicDist_edgeSide ((R.graph_adj_iff _ τ).mpr (Or.inr hv)))
    · exact geodesicDist_eq_of_region_eq (by simp [child, hi]) _ _ hR_left_geo
  · intro i T hT
    dsimp only [child] at hT
    by_cases hi : i.1 < RN.card
    · simp only [hi, ↓reduceDIte] at hT
      let v := (eR ⟨i.1, hi⟩).1
      have hv : R.rightAdj τ v := (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).2
      refine hbranch_small v hv T fun p hp ↦ ?_
      obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
      refine ⟨hpS, ?_⟩
      have hadj : R.graph.Adj v τ := (R.graph_adj_iff v τ).mpr (Or.inr hv)
      have hcomp := tree_deleteEdge_components R.isTree_graph hadj.symm
      have hmem : owner p ∈ {w | (R.graph.deleteEdges {s(τ, v)}).Reachable τ w} ∪
          {w | (R.graph.deleteEdges {s(τ, v)}).Reachable v w} :=
        hcomp.2.1.symm ▸ Set.mem_univ _
      refine hmem.resolve_left fun hτ ↦ hp_notℓ ?_
      have hp_symm : p.1 ∈ (R.edgeSide hadj.symm).region := by
        rw [R.region_edgeSide]
        exact Set.mem_iUnion₂.mpr ⟨owner p, hτ, howner p⟩
      have hport : p.1 ∈ R.portal τ v := by
        rw [R.portal_comm]; exact (R.edgeSide_inter hadj).subset ⟨hp_in, hp_symm⟩
      exact R.portal_subset_chord_right hv hport
    · simp only [hi, ↓reduceDIte] at hT
      refine hleft_small T fun p hp ↦ ?_
      obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
      refine ⟨hpS, ?_, hp_notℓ⟩
      have hmem : owner p ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
        (R.left_union_self_union_right τ).symm ▸ Set.mem_univ _
      rcases hmem with (hwL | hτ) | hwR
      · exact Set.mem_insert_of_mem _ hwL
      · exact Set.mem_insert_iff.mpr (Or.inl hτ)
      · exfalso; apply hp_notℓ
        obtain ⟨v, hv, hwv⟩ := (R.mem_rightSideVerts_iff τ (owner p)).mp hwR
        have hadj : R.graph.Adj v τ := (R.graph_adj_iff v τ).mpr (Or.inr hv)
        have hsymm : R.graph.deleteEdges {s(v, τ)} = R.graph.deleteEdges {s(τ, v)} := by
          rw [Sym2.eq_swap]
        have hp_v : p.1 ∈ (R.edgeSide hadj).region := by
          rw [R.region_edgeSide]
          exact Set.mem_iUnion₂.mpr ⟨owner p, hsymm ▸ hwv, howner p⟩
        have hp_symm : p.1 ∈ (R.edgeSide hadj.symm).region := by
          rw [R.region_induceSubtree] at hp_in
          rw [R.region_edgeSide]
          obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hp_in
          exact Set.mem_iUnion₂.mpr ⟨w, insert_leftSideVerts_subset_tau_side R hv hw, hzw⟩
        have hport : p.1 ∈ R.portal τ v := by
          rw [R.portal_comm]; exact (R.edgeSide_inter hadj).subset ⟨hp_v, hp_symm⟩
        exact R.portal_subset_chord_right hv hport

end BalancedCutCore

/-! ### 2. Main Theorem: Existence of a Balanced Vertical Chord Cut -/

section MainTheorem

/-- **Bose's Balanced Vertical Chord Cutting Theorem**: every `TrapTreeRegion` `R` with a finite
point set `S` of size `≥ 2` admits a balanced vertical chord cut into at most `3` geodesically
convex child `TrapTreeRegion`s each holding at most `2 * S.card / 3` strict points. -/
theorem TrapTreeRegion.exists_balancedChordCut (R : TrapTreeRegion)
    (S : Finset ↥R.region) (hS : 2 ≤ S.card) :
    Nonempty (BalancedChordCut R S) := by
  classical
  have hex_owner : ∀ p : ↥R.region, ∃ v : R.V, p.1 ∈ (R.trap v).toSet := fun p ↦
    (R.mem_region_iff p.1).mp p.2
  choose owner howner using hex_owner
  let wt : R.V → ℕ := fun v ↦ (S.filter fun p ↦ owner p = v).card
  have hsum_wt : ∑ v : R.V, wt v = S.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := owner) (s := S) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    exact this.symm
  obtain ⟨τ, hcent⟩ := exists_tree_centroid R.isTree_graph wt
  let branchS : R.V → Finset ↥R.region := fun u ↦
    S.filter fun p ↦ (R.graph.deleteEdges {s(τ, u)}).Reachable u (owner p)
  have hbranch_card_eq : ∀ u : R.V,
      (branchS u).card =
        ∑ w ∈ Finset.univ.filter (fun w ↦ (R.graph.deleteEdges {s(τ, u)}).Reachable u w), wt w := by
    intro u
    have h1 := Finset.card_eq_sum_card_fiberwise (f := owner) (s := branchS u)
      (t := Finset.univ.filter fun w ↦ (R.graph.deleteEdges {s(τ, u)}).Reachable u w)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    rw [h1]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    congr 1; ext p
    simp only [branchS, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
    · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, (Finset.mem_filter.mp hw).2⟩, rfl⟩
  have hcent_le : ∀ u : R.V, R.graph.Adj τ u → (branchS u).card ≤ S.card / 2 := by
    intro u hadj
    rw [hbranch_card_eq u, ← hsum_wt]
    exact hcent u hadj _ fun w ↦ by simp
  -- Case 1: Some neighbor `u` of `τ` has `S.card ≤ 3 * (branchS u).card`.
  by_cases hheavy : ∃ u : R.V, R.graph.Adj τ u ∧ S.card ≤ 3 * (branchS u).card
  · obtain ⟨u, hadj, hge⟩ := hheavy
    let xℓ : ℝ := if R.rightAdj u τ then (R.trap τ).xL else (R.trap τ).xR
    have hxℓ : xℓ ∈ Set.Icc (R.trap τ).xL (R.trap τ).xR := by
      dsimp only [xℓ]; split_ifs
      · exact Set.left_mem_Icc.mpr (R.trap τ).hx.le
      · exact Set.right_mem_Icc.mpr (R.trap τ).hx.le
    have hport_sub : R.portal u τ ⊆ (R.trap τ).chord xℓ := by
      rcases (R.graph_adj_iff τ u).mp hadj with hr | hl
      · have hnot : ¬ R.rightAdj u τ := R.rightAdj_asymm hr
        simp only [xℓ, hnot, ↓reduceIte]
        rw [R.portal_comm]
        exact R.portal_subset_chord_right hr
      · simp only [xℓ, hl, ↓reduceIte]
        exact R.portal_subset_chord_left hl
    let child : Fin 2 → TrapTreeRegion := fun i ↦
      if i.1 = 0 then R.edgeSide hadj.symm else R.edgeSide hadj
    have hsub : ∀ i, (child i).region ⊆ R.region := fun i ↦ by
      dsimp only [child]; split_ifs <;> exact R.edgeSide_subset _
    have hcov : (⋃ i, (child i).region) = R.region := by
      have : (⋃ i : Fin 2, (child i).region) =
          (R.edgeSide hadj.symm).region ∪ (R.edgeSide hadj).region := by
        ext z; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two, child]; simp
      rw [this, R.edgeSide_union hadj.symm]
    have hinter : ∀ i j, i ≠ j → (child i).region ∩ (child j).region ⊆ (R.trap τ).chord xℓ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [child, ↓reduceIte, Nat.one_ne_zero, R.edgeSide_inter]
        exact hport_sub
      · simp only [child, ↓reduceIte, Nat.one_ne_zero, R.edgeSide_inter]
        rw [R.portal_comm]
        exact hport_sub
      · exact (hij rfl).elim
    obtain ⟨hdisj, hsep⟩ := strict_disjoint_and_separates child hcov hinter
    refine ⟨⟨τ, xℓ, hxℓ, 2, by omega, child, hsub, ?_, hdisj, ?_, hsep⟩⟩
    · intro i
      fin_cases i
      · exact geodesicDist_eq_of_region_eq (by simp [child]) _ _
          (R.geodesicDist_edgeSide hadj.symm)
      · exact geodesicDist_eq_of_region_eq (by simp [child]) _ _
          (R.geodesicDist_edgeSide hadj)
    · intro i T hT
      have hcomp := tree_deleteEdge_components R.isTree_graph hadj
      fin_cases i
      · simp only [child, ↓reduceIte] at hT
        have hsubT : T ⊆ branchS u := by
          intro p hp
          obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
          have hmem : owner p ∈ {w | (R.graph.deleteEdges {s(τ, u)}).Reachable τ w} ∪
              {w | (R.graph.deleteEdges {s(τ, u)}).Reachable u w} :=
            hcomp.2.1.symm ▸ Set.mem_univ _
          refine hmem.resolve_left fun hτ ↦ hp_notℓ ?_
          have hp_τ : p.1 ∈ (R.edgeSide hadj).region := by
            rw [R.region_edgeSide]
            exact Set.mem_iUnion₂.mpr ⟨owner p, hτ, howner p⟩
          exact hport_sub ((R.edgeSide_inter hadj.symm).subset ⟨hp_in, hp_τ⟩)
        have h1 := (Finset.card_le_card hsubT).trans (hcent_le u hadj)
        omega
      · simp only [child, Nat.one_ne_zero, ↓reduceIte] at hT
        have hsubT : T ⊆ S \ branchS u := by
          intro p hp
          obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
          refine Finset.mem_sdiff.mpr ⟨hpS, ?_⟩
          intro hbr
          have hu_r := (Finset.mem_filter.mp hbr).2
          have hsymm : R.graph.deleteEdges {s(u, τ)} = R.graph.deleteEdges {s(τ, u)} := by
            rw [Sym2.eq_swap]
          have hp_u : p.1 ∈ (R.edgeSide hadj.symm).region := by
            rw [R.region_edgeSide]
            exact Set.mem_iUnion₂.mpr ⟨owner p, hsymm ▸ hu_r, howner p⟩
          exact hp_notℓ (hport_sub ((R.edgeSide_inter hadj.symm).subset ⟨hp_u, hp_in⟩))
        have hle : T.card ≤ (S \ branchS u).card := Finset.card_le_card hsubT
        have hsdiff : (S \ branchS u).card = S.card - (branchS u).card :=
          Finset.card_sdiff_of_subset (Finset.filter_subset _ S)
        omega
  -- Case 2: Every neighbor `u` of `τ` has `3 * (branchS u).card < S.card`.
  push Not at hheavy
  have hbranch_lt : ∀ u : R.V, R.graph.Adj τ u → 3 * (branchS u).card < S.card := hheavy
  have hbranch_le_23 : ∀ u : R.V, R.graph.Adj τ u → (branchS u).card ≤ 2 * S.card / 3 := by
    intro u hadj; have := hbranch_lt u hadj; omega
  let S_L : Finset ↥R.region := S.filter fun p ↦ owner p ∈ R.leftSideVerts τ
  let S_R : Finset ↥R.region := S.filter fun p ↦ owner p ∈ R.rightSideVerts τ
  let S_τL : Finset ↥R.region := S.filter fun p ↦ owner p = τ ∧ p.1.re = (R.trap τ).xL
  let S_τR : Finset ↥R.region := S.filter fun p ↦ owner p = τ ∧ p.1.re = (R.trap τ).xR
  let S_mid : Finset ↥R.region := S.filter fun p ↦
    owner p = τ ∧ (R.trap τ).xL < p.1.re ∧ p.1.re < (R.trap τ).xR
  -- Subcase 2a: `2 * S.card / 3 < S_L.card + S_τL.card` → cut at `xL`.
  by_cases hcutL : 2 * S.card / 3 < S_L.card + S_τL.card
  · apply build_left_boundary_cut R S owner howner τ
    · intro u hu T hT
      have hsymm : R.graph.deleteEdges {s(u, τ)} = R.graph.deleteEdges {s(τ, u)} := by
        rw [Sym2.eq_swap]
      have hsub : T ⊆ branchS u := fun p hp ↦ by
        obtain ⟨hpS, hreach⟩ := hT p hp
        exact Finset.mem_filter.mpr ⟨hpS, hsymm ▸ hreach⟩
      exact (Finset.card_le_card hsub).trans
        (hbranch_le_23 u ((R.graph_adj_iff τ u).mpr (Or.inr hu)))
    · intro T hT
      have hdisj1 : Disjoint S_L S_τL := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2.1
        exact R.not_mem_leftSideVerts_self τ (h2 ▸ h1)
      have hsub : T ⊆ S \ (S_L ∪ S_τL) := by
        intro p hp
        obtain ⟨hpS, hmem, hnotℓ⟩ := hT p hp
        refine Finset.mem_sdiff.mpr ⟨hpS, ?_⟩
        rw [Finset.mem_union]; rintro (hpL | hpτL)
        · have hL := (Finset.mem_filter.mp hpL).2
          rcases hmem with hτ | hR
          · exact R.not_mem_leftSideVerts_self τ (hτ ▸ hL)
          · exact Set.disjoint_left.mp (R.leftSideVerts_disjoint_rightSideVerts τ) hL hR
        · obtain ⟨hτ, hre⟩ := (Finset.mem_filter.mp hpτL).2
          have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
          exact hnotℓ ((ClosedVertTrap.mem_chord_iff (R.trap τ) (R.trap τ).xL p.1).mpr
            ⟨hre, hre ▸ hz.2.2.1, hre ▸ hz.2.2.2⟩)
      have hle := Finset.card_le_card hsub
      have hsdiff : (S \ (S_L ∪ S_τL)).card = S.card - (S_L ∪ S_τL).card :=
        Finset.card_sdiff_of_subset
          (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
      rw [hsdiff, Finset.card_union_of_disjoint hdisj1] at hle
      omega
  -- Subcase 2b: `2 * S.card / 3 < S_R.card + S_τR.card` → cut at `xR`.
  by_cases hcutR : 2 * S.card / 3 < S_R.card + S_τR.card
  · apply build_right_boundary_cut R S owner howner τ
    · intro v hv T hT
      have hsub : T ⊆ branchS v := fun p hp ↦ by
        obtain ⟨hpS, hreach⟩ := hT p hp
        exact Finset.mem_filter.mpr ⟨hpS, hreach⟩
      exact (Finset.card_le_card hsub).trans
        (hbranch_le_23 v ((R.graph_adj_iff τ v).mpr (Or.inl hv)))
    · intro T hT
      have hdisj1 : Disjoint S_R S_τR := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2.1
        exact R.not_mem_rightSideVerts_self τ (h2 ▸ h1)
      have hsub : T ⊆ S \ (S_R ∪ S_τR) := by
        intro p hp
        obtain ⟨hpS, hmem, hnotℓ⟩ := hT p hp
        refine Finset.mem_sdiff.mpr ⟨hpS, ?_⟩
        rw [Finset.mem_union]; rintro (hpR | hpτR)
        · have hR := (Finset.mem_filter.mp hpR).2
          rcases hmem with hτ | hL
          · exact R.not_mem_rightSideVerts_self τ (hτ ▸ hR)
          · exact Set.disjoint_left.mp (R.leftSideVerts_disjoint_rightSideVerts τ) hL hR
        · obtain ⟨hτ, hre⟩ := (Finset.mem_filter.mp hpτR).2
          have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
          exact hnotℓ ((ClosedVertTrap.mem_chord_iff (R.trap τ) (R.trap τ).xR p.1).mpr
            ⟨hre, hre ▸ hz.2.2.1, hre ▸ hz.2.2.2⟩)
      have hle := Finset.card_le_card hsub
      have hsdiff : (S \ (S_R ∪ S_τR)).card = S.card - (S_R ∪ S_τR).card :=
        Finset.card_sdiff_of_subset
          (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
      rw [hsdiff, Finset.card_union_of_disjoint hdisj1] at hle
      omega
  -- Subcase 2c: Both sides `≤ 2n/3` → split `τ` at `xCut ∈ (xL, xR)`.
  push Not at hcutL hcutR
  let leftStrict : ℝ → Finset ↥R.region := fun x ↦
    S.filter fun p ↦ owner p ∈ R.leftSideVerts τ ∨ (owner p = τ ∧ p.1.re < x)
  let rightStrict : ℝ → Finset ↥R.region := fun x ↦
    S.filter fun p ↦ owner p ∈ R.rightSideVerts τ ∨ (owner p = τ ∧ x < p.1.re)
  -- Helper: given `xCut ∈ (xL, xR)` with both strict counts `≤ 2n/3`, build the 2-child cut!
  have hbuild_interior : ∀ (xCut : ℝ) (hxL : (R.trap τ).xL < xCut) (hxR : xCut < (R.trap τ).xR),
      (leftStrict xCut).card ≤ 2 * S.card / 3 →
      (rightStrict xCut).card ≤ 2 * S.card / 3 →
      Nonempty (BalancedChordCut R S) := by
    intro xCut hxL hxR hL_le hR_le
    let child : Fin 2 → TrapTreeRegion := fun i ↦
      if i.1 = 0 then R.splitTrapLeft τ xCut hxL hxR else R.splitTrapRight τ xCut hxL hxR
    have hsub : ∀ i, (child i).region ⊆ R.region := fun i ↦ by
      dsimp only [child]; split_ifs
      · exact R.splitTrapLeft_subset τ xCut hxL hxR
      · exact R.splitTrapRight_subset τ xCut hxL hxR
    have hcov : (⋃ i, (child i).region) = R.region := by
      have : (⋃ i : Fin 2, (child i).region) =
          (R.splitTrapLeft τ xCut hxL hxR).region ∪ (R.splitTrapRight τ xCut hxL hxR).region := by
        ext z; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_two, child]; simp
      rw [this, R.splitTrap_union]
    have hinter : ∀ i j, i ≠ j → (child i).region ∩ (child j).region ⊆ (R.trap τ).chord xCut := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [child, ↓reduceIte, Nat.one_ne_zero, R.splitTrap_inter]
        exact Set.Subset.rfl
      · simp only [child, ↓reduceIte, Nat.one_ne_zero, Set.inter_comm, R.splitTrap_inter]
        exact Set.Subset.rfl
      · exact (hij rfl).elim
    obtain ⟨hdisj, hsep⟩ := strict_disjoint_and_separates child hcov hinter
    refine ⟨⟨τ, xCut, ⟨hxL.le, hxR.le⟩, 2, by omega, child, hsub, ?_, hdisj, ?_, hsep⟩⟩
    · intro i
      fin_cases i
      · exact geodesicDist_eq_of_region_eq (by simp [child]) _ _
          (R.geodesicDist_splitTrapLeft τ xCut hxL hxR)
      · exact geodesicDist_eq_of_region_eq (by simp [child]) _ _
          (R.geodesicDist_splitTrapRight τ xCut hxL hxR)
    · intro i T hT
      fin_cases i
      · simp only [child, ↓reduceIte] at hT
        have hsubT : T ⊆ leftStrict xCut := by
          intro p hp
          obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
          have hmem : owner p ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
            (R.left_union_self_union_right τ).symm ▸ Set.mem_univ _
          rcases hmem with (hwL | hτ) | hwR
          · exact Or.inl hwL
          · right; refine ⟨hτ, ?_⟩
            by_contra hge; push Not at hge
            have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
            have hp_R : p.1 ∈ (R.splitTrapRight τ xCut hxL hxR).region := by
              rw [R.region_splitTrapRight]
              left
              rw [ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.splitRight_xL,
                ClosedVertTrap.splitRight_xR, ClosedVertTrap.splitRight_yBot,
                ClosedVertTrap.splitRight_yTop]
              exact ⟨hge, hz.2.1, hz.2.2.1, hz.2.2.2⟩
            exact hp_notℓ ((R.splitTrap_inter τ xCut hxL hxR).subset ⟨hp_in, hp_R⟩)
          · exfalso; apply hp_notℓ
            have hp_R : p.1 ∈ (R.splitTrapRight τ xCut hxL hxR).region := by
              rw [R.region_splitTrapRight]
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨owner p, hwR, howner p⟩)
            exact (R.splitTrap_inter τ xCut hxL hxR).subset ⟨hp_in, hp_R⟩
        exact (Finset.card_le_card hsubT).trans hL_le
      · simp only [child, Nat.one_ne_zero, ↓reduceIte] at hT
        have hsubT : T ⊆ rightStrict xCut := by
          intro p hp
          obtain ⟨hpS, hp_in, hp_notℓ⟩ := hT p hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
          have hmem : owner p ∈ R.leftSideVerts τ ∪ {τ} ∪ R.rightSideVerts τ :=
            (R.left_union_self_union_right τ).symm ▸ Set.mem_univ _
          rcases hmem with (hwL | hτ) | hwR
          · exfalso; apply hp_notℓ
            have hp_L : p.1 ∈ (R.splitTrapLeft τ xCut hxL hxR).region := by
              rw [R.region_splitTrapLeft]
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨owner p, hwL, howner p⟩)
            exact (R.splitTrap_inter τ xCut hxL hxR).subset ⟨hp_L, hp_in⟩
          · right; refine ⟨hτ, ?_⟩
            by_contra hle; push Not at hle
            have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
            have hp_L : p.1 ∈ (R.splitTrapLeft τ xCut hxL hxR).region := by
              rw [R.region_splitTrapLeft]
              left
              rw [ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.splitLeft_xL,
                ClosedVertTrap.splitLeft_xR, ClosedVertTrap.splitLeft_yBot,
                ClosedVertTrap.splitLeft_yTop]
              exact ⟨hz.1, hle, hz.2.2.1, hz.2.2.2⟩
            exact hp_notℓ ((R.splitTrap_inter τ xCut hxL hxR).subset ⟨hp_L, hp_in⟩)
          · exact Or.inl hwR
        exact (Finset.card_le_card hsubT).trans hR_le
  -- Choose `xCut ∈ (xL, xR)`!
  by_cases hmid : S_mid.Nonempty
  · let xs : Finset ℝ := S_mid.image fun p ↦ p.1.re
    have hxs_ne : xs.Nonempty := hmid.image _
    have hxs_mem : ∀ x ∈ xs, (R.trap τ).xL < x ∧ x < (R.trap τ).xR := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2.2
    let xMin := xs.min' hxs_ne
    have hxMin_le : (leftStrict xMin).card ≤ 2 * S.card / 3 := by
      have hsub : leftStrict xMin ⊆ S_L ∪ S_τL := by
        intro p hp
        obtain ⟨hpS, hcond⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_union]
        rcases hcond with hL | ⟨hτ, hlt⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hpS, hL⟩)
        · right
          have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
          have hre_eq : p.1.re = (R.trap τ).xL := by
            by_contra hne
            have hgt : (R.trap τ).xL < p.1.re := lt_of_le_of_ne hz.1 (Ne.symm hne)
            have hltR : p.1.re < (R.trap τ).xR :=
              hlt.trans (hxs_mem xMin (Finset.min'_mem xs hxs_ne)).2
            have hpin : p.1.re ∈ xs :=
              Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hτ, hgt, hltR⟩, rfl⟩
            exact not_lt.mpr (Finset.min'_le xs p.1.re hpin) hlt
          exact Finset.mem_filter.mpr ⟨hpS, hτ, hre_eq⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S_L S_τL).trans hcutL)
    let good : Finset ℝ := xs.filter fun x ↦ (leftStrict x).card ≤ 2 * S.card / 3
    have hgood_ne : good.Nonempty :=
      ⟨xMin, Finset.mem_filter.mpr ⟨Finset.min'_mem xs hxs_ne, hxMin_le⟩⟩
    let xCut := good.max' hgood_ne
    have hxCut_good : xCut ∈ good := Finset.max'_mem good hgood_ne
    have hxCut_xs : xCut ∈ xs := (Finset.mem_filter.mp hxCut_good).1
    have hxCut_L : (leftStrict xCut).card ≤ 2 * S.card / 3 := (Finset.mem_filter.mp hxCut_good).2
    have hxCut_R : (rightStrict xCut).card ≤ 2 * S.card / 3 := by
      let above : Finset ℝ := xs.filter fun x ↦ xCut < x
      by_cases habove : above.Nonempty
      · let xNext := above.min' habove
        have hxNext_ab : xNext ∈ above := Finset.min'_mem above habove
        have hxNext_xs : xNext ∈ xs := (Finset.mem_filter.mp hxNext_ab).1
        have hxNext_gt : xCut < xNext := (Finset.mem_filter.mp hxNext_ab).2
        have hxNext_not_good : ¬ (leftStrict xNext).card ≤ 2 * S.card / 3 := fun hle ↦
          not_lt.mpr (Finset.le_max' good xNext (Finset.mem_filter.mpr ⟨hxNext_xs, hle⟩)) hxNext_gt
        -- `leftStrict xNext` and `rightStrict xCut` are disjoint subsets of `S`!
        have hdisj_lr : Disjoint (leftStrict xNext) (rightStrict xCut) := by
          rw [Finset.disjoint_left]
          intro p hpL hpR
          have h1 := (Finset.mem_filter.mp hpL).2
          have h2 := (Finset.mem_filter.mp hpR).2
          rcases h1 with h1L | ⟨h1τ, h1lt⟩ <;> rcases h2 with h2R | ⟨h2τ, h2gt⟩
          · exact Set.disjoint_left.mp (R.leftSideVerts_disjoint_rightSideVerts τ) h1L h2R
          · exact R.not_mem_leftSideVerts_self τ (h2τ ▸ h1L)
          · exact R.not_mem_rightSideVerts_self τ (h1τ ▸ h2R)
          · have hltR : p.1.re < (R.trap τ).xR := h1lt.trans (hxs_mem xNext hxNext_xs).2
            have hgtL : (R.trap τ).xL < p.1.re := (hxs_mem xCut hxCut_xs).1.trans h2gt
            have hpS := (Finset.mem_filter.mp hpL).1
            have hp_ab : p.1.re ∈ above := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, h1τ, hgtL, hltR⟩, rfl⟩, h2gt⟩
            exact not_lt.mpr (Finset.min'_le above p.1.re hp_ab) h1lt
        have hsum_le : (leftStrict xNext).card + (rightStrict xCut).card ≤ S.card := by
          rw [← Finset.card_union_of_disjoint hdisj_lr]
          exact Finset.card_le_card
            (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
        omega
      · have hsub : rightStrict xCut ⊆ S_R ∪ S_τR := by
          intro p hp
          obtain ⟨hpS, hcond⟩ := Finset.mem_filter.mp hp
          rw [Finset.mem_union]
          rcases hcond with hR | ⟨hτ, hgt⟩
          · exact Or.inl (Finset.mem_filter.mpr ⟨hpS, hR⟩)
          · right
            have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
            have hre_eq : p.1.re = (R.trap τ).xR := by
              by_contra hne
              have hltR : p.1.re < (R.trap τ).xR := lt_of_le_of_ne hz.2.1 hne
              have hgtL : (R.trap τ).xL < p.1.re := (hxs_mem xCut hxCut_xs).1.trans hgt
              exact habove ⟨p.1.re, Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hτ, hgtL, hltR⟩, rfl⟩, hgt⟩⟩
            exact Finset.mem_filter.mpr ⟨hpS, hτ, hre_eq⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S_R S_τR).trans hcutR)
    exact hbuild_interior xCut (hxs_mem xCut hxCut_xs).1 (hxs_mem xCut hxCut_xs).2 hxCut_L hxCut_R
  · let xMid := ((R.trap τ).xL + (R.trap τ).xR) / 2
    have hxL : (R.trap τ).xL < xMid := by dsimp only [xMid]; linarith [(R.trap τ).hx]
    have hxR : xMid < (R.trap τ).xR := by dsimp only [xMid]; linarith [(R.trap τ).hx]
    have hL_le : (leftStrict xMid).card ≤ 2 * S.card / 3 := by
      have hsub : leftStrict xMid ⊆ S_L ∪ S_τL := by
        intro p hp
        obtain ⟨hpS, hcond⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_union]
        rcases hcond with hL | ⟨hτ, hlt⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hpS, hL⟩)
        · right
          have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
          have hre_eq : p.1.re = (R.trap τ).xL := by
            by_contra hne
            have hgt : (R.trap τ).xL < p.1.re := lt_of_le_of_ne hz.1 (Ne.symm hne)
            exact hmid ⟨p, Finset.mem_filter.mpr ⟨hpS, hτ, hgt, hlt.trans hxR⟩⟩
          exact Finset.mem_filter.mpr ⟨hpS, hτ, hre_eq⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S_L S_τL).trans hcutL)
    have hR_le : (rightStrict xMid).card ≤ 2 * S.card / 3 := by
      have hsub : rightStrict xMid ⊆ S_R ∪ S_τR := by
        intro p hp
        obtain ⟨hpS, hcond⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_union]
        rcases hcond with hR | ⟨hτ, hgt⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hpS, hR⟩)
        · right
          have hz := (ClosedVertTrap.mem_toSet_iff (R.trap τ) p.1).mp (hτ ▸ howner p)
          have hre_eq : p.1.re = (R.trap τ).xR := by
            by_contra hne
            have hlt : p.1.re < (R.trap τ).xR := lt_of_le_of_ne hz.2.1 hne
            exact hmid ⟨p, Finset.mem_filter.mpr ⟨hpS, hτ, hxL.trans hgt, hlt⟩⟩
          exact Finset.mem_filter.mpr ⟨hpS, hτ, hre_eq⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S_R S_τR).trans hcutR)
    exact hbuild_interior xMid hxL hxR hL_le hR_le

end MainTheorem

end Papers.arxiv_2103_05931
