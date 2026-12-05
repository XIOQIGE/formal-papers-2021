module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.SiAntimatchingDP

import Mathlib.Data.Finset.Max

/-!
# Soundness and Exact Optimality of the Repaired Si-Antimatching DP (Theorem 2.3)

This module proves exactness (`thmdp_repaired`) of the repaired dynamic program `siDPOpt` defined
in `Papers.arxiv_2107_08292.SiAntimatchingDP` for Section 2.2 (Theorem 2.3 / `thmdp`,
`main.tex:375-385`) of *Anti Tai Mapping for Unordered Labeled Trees* (`arXiv:2107.08292`):

- `exists_siAntimatching_eq_siDPAux` and `siDPOpt_le_maxWeightSiAntimatching`: every DP entry is
  realized by a valid si-antimatching in the corresponding pair of subtrees.
- `mappingWeight_le_siDPOpt`: every si-antimatching has weight at most `siDPOpt`, proved by
  strong induction on `|τ(u)| + |τ(v)|` using `decomposition_theorem_strong` and Lemma 2.4.
- `thmdp_repaired`: `maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w = siDPOpt hT₁ r₁ hT₂ r₂ w`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-! ### Soundness and Exact Optimality of the Repaired DP (Theorem 2.3 Repaired) -/

section RepairedDPProof

variable {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
  [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
  {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

private theorem pairwiseDisjoint_sideChildren_of_proj {V α : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r u u' x : V}
    (huu' : StrictAncestor hT r u u')
    (hx : x ∈ pathIntervalFinset hT r u (hT.treeParent r u'))
    (proj : α → V) (f : V → Finset α)
    (hf : ∀ y, ∀ p ∈ f y, hT.IsAncestor r y (proj p)) :
    Set.PairwiseDisjoint (sideChildrenFin hT r u u' x : Set V) f := by
  intro y₁ hy₁ y₂ hy₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  exact not_comparable_sideChild_sectors hT huu' hx hx hy₁ hy₂ hne
    (hf y₁ p hp₁) (hf y₂ p hp₂) (treeComparable_refl hT r (proj p))

private theorem pairwiseDisjoint_sideChildren_biUnion_of_proj {V α : Type*} [Fintype V]
    [DecidableEq α] {T : SimpleGraph V} (hT : T.IsTree) {r u u' : V}
    (huu' : StrictAncestor hT r u u') (proj : α → V) (f : V → Finset α)
    (hf : ∀ y, ∀ p ∈ f y, hT.IsAncestor r y (proj p)) :
    Set.PairwiseDisjoint (pathIntervalFinset hT r u (hT.treeParent r u') : Set V)
      (fun x ↦ (sideChildrenFin hT r u u' x).biUnion f) := by
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [Finset.mem_biUnion] at hp₁ hp₂
  obtain ⟨y₁, hy₁, hp₁⟩ := hp₁
  obtain ⟨y₂, hy₂, hp₂⟩ := hp₂
  have hyne : y₁ ≠ y₂ := by
    rintro rfl
    exact hne (((mem_sideChildrenFin_iff hT).mp hy₁).1.unique_parent
      ((mem_sideChildrenFin_iff hT).mp hy₂).1)
  exact not_comparable_sideChild_sectors hT huu' hx₁ hx₂ hy₁ hy₂ hyne
    (hf y₁ p hp₁) (hf y₂ p hp₂) (treeComparable_refl hT r (proj p))

omit [IsOrderedAddMonoid R] in
/-- Every value `siDPAux hT₁ r₁ hT₂ r₂ w side u v` is achieved by a valid si-antimatching
contained in `τ(u) × τ(v)`. -/
theorem exists_siAntimatching_eq_siDPAux (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) :
    ∀ (side : Bool) (u : V₁) (v : V₂),
      ∃ M : Finset (V₁ × V₂),
        IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, hT₁.IsAncestor r₁ u p.1 ∧ hT₂.IsAncestor r₂ v p.2) ∧
        mappingWeight w M = siDPAux hT₁ r₁ hT₂ r₂ w side u v := by
  classical
  suffices h : ∀ n (side : Bool) (u : V₁) (v : V₂),
      (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card = n →
      ∃ M : Finset (V₁ × V₂),
        IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂)) ∧
        (∀ p ∈ M, hT₁.IsAncestor r₁ u p.1 ∧ hT₂.IsAncestor r₂ v p.2) ∧
        mappingWeight w M = siDPAux hT₁ r₁ hT₂ r₂ w side u v by
    intro side u v
    exact h _ side u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro side u v hn
    cases side with
    | false =>
      rw [siDPAux_false_eq]
      let g1 : V₁ × V₂ → R := fun p ↦
        siDPAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
          ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
            ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
              alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2
      set b1 := maxFinset (strictSectorFinset hT₁ r₁ u ×ˢ sectorFinset hT₂ r₂ v) g1
      set b2 := maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v'
      rcases le_total b1 b2 with hle | hle
      · rw [max_eq_right hle]
        have hv : (sectorFinset hT₂ r₂ v).Nonempty :=
          ⟨v, (mem_sectorFinset_iff hT₂).mpr (hT₂.isAncestor_refl r₂ v)⟩
        obtain ⟨v', hv', heq⟩ := exists_mem_maxFinset_eq hv
          (fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v')
        obtain ⟨M, hM, hMsub, hMw⟩ := exists_siAntimatching_alphaMax₁ hT₁ r₁ hT₂ r₂ w
          ((mem_sectorFinset_iff hT₂).mp hv')
        refine ⟨M, hM, fun p hp ↦ ⟨(hMsub p hp).1, ((mem_pathIntervalFinset_iff hT₂).mp
          (hMsub p hp).2).1⟩, hMw.trans heq⟩
      · rw [max_eq_left hle]
        by_cases hne : (strictSectorFinset hT₁ r₁ u ×ˢ sectorFinset hT₂ r₂ v).Nonempty
        · obtain ⟨⟨u', v'⟩, hmem, heq⟩ := exists_mem_maxFinset_eq hne g1
          rw [Finset.mem_product, mem_strictSectorFinset_iff, mem_sectorFinset_iff] at hmem
          dsimp only at hmem
          obtain ⟨huu', hvv'⟩ := hmem
          have hlt : (sectorFinset hT₁ r₁ u').card + (sectorFinset hT₂ r₂ v').card < n := by
            have h1 := card_sectorFinset_lt_of_strictAncestor hT₁ huu'
            have h2 := card_sectorFinset_le_of_isAncestor hT₂ hvv'
            omega
          obtain ⟨F, hF, hFsub, hFw⟩ := ih _ hlt true u' v' rfl
          let P := pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ u')
          let childM : V₁ → Finset (V₁ × V₂) := fun y ↦
            Classical.choose (exists_siAntimatching_alphaMax₁ hT₁ r₁ hT₂ r₂ w hvv' (x := y))
          have hchildM_si : ∀ y, IsSiAntimatching hT₁ r₁ hT₂ r₂ (childM y : Set (V₁ × V₂)) :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₁ hT₁ r₁ hT₂ r₂ w hvv' (x := y))).1
          have hchildM_sub : ∀ y, ∀ p ∈ childM y,
              hT₁.IsAncestor r₁ y p.1 ∧ p.2 ∈ pathIntervalFinset hT₂ r₂ v v' :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₁ hT₁ r₁ hT₂ r₂ w hvv' (x := y))).2.1
          have hchildM_w : ∀ y, mappingWeight w (childM y) = alphaMax₁ hT₁ r₁ hT₂ r₂ w y v v' :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₁ hT₁ r₁ hT₂ r₂ w hvv' (x := y))).2.2
          let G : Finset (V₁ × V₂) :=
            P.biUnion fun x ↦ (sideChildrenFin hT₁ r₁ u u' x).biUnion childM
          have hG_mem : ∀ p ∈ G, ∃ x ∈ P, ∃ y ∈ sideChildrenFin hT₁ r₁ u u' x, p ∈ childM y := by
            intro p hp
            simp only [G, Finset.mem_biUnion] at hp
            exact hp
          have hG_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₁ r₁ u u' x : Set V₁) childM :=
            fun x hx ↦ pairwiseDisjoint_sideChildren_of_proj hT₁ huu' hx Prod.fst childM
              fun y p hp ↦ (hchildM_sub y p hp).1
          have hG_disj_x : Set.PairwiseDisjoint (P : Set V₁)
              (fun x ↦ (sideChildrenFin hT₁ r₁ u u' x).biUnion childM) :=
            pairwiseDisjoint_sideChildren_biUnion_of_proj hT₁ huu' Prod.fst childM
              fun y p hp ↦ (hchildM_sub y p hp).1
          have hFG_disj : Disjoint F G := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
            exact not_comparable_sideChild_sector_target hT₁ huu' hx hy
              (hchildM_sub y p hpY).1 (hFsub p hpF).1 (treeComparable_refl hT₁ r₁ p.1)
          refine ⟨F ∪ G, ?_, ?_, ?_⟩
          · rw [isSiAntimatching_iff]
            intro p hp q hq hpq
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq
            rcases hp with hpF | hpG <;> rcases hq with hqF | hqG
            · exact hF.comparable_iff hpF hqF hpq
            · obtain ⟨x, hx, y, hy, hqY⟩ := hG_mem q hqG
              have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 := fun h ↦
                not_comparable_sideChild_sector_target hT₁ huu' hx hy
                  (hchildM_sub y q hqY).1 (hFsub p hpF).1 h.symm
              have hcomp2 : TreeComparable hT₂ r₂ p.2 q.2 := Or.inr
                (hT₂.isAncestor_trans ((mem_pathIntervalFinset_iff hT₂).mp
                  (hchildM_sub y q hqY).2).2 (hFsub p hpF).2)
              exact ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h hcomp2).elim⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 :=
                not_comparable_sideChild_sector_target hT₁ huu' hx hy
                  (hchildM_sub y p hpY).1 (hFsub q hqF).1
              have hcomp2 : TreeComparable hT₂ r₂ p.2 q.2 := Or.inl
                (hT₂.isAncestor_trans ((mem_pathIntervalFinset_iff hT₂).mp
                  (hchildM_sub y p hpY).2).2 (hFsub q hqF).2)
              exact ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h hcomp2).elim⟩
            · obtain ⟨x₁, hx₁, y₁, hy₁, hpY⟩ := hG_mem p hpG
              obtain ⟨x₂, hx₂, y₂, hy₂, hqY⟩ := hG_mem q hqG
              by_cases hy : y₁ = y₂
              · subst hy
                exact (hchildM_si y₁).comparable_iff hpY hqY hpq
              · have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 q.1 :=
                  not_comparable_sideChild_sectors hT₁ huu' hx₁ hx₂ hy₁ hy₂ hy
                    (hchildM_sub y₁ p hpY).1 (hchildM_sub y₂ q hqY).1
                have hcomp2 : TreeComparable hT₂ r₂ p.2 q.2 :=
                  treeComparable_of_mem_pathInterval hT₂
                    ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y₁ p hpY).2)
                    ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y₂ q hqY).2)
                exact ⟨fun h ↦ (hnot1 h).elim, fun h ↦ (h hcomp2).elim⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hpF | hpG
            · exact ⟨hT₁.isAncestor_trans huu'.isAncestor (hFsub p hpF).1,
                hT₂.isAncestor_trans hvv' (hFsub p hpF).2⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hx' := (mem_pathIntervalFinset_iff hT₁).mp hx
              have hy' := (mem_sideChildrenFin_iff hT₁).mp hy
              exact ⟨hT₁.isAncestor_trans hx'.1 (hT₁.isAncestor_trans hy'.1.isAncestor
                (hchildM_sub y p hpY).1),
                ((mem_pathIntervalFinset_iff hT₂).mp (hchildM_sub y p hpY).2).1⟩
          · rw [mappingWeight_union w hFG_disj, hFw]
            have hGw : mappingWeight w G =
                ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₁ r₁ u u' x,
                  alphaMax₁ hT₁ r₁ hT₂ r₂ w y v v' := by
              rw [mappingWeight_biUnion w hG_disj_x]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mappingWeight_biUnion w (hG_disj_y x hx)]
              exact Finset.sum_congr rfl fun y _ ↦ hchildM_w y
            rw [hGw]
            exact heq
        · have hb1 : b1 = 0 := maxFinset_of_not_nonempty hne _
          refine ⟨∅, by simpa using isSiAntimatching_empty hT₁ r₁ hT₂ r₂, by simp, by simp [hb1]⟩
    | true =>
      rw [siDPAux_true_eq]
      let g2 : V₂ × V₁ → R := fun p ↦
        siDPAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
          ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
            ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
              alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2
      set b1 := maxFinset (strictSectorFinset hT₂ r₂ v ×ˢ sectorFinset hT₁ r₁ u) g2
      set b2 := maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u'
      rcases le_total b1 b2 with hle | hle
      · rw [max_eq_right hle]
        have hu : (sectorFinset hT₁ r₁ u).Nonempty :=
          ⟨u, (mem_sectorFinset_iff hT₁).mpr (hT₁.isAncestor_refl r₁ u)⟩
        obtain ⟨u', hu', heq⟩ := exists_mem_maxFinset_eq hu
          (fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u')
        obtain ⟨M, hM, hMsub, hMw⟩ := exists_siAntimatching_alphaMax₂ hT₁ r₁ hT₂ r₂ w
          ((mem_sectorFinset_iff hT₁).mp hu')
        refine ⟨M, hM, fun p hp ↦ ⟨((mem_pathIntervalFinset_iff hT₁).mp
          (hMsub p hp).1).1, (hMsub p hp).2⟩, hMw.trans heq⟩
      · rw [max_eq_left hle]
        by_cases hne : (strictSectorFinset hT₂ r₂ v ×ˢ sectorFinset hT₁ r₁ u).Nonempty
        · obtain ⟨⟨v', u'⟩, hmem, heq⟩ := exists_mem_maxFinset_eq hne g2
          rw [Finset.mem_product, mem_strictSectorFinset_iff, mem_sectorFinset_iff] at hmem
          dsimp only at hmem
          obtain ⟨hvv', huu'⟩ := hmem
          have hlt : (sectorFinset hT₁ r₁ u').card + (sectorFinset hT₂ r₂ v').card < n := by
            have h1 := card_sectorFinset_lt_of_strictAncestor hT₂ hvv'
            have h2 := card_sectorFinset_le_of_isAncestor hT₁ huu'
            omega
          obtain ⟨F, hF, hFsub, hFw⟩ := ih _ hlt false u' v' rfl
          let P := pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ v')
          let childM : V₂ → Finset (V₁ × V₂) := fun y ↦
            Classical.choose (exists_siAntimatching_alphaMax₂ hT₁ r₁ hT₂ r₂ w huu' (x := y))
          have hchildM_si : ∀ y, IsSiAntimatching hT₁ r₁ hT₂ r₂ (childM y : Set (V₁ × V₂)) :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₂ hT₁ r₁ hT₂ r₂ w huu' (x := y))).1
          have hchildM_sub : ∀ y, ∀ p ∈ childM y,
              p.1 ∈ pathIntervalFinset hT₁ r₁ u u' ∧ hT₂.IsAncestor r₂ y p.2 :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₂ hT₁ r₁ hT₂ r₂ w huu' (x := y))).2.1
          have hchildM_w : ∀ y, mappingWeight w (childM y) = alphaMax₂ hT₁ r₁ hT₂ r₂ w y u u' :=
            fun y ↦ (Classical.choose_spec
              (exists_siAntimatching_alphaMax₂ hT₁ r₁ hT₂ r₂ w huu' (x := y))).2.2
          let G : Finset (V₁ × V₂) :=
            P.biUnion fun x ↦ (sideChildrenFin hT₂ r₂ v v' x).biUnion childM
          have hG_mem : ∀ p ∈ G, ∃ x ∈ P, ∃ y ∈ sideChildrenFin hT₂ r₂ v v' x, p ∈ childM y := by
            intro p hp
            simp only [G, Finset.mem_biUnion] at hp
            exact hp
          have hG_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₂ r₂ v v' x : Set V₂) childM :=
            fun x hx ↦ pairwiseDisjoint_sideChildren_of_proj hT₂ hvv' hx Prod.snd childM
              fun y p hp ↦ (hchildM_sub y p hp).2
          have hG_disj_x : Set.PairwiseDisjoint (P : Set V₂)
              (fun x ↦ (sideChildrenFin hT₂ r₂ v v' x).biUnion childM) :=
            pairwiseDisjoint_sideChildren_biUnion_of_proj hT₂ hvv' Prod.snd childM
              fun y p hp ↦ (hchildM_sub y p hp).2
          have hFG_disj : Disjoint F G := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
            exact not_comparable_sideChild_sector_target hT₂ hvv' hx hy
              (hchildM_sub y p hpY).2 (hFsub p hpF).2 (treeComparable_refl hT₂ r₂ p.2)
          refine ⟨F ∪ G, ?_, ?_, ?_⟩
          · rw [isSiAntimatching_iff]
            intro p hp q hq hpq
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp hq
            rcases hp with hpF | hpG <;> rcases hq with hqF | hqG
            · exact hF.comparable_iff hpF hqF hpq
            · obtain ⟨x, hx, y, hy, hqY⟩ := hG_mem q hqG
              have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 := fun h ↦
                not_comparable_sideChild_sector_target hT₂ hvv' hx hy
                  (hchildM_sub y q hqY).2 (hFsub p hpF).2 h.symm
              have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 := Or.inr
                (hT₁.isAncestor_trans ((mem_pathIntervalFinset_iff hT₁).mp
                  (hchildM_sub y q hqY).1).2 (hFsub p hpF).1)
              exact ⟨fun _ ↦ hnot2, fun _ ↦ hcomp1⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 :=
                not_comparable_sideChild_sector_target hT₂ hvv' hx hy
                  (hchildM_sub y p hpY).2 (hFsub q hqF).2
              have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 := Or.inl
                (hT₁.isAncestor_trans ((mem_pathIntervalFinset_iff hT₁).mp
                  (hchildM_sub y p hpY).1).2 (hFsub q hqF).1)
              exact ⟨fun _ ↦ hnot2, fun _ ↦ hcomp1⟩
            · obtain ⟨x₁, hx₁, y₁, hy₁, hpY⟩ := hG_mem p hpG
              obtain ⟨x₂, hx₂, y₂, hy₂, hqY⟩ := hG_mem q hqG
              by_cases hy : y₁ = y₂
              · subst hy
                exact (hchildM_si y₁).comparable_iff hpY hqY hpq
              · have hnot2 : ¬ TreeComparable hT₂ r₂ p.2 q.2 :=
                  not_comparable_sideChild_sectors hT₂ hvv' hx₁ hx₂ hy₁ hy₂ hy
                    (hchildM_sub y₁ p hpY).2 (hchildM_sub y₂ q hqY).2
                have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 :=
                  treeComparable_of_mem_pathInterval hT₁
                    ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₁ p hpY).1)
                    ((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y₂ q hqY).1)
                exact ⟨fun _ ↦ hnot2, fun _ ↦ hcomp1⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hpF | hpG
            · exact ⟨hT₁.isAncestor_trans huu' (hFsub p hpF).1,
                hT₂.isAncestor_trans hvv'.isAncestor (hFsub p hpF).2⟩
            · obtain ⟨x, hx, y, hy, hpY⟩ := hG_mem p hpG
              have hx' := (mem_pathIntervalFinset_iff hT₂).mp hx
              have hy' := (mem_sideChildrenFin_iff hT₂).mp hy
              exact ⟨((mem_pathIntervalFinset_iff hT₁).mp (hchildM_sub y p hpY).1).1,
                hT₂.isAncestor_trans hx'.1 (hT₂.isAncestor_trans hy'.1.isAncestor
                  (hchildM_sub y p hpY).2)⟩
          · rw [mappingWeight_union w hFG_disj, hFw]
            have hGw : mappingWeight w G =
                ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₂ r₂ v v' x,
                  alphaMax₂ hT₁ r₁ hT₂ r₂ w y u u' := by
              rw [mappingWeight_biUnion w hG_disj_x]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [mappingWeight_biUnion w (hG_disj_y x hx)]
              exact Finset.sum_congr rfl fun y _ ↦ hchildM_w y
            rw [hGw]
            exact heq
        · have hb1 : b1 = 0 := maxFinset_of_not_nonempty hne _
          refine ⟨∅, by simpa using isSiAntimatching_empty hT₁ r₁ hT₂ r₂, by simp, by simp [hb1]⟩

omit [IsOrderedAddMonoid R] in
/-- Soundness of the repaired DP: `siDPOpt ≤ maxWeightSiAntimatching`. -/
theorem siDPOpt_le_maxWeightSiAntimatching (hT₁ : T₁.IsTree) (r₁ : V₁)
    (hT₂ : T₂.IsTree) (r₂ : V₂) (w : V₁ → V₂ → R) :
    siDPOpt hT₁ r₁ hT₂ r₂ w ≤ maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w := by
  rw [siDPOpt_eq]
  refine max_le ?_ ?_
  · obtain ⟨M, hM, _, hMw⟩ := exists_siAntimatching_eq_siDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂
    rw [← hMw]
    exact mappingWeight_le_maxWeightSiAntimatching w hM
  · obtain ⟨M, hM, _, hMw⟩ := exists_siAntimatching_eq_siDPAux hT₁ r₁ hT₂ r₂ w true r₁ r₂
    rw [← hMw]
    exact mappingWeight_le_maxWeightSiAntimatching w hM

/-- Bounding an si-antimatching `G ⊆ τ(y) × [v, v']` whose left projection is an antichain by
`alphaMax₁ y v v'`. -/
private theorem mappingWeight_le_alphaMax₁_of_antichain_path
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {G : Finset (V₁ × V₂)} {y : V₁} {v v' : V₂}
    (hG : IsSiAntimatching hT₁ r₁ hT₂ r₂ (G : Set (V₁ × V₂)))
    (hGsub : ∀ p ∈ G, hT₁.IsAncestor r₁ y p.1 ∧ p.2 ∈ pathIntervalFinset hT₂ r₂ v v')
    (hGanti : IsAntichain (hT₁.IsAncestor r₁) (domSet (G : Set (V₁ × V₂)))) :
    mappingWeight w G ≤ alphaMax₁ hT₁ r₁ hT₂ r₂ w y v v' := by
  classical
  let A : Finset V₁ := G.image Prod.fst
  have huniq : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p = q := by
    intro p hp q hq hfst
    by_contra hpq
    have hcomp2 : TreeComparable hT₂ r₂ p.2 q.2 :=
      treeComparable_of_mem_pathInterval hT₂
        ((mem_pathIntervalFinset_iff hT₂).mp (hGsub p hp).2)
        ((mem_pathIntervalFinset_iff hT₂).mp (hGsub q hq).2)
    have hcomp1 : TreeComparable hT₁ r₁ p.1 q.1 := hfst ▸ treeComparable_refl hT₁ r₁ p.1
    exact (hG.comparable_iff hp hq hpq).mp hcomp1 hcomp2
  have hsum_le : mappingWeight w G ≤
      ∑ a ∈ A, maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w a z) := by
    rw [mappingWeight_eq_sum]
    calc
      ∑ p ∈ G, w p.1 p.2
          ≤ ∑ p ∈ G, maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w p.1 z) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            exact le_maxFinset (hGsub p hp).2 (fun z ↦ w p.1 z)
      _ = ∑ a ∈ A, maxFinset (pathIntervalFinset hT₂ r₂ v v') (fun z ↦ w a z) := by
            symm
            exact Finset.sum_image (fun p hp q hq hfst ↦ huniq p hp q hq hfst)
  rw [alphaMax₁_eq]
  refine hsum_le.trans (sum_le_maxAntichainWeight hT₁ r₁ y _ ?_ ?_)
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact (hGsub p hp).1
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    exact hGanti ⟨p.2, hp⟩ ⟨q.2, hq⟩ hab

/-- Bounding an si-antimatching `G ⊆ [u, u'] × τ(y)` whose right projection is an antichain by
`alphaMax₂ y u u'`. -/
private theorem mappingWeight_le_alphaMax₂_of_path_antichain
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {G : Finset (V₁ × V₂)} {y : V₂} {u u' : V₁}
    (hG : IsSiAntimatching hT₁ r₁ hT₂ r₂ (G : Set (V₁ × V₂)))
    (hGsub : ∀ p ∈ G, p.1 ∈ pathIntervalFinset hT₁ r₁ u u' ∧ hT₂.IsAncestor r₂ y p.2)
    (hGanti : IsAntichain (hT₂.IsAncestor r₂) (codSet (G : Set (V₁ × V₂)))) :
    mappingWeight w G ≤ alphaMax₂ hT₁ r₁ hT₂ r₂ w y u u' := by
  classical
  have hswap := mappingWeight_le_alphaMax₁_of_antichain_path (hT₁ := hT₂) (r₁ := r₂)
    (hT₂ := hT₁) (r₂ := r₁) (w := fun b a ↦ w a b)
    (G := G.image Prod.swap) (y := y) (v := u) (v' := u')
    (by rw [Finset.coe_image]; exact isSiAntimatching_swap hG)
    (by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨(hGsub q hq).2, (hGsub q hq).1⟩)
    (by
      intro a ha b hb hab
      obtain ⟨x, hx⟩ := ha
      obtain ⟨x', hx'⟩ := hb
      rw [Finset.mem_coe, Finset.mem_image] at hx hx'
      obtain ⟨⟨x₁, y₁⟩, h1, heq1⟩ := hx
      obtain ⟨⟨x₂, y₂⟩, h2, heq2⟩ := hx'
      have h1' : y₁ = a := (Prod.mk.inj heq1).1
      have h2' : y₂ = b := (Prod.mk.inj heq2).1
      exact hGanti ⟨x₁, h1' ▸ h1⟩ ⟨x₂, h2' ▸ h2⟩ hab)
  rw [mappingWeight_image_swap, alphaMax₁_eq] at hswap
  rw [alphaMax₂_eq]
  exact hswap

/-- Decomposed si-antimatching invariant inside subtrees `τ(u) × τ(v)` used to prove
exact optimality of `siDPAux`. -/
private structure GoodDecomp (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (M : Finset (V₁ × V₂)) (u : V₁) (v : V₂)
    (P₁ : Set V₁) (P₂ : Set V₂) (hP₁ : IsRootToLeafPath hT₁ r₁ P₁)
    (hP₂ : IsRootToLeafPath hT₂ r₂ P₂) : Prop where
  si : IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))
  sub : ∀ p ∈ M, hT₁.IsAncestor r₁ u p.1 ∧ hT₂.IsAncestor r₂ v p.2
  u_mem : u ∈ P₁
  v_mem : v ∈ P₂
  anti₁ : IsAntichain (hT₁.IsAncestor r₁) (domSet (M : Set (V₁ × V₂)) \ P₁)
  anti₂ : IsAntichain (hT₂.IsAncestor r₂) (relImage (M : Set (V₁ × V₂))
    (P₁ ∩ domSet (M : Set (V₁ × V₂))))
  img_sub : relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁) ⊆ P₂
  no_anc : ∀ a ∈ relImage (M : Set (V₁ × V₂)) (P₁ ∩ domSet (M : Set (V₁ × V₂))),
    ∀ b ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁),
      ¬ StrictAncestor hT₂ r₂ a b

/-- Base-case bound when `P₁ ∩ domSet M = ∅`:
`mappingWeight w M ≤ max_{v' ∈ τ(v)} α_max(u, v, v')`. -/
private theorem mappingWeight_le_base_false
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {u : V₁} {v : V₂} {M : Finset (V₁ × V₂)}
    {P₁ : Set V₁} {P₂ : Set V₂} {hP₁ : IsRootToLeafPath hT₁ r₁ P₁}
    {hP₂ : IsRootToLeafPath hT₂ r₂ P₂}
    (hD : GoodDecomp hT₁ r₁ hT₂ r₂ M u v P₁ P₂ hP₁ hP₂)
    (hempty : P₁ ∩ domSet (M : Set (V₁ × V₂)) = ∅) :
    mappingWeight w M ≤
      maxFinset (sectorFinset hT₂ r₂ v) fun v' ↦ alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v' := by
  classical
  by_cases hMne : M.Nonempty
  · have hM₂ : (M.image Prod.snd).Nonempty := hMne.image Prod.snd
    obtain ⟨v', hv'img, hv'max⟩ := (M.image Prod.snd).exists_max_image (T₂.vertexLength r₂) hM₂
    rw [Finset.mem_image] at hv'img
    obtain ⟨pmax, hpmaxM, rfl⟩ := hv'img
    have hv'sub : pmax.2 ∈ sectorFinset hT₂ r₂ v :=
      (mem_sectorFinset_iff hT₂).mpr (hD.sub pmax hpmaxM).2
    have hdom_A₁ : domSet (M : Set (V₁ × V₂)) ⊆ domSet (M : Set (V₁ × V₂)) \ P₁ := by
      intro x hx
      refine ⟨hx, fun hxP₁ ↦ ?_⟩
      have : x ∈ (∅ : Set V₁) := hempty ▸ ⟨hxP₁, hx⟩
      exact this
    have hcod_P₂ : ∀ p ∈ M, p.2 ∈ P₂ := fun p hp ↦
      hD.img_sub ⟨p.1, hdom_A₁ ⟨p.2, hp⟩, hp⟩
    have hle_v' : ∀ p ∈ M, hT₂.IsAncestor r₂ p.2 pmax.2 := by
      intro p hp
      rcases hP₂.comparable (hcod_P₂ p hp) (hcod_P₂ pmax hpmaxM) with h1 | h2
      · exact h1
      · by_cases heq : pmax.2 = p.2
        · exact heq ▸ hT₂.isAncestor_refl r₂ p.2
        · exfalso
          have hlt := hT₂.vertexLength_lt_of_isAncestor_ne h2 heq
          have hle := hv'max p.2 (Finset.mem_image_of_mem Prod.snd hp)
          omega
    refine le_trans ?_ (le_maxFinset hv'sub _)
    exact mappingWeight_le_alphaMax₁_of_antichain_path hD.si
      (fun p hp ↦ ⟨(hD.sub p hp).1, (mem_pathIntervalFinset_iff hT₂).mpr
        ⟨(hD.sub p hp).2, hle_v' p hp⟩⟩)
      (hD.anti₁.subset hdom_A₁)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hMne, mappingWeight_empty]
    exact zero_le_maxFinset fun v' _ ↦ zero_le_alphaMax₁ hT₁ r₁ hT₂ r₂ w u v v'

/-- Base-case bound when `domSet M \ P₁ = ∅`:
`mappingWeight w M ≤ max_{u' ∈ τ(u)} α_max(v, u, u')`. -/
private theorem mappingWeight_le_base_true
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} {u : V₁} {v : V₂} {M : Finset (V₁ × V₂)}
    {P₁ : Set V₁} {P₂ : Set V₂} {hP₁ : IsRootToLeafPath hT₁ r₁ P₁}
    {hP₂ : IsRootToLeafPath hT₂ r₂ P₂}
    (hD : GoodDecomp hT₁ r₁ hT₂ r₂ M u v P₁ P₂ hP₁ hP₂)
    (hdom_P₁ : ∀ p ∈ M, p.1 ∈ P₁) :
    mappingWeight w M ≤
      maxFinset (sectorFinset hT₁ r₁ u) fun u' ↦ alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u' := by
  classical
  by_cases hMne : M.Nonempty
  · have hM₁ : (M.image Prod.fst).Nonempty := hMne.image Prod.fst
    obtain ⟨u', hu'img, hu'max⟩ := (M.image Prod.fst).exists_max_image (T₁.vertexLength r₁) hM₁
    rw [Finset.mem_image] at hu'img
    obtain ⟨pmax, hpmaxM, rfl⟩ := hu'img
    have hu'sub : pmax.1 ∈ sectorFinset hT₁ r₁ u :=
      (mem_sectorFinset_iff hT₁).mpr (hD.sub pmax hpmaxM).1
    have hle_u' : ∀ p ∈ M, hT₁.IsAncestor r₁ p.1 pmax.1 := by
      intro p hp
      rcases hP₁.comparable (hdom_P₁ p hp) (hdom_P₁ pmax hpmaxM) with h1 | h2
      · exact h1
      · by_cases heq : pmax.1 = p.1
        · exact heq ▸ hT₁.isAncestor_refl r₁ p.1
        · exfalso
          have hlt := hT₁.vertexLength_lt_of_isAncestor_ne h2 heq
          have hle := hu'max p.1 (Finset.mem_image_of_mem Prod.fst hp)
          omega
    refine le_trans ?_ (le_maxFinset hu'sub _)
    exact mappingWeight_le_alphaMax₂_of_path_antichain hD.si
      (fun p hp ↦ ⟨(mem_pathIntervalFinset_iff hT₁).mpr
        ⟨(hD.sub p hp).1, hle_u' p hp⟩, (hD.sub p hp).2⟩)
      (hD.anti₂.subset fun y ⟨x, hxy⟩ ↦ ⟨x, ⟨hdom_P₁ (x, y) hxy, ⟨y, hxy⟩⟩, hxy⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hMne, mappingWeight_empty]
    exact zero_le_maxFinset fun u' _ ↦ zero_le_alphaMax₂ hT₁ r₁ hT₂ r₂ w v u u'

/-- Core strong induction proving `mappingWeight w M ≤ siDPAux hT₁ r₁ hT₂ r₂ w side u v` under
`GoodDecomp` and the directional peeling condition. -/
private theorem mappingWeight_le_siDPAux_of_goodDecomp
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R} :
    ∀ n (side : Bool) (u : V₁) (v : V₂) (M : Finset (V₁ × V₂))
      (P₁ : Set V₁) (P₂ : Set V₂) (hP₁ : IsRootToLeafPath hT₁ r₁ P₁)
      (hP₂ : IsRootToLeafPath hT₂ r₂ P₂),
      (sectorFinset hT₁ r₁ u).card + (sectorFinset hT₂ r₂ v).card = n →
      GoodDecomp hT₁ r₁ hT₂ r₂ M u v P₁ P₂ hP₁ hP₂ →
      (match side with
      | false =>
        P₁ ∩ domSet (M : Set (V₁ × V₂)) = ∅ ∨
          ∃ b ∈ domSet (M : Set (V₁ × V₂)) \ P₁,
            ∀ x ∈ P₁ ∩ domSet (M : Set (V₁ × V₂)),
              StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) x
      | true =>
        domSet (M : Set (V₁ × V₂)) \ P₁ = ∅ ∨
          ∃ c ∈ relImage (M : Set (V₁ × V₂)) (P₁ ∩ domSet (M : Set (V₁ × V₂))),
            ∀ z ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁),
              StrictAncestor hT₂ r₂ (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c) z) →
      mappingWeight w M ≤ siDPAux hT₁ r₁ hT₂ r₂ w side u v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro side u v M P₁ P₂ hP₁ hP₂ hn hD hcond
    cases side with
    | false =>
      rw [siDPAux_false_eq]
      rcases hcond with hempty | ⟨b₀, hb₀, hb₀_lt⟩
      · exact (mappingWeight_le_base_false hD hempty).trans (le_max_right _ _)
      · by_cases hP₁M : (P₁ ∩ domSet (M : Set (V₁ × V₂))).Nonempty
        · let S₁ : Finset V₁ := Finset.univ.filter fun x ↦ x ∈ P₁ ∩ domSet (M : Set (V₁ × V₂))
          have hS₁ : S₁.Nonempty := by
            obtain ⟨x, hx⟩ := hP₁M
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
          obtain ⟨p₁, hp₁S, hp₁min⟩ := S₁.exists_min_image (T₁.vertexLength r₁) hS₁
          have hp₁ : p₁ ∈ P₁ ∩ domSet (M : Set (V₁ × V₂)) := (Finset.mem_filter.mp hp₁S).2
          have hp₁_le : ∀ x ∈ P₁ ∩ domSet (M : Set (V₁ × V₂)), hT₁.IsAncestor r₁ p₁ x := by
            intro x hx
            rcases hP₁.comparable hp₁.1 hx.1 with h1 | h2
            · exact h1
            · by_cases heq : x = p₁
              · exact heq ▸ hT₁.isAncestor_refl r₁ p₁
              · exfalso
                have hlt := hT₁.vertexLength_lt_of_isAncestor_ne h2 heq
                have hle := hp₁min x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
                omega
          obtain ⟨y₀, hb₀y₀⟩ := hb₀.1
          have hu_le_lb₀ : hT₁.IsAncestor r₁ u (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b₀) :=
            isAncestor_lowestAncestorOnPath_of_mem hT₁ r₁ P₁ hP₁ hD.u_mem (hD.sub _ hb₀y₀).1
          have hup₁ : StrictAncestor hT₁ r₁ u p₁ :=
            strictAncestor_of_isAncestor_of_strictAncestor hu_le_lb₀ (hb₀_lt p₁ hp₁)
          let G : Finset (V₁ × V₂) := M.filter fun p ↦ ¬ hT₁.IsAncestor r₁ p₁ p.1
          let F : Finset (V₁ × V₂) := M.filter fun p ↦ hT₁.IsAncestor r₁ p₁ p.1
          have hM_eq : M = F ∪ G := by
            ext p
            simp only [F, G, Finset.mem_union, Finset.mem_filter]
            by_cases h : hT₁.IsAncestor r₁ p₁ p.1 <;> simp [h]
          have hFG_disj : Disjoint F G := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            exact (Finset.mem_filter.mp hpG).2 (Finset.mem_filter.mp hpF).2
          have hb₀_mem_G : (b₀, y₀) ∈ G := by
            refine Finset.mem_filter.mpr ⟨hb₀y₀, fun hp₁b₀ ↦ ?_⟩
            have hle := isAncestor_lowestAncestorOnPath_of_mem hT₁ r₁ P₁ hP₁ hp₁.1 hp₁b₀
            exact (hb₀_lt p₁ hp₁).2 (hT₁.isAncestor_antisymm (hb₀_lt p₁ hp₁).1 hle)
          have hG_A₁ : ∀ p ∈ G, p.1 ∈ domSet (M : Set (V₁ × V₂)) \ P₁ := by
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            refine ⟨⟨p.2, hp'.1⟩, fun hpP₁ ↦ hp'.2 (hp₁_le p.1 ⟨hpP₁, ⟨p.2, hp'.1⟩⟩)⟩
          have hG_P₂ : ∀ p ∈ G, p.2 ∈ P₂ := fun p hp ↦
            hD.img_sub ⟨p.1, hG_A₁ p hp, (Finset.mem_filter.mp hp).1⟩
          have hG₂_ne : (G.image Prod.snd).Nonempty :=
            ⟨y₀, Finset.mem_image_of_mem Prod.snd hb₀_mem_G⟩
          obtain ⟨v', hv'img, hv'max⟩ :=
            (G.image Prod.snd).exists_max_image (T₂.vertexLength r₂) hG₂_ne
          rw [Finset.mem_image] at hv'img
          obtain ⟨qstar, hqstarG, rfl⟩ := hv'img
          have hv'_sub : qstar.2 ∈ sectorFinset hT₂ r₂ v :=
            (mem_sectorFinset_iff hT₂).mpr (hD.sub qstar (Finset.mem_filter.mp hqstarG).1).2
          have hG_le_v' : ∀ p ∈ G, hT₂.IsAncestor r₂ p.2 qstar.2 := by
            intro p hp
            rcases hP₂.comparable (hG_P₂ p hp) (hG_P₂ qstar hqstarG) with h1 | h2
            · exact h1
            · by_cases heq : qstar.2 = p.2
              · exact heq ▸ hT₂.isAncestor_refl r₂ p.2
              · exfalso
                have hlt := hT₂.vertexLength_lt_of_isAncestor_ne h2 heq
                have hle := hv'max p.2 (Finset.mem_image_of_mem Prod.snd hp)
                omega
          let P := pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p₁)
          let Gpart : V₁ → Finset (V₁ × V₂) := fun y ↦ G.filter fun p ↦ hT₁.IsAncestor r₁ y p.1
          have hG_cover : G = P.biUnion fun x ↦ (sideChildrenFin hT₁ r₁ u p₁ x).biUnion Gpart := by
            ext p
            simp only [Finset.mem_biUnion, Gpart, Finset.mem_filter]
            constructor
            · intro hp
              have hpM := (Finset.mem_filter.mp hp).1
              have hp_not_p₁ := (Finset.mem_filter.mp hp).2
              have hp_not_path : p.1 ∉ pathInterval hT₁ r₁ u p₁ := fun hmem ↦
                (hG_A₁ p hp).2 (hP₁.isAncestor_mem hp₁.1 hmem.2)
              obtain ⟨x, hx, y, hy, hyp⟩ := exists_sideChild_of_mem_sector_not_mem_path hT₁
                hup₁ (hD.sub p hpM).1 hp_not_path hp_not_p₁
              exact ⟨x, hx, y, hy, hp, hyp⟩
            · rintro ⟨_, _, _, _, hp, _⟩
              exact hp
          have hG_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₁ r₁ u p₁ x : Set V₁) Gpart :=
            fun x hx ↦ pairwiseDisjoint_sideChildren_of_proj hT₁ hup₁ hx Prod.fst Gpart
              fun _ _ hp ↦ (Finset.mem_filter.mp hp).2
          have hG_disj_x : Set.PairwiseDisjoint (P : Set V₁)
              (fun x ↦ (sideChildrenFin hT₁ r₁ u p₁ x).biUnion Gpart) :=
            pairwiseDisjoint_sideChildren_biUnion_of_proj hT₁ hup₁ Prod.fst Gpart
              fun _ _ hp ↦ (Finset.mem_filter.mp hp).2
          have hGw_le : mappingWeight w G ≤
              ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₁ r₁ u p₁ x,
                alphaMax₁ hT₁ r₁ hT₂ r₂ w y v qstar.2 := by
            conv_lhs => rw [hG_cover]
            rw [mappingWeight_biUnion w hG_disj_x]
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [mappingWeight_biUnion w (hG_disj_y x hx)]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            refine mappingWeight_le_alphaMax₁_of_antichain_path
              (hD.si.mono fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
              (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2, (mem_pathIntervalFinset_iff hT₂).mpr
                ⟨(hD.sub p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
                  hG_le_v' p (Finset.mem_filter.mp hp).1⟩⟩) ?_
            exact hD.anti₁.subset fun a ⟨b, hab⟩ ↦
              hG_A₁ (a, b) (Finset.mem_filter.mp hab).1
          have hF_sub : ∀ p ∈ F, hT₁.IsAncestor r₁ p₁ p.1 ∧ hT₂.IsAncestor r₂ qstar.2 p.2 := by
            intro p hpF
            have hpM := (Finset.mem_filter.mp hpF).1
            have hp₁p : hT₁.IsAncestor r₁ p₁ p.1 := (Finset.mem_filter.mp hpF).2
            refine ⟨hp₁p, ?_⟩
            have hqstarM := (Finset.mem_filter.mp hqstarG).1
            have hqstarA₁ := hG_A₁ qstar hqstarG
            have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 qstar.1 := by
              rintro (h1 | h2)
              · exact (Finset.mem_filter.mp hqstarG).2 (hT₁.isAncestor_trans hp₁p h1)
              · by_cases hpP₁ : p.1 ∈ P₁
                · exact hqstarA₁.2 (hP₁.isAncestor_mem hpP₁ h2)
                · have hne : qstar.1 ≠ p.1 := fun h ↦ (Finset.mem_filter.mp hqstarG).2 (h ▸ hp₁p)
                  exact hD.anti₁ hqstarA₁ ⟨⟨p.2, hpM⟩, hpP₁⟩ hne h2
            have hpq_ne : p ≠ qstar := fun h ↦ hnot1 (h ▸ treeComparable_refl hT₁ r₁ p.1)
            have hcomp2 : TreeComparable hT₂ r₂ p.2 qstar.2 := by
              by_contra hnot2
              exact hnot1 ((hD.si.comparable_iff hpM hqstarM hpq_ne).mpr hnot2)
            rcases hcomp2 with hle | hge
            · by_cases heq : p.2 = qstar.2
              · exact heq ▸ hT₂.isAncestor_refl r₂ qstar.2
              · exfalso
                by_cases hpP₁ : p.1 ∈ P₁
                · exact hD.no_anc p.2 ⟨p.1, ⟨hpP₁, ⟨p.2, hpM⟩⟩, hpM⟩ qstar.2
                    ⟨qstar.1, hqstarA₁, hqstarM⟩ ⟨hle, heq⟩
                · obtain ⟨c, hp₁c⟩ := hp₁.2
                  have hp₁p_ne : p₁ ≠ p.1 := fun h ↦ hpP₁ (h ▸ hp₁.1)
                  have hcp_not : ¬ TreeComparable hT₂ r₂ c p.2 :=
                    (hD.si.comparable_iff hp₁c hpM (fun h ↦ hp₁p_ne (Prod.mk.inj h).1)).mp
                      (Or.inl hp₁p)
                  have hp₁q_not : ¬ TreeComparable hT₁ r₁ p₁ qstar.1 := by
                    rintro (h1 | h2)
                    · exact (Finset.mem_filter.mp hqstarG).2 h1
                    · exact hqstarA₁.2 (hP₁.isAncestor_mem hp₁.1 h2)
                  have hcq : TreeComparable hT₂ r₂ c qstar.2 := by
                    by_contra hnot2
                    exact hp₁q_not ((hD.si.comparable_iff hp₁c hqstarM
                      (fun h ↦ hqstarA₁.2 ((Prod.mk.inj h).1 ▸ hp₁.1))).mpr hnot2)
                  rcases hcq with hcq1 | hcq2
                  · exact hcp_not (isAncestor_comparable_of_isAncestor_right hT₂ hcq1 hle)
                  · exact hcp_not (Or.inr (hT₂.isAncestor_trans hle hcq2))
            · exact hge
          have hF_sub_M : (F : Set (V₁ × V₂)) ⊆ (M : Set (V₁ × V₂)) :=
            fun p hp ↦ (Finset.mem_filter.mp hp).1
          have hF_decomp : GoodDecomp hT₁ r₁ hT₂ r₂ F p₁ qstar.2 P₁ P₂ hP₁ hP₂ :=
            { si := hD.si.mono hF_sub_M
              sub := hF_sub
              u_mem := hp₁.1
              v_mem := hG_P₂ qstar hqstarG
              anti₁ := hD.anti₁.subset fun x ⟨⟨y, hy⟩, hx⟩ ↦ ⟨⟨y, hF_sub_M hy⟩, hx⟩
              anti₂ := hD.anti₂.subset fun y ⟨x, ⟨hxP₁, ⟨y', hy'⟩⟩, hxy⟩ ↦
                ⟨x, ⟨hxP₁, ⟨y', hF_sub_M hy'⟩⟩, hF_sub_M hxy⟩
              img_sub := fun y ⟨x, ⟨⟨y', hy'⟩, hx⟩, hxy⟩ ↦
                hD.img_sub ⟨x, ⟨⟨y', hF_sub_M hy'⟩, hx⟩, hF_sub_M hxy⟩
              no_anc := fun a ⟨x, ⟨hxP₁, ⟨y', hy'⟩⟩, hxa⟩ b ⟨x', ⟨⟨y'', hy''⟩, hx'⟩, hx'b⟩ ↦
                hD.no_anc a ⟨x, ⟨hxP₁, ⟨y', hF_sub_M hy'⟩⟩, hF_sub_M hxa⟩
                  b ⟨x', ⟨⟨y'', hF_sub_M hy''⟩, hx'⟩, hF_sub_M hx'b⟩ }
          have hF_cond : domSet (F : Set (V₁ × V₂)) \ P₁ = ∅ ∨
              ∃ c ∈ relImage (F : Set (V₁ × V₂)) (P₁ ∩ domSet (F : Set (V₁ × V₂))),
                ∀ z ∈ relImage (F : Set (V₁ × V₂)) (domSet (F : Set (V₁ × V₂)) \ P₁),
                  StrictAncestor hT₂ r₂ (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c) z := by
            by_cases hFA₁ : (domSet (F : Set (V₁ × V₂)) \ P₁).Nonempty
            · right
              obtain ⟨c, hp₁c⟩ := hp₁.2
              have hp₁cF : (p₁, c) ∈ F :=
                Finset.mem_filter.mpr ⟨hp₁c, hT₁.isAncestor_refl r₁ p₁⟩
              refine ⟨c, ⟨p₁, ⟨hp₁.1, ⟨c, hp₁cF⟩⟩, hp₁cF⟩, ?_⟩
              rintro z ⟨a, ⟨⟨z', haz'⟩, haP₁⟩, haz⟩
              have hap₁ : hT₁.IsAncestor r₁ p₁ a := (Finset.mem_filter.mp haz).2
              have hne_ap₁ : p₁ ≠ a := fun h ↦ haP₁ (h ▸ hp₁.1)
              have hcz_not : ¬ TreeComparable hT₂ r₂ c z :=
                (hD.si.comparable_iff hp₁c (hF_sub_M haz)
                  (fun h ↦ hne_ap₁ (Prod.mk.inj h).1)).mp (Or.inl hap₁)
              have hzP₂ : z ∈ P₂ := hF_decomp.img_sub ⟨a, ⟨⟨z', haz'⟩, haP₁⟩, haz⟩
              have hcP₂ : c ∉ P₂ := fun hcP₂ ↦ hcz_not (hP₂.comparable hcP₂ hzP₂)
              exact (strictAncestor_lowestAncestorOnPath_iff_not_comparable hT₂ r₂ P₂ hP₂
                hzP₂ hcP₂).mpr fun h ↦ hcz_not h.symm
            · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hFA₁)
          have hlt : (sectorFinset hT₁ r₁ p₁).card + (sectorFinset hT₂ r₂ qstar.2).card < n := by
            have h1 := card_sectorFinset_lt_of_strictAncestor hT₁ hup₁
            have h2 := card_sectorFinset_le_of_isAncestor hT₂
              ((mem_sectorFinset_iff hT₂).mp hv'_sub)
            omega
          have hFw_le : mappingWeight w F ≤ siDPAux hT₁ r₁ hT₂ r₂ w true p₁ qstar.2 :=
            ih _ hlt true p₁ qstar.2 F P₁ P₂ hP₁ hP₂ rfl hF_decomp hF_cond
          refine le_trans ?_ (le_max_left _ _)
          have hpair : (p₁, qstar.2) ∈ strictSectorFinset hT₁ r₁ u ×ˢ sectorFinset hT₂ r₂ v :=
            Finset.mem_product.mpr ⟨(mem_strictSectorFinset_iff hT₁).mpr hup₁, hv'_sub⟩
          calc
            mappingWeight w M = mappingWeight w F + mappingWeight w G := by
              rw [hM_eq, mappingWeight_union w hFG_disj]
            _ ≤ siDPAux hT₁ r₁ hT₂ r₂ w true p₁ qstar.2 +
                  ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p₁),
                    ∑ y ∈ sideChildrenFin hT₁ r₁ u p₁ x,
                      alphaMax₁ hT₁ r₁ hT₂ r₂ w y v qstar.2 := add_le_add hFw_le hGw_le
            _ ≤ _ := le_maxFinset hpair (fun p ↦
                siDPAux hT₁ r₁ hT₂ r₂ w true p.1 p.2 +
                  ∑ x ∈ pathIntervalFinset hT₁ r₁ u (hT₁.treeParent r₁ p.1),
                    ∑ y ∈ sideChildrenFin hT₁ r₁ u p.1 x,
                      alphaMax₁ hT₁ r₁ hT₂ r₂ w y v p.2)
        · exact (mappingWeight_le_base_false hD (Set.not_nonempty_iff_eq_empty.mp hP₁M)).trans
            (le_max_right _ _)
    | true =>
      rw [siDPAux_true_eq]
      rcases hcond with hempty | ⟨c₀, hc₀, hc₀_lt⟩
      · refine (mappingWeight_le_base_true hD fun p hp ↦ ?_).trans (le_max_right _ _)
        by_contra hpP₁
        have : p.1 ∈ (∅ : Set V₁) := hempty ▸ ⟨⟨p.2, hp⟩, hpP₁⟩
        exact this
      · by_cases hP₂M : (relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁)).Nonempty
        · let S₂ : Finset V₂ := Finset.univ.filter fun z ↦
            z ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁)
          have hS₂ : S₂.Nonempty := by
            obtain ⟨z, hz⟩ := hP₂M
            exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
          obtain ⟨q₁, hq₁S, hq₁min⟩ := S₂.exists_min_image (T₂.vertexLength r₂) hS₂
          have hq₁ : q₁ ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁) :=
            (Finset.mem_filter.mp hq₁S).2
          have hq₁P₂ : q₁ ∈ P₂ := hD.img_sub hq₁
          have hq₁_le : ∀ z ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁),
              hT₂.IsAncestor r₂ q₁ z := by
            intro z hz
            rcases hP₂.comparable hq₁P₂ (hD.img_sub hz) with h1 | h2
            · exact h1
            · by_cases heq : z = q₁
              · exact heq ▸ hT₂.isAncestor_refl r₂ q₁
              · exfalso
                have hlt := hT₂.vertexLength_lt_of_isAncestor_ne h2 heq
                have hle := hq₁min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
                omega
          obtain ⟨x₀, _, hx₀c₀⟩ := hc₀
          have hv_le_lc₀ : hT₂.IsAncestor r₂ v (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c₀) :=
            isAncestor_lowestAncestorOnPath_of_mem hT₂ r₂ P₂ hP₂ hD.v_mem (hD.sub _ hx₀c₀).2
          have hvq₁ : StrictAncestor hT₂ r₂ v q₁ :=
            strictAncestor_of_isAncestor_of_strictAncestor hv_le_lc₀ (hc₀_lt q₁ hq₁)
          let G₂ : Finset (V₁ × V₂) := M.filter fun p ↦ ¬ hT₂.IsAncestor r₂ q₁ p.2
          let F₂ : Finset (V₁ × V₂) := M.filter fun p ↦ hT₂.IsAncestor r₂ q₁ p.2
          have hM_eq : M = F₂ ∪ G₂ := by
            ext p
            simp only [F₂, G₂, Finset.mem_union, Finset.mem_filter]
            by_cases h : hT₂.IsAncestor r₂ q₁ p.2 <;> simp [h]
          have hFG_disj : Disjoint F₂ G₂ := by
            rw [Finset.disjoint_left]
            intro p hpF hpG
            exact (Finset.mem_filter.mp hpG).2 (Finset.mem_filter.mp hpF).2
          have hc₀_mem_G₂ : (x₀, c₀) ∈ G₂ := by
            refine Finset.mem_filter.mpr ⟨hx₀c₀, fun hq₁c₀ ↦ ?_⟩
            have hle := isAncestor_lowestAncestorOnPath_of_mem hT₂ r₂ P₂ hP₂ hq₁P₂ hq₁c₀
            exact (hc₀_lt q₁ hq₁).2 (hT₂.isAncestor_antisymm (hc₀_lt q₁ hq₁).1 hle)
          have hG₂_P₁ : ∀ p ∈ G₂, p.1 ∈ P₁ := by
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            by_contra hpP₁
            exact hp'.2 (hq₁_le p.2 ⟨p.1, ⟨⟨p.2, hp'.1⟩, hpP₁⟩, hp'.1⟩)
          have hG₂_A₂ : ∀ p ∈ G₂, p.2 ∈ relImage (M : Set (V₁ × V₂))
              (P₁ ∩ domSet (M : Set (V₁ × V₂))) := fun p hp ↦
            ⟨p.1, ⟨hG₂_P₁ p hp, ⟨p.2, (Finset.mem_filter.mp hp).1⟩⟩, (Finset.mem_filter.mp hp).1⟩
          have hG₂₁_ne : (G₂.image Prod.fst).Nonempty :=
            ⟨x₀, Finset.mem_image_of_mem Prod.fst hc₀_mem_G₂⟩
          obtain ⟨u'', hu''img, hu''max⟩ :=
            (G₂.image Prod.fst).exists_max_image (T₁.vertexLength r₁) hG₂₁_ne
          rw [Finset.mem_image] at hu''img
          obtain ⟨qstar, hqstarG₂, rfl⟩ := hu''img
          have hu''_sub : qstar.1 ∈ sectorFinset hT₁ r₁ u :=
            (mem_sectorFinset_iff hT₁).mpr (hD.sub qstar (Finset.mem_filter.mp hqstarG₂).1).1
          have hG₂_le_u'' : ∀ p ∈ G₂, hT₁.IsAncestor r₁ p.1 qstar.1 := by
            intro p hp
            rcases hP₁.comparable (hG₂_P₁ p hp) (hG₂_P₁ qstar hqstarG₂) with h1 | h2
            · exact h1
            · by_cases heq : qstar.1 = p.1
              · exact heq ▸ hT₁.isAncestor_refl r₁ p.1
              · exfalso
                have hlt := hT₁.vertexLength_lt_of_isAncestor_ne h2 heq
                have hle := hu''max p.1 (Finset.mem_image_of_mem Prod.fst hp)
                omega
          let P := pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ q₁)
          let Gpart : V₂ → Finset (V₁ × V₂) := fun y ↦ G₂.filter fun p ↦ hT₂.IsAncestor r₂ y p.2
          have hG₂_cover :
              G₂ = P.biUnion fun x ↦ (sideChildrenFin hT₂ r₂ v q₁ x).biUnion Gpart := by
            ext p
            simp only [Finset.mem_biUnion, Gpart, Finset.mem_filter]
            constructor
            · intro hp
              have hpM := (Finset.mem_filter.mp hp).1
              have hp_not_q₁ := (Finset.mem_filter.mp hp).2
              have hp_not_path : p.2 ∉ pathInterval hT₂ r₂ v q₁ := by
                intro hmem
                have hne : p.2 ≠ q₁ := fun h ↦ hp_not_q₁ (h ▸ hT₂.isAncestor_refl r₂ q₁)
                exact hD.no_anc p.2 (hG₂_A₂ p hp) q₁ hq₁ ⟨hmem.2, hne⟩
              obtain ⟨x, hx, y, hy, hyp⟩ := exists_sideChild_of_mem_sector_not_mem_path hT₂
                hvq₁ (hD.sub p hpM).2 hp_not_path hp_not_q₁
              exact ⟨x, hx, y, hy, hp, hyp⟩
            · rintro ⟨_, _, _, _, hp, _⟩
              exact hp
          have hG₂_disj_y : ∀ x ∈ P,
              Set.PairwiseDisjoint (sideChildrenFin hT₂ r₂ v q₁ x : Set V₂) Gpart :=
            fun x hx ↦ pairwiseDisjoint_sideChildren_of_proj hT₂ hvq₁ hx Prod.snd Gpart
              fun _ _ hp ↦ (Finset.mem_filter.mp hp).2
          have hG₂_disj_x : Set.PairwiseDisjoint (P : Set V₂)
              (fun x ↦ (sideChildrenFin hT₂ r₂ v q₁ x).biUnion Gpart) :=
            pairwiseDisjoint_sideChildren_biUnion_of_proj hT₂ hvq₁ Prod.snd Gpart
              fun _ _ hp ↦ (Finset.mem_filter.mp hp).2
          have hG₂w_le : mappingWeight w G₂ ≤
              ∑ x ∈ P, ∑ y ∈ sideChildrenFin hT₂ r₂ v q₁ x,
                alphaMax₂ hT₁ r₁ hT₂ r₂ w y u qstar.1 := by
            conv_lhs => rw [hG₂_cover]
            rw [mappingWeight_biUnion w hG₂_disj_x]
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [mappingWeight_biUnion w (hG₂_disj_y x hx)]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            refine mappingWeight_le_alphaMax₂_of_path_antichain
              (hD.si.mono fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
              (fun p hp ↦ ⟨(mem_pathIntervalFinset_iff hT₁).mpr
                ⟨(hD.sub p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
                  hG₂_le_u'' p (Finset.mem_filter.mp hp).1⟩,
                (Finset.mem_filter.mp hp).2⟩) ?_
            exact hD.anti₂.subset fun b ⟨a, hab⟩ ↦
              hG₂_A₂ (a, b) (Finset.mem_filter.mp hab).1
          have ⟨bstar, hbstarA₁, hbstar_q₁⟩ := hq₁
          have hqstarM := (Finset.mem_filter.mp hqstarG₂).1
          have hqstar_not_q₁ : ¬ TreeComparable hT₂ r₂ qstar.2 q₁ := by
            rintro (h1 | h2)
            · by_cases heq : qstar.2 = q₁
              · exact (Finset.mem_filter.mp hqstarG₂).2 (heq ▸ hT₂.isAncestor_refl r₂ q₁)
              · exact hD.no_anc qstar.2 (hG₂_A₂ qstar hqstarG₂) q₁ hq₁ ⟨h1, heq⟩
            · exact (Finset.mem_filter.mp hqstarG₂).2 h2
          have hqstar_le_lbstar :
              hT₁.IsAncestor r₁ qstar.1 (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ bstar) := by
            have hcomp1 : TreeComparable hT₁ r₁ qstar.1 bstar :=
              (hD.si.comparable_iff hqstarM hbstar_q₁
                (fun h ↦ hbstarA₁.2 ((Prod.mk.inj h).1 ▸ hG₂_P₁ qstar hqstarG₂))).mpr hqstar_not_q₁
            exact (comparable_iff_isAncestor_lowestAncestorOnPath hT₁ r₁ P₁ hP₁
              (hG₂_P₁ qstar hqstarG₂) hbstarA₁.2).mp hcomp1
          have hF₂_sub : ∀ p ∈ F₂, hT₁.IsAncestor r₁ qstar.1 p.1 ∧ hT₂.IsAncestor r₂ q₁ p.2 := by
            intro p hpF
            have hpM := (Finset.mem_filter.mp hpF).1
            have hq₁p : hT₂.IsAncestor r₂ q₁ p.2 := (Finset.mem_filter.mp hpF).2
            refine ⟨?_, hq₁p⟩
            by_cases hpP₁ : p.1 ∈ P₁
            · have hnot1 : ¬ TreeComparable hT₁ r₁ p.1 bstar := fun hcomp ↦
                (hD.si.comparable_iff hpM hbstar_q₁
                  (fun h ↦ hbstarA₁.2 ((Prod.mk.inj h).1 ▸ hpP₁))).mp hcomp (Or.inr hq₁p)
              have hlt := (strictAncestor_lowestAncestorOnPath_iff_not_comparable hT₁ r₁ P₁ hP₁
                hpP₁ hbstarA₁.2).mpr hnot1
              exact hT₁.isAncestor_trans hqstar_le_lbstar hlt.isAncestor
            · have hpP₂M : p.2 ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁) :=
                ⟨p.1, ⟨⟨p.2, hpM⟩, hpP₁⟩, hpM⟩
              have hnot2 : ¬ TreeComparable hT₂ r₂ qstar.2 p.2 := by
                rintro (h1 | h2)
                · by_cases heq : qstar.2 = p.2
                  · exact (Finset.mem_filter.mp hqstarG₂).2 (heq ▸ hq₁p)
                  · exact hD.no_anc qstar.2 (hG₂_A₂ qstar hqstarG₂) p.2 hpP₂M ⟨h1, heq⟩
                · exact (Finset.mem_filter.mp hqstarG₂).2 (hT₂.isAncestor_trans hq₁p h2)
              have hcomp1 : TreeComparable hT₁ r₁ qstar.1 p.1 :=
                (hD.si.comparable_iff hqstarM hpM
                  (fun h ↦ hpP₁ ((Prod.mk.inj h).1 ▸ hG₂_P₁ qstar hqstarG₂))).mpr hnot2
              rcases hcomp1 with h1 | h2
              · exact h1
              · exact (hpP₁ (hP₁.isAncestor_mem (hG₂_P₁ qstar hqstarG₂) h2)).elim
          have hF₂_sub_M : (F₂ : Set (V₁ × V₂)) ⊆ (M : Set (V₁ × V₂)) :=
            fun p hp ↦ (Finset.mem_filter.mp hp).1
          have hF₂_decomp : GoodDecomp hT₁ r₁ hT₂ r₂ F₂ qstar.1 q₁ P₁ P₂ hP₁ hP₂ :=
            { si := hD.si.mono hF₂_sub_M
              sub := hF₂_sub
              u_mem := hG₂_P₁ qstar hqstarG₂
              v_mem := hq₁P₂
              anti₁ := hD.anti₁.subset fun x ⟨⟨y, hy⟩, hx⟩ ↦ ⟨⟨y, hF₂_sub_M hy⟩, hx⟩
              anti₂ := hD.anti₂.subset fun y ⟨x, ⟨hxP₁, ⟨y', hy'⟩⟩, hxy⟩ ↦
                ⟨x, ⟨hxP₁, ⟨y', hF₂_sub_M hy'⟩⟩, hF₂_sub_M hxy⟩
              img_sub := fun y ⟨x, ⟨⟨y', hy'⟩, hx⟩, hxy⟩ ↦
                hD.img_sub ⟨x, ⟨⟨y', hF₂_sub_M hy'⟩, hx⟩, hF₂_sub_M hxy⟩
              no_anc := fun a ⟨x, ⟨hxP₁, ⟨y', hy'⟩⟩, hxa⟩ b ⟨x', ⟨⟨y'', hy''⟩, hx'⟩, hx'b⟩ ↦
                hD.no_anc a ⟨x, ⟨hxP₁, ⟨y', hF₂_sub_M hy'⟩⟩, hF₂_sub_M hxa⟩
                  b ⟨x', ⟨⟨y'', hF₂_sub_M hy''⟩, hx'⟩, hF₂_sub_M hx'b⟩ }
          have hbstar_F₂ : (bstar, q₁) ∈ F₂ :=
            Finset.mem_filter.mpr ⟨hbstar_q₁, hT₂.isAncestor_refl r₂ q₁⟩
          have hF₂_cond : P₁ ∩ domSet (F₂ : Set (V₁ × V₂)) = ∅ ∨
              ∃ b ∈ domSet (F₂ : Set (V₁ × V₂)) \ P₁,
                ∀ x ∈ P₁ ∩ domSet (F₂ : Set (V₁ × V₂)),
                  StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) x := by
            right
            refine ⟨bstar, ⟨⟨q₁, hbstar_F₂⟩, hbstarA₁.2⟩, ?_⟩
            rintro x ⟨hxP₁, ⟨w', hxw'⟩⟩
            have hq₁w' : hT₂.IsAncestor r₂ q₁ w' := (Finset.mem_filter.mp hxw').2
            have hnot1 : ¬ TreeComparable hT₁ r₁ x bstar := fun hcomp ↦
              (hD.si.comparable_iff (hF₂_sub_M hxw') hbstar_q₁
                (fun h ↦ hbstarA₁.2 ((Prod.mk.inj h).1 ▸ hxP₁))).mp hcomp (Or.inr hq₁w')
            exact (strictAncestor_lowestAncestorOnPath_iff_not_comparable hT₁ r₁ P₁ hP₁
              hxP₁ hbstarA₁.2).mpr hnot1
          have hlt : (sectorFinset hT₁ r₁ qstar.1).card + (sectorFinset hT₂ r₂ q₁).card < n := by
            have h1 := card_sectorFinset_le_of_isAncestor hT₁
              ((mem_sectorFinset_iff hT₁).mp hu''_sub)
            have h2 := card_sectorFinset_lt_of_strictAncestor hT₂ hvq₁
            omega
          have hF₂w_le : mappingWeight w F₂ ≤ siDPAux hT₁ r₁ hT₂ r₂ w false qstar.1 q₁ :=
            ih _ hlt false qstar.1 q₁ F₂ P₁ P₂ hP₁ hP₂ rfl hF₂_decomp hF₂_cond
          refine le_trans ?_ (le_max_left _ _)
          have hpair : (q₁, qstar.1) ∈ strictSectorFinset hT₂ r₂ v ×ˢ sectorFinset hT₁ r₁ u :=
            Finset.mem_product.mpr ⟨(mem_strictSectorFinset_iff hT₂).mpr hvq₁, hu''_sub⟩
          calc
            mappingWeight w M = mappingWeight w F₂ + mappingWeight w G₂ := by
              rw [hM_eq, mappingWeight_union w hFG_disj]
            _ ≤ siDPAux hT₁ r₁ hT₂ r₂ w false qstar.1 q₁ +
                  ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ q₁),
                    ∑ y ∈ sideChildrenFin hT₂ r₂ v q₁ x,
                      alphaMax₂ hT₁ r₁ hT₂ r₂ w y u qstar.1 := add_le_add hF₂w_le hG₂w_le
            _ ≤ _ := le_maxFinset hpair (fun p ↦
                siDPAux hT₁ r₁ hT₂ r₂ w false p.2 p.1 +
                  ∑ x ∈ pathIntervalFinset hT₂ r₂ v (hT₂.treeParent r₂ p.1),
                    ∑ y ∈ sideChildrenFin hT₂ r₂ v p.1 x,
                      alphaMax₂ hT₁ r₁ hT₂ r₂ w y u p.2)
        · refine (mappingWeight_le_base_true hD fun p hp ↦ ?_).trans (le_max_right _ _)
          by_contra hpP₁
          exact hP₂M ⟨p.2, p.1, ⟨⟨p.2, hp⟩, hpP₁⟩, hp⟩

/-- Optimality of the repaired DP: every si-antimatching has weight at most `siDPOpt`. -/
theorem mappingWeight_le_siDPOpt {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {w : V₁ → V₂ → R}
    {M : Finset (V₁ × V₂)} (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ (M : Set (V₁ × V₂))) :
    mappingWeight w M ≤ siDPOpt hT₁ r₁ hT₂ r₂ w := by
  classical
  obtain ⟨P₁, P₂, hmax, hP₂, hA₁, hA₂, hsub, hno_anc⟩ := decomposition_theorem_strong hM
  have hP₁ : IsRootToLeafPath hT₁ r₁ P₁ := (isMaximalPath_iff.mp hmax).1
  have hD : GoodDecomp hT₁ r₁ hT₂ r₂ M r₁ r₂ P₁ P₂ hP₁ hP₂ :=
    { si := hM
      sub := fun p _ ↦ ⟨hT₁.isAncestor_root r₁ p.1, hT₂.isAncestor_root r₂ p.2⟩
      u_mem := hP₁.root_mem
      v_mem := hP₂.root_mem
      anti₁ := hA₁
      anti₂ := hA₂
      img_sub := hsub
      no_anc := hno_anc }
  rw [siDPOpt_eq]
  by_cases hP₁M : (P₁ ∩ domSet (M : Set (V₁ × V₂))).Nonempty
  · by_cases hA₁ne : (domSet (M : Set (V₁ × V₂)) \ P₁).Nonempty
    · let S₁ : Finset V₁ := Finset.univ.filter fun x ↦ x ∈ P₁ ∩ domSet (M : Set (V₁ × V₂))
      have hS₁ : S₁.Nonempty := by
        obtain ⟨x, hx⟩ := hP₁M
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      obtain ⟨p₁, hp₁S, hp₁min⟩ := S₁.exists_min_image (T₁.vertexLength r₁) hS₁
      have hp₁ : p₁ ∈ P₁ ∩ domSet (M : Set (V₁ × V₂)) := (Finset.mem_filter.mp hp₁S).2
      have hp₁_le : ∀ x ∈ P₁ ∩ domSet (M : Set (V₁ × V₂)), hT₁.IsAncestor r₁ p₁ x := by
        intro x hx
        rcases hP₁.comparable hp₁.1 hx.1 with h1 | h2
        · exact h1
        · by_cases heq : x = p₁
          · exact heq ▸ hT₁.isAncestor_refl r₁ p₁
          · exfalso
            have hlt := hT₁.vertexLength_lt_of_isAncestor_ne h2 heq
            have hle := hp₁min x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
            omega
      obtain ⟨a₀, ha₀⟩ := hA₁ne
      obtain ⟨z₀, ha₀z₀⟩ := ha₀.1
      let S₂ : Finset V₂ := Finset.univ.filter fun z ↦
        z ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁)
      have hS₂ : S₂.Nonempty :=
        ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, ⟨a₀, ha₀, ha₀z₀⟩⟩⟩
      obtain ⟨q₁, hq₁S, hq₁min⟩ := S₂.exists_min_image (T₂.vertexLength r₂) hS₂
      have hq₁ : q₁ ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁) :=
        (Finset.mem_filter.mp hq₁S).2
      have hq₁_le : ∀ z ∈ relImage (M : Set (V₁ × V₂)) (domSet (M : Set (V₁ × V₂)) \ P₁),
          hT₂.IsAncestor r₂ q₁ z := by
        intro z hz
        rcases hP₂.comparable (hsub hq₁) (hsub hz) with h1 | h2
        · exact h1
        · by_cases heq : z = q₁
          · exact heq ▸ hT₂.isAncestor_refl r₂ q₁
          · exfalso
            have hlt := hT₂.vertexLength_lt_of_isAncestor_ne h2 heq
            have hle := hq₁min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
            omega
      rcases wlogl_exists_lowestAncestor_lt_min hM hP₁ hP₂ hsub hp₁ hq₁ with
        ⟨b, hb, hblt⟩ | ⟨c, hc, hclt⟩
      · refine le_trans ?_ (le_max_left _ _)
        exact mappingWeight_le_siDPAux_of_goodDecomp _ false r₁ r₂ M P₁ P₂ hP₁ hP₂ rfl hD
          (Or.inr ⟨b, hb, fun x hx ↦
            strictAncestor_of_strictAncestor_of_isAncestor hblt (hp₁_le x hx)⟩)
      · refine le_trans ?_ (le_max_right _ _)
        exact mappingWeight_le_siDPAux_of_goodDecomp _ true r₁ r₂ M P₁ P₂ hP₁ hP₂ rfl hD
          (Or.inr ⟨c, hc, fun z hz ↦
            strictAncestor_of_strictAncestor_of_isAncestor hclt (hq₁_le z hz)⟩)
    · refine le_trans ?_ (le_max_right _ _)
      exact mappingWeight_le_siDPAux_of_goodDecomp _ true r₁ r₂ M P₁ P₂ hP₁ hP₂ rfl hD
        (Or.inl (Set.not_nonempty_iff_eq_empty.mp hA₁ne))
  · refine le_trans ?_ (le_max_left _ _)
    exact mappingWeight_le_siDPAux_of_goodDecomp _ false r₁ r₂ M P₁ P₂ hP₁ hP₂ rfl hD
      (Or.inl (Set.not_nonempty_iff_eq_empty.mp hP₁M))

/-- **Theorem 2.3 (`thmdp`, `main.tex:375-385`) — Sharp Repaired Form**:
For any two finite rooted trees `(T₁, r₁)`, `(T₂, r₂)` and any weight function `w : V₁ → V₂ → R`
into a linearly ordered commutative additive monoid, the maximum weight of an si-antimatching
equals `max (f_rep(r₁, r₂)) (f_rep(r₂, r₁))`. -/
theorem thmdp_repaired (hT₁ : T₁.IsTree) (r₁ : V₁) (hT₂ : T₂.IsTree) (r₂ : V₂)
    (w : V₁ → V₂ → R) :
    maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w = siDPOpt hT₁ r₁ hT₂ r₂ w := by
  apply le_antisymm
  · refine maxWeightSiAntimatching_le ?_ (fun M hM ↦ mappingWeight_le_siDPOpt hM)
    rw [siDPOpt_eq]
    exact (zero_le_siDPAux hT₁ r₁ hT₂ r₂ w false r₁ r₂).trans (le_max_left _ _)
  · exact siDPOpt_le_maxWeightSiAntimatching hT₁ r₁ hT₂ r₂ w

end RepairedDPProof

end Papers.arxiv_2107_08292
