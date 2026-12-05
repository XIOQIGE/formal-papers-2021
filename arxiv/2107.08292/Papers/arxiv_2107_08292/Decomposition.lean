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

public import Papers.arxiv_2107_08292.Defs

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Structural Decomposition and Order Theorems for Si-Antimatchings

This module formalizes Section 2.1 and the structural order results of Section 2.2 of
*Anti Tai Mapping for Unordered Labeled Trees* (`arXiv:2107.08292`):

- **Lemma 2.1 (`lm:antichain`, `main.tex:238-249`)**: `antichain_sdiff_maximalPath` — for a maximal
  root-to-leaf path `P₁`, `V₁^M \ P₁` is an antichain.
- **Lemma 2.2 (`lm:antichain2path`, `main.tex:250-259`)**: `exists_rootToLeafPath_image_antichain`
  — for an antichain `A ⊆ V₁^M`, either `M(A)` or `M(A \ {x})` for some `x ∈ A` lies on a single
  root-to-leaf path in `T₂`.
- **Lemma 2.3 (`lm2:antichain2path`, `main.tex:269-283`)**: `exists_maximalPath_image_sdiff_on_path`
  — there exists a maximal root-to-leaf path `P₁` whose complement image `M(V₁^M \ P₁)` lies on a
  root-to-leaf path in `T₂`.
- **Theorem 2.1 (`decomposition_theorem`, `main.tex:293-297`)**: `decomposition_theorem` —
  existence of the path/antichain decomposition of any si-antimatching, together with the
  strengthened form `decomposition_theorem_strong` ensuring no vertex of `M(P₁^M)` is a strict
  ancestor of a vertex of `M(A₁)`.
- **Definition 2.2 & Theorem 2.2 (`thm2`, `main.tex:302-326`)**: `thm2_literal_counterexample`
  exhibits a concrete 3-vertex vs. 2-vertex tree counterexample to the forward direction of the
  literal statement of Theorem 2.2 when a vertex of `A₂` lies strictly above `P₂^M` on `P₂`;
  `thm2_repaired` proves the exact equivalence under the sharp no-strict-ancestor condition
  (guaranteed by `decomposition_theorem_strong`), and `path_equiv_class_order` formalizes the
  unnumbered equivalence-class ordering observation (`main.tex:346-349`).
- **Lemma 2.4 (`wlogl`, `main.tex:366-372`)**: `wlogl_exists_lowestAncestor_lt_min` — when both
  `P₁^M` and `P₂^M` are nonempty, either `l(b₁) < p₁` or `l(c₁) < q₁`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-! ### Section 2.1: Decomposition Theorem -/

section DecompositionSection

variable {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- **Lemma 2.1 (`lm:antichain`, `main.tex:238-249`)**: For any si-antimatching `M` and maximal
root-to-leaf path `P₁` in `(T₁, r₁)`, the complement `V₁^M \ P₁` is an antichain. -/
theorem antichain_sdiff_maximalPath [Finite V₁]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {P₁ : Set V₁}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hmax : IsMaximalPath hT₁ r₁ M P₁) :
    IsAntichain (hT₁.IsAncestor r₁) (domSet M \ P₁) := by
  classical
  have := Fintype.ofFinite V₁
  rw [isMaximalPath_iff] at hmax
  obtain ⟨hP₁, hcard⟩ := hmax
  intro x hx y hy hxy hanc
  obtain ⟨hxM, hxP₁⟩ := hx
  obtain ⟨hyM, hyP₁⟩ := hy
  obtain ⟨P', hP', hyP'⟩ := exists_isRootToLeafPath_containing hT₁ r₁ y
  have hxP' : x ∈ P' := hP'.isAncestor_mem hyP' hanc
  let A : Finset V₁ := Finset.univ.filter (fun w ↦ w ∈ P₁ ∩ domSet M)
  let B : Finset V₁ := Finset.univ.filter (fun w ↦ w ∈ P' ∩ domSet M)
  have hAcard : Set.ncard (P₁ ∩ domSet M) = A.card := by
    rw [← Set.ncard_coe_finset A]
    congr 1
    ext w
    simp [A]
  have hBcard : Set.ncard (P' ∩ domSet M) = B.card := by
    rw [← Set.ncard_coe_finset B]
    congr 1
    ext w
    simp [B]
  have hBA : B.card ≤ A.card := by
    rw [← hAcard, ← hBcard]
    exact hcard P' hP'
  have hxy_sub : ({x, y} : Finset V₁) ⊆ B \ A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp [A, B, hxP', hxM, hxP₁]
    · simp [A, B, hyP', hyM, hyP₁]
  have h2_le_BA : 2 ≤ (B \ A).card := by
    calc
      2 = ({x, y} : Finset V₁).card := (Finset.card_pair hxy).symm
      _ ≤ (B \ A).card := Finset.card_le_card hxy_sub
  have h2_le_AB : 2 ≤ (A \ B).card := by
    have hsplitA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have hsplitB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at hsplitB
    omega
  have h1lt : 1 < (A \ B).card := by omega
  obtain ⟨u, huAB, v, hvAB, huv⟩ := Finset.one_lt_card.mp h1lt
  have huA : u ∈ P₁ ∧ u ∈ domSet M := by
    simpa [A] using (Finset.mem_sdiff.mp huAB).1
  have huB : u ∉ P' := by
    intro hmem
    exact (Finset.mem_sdiff.mp huAB).2 (by simp [B, hmem, huA.2])
  have hvA : v ∈ P₁ ∧ v ∈ domSet M := by
    simpa [A] using (Finset.mem_sdiff.mp hvAB).1
  have hvB : v ∉ P' := by
    intro hmem
    exact (Finset.mem_sdiff.mp hvAB).2 (by simp [B, hmem, hvA.2])
  have not_comp_xy : ∀ w, w ∈ P₁ → w ∉ P' →
      ¬ TreeComparable hT₁ r₁ w x ∧ ¬ TreeComparable hT₁ r₁ w y := by
    intro w hwP₁ hwP'
    refine ⟨?_, ?_⟩
    · rintro (hwx | hxw)
      · exact hwP' (hP'.isAncestor_mem hxP' hwx)
      · exact hxP₁ (hP₁.isAncestor_mem hwP₁ hxw)
    · rintro (hwy | hyw)
      · exact hwP' (hP'.isAncestor_mem hyP' hwy)
      · exact hyP₁ (hP₁.isAncestor_mem hwP₁ hyw)
  obtain ⟨hux, huy⟩ := not_comp_xy u huA.1 huB
  obtain ⟨hvx, hvy⟩ := not_comp_xy v hvA.1 hvB
  obtain ⟨x', hx'⟩ := hxM
  obtain ⟨y', hy'⟩ := hyM
  obtain ⟨u', hu'⟩ := huA.2
  obtain ⟨v', hv'⟩ := hvA.2
  have hx'y' : ¬ TreeComparable hT₂ r₂ x' y' :=
    (hM.comparable_iff hx' hy' (fun h ↦ hxy (congrArg Prod.fst h))).mp (Or.inl hanc)
  have hu'x' : TreeComparable hT₂ r₂ u' x' := by
    by_contra hnot
    exact hux ((hM.comparable_iff hu' hx' (fun h ↦ hxP₁ ((Prod.mk.inj h).1 ▸ huA.1))).mpr hnot)
  have hu'y' : TreeComparable hT₂ r₂ u' y' := by
    by_contra hnot
    exact huy ((hM.comparable_iff hu' hy' (fun h ↦ hyP₁ ((Prod.mk.inj h).1 ▸ huA.1))).mpr hnot)
  have hv'x' : TreeComparable hT₂ r₂ v' x' := by
    by_contra hnot
    exact hvx ((hM.comparable_iff hv' hx' (fun h ↦ hxP₁ ((Prod.mk.inj h).1 ▸ hvA.1))).mpr hnot)
  have hv'y' : TreeComparable hT₂ r₂ v' y' := by
    by_contra hnot
    exact hvy ((hM.comparable_iff hv' hy' (fun h ↦ hyP₁ ((Prod.mk.inj h).1 ▸ hvA.1))).mpr hnot)
  have hu'_anc : hT₂.IsAncestor r₂ u' x' :=
    (strictAncestor_of_comparable_of_not_comparable hT₂ hu'x' hu'y' hx'y').1.isAncestor
  have hv'_anc : hT₂.IsAncestor r₂ v' x' :=
    (strictAncestor_of_comparable_of_not_comparable hT₂ hv'x' hv'y' hx'y').1.isAncestor
  have hu'v' : TreeComparable hT₂ r₂ u' v' :=
    isAncestor_comparable_of_isAncestor_right hT₂ hu'_anc hv'_anc
  have huv_comp : TreeComparable hT₁ r₁ u v := hP₁.comparable huA.1 hvA.1
  exact (hM.comparable_iff hu' hv' (fun h ↦ huv (congrArg Prod.fst h))).mp huv_comp hu'v'

/-- **Lemma 2.2 (`lm:antichain2path`, `main.tex:250-259`)**: For any si-antimatching `M` and
antichain `A ⊆ V₁^M`, either `M(A)` lies on a single root-to-leaf path in `T₂`, or there exists
`x ∈ A` such that `M(A \ {x})` lies on a single root-to-leaf path in `T₂`. -/
theorem exists_rootToLeafPath_image_antichain [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {A : Set V₁}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hA : IsAntichain (hT₁.IsAncestor r₁) A) :
    (∃ P₂, IsRootToLeafPath hT₂ r₂ P₂ ∧ relImage M A ⊆ P₂) ∨
      ∃ x ∈ A, ∃ P₂, IsRootToLeafPath hT₂ r₂ P₂ ∧ relImage M (A \ {x}) ⊆ P₂ := by
  by_cases hchain : ∀ u ∈ relImage M A, ∀ v ∈ relImage M A, TreeComparable hT₂ r₂ u v
  · exact Or.inl (exists_isRootToLeafPath_of_pairwise_comparable hT₂ r₂ hchain)
  · right
    push Not at hchain
    obtain ⟨u, ⟨x, hxA, hxu⟩, v, ⟨y, hyA, hyv⟩, huv⟩ := hchain
    have hxy : x = y := by
      by_contra hne
      have hnot : ¬ TreeComparable hT₁ r₁ x y := by
        rintro (h1 | h2)
        · exact hA hxA hyA hne h1
        · exact hA hyA hxA (Ne.symm hne) h2
      have hcomp : TreeComparable hT₂ r₂ u v := by
        by_contra hnot2
        exact hnot ((hM.comparable_iff hxu hyv (fun h ↦ hne (congrArg Prod.fst h))).mpr hnot2)
      exact huv hcomp
    subst hxy
    obtain ⟨P₂, hP₂, huP₂⟩ := exists_isRootToLeafPath_containing hT₂ r₂ u
    refine ⟨x, hxA, P₂, hP₂, ?_⟩
    rintro z ⟨w, ⟨hwA, hwx⟩, hwz⟩
    have hne : w ≠ x := hwx
    have hnot1 : ¬ TreeComparable hT₁ r₁ w x := by
      rintro (h1 | h2)
      · exact hA hwA hxA hne h1
      · exact hA hxA hwA (Ne.symm hne) h2
    have hzu : TreeComparable hT₂ r₂ z u := by
      by_contra hnot2
      exact hnot1 ((hM.comparable_iff hwz hxu (fun h ↦ hne (congrArg Prod.fst h))).mpr hnot2)
    have hzv : TreeComparable hT₂ r₂ z v := by
      by_contra hnot2
      exact hnot1 ((hM.comparable_iff hwz hyv (fun h ↦ hne (congrArg Prod.fst h))).mpr hnot2)
    have hzu_anc : hT₂.IsAncestor r₂ z u :=
      (strictAncestor_of_comparable_of_not_comparable hT₂ hzu hzv huv).1.isAncestor
    exact hP₂.isAncestor_mem huP₂ hzu_anc

/-- **Lemma 2.3 (`lm2:antichain2path`, `main.tex:269-283`)**: For any si-antimatching `M`, there
exists a maximal root-to-leaf path `P₁` in `(T₁, r₁)` such that `M(V₁^M \ P₁)` lies on a
root-to-leaf path in `(T₂, r₂)`. -/
theorem exists_maximalPath_image_sdiff_on_path [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M) :
    ∃ P₁, IsMaximalPath hT₁ r₁ M P₁ ∧
      ∃ P₂, IsRootToLeafPath hT₂ r₂ P₂ ∧ relImage M (domSet M \ P₁) ⊆ P₂ := by
  classical
  have := Fintype.ofFinite V₁
  obtain ⟨P₁', hmax'⟩ := exists_isMaximalPath hT₁ r₁ M
  have hA₁ : IsAntichain (hT₁.IsAncestor r₁) (domSet M \ P₁') :=
    antichain_sdiff_maximalPath hM hmax'
  by_cases hchain : ∀ u ∈ relImage M (domSet M \ P₁'),
      ∀ v ∈ relImage M (domSet M \ P₁'), TreeComparable hT₂ r₂ u v
  · exact ⟨P₁', hmax', exists_isRootToLeafPath_of_pairwise_comparable hT₂ r₂ hchain⟩
  · push Not at hchain
    obtain ⟨u', ⟨x, ⟨hxM, hxP₁'⟩, hxu'⟩, v', ⟨y, ⟨hyM, hyP₁'⟩, hyv'⟩, hu'v'⟩ := hchain
    have hxy : x = y := by
      by_contra hne
      have hnot1 : ¬ TreeComparable hT₁ r₁ x y := by
        rintro (h1 | h2)
        · exact hA₁ ⟨hxM, hxP₁'⟩ ⟨hyM, hyP₁'⟩ hne h1
        · exact hA₁ ⟨hyM, hyP₁'⟩ ⟨hxM, hxP₁'⟩ (Ne.symm hne) h2
      have hcomp : TreeComparable hT₂ r₂ u' v' := by
        by_contra hnot2
        exact hnot1 ((hM.comparable_iff hxu' hyv' (fun h ↦ hne (congrArg Prod.fst h))).mpr hnot2)
      exact hu'v' hcomp
    subst hxy
    obtain ⟨P₁, hP₁, hxP₁⟩ := exists_isRootToLeafPath_containing hT₁ r₁ x
    rw [isMaximalPath_iff] at hmax'
    obtain ⟨hP₁', hcard'⟩ := hmax'
    -- At most one vertex of `P₁' ∩ domSet M` lies outside `P₁`.
    have hsubsing : ∀ u ∈ (P₁' ∩ domSet M) \ P₁, ∀ v ∈ (P₁' ∩ domSet M) \ P₁, u = v := by
      rintro u ⟨⟨huP₁', huM⟩, huP₁⟩ v ⟨⟨hvP₁', hvM⟩, hvP₁⟩
      by_contra huv
      have hux : ¬ TreeComparable hT₁ r₁ u x := by
        rintro (h1 | h2)
        · exact huP₁ (hP₁.isAncestor_mem hxP₁ h1)
        · exact hxP₁' (hP₁'.isAncestor_mem huP₁' h2)
      have hvx : ¬ TreeComparable hT₁ r₁ v x := by
        rintro (h1 | h2)
        · exact hvP₁ (hP₁.isAncestor_mem hxP₁ h1)
        · exact hxP₁' (hP₁'.isAncestor_mem hvP₁' h2)
      obtain ⟨yu, hyu⟩ := huM
      obtain ⟨yv, hyv⟩ := hvM
      have hyu_u' : TreeComparable hT₂ r₂ yu u' := by
        by_contra hnot
        exact hux ((hM.comparable_iff hyu hxu' (fun h ↦ hxP₁' ((Prod.mk.inj h).1 ▸ huP₁'))).mpr
          hnot)
      have hyu_v' : TreeComparable hT₂ r₂ yu v' := by
        by_contra hnot
        exact hux ((hM.comparable_iff hyu hyv' (fun h ↦ hxP₁' ((Prod.mk.inj h).1 ▸ huP₁'))).mpr
          hnot)
      have hyv_u' : TreeComparable hT₂ r₂ yv u' := by
        by_contra hnot
        exact hvx ((hM.comparable_iff hyv hxu' (fun h ↦ hxP₁' ((Prod.mk.inj h).1 ▸ hvP₁'))).mpr
          hnot)
      have hyv_v' : TreeComparable hT₂ r₂ yv v' := by
        by_contra hnot
        exact hvx ((hM.comparable_iff hyv hyv' (fun h ↦ hxP₁' ((Prod.mk.inj h).1 ▸ hvP₁'))).mpr
          hnot)
      have hyu_anc : hT₂.IsAncestor r₂ yu u' :=
        (strictAncestor_of_comparable_of_not_comparable hT₂ hyu_u' hyu_v' hu'v').1.isAncestor
      have hyv_anc : hT₂.IsAncestor r₂ yv u' :=
        (strictAncestor_of_comparable_of_not_comparable hT₂ hyv_u' hyv_v' hu'v').1.isAncestor
      have hyuv : TreeComparable hT₂ r₂ yu yv :=
        isAncestor_comparable_of_isAncestor_right hT₂ hyu_anc hyv_anc
      have huv_comp : TreeComparable hT₁ r₁ u v := hP₁'.comparable huP₁' hvP₁'
      exact (hM.comparable_iff hyu hyv (fun h ↦ huv (congrArg Prod.fst h))).mp huv_comp hyuv
    -- Hence `P₁` has at least as many vertices of `domSet M` as `P₁'`, so `P₁` is also maximal.
    have hP₁_max : IsMaximalPath hT₁ r₁ M P₁ := by
      rw [isMaximalPath_iff]
      refine ⟨hP₁, fun P'' hP'' ↦ (hcard' P'' hP'').trans ?_⟩
      let A : Finset V₁ := Finset.univ.filter (fun w ↦ w ∈ P₁' ∩ domSet M)
      let B : Finset V₁ := Finset.univ.filter (fun w ↦ w ∈ P₁ ∩ domSet M)
      have hAcard : Set.ncard (P₁' ∩ domSet M) = A.card := by
        rw [← Set.ncard_coe_finset A]; congr 1; ext w; simp [A]
      have hBcard : Set.ncard (P₁ ∩ domSet M) = B.card := by
        rw [← Set.ncard_coe_finset B]; congr 1; ext w; simp [B]
      rw [hAcard, hBcard]
      have hAB_le1 : (A \ B).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        have hu1 : u ∈ (P₁' ∩ domSet M) \ P₁ := by
          have hmem := Finset.mem_sdiff.mp hu
          have h1 : u ∈ P₁' ∧ u ∈ domSet M := by simpa [A] using hmem.1
          have h2 : u ∉ P₁ := fun hp ↦ hmem.2 (by simp [B, hp, h1.2])
          exact ⟨h1, h2⟩
        have hv1 : v ∈ (P₁' ∩ domSet M) \ P₁ := by
          have hmem := Finset.mem_sdiff.mp hv
          have h1 : v ∈ P₁' ∧ v ∈ domSet M := by simpa [A] using hmem.1
          have h2 : v ∉ P₁ := fun hp ↦ hmem.2 (by simp [B, hp, h1.2])
          exact ⟨h1, h2⟩
        exact hsubsing u hu1 v hv1
      have hxBA : x ∈ B \ A := by simp [A, B, hxP₁, hxM, hxP₁']
      have h1_le_BA : 1 ≤ (B \ A).card := Finset.one_le_card.mpr ⟨x, hxBA⟩
      have hsplitA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
      have hsplitB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at hsplitB
      omega
    -- Every `w ∈ domSet M \ P₁` is incomparable with `x`, so its image lies on `[r₂, u']`.
    obtain ⟨P₂, hP₂, hu'P₂⟩ := exists_isRootToLeafPath_containing hT₂ r₂ u'
    refine ⟨P₁, hP₁_max, P₂, hP₂, ?_⟩
    rintro z ⟨w, ⟨hwM, hwP₁⟩, hwz⟩
    have hwx : ¬ TreeComparable hT₁ r₁ w x := by
      rintro (h1 | h2)
      · exact hwP₁ (hP₁.isAncestor_mem hxP₁ h1)
      · have hwP₁' : w ∉ P₁' := fun h ↦ hxP₁' (hP₁'.isAncestor_mem h h2)
        have hne : x ≠ w := fun h ↦ hwP₁ (h ▸ hxP₁)
        exact hA₁ ⟨hxM, hxP₁'⟩ ⟨hwM, hwP₁'⟩ hne h2
    have hzu' : TreeComparable hT₂ r₂ z u' := by
      by_contra hnot
      exact hwx ((hM.comparable_iff hwz hxu' (fun h ↦ hwP₁ ((Prod.mk.inj h).1.symm ▸ hxP₁))).mpr
        hnot)
    have hzv' : TreeComparable hT₂ r₂ z v' := by
      by_contra hnot
      exact hwx ((hM.comparable_iff hwz hyv' (fun h ↦ hwP₁ ((Prod.mk.inj h).1.symm ▸ hxP₁))).mpr
        hnot)
    have hzu'_anc : hT₂.IsAncestor r₂ z u' :=
      (strictAncestor_of_comparable_of_not_comparable hT₂ hzu' hzv' hu'v').1.isAncestor
    exact hP₂.isAncestor_mem hu'P₂ hzu'_anc

/-- For any root-to-leaf path `P₁` and si-antimatching `M`, the image `M(P₁ ∩ V₁^M)` is an
antichain in `(T₂, r₂)`. -/
theorem antichain_image_path_inter_domSet
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {P₁ : Set V₁}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hP₁ : IsRootToLeafPath hT₁ r₁ P₁) :
    IsAntichain (hT₂.IsAncestor r₂) (relImage M (P₁ ∩ domSet M)) := by
  rintro y₁ ⟨x₁, ⟨hx₁P₁, _⟩, hx₁y₁⟩ y₂ ⟨x₂, ⟨hx₂P₁, _⟩, hx₂y₂⟩ hy₁₂ hanc
  have hcomp₁ : TreeComparable hT₁ r₁ x₁ x₂ := hP₁.comparable hx₁P₁ hx₂P₁
  have hne : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦ hy₁₂ (congrArg Prod.snd h)
  exact (hM.comparable_iff hx₁y₁ hx₂y₂ hne).mp hcomp₁ (Or.inl hanc)

/-- **Theorem 2.1 (Decomposition theorem, `decomposition_theorem`, `main.tex:293-297`)**:
For any si-antimatching `M`, there exist root-to-leaf paths `P₁` in `T₁` and `P₂` in `T₂` such
that `V₁^M` is partitioned into `P₁^M = P₁ ∩ V₁^M` and the antichain `A₁ = V₁^M \ P₁`, while
`A₂ = M(P₁^M)` is an antichain in `T₂` and `P₂^M = M(A₁)` lies on `P₂`. -/
theorem decomposition_theorem [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M) :
    ∃ P₁ P₂, IsRootToLeafPath hT₁ r₁ P₁ ∧ IsRootToLeafPath hT₂ r₂ P₂ ∧
      IsAntichain (hT₁.IsAncestor r₁) (domSet M \ P₁) ∧
      IsAntichain (hT₂.IsAncestor r₂) (relImage M (P₁ ∩ domSet M)) ∧
      relImage M (domSet M \ P₁) ⊆ P₂ := by
  obtain ⟨P₁, hmax, P₂, hP₂, hsub⟩ := exists_maximalPath_image_sdiff_on_path hM
  have hP₁ : IsRootToLeafPath hT₁ r₁ P₁ := (isMaximalPath_iff.mp hmax).1
  exact ⟨P₁, P₂, hP₁, hP₂, antichain_sdiff_maximalPath hM hmax,
    antichain_image_path_inter_domSet hM hP₁, hsub⟩

/-- **Strengthened Decomposition Theorem**: Every si-antimatching `M` admits a maximal root-to-leaf
path `P₁` and a root-to-leaf path `P₂` satisfying Theorem 2.1 such that additionally no vertex of
`A₂ = M(P₁ ∩ V₁^M)` is a strict ancestor of any vertex of `P₂^M = M(V₁^M \ P₁)`. -/
theorem decomposition_theorem_strong [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M) :
    ∃ P₁ P₂, IsMaximalPath hT₁ r₁ M P₁ ∧ IsRootToLeafPath hT₂ r₂ P₂ ∧
      IsAntichain (hT₁.IsAncestor r₁) (domSet M \ P₁) ∧
      IsAntichain (hT₂.IsAncestor r₂) (relImage M (P₁ ∩ domSet M)) ∧
      relImage M (domSet M \ P₁) ⊆ P₂ ∧
      ∀ w ∈ relImage M (P₁ ∩ domSet M), ∀ u ∈ relImage M (domSet M \ P₁),
        ¬ StrictAncestor hT₂ r₂ w u := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  obtain ⟨P₁, hmax, P₂, hP₂, hsub⟩ := exists_maximalPath_image_sdiff_on_path hM
  have hP₁ : IsRootToLeafPath hT₁ r₁ P₁ := (isMaximalPath_iff.mp hmax).1
  have hA₁ : IsAntichain (hT₁.IsAncestor r₁) (domSet M \ P₁) :=
    antichain_sdiff_maximalPath hM hmax
  have hA₂ : IsAntichain (hT₂.IsAncestor r₂) (relImage M (P₁ ∩ domSet M)) :=
    antichain_image_path_inter_domSet hM hP₁
  by_cases hgood : ∀ w ∈ relImage M (P₁ ∩ domSet M), ∀ u ∈ relImage M (domSet M \ P₁),
      ¬ StrictAncestor hT₂ r₂ w u
  · exact ⟨P₁, P₂, hmax, hP₂, hA₁, hA₂, hsub, hgood⟩
  · push Not at hgood
    obtain ⟨w, hwA₂, u, huP₂M, hwu⟩ := hgood
    -- Choose the deepest element `umax` of `P₂^M = M(domSet M \ P₁)`.
    let S₂ : Finset V₂ := Finset.univ.filter (fun z ↦ z ∈ relImage M (domSet M \ P₁))
    have hS₂ : S₂.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huP₂M⟩⟩
    obtain ⟨umax, humaxS, hmax_umax⟩ := S₂.exists_max_image (T₂.vertexLength r₂) hS₂
    have humaxP₂M : umax ∈ relImage M (domSet M \ P₁) := (Finset.mem_filter.mp humaxS).2
    have hle_umax : ∀ z ∈ relImage M (domSet M \ P₁), hT₂.IsAncestor r₂ z umax := by
      intro z hz
      rcases hP₂.comparable (hsub hz) (hsub humaxP₂M) with hzu | huz
      · exact hzu
      · by_cases heq : umax = z
        · exact heq ▸ hT₂.isAncestor_refl r₂ z
        · exfalso
          have hlt := hT₂.vertexLength_lt_of_isAncestor_ne huz heq
          have hle := hmax_umax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
          omega
    have hw_lt_umax : StrictAncestor hT₂ r₂ w umax :=
      strictAncestor_of_strictAncestor_of_isAncestor hwu (hle_umax u huP₂M)
    obtain ⟨x, ⟨hxP₁, hxM⟩, hxw⟩ := hwA₂
    have ⟨ystar, ⟨hystarM, hystarP₁⟩, hystar_u⟩ := humaxP₂M
    have hxy_ne : x ≠ ystar := fun h ↦ hystarP₁ (h ▸ hxP₁)
    have hxy_not : ¬ TreeComparable hT₁ r₁ x ystar := by
      intro hcomp
      exact (hM.comparable_iff hxw hystar_u (fun h ↦ hxy_ne (Prod.mk.inj h).1)).mp
        hcomp hw_lt_umax.comparable
    -- Every other vertex `x' ∈ P₁^M \ {x}` is a strict ancestor of `ystar`.
    have hother_anc : ∀ x' ∈ P₁ ∩ domSet M, x' ≠ x → hT₁.IsAncestor r₁ x' ystar := by
      rintro x' ⟨hx'P₁, hx'M⟩ hx'ne
      obtain ⟨w', hx'w'⟩ := hx'M
      have hww' : ¬ TreeComparable hT₂ r₂ w w' :=
        (hM.comparable_iff hxw hx'w' (fun h ↦ hx'ne (Prod.mk.inj h).1.symm)).mp
          (hP₁.comparable hxP₁ hx'P₁)
      have hx'y_comp : TreeComparable hT₁ r₁ x' ystar := by
        by_contra hnot
        have hw'u : TreeComparable hT₂ r₂ w' umax := by
          by_contra hnot2
          exact hnot ((hM.comparable_iff hx'w' hystar_u
            (fun h ↦ hystarP₁ ((Prod.mk.inj h).1 ▸ hx'P₁))).mpr hnot2)
        rcases hw'u with hw'le | hule
        · exact hww' (isAncestor_comparable_of_isAncestor_right hT₂ hw_lt_umax.isAncestor hw'le)
        · exact hww' (Or.inl (hT₂.isAncestor_trans hw_lt_umax.isAncestor hule))
      rcases hx'y_comp with h1 | h2
      · exact h1
      · exact (hystarP₁ (hP₁.isAncestor_mem hx'P₁ h2)).elim
    -- Swap `x` out for `ystar` using a root-to-leaf path `P₁'` through `ystar`.
    obtain ⟨P₁', hP₁', hystarP₁'⟩ := exists_isRootToLeafPath_containing hT₁ r₁ ystar
    have hx_notP₁' : x ∉ P₁' := fun h ↦ hxy_not (hP₁'.comparable h hystarP₁')
    have hP₁'_inter : P₁' ∩ domSet M = insert ystar ((P₁ ∩ domSet M) \ {x}) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzP₁', hzM⟩
        by_cases hzP₁ : z ∈ P₁
        · exact Or.inr ⟨⟨hzP₁, hzM⟩, fun h ↦ hx_notP₁' (h ▸ hzP₁')⟩
        · left
          by_contra hne
          rcases hP₁'.comparable hzP₁' hystarP₁' with h1 | h2
          · exact hA₁ ⟨hzM, hzP₁⟩ ⟨hystarM, hystarP₁⟩ hne h1
          · exact hA₁ ⟨hystarM, hystarP₁⟩ ⟨hzM, hzP₁⟩ (Ne.symm hne) h2
      · rintro (rfl | ⟨⟨hzP₁, hzM⟩, hzx⟩)
        · exact ⟨hystarP₁', hystarM⟩
        · exact ⟨hP₁'.isAncestor_mem hystarP₁' (hother_anc z ⟨hzP₁, hzM⟩ hzx), hzM⟩
    -- `P₁'` has the same cardinality intersection with `domSet M`, hence is also maximal.
    have hmax' : IsMaximalPath hT₁ r₁ M P₁' := by
      rw [isMaximalPath_iff] at hmax ⊢
      refine ⟨hP₁', fun P'' hP'' ↦ (hmax.2 P'' hP'').trans ?_⟩
      rw [hP₁'_inter]
      have hx_mem : x ∈ P₁ ∩ domSet M := ⟨hxP₁, hxM⟩
      have hystar_not : ystar ∉ (P₁ ∩ domSet M) \ {x} := fun h ↦ hystarP₁ h.1.1
      have hfin : (P₁ ∩ domSet M).Finite := Set.toFinite _
      rw [Set.ncard_insert_of_notMem hystar_not (hfin.sdiff),
        Set.ncard_sdiff_singleton_of_mem hx_mem]
      have hpos : 1 ≤ Set.ncard (P₁ ∩ domSet M) :=
        Set.ncard_pos hfin |>.mpr ⟨x, hx_mem⟩
      omega
    -- `M(x) = {w}` and `M(ystar) = {umax}`.
    have hMx_eq : ∀ w', (x, w') ∈ M → w' = w := by
      intro w' hxw'
      by_contra hne
      have hww' : ¬ TreeComparable hT₂ r₂ w w' :=
        (hM.comparable_iff hxw hxw' (fun h ↦ hne (congrArg Prod.snd h).symm)).mp
          (treeComparable_refl hT₁ r₁ x)
      have hw'u : TreeComparable hT₂ r₂ w' umax := by
        by_contra hnot
        exact hxy_not ((hM.comparable_iff hxw' hystar_u
          (fun h ↦ hxy_ne (congrArg Prod.fst h))).mpr hnot)
      rcases hw'u with h1 | h2
      · exact hww' (isAncestor_comparable_of_isAncestor_right hT₂ hw_lt_umax.isAncestor h1)
      · exact hww' (Or.inl (hT₂.isAncestor_trans hw_lt_umax.isAncestor h2))
    have hMy_eq : ∀ z, (ystar, z) ∈ M → z = umax := by
      intro z hyz
      by_contra hne
      have hnot : ¬ TreeComparable hT₂ r₂ z umax :=
        (hM.comparable_iff hyz hystar_u (fun h ↦ hne (congrArg Prod.snd h))).mp
          (treeComparable_refl hT₁ r₁ ystar)
      exact hnot (hP₂.comparable (hsub ⟨ystar, ⟨hystarM, hystarP₁⟩, hyz⟩) (hsub humaxP₂M))
    -- Every `z ∈ M(domSet M \ P₁')` lies in `P₂` and satisfies `z ≤ umax`.
    have hsub' : relImage M (domSet M \ P₁') ⊆ P₂ ∧
        ∀ z ∈ relImage M (domSet M \ P₁'), hT₂.IsAncestor r₂ z umax := by
      have hle : ∀ z ∈ relImage M (domSet M \ P₁'), hT₂.IsAncestor r₂ z umax := by
        rintro z ⟨a, ⟨haM, haP₁'⟩, haz⟩
        by_cases haP₁ : a ∈ P₁
        · have hax : a = x := by
            by_contra hne
            exact haP₁' (hP₁'.isAncestor_mem hystarP₁' (hother_anc a ⟨haP₁, haM⟩ hne))
          subst hax
          rw [hMx_eq z haz]
          exact hw_lt_umax.isAncestor
        · exact hle_umax z ⟨a, ⟨haM, haP₁⟩, haz⟩
      exact ⟨fun z hz ↦ hP₂.isAncestor_mem (hsub humaxP₂M) (hle z hz), hle⟩
    refine ⟨P₁', P₂, hmax', hP₂, antichain_sdiff_maximalPath hM hmax',
      antichain_image_path_inter_domSet hM hP₁', hsub'.1, ?_⟩
    rintro w' ⟨a, ha, haw'⟩ z hz hlt
    rw [hP₁'_inter] at ha
    have hz_le : hT₂.IsAncestor r₂ z umax := hsub'.2 z hz
    have hw'_lt_u : StrictAncestor hT₂ r₂ w' umax :=
      strictAncestor_of_strictAncestor_of_isAncestor hlt hz_le
    rcases ha with rfl | ⟨⟨haP₁, haM⟩, hax⟩
    · rw [hMy_eq w' haw'] at hw'_lt_u
      exact strictAncestor_irrefl hT₂ r₂ umax hw'_lt_u
    · have hw'A₂ : w' ∈ relImage M (P₁ ∩ domSet M) := ⟨a, ⟨haP₁, haM⟩, haw'⟩
      have hcomp : TreeComparable hT₂ r₂ w' w :=
        isAncestor_comparable_of_isAncestor_right hT₂ hw'_lt_u.isAncestor hw_lt_umax.isAncestor
      have hww'_ne : w' ≠ w := by
        rintro rfl
        have hcomp₁ : TreeComparable hT₁ r₁ a x := hP₁.comparable haP₁ hxP₁
        exact (hM.comparable_iff haw' hxw (fun h ↦ hax (Prod.mk.inj h).1)).mp
          hcomp₁ (treeComparable_refl hT₂ r₂ w')
      rcases hcomp with h1 | h2
      · exact hA₂ hw'A₂ ⟨x, ⟨hxP₁, hxM⟩, hxw⟩ hww'_ne h1
      · exact hA₂ ⟨x, ⟨hxP₁, hxM⟩, hxw⟩ hw'A₂ (Ne.symm hww'_ne) h2

end DecompositionSection

/-! ### Section 2.2: Equivalence Classes, Theorem 2.2 (Counterexample & Repair), and Lemma 2.4 -/

section OrderTheorems

variable {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Equivalence class `B` of vertices in `A` sharing the same lowest ancestor `p` on path `P`
(Definition 2.2, `main.tex:302-306`). -/
def equivClassOnPath [Finite V₁] (hT₁ : T₁.IsTree) (r₁ : V₁)
    (P₁ : Set V₁) (hP₁ : IsRootToLeafPath hT₁ r₁ P₁) (A₁ : Set V₁) (p : V₁) : Set V₁ :=
  {x ∈ A₁ | lowestAncestorOnPath hT₁ r₁ P₁ hP₁ x = p}

/-- The set `L(x) = {l(y) | y ∈ M(x)}` of lowest ancestors on `P₂` of vertices in `M(x)`
(`main.tex:308`). -/
noncomputable def lowestAncImage [Finite V₂] (hT₂ : T₂.IsTree) (r₂ : V₂)
    (P₂ : Set V₂) (hP₂ : IsRootToLeafPath hT₂ r₂ P₂) (M : Set (V₁ × V₂)) (x : V₁) : Set V₂ :=
  lowestAncestorOnPath hT₂ r₂ P₂ hP₂ '' relImage M {x}

/-- **Theorem 2.2 (`thm2`, `main.tex:310-326`) — Sharp Repaired Form**:
Under the decomposition of `M` with the no-strict-ancestor condition
`∀ w ∈ M(P₁^M), ∀ u ∈ M(A₁), ¬ StrictAncestor hT₂ r₂ w u` (guaranteed by
`decomposition_theorem_strong`, and in particular whenever `M(P₁^M) ∩ P₂ = ∅`),
for every `x ∈ P₁^M` and `b ∈ A₁` with equivalence class `B = {y ∈ A₁ | l(y) = l(b)}`,
`l(b) < x ↔ ∀ u ∈ M(B), ∀ v ∈ L(x), u ≤ v`. -/
theorem thm2_repaired [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {P₁ : Set V₁} {P₂ : Set V₂}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hP₁ : IsRootToLeafPath hT₁ r₁ P₁) (hP₂ : IsRootToLeafPath hT₂ r₂ P₂)
    (hsub : relImage M (domSet M \ P₁) ⊆ P₂)
    (hno_anc : ∀ w ∈ relImage M (P₁ ∩ domSet M), ∀ u ∈ relImage M (domSet M \ P₁),
      ¬ StrictAncestor hT₂ r₂ w u)
    {x b : V₁} (hx : x ∈ P₁ ∩ domSet M) (hb : b ∈ domSet M \ P₁) :
    StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) x ↔
      ∀ u ∈ relImage M
          (equivClassOnPath hT₁ r₁ P₁ hP₁ (domSet M \ P₁)
            (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b)),
        ∀ v ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M x, hT₂.IsAncestor r₂ u v := by
  constructor
  · intro hlt u hu v hv
    obtain ⟨y, ⟨hyA₁, hly⟩, hyu⟩ := hu
    obtain ⟨w, ⟨x', hx', hx'w⟩, rfl⟩ := hv
    rw [Set.mem_singleton_iff] at hx'
    rw [hx'] at hx'w
    have hly_lt : StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ y) x := hly ▸ hlt
    have hnot1 : ¬ TreeComparable hT₁ r₁ x y :=
      (strictAncestor_lowestAncestorOnPath_iff_not_comparable hT₁ r₁ P₁ hP₁ hx.1 hyA₁.2).mp hly_lt
    have hne : (x, w) ≠ (y, u) := fun h ↦ hyA₁.2 ((Prod.mk.inj h).1 ▸ hx.1)
    have hcomp2 : TreeComparable hT₂ r₂ w u := by
      by_contra hnot2
      exact hnot1 ((hM.comparable_iff hx'w hyu hne).mpr hnot2)
    have huw : hT₂.IsAncestor r₂ u w := by
      rcases hcomp2 with hwu | huw
      · by_cases heq : w = u
        · exact heq ▸ hT₂.isAncestor_refl r₂ u
        · exact (hno_anc w ⟨x, hx, hx'w⟩ u ⟨y, hyA₁, hyu⟩ ⟨hwu, heq⟩).elim
      · exact huw
    have huP₂ : u ∈ P₂ := hsub ⟨y, hyA₁, hyu⟩
    exact isAncestor_lowestAncestorOnPath_of_mem hT₂ r₂ P₂ hP₂ huP₂ huw
  · intro hall
    obtain ⟨u, hbu⟩ := hb.1
    obtain ⟨w, hxw⟩ := hx.2
    have hu_mem : u ∈ relImage M
        (equivClassOnPath hT₁ r₁ P₁ hP₁ (domSet M \ P₁)
          (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b)) :=
      ⟨b, ⟨hb, rfl⟩, hbu⟩
    have hv_mem : lowestAncestorOnPath hT₂ r₂ P₂ hP₂ w ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M x :=
      ⟨w, ⟨x, Set.mem_singleton x, hxw⟩, rfl⟩
    have huv : hT₂.IsAncestor r₂ u (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ w) := hall u hu_mem _ hv_mem
    have huw : hT₂.IsAncestor r₂ u w :=
      hT₂.isAncestor_trans huv (lowestAncestorOnPath_isAncestor hT₂ r₂ P₂ hP₂ w)
    have hne : (x, w) ≠ (b, u) := fun h ↦ hb.2 ((Prod.mk.inj h).1 ▸ hx.1)
    have hnot1 : ¬ TreeComparable hT₁ r₁ x b := fun hcomp ↦
      (hM.comparable_iff hxw hbu hne).mp hcomp (Or.inr huw)
    exact (strictAncestor_lowestAncestorOnPath_iff_not_comparable hT₁ r₁ P₁ hP₁ hx.1 hb.2).mpr hnot1

/-- **Unnumbered order proposition (`main.tex:346-349`)**: Under the repaired hypotheses of
Theorem 2.2, if `x, y ∈ P₁^M` lie in distinct equivalence classes with respect to
`{l(b) | b ∈ A₁}` (i.e. some `b ∈ A₁` separates `x` and `y`), then
`x < y ↔ ∀ u ∈ L(x), ∀ v ∈ L(y), u < v`. -/
theorem path_equiv_class_order [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {P₁ : Set V₁} {P₂ : Set V₂}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hP₁ : IsRootToLeafPath hT₁ r₁ P₁) (hP₂ : IsRootToLeafPath hT₂ r₂ P₂)
    (hsub : relImage M (domSet M \ P₁) ⊆ P₂)
    (hno_anc : ∀ w ∈ relImage M (P₁ ∩ domSet M), ∀ u ∈ relImage M (domSet M \ P₁),
      ¬ StrictAncestor hT₂ r₂ w u)
    {x y : V₁} (hx : x ∈ P₁ ∩ domSet M) (hy : y ∈ P₁ ∩ domSet M)
    (hsep : ¬ ∀ b ∈ domSet M \ P₁,
      hT₁.IsAncestor r₁ x (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) ↔
        hT₁.IsAncestor r₁ y (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b)) :
    StrictAncestor hT₁ r₁ x y ↔
      ∀ u ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M x, ∀ v ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M y,
        StrictAncestor hT₂ r₂ u v := by
  have forward : ∀ a ∈ P₁ ∩ domSet M, ∀ c ∈ P₁ ∩ domSet M,
      StrictAncestor hT₁ r₁ a c →
      (∃ b ∈ domSet M \ P₁, hT₁.IsAncestor r₁ a (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) ∧
        StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) c) →
      ∀ u ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M a, ∀ v ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M c,
        StrictAncestor hT₂ r₂ u v := by
    intro a ha c hc _ ⟨b, hb, hal, hlc⟩ u hu v hv
    obtain ⟨z, hbz⟩ := hb.1
    have hz_mem : z ∈ relImage M
        (equivClassOnPath hT₁ r₁ P₁ hP₁ (domSet M \ P₁)
          (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b)) :=
      ⟨b, ⟨hb, rfl⟩, hbz⟩
    have hzv : hT₂.IsAncestor r₂ z v :=
      (thm2_repaired hM hP₁ hP₂ hsub hno_anc hc hb).mp hlc z hz_mem v hv
    obtain ⟨wa, ⟨a', ha', ha'w⟩, rfl⟩ := hu
    rw [Set.mem_singleton_iff] at ha'
    rw [ha'] at ha'w
    have hcomp_ab : TreeComparable hT₁ r₁ a b :=
      (comparable_iff_isAncestor_lowestAncestorOnPath hT₁ r₁ P₁ hP₁ ha.1 hb.2).mpr hal
    have hne : (a, wa) ≠ (b, z) := fun h ↦ hb.2 ((Prod.mk.inj h).1 ▸ ha.1)
    have hnot_wz : ¬ TreeComparable hT₂ r₂ wa z :=
      (hM.comparable_iff ha'w hbz hne).mp hcomp_ab
    have hzP₂ : z ∈ P₂ := hsub ⟨b, hb, hbz⟩
    have hlP₂ : lowestAncestorOnPath hT₂ r₂ P₂ hP₂ wa ∈ P₂ :=
      lowestAncestorOnPath_mem hT₂ r₂ P₂ hP₂ wa
    have hnot_zl : ¬ hT₂.IsAncestor r₂ z (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ wa) := fun hzl ↦
      hnot_wz (Or.inr (hT₂.isAncestor_trans hzl (lowestAncestorOnPath_isAncestor hT₂ r₂ P₂ hP₂ wa)))
    have hlz : StrictAncestor hT₂ r₂ (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ wa) z := by
      rcases hP₂.comparable hlP₂ hzP₂ with h1 | h2
      · exact ⟨h1, fun heq ↦ hnot_zl (heq ▸ hT₂.isAncestor_refl r₂ z)⟩
      · exact (hnot_zl h2).elim
    exact strictAncestor_of_strictAncestor_of_isAncestor hlz hzv
  push Not at hsep
  obtain ⟨b, hb, hiff⟩ := hsep
  have hxy_ne : x ≠ y := by
    rintro rfl
    rcases hiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  constructor
  · intro hxy
    have hxl : hT₁.IsAncestor r₁ x (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) := by
      rcases hiff with ⟨h1, _⟩ | ⟨hnot, hyl⟩
      · exact h1
      · exact (hnot (hT₁.isAncestor_trans hxy.isAncestor hyl)).elim
    have hnot_yl : ¬ hT₁.IsAncestor r₁ y (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) := by
      rcases hiff with ⟨_, h2⟩ | ⟨hnot, _⟩
      · exact h2
      · exact (hnot hxl).elim
    have hly : StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) y := by
      rcases hP₁.comparable (lowestAncestorOnPath_mem hT₁ r₁ P₁ hP₁ b) hy.1 with h1 | h2
      · exact ⟨h1, fun heq ↦ hnot_yl (heq ▸ hT₁.isAncestor_refl r₁ y)⟩
      · exact (hnot_yl h2).elim
    exact forward x hx y hy hxy ⟨b, hb, hxl, hly⟩
  · intro hall
    rcases hP₁.comparable hx.1 hy.1 with h1 | h2
    · exact ⟨h1, hxy_ne⟩
    · exfalso
      have hyx : StrictAncestor hT₁ r₁ y x := ⟨h2, Ne.symm hxy_ne⟩
      have hyl : hT₁.IsAncestor r₁ y (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) := by
        rcases hiff with ⟨hxl, hnot⟩ | ⟨_, h2⟩
        · exact (hnot (hT₁.isAncestor_trans hyx.isAncestor hxl)).elim
        · exact h2
      have hnot_xl : ¬ hT₁.IsAncestor r₁ x (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) := by
        rcases hiff with ⟨_, hnot⟩ | ⟨h1, _⟩
        · exact (hnot hyl).elim
        · exact h1
      have hlx : StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) x := by
        rcases hP₁.comparable (lowestAncestorOnPath_mem hT₁ r₁ P₁ hP₁ b) hx.1 with h3 | h4
        · exact ⟨h3, fun heq ↦ hnot_xl (heq ▸ hT₁.isAncestor_refl r₁ x)⟩
        · exact (hnot_xl h4).elim
      obtain ⟨wx, hwx⟩ := hx.2
      obtain ⟨wy, hwy⟩ := hy.2
      have hu : lowestAncestorOnPath hT₂ r₂ P₂ hP₂ wx ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M x :=
        ⟨wx, ⟨x, Set.mem_singleton x, hwx⟩, rfl⟩
      have hv : lowestAncestorOnPath hT₂ r₂ P₂ hP₂ wy ∈ lowestAncImage hT₂ r₂ P₂ hP₂ M y :=
        ⟨wy, ⟨y, Set.mem_singleton y, hwy⟩, rfl⟩
      have hlt1 := hall _ hu _ hv
      have hlt2 := forward y hy x hx hyx ⟨b, hb, hyl, hlx⟩ _ hv _ hu
      exact strictAncestor_irrefl hT₂ r₂ _ (strictAncestor_trans hlt1 hlt2)

/-- **Lemma 2.4 (`wlogl`, `main.tex:366-372`)**: If `p₁` is the minimal element of `P₁^M` and `q₁`
is the minimal element of `P₂^M = M(A₁)` (both nonempty), then either there exists `b ∈ A₁` with
`l(b) < p₁`, or there exists `c ∈ M(P₁^M)` with `l(c) < q₁`. -/
theorem wlogl_exists_lowestAncestor_lt_min [Finite V₁] [Finite V₂]
    {hT₁ : T₁.IsTree} {r₁ : V₁} {hT₂ : T₂.IsTree} {r₂ : V₂}
    {M : Set (V₁ × V₂)} {P₁ : Set V₁} {P₂ : Set V₂}
    (hM : IsSiAntimatching hT₁ r₁ hT₂ r₂ M)
    (hP₁ : IsRootToLeafPath hT₁ r₁ P₁) (hP₂ : IsRootToLeafPath hT₂ r₂ P₂)
    (hsub : relImage M (domSet M \ P₁) ⊆ P₂)
    {p₁ : V₁} {q₁ : V₂}
    (hp₁ : p₁ ∈ P₁ ∩ domSet M)
    (hq₁ : q₁ ∈ relImage M (domSet M \ P₁)) :
    (∃ b ∈ domSet M \ P₁, StrictAncestor hT₁ r₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) p₁) ∨
      (∃ c ∈ relImage M (P₁ ∩ domSet M),
        StrictAncestor hT₂ r₂ (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c) q₁) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hno1, hno2⟩ := hboth
  obtain ⟨b, hb, hbq₁⟩ := hq₁
  obtain ⟨c, hp₁c⟩ := hp₁.2
  have hp₁_le_lb : hT₁.IsAncestor r₁ p₁ (lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b) := by
    rcases hP₁.comparable (lowestAncestorOnPath_mem hT₁ r₁ P₁ hP₁ b) hp₁.1 with h1 | h2
    · by_cases heq : lowestAncestorOnPath hT₁ r₁ P₁ hP₁ b = p₁
      · exact heq ▸ hT₁.isAncestor_refl r₁ p₁
      · exact (hno1 b hb ⟨h1, heq⟩).elim
    · exact h2
  have hq₁_le_lc : hT₂.IsAncestor r₂ q₁ (lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c) := by
    have hq₁P₂ : q₁ ∈ P₂ := hsub ⟨b, hb, hbq₁⟩
    rcases hP₂.comparable (lowestAncestorOnPath_mem hT₂ r₂ P₂ hP₂ c) hq₁P₂ with h1 | h2
    · by_cases heq : lowestAncestorOnPath hT₂ r₂ P₂ hP₂ c = q₁
      · exact heq ▸ hT₂.isAncestor_refl r₂ q₁
      · exact (hno2 c ⟨p₁, hp₁, hp₁c⟩ ⟨h1, heq⟩).elim
    · exact h2
  have hp₁b : hT₁.IsAncestor r₁ p₁ b :=
    hT₁.isAncestor_trans hp₁_le_lb (lowestAncestorOnPath_isAncestor hT₁ r₁ P₁ hP₁ b)
  have hq₁c : hT₂.IsAncestor r₂ q₁ c :=
    hT₂.isAncestor_trans hq₁_le_lc (lowestAncestorOnPath_isAncestor hT₂ r₂ P₂ hP₂ c)
  have hne : (p₁, c) ≠ (b, q₁) := fun h ↦ hb.2 ((Prod.mk.inj h).1 ▸ hp₁.1)
  exact (hM.comparable_iff hp₁c hbq₁ hne).mp (Or.inl hp₁b) (Or.inr hq₁c)

/-! ### Concrete Counterexample to the Literal Statement of Theorem 2.2 (`thm2`) -/

/-- The 3-vertex cherry tree on `Fin 3` with root `0` and leaves `1`, `2` (`0` adjacent to `1`
and `2`). -/
def cherryTree3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Adjacency characterization of `cherryTree3`. -/
theorem cherryTree3_adj_iff {u v : Fin 3} :
    cherryTree3.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) := by
  rfl

/-- `cherryTree3` is a tree. -/
theorem isTree_cherryTree3 : cherryTree3.IsTree := by
  have hconn : cherryTree3.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 3, cherryTree3.Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [cherryTree3])
      · exact SimpleGraph.Adj.reachable (by simp [cherryTree3])
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hconn, ?_⟩
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hvw tail =>
    cases tail with
    | nil => simp at hlen
    | @cons _ z _ hwz tail2 =>
      have hvw' : (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (w = 0 ∧ (v = 1 ∨ v = 2)) := hvw
      have hwz' : (w = 0 ∧ (z = 1 ∨ z = 2)) ∨ (z = 0 ∧ (w = 1 ∨ w = 2)) := hwz
      have hnd : (Walk.cons hvw (Walk.cons hwz tail2)).support.tail.Nodup := hp.support_nodup
      cases tail2 with
      | nil => simp at hlen
      | @cons _ q _ hzq tail3 =>
        have hzq' : (z = 0 ∧ (q = 1 ∨ q = 2)) ∨ (q = 0 ∧ (z = 1 ∨ z = 2)) := hzq
        have hsupp : (Walk.cons hvw (Walk.cons hwz (Walk.cons hzq tail3))).support.tail =
            w :: z :: q :: tail3.support.tail := by
          simp [Walk.support_cons]
        rw [hsupp] at hnd
        have hw_ne_q : w ≠ q := by
          intro h
          have h1 := (List.nodup_cons.mp hnd).1
          simp [h] at h1
        have hw_ne_z : w ≠ z := hwz.ne
        have hz_ne_q : z ≠ q := hzq.ne
        fin_cases v <;> fin_cases w <;> fin_cases z <;> fin_cases q <;> simp_all

/-- Explicit ancestor relation in `cherryTree3` rooted at `0`. -/
theorem isAncestor_cherryTree3_iff {u v : Fin 3} :
    isTree_cherryTree3.IsAncestor 0 u v ↔ u = 0 ∨ u = v := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      have hlen_le := isTree_cherryTree3.vertexLength_le_of_isAncestor h
      have hadj : ∀ x : Fin 3, x ≠ 0 → cherryTree3.Adj 0 x := by
        intro x hx; fin_cases x <;> simp_all [cherryTree3]
      have hdu : cherryTree3.dist 0 u = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj u hu)
      have hv0 : v ≠ 0 := by
        intro hv
        exact hu (isTree_cherryTree3.isAncestor_root_iff.mp (hv ▸ h))
      have hdv : cherryTree3.dist 0 v = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj v hv0)
      by_contra huv
      have hlt := isTree_cherryTree3.vertexLength_lt_of_isAncestor_ne h huv
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, hdu, hdv] at hlt
      omega
  · rintro (rfl | rfl)
    · exact isTree_cherryTree3.isAncestor_root 0 v
    · exact isTree_cherryTree3.isAncestor_refl 0 u

/-- Explicit ancestor relation in the 2-vertex path `pathGraph 2` rooted at `0`. -/
theorem isAncestor_pathGraph2_iff {u v : Fin 2} :
    (isTree_pathGraph_add_one 1).IsAncestor 0 u v ↔ u ≤ v := by
  constructor
  · intro h
    fin_cases u <;> fin_cases v
    · exact le_rfl
    · decide
    · exfalso
      exact (by decide : (1 : Fin 2) ≠ 0) ((isTree_pathGraph_add_one 1).isAncestor_root_iff.mp h)
    · exact le_rfl
  · intro h
    fin_cases u <;> fin_cases v
    · exact (isTree_pathGraph_add_one 1).isAncestor_refl 0 0
    · exact (isTree_pathGraph_add_one 1).isAncestor_root 0 1
    · exact absurd h (by decide)
    · exact (isTree_pathGraph_add_one 1).isAncestor_refl 0 1

/-- **Counterexample to the literal statement of Theorem 2.2 (`thm2`, `main.tex:310-317`)**:
On the 3-vertex cherry `T₁ = cherryTree3` (root `0`, children `1, 2`) and the 2-vertex path
`T₂ = pathGraph 2` (root `0`, child `1`), `M = {(1, 0), (2, 1)}` is an si-antimatching with
maximal root-to-leaf path `P₁ = {0, 1}` and root-to-leaf path `P₂ = {0, 1}`. Both `(P₁^M, A₁)`
and `(P₂^M, A₂)` are disjoint partitions of `V₁^M` and `V₂^M`, yet for `x = 1 ∈ P₁^M` and
`b = 2 ∈ A₁`, `l(b) = 0 < 1 = x` holds while `u = 1 ∈ M(B)` and `v = l(0) = 0 ∈ L(x)` violate
`u ≤ v`. -/
theorem thm2_literal_counterexample :
    let hT₁ := isTree_cherryTree3
    let hT₂ := isTree_pathGraph_add_one 1
    let M : Set (Fin 3 × Fin 2) := {(1, 0), (2, 1)}
    let P₁ : Set (Fin 3) := rootPath hT₁ 0 1
    let P₂ : Set (Fin 2) := rootPath hT₂ 0 1
    ∃ (hP₁ : IsRootToLeafPath hT₁ 0 P₁) (hP₂ : IsRootToLeafPath hT₂ 0 P₂),
      IsSiAntimatching hT₁ 0 hT₂ 0 M ∧
      IsMaximalPath hT₁ 0 M P₁ ∧
      Disjoint (relImage M (P₁ ∩ domSet M)) (relImage M (domSet M \ P₁)) ∧
      relImage M (domSet M \ P₁) ⊆ P₂ ∧
      (1 : Fin 3) ∈ P₁ ∩ domSet M ∧
      (2 : Fin 3) ∈ domSet M \ P₁ ∧
      StrictAncestor hT₁ 0 (lowestAncestorOnPath hT₁ 0 P₁ hP₁ 2) 1 ∧
      ¬ (∀ u ∈ relImage M
            (equivClassOnPath hT₁ 0 P₁ hP₁ (domSet M \ P₁)
              (lowestAncestorOnPath hT₁ 0 P₁ hP₁ 2)),
          ∀ v ∈ lowestAncImage hT₂ 0 P₂ hP₂ M 1, hT₂.IsAncestor 0 u v) := by
  intro hT₁ hT₂ M P₁ P₂
  have hleaf₁ : IsRootedLeaf hT₁ 0 1 := by
    rw [isRootedLeaf_iff_no_strict_desc]
    intro w hw
    rw [isAncestor_cherryTree3_iff] at hw
    rcases hw with h0 | rfl
    · exact absurd h0 (by decide)
    · rfl
  have hleaf₂ : IsRootedLeaf hT₂ 0 1 := by
    rw [isRootedLeaf_iff_no_strict_desc]
    intro w hw
    rw [isAncestor_pathGraph2_iff] at hw
    fin_cases w <;> simp_all
  have hP₁ : IsRootToLeafPath hT₁ 0 P₁ := ⟨1, hleaf₁, rfl⟩
  have hP₂ : IsRootToLeafPath hT₂ 0 P₂ := ⟨1, hleaf₂, rfl⟩
  have hM : IsSiAntimatching hT₁ 0 hT₂ 0 M := by
    rw [isSiAntimatching_iff]
    intro p hp q hq hpq
    simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · simp only [treeComparable_iff, isAncestor_cherryTree3_iff, isAncestor_pathGraph2_iff]
      decide
    · simp only [treeComparable_iff, isAncestor_cherryTree3_iff, isAncestor_pathGraph2_iff]
      decide
    · exact (hpq rfl).elim
  have hdom : domSet M = {1, 2} := by
    ext x
    simp only [mem_domSet_iff, M, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨y, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  have hP₁_inter : P₁ ∩ domSet M = {1} := by
    ext x
    simp only [Set.mem_inter_iff, P₁, mem_rootPath_iff, isAncestor_cherryTree3_iff, hdom,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hmax : IsMaximalPath hT₁ 0 M P₁ := by
    rw [isMaximalPath_iff]
    refine ⟨hP₁, ?_⟩
    rintro P' ⟨ℓ', hleaf', rfl⟩
    rw [hP₁_inter, Set.ncard_singleton]
    have hsub1 : rootPath hT₁ 0 ℓ' ∩ domSet M ⊆ {ℓ'} := by
      intro x hx
      simp only [Set.mem_inter_iff, mem_rootPath_iff, isAncestor_cherryTree3_iff, hdom,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx.1 with rfl | rfl
      · rcases hx.2 with h | h <;> exact absurd h (by decide)
      · rfl
    calc
      Set.ncard (rootPath hT₁ 0 ℓ' ∩ domSet M) ≤ Set.ncard ({ℓ'} : Set (Fin 3)) :=
        Set.ncard_le_ncard hsub1 (Set.finite_singleton ℓ')
      _ = 1 := Set.ncard_singleton ℓ'
  have hA₁ : domSet M \ P₁ = {2} := by
    ext x
    simp only [Set.mem_sdiff, hdom, P₁, mem_rootPath_iff, isAncestor_cherryTree3_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have himg1 : relImage M (P₁ ∩ domSet M) = {0} := by
    rw [hP₁_inter]
    ext y
    simp only [mem_relImage_iff, Set.mem_singleton_iff, M, Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨x, rfl, ⟨_, rfl⟩ | ⟨h12, _⟩⟩
      · rfl
      · exact absurd h12 (by decide)
    · rintro rfl
      exact ⟨1, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have himg2 : relImage M (domSet M \ P₁) = {1} := by
    rw [hA₁]
    ext y
    simp only [mem_relImage_iff, Set.mem_singleton_iff, M, Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨x, rfl, ⟨h21, _⟩ | ⟨_, rfl⟩⟩
      · exact absurd h21 (by decide)
      · rfl
    · rintro rfl
      exact ⟨2, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hl2 : lowestAncestorOnPath hT₁ 0 P₁ hP₁ 2 = 0 := by
    have hmem := lowestAncestorOnPath_mem hT₁ 0 P₁ hP₁ 2
    have hanc := lowestAncestorOnPath_isAncestor hT₁ 0 P₁ hP₁ 2
    rw [mem_rootPath_iff, isAncestor_cherryTree3_iff] at hmem
    rw [isAncestor_cherryTree3_iff] at hanc
    rcases hanc with h0 | h2
    · exact h0
    · exfalso
      rw [h2] at hmem
      exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) hmem
  have hl0 : lowestAncestorOnPath hT₂ 0 P₂ hP₂ 0 = 0 :=
    lowestAncestorOnPath_eq_self hT₂ 0 P₂ hP₂ hP₂.root_mem
  refine ⟨hP₁, hP₂, hM, hmax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [himg1, himg2]
    simp
  · rw [himg2]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hT₂.isAncestor_refl 0 1
  · rw [hP₁_inter]; exact Set.mem_singleton 1
  · rw [hA₁]; exact Set.mem_singleton 2
  · rw [hl2]
    exact ⟨hT₁.isAncestor_root 0 1, by decide⟩
  · intro hall
    have hu : (1 : Fin 2) ∈ relImage M
        (equivClassOnPath hT₁ 0 P₁ hP₁ (domSet M \ P₁)
          (lowestAncestorOnPath hT₁ 0 P₁ hP₁ 2)) :=
      ⟨2, ⟨by rw [hA₁]; exact Set.mem_singleton 2, rfl⟩, Or.inr rfl⟩
    have hv : (0 : Fin 2) ∈ lowestAncImage hT₂ 0 P₂ hP₂ M 1 :=
      ⟨0, ⟨1, Set.mem_singleton 1, Or.inl rfl⟩, hl0⟩
    have hle := hall 1 hu 0 hv
    rw [isAncestor_pathGraph2_iff] at hle
    exact absurd hle (by decide)

end OrderTheorems

end Papers.arxiv_2107_08292
