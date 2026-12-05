module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04447.CharSeqBuild

import Mathlib.Data.Finset.Card

/-!
# Inductive Step and Main Characterising Sequence Theorems (`\label{ThCharSeq}`)

This module proves the inductive step `charSeqInvariant_succ` (`k = m + 4 ≥ 4`), establishes the
full invariant `charSeqInvariant` for all `k ≥ 2`, and exports all parts of `\label{ThCharSeq}`
together with sharp domain-membership characterizations for the intermediate and boundary entries of
`charSeq G k hk x`.

## Main declarations

- `charSeqInvariant_succ`, `charSeqInvariant`
- `charSeq_strictMono`, `charSeq_injective`,
  `charSeq_surjective_of_nontrivialCliqueIntersections`,
  `cfsLevelNeighbors_eq_chainFilter`
- `charSeqElem_containingCliques_eq_inter`,
  `existsUnique_mem_cliqueClosureFamily_or_univ_charSeqElem`
- `charSeqElem_mem_nontrivialCliqueIntersections_of_lt`,
  `charSeqElem_pred_mem_nontrivialCliqueClosureFamily`,
  `charSeqElem_last_mem_cliqueClosureFamily_or_univ`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4,
`arXiv:2103.04447v1`):
- `charSeqElem_containingCliques_eq_inter`,
  `existsUnique_mem_cliqueClosureFamily_or_univ_charSeqElem`:
  well-definedness and uniqueness of the characterising sequence (`\label{DefCharSeq}`).
- `charSeq_strictMono`, `charSeq_injective`,
  `charSeq_surjective_of_nontrivialCliqueIntersections`, `cfsLevelNeighbors_eq_chainFilter`:
  characterisation of clean factor series (`\label{ThCharSeq}`).

## Formalization notes

See `Papers/arxiv-2103.04447/Errata.lean` and `README.md#formalization-notes` for
`\label{ThCharSeq}` part (1) at `k ≥ 5` (`charSeqElem G k hk x (k - 2) ∈ Ō` rather than `O`,
while `charSeqElem G k hk x j ∈ O` holds for `2 ≤ j ≤ k - 3` and `k ≥ 3` gives `O_2(x) ∈ O`).
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section CharSeqInductive

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cfsLevelNeighbors_eq_of_prefix (G : SimpleGraph V) (m : ℕ)
    (ih : CharSeqInvariant G (m + 3) (by omega))
    {x y : CFSLevelVertex G (m + 3)}
    (hpref : ∀ r < m + 1,
      charSeqElem G (m + 3) (by omega) x r = charSeqElem G (m + 3) (by omega) y r)
    {p : ℕ} (hp : p < m + 2) (hcase : p = 0 ∨ 2 ≤ p) :
    cfsLevelNeighbors G (m + 3) p (by omega) x =
      cfsLevelNeighbors G (m + 3) p (by omega) y := by
  rcases hcase with rfl | hp2
  · ext v
    have h0 := hpref 0 (by omega)
    change (v : V) ∈ charSeqElem G (m + 3) (by omega) x 0 ↔
      (v : V) ∈ charSeqElem G (m + 3) (by omega) y 0
    rw [h0]
  · ext t
    rw [ih.level_char hp2 (by omega) x t, ih.level_char hp2 (by omega) y t]
    have hA := hpref (p - 2) (by omega)
    have hB := hpref (p - 1) (by omega)
    simp only [hA, hB]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine forall₂_congr fun r _ ↦ ?_
    rw [hpref r (by omega)]

private lemma biInter_containingCliques_eq (G : SimpleGraph V)
    (h2 : 2 ≤ G.maximalCliquesFinset.card)
    {ι : Type*} (S : Finset ι) (f : ι → Finset V) :
    let F := G.maximalCliquesFinset.filter fun C ↦ ∀ i ∈ S, C ∈ (containingCliques G) (f i)
    (containingCliques G) (cliqueSetOfCliques F) = F ∧
      (cliqueSetOfCliques F ∈ (cliqueClosureFamily G) ∨ cliqueSetOfCliques F = Finset.univ) := by
  intro F
  have hFsub : F ⊆ G.maximalCliquesFinset := Finset.filter_subset _ _
  by_cases hFne : F.Nonempty
  · refine ⟨?_, Or.inl ((mem_cliqueClosureFamily_iff G).mpr ⟨F, hFsub, hFne, rfl⟩)⟩
    apply Finset.Subset.antisymm
    · intro C hC
      rw [Finset.mem_filter]
      refine ⟨(mem_containingCliques_iff G).mp hC |>.1, fun i hi ↦ ?_⟩
      have hC_sub : cliqueSetOfCliques F ⊆ C := (mem_containingCliques_iff G).mp hC |>.2
      have hfi_sub : f i ⊆ cliqueSetOfCliques F := by
        intro v hv
        rw [mem_cliqueSetOfCliques_iff]
        intro D hDF
        exact (mem_containingCliques_iff G).mp ((Finset.mem_filter.mp hDF).2 i hi) |>.2 hv
      exact (mem_containingCliques_iff G).mpr ⟨(mem_containingCliques_iff G).mp hC |>.1,
        hfi_sub.trans hC_sub⟩
    · exact (subset_containingCliques_cliqueSetOfCliques G) hFsub
  · have hFeq : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    rw [hFeq, cliqueSetOfCliques_empty, containingCliques_univ_eq_empty_of_two_le_card G h2]
    exact ⟨rfl, Or.inr rfl⟩

private lemma mem_nontrivialCliqueIntersections_of_biInter (G : SimpleGraph V)
    {ι : Type*} (S : Finset ι) (hSne : S.Nonempty) (f : ι → Finset V)
    (hfO : ∀ i ∈ S, f i ∈ (nontrivialCliqueIntersections G))
    (L : Finset V) (hL2 : 2 ≤ L.card) (hLf : ∀ i ∈ S, L ⊆ f i) :
    S.inf' hSne f ∈ (nontrivialCliqueIntersections G) := by
  classical
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨?_, ?_⟩
  · clear hL2 hLf
    induction S using Finset.induction_on with
    | empty => exact absurd hSne Finset.not_nonempty_empty
    | @insert a T ha ih =>
      by_cases hT : T.Nonempty
      · rw [Finset.inf'_insert hT]
        exact (inter_mem_cliqueIntersections G)
          ((mem_nontrivialCliqueIntersections_iff G).mp (hfO a (Finset.mem_insert_self _ _))).1
          (ih hT fun i hi ↦ hfO i (Finset.mem_insert_of_mem hi))
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        have hsing : ((insert a ∅ : Finset ι).inf' hSne f) = f a := Finset.inf'_singleton _
        rw [hsing]
        exact ((mem_nontrivialCliqueIntersections_iff G).mp (hfO a (Finset.mem_insert_self _ _))).1
  · refine hL2.trans (Finset.card_le_card fun v hv ↦ ?_)
    rw [Finset.mem_inf']
    intro i hi
    exact hLf i hi hv

private lemma mem_cliqueClosureFamily_of_biInter (G : SimpleGraph V)
    {ι : Type*} (S : Finset ι) (hSne : S.Nonempty) (f : ι → Finset V)
    (hf : ∀ i ∈ S, f i ∈ (cliqueClosureFamily G)) :
    S.inf' hSne f ∈ (cliqueClosureFamily G) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · rw [Finset.inf'_insert hT]
      exact (inter_mem_cliqueClosureFamily G) (hf a (Finset.mem_insert_self _ _))
        (ih hT fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      have hsing : ((insert a ∅ : Finset ι).inf' hSne f) = f a := Finset.inf'_singleton _
      rw [hsing]
      exact hf a (Finset.mem_insert_self _ _)

private lemma mem_nontrivialCliqueClosureFamily_filter_inf (G : SimpleGraph V)
    {ι : Type*} (S : Finset ι) (f : ι → Finset V)
    (hf : ∀ i ∈ S, f i ∈ (cliqueClosureFamily G) ∨ f i = Finset.univ)
    (i0 : ι) (hi0 : i0 ∈ S) (h0 : f i0 ∈ (cliqueClosureFamily G))
    (L : Finset V) (hL2 : 2 ≤ L.card) (hLf : ∀ i ∈ S, L ⊆ f i) :
    let T := S.filter fun i ↦ f i ∈ (cliqueClosureFamily G)
    ∃ hT : T.Nonempty, T.inf' hT f ∈ (nontrivialCliqueClosureFamily G) ∧
      (∀ i ∈ S, T.inf' hT f ⊆ f i) ∧
      (∀ v : V, (∀ i ∈ S, v ∈ f i) ↔ v ∈ T.inf' hT f) := by
  classical
  intro T
  have hT : T.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0, h0⟩⟩
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [mem_nontrivialCliqueClosureFamily_iff]
    refine ⟨mem_cliqueClosureFamily_of_biInter G T hT f fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
    refine hL2.trans (Finset.card_le_card fun v hv ↦ ?_)
    rw [Finset.mem_inf']
    intro i hi
    exact hLf i (Finset.mem_filter.mp hi).1 hv
  · intro i hi v hv
    rcases hf i hi with hcl | huniv
    · exact ((Finset.mem_inf' hT).mp hv) i (Finset.mem_filter.mpr ⟨hi, hcl⟩)
    · rw [huniv]; exact Finset.mem_univ v
  · intro v
    rw [Finset.mem_inf']
    constructor
    · intro hall i hi
      exact hall i (Finset.mem_filter.mp hi).1
    · intro hall i hi
      rcases hf i hi with hcl | huniv
      · exact hall i (Finset.mem_filter.mpr ⟨hi, hcl⟩)
      · rw [huniv]; exact Finset.mem_univ v

private lemma lowerElem_card_two_le (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega)) (t : CFSLevelVertex G (m + 2)) :
    2 ≤ (charSeqElem G (m + 2) (by omega) t m).card := by
  rcases m with _ | r
  · exact two_le_card_cfsLevelNeighbors_two_zero G t
  · have hO2 : 2 ≤ (charSeqElem G (r + 3) (by omega) t 1).card :=
      ((mem_nontrivialCliqueIntersections_iff G).mp (ih2.two_mem_O (by omega) t)).2
    rcases r with _ | q
    · exact hO2
    · have hlt : (⟨1, by omega⟩ : Fin (q + 3)) < ⟨q + 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hsub : charSeqElem G (q + 4) (by omega) t 1 ⊆
          charSeqElem G (q + 4) (by omega) t (q + 2) :=
        ((ih2.strictMono t) hlt).subset
      exact hO2.trans (Finset.card_le_card hsub)

private lemma prefix_sub_of_mem_top_clean (G : SimpleGraph V) (m : ℕ) (x : CFSLevelVertex G (m + 4))
    {y : CFSLevelVertex G (m + 3)} (hy : y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x)
    (r : ℕ) (hr : r < m + 1) :
    charSeqElem G (m + 4) (by omega) x r = charSeqElem G (m + 3) (by omega) y r := by
  rcases r with _ | q
  · have h0 := cfsLevelNeighbors_eq_of_mem_top_clean G m x hy (Or.inl rfl)
    ext v
    have h0' : (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (m + 3) 0 (by omega) y ↔
        (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (m + 4) 0 (by omega) x := by
      rw [h0]
    exact h0'.symm
  · have hq := cfsLevelNeighbors_eq_of_mem_top_clean G m x hy (p := q + 2)
      (Or.inr ⟨by omega, by omega⟩)
    exact charSeqElem_succ_eq_of_cfsLevelNeighbors_eq G (k := m + 4) (k' := m + 3) (m := q)
      (by omega) (by omega) (by omega) (by omega) hq.symm

private lemma last_closed_succ (G : SimpleGraph V) (m : ℕ)
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4)) :
    (charSeqElem G (m + 4) (by omega) x (m + 2) ∈ (cliqueClosureFamily G) ∨
      charSeqElem G (m + 4) (by omega) x (m + 2) = Finset.univ) ∧
    (containingCliques G) (charSeqElem G (m + 4) (by omega) x (m + 2)) =
      cfsLevelOneCliques G (m + 4) (by omega) x := by
  classical
  have h2 : 2 ≤ G.maximalCliquesFinset.card :=
    two_le_card_maximalCliques_of_cfsLevelVertex G (by omega) x
  have hfilter_eq : (G.maximalCliquesFinset.filter fun C ↦
      ∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
        C ∈ (containingCliques G) (charSeqElem G (m + 3) (by omega) y (m + 1))) =
      cfsLevelOneCliques G (m + 4) (by omega) x := by
    ext C
    rw [Finset.mem_filter, mem_cfsLevelOneCliques_succ_iff G (m + 1) x]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    have hcl := (ih.last_closed y).2
    simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
    rw [hcl]
  have hlast : charSeqElem G (m + 4) (by omega) x (m + 2) =
      cliqueSetOfCliques (cfsLevelOneCliques G (m + 4) (by omega) x) :=
    charSeqElem_last_eq G (m + 1) x
  rw [hlast]
  have hV1_sub : cfsLevelOneCliques G (m + 4) (by omega) x ⊆ G.maximalCliquesFinset :=
    cfsLevelOneCliques_subset_maximalCliques G (by omega) x
  by_cases hne : (cfsLevelOneCliques G (m + 4) (by omega) x).Nonempty
  · refine ⟨Or.inl ((mem_cliqueClosureFamily_iff G).mpr ⟨_, hV1_sub, hne, rfl⟩), ?_⟩
    apply Finset.Subset.antisymm
    · intro C hC
      rw [← hfilter_eq, Finset.mem_filter]
      refine ⟨(mem_containingCliques_iff G).mp hC |>.1, fun y hy ↦ ?_⟩
      have hC_sub : cliqueSetOfCliques (cfsLevelOneCliques G (m + 4) (by omega) x) ⊆ C :=
        (mem_containingCliques_iff G).mp hC |>.2
      have hfy_sub : charSeqElem G (m + 3) (by omega) y (m + 1) ⊆
          cliqueSetOfCliques (cfsLevelOneCliques G (m + 4) (by omega) x) := by
        intro v hv
        rw [mem_cliqueSetOfCliques_iff]
        intro D hDV1
        rw [← hfilter_eq, Finset.mem_filter] at hDV1
        exact (mem_containingCliques_iff G).mp (hDV1.2 y hy) |>.2 hv
      exact (mem_containingCliques_iff G).mpr
        ⟨(mem_containingCliques_iff G).mp hC |>.1, hfy_sub.trans hC_sub⟩
    · exact (subset_containingCliques_cliqueSetOfCliques G) hV1_sub
  · have hEmpty : cfsLevelOneCliques G (m + 4) (by omega) x = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hEmpty, cliqueSetOfCliques_empty]
    exact ⟨Or.inr rfl, containingCliques_univ_eq_empty_of_two_le_card G h2⟩

private lemma mid_char_succ_exists_y0 (G : SimpleGraph V) (m : ℕ)
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4)) :
    ∃ y0 ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
      charSeqElem G (m + 3) (by omega) y0 (m + 1) ∈ (cliqueClosureFamily G) := by
  let A := cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x
  have hA2 : 2 ≤ A.card := two_le_card_cfsLevelNeighbors_pred G (m + 2) x
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hA2
  have hnot_both_univ : ¬(charSeqElem G (m + 3) (by omega) y₁ (m + 1) = Finset.univ ∧
      charSeqElem G (m + 3) (by omega) y₂ (m + 1) = Finset.univ) := by
    rintro ⟨h1, h2⟩
    apply hy12
    apply ih.inj
    funext i
    by_cases hi : i.val < m + 1
    · exact (prefix_sub_of_mem_top_clean G m x hy₁ i.val hi).symm.trans
        (prefix_sub_of_mem_top_clean G m x hy₂ i.val hi)
    · have hi_eq : i.val = m + 1 := by omega
      change charSeqElem G (m + 3) (by omega) y₁ i.val =
        charSeqElem G (m + 3) (by omega) y₂ i.val
      rw [hi_eq, h1, h2]
  by_cases h1 : charSeqElem G (m + 3) (by omega) y₁ (m + 1) = Finset.univ
  · have h2ne : charSeqElem G (m + 3) (by omega) y₂ (m + 1) ≠ Finset.univ :=
      fun h2 ↦ hnot_both_univ ⟨h1, h2⟩
    rcases (ih.last_closed y₂).1 with hcl | huniv
    · exact ⟨y₂, hy₂, by simpa [show m + 3 - 2 = m + 1 from by omega] using hcl⟩
    · exact absurd (by simpa [show m + 3 - 2 = m + 1 from by omega] using huniv) h2ne
  · rcases (ih.last_closed y₁).1 with hcl | huniv
    · exact ⟨y₁, hy₁, by simpa [show m + 3 - 2 = m + 1 from by omega] using hcl⟩
    · exact absurd (by simpa [show m + 3 - 2 = m + 1 from by omega] using huniv) h1

private lemma mid_char_succ_filter_eq_KM (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4))
    (y0 : CFSLevelVertex G (m + 3)) (hy0A : y0 ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x)
    (hy0_cl : charSeqElem G (m + 3) (by omega) y0 (m + 1) ∈ (cliqueClosureFamily G))
    (t0 : CFSLevelVertex G (m + 2)) (ht0 : t0 ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x)
    (M : Finset V) (hM_cl : M ∈ (nontrivialCliqueClosureFamily G))
    (hM_sub : ∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
      M ⊆ charSeqElem G (m + 3) (by omega) y (m + 1))
    (hV2_char : ∀ t : CFSLevelVertex G (m + 2),
      t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x ↔
        charSeqElem G (m + 4) (by omega) x m ⊆ charSeqElem G (m + 2) (by omega) t m ∧
        charSeqElem G (m + 2) (by omega) t m ⊆ M ∧
        ∀ r < m, charSeqElem G (m + 2) (by omega) t r =
          charSeqElem G (m + 4) (by omega) x r) :
    (G.maximalCliquesFinset.filter fun C ↦
        ∀ t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x,
          C ∈ cfsLevelOneCliques G (m + 2) (by omega) t) =
      (containingCliques G) M := by
  let A := cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x
  apply Finset.Subset.antisymm
  · intro C hC
    rw [Finset.mem_filter] at hC
    have hC_sub : ∀ t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x,
        charSeqElem G (m + 2) (by omega) t m ⊆ C := by
      intro t ht
      have htC := hC.2 t ht
      have hcl := (ih2.last_closed t).2
      simp only [show m + 2 - 2 = m from by omega] at hcl
      rw [← hcl, mem_containingCliques_iff] at htC
      exact htC.2
    by_cases hM_in : ∃ y ∈ A, charSeqElem G (m + 3) (by omega) y (m + 1) = M
    · obtain ⟨y, hyA, hyM⟩ := hM_in
      have hCy : C ∈ (containingCliques G) (charSeqElem G (m + 3) (by omega) y (m + 1)) := by
        have hcl := (ih.last_closed y).2
        simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
        rw [hcl, mem_cfsLevelOneCliques_succ_iff]
        refine ⟨hC.1, fun t ht ↦ ?_⟩
        apply hC.2 t
        rw [hV2_char]
        have hc := (ih.level_char (j := m + 2) (by omega) (by omega) y t).mp ht
        simp only [show m + 2 - 2 = m from by omega,
          show m + 2 - 1 = m + 1 from by omega] at hc
        refine ⟨(prefix_sub_of_mem_top_clean G m x hyA m (by omega)).symm ▸ hc.1,
          hyM ▸ hc.2.1, fun r hr ↦ ?_⟩
        rw [prefix_sub_of_mem_top_clean G m x hyA r (by omega)]
        exact hc.2.2 r hr
      rwa [hyM] at hCy
    · have hM_O : M ∈ (nontrivialCliqueIntersections G) := by
        rw [mem_nontrivialCliqueIntersections_iff]
        refine ⟨?_, (mem_nontrivialCliqueClosureFamily_iff G).mp hM_cl |>.2⟩
        have hM_mem_cl : M ∈ (cliqueClosureFamily G) :=
          ((mem_nontrivialCliqueClosureFamily_iff G).mp hM_cl).1
        rw [(cliqueClosureFamily_eq_union G), Finset.mem_union] at hM_mem_cl
        rcases hM_mem_cl with hO' | hK
        · exact hO'
        · exfalso
          obtain ⟨D, hD⟩ := (containingCliques_nonempty_of_mem_cliqueClosureFamily G) hy0_cl
          have hDM := (containingCliques_anti G) (hM_sub y0 hy0A) hD
          rw [(containingCliques_of_mem_maximalCliques G) hK, Finset.mem_singleton] at hDM
          subst hDM
          have hDy0 := (mem_containingCliques_iff G).mp hD
          exact hM_in ⟨y0, hy0A, Finset.Subset.antisymm hDy0.2 (hM_sub y0 hy0A)⟩
      have hM_le_t0 : charSeqElem G (m + 2) (by omega) t0 m ⊆ M :=
        (hV2_char t0).mp ht0 |>.2.1
      obtain ⟨tM, htM_last, htM_pref⟩ := ih2.extend_top t0 M hM_O (by
        simpa [show m + 2 - 2 = m from by omega] using hM_le_t0)
      simp only [show m + 2 - 2 = m from by omega] at htM_last htM_pref
      have htM_in : tM ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x := by
        rw [hV2_char]
        have ht0_char := (hV2_char t0).mp ht0
        refine ⟨?_, htM_last ▸ Finset.Subset.rfl, fun r hr ↦ ?_⟩
        · exact ht0_char.1.trans (htM_last ▸ hM_le_t0)
        · exact (htM_pref r hr).trans (ht0_char.2.2 r hr)
      have hCM := hC_sub tM htM_in
      rw [htM_last] at hCM
      exact (mem_containingCliques_iff G).mpr ⟨hC.1, hCM⟩
  · intro C hC
    rw [mem_containingCliques_iff] at hC
    rw [Finset.mem_filter]
    refine ⟨hC.1, fun t ht ↦ ?_⟩
    have ht_sub_M := (hV2_char t).mp ht |>.2.1
    have hcl := (ih2.last_closed t).2
    simp only [show m + 2 - 2 = m from by omega] at hcl
    rw [← hcl, mem_containingCliques_iff]
    exact ⟨hC.1, ht_sub_M.trans hC.2⟩

private lemma mid_char_succ_pref_ssub (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4))
    (y0 : CFSLevelVertex G (m + 3)) (hy0A : y0 ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x)
    (M : Finset V)
    (hM_iff : ∀ v : V,
      (∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
        v ∈ charSeqElem G (m + 3) (by omega) y (m + 1)) ↔ v ∈ M)
    (hV2_char : ∀ t : CFSLevelVertex G (m + 2),
      t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x ↔
        charSeqElem G (m + 4) (by omega) x m ⊆ charSeqElem G (m + 2) (by omega) t m ∧
        charSeqElem G (m + 2) (by omega) t m ⊆ M ∧
        ∀ r < m, charSeqElem G (m + 2) (by omega) t r =
          charSeqElem G (m + 4) (by omega) x r) :
    ∀ r < m + 1, charSeqElem G (m + 4) (by omega) x r ⊂ M := by
  have hV2_card : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x).card :=
    two_le_card_cfsLevelNeighbors_pred_pred G (m + 1) x
  intro r hr
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [← hM_iff v]
    intro y hy
    rw [prefix_sub_of_mem_top_clean G m x hy r hr] at hv
    have hlt : (⟨r, by omega⟩ : Fin (m + 2)) < ⟨m + 1, by omega⟩ := by simp [hr]
    exact ((ih.strictMono y) hlt).subset hv
  · intro heq
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp hV2_card
    have ht_eq_M : ∀ t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x,
        charSeqElem G (m + 2) (by omega) t m = M := by
      intro t ht
      have hc := (hV2_char t).mp ht
      apply Finset.Subset.antisymm hc.2.1
      rw [← heq, prefix_sub_of_mem_top_clean G m x hy0A r hr]
      have hrm : r ≤ m := by omega
      rcases eq_or_lt_of_le hrm with hrm_eq | hrlt
      · rw [hrm_eq, ← prefix_sub_of_mem_top_clean G m x hy0A m (by omega)]
        exact hc.1
      · have hlt_fin : (⟨r, by omega⟩ : Fin (m + 2)) < ⟨m, by omega⟩ := Fin.mk_lt_mk.mpr hrlt
        have hsub : charSeqElem G (m + 3) (by omega) y0 r ⊆
            charSeqElem G (m + 3) (by omega) y0 m :=
          ((ih.strictMono y0) hlt_fin).subset
        exact hsub.trans ((prefix_sub_of_mem_top_clean G m x hy0A m (by omega)) ▸ hc.1)
    apply ht12
    apply ih2.inj
    funext j
    by_cases hj : j.val < m
    · exact ((hV2_char t1).mp ht1).2.2 j.val hj |>.trans
        (((hV2_char t2).mp ht2).2.2 j.val hj).symm
    · have hj_eq : j.val = m := by omega
      change charSeqElem G (m + 2) (by omega) t1 j.val =
        charSeqElem G (m + 2) (by omega) t2 j.val
      rw [hj_eq, ht_eq_M t1 ht1, ht_eq_M t2 ht2]

private lemma mid_char_succ_ssub_top (G : SimpleGraph V) (m : ℕ)
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4))
    (y0 : CFSLevelVertex G (m + 3)) (hy0A : y0 ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x)
    (M : Finset V)
    (hM_sub : ∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
      M ⊆ charSeqElem G (m + 3) (by omega) y (m + 1)) :
    M ⊂ charSeqElem G (m + 4) (by omega) x (m + 2) := by
  let A := cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x
  have hA2 : 2 ≤ A.card := two_le_card_cfsLevelNeighbors_pred G (m + 2) x
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hA2
  have hM_le_top : M ⊆ charSeqElem G (m + 4) (by omega) x (m + 2) := by
    have hK : (containingCliques G) (charSeqElem G (m + 4) (by omega) x (m + 2)) ⊆
        (containingCliques G) M := by
      rw [(last_closed_succ G m ih x).2]
      intro C hC
      have hCy0 : C ∈ cfsLevelOneCliques G (m + 3) (by omega) y0 :=
        ((mem_cfsLevelOneCliques_succ_iff G (m + 1) x).mp hC).2 y0 hy0A
      have hcl := (ih.last_closed y0).2
      simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
      rw [← hcl] at hCy0
      exact (containingCliques_anti G) (hM_sub y0 hy0A) hCy0
    exact ((containingCliques_subset_iff_of_mem_insert_univ G) (last_closed_succ G m ih x).1).mp hK
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hM_le_top, fun hMeq ↦ ?_⟩
  apply hy12
  apply ih.inj
  funext i
  by_cases hi : i.val < m + 1
  · exact (prefix_sub_of_mem_top_clean G m x hy₁ i.val hi).symm.trans
      (prefix_sub_of_mem_top_clean G m x hy₂ i.val hi)
  · have hi_eq : i.val = m + 1 := by omega
    change charSeqElem G (m + 3) (by omega) y₁ i.val =
      charSeqElem G (m + 3) (by omega) y₂ i.val
    have hy_eq : ∀ y ∈ A, charSeqElem G (m + 3) (by omega) y (m + 1) = M := by
      intro y hy
      have hK1 : (containingCliques G) (charSeqElem G (m + 4) (by omega) x (m + 2)) ⊆
          (containingCliques G) (charSeqElem G (m + 3) (by omega) y (m + 1)) := by
        rw [(last_closed_succ G m ih x).2]
        intro C hC
        have hCy : C ∈ cfsLevelOneCliques G (m + 3) (by omega) y :=
          ((mem_cfsLevelOneCliques_succ_iff G (m + 1) x).mp hC).2 y hy
        have hcl := (ih.last_closed y).2
        simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
        rwa [hcl]
      have hy_top : charSeqElem G (m + 3) (by omega) y (m + 1) ⊆
          charSeqElem G (m + 4) (by omega) x (m + 2) :=
        ((containingCliques_subset_iff_of_mem_insert_univ G) (last_closed_succ G m ih x).1).mp hK1
      exact Finset.Subset.antisymm (hMeq ▸ hy_top) (hM_sub y hy)
    rw [hi_eq, hy_eq y₁ hy₁, hy_eq y₂ hy₂]

private lemma mid_char_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4)) :
    charSeqElem G (m + 4) (by omega) x (m + 1) ∈ (nontrivialCliqueClosureFamily G) ∧
    (m = 0 → charSeqElem G (m + 4) (by omega) x (m + 1) ∈ (nontrivialCliqueIntersections G)) ∧
    (∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
      charSeqElem G (m + 4) (by omega) x (m + 1) ⊆
        charSeqElem G (m + 3) (by omega) y (m + 1)) ∧
    (∀ v : V, (∀ y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x,
      v ∈ charSeqElem G (m + 3) (by omega) y (m + 1)) ↔
      v ∈ charSeqElem G (m + 4) (by omega) x (m + 1)) ∧
    (∀ r < m + 1, charSeqElem G (m + 4) (by omega) x r ⊂
      charSeqElem G (m + 4) (by omega) x (m + 1)) ∧
    charSeqElem G (m + 4) (by omega) x (m + 1) ⊂
      charSeqElem G (m + 4) (by omega) x (m + 2) := by
  classical
  let A := cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x
  obtain ⟨y0, hy0A, hy0_cl⟩ := mid_char_succ_exists_y0 G m ih x
  have hV2_card : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x).card :=
    two_le_card_cfsLevelNeighbors_pred_pred G (m + 1) x
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp
    (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x).card)
  have ht0_y : ∀ y ∈ A, t0 ∈ cfsLevelNeighbors G (m + 3) (m + 2) (by omega) y := fun y hy ↦
    (cfsLevelNeighbors_eq_biInter_top G (m := m + 2) (j := m + 2) (by omega) x t0).mp ht0 y hy
  let L : Finset V := charSeqElem G (m + 2) (by omega) t0 m
  have hL2 : 2 ≤ L.card := lowerElem_card_two_le G m ih2 t0
  have hLy : ∀ y ∈ A, L ⊆ charSeqElem G (m + 3) (by omega) y (m + 1) := by
    intro y hy
    have hc := (ih.level_char (j := m + 2) (by omega) (by omega) y t0).mp (ht0_y y hy)
    simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega] at hc
    exact hc.2.1
  obtain ⟨hTne, hM_cl, hM_sub, hM_iff⟩ :=
    mem_nontrivialCliqueClosureFamily_filter_inf G A
      (fun y ↦ charSeqElem G (m + 3) (by omega) y (m + 1))
      (fun y _ ↦ by simpa [show m + 3 - 2 = m + 1 from by omega] using (ih.last_closed y).1)
      y0 hy0A hy0_cl L hL2 hLy
  let T := A.filter fun y ↦ charSeqElem G (m + 3) (by omega) y (m + 1) ∈ (cliqueClosureFamily G)
  let M := T.inf' hTne fun y ↦ charSeqElem G (m + 3) (by omega) y (m + 1)
  have hM_O_if_zero : m = 0 → M ∈ (nontrivialCliqueIntersections G) := by
    intro hm0; subst hm0
    have hTall : T = A := by
      ext y; simp only [T, Finset.mem_filter, and_iff_left_iff_imp]; intro _
      exact (cliqueIntersections_subset_cliqueClosureFamily G)
        ((mem_nontrivialCliqueIntersections_iff G).mp (ih.last_mem_O_of_eq_three rfl y)).1
    have hAT : A.Nonempty := by
      have hA_card : 2 ≤ A.card := two_le_card_cfsLevelNeighbors_pred G 2 x
      exact Finset.card_pos.mp (by omega)
    have hM_eq : M = A.inf' hAT fun y ↦ charSeqElem G 3 (by omega) y 1 := by
      dsimp only [M]; congr 1
    rw [hM_eq]
    exact mem_nontrivialCliqueIntersections_of_biInter G A hAT
      (fun y ↦ charSeqElem G 3 (by omega) y 1)
      (fun y _ ↦ ih.last_mem_O_of_eq_three rfl y) L hL2 hLy
  have hV2_char : ∀ t : CFSLevelVertex G (m + 2),
      t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x ↔
        charSeqElem G (m + 4) (by omega) x m ⊆ charSeqElem G (m + 2) (by omega) t m ∧
        charSeqElem G (m + 2) (by omega) t m ⊆ M ∧
        ∀ r < m, charSeqElem G (m + 2) (by omega) t r =
          charSeqElem G (m + 4) (by omega) x r := by
    intro t
    rw [cfsLevelNeighbors_eq_biInter_top G (m := m + 2) (j := m + 2) (by omega) x t]
    constructor
    · intro hall
      have hty0 := (ih.level_char (j := m + 2) (by omega) (by omega) y0 t).mp (hall y0 hy0A)
      simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
        at hty0
      refine ⟨(prefix_sub_of_mem_top_clean G m x hy0A m (by omega)) ▸ hty0.1, fun v hv ↦ ?_,
        fun r hr ↦ (prefix_sub_of_mem_top_clean G m x hy0A r (by omega)) ▸ hty0.2.2 r hr⟩
      rw [← hM_iff v]
      intro y hy
      have hty := (ih.level_char (j := m + 2) (by omega) (by omega) y t).mp (hall y hy)
      simp only [show m + 2 - 2 = m from by omega,
        show m + 2 - 1 = m + 1 from by omega] at hty
      exact hty.2.1 hv
    · rintro ⟨h1, h2, h3⟩ y hy
      rw [ih.level_char (j := m + 2) (by omega) (by omega) y t]
      simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
      exact ⟨(prefix_sub_of_mem_top_clean G m x hy m (by omega)).symm ▸ h1,
        h2.trans (hM_sub y hy),
        fun r hr ↦ (prefix_sub_of_mem_top_clean G m x hy r (by omega)).symm ▸ h3 r hr⟩
  have hO_eq_M : charSeqElem G (m + 4) (by omega) x (m + 1) = M := by
    rw [charSeqElem_succ_of_lt G (by omega) (by omega) x,
      mid_char_succ_filter_eq_KM G m ih2 ih x y0 hy0A hy0_cl t0 ht0 M hM_cl hM_sub hV2_char]
    exact (cliqueSetOfCliques_containingCliques G)
      ((mem_nontrivialCliqueClosureFamily_iff G).mp hM_cl).1
  have hpref_ssub := mid_char_succ_pref_ssub G m ih2 ih x y0 hy0A M hM_iff hV2_char
  have hM_ssub_top := mid_char_succ_ssub_top G m ih x y0 hy0A M hM_sub
  rw [hO_eq_M]
  exact ⟨hM_cl, hM_O_if_zero, hM_sub, hM_iff, hpref_ssub, hM_ssub_top⟩

private lemma level_mid_char_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (x : CFSLevelVertex G (m + 4)) (t : CFSLevelVertex G (m + 2)) :
    t ∈ cfsLevelNeighbors G (m + 4) (m + 2) (by omega) x ↔
      charSeqElem G (m + 4) (by omega) x m ⊆ charSeqElem G (m + 2) (by omega) t m ∧
      charSeqElem G (m + 2) (by omega) t m ⊆ charSeqElem G (m + 4) (by omega) x (m + 1) ∧
      ∀ r < m, charSeqElem G (m + 2) (by omega) t r =
        charSeqElem G (m + 4) (by omega) x r := by
  have hA_top : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
    two_le_card_cfsLevelNeighbors_pred G (m + 2) x
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp
    (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
  have hmc := mid_char_succ G m ih2 ih x
  rw [cfsLevelNeighbors_eq_biInter_top G (m := m + 2) (j := m + 2) (by omega) x t]
  constructor
  · intro hall
    have hc := (ih.level_char (j := m + 2) (by omega) (by omega) y0 t).mp (hall y0 hy0)
    simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega] at hc
    refine ⟨(prefix_sub_of_mem_top_clean G m x hy0 m (by omega)) ▸ hc.1, ?_, fun r hr ↦ ?_⟩
    · intro v hv
      rw [← hmc.2.2.2.1 v]
      intro y hy
      have hcy := (ih.level_char (j := m + 2) (by omega) (by omega) y t).mp (hall y hy)
      simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
        at hcy
      exact hcy.2.1 hv
    · rw [prefix_sub_of_mem_top_clean G m x hy0 r (by omega)]
      exact hc.2.2 r hr
  · rintro ⟨h1, h2, h3⟩ y hy
    rw [ih.level_char (j := m + 2) (by omega) (by omega) y t]
    simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
    refine ⟨(prefix_sub_of_mem_top_clean G m x hy m (by omega)).symm ▸ h1,
      h2.trans (hmc.2.2.1 y hy), fun r hr ↦ ?_⟩
    rw [← prefix_sub_of_mem_top_clean G m x hy r (by omega)]
    exact h3 r hr

private lemma level_top_char_sub_nbr (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (x : CFSLevelVertex G (m + 4)) (y : CFSLevelVertex G (m + 3))
    (h1 : charSeqElem G (m + 4) (by omega) x (m + 1) ⊆
      charSeqElem G (m + 3) (by omega) y (m + 1))
    (h2 : charSeqElem G (m + 3) (by omega) y (m + 1) ⊆
      charSeqElem G (m + 4) (by omega) x (m + 2))
    (h3 : ∀ r < m + 1, charSeqElem G (m + 3) (by omega) y r =
      charSeqElem G (m + 4) (by omega) x r) :
    ∀ (p : ℕ) (hp : p < m + 3),
      cfsLevelNeighbors G (m + 4) p (by omega) x ⊆ cfsLevelNeighbors G (m + 3) p hp y := by
  intro p hp
  rcases p with _ | q
  · intro v hv
    have hA_top : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
      two_le_card_cfsLevelNeighbors_pred G (m + 2) x
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp
      (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
    have h0_eq : cfsLevelNeighbors G (m + 3) 0 (by omega) y =
        cfsLevelNeighbors G (m + 3) 0 (by omega) y0 := by
      ext u
      change (u : V) ∈ charSeqElem G (m + 3) (by omega) y 0 ↔
        (u : V) ∈ charSeqElem G (m + 3) (by omega) y0 0
      rw [h3 0 (by omega), prefix_sub_of_mem_top_clean G m x hy0 0 (by omega)]
    rw [h0_eq, cfsLevelNeighbors_eq_of_mem_top_clean G m x hy0 (Or.inl rfl)]
    exact hv
  · by_cases hq0 : q = 0
    · subst hq0
      intro c hc
      let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
      have hc1 : cSub.1 ∈ cfsLevelOneCliques G (m + 4) (by omega) x :=
        (mem_cfsLevelOneCliques_iff G (by omega) x).mpr ⟨cSub.2, hc⟩
      rw [← (last_closed_succ G m ih x).2] at hc1
      have hc2 : cSub.1 ∈ (containingCliques G) (charSeqElem G (m + 3) (by omega) y (m + 1)) :=
        (containingCliques_anti G) h2 hc1
      have hcl := (ih.last_closed y).2
      simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
      rw [hcl, mem_cfsLevelOneCliques_iff] at hc2
      exact hc2.2
    · by_cases hq_top : q + 1 = m + 2
      · have hq_eq : q = m + 1 := by omega
        subst hq_eq
        intro t ht
        have ht_char := (level_mid_char_succ G m ih2 ih x t).mp ht
        rw [ih.level_char (j := m + 2) (by omega) (by omega) y t]
        simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
        exact ⟨(h3 m (by omega)).symm ▸ ht_char.1, ht_char.2.1.trans h1,
          fun r hr ↦ (ht_char.2.2 r hr).trans (h3 r (by omega)).symm⟩
      · have hq_lt : q + 1 < m + 2 := by omega
        intro t ht
        have hA_top : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
          two_le_card_cfsLevelNeighbors_pred G (m + 2) x
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp
          (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
        have hp_eq := cfsLevelNeighbors_eq_of_prefix G m ih (x := y) (y := y0)
          (fun r hr ↦ (h3 r hr).trans (prefix_sub_of_mem_top_clean G m x hy0 r hr))
          hq_lt (Or.inr (by omega))
        rw [hp_eq, cfsLevelNeighbors_eq_of_mem_top_clean G m x hy0 (Or.inr ⟨by omega, by omega⟩)]
        exact ht

private lemma level_top_char_succ_mpr (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (x : CFSLevelVertex G (m + 4)) (y : CFSLevelVertex G (m + 3))
    (h1 : charSeqElem G (m + 4) (by omega) x (m + 1) ⊆
      charSeqElem G (m + 3) (by omega) y (m + 1))
    (h2 : charSeqElem G (m + 3) (by omega) y (m + 1) ⊆
      charSeqElem G (m + 4) (by omega) x (m + 2))
    (h3 : ∀ r < m + 1, charSeqElem G (m + 3) (by omega) y r =
      charSeqElem G (m + 4) (by omega) x r) :
    y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x := by
  classical
  by_contra hy_not
  have hx_mem := MultipartiteGraph.maximalElements_subset _ x.2
  obtain ⟨S, hSsub, hS2, hI2, hx_eq⟩ := ((cleanFactorSeries G (m + 2)).mem_weakFactorSet_iff).mp
    (MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _ hx_mem)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_eq : ∀ z : CFSLevelVertex G (m + 3),
      z ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x →
        cfsToStage G (m + 3) (m + 2) le_rfl z ∈ S := by
    intro z hz
    rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsToStage_succ_top G (m + 2) x,
      cfsToStage_succ_of_lt G (m + 1) (m + 2) (by omega) z, cfsStepInr_adj_cfsStepInl_iff,
      hx_eq, Finset.mem_union] at hz
    refine hz.resolve_right ?_
    exact not_mem_inf_neighbors_of_part_eq G hSsub hSne
      ((cfsToStage_part G (m + 3) (m + 2) le_rfl z).trans (by ext; simp))
  have hsub_nbr := level_top_char_sub_nbr G m ih2 ih x y h1 h2 h3
  let u_y := cfsToStage G (m + 3) (m + 2) le_rfl y
  have hu_y_not : u_y ∉ S := fun huS ↦ hy_not (by
    rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y, cfsToStage_succ_top G (m + 2) x,
      cfsToStage_succ_of_lt G (m + 1) (m + 2) (by omega) y, cfsStepInr_adj_cfsStepInl_iff,
      hx_eq]
    exact Finset.mem_union_left _ huS)
  let S' := insert u_y S
  have hS'_sub : S' ⊆ (cleanFactorSeries G (m + 2)).level (Fin.last (m + 3)) := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · rw [MultipartiteGraph.mem_level_iff, cfsToStage_part]; rfl
    · exact hSsub hwS
  have hInf_eq := inf_neighbors_insert_eq_of_levelNeighbors_subset G (m + 2) x y hSsub hSne
    hS_eq hsub_nbr
  let Y := S' ∪ S'.inf (cleanFactorSeries G (m + 2)).neighbors
  have hS'ne : S'.Nonempty := ⟨u_y, Finset.mem_insert_self _ _⟩
  have hX_sdiff : x.1 \ (cleanFactorSeries G (m + 2)).level (Fin.last (m + 3)) =
      S.inf (cleanFactorSeries G (m + 2)).neighbors := by
    rw [hx_eq]; exact sdiff_level_last_eq_inf_neighbors _ hSsub hSne
  have hY_sdiff : Y \ (cleanFactorSeries G (m + 2)).level (Fin.last (m + 3)) =
      S.inf (cleanFactorSeries G (m + 2)).neighbors := by
    dsimp only [Y]; rw [sdiff_level_last_eq_inf_neighbors _ hS'_sub hS'ne, hInf_eq]
  have hY_mem : Y ∈ (cleanFactorSeries G (m + 2)).cleanFactorSet := by
    rw [MultipartiteGraph.mem_cleanFactorSet_iff]
    refine ⟨?_, ?_⟩
    · rw [MultipartiteGraph.mem_factorSet_iff]
      refine ⟨(MultipartiteGraph.mem_weakFactorSet_iff _).mpr ⟨S', hS'_sub, ?_, ?_, rfl⟩, ?_⟩
      · dsimp only [S']; rw [Finset.card_insert_of_notMem hu_y_not]; omega
      · rw [hInf_eq]; exact hI2
      · rw [hY_sdiff, ← hX_sdiff]
        exact ((cleanFactorSeries G (m + 2)).mem_factorSet_iff).mp
          (MultipartiteGraph.cleanFactorSet_subset_factorSet _ hx_mem) |>.2
    · intro u1 hu1 u2 hu2 p hp
      rw [MultipartiteGraph.weakFactorSet_inter_level_last hS'_sub hS'ne] at hu1 hu2
      have hp_lt : p.val < m + 2 := by rcases hp with hp0 | ⟨_, hle⟩ <;> omega
      have hp_case : p.val = 0 ∨ 2 ≤ p.val := by rcases hp with hp0 | ⟨h2p, _⟩ <;> omega
      have hln_eq : ∀ u ∈ S', (cleanFactorSeries G (m + 2)).levelNeighbors p u =
          (cleanFactorSeries G (m + 2)).levelNeighbors p u_y := by
        intro u hu
        obtain ⟨z, rfl⟩ := (mem_level_cfsToStage_iff G (m + 2) le_rfl).mp (hS'_sub hu)
        ext w
        rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
        refine and_congr_left fun hpart ↦ ?_
        obtain ⟨t, ht_eq⟩ := (mem_level_cfsToStage_iff G (m + 2) (by omega)).mp
          ((MultipartiteGraph.mem_level_iff _).mpr (hpart : (cleanFactorSeries G (m + 2)).part w =
            ⟨p.val, by omega⟩))
        rw [← ht_eq, ← mem_cfsLevelNeighbors_succ_iff G (m := m + 2) (j := p.val) (by omega) z t,
          ← mem_cfsLevelNeighbors_succ_iff G (m := m + 2) (j := p.val) (by omega) y t]
        rcases Finset.mem_insert.mp hu with hzu | hzS
        · cases cfsToStage_injective G (m + 3) (m + 2) le_rfl hzu; rfl
        · have hzA : z ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x := by
            rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsToStage_succ_top G (m + 2) x,
              cfsToStage_succ_of_lt G (m + 1) (m + 2) (by omega) z,
              cfsStepInr_adj_cfsStepInl_iff, hx_eq]
            exact Finset.mem_union_left _ hzS
          rw [cfsLevelNeighbors_eq_of_prefix G m ih (x := y) (y := z)
            (fun r hr ↦ (h3 r hr).trans (prefix_sub_of_mem_top_clean G m x hzA r hr))
            hp_lt hp_case]
      exact (hln_eq u1 hu1).trans (hln_eq u2 hu2).symm
  have hX_sub_Y : x.1 ⊆ Y := fun w hw ↦ by
    rw [hx_eq, Finset.mem_union] at hw
    change w ∈ S' ∪ S'.inf (cleanFactorSeries G (m + 2)).neighbors
    rw [Finset.mem_union, hInf_eq]
    exact hw.imp (fun h ↦ Finset.mem_insert_of_mem h) id
  have hEq := ((MultipartiteGraph.mem_maximalElements_iff).mp x.2).2 Y hY_mem hX_sub_Y
  apply hu_y_not
  have hmem_x : u_y ∈ x.1 := by
    rw [← hEq]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  rw [hx_eq, Finset.mem_union] at hmem_x
  exact hmem_x.resolve_right (not_mem_inf_neighbors_of_part_eq G hSsub hSne
    ((cfsToStage_part G (m + 3) (m + 2) le_rfl y).trans (by ext; simp)))

private lemma level_top_char_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (x : CFSLevelVertex G (m + 4)) (y : CFSLevelVertex G (m + 3)) :
    y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x ↔
      charSeqElem G (m + 4) (by omega) x (m + 1) ⊆
        charSeqElem G (m + 3) (by omega) y (m + 1) ∧
      charSeqElem G (m + 3) (by omega) y (m + 1) ⊆
        charSeqElem G (m + 4) (by omega) x (m + 2) ∧
      ∀ r < m + 1, charSeqElem G (m + 3) (by omega) y r =
        charSeqElem G (m + 4) (by omega) x r := by
  constructor
  · intro hy
    have hK : (containingCliques G) (charSeqElem G (m + 4) (by omega) x (m + 2)) ⊆
        (containingCliques G) (charSeqElem G (m + 3) (by omega) y (m + 1)) := by
      rw [(last_closed_succ G m ih x).2]
      intro C hC
      have hCy := ((mem_cfsLevelOneCliques_succ_iff G (m + 1) x).mp hC).2 y hy
      have hcl := (ih.last_closed y).2
      simp only [show m + 3 - 2 = m + 1 from by omega] at hcl
      rwa [hcl]
    exact ⟨(mid_char_succ G m ih2 ih x).2.2.1 y hy,
      ((containingCliques_subset_iff_of_mem_insert_univ G) (last_closed_succ G m ih x).1).mp hK,
      fun r hr ↦ (prefix_sub_of_mem_top_clean G m x hy r hr).symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact level_top_char_succ_mpr G m ih2 ih x y h1 h2 h3

private lemma surj_O_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (s : Fin (m + 3) → Finset V) (hs : ∀ i, s i ∈ (nontrivialCliqueIntersections G))
    (hmono : StrictMono s) :
    ∃ x : CFSLevelVertex G (m + 4), charSeq G (m + 4) (by omega) x = s := by
  classical
  let s_pref : Fin (m + 2) → Finset V := fun i ↦ s ⟨i.val, by omega⟩
  have hs_pref : ∀ i, s_pref i ∈ (nontrivialCliqueIntersections G) := fun i ↦ hs ⟨i.val, by omega⟩
  have hmono_pref : StrictMono s_pref := fun i j hij ↦ hmono (by simpa using hij)
  obtain ⟨w0, hw0⟩ := ih.surj_O s_pref hs_pref hmono_pref
  let O_low := s ⟨m + 1, by omega⟩
  let P := s ⟨m + 2, by omega⟩
  have hO_low_O : O_low ∈ (nontrivialCliqueIntersections G) := hs ⟨m + 1, by omega⟩
  have hP_O : P ∈ (nontrivialCliqueIntersections G) := hs ⟨m + 2, by omega⟩
  have hO_low_cl : O_low ∈ (cliqueClosureFamily G) :=
    (mem_nontrivialCliqueClosureFamily_iff G).mp
      ((nontrivialCliqueIntersections_subset_nontrivialCliqueClosureFamily G) hO_low_O) |>.1
  have hw0_eq : charSeqElem G (m + 3) (by omega) w0 (m + 1) = O_low :=
    congrFun hw0 ⟨m + 1, by omega⟩
  have hO_low_P : O_low ⊂ P :=
    hmono (by simp : (⟨m + 1, by omega⟩ : Fin (m + 3)) < ⟨m + 2, by omega⟩)
  obtain ⟨zP, hzP_last, hzP_pref⟩ := ih.extend_top w0 P hP_O (hw0_eq ▸ hO_low_P.subset)
  simp only [show m + 3 - 2 = m + 1 from by omega] at hzP_last hzP_pref
  let Y : Finset (CFSLevelVertex G (m + 3)) := Finset.univ.filter fun z ↦
    O_low ⊆ charSeqElem G (m + 3) (by omega) z (m + 1) ∧
    charSeqElem G (m + 3) (by omega) z (m + 1) ⊆ P ∧
    ∀ r < m + 1, charSeqElem G (m + 3) (by omega) z r =
      charSeqElem G (m + 3) (by omega) w0 r
  have hY_iff : ∀ z, z ∈ Y ↔
      O_low ⊆ charSeqElem G (m + 3) (by omega) z (m + 1) ∧
      charSeqElem G (m + 3) (by omega) z (m + 1) ⊆ P ∧
      ∀ r < m + 1, charSeqElem G (m + 3) (by omega) z r =
        charSeqElem G (m + 3) (by omega) w0 r := fun z ↦ by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
  have hw0_in : w0 ∈ Y := (hY_iff w0).mpr
    ⟨hw0_eq ▸ Finset.Subset.rfl, hw0_eq ▸ hO_low_P.subset, fun _ _ ↦ rfl⟩
  have hzP_in : zP ∈ Y := (hY_iff zP).mpr
    ⟨hzP_last ▸ hO_low_P.subset, hzP_last ▸ Finset.Subset.rfl, hzP_pref⟩
  have hw0_ne_zP : w0 ≠ zP := fun h ↦ hO_low_P.ne (hw0_eq.symm.trans (h ▸ hzP_last))
  have hY_card : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨w0, hw0_in, zP, hzP_in, hw0_ne_zP⟩
  have hY_inter : ∀ v : V,
      (∀ z ∈ Y, v ∈ charSeqElem G (m + 3) (by omega) z (m + 1)) → v ∈ O_low := by
    intro v hv
    have hv0 := hv w0 hw0_in
    rwa [hw0_eq] at hv0
  let I_mid := cfsLevelNeighbors G (m + 3) (m + 2) (by omega) w0
  have hI_card : 2 ≤ I_mid.card := two_le_card_cfsLevelNeighbors_pred G (m + 1) w0
  have hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (m + 3) (m + 2) (by omega) z := by
    intro z hz t ht
    have hzw := (hY_iff z).mp hz
    have htw := (ih.level_char (j := m + 2) (by omega) (by omega) w0 t).mp ht
    simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega] at htw
    rw [ih.level_char (j := m + 2) (by omega) (by omega) z t]
    simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
    refine ⟨(hzw.2.2 m (by omega)).symm ▸ htw.1, htw.2.1.trans (hw0_eq ▸ hzw.1), fun r hr ↦ ?_⟩
    rw [hzw.2.2 r (by omega)]
    exact htw.2.2 r hr
  have hI_O : O_low ⊆ cliqueSetOfCliques (G.maximalCliquesFinset.filter fun C ↦
      ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (m + 2) (by omega) t) := by
    have hfilter_eq : (G.maximalCliquesFinset.filter fun C ↦
        ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (m + 2) (by omega) t) =
        (containingCliques G) O_low := by
      have h1 : (G.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (m + 2) (by omega) t) =
          cfsLevelOneCliques G (m + 3) (by omega) w0 := by
        ext C
        rw [Finset.mem_filter, mem_cfsLevelOneCliques_succ_iff]
      rw [h1, ← (ih.last_closed w0).2]
      simp only [show m + 3 - 2 = m + 1 from by omega, hw0_eq]
    rw [hfilter_eq]
    exact (subset_cliqueSetOfCliques_containingCliques G) O_low
  obtain ⟨x, _, hx_P, hx_low, hx_pref⟩ := exists_cfsLevel_ge_four_eq_aux G m ih2 ih w0 O_low P
    hO_low_cl hP_O hO_low_P.subset (hw0_eq ▸ hO_low_P.subset) Y hY_iff hY_card hY_inter
    I_mid hI_card hI_sub hI_O
  refine ⟨x, ?_⟩
  funext i
  change charSeqElem G (m + 4) (by omega) x i.val = s i
  by_cases hi_top : i.val = m + 2
  · have hi_eq : i = ⟨m + 2, by omega⟩ := Fin.ext hi_top
    rw [hi_top, hx_P, hi_eq]
  · by_cases hi_mid : i.val = m + 1
    · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hi_mid
      rw [hi_mid, hx_low, hi_eq]
    · have hi_lt : i.val < m + 1 := by
        have := i.isLt
        omega
      rw [hx_pref i.val hi_lt]
      exact congrFun hw0 ⟨i.val, by omega⟩

private lemma extend_top_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega))
    (y : CFSLevelVertex G (m + 4)) (P : Finset V) (hP : P ∈ (nontrivialCliqueIntersections G))
    (hOP : charSeqElem G (m + 4) (by omega) y (m + 2) ⊆ P) :
    ∃ x : CFSLevelVertex G (m + 4),
      charSeqElem G (m + 4) (by omega) x (m + 2) = P ∧
      ∀ r < m + 2, charSeqElem G (m + 4) (by omega) x r =
        charSeqElem G (m + 4) (by omega) y r := by
  classical
  by_cases hEq : P = charSeqElem G (m + 4) (by omega) y (m + 2)
  · exact ⟨y, hEq.symm, fun _ _ ↦ rfl⟩
  · have hssub : charSeqElem G (m + 4) (by omega) y (m + 2) ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hOP, fun h ↦ hEq h.symm⟩
    let O_low := charSeqElem G (m + 4) (by omega) y (m + 1)
    have hA_top : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) y).card :=
      two_le_card_cfsLevelNeighbors_pred G (m + 2) y
    obtain ⟨w0, hw0A⟩ := Finset.card_pos.mp
      (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) y).card)
    have hw0_P : charSeqElem G (m + 3) (by omega) w0 (m + 1) ⊆ P :=
      ((level_top_char_succ G m ih2 ih y w0).mp hw0A |>.2.1).trans hOP
    have hO_low_cl : O_low ∈ (cliqueClosureFamily G) :=
      ((mem_nontrivialCliqueClosureFamily_iff G).mp (mid_char_succ G m ih2 ih y).1).1
    have hO_low_P : O_low ⊆ P := ((mid_char_succ G m ih2 ih y).2.2.2.2.2.subset).trans hOP
    let Y : Finset (CFSLevelVertex G (m + 3)) := Finset.univ.filter fun z ↦
      O_low ⊆ charSeqElem G (m + 3) (by omega) z (m + 1) ∧
      charSeqElem G (m + 3) (by omega) z (m + 1) ⊆ P ∧
      ∀ r < m + 1, charSeqElem G (m + 3) (by omega) z r =
        charSeqElem G (m + 3) (by omega) w0 r
    have hY_iff : ∀ z, z ∈ Y ↔
        O_low ⊆ charSeqElem G (m + 3) (by omega) z (m + 1) ∧
        charSeqElem G (m + 3) (by omega) z (m + 1) ⊆ P ∧
        ∀ r < m + 1, charSeqElem G (m + 3) (by omega) z r =
          charSeqElem G (m + 3) (by omega) w0 r := fun z ↦ by
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    have hVy_sub_Y : cfsLevelNeighbors G (m + 4) (m + 3) (by omega) y ⊆ Y := by
      intro z hz
      rw [hY_iff]
      have hzy := (level_top_char_succ G m ih2 ih y z).mp hz
      refine ⟨hzy.1, hzy.2.1.trans hOP, fun r hr ↦ ?_⟩
      exact (hzy.2.2 r hr).trans (prefix_sub_of_mem_top_clean G m y hw0A r hr)
    obtain ⟨zP, hzP_last, hzP_pref⟩ := ih.extend_top w0 P hP hw0_P
    simp only [show m + 3 - 2 = m + 1 from by omega] at hzP_last hzP_pref
    have hzP_in : zP ∈ Y := (hY_iff zP).mpr
      ⟨hzP_last ▸ hO_low_P, hzP_last ▸ Finset.Subset.rfl, hzP_pref⟩
    have hw0_in : w0 ∈ Y := hVy_sub_Y hw0A
    have hw0_ne_zP : w0 ≠ zP := by
      intro h
      have hw0_top := (level_top_char_succ G m ih2 ih y w0).mp hw0A |>.2.1
      exact hssub.ne (Finset.Subset.antisymm (hzP_last ▸ h ▸ hw0_top) hOP).symm
    have hY_card : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨w0, hw0_in, zP, hzP_in, hw0_ne_zP⟩
    have hY_inter : ∀ v : V,
        (∀ z ∈ Y, v ∈ charSeqElem G (m + 3) (by omega) z (m + 1)) → v ∈ O_low := by
      intro v hv
      rw [← (mid_char_succ G m ih2 ih y).2.2.2.1 v]
      intro z hz
      exact hv z (hVy_sub_Y hz)
    let I_mid := cfsLevelNeighbors G (m + 4) (m + 2) (by omega) y
    have hI_card : 2 ≤ I_mid.card := two_le_card_cfsLevelNeighbors_pred_pred G (m + 1) y
    have hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (m + 3) (m + 2) (by omega) z := by
      intro z hz t ht
      have ht_char := (level_mid_char_succ G m ih2 ih y t).mp ht
      have hz_char := (hY_iff z).mp hz
      rw [ih.level_char (j := m + 2) (by omega) (by omega) z t]
      simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
      refine ⟨?_, ht_char.2.1.trans hz_char.1, fun r hr ↦ ?_⟩
      · rw [hz_char.2.2 m (by omega), ← prefix_sub_of_mem_top_clean G m y hw0A m (by omega)]
        exact ht_char.1
      · rw [hz_char.2.2 r (by omega), ← prefix_sub_of_mem_top_clean G m y hw0A r (by omega)]
        exact ht_char.2.2 r hr
    have hI_O : O_low ⊆ cliqueSetOfCliques (G.maximalCliquesFinset.filter fun C ↦
        ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (m + 2) (by omega) t) := by
      have hO_eq : O_low = cliqueSetOfCliques (G.maximalCliquesFinset.filter fun D ↦
          ∀ t ∈ I_mid, D ∈ cfsLevelOneCliques G (m + 2) (by omega) t) :=
        charSeqElem_succ_of_lt G (by omega) (by omega) y
      rw [hO_eq]
    obtain ⟨x, _, hx_P, hx_low, hx_pref⟩ := exists_cfsLevel_ge_four_eq_aux G m ih2 ih w0 O_low P
      hO_low_cl hP hO_low_P hw0_P Y hY_iff hY_card hY_inter I_mid hI_card hI_sub hI_O
    refine ⟨x, hx_P, fun r hr ↦ ?_⟩
    by_cases hr_mid : r = m + 1
    · rw [hr_mid, hx_low]
    · rw [hx_pref r (by omega), ← prefix_sub_of_mem_top_clean G m y hw0A r (by omega)]

private lemma strictMono_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4)) :
    StrictMono (charSeq G (m + 4) (by omega) x) := by
  intro i j hij
  have hA_top : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
    two_le_card_cfsLevelNeighbors_pred G (m + 2) x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
  have hmc := mid_char_succ G m ih2 ih x
  change charSeqElem G (m + 4) (by omega) x i.val ⊂ charSeqElem G (m + 4) (by omega) x j.val
  by_cases hj_top : j.val = m + 2
  · by_cases hi_mid : i.val = m + 1
    · rw [hi_mid, hj_top]; exact hmc.2.2.2.2.2
    · rw [hj_top]; exact (hmc.2.2.2.2.1 i.val (by omega)).trans hmc.2.2.2.2.2
  · by_cases hj_mid : j.val = m + 1
    · rw [hj_mid]; exact hmc.2.2.2.2.1 i.val (by omega)
    · have hi_lt : i.val < m + 1 := by
        have := i.isLt; have := j.isLt; have := Fin.lt_def.mp hij; omega
      have hj_lt : j.val < m + 1 := by have := j.isLt; omega
      rw [prefix_sub_of_mem_top_clean G m x hy i.val hi_lt,
        prefix_sub_of_mem_top_clean G m x hy j.val hj_lt]
      exact (ih.strictMono y) (show (⟨i.val, by omega⟩ : Fin (m + 3 - 1)) < ⟨j.val, by omega⟩
        from Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))

private lemma mid_mem_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) (x : CFSLevelVertex G (m + 4))
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r + 1 < m + 4 - 1) :
    (r + 2 < m + 4 - 1 → charSeqElem G (m + 4) (by omega) x r ∈ (nontrivialCliqueIntersections G)) ∧
      charSeqElem G (m + 4) (by omega) x r ∈ (nontrivialCliqueClosureFamily G) := by
  classical
  by_cases hr_top : r = m + 1
  · subst hr_top; exact ⟨fun hlt ↦ absurd hlt (by omega), (mid_char_succ G m ih2 ih x).1⟩
  · by_cases hr_m : r = m
    · rw [hr_m]
      obtain ⟨y0, hy0A, hy0_cl⟩ := mid_char_succ_exists_y0 G m ih x
      rw [prefix_sub_of_mem_top_clean G m x hy0A m (by omega)]
      have hy0_mid := (ih.mid_mem y0 m (by omega) (by omega)).2
      have hy0_mem : charSeqElem G (m + 3) (by omega) y0 m ∈
          (nontrivialCliqueIntersections G) := by
        rw [mem_nontrivialCliqueClosureFamily_iff, (cliqueClosureFamily_eq_union G),
          Finset.mem_union] at hy0_mid
        rw [mem_nontrivialCliqueIntersections_iff]
        refine ⟨?_, hy0_mid.2⟩
        rcases hy0_mid.1 with hO' | hK
        · exact hO'
        · exfalso
          obtain ⟨D, hD⟩ := (containingCliques_nonempty_of_mem_cliqueClosureFamily G) hy0_cl
          have hDm := (mem_containingCliques_iff G).mp hD
          have hssub : charSeqElem G (m + 3) (by omega) y0 m ⊂
              charSeqElem G (m + 3) (by omega) y0 (m + 1) := by
            change charSeq G (m + 3) (by omega) y0 ⟨m, by omega⟩ ⊂
              charSeq G (m + 3) (by omega) y0 ⟨m + 1, by omega⟩
            exact ih.strictMono y0 (Fin.mk_lt_mk.mpr (by omega))
          have hDC : D ∈ (containingCliques G) (charSeqElem G (m + 3) (by omega) y0 m) :=
            (mem_containingCliques_iff G).mpr ⟨hDm.1, hssub.subset.trans hDm.2⟩
          rw [(containingCliques_of_mem_maximalCliques G) hK, Finset.mem_singleton] at hDC
          exact hssub.ne (Finset.Subset.antisymm hssub.subset (hDC ▸ hDm.2))
      exact ⟨fun _ ↦ hy0_mem,
        (nontrivialCliqueIntersections_subset_nontrivialCliqueClosureFamily G) hy0_mem⟩
    · have hA : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
        two_le_card_cfsLevelNeighbors_pred G (m + 2) x
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
      rw [prefix_sub_of_mem_top_clean G m x hy r (by omega)]
      have hy_mid := ih.mid_mem y r hr1 (show r + 1 < m + 3 - 1 by omega)
      exact ⟨fun _ ↦ hy_mid.1 (by omega), hy_mid.2⟩

/-- Inductive step: `CharSeqInvariant` lifts from `m + 2` and `m + 3` to `m + 4`
(`k = m + 4 ≥ 4`). -/
theorem charSeqInvariant_succ (G : SimpleGraph V) (m : ℕ)
    (ih2 : CharSeqInvariant G (m + 2) (by omega))
    (ih : CharSeqInvariant G (m + 3) (by omega)) :
    CharSeqInvariant G (m + 4) (by omega) :=
  { strictMono := strictMono_succ G m ih2 ih
    first_mem_O' := fun x ↦ by
      have hA : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
        two_le_card_cfsLevelNeighbors_pred G (m + 2) x
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
      rw [prefix_sub_of_mem_top_clean G m x hy 0 (by omega)]
      exact ih.first_mem_O' y
    first_mem_O_of_eq_two := fun h ↦ absurd h (by omega)
    two_mem_O := fun _ x ↦ by
      rcases m with _ | q
      · exact (mid_char_succ G 0 ih2 ih x).2.1 rfl
      · have hA : 2 ≤ (cfsLevelNeighbors G (q + 5) (q + 4) (by omega) x).card :=
          two_le_card_cfsLevelNeighbors_pred G (q + 3) x
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by omega : 0 < (cfsLevelNeighbors G (q + 5) (q + 4) (by omega) x).card)
        rw [prefix_sub_of_mem_top_clean G (q + 1) x hy 1 (by omega)]
        exact ih.two_mem_O (by omega) y
    mid_mem := mid_mem_succ G m ih2 ih
    last_closed := last_closed_succ G m ih
    last_mem_O_of_eq_three := fun h ↦ absurd h (by omega)
    inj := fun x₁ x₂ hseq ↦ by
      have hV_top_eq : cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x₁ =
          cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x₂ := by
        ext y
        rw [level_top_char_succ G m ih2 ih x₁ y, level_top_char_succ G m ih2 ih x₂ y]
        have h_top : charSeqElem G (m + 4) (by omega) x₁ (m + 2) =
            charSeqElem G (m + 4) (by omega) x₂ (m + 2) := congrFun hseq ⟨m + 2, by omega⟩
        have h_mid : charSeqElem G (m + 4) (by omega) x₁ (m + 1) =
            charSeqElem G (m + 4) (by omega) x₂ (m + 1) := congrFun hseq ⟨m + 1, by omega⟩
        simp only [h_top, h_mid]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
        have hr_eq : charSeqElem G (m + 4) (by omega) x₁ r =
            charSeqElem G (m + 4) (by omega) x₂ r := congrFun hseq ⟨r, by omega⟩
        rw [hr_eq]
      exact cfsLevelVertex_ext_of_cfsLevelNeighbors_pred_eq G (m + 2) hV_top_eq
    surj_O := surj_O_succ G m ih2 ih
    extend_top := fun y P hP hOP ↦ by
      simpa only [show m + 4 - 2 = m + 2 from by omega] using
        extend_top_succ G m ih2 ih y P hP (by
          simpa only [show m + 4 - 2 = m + 2 from by omega] using hOP)
    level_char := fun {j} hj2 hjk x z ↦ by
      by_cases hj_top : j = m + 3
      · subst hj_top
        simpa only [show m + 3 - 2 = m + 1 from by omega,
          show m + 3 - 1 = m + 2 from by omega] using level_top_char_succ G m ih2 ih x z
      · by_cases hj_mid : j = m + 2
        · subst hj_mid
          simpa only [show m + 2 - 2 = m from by omega,
            show m + 2 - 1 = m + 1 from by omega] using level_mid_char_succ G m ih2 ih x z
        · have hA : 2 ≤ (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card :=
            two_le_card_cfsLevelNeighbors_pred G (m + 2) x
          obtain ⟨y, hy⟩ := Finset.card_pos.mp
            (by omega : 0 < (cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x).card)
          have hV_eq := cfsLevelNeighbors_eq_of_mem_top_clean G m x hy (Or.inr ⟨hj2, by omega⟩)
          rw [← hV_eq, ih.level_char hj2 (by omega) y z]
          have hA' := prefix_sub_of_mem_top_clean G m x hy (j - 2) (by omega)
          have hB' := prefix_sub_of_mem_top_clean G m x hy (j - 1) (by omega)
          simp only [hA', hB']
          refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
          rw [prefix_sub_of_mem_top_clean G m x hy r (by omega)] }

/-- Full induction invariant `CharSeqInvariant G k hk` for every graph `G` and every level
`k ≥ 2`. -/
theorem charSeqInvariant (G : SimpleGraph V) :
    ∀ k : ℕ, (hk : 2 ≤ k) → CharSeqInvariant G k hk
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, _ => charSeqInvariant_two G
  | 3, _ => charSeqInvariant_three G
  | m + 4, _ =>
    charSeqInvariant_succ G m (charSeqInvariant G (m + 2) (by omega))
      (charSeqInvariant G (m + 3) (by omega))

/-- **Strict monotonicity**: for every `k ≥ 2` and `x ∈ V_k`, the characterising sequence
`S(x) = (O_1(x), ..., O_{k-1}(x))` is strictly increasing with respect to subset inclusion. -/
theorem charSeq_strictMono (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) :
    StrictMono (charSeq G k hk x) :=
  (charSeqInvariant G k hk).strictMono x

/-- Sharp membership for lower intermediate entries (`2 ≤ j ≤ k - 3`, 0-based `1 ≤ r < k - 3`):
every entry `O_{r+1}(x)` with `1 ≤ r` and `r + 2 < k - 1` belongs to `O`
(`(nontrivialCliqueIntersections G)`), and for every `k ≥ 3` (`r = 1`), `O_2(x) ∈ O` as well. -/
theorem charSeqElem_mem_nontrivialCliqueIntersections_of_lt (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) (x : CFSLevelVertex G k) {r : ℕ}
    (hr : (k = 2 ∧ r = 0) ∨ (3 ≤ k ∧ r = 1) ∨ (4 ≤ k ∧ 1 ≤ r ∧ r + 2 < k - 1)) :
    charSeqElem G k hk x r ∈ (nontrivialCliqueIntersections G) := by
  have inv := charSeqInvariant G k hk
  rcases hr with ⟨rfl, rfl⟩ | ⟨hk3, rfl⟩ | ⟨hk4, hr1, hrk⟩
  · exact inv.first_mem_O_of_eq_two rfl x
  · exact inv.two_mem_O hk3 x
  · exact (inv.mid_mem x r hr1 (by omega)).1 hrk

/-- Sharp membership for the `(k - 2)`-th entry `O_{k-2}(x)` (0-based `r = k - 3`) when `k ≥ 4`:
`O_{k-2}(x) ∈ Ō = (nontrivialCliqueClosureFamily G)` (equal to `O` at `k = 4`, and possibly a
single maximal clique in `K(G) \ O` when `k ≥ 5`). -/
theorem charSeqElem_pred_mem_nontrivialCliqueClosureFamily (G : SimpleGraph V) {k : ℕ}
    (hk : 4 ≤ k) (x : CFSLevelVertex G k) :
    charSeqElem G k (by omega) x (k - 3) ∈ (nontrivialCliqueClosureFamily G) :=
  ((charSeqInvariant G k (by omega)).mid_mem x (k - 3) (by omega) (by omega)).2

/-- Sharp membership for the first entry `O_1(x)` and final entry `O_{k-1}(x)`:
`O_1(x) ∈ O'` and `O_{k-1}(x) ∈ Ō' ∪ {V(G)}` with `K(O_{k-1}(x)) = V_1(x)`. -/
theorem charSeqElem_last_mem_cliqueClosureFamily_or_univ (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) (x : CFSLevelVertex G k) :
    charSeqElem G k hk x 0 ∈ (cliqueIntersections G) ∧
      (charSeqElem G k hk x (k - 2) ∈ (cliqueClosureFamily G) ∨
        charSeqElem G k hk x (k - 2) = Finset.univ) ∧
      (containingCliques G) (charSeqElem G k hk x (k - 2)) = cfsLevelOneCliques G k hk x :=
  let inv := charSeqInvariant G k hk
  ⟨inv.first_mem_O' x, (inv.last_closed x).1, (inv.last_closed x).2⟩

/-- **Injectivity**: `x ↦ S(x)` is injective on `V_k` for every `k ≥ 2`. -/
theorem charSeq_injective (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (charSeq G k hk) :=
  (charSeqInvariant G k hk).inj

/-- **Surjectivity**: `x ↦ S(x)` is surjective onto strictly increasing `(k - 1)`-chains of
elements of `O`. -/
theorem charSeq_surjective_of_nontrivialCliqueIntersections (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) (s : Fin (k - 1) → Finset V)
    (hs : ∀ i, s i ∈ (nontrivialCliqueIntersections G)) (hmono : StrictMono s) :
    ∃ x : CFSLevelVertex G k, charSeq G k hk x = s :=
  (charSeqInvariant G k hk).surj_O s hs hmono

/-- Inductive characterization `H_4`: for `2 ≤ j < k`, `V_j(x)` consists precisely of those
`y ∈ V_j` whose first `j - 2` entries match `S(x)` and whose `(j - 1)`-th entry lies in
`[O_{j-1}(x), O_j(x)]`. -/
theorem cfsLevelNeighbors_eq_chainFilter (G : SimpleGraph V) {k j : ℕ} (hj2 : 2 ≤ j)
    (hjk : j < k) (x : CFSLevelVertex G k) (y : CFSLevelVertex G j) :
    y ∈ cfsLevelNeighbors G k j hjk x ↔
      charSeqElem G k (by omega) x (j - 2) ⊆ charSeqElem G j (by omega) y (j - 2) ∧
      charSeqElem G j (by omega) y (j - 2) ⊆ charSeqElem G k (by omega) x (j - 1) ∧
      ∀ r < j - 2, charSeqElem G j (by omega) y r = charSeqElem G k (by omega) x r :=
  (charSeqInvariant G k (by omega)).level_char hj2 hjk x y

/-- Definition 9 (`\label{DefCharSeq}`): for every `k ≥ 2`, `x : CFSLevelVertex G k`, and
every `m` with `m + 2 < k` (corresponding to `j = m + 2 ∈ ⟦2, k - 1⟧`), `charSeqElem` satisfies
`K(O_{m+2}(x)) = ⋂_{y ∈ V_{m+2}(x)} V_1(y)` and lies in `Ō' ∪ {V(G)}`. -/
theorem charSeqElem_containingCliques_eq_inter (G : SimpleGraph V) {k m : ℕ} (hk : 2 ≤ k)
    (hm : m + 2 < k) (x : CFSLevelVertex G k) :
    (containingCliques G) (charSeqElem G k hk x (m + 1)) =
      G.maximalCliquesFinset.filter (fun C ↦
        ∀ y ∈ cfsLevelNeighbors G k (m + 2) hm x,
          C ∈ cfsLevelOneCliques G (m + 2) (by omega) y) ∧
      (charSeqElem G k hk x (m + 1) ∈ cliqueClosureFamily G ∨
        charSeqElem G k hk x (m + 1) = Finset.univ) := by
  have hfilter :
      G.maximalCliquesFinset.filter (fun C ↦
        ∀ y ∈ cfsLevelNeighbors G k (m + 2) hm x,
          C ∈ cfsLevelOneCliques G (m + 2) (by omega) y) =
      G.maximalCliquesFinset.filter (fun C ↦
        ∀ y ∈ cfsLevelNeighbors G k (m + 2) hm x,
          C ∈ (containingCliques G) (charSeqElem G (m + 2) (by omega) y m)) := by
    ext C
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    have hcl := ((charSeqInvariant G (m + 2) (by omega)).last_closed y).2
    simp only [show m + 2 - 2 = m from by omega] at hcl
    rw [hcl]
  rw [charSeqElem_succ_of_lt G hk hm x, hfilter]
  convert biInter_containingCliques_eq G (two_le_card_maximalCliques_of_cfsLevelVertex G hk x)
    (cfsLevelNeighbors G k (m + 2) hm x) (fun y ↦ charSeqElem G (m + 2) (by omega) y m)

/-- Uniqueness in Definition 9 (`\label{DefCharSeq}`): for every `k ≥ 2`, `m + 2 < k`, and
`x : CFSLevelVertex G k`, `charSeqElem G k hk x (m + 1)` is the unique element `O ∈ Ō' ∪ {V(G)}`
satisfying `K(O) = ⋂_{y ∈ V_{m+2}(x)} V_1(y)`. -/
theorem existsUnique_mem_cliqueClosureFamily_or_univ_charSeqElem (G : SimpleGraph V) {k m : ℕ}
    (hk : 2 ≤ k) (hm : m + 2 < k) (x : CFSLevelVertex G k) :
    ∃! O : Finset V,
      (O ∈ cliqueClosureFamily G ∨ O = Finset.univ) ∧
      (containingCliques G) O =
        G.maximalCliquesFinset.filter (fun C ↦
          ∀ y ∈ cfsLevelNeighbors G k (m + 2) hm x,
            C ∈ cfsLevelOneCliques G (m + 2) (by omega) y) := by
  have hchar := charSeqElem_containingCliques_eq_inter G hk hm x
  refine ⟨charSeqElem G k hk x (m + 1), ⟨hchar.2, hchar.1⟩, fun O' ⟨hO'_mem, hO'_eq⟩ ↦ ?_⟩
  rw [← cliqueSetOfCliques_containingCliques_of_mem_insert_univ G
    (two_le_card_maximalCliques_of_cfsLevelVertex G hk x) hO'_mem,
    hO'_eq, ← charSeqElem_succ_of_lt G hk hm x]

end CharSeqInductive

end Papers.arxiv_2103_04447
