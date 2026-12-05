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

public import Papers.arxiv_2103_04447.CharSeqBase

import Mathlib.Data.Finset.Card

/-!
# Generic `V_k` Vertex Construction for `k ≥ 4`

This module proves `exists_cfsLevel_ge_four_eq_aux`, constructing vertices at level `k = n + 4`
of `CFS(G)` from an interval `Y ⊆ V_{n+3}` with fixed lower characterising sequence prefix.

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4, `arXiv:2103.04447v1`):
- `exists_cfsLevel_ge_four_eq_aux`: generic `V_k` vertex construction for the inductive step of
  characterising sequences (`\label{ThCharSeq}`).
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section CharSeqBuild

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cfsLevelGeFour_prefix_eq (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    {z : CFSLevelVertex G (n + 3)} (hzY : z ∈ Y) {p : ℕ} (hp : p < n + 2)
    (hcase : p = 0 ∨ 2 ≤ p) :
    cfsLevelNeighbors G (n + 3) p (by omega) z =
      cfsLevelNeighbors G (n + 3) p (by omega) w0 := by
  have hpref := ((hY_iff z).mp hzY).2.2
  rcases hcase with rfl | hp2
  · ext v
    have h0 := hpref 0 (by omega)
    change (v : V) ∈ charSeqElem G (n + 3) (by omega) z 0 ↔
      (v : V) ∈ charSeqElem G (n + 3) (by omega) w0 0
    rw [h0]
  · ext t
    rw [ih.level_char hp2 (by omega) z t, ih.level_char hp2 (by omega) w0 t]
    have hA := hpref (p - 2) (by omega)
    have hB := hpref (p - 1) (by omega)
    simp only [hA, hB]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
    rw [hpref r (by omega)]

private lemma cfsLevelGeFour_inf_props (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (P : Finset V) (zP : CFSLevelVertex G (n + 3))
    (hzP_last : charSeqElem G (n + 3) (by omega) zP (n + 1) = P)
    (Y : Finset (CFSLevelVertex G (n + 3))) (hzP_mem : zP ∈ Y)
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y →
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P)
    (hY_card : 2 ≤ Y.card)
    (I_mid : Finset (CFSLevelVertex G (n + 2)))
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z) :
    let S := Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)
    S ⊆ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)) ∧
      S.Nonempty ∧ 2 ≤ S.card ∧
      (∀ c : CFSLevelVertex G 1,
        cfsToStage G 1 (n + 2) (by omega) c ∈ S.inf (cleanFactorSeries G (n + 2)).neighbors ↔
          (c : {C : Finset V // C ∈ G.maximalCliquesFinset}).1 ∈ (containingCliques G) P) ∧
      (∀ t ∈ I_mid, cfsToStage G (n + 2) (n + 2) (by omega) t ∈
        S.inf (cleanFactorSeries G (n + 2)).neighbors) := by
  classical
  intro S
  have hSsub : S ⊆ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)) := by
    intro u hu; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu
    rw [MultipartiteGraph.mem_level_iff, cfsToStage_part]; rfl
  have hS2 : 2 ≤ S.card := by
    rw [Finset.card_image_of_injective _ (cfsToStage_injective G (n + 3) (n + 2) le_rfl)]
    exact hY_card
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hSsub, hSne, hS2, ?_, ?_⟩
  · intro c; let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
    rw [MultipartiteGraph.mem_inf_neighbors_iff hSne, mem_containingCliques_iff]; constructor
    · intro hall; refine ⟨cSub.2, ?_⟩
      have hc_adj := (mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := 1) (by omega) zP c).mpr
        (hall _ (Finset.mem_image_of_mem _ hzP_mem))
      have hc_mem := (mem_cfsLevelOneCliques_iff G (by omega) zP).mpr ⟨cSub.2, hc_adj⟩
      have hcl := (ih.last_closed zP).2
      simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
      rw [← hcl, hzP_last, mem_containingCliques_iff] at hc_mem
      exact hc_mem.2
    · rintro ⟨_, hPc⟩ u huS; obtain ⟨z, hzY, rfl⟩ := Finset.mem_image.mp huS
      rw [← mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := 1) (by omega) z c]
      have hz_sub : charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P := hY_iff z hzY
      have hc_mem := (mem_containingCliques_iff G).mpr ⟨cSub.2, hz_sub.trans hPc⟩
      have hcl := (ih.last_closed z).2
      simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
      rw [hcl, mem_cfsLevelOneCliques_iff] at hc_mem
      exact hc_mem.2
  · intro t ht; rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
    intro u huS; obtain ⟨z, hzY, rfl⟩ := Finset.mem_image.mp huS
    exact (mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := n + 2) (by omega) z t).mp
      (hI_sub z hzY ht)

private lemma cfsLevelGeFour_cand_mem (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V) (zP : CFSLevelVertex G (n + 3))
    (hzP_last : charSeqElem G (n + 3) (by omega) zP (n + 1) = P)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    (hzP_mem : zP ∈ Y) (hY_card : 2 ≤ Y.card)
    (I_mid : Finset (CFSLevelVertex G (n + 2))) (hI_card : 2 ≤ I_mid.card)
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z) :
    let S := Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)
    let X := S ∪ S.inf (cleanFactorSeries G (n + 2)).neighbors
    X ∈ (cleanFactorSeries G (n + 2)).cleanFactorSet := by
  classical
  intro S X
  obtain ⟨hSsub, hSne, hS2, _, hInf_mid⟩ :=
    cfsLevelGeFour_inf_props G n ih P zP hzP_last Y hzP_mem
      (fun z hz ↦ ((hY_iff z).mp hz).2.1) hY_card I_mid hI_sub
  have hX_sd : X \ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)) =
      S.inf (cleanFactorSeries G (n + 2)).neighbors :=
    sdiff_level_last_eq_inf_neighbors _ hSsub hSne
  have hX_mid : 2 ≤ ((X \ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3))) ∩
      (cleanFactorSeries G (n + 2)).level (⟨n + 2, by omega⟩ : Fin (n + 4))).card := by
    have himg_sub : I_mid.image (cfsToStage G (n + 2) (n + 2) (by omega)) ⊆
        (X \ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3))) ∩
          (cleanFactorSeries G (n + 2)).level (⟨n + 2, by omega⟩ : Fin (n + 4)) := by
      intro u hu; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_inter, hX_sd]
      exact ⟨hInf_mid t ht, (MultipartiteGraph.mem_level_iff _).mpr (cfsToStage_part ..)⟩
    have hci : (I_mid.image (cfsToStage G (n + 2) (n + 2) (by omega))).card = I_mid.card :=
      Finset.card_image_of_injective _ (cfsToStage_injective G (n + 2) (n + 2) (by omega))
    exact hI_card.trans (hci ▸ Finset.card_le_card himg_sub)
  rw [MultipartiteGraph.mem_cleanFactorSet_iff]; refine ⟨?_, ?_⟩
  · rw [MultipartiteGraph.mem_factorSet_iff]; refine ⟨?_, hX_mid⟩
    rw [MultipartiteGraph.mem_weakFactorSet_iff]; refine ⟨S, hSsub, hS2, ?_, rfl⟩
    exact hX_mid.trans (Finset.card_le_card (hX_sd ▸ Finset.inter_subset_left))
  · intro u1 hu1 u2 hu2 p hp
    rw [MultipartiteGraph.weakFactorSet_inter_level_last hSsub hSne] at hu1 hu2
    obtain ⟨z1, hz1Y, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨z2, hz2Y, rfl⟩ := Finset.mem_image.mp hu2
    have hp_lt : p.val < n + 2 := by rcases hp with h0 | ⟨_, hle⟩ <;> omega
    have hp_case : p.val = 0 ∨ 2 ≤ p.val := by rcases hp with h0 | ⟨h2, _⟩ <;> omega
    ext w
    rw [MultipartiteGraph.mem_levelNeighbors_iff, MultipartiteGraph.mem_levelNeighbors_iff]
    refine and_congr_left fun hpart ↦ ?_
    obtain ⟨t, ht_eq⟩ := (mem_level_cfsToStage_iff G (n + 2) (by omega)).mp
      ((MultipartiteGraph.mem_level_iff _).mpr (hpart : (cleanFactorSeries G (n + 2)).part w =
        ⟨p.val, by omega⟩))
    rw [← ht_eq, ← mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := p.val) (by omega) z1 t,
      ← mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := p.val) (by omega) z2 t]
    rw [cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hz1Y hp_lt hp_case,
      cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hz2Y hp_lt hp_case]

private lemma cfsLevelGeFour_superset_sub (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V)
    (hP : P ∈ (nontrivialCliqueIntersections G)) (zP : CFSLevelVertex G (n + 3))
    (hzP_last : charSeqElem G (n + 3) (by omega) zP (n + 1) = P)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    (hzP_mem : zP ∈ Y) (hY_card : 2 ≤ Y.card)
    (I_mid : Finset (CFSLevelVertex G (n + 2)))
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z)
    (hI_O : O_low ⊆ cliqueSetOfCliques (G.maximalCliquesFinset.filter fun C ↦
      ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (n + 2) (by omega) t))
    {S' : Finset (cleanFactorSeriesVertex G (n + 2))}
    (hS'sub : S' ⊆ (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3))) (hS'ne : S'.Nonempty)
    (hY'_clean : ∀ x ∈ (S' ∪ S'.inf (cleanFactorSeries G (n + 2)).neighbors) ∩
        (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)),
      ∀ y ∈ (S' ∪ S'.inf (cleanFactorSeries G (n + 2)).neighbors) ∩
        (cleanFactorSeries G (n + 2)).level (Fin.last (n + 3)),
      ∀ p : Fin (n + 4), p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ n + 1) →
        (cleanFactorSeries G (n + 2)).levelNeighbors p x =
          (cleanFactorSeries G (n + 2)).levelNeighbors p y)
    (hS_sub_S' : Y.image (cfsToStage G (n + 3) (n + 2) le_rfl) ⊆ S')
    (hInf_eq : S'.inf (cleanFactorSeries G (n + 2)).neighbors =
      (Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)).inf (cleanFactorSeries G (n + 2)).neighbors) :
    S' ⊆ Y.image (cfsToStage G (n + 3) (n + 2) le_rfl) := by
  classical
  have h2_max := two_le_card_maximalCliques_of_cfsLevelVertex G (by omega) w0
  have hP' := (mem_nontrivialCliqueIntersections_iff G).mp hP |>.1
  have hP_cl := (cliqueIntersections_subset_cliqueClosureFamily G) hP'
  obtain ⟨_, _, _, hInf_level1, hInf_mid⟩ :=
    cfsLevelGeFour_inf_props G n ih P zP hzP_last Y hzP_mem
      (fun z hz ↦ ((hY_iff z).mp hz).2.1) hY_card I_mid hI_sub
  have hS'_int := MultipartiteGraph.weakFactorSet_inter_level_last hS'sub hS'ne
  have hzPs_in_S' := hS_sub_S' (Finset.mem_image_of_mem _ hzP_mem)
  intro u huS'
  obtain ⟨z, rfl⟩ := (mem_level_cfsToStage_iff G (n + 2) (by omega)).mp (hS'sub huS')
  apply Finset.mem_image_of_mem
  have hz_pref : ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
      charSeqElem G (n + 3) (by omega) w0 r := by
    have hVp : ∀ (p : ℕ) (hp : p < n + 2), p = 0 ∨ 2 ≤ p →
        cfsLevelNeighbors G (n + 3) p (by omega) z =
          cfsLevelNeighbors G (n + 3) p (by omega) w0 := by
      intro p hp hcase
      have hp_cl : p = 0 ∨ (2 ≤ p ∧ p ≤ n + 1) := by rcases hcase with rfl | h2 <;> omega
      have hln := hY'_clean (cfsToStage G (n + 3) (n + 2) le_rfl z)
        (by rw [hS'_int]; exact huS')
        (cfsToStage G (n + 3) (n + 2) le_rfl zP) (by rw [hS'_int]; exact hzPs_in_S')
        ⟨p, by omega⟩ hp_cl
      rw [← cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hzP_mem hp hcase]
      ext t
      have hln_z : cfsToStage G p (n + 2) (by omega) t ∈
          (cleanFactorSeries G (n + 2)).levelNeighbors ⟨p, by omega⟩
            (cfsToStage G (n + 3) (n + 2) le_rfl z) ↔
          t ∈ cfsLevelNeighbors G (n + 3) p (by omega) z := by
        rw [MultipartiteGraph.mem_levelNeighbors_iff, mem_cfsLevelNeighbors_succ_iff,
          cfsToStage_part]; exact and_iff_left rfl
      have hln_zP : cfsToStage G p (n + 2) (by omega) t ∈
          (cleanFactorSeries G (n + 2)).levelNeighbors ⟨p, by omega⟩
            (cfsToStage G (n + 3) (n + 2) le_rfl zP) ↔
          t ∈ cfsLevelNeighbors G (n + 3) p (by omega) zP := by
        rw [MultipartiteGraph.mem_levelNeighbors_iff, mem_cfsLevelNeighbors_succ_iff,
          cfsToStage_part]; exact and_iff_left rfl
      rw [← hln_z, ← hln_zP, hln]
    intro r hr; rcases r with _ | q
    · ext v; change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (n + 3) 0 (by omega) z ↔
        (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (n + 3) 0 (by omega) w0
      rw [hVp 0 (by omega) (Or.inl rfl)]
    · exact charSeqElem_succ_eq_of_cfsLevelNeighbors_eq G (by omega) (by omega) (by omega)
        (by omega) (hVp (q + 2) (by omega) (Or.inr (by omega)))
  have hz_le_P : charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P := by
    have hK_sub : (containingCliques G) P ⊆ cfsLevelOneCliques G (n + 3) (by omega) z := by
      intro C hC; rw [mem_cfsLevelOneCliques_iff]
      have hCmax := (mem_containingCliques_iff G).mp hC |>.1
      refine ⟨hCmax, ?_⟩
      have hcI := (hInf_level1 (⟨C, hCmax⟩ : CFSLevelVertex G 1)).mpr hC
      rw [← hInf_eq, MultipartiteGraph.mem_inf_neighbors_iff hS'ne] at hcI
      exact (mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := 1) (by omega) z
        (⟨C, hCmax⟩ : CFSLevelVertex G 1)).mpr (hcI _ huS')
    have hcl := (ih.last_closed z).2
    simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
    rw [← hcl] at hK_sub
    rcases (ih.last_closed z).1 with hz_cl | hz_univ
    · simp only [show n + 3 - 2 = n + 1 from by omega] at hz_cl
      exact ((containingCliques_subset_iff G) hP_cl).mp hK_sub
    · simp only [show n + 3 - 2 = n + 1 from by omega] at hz_univ
      rw [hz_univ, containingCliques_univ_eq_empty_of_two_le_card G h2_max] at hK_sub
      exfalso; obtain ⟨C, hC⟩ := Finset.card_pos.mp (by
        have := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hP'; omega :
        0 < ((containingCliques G) P).card)
      exact Finset.notMem_empty C (hK_sub hC)
  have hOlow_le_z : O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) := by
    have hImid_sub_z : I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z := fun t ht ↦ by
      have htI := hInf_mid t ht
      rw [← hInf_eq, MultipartiteGraph.mem_inf_neighbors_iff hS'ne] at htI
      exact (mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := n + 2) (by omega) z t).mpr
        (htI _ huS')
    have hV1z_sub : cfsLevelOneCliques G (n + 3) (by omega) z ⊆
        G.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (n + 2) (by omega) t := fun C hC ↦ by
      rw [mem_cfsLevelOneCliques_succ_iff] at hC
      exact Finset.mem_filter.mpr ⟨hC.1, fun t ht ↦ hC.2 t (hImid_sub_z ht)⟩
    have hz_cl : charSeqElem G (n + 3) (by omega) z (n + 1) ∈ (cliqueClosureFamily G) := by
      rcases (ih.last_closed z).1 with h | h
      · simpa [show n + 3 - 2 = n + 1 from by omega] using h
      · exfalso
        have hcl := (ih.last_closed z).2
        simp only [show n + 3 - 2 = n + 1 from by omega] at h hcl
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (by
          have := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hP'; omega :
          0 < ((containingCliques G) P).card)
        have hCmax := (mem_containingCliques_iff G).mp hC |>.1
        have hcI := (hInf_level1 (⟨C, hCmax⟩ : CFSLevelVertex G 1)).mpr hC
        rw [← hInf_eq, MultipartiteGraph.mem_inf_neighbors_iff hS'ne] at hcI
        have hc_in := (mem_cfsLevelOneCliques_iff G (by omega) z).mpr ⟨hCmax,
          (mem_cfsLevelNeighbors_succ_iff G (m := n + 2) (j := 1) (by omega) z
            (⟨C, hCmax⟩ : CFSLevelVertex G 1)).mpr (hcI _ huS')⟩
        rw [← hcl, h, containingCliques_univ_eq_empty_of_two_le_card G h2_max] at hc_in
        exact Finset.notMem_empty C hc_in
    have hV1z_eq : cliqueSetOfCliques (cfsLevelOneCliques G (n + 3) (by omega) z) =
        charSeqElem G (n + 3) (by omega) z (n + 1) := by
      have hcl := (ih.last_closed z).2
      simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
      rw [← hcl]; exact (cliqueSetOfCliques_containingCliques G) hz_cl
    exact hI_O.trans (hV1z_eq ▸ cliqueSetOfCliques_anti hV1z_sub)
  exact (hY_iff z).mpr ⟨hOlow_le_z, hz_le_P, hz_pref⟩

private lemma cfsLevelGeFour_maximal_cand (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V)
    (hP : P ∈ (nontrivialCliqueIntersections G)) (zP : CFSLevelVertex G (n + 3))
    (hzP_last : charSeqElem G (n + 3) (by omega) zP (n + 1) = P)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    (hzP_mem : zP ∈ Y) (hY_card : 2 ≤ Y.card)
    (I_mid : Finset (CFSLevelVertex G (n + 2))) (hI_card : 2 ≤ I_mid.card)
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z)
    (hI_O : O_low ⊆ cliqueSetOfCliques (G.maximalCliquesFinset.filter fun C ↦
      ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (n + 2) (by omega) t)) :
    let S := Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)
    let X := S ∪ S.inf (cleanFactorSeries G (n + 2)).neighbors
    X ∈ MultipartiteGraph.maximalElements (cleanFactorSeries G (n + 2)).cleanFactorSet := by
  classical
  intro S X
  obtain ⟨hSsub, hSne, _, _, _⟩ :=
    cfsLevelGeFour_inf_props G n ih P zP hzP_last Y hzP_mem
      (fun z hz ↦ ((hY_iff z).mp hz).2.1) hY_card I_mid hI_sub
  have hX_mem := cfsLevelGeFour_cand_mem G n ih w0 O_low P zP hzP_last Y hY_iff hzP_mem
    hY_card I_mid hI_card hI_sub
  rw [MultipartiteGraph.mem_maximalElements_iff]; refine ⟨hX_mem, fun Y' hY'F hXY' ↦ ?_⟩
  obtain ⟨S', hS'sub, hS'2, _, rfl⟩ := ((cleanFactorSeries G (n + 2)).mem_weakFactorSet_iff).mp
    (MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _ hY'F)
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS_sub_S' : S ⊆ S' := fun u huS ↦
    (Finset.mem_union.mp (hXY' (Finset.mem_union_left _ huS))).resolve_right
      (not_mem_inf_neighbors_of_part_eq G hS'sub hS'ne
        ((MultipartiteGraph.mem_level_iff _).mp (hSsub huS)))
  have hInf_eq : S'.inf (cleanFactorSeries G (n + 2)).neighbors =
      S.inf (cleanFactorSeries G (n + 2)).neighbors := by
    apply Finset.Subset.antisymm
    · intro u huI'; rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
      exact fun a haS ↦ (MultipartiteGraph.mem_inf_neighbors_iff hS'ne).mp huI' a (hS_sub_S' haS)
    · intro u huI; rcases Finset.mem_union.mp (hXY' (Finset.mem_union_right _ huI)) with h | h
      · exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp huI w hwS
        exact (cleanFactorSeries G (n + 2)).part_ne_of_adj hadj
          (((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
            ((MultipartiteGraph.mem_level_iff _).mp (hS'sub h)).symm)
      · exact h
  have hS'_sub_S := cfsLevelGeFour_superset_sub G n ih w0 O_low P hP zP hzP_last Y
    hY_iff hzP_mem hY_card I_mid hI_sub hI_O hS'sub hS'ne
    (((cleanFactorSeries G (n + 2)).mem_cleanFactorSet_iff).mp hY'F).2 hS_sub_S' hInf_eq
  rw [Finset.Subset.antisymm hS'_sub_S hS_sub_S']

private lemma cfsLevelGeFour_top_and_pref (G : SimpleGraph V) (n : ℕ)
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V)
    (zP : CFSLevelVertex G (n + 3))
    (hzP_last : charSeqElem G (n + 3) (by omega) zP (n + 1) = P)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    (hzP_mem : zP ∈ Y) (hY_card : 2 ≤ Y.card)
    (I_mid : Finset (CFSLevelVertex G (n + 2)))
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z)
    (x : CFSLevelVertex G (n + 4))
    (hx_eq : x.1 = Y.image (cfsToStage G (n + 3) (n + 2) le_rfl) ∪
      (Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)).inf
        (cleanFactorSeries G (n + 2)).neighbors) :
    cfsLevelNeighbors G (n + 4) (n + 3) (by omega) x = Y ∧
      ∀ r < n + 1, charSeqElem G (n + 4) (by omega) x r =
        charSeqElem G (n + 3) (by omega) w0 r := by
  classical
  obtain ⟨hSsub, hSne, _, _, _⟩ :=
    cfsLevelGeFour_inf_props G n ih P zP hzP_last Y hzP_mem
      (fun z hz ↦ ((hY_iff z).mp hz).2.1) hY_card I_mid hI_sub
  have hVx_top : cfsLevelNeighbors G (n + 4) (n + 3) (by omega) x = Y := by
    ext z
    rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsToStage_succ_top G (n + 2) x,
      cfsToStage_succ_of_lt G (n + 1) (n + 2) (by omega) z, cfsStepInr_adj_cfsStepInl_iff,
      hx_eq, Finset.mem_union]
    constructor
    · rintro (hzS | hzI)
      · obtain ⟨z', hz'Y, hz'eq⟩ := Finset.mem_image.mp hzS
        exact (cfsToStage_injective G (n + 3) (n + 2) le_rfl hz'eq) ▸ hz'Y
      · exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp hzI w hwS
        exact (cleanFactorSeries G (n + 2)).part_ne_of_adj hadj
          (((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
            ((cfsToStage_part G (n + 3) (n + 2) le_rfl z).trans (by ext; simp)).symm)
    · exact fun hzY ↦ Or.inl (Finset.mem_image_of_mem _ hzY)
  refine ⟨hVx_top, fun r hr ↦ ?_⟩
  rcases r with _ | q
  · ext v
    rw [← cfsLevelZeroSet_eq_charSeqElem_zero G (by omega) x, cfsLevelZeroSet_eq_biInter_top,
      hVx_top]
    constructor
    · intro hall; have h1 := hall zP hzP_mem
      change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (n + 3) 0 (by omega) zP at h1
      change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (n + 3) 0 (by omega) w0
      rwa [cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hzP_mem (by omega) (Or.inl rfl)]
        at h1
    · intro hv z hzY
      change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G (n + 3) 0 (by omega) z
      rwa [cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hzY (by omega) (Or.inl rfl)]
  · have hVeq : cfsLevelNeighbors G (n + 4) (q + 2) (by omega) x =
        cfsLevelNeighbors G (n + 3) (q + 2) (by omega) w0 := by
      ext t
      rw [cfsLevelNeighbors_eq_biInter_top G (m := n + 2) (j := q + 2) (by omega) x t, hVx_top]
      constructor
      · intro hall; have ht := hall zP hzP_mem
        rwa [cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hzP_mem (by omega)
          (Or.inr (by omega))] at ht
      · intro ht z hzY
        rwa [cfsLevelGeFour_prefix_eq G n ih w0 O_low P Y hY_iff hzY (by omega) (Or.inr (by omega))]
    exact charSeqElem_succ_eq_of_cfsLevelNeighbors_eq G (by omega) (by omega) (by omega)
      (by omega) hVeq

/-- Auxiliary construction of a level-`(n + 4)` vertex `x : CFSLevelVertex G (n + 4)` with
prefix matching `w0 : CFSLevelVertex G (n + 3)`, `O_{n+2}(x) = O_low`, and `O_{n+3}(x) = P`. -/
theorem exists_cfsLevel_ge_four_eq_aux (G : SimpleGraph V) (n : ℕ)
    (ih2 : CharSeqInvariant G (n + 2) (by omega))
    (ih : CharSeqInvariant G (n + 3) (by omega))
    (w0 : CFSLevelVertex G (n + 3)) (O_low P : Finset V)
    (hO_low_cl : O_low ∈ (cliqueClosureFamily G))
    (hP : P ∈ (nontrivialCliqueIntersections G))
    (hO_low_P : O_low ⊆ P)
    (hw0_P : charSeqElem G (n + 3) (by omega) w0 (n + 1) ⊆ P)
    (Y : Finset (CFSLevelVertex G (n + 3)))
    (hY_iff : ∀ z : CFSLevelVertex G (n + 3), z ∈ Y ↔
      O_low ⊆ charSeqElem G (n + 3) (by omega) z (n + 1) ∧
      charSeqElem G (n + 3) (by omega) z (n + 1) ⊆ P ∧
      ∀ r < n + 1, charSeqElem G (n + 3) (by omega) z r =
        charSeqElem G (n + 3) (by omega) w0 r)
    (hY_card : 2 ≤ Y.card)
    (hY_inter : ∀ v : V,
      (∀ z ∈ Y, v ∈ charSeqElem G (n + 3) (by omega) z (n + 1)) → v ∈ O_low)
    (I_mid : Finset (CFSLevelVertex G (n + 2)))
    (hI_card : 2 ≤ I_mid.card)
    (hI_sub : ∀ z ∈ Y, I_mid ⊆ cfsLevelNeighbors G (n + 3) (n + 2) (by omega) z)
    (hI_O : O_low ⊆ cliqueSetOfCliques (G.maximalCliquesFinset.filter fun C ↦
      ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (n + 2) (by omega) t)) :
    ∃ x : CFSLevelVertex G (n + 4),
      cfsLevelNeighbors G (n + 4) (n + 3) (by omega) x = Y ∧
      charSeqElem G (n + 4) (by omega) x (n + 2) = P ∧
      charSeqElem G (n + 4) (by omega) x (n + 1) = O_low ∧
      (∀ r < n + 1, charSeqElem G (n + 4) (by omega) x r =
        charSeqElem G (n + 3) (by omega) w0 r) := by
  classical
  obtain ⟨zP, hzP_last, hzP_pref⟩ := ih.extend_top w0 P hP hw0_P
  simp only [show n + 3 - 2 = n + 1 from by omega] at hzP_last hzP_pref
  have hzP_mem : zP ∈ Y := (hY_iff zP).mpr ⟨hzP_last ▸ hO_low_P, hzP_last ▸ Finset.Subset.rfl,
    hzP_pref⟩
  have hP_cl := (cliqueIntersections_subset_cliqueClosureFamily G)
    ((mem_nontrivialCliqueIntersections_iff G).mp hP).1
  let S := Y.image (cfsToStage G (n + 3) (n + 2) le_rfl)
  let X := S ∪ S.inf (cleanFactorSeries G (n + 2)).neighbors
  have hX_max := cfsLevelGeFour_maximal_cand G n ih w0 O_low P hP zP hzP_last Y hY_iff
    hzP_mem hY_card I_mid hI_card hI_sub hI_O
  let x : CFSLevelVertex G (n + 4) := ⟨X, hX_max⟩
  obtain ⟨hVx_top, hVx_pref⟩ := cfsLevelGeFour_top_and_pref G n ih w0 O_low P zP hzP_last
    Y hY_iff hzP_mem hY_card I_mid hI_sub x rfl
  have hVx_P : charSeqElem G (n + 4) (by omega) x (n + 2) = P := by
    rw [charSeqElem_last_eq]
    have hV1x : cfsLevelOneCliques G (n + 4) (by omega) x = (containingCliques G) P := by
      ext C; rw [mem_cfsLevelOneCliques_iff, mem_containingCliques_iff]; constructor
      · rintro ⟨hC, hmem⟩
        have hmem_zP := (@cfsLevelNeighbors_eq_biInter_top _ _ _ G (n + 2) 1 (by omega) x
          (⟨C, hC⟩ : CFSLevelVertex G 1)).mp hmem zP (hVx_top ▸ hzP_mem)
        have hC_in := (mem_cfsLevelOneCliques_iff G (by omega) zP).mpr ⟨hC, hmem_zP⟩
        have hcl := (ih.last_closed zP).2
        simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
        rw [← hcl, hzP_last, mem_containingCliques_iff] at hC_in
        exact hC_in
      · rintro ⟨hC, hPC⟩; refine ⟨hC, ?_⟩
        exact (@cfsLevelNeighbors_eq_biInter_top _ _ _ G (n + 2) 1 (by omega) x
          (⟨C, hC⟩ : CFSLevelVertex G 1)).mpr fun z hz ↦ by
            have hz_sub := ((hY_iff z).mp (hVx_top ▸ hz)).2.1
            have hC_in := (mem_containingCliques_iff G).mpr ⟨hC, hz_sub.trans hPC⟩
            have hcl := (ih.last_closed z).2
            simp only [show n + 3 - 2 = n + 1 from by omega] at hcl
            rw [hcl, mem_cfsLevelOneCliques_iff] at hC_in
            exact hC_in.2
    rw [hV1x]; exact (cliqueSetOfCliques_containingCliques G) hP_cl
  have hVx_Olow : charSeqElem G (n + 4) (by omega) x (n + 1) = O_low := by
    have hI_sub_Vx : I_mid ⊆ cfsLevelNeighbors G (n + 4) (n + 2) (by omega) x := fun t ht ↦ by
      rw [cfsLevelNeighbors_eq_biInter_top G (m := n + 2) (j := n + 2) (by omega) x t, hVx_top]
      exact fun z hzY ↦ hI_sub z hzY ht
    have hsub1 : (G.maximalCliquesFinset.filter fun C ↦
        ∀ t ∈ cfsLevelNeighbors G (n + 4) (n + 2) (by omega) x,
          C ∈ cfsLevelOneCliques G (n + 2) (by omega) t) ⊆
        (G.maximalCliquesFinset.filter fun C ↦
          ∀ t ∈ I_mid, C ∈ cfsLevelOneCliques G (n + 2) (by omega) t) := fun C hC ↦ by
      rw [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, fun t ht ↦ hC.2 t (hI_sub_Vx ht)⟩
    have hle : O_low ⊆ charSeqElem G (n + 4) (by omega) x (n + 1) := by
      rw [charSeqElem_succ_of_lt G (by omega) (by omega) x]
      exact hI_O.trans (cliqueSetOfCliques_anti hsub1)
    have hge : charSeqElem G (n + 4) (by omega) x (n + 1) ⊆ O_low := by
      have hK_sub : (containingCliques G) O_low ⊆
          G.maximalCliquesFinset.filter fun C ↦
            ∀ t ∈ cfsLevelNeighbors G (n + 4) (n + 2) (by omega) x,
              C ∈ cfsLevelOneCliques G (n + 2) (by omega) t := by
        intro C hC; rw [mem_containingCliques_iff] at hC; rw [Finset.mem_filter]
        refine ⟨hC.1, fun t ht ↦ ?_⟩
        rw [cfsLevelNeighbors_eq_biInter_top G (m := n + 2) (j := n + 2) (by omega) x t,
          hVx_top] at ht
        have ht_le_Olow : charSeqElem G (n + 2) (by omega) t n ⊆ O_low := fun v hv ↦
          hY_inter v fun z hzY ↦ by
            have hzt := (ih.level_char (j := n + 2) (by omega) (by omega) z t).mp (ht z hzY)
            simp only [show n + 2 - 2 = n from by omega, show n + 2 - 1 = n + 1 from by omega]
              at hzt
            exact hzt.2.1 hv
        have hC_in := (mem_containingCliques_iff G).mpr ⟨hC.1, ht_le_Olow.trans hC.2⟩
        have h_closed := (ih2.last_closed t).2
        simp only [show n + 2 - 2 = n from by omega] at h_closed
        rwa [h_closed] at hC_in
      rw [charSeqElem_succ_of_lt G (by omega) (by omega) x]
      exact (cliqueSetOfCliques_anti hK_sub).trans
        ((cliqueSetOfCliques_containingCliques G) hO_low_cl).subset
    exact Finset.Subset.antisymm hge hle
  exact ⟨x, hVx_top, hVx_P, hVx_Olow, hVx_pref⟩

end CharSeqBuild

end Papers.arxiv_2103_04447
