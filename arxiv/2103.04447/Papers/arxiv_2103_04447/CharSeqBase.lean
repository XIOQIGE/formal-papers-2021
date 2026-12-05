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

public import Papers.arxiv_2103_04447.CleanFactor

import Mathlib.Data.Finset.Card

/-!
# Base Cases for Characterising Sequences

This module proves the `k = 2` and `k = 3` base cases of the joint induction invariant
`CharSeqInvariant` (`\label{ThCharSeq}`) in Latapy, Phan, Crespelle, and Nguyen
(`arXiv:2103.04447v1`).

## Main declarations

- `cfsLevelTwo_v0_bijOn`, `charSeqInvariant_two`,
  `exists_cfsLevelThree_eq_aux`, `charSeqInvariant_three`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4, `arXiv:2103.04447v1`):
- `cfsLevelTwo_v0_bijOn`: explicit bijection $x \mapsto V_0(x)$ from $V_2$ onto $\mathcal{O}$.
- `charSeqInvariant_two`, `charSeqInvariant_three`: initialization (`k = 2, 3`) of the inductive
  characterisation of clean factor series (`\label{ThCharSeq}`).
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

section CharSeqBase

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical coercion of `cfsLevelNeighbors G k 0 _ x` to `Finset V`. -/
noncomputable def cfsLevelZeroSet (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (x : CFSLevelVertex G k) : Finset V :=
  cfsLevelNeighbors G k 0 (by omega) x

@[simp]
lemma mem_cfsLevelZeroSet_iff (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (x : CFSLevelVertex G k) (v : V) :
    v ∈ cfsLevelZeroSet G hk x ↔
      (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G k 0 (by omega) x :=
  Iff.rfl

lemma cfsLevelZeroSet_eq_charSeqElem_zero (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) :
    cfsLevelZeroSet G (by omega) x = charSeqElem G k hk x 0 :=
  rfl

lemma cfsLevelZeroSet_eq_biInter_top (G : SimpleGraph V) {m : ℕ}
    (x : CFSLevelVertex G (m + 2)) (v : V) :
    v ∈ cfsLevelZeroSet G (by omega) x ↔
      ∀ y ∈ cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x,
        v ∈ cfsLevelZeroSet G (by omega) y :=
  cfsLevelNeighbors_eq_biInter_top G (m := m) (j := 0) (by omega) x (v : CFSLevelVertex G 0)

/-- Helper: if `A ∈ Ō' ∪ {Finset.univ}` and `2 ≤ G.maximalCliquesFinset.card`, then
`cliqueSetOfCliques ((containingCliques G) A) = A`. -/
theorem cliqueSetOfCliques_containingCliques_of_mem_insert_univ (G : SimpleGraph V)
    (h2 : 2 ≤ G.maximalCliquesFinset.card) {A : Finset V}
    (hA : A ∈ (cliqueClosureFamily G) ∨ A = Finset.univ) :
    cliqueSetOfCliques ((containingCliques G) A) = A := by
  rcases hA with hA | rfl
  · exact (cliqueSetOfCliques_containingCliques G) hA
  · rw [containingCliques_univ_eq_empty_of_two_le_card G h2, cliqueSetOfCliques_empty]

/-- For `x : CFSLevelVertex G 2`, equality of `cfsLevelOneCliques` implies equality of `V_1(x)`. -/
lemma cfsLevelNeighbors_one_eq_of_cfsLevelOneCliques_eq (G : SimpleGraph V)
    {x y : CFSLevelVertex G 2}
    (h : cfsLevelOneCliques G 2 (by omega) x = cfsLevelOneCliques G 2 (by omega) y) :
    cfsLevelNeighbors G 2 1 (by omega) x = cfsLevelNeighbors G 2 1 (by omega) y := by
  ext c
  let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
  have hx : cSub.1 ∈ cfsLevelOneCliques G 2 (by omega) x ↔
      c ∈ cfsLevelNeighbors G 2 1 (by omega) x := by
    rw [mem_cfsLevelOneCliques_iff]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨cSub.2, hc⟩⟩
  have hy : cSub.1 ∈ cfsLevelOneCliques G 2 (by omega) y ↔
      c ∈ cfsLevelNeighbors G 2 1 (by omega) y := by
    rw [mem_cfsLevelOneCliques_iff]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨cSub.2, hc⟩⟩
  rw [← hx, ← hy, h]

/-- Generic bridge: inserting a lower vertex `y` that contains every level-`p` (`p < n + 1`)
neighbor of `x` preserves `S.inf (cleanFactorSeries G n).neighbors`. -/
lemma inf_neighbors_insert_eq_of_levelNeighbors_subset (G : SimpleGraph V) (n : ℕ)
    (x : CFSLevelVertex G (n + 2)) (y : CFSLevelVertex G (n + 1))
    {S : Finset (cleanFactorSeriesVertex G n)}
    (hSsub : S ⊆ (cleanFactorSeries G n).level (Fin.last (n + 1)))
    (hSne : S.Nonempty)
    (hS_eq : ∀ z : CFSLevelVertex G (n + 1),
      z ∈ cfsLevelNeighbors G (n + 2) (n + 1) (by omega) x →
        cfsToStage G (n + 1) n le_rfl z ∈ S)
    (hsub : ∀ (p : ℕ) (hp : p < n + 1),
      cfsLevelNeighbors G (n + 2) p (by omega) x ⊆ cfsLevelNeighbors G (n + 1) p hp y) :
    (insert (cfsToStage G (n + 1) n le_rfl y) S).inf (cleanFactorSeries G n).neighbors =
      S.inf (cleanFactorSeries G n).neighbors := by
  let u_y := cfsToStage G (n + 1) n le_rfl y
  let S' := insert u_y S
  have hS'ne : S'.Nonempty := ⟨u_y, Finset.mem_insert_self _ _⟩
  ext w
  rw [MultipartiteGraph.mem_inf_neighbors_iff hS'ne, MultipartiteGraph.mem_inf_neighbors_iff hSne]
  constructor
  · intro h a ha
    exact h a (Finset.mem_insert_of_mem ha)
  · intro h a ha
    rcases Finset.mem_insert.mp ha with rfl | haS
    · obtain ⟨a0, ha0S⟩ := hSne
      have hadj := h a0 ha0S
      have ha0_p := (MultipartiteGraph.mem_level_iff _).mp (hSsub ha0S)
      have hw_ne : (cleanFactorSeries G n).part w ≠ Fin.last (n + 1) := fun heq ↦
        (cleanFactorSeries G n).part_ne_of_adj hadj (ha0_p.trans heq.symm)
      have hw_lt : ((cleanFactorSeries G n).part w).val < n + 1 := by
        have hlt := ((cleanFactorSeries G n).part w).isLt
        have hne : ((cleanFactorSeries G n).part w).val ≠ n + 1 := by
          intro hv; apply hw_ne; ext; exact hv
        omega
      obtain ⟨z, hz_eq⟩ := existsUnique_cfsToStage_eq G n w
      let p : ℕ := ((cleanFactorSeries G n).part w).val
      have hz_in_Vx : z ∈ cfsLevelNeighbors G (n + 2) p (by omega) x := by
        rw [cfsLevelNeighbors_eq_biInter_top G (m := n) (j := p) hw_lt x]
        intro y' hy'
        rw [mem_cfsLevelNeighbors_succ_iff G hw_lt y' z, hz_eq]
        exact h _ (hS_eq y' hy')
      have hz_in_Vy : z ∈ cfsLevelNeighbors G (n + 1) p hw_lt y := hsub p hw_lt hz_in_Vx
      rw [mem_cfsLevelNeighbors_succ_iff G hw_lt y z, hz_eq] at hz_in_Vy
      exact hz_in_Vy
    · exact h a haS

/-- Base case `k = 2` of `CharSeqInvariant`. -/
theorem charSeqInvariant_two (G : SimpleGraph V) : CharSeqInvariant G 2 (by omega) where
  strictMono x i j hij := by omega
  first_mem_O' x :=
    (mem_nontrivialCliqueIntersections_iff G).mp
      (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x).1 |>.1
  first_mem_O_of_eq_two _ x :=
    (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x).1
  two_mem_O h3 := absurd h3 (by omega)
  mid_mem _ _ _ hr := absurd hr (by omega)
  last_closed x := by
    have h := cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x
    refine ⟨Or.inl ((cliqueIntersections_subset_cliqueClosureFamily G)
      ((mem_nontrivialCliqueIntersections_iff G).mp h.1).1), ?_⟩
    exact h.2.symm
  last_mem_O_of_eq_three h3 := absurd h3 (by omega)
  inj x y hxy := by
    have h0 : cfsLevelNeighbors G 2 0 (by omega) x = cfsLevelNeighbors G 2 0 (by omega) y :=
      congrFun hxy ⟨0, by omega⟩
    have hx := (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x).2
    have hy := (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G y).2
    have h1 : cfsLevelOneCliques G 2 (by omega) x = cfsLevelOneCliques G 2 (by omega) y := by
      rw [hx, hy, h0]
    exact cfsLevelVertex_ext_of_cfsLevelNeighbors_pred_eq G 0
      (cfsLevelNeighbors_one_eq_of_cfsLevelOneCliques_eq G h1)
  surj_O s hs _ := by
    obtain ⟨x, hx⟩ :=
      exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections G (hs ⟨0, by omega⟩)
    refine ⟨x, ?_⟩
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    exact hx
  extend_top _ P hP _ := by
    obtain ⟨x, hx⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections G hP
    exact ⟨x, hx, fun r hr ↦ absurd hr (by omega)⟩
  level_char hj2 hjk := absurd hj2 (by omega)

private lemma exists_cfsLevelThree_cand_max_aux (G : SimpleGraph V) (O₁ P : Finset V)
    (hP_cl : P ∈ (cliqueClosureFamily G))
    (Y2 : Finset (CFSLevelVertex G 2))
    (hY2_mem : ∀ z, z ∈ Y2 ↔ O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧
      charSeqElem G 2 (by omega) z 0 ⊆ P)
    (hSsub : Y2.image (cfsToStage G 2 1 le_rfl) ⊆
      (cleanFactorSeries G 1).level (Fin.last 2))
    (hSne : (Y2.image (cfsToStage G 2 1 le_rfl)).Nonempty)
    (hInf_level0 : ∀ v : CFSLevelVertex G 0,
      cfsToStage G 0 1 (by omega) v ∈
        (Y2.image (cfsToStage G 2 1 le_rfl)).inf (cleanFactorSeries G 1).neighbors ↔
        (v : V) ∈ O₁)
    (hInf_level1 : ∀ c : CFSLevelVertex G 1,
      cfsToStage G 1 1 (by omega) c ∈
        (Y2.image (cfsToStage G 2 1 le_rfl)).inf (cleanFactorSeries G 1).neighbors ↔
        (c : {C : Finset V // C ∈ G.maximalCliquesFinset}).1 ∈ (containingCliques G) P)
    {S' : Finset (cleanFactorSeriesVertex G 1)}
    (hS'sub : S' ⊆ (cleanFactorSeries G 1).level (Fin.last 2)) (hS'ne : S'.Nonempty)
    (hXY : Y2.image (cfsToStage G 2 1 le_rfl) ∪
        (Y2.image (cfsToStage G 2 1 le_rfl)).inf (cleanFactorSeries G 1).neighbors ⊆
      S' ∪ S'.inf (cleanFactorSeries G 1).neighbors) :
    S' = Y2.image (cfsToStage G 2 1 le_rfl) := by
  classical
  let S := Y2.image (cfsToStage G 2 1 le_rfl)
  have hS_sub_S' : S ⊆ S' := by
    intro u huS; rcases Finset.mem_union.mp (hXY (Finset.mem_union_left _ huS)) with h | h
    · exact h
    · exfalso; obtain ⟨w, hwS'⟩ := hS'ne
      have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS'⟩).mp h w hwS'
      exact (cleanFactorSeries G 1).part_ne_of_adj hadj
        (((MultipartiteGraph.mem_level_iff _).mp (hS'sub hwS')).trans
          ((MultipartiteGraph.mem_level_iff _).mp (hSsub huS)).symm)
  have hInf_eq : S'.inf (cleanFactorSeries G 1).neighbors =
      S.inf (cleanFactorSeries G 1).neighbors := by
    apply Finset.Subset.antisymm
    · intro u huI'; rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
      exact fun a haS ↦ (MultipartiteGraph.mem_inf_neighbors_iff hS'ne).mp huI' a (hS_sub_S' haS)
    · intro u huI; rcases Finset.mem_union.mp (hXY (Finset.mem_union_right _ huI)) with h | h
      · exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp huI w hwS
        exact (cleanFactorSeries G 1).part_ne_of_adj hadj
          (((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
            ((MultipartiteGraph.mem_level_iff _).mp (hS'sub h)).symm)
      · exact h
  have hS'_sub_S : S' ⊆ S := by
    intro u huS'; obtain ⟨z, rfl⟩ := (mem_level_cfsToStage_iff G 1 (by omega)).mp (hS'sub huS')
    apply Finset.mem_image_of_mem; rw [hY2_mem]; constructor
    · intro v hvO1
      have hvI := (hInf_level0 (v : CFSLevelVertex G 0)).mpr hvO1
      rw [← hInf_eq, MultipartiteGraph.mem_inf_neighbors_iff hS'ne] at hvI
      exact (mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) z
        (v : CFSLevelVertex G 0)).mpr (hvI _ huS')
    · have hK_sub : (containingCliques G) P ⊆
          (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) z) := by
        rw [← (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G z).2]; intro C hC
        rw [mem_containingCliques_iff] at hC
        have hcI := (hInf_level1 (⟨C, hC.1⟩ : CFSLevelVertex G 1)).mpr
          ((mem_containingCliques_iff G).mpr hC)
        rw [← hInf_eq, MultipartiteGraph.mem_inf_neighbors_iff hS'ne] at hcI
        exact (mem_cfsLevelOneCliques_iff G (by omega) z).mpr ⟨hC.1,
          (mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 1) (by omega) z
            (⟨C, hC.1⟩ : CFSLevelVertex G 1)).mpr (hcI _ huS')⟩
      exact ((containingCliques_subset_iff G) hP_cl).mp hK_sub
  exact Finset.Subset.antisymm hS'_sub_S hS_sub_S'

private lemma exists_cfsLevelThree_maximal_cand (G : SimpleGraph V) (O₁ P : Finset V)
    (hP : P ∈ (nontrivialCliqueIntersections G)) (hO1P : O₁ ⊆ P)
    (Y2 : Finset (CFSLevelVertex G 2))
    (hY2_mem : ∀ z, z ∈ Y2 ↔ O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧
      charSeqElem G 2 (by omega) z 0 ⊆ P)
    (hcard : 2 ≤ Y2.card)
    (hinter : ∀ v : V, (∀ z ∈ Y2, v ∈ charSeqElem G 2 (by omega) z 0) → v ∈ O₁) :
    let S : Finset (cleanFactorSeriesVertex G 1) := Y2.image (cfsToStage G 2 1 le_rfl)
    let X : Finset (cleanFactorSeriesVertex G 1) := S ∪ S.inf (cleanFactorSeries G 1).neighbors
    X ∈ MultipartiteGraph.maximalElements (cleanFactorSeries G 1).factorSet ∧
      S ⊆ (cleanFactorSeries G 1).level (Fin.last 2) ∧
      (∀ v : CFSLevelVertex G 0,
        cfsToStage G 0 1 (by omega) v ∈ S.inf (cleanFactorSeries G 1).neighbors ↔ (v : V) ∈ O₁) ∧
      (∀ c : CFSLevelVertex G 1,
        cfsToStage G 1 1 (by omega) c ∈ S.inf (cleanFactorSeries G 1).neighbors ↔
          (c : {C : Finset V // C ∈ G.maximalCliquesFinset}).1 ∈ (containingCliques G) P) := by
  classical
  intro S X
  obtain ⟨zP, hzP⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections G hP
  have hzP' : charSeqElem G 2 (by omega) zP 0 = P := hzP
  have hzP_mem : zP ∈ Y2 :=
    (hY2_mem zP).mpr ⟨hzP' ▸ hO1P, hzP' ▸ Finset.Subset.rfl⟩
  have hSsub : S ⊆ (cleanFactorSeries G 1).level (Fin.last 2) := by
    intro u hu; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu
    rw [MultipartiteGraph.mem_level_iff, cfsToStage_part]; rfl
  have hS2 : 2 ≤ S.card := by
    rw [Finset.card_image_of_injective _ (cfsToStage_injective G 2 1 le_rfl)]; exact hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hInf_level0 : ∀ v : CFSLevelVertex G 0,
      cfsToStage G 0 1 (by omega) v ∈ S.inf (cleanFactorSeries G 1).neighbors ↔ (v : V) ∈ O₁ := by
    intro v; rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]; constructor
    · intro hall; apply hinter (v : V); intro z hzY
      exact (mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) z v).mpr
        (hall _ (Finset.mem_image_of_mem _ hzY))
    · intro hv u huS; obtain ⟨z, hzY, rfl⟩ := Finset.mem_image.mp huS
      rw [← mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) z v]
      exact ((hY2_mem z).mp hzY).1 hv
  have hInf_level1 : ∀ c : CFSLevelVertex G 1,
      cfsToStage G 1 1 (by omega) c ∈ S.inf (cleanFactorSeries G 1).neighbors ↔
        (c : {C : Finset V // C ∈ G.maximalCliquesFinset}).1 ∈ (containingCliques G) P := by
    intro c; let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
    rw [MultipartiteGraph.mem_inf_neighbors_iff hSne, mem_containingCliques_iff]; constructor
    · intro hall; refine ⟨cSub.2, ?_⟩
      have hc_adj := (mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 1) (by omega) zP c).mpr
        (hall _ (Finset.mem_image_of_mem _ hzP_mem))
      have hc_mem := (mem_cfsLevelOneCliques_iff G (by omega) zP).mpr ⟨cSub.2, hc_adj⟩
      rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G zP).2, hzP,
        mem_containingCliques_iff] at hc_mem
      exact hc_mem.2
    · rintro ⟨_, hPc⟩ u huS; obtain ⟨z, hzY, rfl⟩ := Finset.mem_image.mp huS
      rw [← mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 1) (by omega) z c]
      have hz_sub : cfsLevelNeighbors G 2 0 (by omega) z ⊆ P := ((hY2_mem z).mp hzY).2
      have hc_mem : cSub.1 ∈ (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) z) :=
        (mem_containingCliques_iff G).mpr ⟨cSub.2, hz_sub.trans hPc⟩
      rw [← (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G z).2,
        mem_cfsLevelOneCliques_iff] at hc_mem
      exact hc_mem.2
  have hP' := (mem_nontrivialCliqueIntersections_iff G).mp hP |>.1
  have hP_cl := (cliqueIntersections_subset_cliqueClosureFamily G) hP'
  have hKP2 := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hP'
  have hX_sdiff : X \ (cleanFactorSeries G 1).level (Fin.last 2) =
      S.inf (cleanFactorSeries G 1).neighbors := by
    ext u; simp only [X, Finset.mem_sdiff, Finset.mem_union]; constructor
    · rintro ⟨h | h, hnot⟩
      · exact absurd (hSsub h) hnot
      · exact h
    · intro h; obtain ⟨w, hwS⟩ := hSne
      have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp h w hwS
      refine ⟨Or.inr h, fun huL ↦ (cleanFactorSeries G 1).part_ne_of_adj hadj ?_⟩
      exact ((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
        ((MultipartiteGraph.mem_level_iff _).mp huL).symm
  have hX_l1 : ((X \ (cleanFactorSeries G 1).level (Fin.last 2)) ∩
      (cleanFactorSeries G 1).level (⟨1, by omega⟩ : Fin 3)).card =
      ((containingCliques G) P).card := by
    have himg : ((containingCliques G) P).attach.image
        (fun C ↦ cfsToStage G 1 1 (by omega) (⟨C.1, (mem_containingCliques_iff G).mp C.2 |>.1⟩ :
          CFSLevelVertex G 1)) =
        (X \ (cleanFactorSeries G 1).level (Fin.last 2)) ∩
          (cleanFactorSeries G 1).level (⟨1, by omega⟩ : Fin 3) := by
      ext u; rw [hX_sdiff, Finset.mem_inter, Finset.mem_image]; constructor
      · rintro ⟨C, _, rfl⟩
        exact ⟨(hInf_level1 _).mpr C.2,
          (MultipartiteGraph.mem_level_iff _).mpr (cfsToStage_part ..)⟩
      · rintro ⟨huI, huL⟩
        obtain ⟨c, rfl⟩ := (mem_level_cfsToStage_iff G 1 (by omega)).mp huL
        let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
        exact ⟨⟨cSub.1, (hInf_level1 c).mp huI⟩, Finset.mem_attach _ _, rfl⟩
    rw [← himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg (fun x : CFSLevelVertex G 1 ↦
        (x : {C : Finset V // C ∈ G.maximalCliquesFinset}).1)
        (cfsToStage_injective G 1 1 (by omega) hab))
  have hX_mem : X ∈ (cleanFactorSeries G 1).factorSet := by
    rw [MultipartiteGraph.mem_factorSet_iff]; refine ⟨?_, ?_⟩
    · rw [MultipartiteGraph.mem_weakFactorSet_iff]; refine ⟨S, hSsub, hS2, ?_, rfl⟩
      have hsub : ((X \ (cleanFactorSeries G 1).level (Fin.last 2)) ∩
          (cleanFactorSeries G 1).level (⟨1, by omega⟩ : Fin 3)) ⊆
          S.inf (cleanFactorSeries G 1).neighbors := by
        rw [hX_sdiff]; exact Finset.inter_subset_left
      exact hKP2.trans (hX_l1 ▸ Finset.card_le_card hsub)
    · rw [hX_l1]; exact hKP2
  have hX_max : X ∈ MultipartiteGraph.maximalElements (cleanFactorSeries G 1).factorSet := by
    rw [MultipartiteGraph.mem_maximalElements_iff]; refine ⟨hX_mem, fun Y hYF hXY ↦ ?_⟩
    obtain ⟨S', hS'sub, hS'2, _, rfl⟩ := ((cleanFactorSeries G 1).mem_weakFactorSet_iff).mp
      (MultipartiteGraph.factorSet_subset_weakFactorSet _ hYF)
    have hEq := exists_cfsLevelThree_cand_max_aux G O₁ P hP_cl Y2 hY2_mem hSsub hSne
      hInf_level0 hInf_level1 hS'sub (Finset.card_pos.mp (by omega)) hXY
    rw [hEq]
  exact ⟨hX_max, hSsub, hInf_level0, hInf_level1⟩

/-- Auxiliary construction of a level-3 vertex `x : CFSLevelVertex G 3` with `O_1(x) = O₁` and
`O_2(x) = P`, given `P ∈ O` and `O₁ ⊆ P` such that `Y₂ = {z ∈ V₂ | O₁ ⊆ O_1(z) ⊆ P}` has
cardinality at least `2` and intersection `⋂_{z ∈ Y₂} O_1(z) = O₁`. -/
theorem exists_cfsLevelThree_eq_aux (G : SimpleGraph V) (O₁ P : Finset V)
    (hP : P ∈ (nontrivialCliqueIntersections G)) (hO1P : O₁ ⊆ P)
    (Y2 : Finset (CFSLevelVertex G 2))
    (hY2_mem : ∀ z, z ∈ Y2 ↔ O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧
      charSeqElem G 2 (by omega) z 0 ⊆ P)
    (hcard : 2 ≤ Y2.card)
    (hinter : ∀ v : V, (∀ z ∈ Y2, v ∈ charSeqElem G 2 (by omega) z 0) → v ∈ O₁) :
    ∃ x : CFSLevelVertex G 3,
      charSeqElem G 3 (by omega) x 0 = O₁ ∧ charSeqElem G 3 (by omega) x 1 = P := by
  classical
  obtain ⟨zP, hzP⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections G hP
  have hzP' : charSeqElem G 2 (by omega) zP 0 = P := hzP
  have hzP_mem : zP ∈ Y2 :=
    (hY2_mem zP).mpr ⟨hzP' ▸ hO1P, hzP' ▸ Finset.Subset.rfl⟩
  let S : Finset (cleanFactorSeriesVertex G 1) := Y2.image (cfsToStage G 2 1 le_rfl)
  let X : Finset (cleanFactorSeriesVertex G 1) := S ∪ S.inf (cleanFactorSeries G 1).neighbors
  obtain ⟨hX_max, hSsub, _, _⟩ :=
    exists_cfsLevelThree_maximal_cand G O₁ P hP hO1P Y2 hY2_mem hcard hinter
  have hS2 : 2 ≤ S.card := by
    rw [Finset.card_image_of_injective _ (cfsToStage_injective G 2 1 le_rfl)]; exact hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hP_cl : P ∈ (cliqueClosureFamily G) := (cliqueIntersections_subset_cliqueClosureFamily G)
    ((mem_nontrivialCliqueIntersections_iff G).mp hP).1
  let x : CFSLevelVertex G 3 := ⟨X, hX_max⟩
  have hVx2 : ∀ z : CFSLevelVertex G 2, z ∈ cfsLevelNeighbors G 3 2 (by omega) x ↔ z ∈ Y2 := by
    intro z
    rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsToStage_succ_top G 1 x,
      cfsToStage_succ_of_lt G 0 1 (by omega) z, cfsStepInr_adj_cfsStepInl_iff]
    change cfsToStage G 2 1 le_rfl z ∈ S ∪ S.inf (cleanFactorSeries G 1).neighbors ↔ z ∈ Y2
    rw [Finset.mem_union]
    constructor
    · rintro (hzS | hzI)
      · obtain ⟨z', hz'Y, hz'eq⟩ := Finset.mem_image.mp hzS
        exact (cfsToStage_injective G 2 1 le_rfl hz'eq) ▸ hz'Y
      · exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp hzI w hwS
        exact (cleanFactorSeries G 1).part_ne_of_adj hadj
          (((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
            ((cfsToStage_part G 2 1 le_rfl z).trans (by ext; simp)).symm)
    · exact fun hzY ↦ Or.inl (Finset.mem_image_of_mem _ hzY)
  refine ⟨x, ?_, ?_⟩
  · ext v
    rw [← cfsLevelZeroSet_eq_charSeqElem_zero G (by omega) x, cfsLevelZeroSet_eq_biInter_top]
    exact ⟨fun hall ↦ hinter v fun z hzY ↦ hall z ((hVx2 z).mpr hzY),
      fun hv z hz ↦ ((hY2_mem z).mp ((hVx2 z).mp hz)).1 hv⟩
  · rw [charSeqElem_succ_of_lt G (by omega) (by omega) x, charSeqElem_last_cliqueFamily]
    have hV1x : cfsLevelOneCliques G 3 (by omega) x = (containingCliques G) P := by
      ext C; rw [mem_cfsLevelOneCliques_iff, mem_containingCliques_iff]; constructor
      · rintro ⟨hC, hmem⟩
        have hmem_zP := (@cfsLevelNeighbors_eq_biInter_top _ _ _ G 1 1 (by omega) x
          (⟨C, hC⟩ : CFSLevelVertex G 1)).mp hmem zP ((hVx2 zP).mpr hzP_mem)
        have hC_in := (mem_cfsLevelOneCliques_iff G (by omega) zP).mpr ⟨hC, hmem_zP⟩
        rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G zP).2, hzP,
          mem_containingCliques_iff] at hC_in
        exact hC_in
      · rintro ⟨hC, hPC⟩; refine ⟨hC, ?_⟩
        exact (@cfsLevelNeighbors_eq_biInter_top _ _ _ G 1 1 (by omega) x
          (⟨C, hC⟩ : CFSLevelVertex G 1)).mpr fun z hz ↦ by
            have hz_sub := ((hY2_mem z).mp ((hVx2 z).mp hz)).2
            have hC_in : C ∈ (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) z) :=
              (mem_containingCliques_iff G).mpr ⟨hC, hz_sub.trans hPC⟩
            rw [← (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G z).2,
              mem_cfsLevelOneCliques_iff] at hC_in
            exact hC_in.2
    rw [hV1x]; exact (cliqueSetOfCliques_containingCliques G) hP_cl

private lemma cfsLevelThree_oneCliques_eq (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    cfsLevelOneCliques G 3 (by omega) x =
      (containingCliques G) ((cfsLevelNeighbors G 3 2 (by omega) x).biUnion
        fun y ↦ charSeqElem G 2 (by omega) y 0) := by
  ext C
  rw [mem_cfsLevelOneCliques_succ_iff, mem_containingCliques_iff, Finset.biUnion_subset]
  refine and_congr_right fun hC ↦ ?_
  constructor
  · intro hall y hy
    have hy1 : C ∈ cfsLevelOneCliques G 2 (by omega) y := hall y hy
    rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G y).2] at hy1
    exact ((mem_containingCliques_iff G).mp hy1).2
  · intro hall y hy
    change C ∈ cfsLevelOneCliques G 2 (by omega) y
    rw [(cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G y).2]
    exact (mem_containingCliques_iff G).mpr ⟨hC, hall y hy⟩

private lemma two_le_card_cfsLevelOneCliques_three (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    2 ≤ (cfsLevelOneCliques G 3 (by omega) x).card := by
  have h2 := two_le_card_cfsLevelNeighbors_pred_pred G 0 x
  let toSet : CFSLevelVertex G 1 → Finset V := fun c ↦
    (c : {C : Finset V // C ∈ G.maximalCliquesFinset}).1
  have htoSet_inj : Function.Injective toSet := fun a b hab ↦ Subtype.ext hab
  have himg : (cfsLevelNeighbors G 3 1 (by omega) x).image toSet =
      cfsLevelOneCliques G 3 (by omega) x := by
    ext C
    rw [Finset.mem_image, mem_cfsLevelOneCliques_iff]
    refine ⟨fun ⟨c, hc, hce⟩ ↦ ⟨hce ▸ (c : {D : Finset V // D ∈ G.maximalCliquesFinset}).2, ?_⟩,
      fun ⟨hC, hc⟩ ↦ ⟨(⟨C, hC⟩ : CFSLevelVertex G 1), hc, rfl⟩⟩
    have hceq : (⟨C, hce ▸ (c : {D : Finset V // D ∈ G.maximalCliquesFinset}).2⟩ :
        CFSLevelVertex G 1) = c := Subtype.ext hce.symm
    rw [hceq]
    exact hc
  rw [← himg, Finset.card_image_of_injective _ htoSet_inj]
  exact h2

private lemma cfsLevelThree_O2_props (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    charSeqElem G 3 (by omega) x 1 ∈ (cliqueIntersections G) ∧
      (containingCliques G) (charSeqElem G 3 (by omega) x 1) =
        cfsLevelOneCliques G 3 (by omega) x := by
  have hO2_O' : charSeqElem G 3 (by omega) x 1 ∈ (cliqueIntersections G) := by
    rw [charSeqElem_succ_of_lt G (by omega) (by omega) x, charSeqElem_last_cliqueFamily,
      mem_cliqueIntersections_iff]
    exact ⟨cfsLevelOneCliques G 3 (by omega) x,
      cfsLevelOneCliques_subset_maximalCliques G (by omega) x,
      two_le_card_cfsLevelOneCliques_three G x, rfl⟩
  have hK : (containingCliques G) (charSeqElem G 3 (by omega) x 1) =
      cfsLevelOneCliques G 3 (by omega) x := by
    rw [charSeqElem_succ_of_lt G (by omega) (by omega) x, charSeqElem_last_cliqueFamily,
      cfsLevelThree_oneCliques_eq G x, (containingCliques_cliqueSetOfCliques_containingCliques G)]
  exact ⟨hO2_O', hK⟩

private lemma cfsLevelThree_V2_char (G : SimpleGraph V) (x : CFSLevelVertex G 3)
    (y : CFSLevelVertex G 2) :
    y ∈ cfsLevelNeighbors G 3 2 (by omega) x ↔
      charSeqElem G 3 (by omega) x 0 ⊆ charSeqElem G 2 (by omega) y 0 ∧
      charSeqElem G 2 (by omega) y 0 ⊆ charSeqElem G 3 (by omega) x 1 := by
  obtain ⟨hO2_O', hK_O2⟩ := cfsLevelThree_O2_props G x
  constructor
  · intro hy; constructor
    · intro v hv
      rw [← cfsLevelZeroSet_eq_charSeqElem_zero G (by omega) x,
        cfsLevelZeroSet_eq_biInter_top] at hv
      exact hv y hy
    · intro v hv
      have hV1_sub : cfsLevelOneCliques G 3 (by omega) x ⊆
          cfsLevelOneCliques G 2 (by omega) y := fun C hC ↦
        ((mem_cfsLevelOneCliques_succ_iff G 0 x).mp hC).2 y hy
      rw [← hK_O2, (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G y).2] at hV1_sub
      exact ((containingCliques_subset_iff G)
        ((cliqueIntersections_subset_cliqueClosureFamily G) hO2_O')).mp hV1_sub hv
  · rintro ⟨h1, h2⟩; by_contra hy_not
    have hx_mem := MultipartiteGraph.maximalElements_subset _ x.2
    obtain ⟨S, hSsub, hS2, hI2, hx_eq⟩ := ((cleanFactorSeries G 1).mem_weakFactorSet_iff).mp
      (MultipartiteGraph.factorSet_subset_weakFactorSet _ hx_mem)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS_eq : ∀ z : CFSLevelVertex G 2, z ∈ cfsLevelNeighbors G 3 2 (by omega) x →
        cfsToStage G 2 1 le_rfl z ∈ S := by
      intro z hz
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsToStage_succ_top G 1 x,
        cfsToStage_succ_of_lt G 0 1 (by omega) z, cfsStepInr_adj_cfsStepInl_iff,
        hx_eq, Finset.mem_union] at hz
      rcases hz with hzS | hzI
      · exact hzS
      · exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp hzI w hwS
        exact (cleanFactorSeries G 1).part_ne_of_adj hadj
          (((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
            ((cfsToStage_part G 2 1 le_rfl z).trans (by ext; simp)).symm)
    have hsub_nbr : ∀ (p : ℕ) (hp : p < 2),
        cfsLevelNeighbors G 3 p (by omega) x ⊆ cfsLevelNeighbors G 2 p hp y := by
      intro p hp; rcases p with _ | _ | _
      · exact h1
      · intro c hc; let cSub : {C : Finset V // C ∈ G.maximalCliquesFinset} := c
        have hc1 := (mem_cfsLevelOneCliques_iff G (by omega) x).mpr ⟨cSub.2, hc⟩
        rw [← hK_O2] at hc1
        have hc2 : cSub.1 ∈ (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) y) :=
          (containingCliques_anti G) h2 hc1
        rw [← (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G y).2,
          mem_cfsLevelOneCliques_iff] at hc2
        exact hc2.2
      · exfalso; omega
    let u_y := cfsToStage G 2 1 le_rfl y
    have hu_y_not : u_y ∉ S := fun huS ↦ hy_not (by
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y, cfsToStage_succ_top G 1 x]
      change (cleanFactorSeries G 2).graph.Adj (cfsStepInr G 1 x) (cfsStepInl G 1 u_y)
      rw [cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]; exact Or.inl huS)
    let S' := insert u_y S
    have hS'_sub : S' ⊆ (cleanFactorSeries G 1).level (Fin.last 2) := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwS
      · rw [MultipartiteGraph.mem_level_iff, cfsToStage_part]; rfl
      · exact hSsub hwS
    have hInf_eq := inf_neighbors_insert_eq_of_levelNeighbors_subset G 1 x y hSsub hSne hS_eq
      hsub_nbr
    let Y := S' ∪ S'.inf (cleanFactorSeries G 1).neighbors
    have hX_sd : x.1 \ (cleanFactorSeries G 1).level (Fin.last 2) =
        S.inf (cleanFactorSeries G 1).neighbors := by
      ext w; simp only [hx_eq, Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨h | h, hnot⟩
        · exact absurd (hSsub h) hnot
        · exact h
      · intro h; obtain ⟨w0, hw0⟩ := hSne
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w0, hw0⟩).mp h w0 hw0
        refine ⟨Or.inr h, fun hwL ↦ (cleanFactorSeries G 1).part_ne_of_adj hadj ?_⟩
        exact ((MultipartiteGraph.mem_level_iff _).mp (hSsub hw0)).trans
          ((MultipartiteGraph.mem_level_iff _).mp hwL).symm
    have hY_sd : Y \ (cleanFactorSeries G 1).level (Fin.last 2) =
        S'.inf (cleanFactorSeries G 1).neighbors := by
      ext w; simp only [Y, Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨h | h, hnot⟩
        · exact absurd (hS'_sub h) hnot
        · exact h
      · intro h; obtain ⟨w0, hw0⟩ := (⟨u_y, Finset.mem_insert_self _ _⟩ : S'.Nonempty)
        have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w0, hw0⟩).mp h w0 hw0
        refine ⟨Or.inr h, fun hwL ↦ (cleanFactorSeries G 1).part_ne_of_adj hadj ?_⟩
        exact ((MultipartiteGraph.mem_level_iff _).mp (hS'_sub hw0)).trans
          ((MultipartiteGraph.mem_level_iff _).mp hwL).symm
    have hY_mem : Y ∈ (cleanFactorSeries G 1).factorSet := by
      rw [MultipartiteGraph.mem_factorSet_iff]; refine ⟨?_, ?_⟩
      · rw [MultipartiteGraph.mem_weakFactorSet_iff]; refine ⟨S', hS'_sub, ?_, ?_, rfl⟩
        · dsimp only [S']; rw [Finset.card_insert_of_notMem hu_y_not]; omega
        · rw [hInf_eq]; exact hI2
      · rw [hY_sd, hInf_eq, ← hX_sd]
        exact (((cleanFactorSeries G 1).mem_factorSet_iff).mp hx_mem).2
    have hX_sub_Y : x.1 ⊆ Y := fun w hw ↦ by
      rw [hx_eq, Finset.mem_union] at hw
      change w ∈ S' ∪ S'.inf (cleanFactorSeries G 1).neighbors
      rw [Finset.mem_union, hInf_eq]; exact hw.imp (fun h ↦ Finset.mem_insert_of_mem h) id
    have hEq := ((MultipartiteGraph.mem_maximalElements_iff).mp x.2).2 Y hY_mem hX_sub_Y
    apply hu_y_not
    have hmem_x : u_y ∈ x.1 := by
      rw [← hEq]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    rw [hx_eq, Finset.mem_union] at hmem_x
    rcases hmem_x with huS | huI
    · exact huS
    · exfalso; obtain ⟨a0, ha0⟩ := hSne
      have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨a0, ha0⟩).mp huI a0 ha0
      exact (cleanFactorSeries G 1).part_ne_of_adj hadj
        (((MultipartiteGraph.mem_level_iff _).mp (hSsub ha0)).trans
          ((cfsToStage_part G 2 1 le_rfl y).trans (by ext; simp)).symm)

private lemma cfsLevelThree_O2_mem_O (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    charSeqElem G 3 (by omega) x 1 ∈ (nontrivialCliqueIntersections G) := by
  rw [mem_nontrivialCliqueIntersections_iff]
  refine ⟨(cfsLevelThree_O2_props G x).1, ?_⟩
  have h2 := two_le_card_cfsLevelNeighbors_pred G 1 x
  have hpos : 0 < (cfsLevelNeighbors G 3 2 (by omega) x).card := Nat.lt_of_lt_of_le (by omega) h2
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hy2 := (mem_nontrivialCliqueIntersections_iff G).mp
    ((charSeqInvariant_two G).first_mem_O_of_eq_two rfl y) |>.2
  exact hy2.trans (Finset.card_le_card ((cfsLevelThree_V2_char G x y).mp hy).2)

private lemma cfsLevelThree_strictMono (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    StrictMono (charSeq G 3 (by omega) x) := by
  intro i j hij
  have hijv : i.val < j.val := hij
  have hi0 : i.val = 0 := by have := i.isLt; have := j.isLt; omega
  have hj1 : j.val = 1 := by have := i.isLt; have := j.isLt; omega
  have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
  have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
  rw [hi, hj]
  change charSeqElem G 3 (by omega) x 0 ⊂ charSeqElem G 3 (by omega) x 1
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · have h2 := two_le_card_cfsLevelNeighbors_pred G 1 x
    have hpos : 0 < (cfsLevelNeighbors G 3 2 (by omega) x).card := Nat.lt_of_lt_of_le (by omega) h2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have h := (cfsLevelThree_V2_char G x y).mp hy
    exact h.1.trans h.2
  · intro heq
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ :=
      Finset.one_lt_card.mp (two_le_card_cfsLevelNeighbors_pred G 1 x)
    have h1 := (cfsLevelThree_V2_char G x y₁).mp hy₁
    have h2 := (cfsLevelThree_V2_char G x y₂).mp hy₂
    apply hy12 ((charSeqInvariant_two G).inj ?_)
    funext r; have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega); subst hr0
    exact (Finset.Subset.antisymm (heq ▸ h1.2) h1.1).trans
      (Finset.Subset.antisymm (heq ▸ h2.2) h2.1).symm

private lemma cfsLevelThree_first_mem_O' (G : SimpleGraph V) (x : CFSLevelVertex G 3) :
    charSeqElem G 3 (by omega) x 0 ∈ (cliqueIntersections G) := by
  have h2 := two_le_card_cfsLevelNeighbors_pred G 1 x
  have hpos : 0 < (cfsLevelNeighbors G 3 2 (by omega) x).card := Nat.lt_of_lt_of_le (by omega) h2
  have hne : (cfsLevelNeighbors G 3 2 (by omega) x).Nonempty := Finset.card_pos.mp hpos
  have hV0_eq : charSeqElem G 3 (by omega) x 0 =
      (cfsLevelNeighbors G 3 2 (by omega) x).inf' hne
        fun y ↦ charSeqElem G 2 (by omega) y 0 := by
    ext v
    rw [← cfsLevelZeroSet_eq_charSeqElem_zero G (by omega) x, cfsLevelZeroSet_eq_biInter_top,
      Finset.mem_inf']
    rfl
  rw [hV0_eq]
  have hall_mem : ∀ y ∈ cfsLevelNeighbors G 3 2 (by omega) x,
      charSeqElem G 2 (by omega) y 0 ∈ (cliqueIntersections G) :=
    fun y _ ↦ (charSeqInvariant_two G).first_mem_O' y
  clear hV0_eq h2
  revert hne hall_mem
  induction (cfsLevelNeighbors G 3 2 (by omega) x) using Finset.induction_on with
  | empty => intro hne _; exact absurd hne Finset.not_nonempty_empty
  | @insert a T ha ih =>
    intro _ hall_mem
    by_cases hT : T.Nonempty
    · rw [Finset.inf'_insert hT]
      exact (inter_mem_cliqueIntersections G) (hall_mem a (Finset.mem_insert_self _ _))
        (ih hT fun y hy ↦ hall_mem y (Finset.mem_insert_of_mem hy))
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
      have hsing : ((insert a ∅ : Finset (CFSLevelVertex G 2)).inf' ‹_›
          fun y ↦ charSeqElem G 2 (by omega) y 0) = charSeqElem G 2 (by omega) a 0 :=
        Finset.inf'_singleton _
      rw [hsing]; exact hall_mem a (Finset.mem_insert_self _ _)

private lemma cfsLevelThree_surj_O (G : SimpleGraph V) (s : Fin 2 → Finset V)
    (hs : ∀ i, s i ∈ (nontrivialCliqueIntersections G)) (hmono : StrictMono s) :
    ∃ x : CFSLevelVertex G 3, charSeq G 3 (by omega) x = s := by
  classical
  let O₁ := s ⟨0, by omega⟩; let O₂ := s ⟨1, by omega⟩
  have h12 : O₁ ⊂ O₂ := hmono (by decide : (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩)
  let Y2 : Finset (CFSLevelVertex G 2) := Finset.univ.filter fun z ↦
    O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧ charSeqElem G 2 (by omega) z 0 ⊆ O₂
  have hY2_mem : ∀ z, z ∈ Y2 ↔ O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧
      charSeqElem G 2 (by omega) z 0 ⊆ O₂ := fun z ↦ by
    simp only [Y2, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨z1, hz1⟩ := (charSeqInvariant_two G).surj_O (fun _ ↦ O₁) (fun _ ↦ hs ⟨0, by omega⟩)
    (fun _ _ h ↦ by omega)
  obtain ⟨z2, hz2⟩ := (charSeqInvariant_two G).surj_O (fun _ ↦ O₂) (fun _ ↦ hs ⟨1, by omega⟩)
    (fun _ _ h ↦ by omega)
  have hz1_0 : charSeqElem G 2 (by omega) z1 0 = O₁ := congrFun hz1 ⟨0, by omega⟩
  have hz2_0 : charSeqElem G 2 (by omega) z2 0 = O₂ := congrFun hz2 ⟨0, by omega⟩
  have hz1_in : z1 ∈ Y2 := (hY2_mem z1).mpr ⟨hz1_0 ▸ Finset.Subset.rfl, hz1_0 ▸ h12.subset⟩
  have hz2_in : z2 ∈ Y2 := (hY2_mem z2).mpr ⟨hz2_0 ▸ h12.subset, hz2_0 ▸ Finset.Subset.rfl⟩
  have hcard : 2 ≤ Y2.card := Finset.one_lt_card.mpr
    ⟨z1, hz1_in, z2, hz2_in, fun h ↦ h12.ne (hz1_0.symm.trans (h ▸ hz2_0))⟩
  have hinter : ∀ v, (∀ z ∈ Y2, v ∈ charSeqElem G 2 (by omega) z 0) → v ∈ O₁ :=
    fun v hv ↦ hz1_0 ▸ hv z1 hz1_in
  obtain ⟨x, hx0, hx1⟩ := exists_cfsLevelThree_eq_aux G O₁ O₂ (hs ⟨1, by omega⟩) h12.subset
    Y2 hY2_mem hcard hinter
  refine ⟨x, ?_⟩
  funext i; fin_cases i <;> [exact hx0; exact hx1]

private lemma cfsLevelThree_extend_top (G : SimpleGraph V) (y : CFSLevelVertex G 3)
    (P : Finset V) (hP : P ∈ (nontrivialCliqueIntersections G))
    (hOP : charSeqElem G 3 (by omega) y 1 ⊆ P) :
    ∃ x : CFSLevelVertex G 3, charSeqElem G 3 (by omega) x 1 = P ∧
      ∀ r < 1, charSeqElem G 3 (by omega) x r = charSeqElem G 3 (by omega) y r := by
  classical
  by_cases hEq : P = charSeqElem G 3 (by omega) y 1
  · exact ⟨y, hEq.symm, fun _ _ ↦ rfl⟩
  · have hssub : charSeqElem G 3 (by omega) y 1 ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hOP, fun h ↦ hEq h.symm⟩
    let O₁ := charSeqElem G 3 (by omega) y 0
    have hO1_O2 : O₁ ⊆ charSeqElem G 3 (by omega) y 1 :=
      (cfsLevelThree_strictMono G y (by decide : (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩)).subset
    have hO1P : O₁ ⊆ P := hO1_O2.trans hOP
    let Y2 : Finset (CFSLevelVertex G 2) := Finset.univ.filter fun z ↦
      O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧ charSeqElem G 2 (by omega) z 0 ⊆ P
    have hY2_mem : ∀ z, z ∈ Y2 ↔ O₁ ⊆ charSeqElem G 2 (by omega) z 0 ∧
        charSeqElem G 2 (by omega) z 0 ⊆ P := fun z ↦ by
      simp only [Y2, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨z1, hz1⟩ := (charSeqInvariant_two G).surj_O (fun _ ↦ charSeqElem G 3 (by omega) y 1)
      (fun _ ↦ cfsLevelThree_O2_mem_O G y) (fun _ _ h ↦ by omega)
    obtain ⟨z2, hz2⟩ := (charSeqInvariant_two G).surj_O (fun _ ↦ P) (fun _ ↦ hP)
      (fun _ _ h ↦ by omega)
    have hz1_0 : charSeqElem G 2 (by omega) z1 0 = charSeqElem G 3 (by omega) y 1 :=
      congrFun hz1 ⟨0, by omega⟩
    have hz2_0 : charSeqElem G 2 (by omega) z2 0 = P := congrFun hz2 ⟨0, by omega⟩
    have hz1_in : z1 ∈ Y2 := (hY2_mem z1).mpr ⟨hz1_0 ▸ hO1_O2, hz1_0 ▸ hOP⟩
    have hz2_in : z2 ∈ Y2 := (hY2_mem z2).mpr ⟨hz2_0 ▸ hO1P, hz2_0 ▸ Finset.Subset.rfl⟩
    have hcard : 2 ≤ Y2.card := Finset.one_lt_card.mpr
      ⟨z1, hz1_in, z2, hz2_in, fun h ↦ hssub.ne (hz1_0.symm.trans (h ▸ hz2_0))⟩
    have hinter : ∀ v, (∀ z ∈ Y2, v ∈ charSeqElem G 2 (by omega) z 0) → v ∈ O₁ := by
      intro v hv
      change v ∈ cfsLevelZeroSet G (by omega) y
      rw [cfsLevelZeroSet_eq_biInter_top]
      intro z hz
      exact hv z ((hY2_mem z).mpr ⟨((cfsLevelThree_V2_char G y z).mp hz).1,
        ((cfsLevelThree_V2_char G y z).mp hz).2.trans hOP⟩)
    obtain ⟨x, hx0, hx1⟩ := exists_cfsLevelThree_eq_aux G O₁ P hP hO1P Y2 hY2_mem hcard hinter
    refine ⟨x, hx1, fun r hr ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    exact hx0

/-- Base case `k = 3` of `CharSeqInvariant`. -/
theorem charSeqInvariant_three (G : SimpleGraph V) : CharSeqInvariant G 3 (by omega) :=
  { strictMono := cfsLevelThree_strictMono G
    first_mem_O' := cfsLevelThree_first_mem_O' G
    first_mem_O_of_eq_two := fun h ↦ absurd h (by omega)
    two_mem_O := fun _ ↦ cfsLevelThree_O2_mem_O G
    mid_mem := fun _ _ _ hr ↦ absurd hr (by omega)
    last_closed := fun x ↦
      ⟨Or.inl ((cliqueIntersections_subset_cliqueClosureFamily G) (cfsLevelThree_O2_props G x).1),
        (cfsLevelThree_O2_props G x).2⟩
    last_mem_O_of_eq_three := fun _ ↦ cfsLevelThree_O2_mem_O G
    inj := fun x y hxy ↦ by
      have h0 : charSeqElem G 3 (by omega) x 0 = charSeqElem G 3 (by omega) y 0 :=
        congrFun hxy ⟨0, by omega⟩
      have h1 : charSeqElem G 3 (by omega) x 1 = charSeqElem G 3 (by omega) y 1 :=
        congrFun hxy ⟨1, by omega⟩
      have hV2 : cfsLevelNeighbors G 3 2 (by omega) x = cfsLevelNeighbors G 3 2 (by omega) y := by
        ext z; rw [cfsLevelThree_V2_char G x z, cfsLevelThree_V2_char G y z, h0, h1]
      exact cfsLevelVertex_ext_of_cfsLevelNeighbors_pred_eq G 1 hV2
    surj_O := cfsLevelThree_surj_O G
    extend_top := fun y P hP hOP ↦ cfsLevelThree_extend_top G y P hP hOP
    level_char := fun {j} hj2 hjk x z ↦ by
      have hj_eq : j = 2 := by omega
      subst hj_eq
      simpa [Nat.sub_self] using cfsLevelThree_V2_char G x z }

/-- Level-2 correspondence: `x ↦ V_0(x)` (`cfsLevelNeighbors G 2 0 _ x`) is a bijection from
`CFSLevelVertex G 2` onto `nontrivialCliqueIntersections G` (`\mathcal{O}`). -/
theorem cfsLevelTwo_v0_bijOn (G : SimpleGraph V) :
    Set.BijOn (fun x : CFSLevelVertex G 2 ↦ (cfsLevelNeighbors G 2 0 (by omega) x : Finset V))
      Set.univ (nontrivialCliqueIntersections G : Set (Finset V)) := by
  refine ⟨fun x _ ↦ (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x).1, ?_, ?_⟩
  · intro x _ y _ hxy
    apply (charSeqInvariant_two G).inj
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    exact hxy
  · intro O hO
    obtain ⟨x, hx⟩ := exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections G hO
    exact ⟨x, Set.mem_univ x, hx⟩

end CharSeqBase

end Papers.arxiv_2103_04447
