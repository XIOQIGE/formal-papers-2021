module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Upper Bound Band and `k = 4` Reduction for Grade-3 SQSR Graphs (`arXiv:2105.11787v1`)

Formalizes Lemma 1 (``: `sqsrGradeThree_eq_four_of_upper_band`) and the `N(x) ∩ N(y) = Z`
decomposition (`sqsrGradeThree_four_decomp`, `sqsrGradeThree_four_degZ_ge_one`, and the degree
identities in `H = V \ ({x, y, x₁, y₁} ∪ Z)`) for `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graphs with
`k ≥ 4` from Subsection 3.1 (``) of Sriwongsa and Kaemawichanurat (*Quasi-strongly regular
graphs of grade three with diameter two*, `SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_eq_four_of_upper_band`: `k ^ 2 - 4 ≤ n ≤ k ^ 2 + 1` with
  `k ≥ 4`
  implies `k = 4`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_four_decomp`: canonical `7`-vertex decomposition
  `{x, y, x₁, y₁, z₁, z₂, z₃}` for `k = 4` (`SQSR(n, 4, 0; 3, 2, 1)`).
- `Papers.arxiv_2105_11787.sqsrGradeThree_four_degZ_ge_one`: every vertex outside `{x, y, x₁, y₁}
  ∪ Z` is
  adjacent to at least one vertex in `Z`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_four_z_deg_H`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_four_x1_deg_H`,
  `Papers.arxiv_2105_11787.sqsrGradeThree_four_y1_deg_H`: every vertex of `Z ∪ {x₁, y₁}` has
  degree `2` into
  `H = V \ ({x, y, x₁, y₁} ∪ Z)`.

## Source correspondence

From `SQSR.tex` (Subsection 3.1, ``):
- Lemma 1 (``): `sqsrGradeThree_eq_four_of_upper_band`.
- Subsection 3.1 `k = 4` decomposition (`N(x) ∩ N(y) = Z`, `x₁ ~ y₁`, degrees into `H`):
  `sqsrGradeThree_four_decomp`, `sqsrGradeThree_four_z_deg_H`, `sqsrGradeThree_four_x1_deg_H`,
  `sqsrGradeThree_four_y1_deg_H`.
- Lemma 4 (``, general `n`): `sqsrGradeThree_four_degZ_ge_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section UpperBand

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k : ℕ}

private lemma upperBand_zero_S_contra [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk5 : 5 ≤ k) {u : V}
    {v : V} (hvG' : v ∈ G.nonNeighborFinset u)
    (hvU1 : (G.neighborFinset v ∩ G.neighborFinset u).card = 1)
    (hvS0 : (G.neighborFinset v ∩
      ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card)).card = 0)
    (hST_union : ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card) ∪
      ((G.nonNeighborFinset u).filter fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1) = G.nonNeighborFinset u) :
    False := by
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  set S := G'.filter fun x ↦ 2 ≤ (G.neighborFinset x ∩ U).card
  set T := G'.filter fun x ↦ (G.neighborFinset x ∩ U).card = 1
  obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hvU1
  have hu0_mem : u0 ∈ G.neighborFinset v ∩ U := hu0 ▸ Finset.mem_singleton_self u0
  have hu0U : u0 ∈ U := (Finset.mem_inter.mp hu0_mem).2
  have hsub_NT : G.neighborFinset v \ {u0} ⊆ T := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset] at hy
    have hy_ne_u : y ≠ u := fun h ↦ (mem_nonNeighborFinset.mp hvG').2 (h ▸ hy.1.symm)
    have hy_nadj_u : ¬ G.Adj u y := fun huy ↦ by
      have hyU : y ∈ G.neighborFinset v ∩ U := Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G v y).mpr hy.1, (mem_neighborFinset G u y).mpr huy⟩
      rw [hu0, Finset.mem_singleton] at hyU
      exact hy.2 hyU
    have hyG' : y ∈ G' := mem_nonNeighborFinset.mpr ⟨hy_ne_u, hy_nadj_u⟩
    rw [← hST_union, Finset.mem_union] at hyG'
    rcases hyG' with hyS | hyT
    · exfalso
      have hm : y ∈ G.neighborFinset v ∩ S :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v y).mpr hy.1, hyS⟩
      rw [Finset.card_eq_zero.mp hvS0] at hm
      exact Finset.notMem_empty y hm
    · exact hyT
  have hsum_lb : (k - 1) * (k - 3) ≤
      ∑ w ∈ U \ {u0}, (G.neighborFinset v ∩ G.neighborFinset w).card := by
    have hcard_U_sdiff : (U \ {u0}).card = k - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu0U),
        Finset.card_singleton, hG.isQSRWith.card_neighborFinset_eq u]
    rw [← hcard_U_sdiff, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
    have hv_ne_w : v ≠ w := fun h ↦
      (mem_nonNeighborFinset.mp hvG').2 ((mem_neighborFinset G u v).mp (h ▸ hw.1))
    have hv_nadj_w : ¬ G.Adj v w := fun hadj ↦ by
      have hmem : w ∈ G.neighborFinset v ∩ U :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hadj, hw.1⟩
      rw [hu0, Finset.mem_singleton] at hmem
      exact hw.2 hmem
    obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hv_ne_w hv_nadj_w
    rw [G.card_neighborFinset_inter_eq_card_commonNeighbors v w, hidx]
    exact le_sqsrGradeThreeTuple k idx
  have hsum_ub : ∑ w ∈ U \ {u0}, (G.neighborFinset v ∩ G.neighborFinset w).card ≤
      (G.neighborFinset v \ {u0}).card := by
    have hrewrite : ∀ w ∈ U \ {u0},
        (G.neighborFinset v ∩ G.neighborFinset w).card =
          ∑ y ∈ G.neighborFinset v \ {u0}, if G.Adj y w then 1 else 0 := by
      intro w hw
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hyv, hyw⟩
        refine ⟨⟨hyv, fun hy_eq ↦ ?_⟩, hyw.symm⟩
        subst hy_eq
        have hw' := Finset.mem_sdiff.mp hw
        exact sqsrGradeThree_indep_neighborFinset hG u hu0U hw'.1
          (fun heq ↦ hw'.2 (Finset.mem_singleton.mpr heq.symm)) hyw.symm
      · rintro ⟨⟨hyv, _⟩, hyw⟩
        exact ⟨hyv, hyw.symm⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    calc ∑ y ∈ G.neighborFinset v \ {u0}, ∑ w ∈ U \ {u0}, (if G.Adj y w then 1 else 0)
        ≤ ∑ _y ∈ G.neighborFinset v \ {u0}, 1 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyU1 : (G.neighborFinset y ∩ U).card = 1 := (Finset.mem_filter.mp (hsub_NT hy)).2
          have hle1 : (∑ w ∈ U \ {u0}, if G.Adj y w then 1 else 0) ≤
              (G.neighborFinset y ∩ U).card := by
            rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
            refine Finset.card_le_card fun z hz ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_sdiff] at hz
            exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G y z).mpr hz.2, hz.1.1⟩
          simpa [hyU1] using hle1
      _ = (G.neighborFinset v \ {u0}).card := by simp
  have hcard_vsdiff : (G.neighborFinset v \ {u0}).card ≤ k - 1 := by
    have hsub_u0 : {u0} ⊆ G.neighborFinset v :=
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hu0_mem).1
    rw [Finset.card_sdiff_of_subset hsub_u0, Finset.card_singleton,
      hG.isQSRWith.card_neighborFinset_eq v]
  have hfinal : (k - 1) * (k - 3) ≤ (k - 1) * 1 := by
    simpa using hsum_lb.trans (hsum_ub.trans hcard_vsdiff)
  have hle1 : k - 3 ≤ 1 := Nat.le_of_mul_le_mul_left hfinal (by omega)
  omega

private lemma upperBand_one_S_vertex_contra [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk5 : 5 ≤ k) {u v u0 s : V}
    (hvG' : v ∈ G.nonNeighborFinset u)
    (hu0 : G.neighborFinset v ∩ G.neighborFinset u = {u0})
    (hs : G.neighborFinset v ∩
      ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card) = {s})
    (hs_deg2 : (G.neighborFinset s ∩ G.neighborFinset u).card = 2)
    (hST_union : ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card) ∪
      ((G.nonNeighborFinset u).filter fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1) = G.nonNeighborFinset u) :
    False := by
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  set S := G'.filter fun x ↦ 2 ≤ (G.neighborFinset x ∩ U).card
  set T := G'.filter fun x ↦ (G.neighborFinset x ∩ U).card = 1
  have hu0_mem : u0 ∈ G.neighborFinset v ∩ U := hu0 ▸ Finset.mem_singleton_self u0
  have hs_mem : s ∈ G.neighborFinset v ∩ S := hs ▸ Finset.mem_singleton_self s
  have hu0U : u0 ∈ U := (Finset.mem_inter.mp hu0_mem).2
  have hsS : s ∈ S := (Finset.mem_inter.mp hs_mem).2
  have hs_nadj_u0 : ¬ G.Adj s u0 := fun hadj ↦
    sqsrGradeThree_nadj_of_commonNeighbor hG
      ((mem_neighborFinset G v u0).mp (Finset.mem_inter.mp hu0_mem).1) hadj
      ((mem_neighborFinset G v s).mp (Finset.mem_inter.mp hs_mem).1)
  set I := U \ insert u0 (G.neighborFinset s ∩ U)
  have hI_card : I.card = k - 3 := by
    have hsub : insert u0 (G.neighborFinset s ∩ U) ⊆ U := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hu0U
      · exact (Finset.mem_inter.mp hw').2
    have hu0_nmem : u0 ∉ G.neighborFinset s ∩ U := fun hmem ↦
      hs_nadj_u0 ((mem_neighborFinset G s u0).mp (Finset.mem_inter.mp hmem).1)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hu0_nmem,
      hs_deg2, hG.isQSRWith.card_neighborFinset_eq u]
  have hsum_lb : (k - 3) * (k - 3) ≤
      ∑ w ∈ I, (G.neighborFinset v ∩ G.neighborFinset w).card := by
    calc (k - 3) * (k - 3)
        = ∑ _w ∈ I, (k - 3) := by
          rw [Finset.sum_const, smul_eq_mul, hI_card]
      _ ≤ ∑ w ∈ I, (G.neighborFinset v ∩ G.neighborFinset w).card := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
          have hv_ne_w : v ≠ w := fun h ↦
            (mem_nonNeighborFinset.mp hvG').2 ((mem_neighborFinset G u v).mp (h ▸ hwU))
          have hv_nadj_w : ¬ G.Adj v w := fun hadj ↦ by
            have hmem : w ∈ G.neighborFinset v ∩ U :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hadj, hwU⟩
            rw [hu0, Finset.mem_singleton] at hmem
            subst hmem
            exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_self w _)
          obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hv_ne_w hv_nadj_w
          rw [G.card_neighborFinset_inter_eq_card_commonNeighbors v w, hidx]
          exact le_sqsrGradeThreeTuple k idx
  have hsub_NT : G.neighborFinset v \ {u0, s} ⊆ T := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hy
    push Not at hy
    have hy_ne_u : y ≠ u := fun h ↦ (mem_nonNeighborFinset.mp hvG').2 (h ▸ hy.1.symm)
    have hy_nadj_u : ¬ G.Adj u y := fun huy ↦ by
      have hyU : y ∈ G.neighborFinset v ∩ U := Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G v y).mpr hy.1, (mem_neighborFinset G u y).mpr huy⟩
      rw [hu0, Finset.mem_singleton] at hyU
      exact hy.2.1 hyU
    have hyG' : y ∈ G' := mem_nonNeighborFinset.mpr ⟨hy_ne_u, hy_nadj_u⟩
    rw [← hST_union, Finset.mem_union] at hyG'
    rcases hyG' with hyS | hyT
    · exfalso
      have hm : y ∈ G.neighborFinset v ∩ S :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v y).mpr hy.1, hyS⟩
      rw [hs, Finset.mem_singleton] at hm
      exact hy.2.2 hm
    · exact hyT
  have hsum_ub : ∑ w ∈ I, (G.neighborFinset v ∩ G.neighborFinset w).card ≤
      (G.neighborFinset v \ {u0, s}).card := by
    have hrewrite : ∀ w ∈ I,
        (G.neighborFinset v ∩ G.neighborFinset w).card =
          ∑ y ∈ G.neighborFinset v \ {u0, s}, if G.Adj y w then 1 else 0 := by
      intro w hw
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyv, hyw⟩
        refine ⟨⟨hyv, fun hy_or ↦ ?_⟩, hyw.symm⟩
        rcases hy_or with hy_u0 | hy_s
        · exact sqsrGradeThree_indep_neighborFinset hG u hu0U (Finset.mem_sdiff.mp hw).1
            (fun heq ↦ (Finset.mem_sdiff.mp hw).2 (heq ▸ Finset.mem_insert_self u0 _))
            (hy_u0 ▸ hyw).symm
        · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨(mem_neighborFinset G s w).mpr (hy_s ▸ hyw.symm),
              (Finset.mem_sdiff.mp hw).1⟩))
      · rintro ⟨⟨hyv, _⟩, hyw⟩
        exact ⟨hyv, hyw.symm⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    calc ∑ y ∈ G.neighborFinset v \ {u0, s}, ∑ w ∈ I, (if G.Adj y w then 1 else 0)
        ≤ ∑ _y ∈ G.neighborFinset v \ {u0, s}, 1 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyU1 : (G.neighborFinset y ∩ U).card = 1 := (Finset.mem_filter.mp (hsub_NT hy)).2
          have hle1 : (∑ w ∈ I, if G.Adj y w then 1 else 0) ≤
              (G.neighborFinset y ∩ U).card := by
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
            refine Finset.card_le_card fun z hz ↦ ?_
            rw [Finset.mem_filter] at hz
            exact Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G y z).mpr hz.2, (Finset.mem_sdiff.mp hz.1).1⟩
          simpa [hyU1] using hle1
      _ = (G.neighborFinset v \ {u0, s}).card := by simp
  have hu0_ne_s : u0 ≠ s := by
    rintro rfl
    exact (mem_nonNeighborFinset.mp (Finset.mem_filter.mp hsS).1).2
      ((mem_neighborFinset G u u0).mp hu0U)
  have hcard_vsdiff : (G.neighborFinset v \ {u0, s}).card = k - 2 := by
    have hsub : ({u0, s} : Finset V) ⊆ G.neighborFinset v := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (Finset.mem_inter.mp hu0_mem).1
      · rw [Finset.mem_singleton] at hw'; subst hw'; exact (Finset.mem_inter.mp hs_mem).1
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hu0_ne_s,
      hG.isQSRWith.card_neighborFinset_eq v]
  have hfinal : (k - 3) * (k - 3) ≤ k - 2 := hsum_lb.trans (hsum_ub.trans hcard_vsdiff.le)
  have hgt : k - 2 < (k - 3) * (k - 3) := by
    have hge2 : 2 ≤ k - 3 := by omega
    calc k - 2 = (k - 3) + 1 := by omega
      _ < 2 * (k - 3) := by omega
      _ ≤ (k - 3) * (k - 3) := Nat.mul_le_mul_right (k - 3) hge2
  omega

private lemma upperBand_eq_ST_contra [DecidableEq V]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk5 : 5 ≤ k) {u : V} {l : ℕ}
    (hl_le_k_sub_one : l ≤ k - 1)
    (hST_card : ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card).card +
      ((G.nonNeighborFinset u).filter fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1).card = (G.nonNeighborFinset u).card)
    (hl_def : l = k * (k - 1) - (G.nonNeighborFinset u).card)
    (hG'_le : (G.nonNeighborFinset u).card ≤ k * (k - 1))
    (hS_le_l : ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card).card ≤ l)
    (hsum_S : ∑ v ∈ (G.nonNeighborFinset u).filter (fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card),
        (G.neighborFinset v ∩ G.neighborFinset u).card =
      l + ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card).card)
    (hdeg_T_le : ∀ s ∈ (G.nonNeighborFinset u).filter (fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card),
      (G.neighborFinset s ∩ (G.nonNeighborFinset u).filter (fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1)).card ≤ k - 2)
    (hST_union : ((G.nonNeighborFinset u).filter fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card) ∪
      ((G.nonNeighborFinset u).filter fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1) = G.nonNeighborFinset u)
    (hex0 : ∀ v ∈ (G.nonNeighborFinset u).filter (fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1),
      (G.neighborFinset v ∩ (G.nonNeighborFinset u).filter (fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card)).card ≠ 0)
    (hEq_ST : ∑ s ∈ (G.nonNeighborFinset u).filter (fun x ↦
        2 ≤ (G.neighborFinset x ∩ G.neighborFinset u).card),
      (G.neighborFinset s ∩ (G.nonNeighborFinset u).filter (fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1)).card =
      ((G.nonNeighborFinset u).filter fun x ↦
        (G.neighborFinset x ∩ G.neighborFinset u).card = 1).card) :
    False := by
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  set S := G'.filter fun x ↦ 2 ≤ (G.neighborFinset x ∩ U).card
  set T := G'.filter fun x ↦ (G.neighborFinset x ∩ U).card = 1
  have hdouble_ST := sum_card_neighborFinset_inter_eq G S T
  have h1_ST : ∑ s ∈ S, (G.neighborFinset s ∩ T).card ≤ S.card * (k - 2) := by
    calc ∑ s ∈ S, (G.neighborFinset s ∩ T).card
        ≤ ∑ _s ∈ S, (k - 2) := Finset.sum_le_sum hdeg_T_le
      _ = S.card * (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
  have h2_lk : l * (k - 2) + 2 * l = l * k := by
    calc l * (k - 2) + 2 * l = l * (k - 2) + l * 2 := by rw [Nat.mul_comm 2 l]
      _ = l * ((k - 2) + 2) := by rw [← Nat.mul_add]
      _ = l * k := by rw [Nat.sub_add_cancel (by omega)]
  have h2_le_kk : l * k ≤ k * (k - 1) :=
    (Nat.mul_le_mul_right k hl_le_k_sub_one).trans (Nat.mul_comm _ _).le
  have hT_eq_S : T.card + l + S.card = k * (k - 1) := by omega
  have hchain_T : T.card ≤ l * (k - 2) :=
    (hEq_ST ▸ h1_ST).trans (Nat.mul_le_mul_right _ hS_le_l)
  have hS_eq_l : S.card = l := le_antisymm hS_le_l (by omega)
  have hl_eq : l = k - 1 := by
    have hT_eq2 : T.card = l * (k - 2) := by
      have h1' : T.card ≤ S.card * (k - 2) := hEq_ST ▸ h1_ST
      rw [hS_eq_l] at h1'; omega
    have hl_k : l * k = (k - 1) * k := by
      have hge : (k - 1) * k ≤ l * k := by
        have : k * (k - 1) = (k - 1) * k := Nat.mul_comm _ _
        omega
      exact le_antisymm (Nat.mul_le_mul_right k hl_le_k_sub_one) hge
    exact Nat.mul_right_cancel (by omega) hl_k
  have hdeg_S_eq_one : ∀ v ∈ T, (G.neighborFinset v ∩ S).card = 1 := by
    intro v hv
    have hsumT : ∑ w ∈ T, (G.neighborFinset w ∩ S).card = ∑ _w ∈ T, 1 := by
      rw [← hdouble_ST, hEq_ST]; simp
    by_contra hne1
    have hgt1 : 2 ≤ (G.neighborFinset v ∩ S).card := by
      have hpos := Nat.pos_of_ne_zero (hex0 v hv); omega
    have hlt : ∑ _w ∈ T, 1 < ∑ w ∈ T, (G.neighborFinset w ∩ S).card :=
      Finset.sum_lt_sum (fun w hw ↦ Nat.pos_of_ne_zero (hex0 w hw)) ⟨v, hv, hgt1⟩
    omega
  have hdeg_U_eq_two : ∀ s ∈ S, (G.neighborFinset s ∩ U).card = 2 := by
    intro s hs
    have hsumS : ∑ w ∈ S, (G.neighborFinset w ∩ U).card = ∑ _w ∈ S, 2 := by
      rw [hsum_S, hS_eq_l, Finset.sum_const, smul_eq_mul]; omega
    by_contra hne2
    have hgt2 : 3 ≤ (G.neighborFinset s ∩ U).card := by
      have := (Finset.mem_filter.mp hs).2; omega
    have hlt : ∑ _w ∈ S, 2 < ∑ w ∈ S, (G.neighborFinset w ∩ U).card :=
      Finset.sum_lt_sum (fun w hw ↦ (Finset.mem_filter.mp hw).2) ⟨s, hs, hgt2⟩
    omega
  have hT_pos : 0 < T.card := by
    have hT_eq : T.card = (k - 1) * (k - 2) := by
      have h1' : T.card ≤ S.card * (k - 2) := hEq_ST ▸ h1_ST
      rw [hS_eq_l, hl_eq] at h1'
      have h3 : (k - 1) * (k - 2) + 2 * (k - 1) = k * (k - 1) := by
        calc (k - 1) * (k - 2) + 2 * (k - 1)
            = (k - 1) * (k - 2) + (k - 1) * 2 := by rw [Nat.mul_comm 2 (k - 1)]
          _ = (k - 1) * ((k - 2) + 2) := by rw [← Nat.mul_add]
          _ = (k - 1) * k := by rw [Nat.sub_add_cancel (by omega)]
          _ = k * (k - 1) := Nat.mul_comm _ _
      omega
    rw [hT_eq]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨v, hvT⟩ := Finset.card_pos.mp hT_pos
  obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hvT).2
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hdeg_S_eq_one v hvT)
  have hsS : s ∈ S := (Finset.mem_inter.mp (hs ▸ Finset.mem_singleton_self s)).2
  exact upperBand_one_S_vertex_contra hG hk5 (Finset.mem_filter.mp hvT).1 hu0 hs
    (hdeg_U_eq_two s hsS) hST_union

/-- If `G` is an `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` and
`k ^ 2 - 4 ≤ n ≤ k ^ 2 + 1`, then `k = 4`. -/
theorem sqsrGradeThree_eq_four_of_upper_band
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k)
    (hlo : k ^ 2 - 4 ≤ n) (hhi : n ≤ k ^ 2 + 1) : k = 4 := by
  classical
  by_contra hk4
  have hk5 : 5 ≤ k := by omega
  obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  have hcardG' : G'.card = n - k - 1 := by
    rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq]
  set S := G'.filter fun v ↦ 2 ≤ (G.neighborFinset v ∩ U).card
  set T := G'.filter fun v ↦ (G.neighborFinset v ∩ U).card = 1
  have hge1 : ∀ v ∈ G', 1 ≤ (G.neighborFinset v ∩ U).card := by
    intro v hv
    obtain ⟨hne, hna⟩ := mem_nonNeighborFinset.mp hv
    obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hne.symm hna
    have hcpos : 1 ≤ sqsrGradeThreeTuple k i := by fin_cases i <;> simp <;> omega
    have hcard : (G.neighborFinset v ∩ U).card = Fintype.card (G.commonNeighbors u v) := by
      rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors u v, inter_comm]
    exact (hcard.trans hi) ▸ hcpos
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT; simp only [S, T, Finset.mem_filter] at hvS hvT; omega
  have hST_union : S ∪ T = G' := by
    ext v
    simp only [Finset.mem_union, S, T, Finset.mem_filter]
    refine ⟨by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1, fun hv ↦ ?_⟩
    have h1 := hge1 v hv
    by_cases h2 : 2 ≤ (G.neighborFinset v ∩ U).card
    · exact Or.inl ⟨hv, h2⟩
    · exact Or.inr ⟨hv, by omega⟩
  have hST_card : S.card + T.card = G'.card := by
    rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
  have hG'_le : G'.card ≤ k * (k - 1) := by
    let _ : Nonempty V := ⟨u⟩
    have hq := hG.isQSRWith.card_le_sq_add_one (fun i ↦ by fin_cases i <;> simp <;> omega)
    have hk_lt : k < n := hG.isQSRWith.k_lt_n
    have hmul : k + 1 + k * (k - 1) = k ^ 2 + 1 := by
      have : k * (k - 1) + k * 1 = k * ((k - 1) + 1) := by rw [← Nat.mul_add]
      rw [Nat.mul_one, Nat.sub_add_cancel (by omega), ← sq] at this; omega
    omega
  set l := k * (k - 1) - G'.card with hl_def
  have hl_le : l ≤ 5 := by
    have hmul : k ^ 2 - k = k * (k - 1) := by
      have h : k * (k - 1) + k * 1 = k * ((k - 1) + 1) := by rw [← Nat.mul_add]
      rw [Nat.mul_one, Nat.sub_add_cancel (by omega), ← sq] at h; omega
    have hk_lt : k < n := by let _ : Nonempty V := ⟨u⟩; exact hG.isQSRWith.k_lt_n
    omega
  have hl_le_k_sub_one : l ≤ k - 1 := by
    by_cases hl5 : l = 5
    · have hk6 : 6 ≤ k := by
        by_contra hklt
        have hk_eq : k = 5 := by omega
        subst hk_eq
        have hn21 : n = 21 := by
          have hk_lt : 5 < n := by let _ : Nonempty V := ⟨u⟩; exact hG.isQSRWith.k_lt_n
          omega
        have heven : Even (∑ v : V, G.degree v) := by
          rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
        have hsum : ∑ v : V, G.degree v = 5 * 21 := by
          calc ∑ v : V, G.degree v
              = ∑ _v : V, 5 := Finset.sum_congr rfl fun v _ ↦ hG.isQSRWith.degree_eq v
            _ = Fintype.card V * 5 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ = 5 * 21 := by rw [hG.isQSRWith.card_eq, hn21, mul_comm]
        rw [hsum] at heven
        exact (by decide : ¬ Even (5 * 21)) heven
      omega
    · omega
  have hsum_edges_U := sqsrGradeThree_sum_edges_neighbor_nonNeighbor hG u
  have hdouble := sum_card_neighborFinset_inter_eq G U G'
  have hsplit_sum : ∑ v ∈ G', (G.neighborFinset v ∩ U).card =
      (∑ v ∈ S, (G.neighborFinset v ∩ U).card) + T.card := by
    rw [← hST_union, Finset.sum_union hST_disj]
    congr 1
    calc ∑ v ∈ T, (G.neighborFinset v ∩ U).card
        = ∑ _v ∈ T, 1 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = T.card := by simp
  have hsum_S : ∑ v ∈ S, (G.neighborFinset v ∩ U).card = l + S.card := by
    have hA := hdouble.symm.trans hsum_edges_U; omega
  have hS_ge2 : 2 * S.card ≤ ∑ v ∈ S, (G.neighborFinset v ∩ U).card := by
    calc 2 * S.card = ∑ _v ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, (G.neighborFinset v ∩ U).card :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hS_le_l : S.card ≤ l := by omega
  have hdeg_T_le : ∀ s ∈ S, (G.neighborFinset s ∩ T).card ≤ k - 2 := by
    intro s hs
    have hdisj_UT : Disjoint U T := Finset.disjoint_left.mpr fun w hwU hwT ↦
      (mem_nonNeighborFinset.mp (Finset.mem_filter.mp hwT).1).2 ((mem_neighborFinset G u w).mp hwU)
    have hsub : G.neighborFinset s ∩ U ∪ G.neighborFinset s ∩ T ⊆ G.neighborFinset s := by
      intro w hw; rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_inter.mp h).1
    have hdisj_int : Disjoint (G.neighborFinset s ∩ U) (G.neighborFinset s ∩ T) :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦
        Finset.disjoint_left.mp hdisj_UT (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hcard_sum : (G.neighborFinset s ∩ U).card + (G.neighborFinset s ∩ T).card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj_int]
      exact (Finset.card_le_card hsub).trans (hG.isQSRWith.card_neighborFinset_eq s).le
    have hs2 := (Finset.mem_filter.mp hs).2
    omega
  have hsum_ST : ∑ s ∈ S, (G.neighborFinset s ∩ T).card ≤ T.card := by
    have h1 : ∑ s ∈ S, (G.neighborFinset s ∩ T).card ≤ S.card * (k - 2) := by
      calc ∑ s ∈ S, (G.neighborFinset s ∩ T).card
          ≤ ∑ _s ∈ S, (k - 2) := Finset.sum_le_sum hdeg_T_le
        _ = S.card * (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : S.card * (k - 2) ≤ l * (k - 2) := Nat.mul_le_mul_right (k - 2) hS_le_l
    have h3 : l * (k - 2) + 2 * l ≤ k * (k - 1) := by
      have : l * (k - 2) + 2 * l = l * k := by
        calc l * (k - 2) + 2 * l = l * (k - 2) + l * 2 := by rw [Nat.mul_comm 2 l]
          _ = l * ((k - 2) + 2) := by rw [← Nat.mul_add]
          _ = l * k := by rw [Nat.sub_add_cancel (by omega)]
      rw [this]
      exact (Nat.mul_le_mul_right k hl_le_k_sub_one).trans (Nat.mul_comm _ _).le
    omega
  have hdouble_ST := sum_card_neighborFinset_inter_eq G S T
  by_cases hex0 : ∃ v ∈ T, (G.neighborFinset v ∩ S).card = 0
  · obtain ⟨v, hvT, hvS0⟩ := hex0
    exact upperBand_zero_S_contra hG hk5 (Finset.mem_filter.mp hvT).1
      (Finset.mem_filter.mp hvT).2 hvS0 hST_union
  · push Not at hex0
    have hge_T : T.card ≤ ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
      calc T.card = ∑ _v ∈ T, 1 := by simp
        _ ≤ ∑ v ∈ T, (G.neighborFinset v ∩ S).card :=
          Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (hex0 v hv)
    have hEq_ST : ∑ s ∈ S, (G.neighborFinset s ∩ T).card = T.card :=
      le_antisymm hsum_ST (hdouble_ST.symm ▸ hge_T)
    exact upperBand_eq_ST_contra hG hk5 hl_le_k_sub_one hST_card hl_def hG'_le hS_le_l hsum_S
      hdeg_T_le hST_union hex0 hEq_ST

/-- Canonical `7`-vertex decomposition around non-adjacent vertices `x, y` sharing
`Z = {z₁, z₂, z₃}` in an `SQSR(n, 4, 0; 3, 2, 1)` graph: produces pairwise distinct vertices
`x, y, x₁, y₁, z₁, z₂, z₃` with `N(x) = {x₁, z₁, z₂, z₃}`, `N(y) = {y₁, z₁, z₂, z₃}`, and
`x₁ ~ y₁`. -/
theorem sqsrGradeThree_four_decomp [DecidableEq V]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4)) :
    ∃ x y x1 y1 z1 z2 z3 : V,
      x ≠ y ∧ x ≠ x1 ∧ x ≠ y1 ∧ x ≠ z1 ∧ x ≠ z2 ∧ x ≠ z3 ∧
      y ≠ x1 ∧ y ≠ y1 ∧ y ≠ z1 ∧ y ≠ z2 ∧ y ≠ z3 ∧
      x1 ≠ y1 ∧ x1 ≠ z1 ∧ x1 ≠ z2 ∧ x1 ≠ z3 ∧
      y1 ≠ z1 ∧ y1 ≠ z2 ∧ y1 ≠ z3 ∧
      z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 ∧
      ¬ G.Adj x y ∧ G.Adj x1 y1 ∧
      G.neighborFinset x = {x1, z1, z2, z3} ∧
      G.neighborFinset y = {y1, z1, z2, z3} := by
  obtain ⟨x, y, hxy_ne, hxy_na, hxy_cn⟩ := hG.isProperQSRWith.exists_not_adj 0
  have hZ_card : (G.neighborFinset x ∩ G.neighborFinset y).card = 3 := by
    rw [G.card_neighborFinset_inter_eq_card_commonNeighbors x y, hxy_cn]; rfl
  obtain ⟨z1, z2, z3, hz12, hz13, hz23, hZ_eq⟩ := Finset.card_eq_three.mp hZ_card
  have hZ_sub_x : ({z1, z2, z3} : Finset V) ⊆ G.neighborFinset x :=
    hZ_eq ▸ Finset.inter_subset_left
  have hZ_sub_y : ({z1, z2, z3} : Finset V) ⊆ G.neighborFinset y :=
    hZ_eq ▸ Finset.inter_subset_right
  have hx_sdiff_card : (G.neighborFinset x \ {z1, z2, z3}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hZ_sub_x, hG.isQSRWith.card_neighborFinset_eq x, ← hZ_eq,
      hZ_card]
  have hy_sdiff_card : (G.neighborFinset y \ {z1, z2, z3}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hZ_sub_y, hG.isQSRWith.card_neighborFinset_eq y, ← hZ_eq,
      hZ_card]
  obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp hx_sdiff_card
  obtain ⟨y1, hy1⟩ := Finset.card_eq_one.mp hy_sdiff_card
  have hx1_mem : x1 ∈ G.neighborFinset x \ {z1, z2, z3} := hx1 ▸ Finset.mem_singleton_self x1
  have hy1_mem : y1 ∈ G.neighborFinset y \ {z1, z2, z3} := hy1 ▸ Finset.mem_singleton_self y1
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hx1_mem hy1_mem
  push Not at hx1_mem hy1_mem
  have hx_eq : G.neighborFinset x = {x1, z1, z2, z3} := by
    ext w
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw_cases ↦ ?_⟩
    · by_cases hwin : w ∈ ({z1, z2, z3} : Finset V)
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using Or.inr hwin
      · exact Or.inl (Finset.mem_singleton.mp (hx1 ▸ Finset.mem_sdiff.mpr ⟨hw, hwin⟩))
    · rcases hw_cases with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G x w).mpr hx1_mem.1
      · exact hZ_sub_x (Finset.mem_insert_self _ _)
      · exact hZ_sub_x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact hZ_sub_x
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hy_eq : G.neighborFinset y = {y1, z1, z2, z3} := by
    ext w
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw_cases ↦ ?_⟩
    · by_cases hwin : w ∈ ({z1, z2, z3} : Finset V)
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using Or.inr hwin
      · exact Or.inl (Finset.mem_singleton.mp (hy1 ▸ Finset.mem_sdiff.mpr ⟨hw, hwin⟩))
    · rcases hw_cases with rfl | rfl | rfl | rfl
      · exact (mem_neighborFinset G y w).mpr hy1_mem.1
      · exact hZ_sub_y (Finset.mem_insert_self _ _)
      · exact hZ_sub_y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact hZ_sub_y
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hz1_x : G.Adj x z1 := (mem_neighborFinset G x z1).mp (hZ_sub_x (Finset.mem_insert_self _ _))
  have hz2_x : G.Adj x z2 := (mem_neighborFinset G x z2).mp
    (hZ_sub_x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hz3_x : G.Adj x z3 := (mem_neighborFinset G x z3).mp
    (hZ_sub_x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hz1_y : G.Adj y z1 := (mem_neighborFinset G y z1).mp (hZ_sub_y (Finset.mem_insert_self _ _))
  have hz2_y : G.Adj y z2 := (mem_neighborFinset G y z2).mp
    (hZ_sub_y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hz3_y : G.Adj y z3 := (mem_neighborFinset G y z3).mp
    (hZ_sub_y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hx1_ne_y1 : x1 ≠ y1 := by
    rintro rfl
    have hmem : x1 ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x x1).mpr hx1_mem.1, (mem_neighborFinset G y x1).mpr hy1_mem.1⟩
    rw [hZ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    exacts [hx1_mem.2.1 h, hx1_mem.2.2.1 h, hx1_mem.2.2.2 h]
  have hx1_ne_y : x1 ≠ y := fun h ↦ hxy_na (h ▸ hx1_mem.1)
  have hy1_ne_x : y1 ≠ x := fun h ↦ hxy_na (h ▸ hy1_mem.1.symm)
  have hx1_nadj_y : ¬ G.Adj x1 y := by
    intro hadj
    have hmem : x1 ∈ G.neighborFinset y := (mem_neighborFinset G y x1).mpr hadj.symm
    rw [hy_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    exacts [hx1_ne_y1 h, hx1_mem.2.1 h, hx1_mem.2.2.1 h, hx1_mem.2.2.2 h]
  have hx1_adj_y1 : G.Adj x1 y1 := by
    obtain ⟨w, hwx1, hwy⟩ := sqsrGradeThree_four_exists_commonNeighbor hG hx1_ne_y hx1_nadj_y
    have hw_y : w ∈ G.neighborFinset y := (mem_neighborFinset G y w).mpr hwy
    rw [hy_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hw_y
    have hind := sqsrGradeThree_indep_neighborFinset hG x
    have hx1_U : x1 ∈ G.neighborFinset x := (mem_neighborFinset G x x1).mpr hx1_mem.1
    rcases hw_y with hw_y1 | hw_z1 | hw_z2 | hw_z3
    · exact hw_y1 ▸ hwx1
    · exact (hind hx1_U (hZ_sub_x (Finset.mem_insert_self _ _)) hx1_mem.2.1 (hw_z1 ▸ hwx1)).elim
    · exact (hind hx1_U (hZ_sub_x (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        hx1_mem.2.2.1 (hw_z2 ▸ hwx1)).elim
    · exact (hind hx1_U
        (hZ_sub_x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))))
        hx1_mem.2.2.2 (hw_z3 ▸ hwx1)).elim
  exact ⟨x, y, x1, y1, z1, z2, z3, hxy_ne, hx1_mem.1.ne, hy1_ne_x.symm,
    hz1_x.ne, hz2_x.ne, hz3_x.ne, hx1_ne_y.symm, hy1_mem.1.ne,
    hz1_y.ne, hz2_y.ne, hz3_y.ne, hx1_ne_y1,
    hx1_mem.2.1, hx1_mem.2.2.1, hx1_mem.2.2.2,
    hy1_mem.2.1, hy1_mem.2.2.1, hy1_mem.2.2.2,
    hz12, hz13, hz23, hxy_na, hx1_adj_y1, hx_eq, hy_eq⟩

/-- In an `SQSR(n, 4, 0; 3, 2, 1)` graph decomposed around non-adjacent vertices `x, y` with
`Z = N(x) ∩ N(y) = {z₁, z₂, z₃}` and `N(x) = {x₁} ∪ Z`, `N(y) = {y₁} ∪ Z`, `x₁ ~ y₁`, every
remaining vertex `h ∉ {x, y, x₁, y₁, z₁, z₂, z₃}` is adjacent to at least one vertex in `Z`. -/
theorem sqsrGradeThree_four_degZ_ge_one [DecidableEq V]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hx1y1 : G.Adj x1 y1)
    {h : V} (hh : h ∉ ({x, y, x1, y1, z1, z2, z3} : Finset V)) :
    G.Adj h z1 ∨ G.Adj h z2 ∨ G.Adj h z3 := by
  have hh' : h ≠ x ∧ h ≠ y ∧ h ≠ x1 ∧ h ≠ y1 ∧ h ≠ z1 ∧ h ≠ z2 ∧ h ≠ z3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hh
  have hh_nadj_x : ¬ G.Adj h x := by
    intro hadj
    have hm : h ∈ G.neighborFinset x := (mem_neighborFinset G x h).mpr hadj.symm
    rw [hx_eq] at hm; simp [hh'.2.2] at hm
  have hh_nadj_y : ¬ G.Adj h y := by
    intro hadj
    have hm : h ∈ G.neighborFinset y := (mem_neighborFinset G y h).mpr hadj.symm
    rw [hy_eq] at hm; simp [hh'.2.2] at hm
  by_contra hnone
  push Not at hnone
  obtain ⟨wx, hwx1, hwx2⟩ := sqsrGradeThree_four_exists_commonNeighbor hG hh'.1 hh_nadj_x
  have hwx_in : wx ∈ G.neighborFinset x := (mem_neighborFinset G x wx).mpr hwx2
  rw [hx_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hwx_in
  have hhx1 : G.Adj h x1 := by
    rcases hwx_in with rfl | rfl | rfl | rfl
    exacts [hwx1, (hnone.1 hwx1).elim, (hnone.2.1 hwx1).elim, (hnone.2.2 hwx1).elim]
  obtain ⟨wy, hwy1, hwy2⟩ := sqsrGradeThree_four_exists_commonNeighbor hG hh'.2.1 hh_nadj_y
  have hwy_in : wy ∈ G.neighborFinset y := (mem_neighborFinset G y wy).mpr hwy2
  rw [hy_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hwy_in
  have hhy1 : G.Adj h y1 := by
    rcases hwy_in with rfl | rfl | rfl | rfl
    exacts [hwy1, (hnone.1 hwy1).elim, (hnone.2.1 hwy1).elim, (hnone.2.2 hwy1).elim]
  exact sqsrGradeThree_nadj_of_commonNeighbor hG hhx1.symm hhy1.symm hx1y1

/-- In an `SQSR(n, 4, 0; 3, 2, 1)` graph decomposed around `x, y` with `Z = {z₁, z₂, z₃}`, every
vertex `z ∈ Z` has exactly `2` neighbors in `H = V \ {x, y, x₁, y₁, z₁, z₂, z₃}`. -/
theorem sqsrGradeThree_four_z_deg_H [DecidableEq V]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hxy : x ≠ y)
    (hx1z1 : x1 ≠ z1) (hx1z2 : x1 ≠ z2) (hx1z3 : x1 ≠ z3)
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1z3 : y1 ≠ z3)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    {z : V} (hz : z ∈ ({z1, z2, z3} : Finset V)) :
    (G.neighborFinset z ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V))).card = 2 := by
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  have hz_x : z ∈ G.neighborFinset x := by
    rw [hx_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; exact Or.inr hz
  have hz_y : z ∈ G.neighborFinset y := by
    rw [hy_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; exact Or.inr hz
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset z := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (mem_neighborFinset G z w).mpr ((mem_neighborFinset G w z).mp hz_x).symm
    · rw [Finset.mem_singleton] at hw'; subst hw'
      exact (mem_neighborFinset G z w).mpr ((mem_neighborFinset G w z).mp hz_y).symm
  have hEq_H : G.neighborFinset z ∩ H = G.neighborFinset z \ {x, y} := by
    ext w
    simp only [Finset.mem_inter, H, R, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
    refine ⟨fun ⟨hzw, hwR⟩ ↦ ⟨hzw, fun hxy_w ↦ hwR ?_⟩, fun ⟨hzw, hne_xy⟩ ↦ ⟨hzw, fun hwR ↦ ?_⟩⟩
    · rcases hxy_w with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rcases hwR with h | h | h | h | h | h | h
      · exact hne_xy (Or.inl h)
      · exact hne_xy (Or.inr h)
      · rw [h] at hzw
        exact sqsrGradeThree_indep_neighborFinset hG x hz_x (by rw [hx_eq]; simp)
          (by rcases Finset.mem_insert.mp hz with h1 | hz'
              · rw [h1]; exact hx1z1.symm
              · rcases Finset.mem_insert.mp hz' with h2 | hz''
                · rw [h2]; exact hx1z2.symm
                · rw [Finset.mem_singleton] at hz''; rw [hz'']; exact hx1z3.symm) hzw
      · rw [h] at hzw
        exact sqsrGradeThree_indep_neighborFinset hG y hz_y (by rw [hy_eq]; simp)
          (by rcases Finset.mem_insert.mp hz with h1 | hz'
              · rw [h1]; exact hy1z1.symm
              · rcases Finset.mem_insert.mp hz' with h2 | hz''
                · rw [h2]; exact hy1z2.symm
                · rw [Finset.mem_singleton] at hz''; rw [hz'']; exact hy1z3.symm) hzw
      · rw [h] at hzw
        exact sqsrGradeThree_indep_neighborFinset hG x hz_x (by rw [hx_eq]; simp)
          (G.ne_of_adj hzw) hzw
      · rw [h] at hzw
        exact sqsrGradeThree_indep_neighborFinset hG x hz_x (by rw [hx_eq]; simp)
          (G.ne_of_adj hzw) hzw
      · rw [h] at hzw
        exact sqsrGradeThree_indep_neighborFinset hG x hz_x (by rw [hx_eq]; simp)
          (G.ne_of_adj hzw) hzw
  rw [hEq_H, Finset.card_sdiff_of_subset hsub_xy, Finset.card_pair hxy,
    hG.isQSRWith.card_neighborFinset_eq z]

/-- In an `SQSR(n, 4, 0; 3, 2, 1)` graph decomposed around `x, y` with `N(x) = {x₁, z₁, z₂, z₃}`
and `x₁ ~ y₁`, the vertex `x₁` has exactly `2` neighbors in `H = V \ {x, y, x₁, y₁, z₁, z₂, z₃}`. -/
theorem sqsrGradeThree_four_x1_deg_H [DecidableEq V]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hxy1 : x ≠ y1)
    (hx1y1 : x1 ≠ y1) (hx1z1 : x1 ≠ z1) (hx1z2 : x1 ≠ z2) (hx1z3 : x1 ≠ z3)
    (hx1_adj_y1 : G.Adj x1 y1)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3}) :
    (G.neighborFinset x1 ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V))).card = 2 := by
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  have hsub : ({x, y1} : Finset V) ⊆ G.neighborFinset x1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (mem_neighborFinset G x1 w).mpr
        ((mem_neighborFinset G w x1).mp (by rw [hx_eq]; simp)).symm
    · rw [Finset.mem_singleton] at hw'; subst hw'
      exact (mem_neighborFinset G x1 w).mpr hx1_adj_y1
  have hEq : G.neighborFinset x1 ∩ H = G.neighborFinset x1 \ {x, y1} := by
    ext w
    simp only [Finset.mem_inter, H, R, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
    refine ⟨fun ⟨hx1w, hwR⟩ ↦ ⟨hx1w, fun hxy_w ↦ hwR ?_⟩,
      fun ⟨hx1w, hne_xy⟩ ↦ ⟨hx1w, fun hwR ↦ ?_⟩⟩
    · rcases hxy_w with h | h
      exacts [Or.inl h, Or.inr (Or.inr (Or.inr (Or.inl h)))]
    · rcases hwR with h | h | h | h | h | h | h
      · exact hne_xy (Or.inl h)
      · rw [h] at hx1w
        have hm' : x1 ∈ G.neighborFinset y := (mem_neighborFinset G y x1).mpr hx1w.symm
        rw [hy_eq] at hm'; simp [hx1y1, hx1z1, hx1z2, hx1z3] at hm'
      · rw [h] at hx1w; exact G.ne_of_adj hx1w rfl
      · exact hne_xy (Or.inr h)
      · rw [h] at hx1w
        exact sqsrGradeThree_indep_neighborFinset hG x (by rw [hx_eq]; simp)
          (by rw [hx_eq]; simp) hx1z1 hx1w
      · rw [h] at hx1w
        exact sqsrGradeThree_indep_neighborFinset hG x (by rw [hx_eq]; simp)
          (by rw [hx_eq]; simp) hx1z2 hx1w
      · rw [h] at hx1w
        exact sqsrGradeThree_indep_neighborFinset hG x (by rw [hx_eq]; simp)
          (by rw [hx_eq]; simp) hx1z3 hx1w
  rw [hEq, Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy1,
    hG.isQSRWith.card_neighborFinset_eq x1]

/-- In an `SQSR(n, 4, 0; 3, 2, 1)` graph decomposed around `x, y` with `N(y) = {y₁, z₁, z₂, z₃}`
and `x₁ ~ y₁`, the vertex `y₁` has exactly `2` neighbors in `H = V \ {x, y, x₁, y₁, z₁, z₂, z₃}`. -/
theorem sqsrGradeThree_four_y1_deg_H [DecidableEq V]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hyx1 : y ≠ x1)
    (hx1y1 : x1 ≠ y1) (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1z3 : y1 ≠ z3)
    (hx1_adj_y1 : G.Adj x1 y1)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3}) :
    (G.neighborFinset y1 ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V))).card = 2 := by
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  have hsub : ({y, x1} : Finset V) ⊆ G.neighborFinset y1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (mem_neighborFinset G y1 w).mpr
        ((mem_neighborFinset G w y1).mp (by rw [hy_eq]; simp)).symm
    · rw [Finset.mem_singleton] at hw'; subst hw'
      exact (mem_neighborFinset G y1 w).mpr hx1_adj_y1.symm
  have hEq : G.neighborFinset y1 ∩ H = G.neighborFinset y1 \ {y, x1} := by
    ext w
    simp only [Finset.mem_inter, H, R, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
    refine ⟨fun ⟨hy1w, hwR⟩ ↦ ⟨hy1w, fun hxy_w ↦ hwR ?_⟩,
      fun ⟨hy1w, hne_xy⟩ ↦ ⟨hy1w, fun hwR ↦ ?_⟩⟩
    · rcases hxy_w with h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
    · rcases hwR with h | h | h | h | h | h | h
      · rw [h] at hy1w
        have hm' : y1 ∈ G.neighborFinset x := (mem_neighborFinset G x y1).mpr hy1w.symm
        rw [hx_eq] at hm'; simp [hx1y1.symm, hy1z1, hy1z2, hy1z3] at hm'
      · exact hne_xy (Or.inl h)
      · exact hne_xy (Or.inr h)
      · rw [h] at hy1w; exact G.ne_of_adj hy1w rfl
      · rw [h] at hy1w
        exact sqsrGradeThree_indep_neighborFinset hG y (by rw [hy_eq]; simp)
          (by rw [hy_eq]; simp) hy1z1 hy1w
      · rw [h] at hy1w
        exact sqsrGradeThree_indep_neighborFinset hG y (by rw [hy_eq]; simp)
          (by rw [hy_eq]; simp) hy1z2 hy1w
      · rw [h] at hy1w
        exact sqsrGradeThree_indep_neighborFinset hG y (by rw [hy_eq]; simp)
          (by rw [hy_eq]; simp) hy1z3 hy1w
  rw [hEq, Finset.card_sdiff_of_subset hsub, Finset.card_pair hyx1,
    hG.isQSRWith.card_neighborFinset_eq y1]

end UpperBand

end Papers.arxiv_2105_11787
