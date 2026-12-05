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
# Lower Bound (`2 * k + 3 ≤ n`) and `k = 4` Reduction (`arXiv:2105.11787v1`)

Formalizes the lower-bound lemmas from Subsection 3.2 (``) of Sriwongsa and
Kaemawichanurat (*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`): Lemmas 6 (``), 7 (``),
8 (``), 9 (``), and the lower bound `2 * k + 3 ≤ n` of the Main Theorem
(``).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_le_nonNeighborFinset`: `k ≤ (G.nonNeighborFinset
  u).card`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_add_one_le_nonNeighborFinset`: `k + 1 ≤
  (G.nonNeighborFinset u).card`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_add_two_le_nonNeighborFinset`: `k + 2 ≤
  (G.nonNeighborFinset u).card`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_two_mul_add_three_le_n`: lower bound `2 * k + 3 ≤ n`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_eq_four_of_eq_two_mul_add_three`: `n = 2 * k + 3`
  implies `k = 4`.

## Source correspondence

From `SQSR.tex` (Subsection 3.2, ``):
- Lemma 5 (``): `sqsrGradeThree_sum_edges_neighbor_nonNeighbor` (in `Defs.lean`).
- Lemma 6 (``): `sqsrGradeThree_le_nonNeighborFinset`.
- Lemma 7 (``): `sqsrGradeThree_add_one_le_nonNeighborFinset`.
- Lemma 8 (``): `sqsrGradeThree_add_two_le_nonNeighborFinset`.
- Lemma 9 (``): `sqsrGradeThree_eq_four_of_eq_two_mul_add_three`.
- Lower bound of Theorem 1 (``): `sqsrGradeThree_two_mul_add_three_le_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section LowerBound

variable {V : Type*} [Fintype V]

private lemma card_neighborFinset_inter_U_le [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    (G.neighborFinset v ∩ G.neighborFinset u).card ≤ k - 1 := by
  obtain ⟨hne, hna⟩ := mem_nonNeighborFinset.mp hv
  obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hne.symm hna
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors u v, inter_comm] at hi
  rw [hi]
  exact sqsrGradeThreeTuple_le k i

private lemma card_neighborFinset_inter_U_ge [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    k - 3 ≤ (G.neighborFinset v ∩ G.neighborFinset u).card := by
  obtain ⟨hne, hna⟩ := mem_nonNeighborFinset.mp hv
  obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hne.symm hna
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors u v, inter_comm] at hi
  rw [hi]
  exact le_sqsrGradeThreeTuple k i

private lemma deg_split_nonNeighbor [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    (G.neighborFinset v ∩ G.neighborFinset u).card +
      (G.neighborFinset v ∩ G.nonNeighborFinset u).card = k := by
  have hdisj : Disjoint (G.neighborFinset v ∩ G.neighborFinset u)
      (G.neighborFinset v ∩ G.nonNeighborFinset u) :=
    Finset.disjoint_left.mpr fun w hwU hwG' ↦
      (mem_nonNeighborFinset.mp (Finset.mem_inter.mp hwG').2).2
        ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hwU).2)
  have hunion : (G.neighborFinset v ∩ G.neighborFinset u) ∪
      (G.neighborFinset v ∩ G.nonNeighborFinset u) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, mem_nonNeighborFinset]
    refine ⟨by rintro (⟨hwv, _⟩ | ⟨hwv, _⟩) <;> exact hwv, fun hwv ↦ ?_⟩
    by_cases hwu : G.Adj u w
    · exact Or.inl ⟨hwv, hwu⟩
    · exact Or.inr ⟨hwv, fun h ↦ (mem_nonNeighborFinset.mp hv).2 (h ▸ hwv.symm), hwu⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hG.isQSRWith.card_neighborFinset_eq v]

private lemma card_neighborFinset_inter_G'_ge_one [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    1 ≤ (G.neighborFinset v ∩ G.nonNeighborFinset u).card := by
  have hsplit := deg_split_nonNeighbor hG u v hv
  have hle := card_neighborFinset_inter_U_le hG u v hv
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    obtain ⟨hne, hna⟩ := mem_nonNeighborFinset.mp hv
    obtain ⟨i, _⟩ := hG.isQSRWith.of_not_adj hne.symm hna
    exact hG.ne_adj i (by fin_cases i <;> simp)
  omega

private lemma card_neighborFinset_inter_G'_le_three [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 3 ≤ k) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    (G.neighborFinset v ∩ G.nonNeighborFinset u).card ≤ 3 := by
  have hsplit := deg_split_nonNeighbor hG u v hv
  have hge := card_neighborFinset_inter_U_ge hG u v hv
  omega

private lemma U_neighbor_indep [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) {u w : V} :
    ((G.neighborFinset w ∩ G.nonNeighborFinset u : Finset V) : Set V).Pairwise
      fun x y ↦ ¬ G.Adj x y := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_inter] at hx hy
  exact sqsrGradeThree_indep_neighborFinset hG w hx.1 hy.1 hxy

private lemma U_neighbor_injective [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 2 ≤ k) (u : V) :
    Function.Injective fun w : G.neighborFinset u ↦
      G.neighborFinset w.1 ∩ G.nonNeighborFinset u := by
  intro w₁ w₂ heq
  by_contra hne
  have heq' : G.neighborFinset w₁.1 ∩ G.nonNeighborFinset u =
      G.neighborFinset w₂.1 ∩ G.nonNeighborFinset u := heq
  have hne_v : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
  have hw₁_u : G.Adj u w₁.1 := (mem_neighborFinset G u w₁.1).mp w₁.2
  have hw₂_u : G.Adj u w₂.1 := (mem_neighborFinset G u w₂.1).mp w₂.2
  have hna := sqsrGradeThree_indep_neighborFinset hG u w₁.2 w₂.2 hne_v
  have hcard1 := sqsrGradeThree_card_neighbor_inter_nonNeighbor hG hw₁_u
  have hsub : insert u (G.neighborFinset w₁.1 ∩ G.nonNeighborFinset u) ⊆
      G.neighborFinset w₁.1 ∩ G.neighborFinset w₂.1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G w₁.1 z).mpr hw₁_u.symm,
         (mem_neighborFinset G w₂.1 z).mpr hw₂_u.symm⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz').1, (Finset.mem_inter.mp (heq' ▸ hz')).1⟩
  have hu_nmem : u ∉ G.neighborFinset w₁.1 ∩ G.nonNeighborFinset u := fun hm ↦
    (mem_nonNeighborFinset.mp (Finset.mem_inter.mp hm).2).1 rfl
  have hcn_ge : k ≤ Fintype.card (G.commonNeighbors w₁.1 w₂.1) := by
    rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors w₁.1 w₂.1]
    calc k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      _ = (G.neighborFinset w₁.1 ∩ G.nonNeighborFinset u).card + 1 := by rw [hcard1]
      _ = (insert u (G.neighborFinset w₁.1 ∩ G.nonNeighborFinset u)).card :=
          (Finset.card_insert_of_notMem hu_nmem).symm
      _ ≤ (G.neighborFinset w₁.1 ∩ G.neighborFinset w₂.1).card := Finset.card_le_card hsub
  obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hne_v hna
  rw [hi] at hcn_ge
  have hle := sqsrGradeThreeTuple_le k i
  omega

/-- For any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4`, the non-neighborhood
`V \ N[u]` of any vertex `u` satisfies `k ≤ (G.nonNeighborFinset u).card`. -/
theorem sqsrGradeThree_le_nonNeighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) (u : V) :
    k ≤ (G.nonNeighborFinset u).card := by
  have hle := sqsrGradeThree_two_mul_add_one_le_n hG (by omega)
  rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq]
  omega

/-- For any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4`, the non-neighborhood
`V \ N[u]` of any vertex `u` satisfies `k + 1 ≤ (G.nonNeighborFinset u).card`. -/
theorem sqsrGradeThree_add_one_le_nonNeighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) (u : V) :
    k + 1 ≤ (G.nonNeighborFinset u).card := by
  by_contra hlt
  have hge := sqsrGradeThree_le_nonNeighborFinset hG hk u
  have hcardG' : (G.nonNeighborFinset u).card = k := by omega
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  have hsum_edges : ∑ v ∈ G', (G.neighborFinset v ∩ U).card = k * (k - 1) :=
    (sum_card_neighborFinset_inter_eq G U G').symm.trans
      (sqsrGradeThree_sum_edges_neighbor_nonNeighbor hG u)
  have hdeg_U_eq : ∀ v ∈ G', (G.neighborFinset v ∩ U).card = k - 1 := by
    intro v hv
    by_contra hne
    have hlt1 := lt_of_le_of_ne (card_neighborFinset_inter_U_le hG u v hv) hne
    have hsum_lt := Finset.sum_lt_sum (fun w hw ↦ card_neighborFinset_inter_U_le hG u w hw)
      ⟨v, hv, hlt1⟩
    rw [Finset.sum_const, smul_eq_mul, hcardG', hsum_edges] at hsum_lt
    exact (lt_irrefl _) hsum_lt
  have hdeg_G'_eq : ∀ v ∈ G', (G.neighborFinset v ∩ G').card = 1 := fun v hv ↦ by
    have hsplit := deg_split_nonNeighbor hG u v hv
    have hU := hdeg_U_eq v hv
    dsimp only [U, G'] at hU ⊢
    omega
  obtain ⟨v₁, hv₁G'⟩ := Finset.card_pos.mp (by rw [hcardG']; omega : 0 < G'.card)
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp (hdeg_G'_eq v₁ hv₁G')
  have hv₂_mem : v₂ ∈ G.neighborFinset v₁ ∩ G' := hv₂_eq ▸ Finset.mem_singleton_self v₂
  have hv₁v₂ : G.Adj v₁ v₂ := (mem_neighborFinset G v₁ v₂).mp (Finset.mem_inter.mp hv₂_mem).1
  have hv₂G' : v₂ ∈ G' := (Finset.mem_inter.mp hv₂_mem).2
  have hc₁ : (U \ (G.neighborFinset v₁ ∩ U)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      hG.isQSRWith.card_neighborFinset_eq u, hdeg_U_eq v₁ hv₁G']; omega
  have hc₂ : (U \ (G.neighborFinset v₂ ∩ U)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      hG.isQSRWith.card_neighborFinset_eq u, hdeg_U_eq v₂ hv₂G']; omega
  have hunion_le2 : ((U \ (G.neighborFinset v₁ ∩ U)) ∪ (U \ (G.neighborFinset v₂ ∩ U))).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (by rw [hc₁, hc₂])
  have hU_card4 : 4 ≤ U.card := (hG.isQSRWith.card_neighborFinset_eq u) ▸ hk
  have hsdiff_pos :
      0 < (U \ ((U \ (G.neighborFinset v₁ ∩ U)) ∪ (U \ (G.neighborFinset v₂ ∩ U)))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_union] at hw; push Not at hw
  have hwv₁ : w ∈ G.neighborFinset v₁ ∩ U := by
    by_contra hnot; exact hw.2.1 (Finset.mem_sdiff.mpr ⟨hw.1, hnot⟩)
  have hwv₂ : w ∈ G.neighborFinset v₂ ∩ U := by
    by_contra hnot; exact hw.2.2 (Finset.mem_sdiff.mpr ⟨hw.1, hnot⟩)
  exact sqsrGradeThree_indep_neighborFinset hG w
    ((mem_neighborFinset G w v₁).mpr
      ((mem_neighborFinset G v₁ w).mp (Finset.mem_inter.mp hwv₁).1).symm)
    ((mem_neighborFinset G w v₂).mpr
      ((mem_neighborFinset G v₂ w).mp (Finset.mem_inter.mp hwv₂).1).symm)
    (G.ne_of_adj hv₁v₂) hv₁v₂

private lemma pairwise_intersecting_pairs_common {α : Type*} [DecidableEq α]
    {S : Finset (Finset α)} (hS_card : 4 ≤ S.card)
    (hS_size : ∀ A ∈ S, A.card = 2)
    (hS_inter : ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) :
    ∃ x : α, ∀ A ∈ S, x ∈ A := by
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨a, b, _hab, hA₀_eq⟩ := Finset.card_eq_two.mp (hS_size A₀ hA₀)
  by_cases ha_all : ∀ A ∈ S, a ∈ A
  · exact ⟨a, ha_all⟩
  · push Not at ha_all
    obtain ⟨A₁, hA₁, ha_nmem⟩ := ha_all
    obtain ⟨x₁, hx₁⟩ := hS_inter A₀ hA₀ A₁ hA₁
    rw [Finset.mem_inter, hA₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁
    have hbA₁ : b ∈ A₁ := (hx₁.1.resolve_left fun h ↦ ha_nmem (h ▸ hx₁.2)) ▸ hx₁.2
    have hA₁_sdiff : (A₁ \ {b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hbA₁),
        hS_size A₁ hA₁, Finset.card_singleton]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hA₁_sdiff
    have hc_mem : c ∈ A₁ \ {b} := hc_eq ▸ Finset.mem_singleton_self c
    have hcA₁ : c ∈ A₁ := (Finset.mem_sdiff.mp hc_mem).1
    have hcb : c ≠ b := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hc_mem).2
    have hca : c ≠ a := fun h ↦ ha_nmem (h ▸ hcA₁)
    have hA₁_eq : A₁ = {b, c} :=
      (Finset.eq_of_subset_of_card_le
        (fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hbA₁
          · rw [Finset.mem_singleton] at hw'; subst hw'; exact hcA₁)
        (by rw [hS_size A₁ hA₁, Finset.card_pair hcb.symm])).symm
    by_cases hb_all : ∀ A ∈ S, b ∈ A
    · exact ⟨b, hb_all⟩
    · push Not at hb_all
      obtain ⟨A₂, hA₂, hb_nmem⟩ := hb_all
      obtain ⟨x₀, hx₀⟩ := hS_inter A₀ hA₀ A₂ hA₂
      rw [Finset.mem_inter, hA₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx₀
      have haA₂ : a ∈ A₂ := (hx₀.1.resolve_right fun h ↦ hb_nmem (h ▸ hx₀.2)) ▸ hx₀.2
      obtain ⟨x₁', hx₁'⟩ := hS_inter A₁ hA₁ A₂ hA₂
      rw [Finset.mem_inter, hA₁_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁'
      have hcA₂ : c ∈ A₂ := (hx₁'.1.resolve_left fun h ↦ hb_nmem (h ▸ hx₁'.2)) ▸ hx₁'.2
      have hA₂_eq : A₂ = {a, c} :=
        (Finset.eq_of_subset_of_card_le
          (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact haA₂
            · rw [Finset.mem_singleton] at hw'; subst hw'; exact hcA₂)
          (by rw [hS_size A₂ hA₂, Finset.card_pair hca.symm])).symm
      have hS3_sub : ({A₀, A₁, A₂} : Finset (Finset α)) ⊆ S := fun A hA ↦ by
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · exact hA₀
        · rcases Finset.mem_insert.mp hA' with rfl | hA''
          · exact hA₁
          · rw [Finset.mem_singleton] at hA''; subst hA''; exact hA₂
      have h3_card : ({A₀, A₁, A₂} : Finset (Finset α)).card ≤ 3 := Finset.card_le_three
      obtain ⟨A₃, hA₃_diff⟩ := Finset.card_pos.mp
        (by rw [Finset.card_sdiff_of_subset hS3_sub]; omega : 0 < (S \ {A₀, A₁, A₂}).card)
      rcases Finset.mem_sdiff.mp hA₃_diff with ⟨hA₃, hA₃_nmem⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA₃_nmem
      obtain ⟨y₀, hy₀⟩ := hS_inter A₀ hA₀ A₃ hA₃
      obtain ⟨y₁, hy₁⟩ := hS_inter A₁ hA₁ A₃ hA₃
      obtain ⟨y₂, hy₂⟩ := hS_inter A₂ hA₂ A₃ hA₃
      rw [Finset.mem_inter, hA₀_eq, Finset.mem_insert, Finset.mem_singleton] at hy₀
      rw [Finset.mem_inter, hA₁_eq, Finset.mem_insert, Finset.mem_singleton] at hy₁
      rw [Finset.mem_inter, hA₂_eq, Finset.mem_insert, Finset.mem_singleton] at hy₂
      exfalso
      rcases hy₀.1 with hya | hyb
      · have hy₀A₃ : a ∈ A₃ := hya ▸ hy₀.2
        rcases hy₁.1 with hy₁b | hy₁c
        · exact hA₃_nmem.1 (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              rw [hA₀_eq, Finset.mem_insert, Finset.mem_singleton] at hw
              exact hw.elim (fun h ↦ h ▸ hy₀A₃) (fun h ↦ h ▸ hy₁b ▸ hy₁.2))
            (by rw [hS_size A₃ hA₃, hS_size A₀ hA₀])).symm
        · exact hA₃_nmem.2.2 (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              rw [hA₂_eq, Finset.mem_insert, Finset.mem_singleton] at hw
              exact hw.elim (fun h ↦ h ▸ hy₀A₃) (fun h ↦ h ▸ hy₁c ▸ hy₁.2))
            (by rw [hS_size A₃ hA₃, hS_size A₂ hA₂])).symm
      · have hy₀A₃ : b ∈ A₃ := hyb ▸ hy₀.2
        rcases hy₂.1 with hy₂a | hy₂c
        · exact hA₃_nmem.1 (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              rw [hA₀_eq, Finset.mem_insert, Finset.mem_singleton] at hw
              exact hw.elim (fun h ↦ h ▸ hy₂a ▸ hy₂.2) (fun h ↦ h ▸ hy₀A₃))
            (by rw [hS_size A₃ hA₃, hS_size A₀ hA₀])).symm
        · exact hA₃_nmem.2.1 (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              rw [hA₁_eq, Finset.mem_insert, Finset.mem_singleton] at hw
              exact hw.elim (fun h ↦ h ▸ hy₀A₃) (fun h ↦ h ▸ hy₂c ▸ hy₂.2))
            (by rw [hS_size A₃ hA₃, hS_size A₁ hA₁])).symm

private lemma star_pairs_surjective {α β : Type*} [DecidableEq β]
    {U : Finset α} {G' : Finset β} {R : α → Finset β} {v₀ : β}
    (hcard : (G' \ {v₀}).card = U.card)
    (hR_inj : Set.InjOn R U)
    (hR_sub : ∀ w ∈ U, R w ⊆ G')
    (hR_card : ∀ w ∈ U, (R w).card = 2)
    (hv₀ : ∀ w ∈ U, v₀ ∈ R w) :
    ∀ z ∈ G' \ {v₀}, ∃ w ∈ U, R w = {v₀, z} := by
  classical
  let S : Finset (Finset β) := U.image R
  have hS_size : ∀ A ∈ S, A.card = 2 := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨w, hwU, rfl⟩; exact hR_card w hwU
  have hv₀S : ∀ A ∈ S, v₀ ∈ A := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨w, hwU, rfl⟩; exact hv₀ w hwU
  let f : Finset β → β := fun A ↦
    if h : (A \ {v₀}).card = 1 then (Finset.card_eq_one.mp h).choose else v₀
  have hf_spec : ∀ A : Finset β, (h : (A \ {v₀}).card = 1) → f A ∈ A \ {v₀} := by
    intro A hAc
    let c := (Finset.card_eq_one.mp hAc).choose
    have hspec : A \ {v₀} = {c} := (Finset.card_eq_one.mp hAc).choose_spec
    have hc_mem : c ∈ A \ {v₀} := hspec.symm ▸ Finset.mem_singleton_self c
    have hf_eq : f A = c := by simp only [f, hAc, ↓reduceDIte, c]
    exact hf_eq.symm ▸ hc_mem
  have hf_pair : ∀ A ∈ S, A = {v₀, f A} := by
    intro A hA
    have hv₀A := hv₀S A hA
    have hAc : (A \ {v₀}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀A),
        hS_size A hA, Finset.card_singleton]
    have hfA_mem := hf_spec A hAc
    have hne : v₀ ≠ f A := by
      intro h
      rw [← h] at hfA_mem
      exact (Finset.mem_sdiff.mp hfA_mem).2 (Finset.mem_singleton_self v₀)
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₀A
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact (Finset.mem_sdiff.mp hfA_mem).1)
      (by rw [hS_size A hA, Finset.card_pair hne])).symm
  have hf_inj : Set.InjOn f S := fun A hA B hB hAB ↦ by
    rw [hf_pair A hA, hf_pair B hB, hAB]
  have himg_sub : S.image f ⊆ G' \ {v₀} := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨A, hA, rfl⟩
    have hAc : (A \ {v₀}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hv₀S A hA)),
        hS_size A hA, Finset.card_singleton]
    have hfA_mem := hf_spec A hAc
    rcases Finset.mem_image.mp hA with ⟨w, hwU, rfl⟩
    exact Finset.mem_sdiff.mpr
      ⟨hR_sub w hwU (Finset.mem_sdiff.mp hfA_mem).1, (Finset.mem_sdiff.mp hfA_mem).2⟩
  have hcard_eq : (S.image f).card = (G' \ {v₀}).card := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_image_of_injOn hR_inj, hcard]
  have himg_eq : S.image f = G' \ {v₀} := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
  intro z hz
  rcases Finset.mem_image.mp (himg_eq.symm ▸ hz) with ⟨A, hA, hfz⟩
  rcases Finset.mem_image.mp hA with ⟨w, hwU, rfl⟩
  exact ⟨w, hwU, hfz ▸ hf_pair (R w) hA⟩

/-- For any `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4`, the non-neighborhood
`V \ N[u]` of any vertex `u` satisfies `k + 2 ≤ (G.nonNeighborFinset u).card`. -/
theorem sqsrGradeThree_add_two_le_nonNeighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) (u : V) :
    k + 2 ≤ (G.nonNeighborFinset u).card := by
  by_contra hlt
  have hge := sqsrGradeThree_add_one_le_nonNeighborFinset hG hk u
  have hcardG' : (G.nonNeighborFinset u).card = k + 1 := by omega
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  let R : V → Finset V := fun w ↦ G' \ (G.neighborFinset w ∩ G')
  have hR_sub : ∀ w ∈ U, R w ⊆ G' := fun _ _ ↦ Finset.sdiff_subset
  have hR_card : ∀ w ∈ U, (R w).card = 2 := by
    intro w hw
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hcardG',
      sqsrGradeThree_card_neighbor_inter_nonNeighbor hG ((mem_neighborFinset G u w).mp hw)]
    omega
  have hR_inj : Set.InjOn R U := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hU_eq : G.neighborFinset w₁ ∩ G' = G.neighborFinset w₂ ∩ G' := by
      dsimp only [R] at heq
      rw [← Finset.sdiff_sdiff_eq_self (s := G') (t := G.neighborFinset w₁ ∩ G')
            Finset.inter_subset_right,
        ← Finset.sdiff_sdiff_eq_self (s := G') (t := G.neighborFinset w₂ ∩ G')
            Finset.inter_subset_right,
        heq]
    exact congrArg Subtype.val
      (U_neighbor_injective hG (by omega) u (a₁ := ⟨w₁, hw₁⟩) (a₂ := ⟨w₂, hw₂⟩) hU_eq)
  have hR_inter : ∀ w₁ ∈ U, ∀ w₂ ∈ U, (R w₁ ∩ R w₂).Nonempty := by
    intro w₁ hw₁ w₂ hw₂
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hu_card : (R w₁ ∪ R w₂).card = 4 := by
      have hcu := Finset.card_union_add_card_inter (R w₁) (R w₂)
      rw [hR_card w₁ hw₁, hR_card w₂ hw₂, hdisj, Finset.card_empty] at hcu; omega
    have hdiff_pos : 0 < (G' \ (R w₁ ∪ R w₂)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset (hR_sub w₁ hw₁) (hR_sub w₂ hw₂)),
        hcardG', hu_card]; omega
    obtain ⟨z, hz_diff⟩ := Finset.card_pos.mp hdiff_pos
    rcases Finset.mem_sdiff.mp hz_diff with ⟨hzG', hz_not_R⟩
    rw [Finset.mem_union] at hz_not_R; push Not at hz_not_R
    have hz1 : z ∈ G.neighborFinset w₁ ∩ G' := by
      by_contra hnot; exact hz_not_R.1 (Finset.mem_sdiff.mpr ⟨hzG', hnot⟩)
    have hz2 : z ∈ G.neighborFinset w₂ ∩ G' := by
      by_contra hnot; exact hz_not_R.2 (Finset.mem_sdiff.mpr ⟨hzG', hnot⟩)
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (card_neighborFinset_inter_G'_ge_one hG u z hzG')
    rcases Finset.mem_inter.mp hy_mem with ⟨hy_nbr, hyG'⟩
    have hzy : G.Adj z y := (mem_neighborFinset G z y).mp hy_nbr
    have hy1 : y ∉ G.neighborFinset w₁ ∩ G' := fun hy_in ↦
      U_neighbor_indep hG hz1 hy_in (G.ne_of_adj hzy) hzy
    have hy2 : y ∉ G.neighborFinset w₂ ∩ G' := fun hy_in ↦
      U_neighbor_indep hG hz2 hy_in (G.ne_of_adj hzy) hzy
    exact Finset.notMem_empty y (hdisj ▸ Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hyG', hy1⟩, Finset.mem_sdiff.mpr ⟨hyG', hy2⟩⟩)
  let S : Finset (Finset V) := U.image R
  have hS_card : 4 ≤ S.card := by
    rw [Finset.card_image_of_injOn hR_inj, hG.isQSRWith.card_neighborFinset_eq u]; exact hk
  obtain ⟨v₀, hv₀⟩ := pairwise_intersecting_pairs_common hS_card
    (fun A hA ↦ by rcases Finset.mem_image.mp hA with ⟨w, hwU, rfl⟩; exact hR_card w hwU)
    (fun A hA B hB ↦ by
      rcases Finset.mem_image.mp hA with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨w₂, hw₂, rfl⟩
      exact hR_inter w₁ hw₁ w₂ hw₂)
  have hv₀G' : v₀ ∈ G' := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (by rw [hG.isQSRWith.card_neighborFinset_eq u]; omega : 0 < U.card)
    exact hR_sub w₀ hw₀ (hv₀ (R w₀) (Finset.mem_image_of_mem R hw₀))
  have h_edge_v₀ := star_pairs_surjective
    (by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀G'),
          Finset.card_singleton, hcardG', hG.isQSRWith.card_neighborFinset_eq u]; omega)
    hR_inj hR_sub hR_card (fun w hwU ↦ hv₀ (R w) (Finset.mem_image_of_mem R hwU))
  have hall_adj_v₀ : G' \ {v₀} ⊆ G.neighborFinset v₀ ∩ G' := by
    intro y₁ hy₁
    rcases Finset.mem_sdiff.mp hy₁ with ⟨hy₁G', hy₁_nv₀⟩
    rw [Finset.mem_singleton] at hy₁_nv₀
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (card_neighborFinset_inter_G'_ge_one hG u y₁ hy₁G')
    rcases Finset.mem_inter.mp hy₂ with ⟨hy₂_nbr, hy₂G'⟩
    have hy₁y₂ : G.Adj y₁ y₂ := (mem_neighborFinset G y₁ y₂).mp hy₂_nbr
    have hy₂_v₀ : y₂ = v₀ := by
      by_contra hy₂_nv₀
      have hcard_sdiff3 : 1 ≤ ((G' \ {v₀}) \ {y₁, y₂}).card := by
        have hsub : ({y₁, y₂} : Finset V) ⊆ G' \ {v₀} := fun q hq ↦ by
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hy₁
          · rw [Finset.mem_singleton] at hq'; subst hq'
            exact Finset.mem_sdiff.mpr ⟨hy₂G', Finset.notMem_singleton.mpr hy₂_nv₀⟩
        rw [Finset.card_sdiff_of_subset hsub,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀G'),
          Finset.card_singleton, hcardG']
        have hle2 : ({y₁, y₂} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp hcard_sdiff3
      rcases Finset.mem_sdiff.mp hy₃ with ⟨hy₃_G'v₀, hy₃_n12⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hy₃_n12; push Not at hy₃_n12
      obtain ⟨w, hwU, hw_eq⟩ := h_edge_v₀ y₃ hy₃_G'v₀
      have hy₁_Uw : y₁ ∈ G.neighborFinset w ∩ G' := by
        by_contra hnot
        have hm : y₁ ∈ R w := Finset.mem_sdiff.mpr ⟨hy₁G', hnot⟩
        rw [hw_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hy₁_nv₀ (fun h ↦ hy₃_n12.1 h.symm)
      have hy₂_Uw : y₂ ∈ G.neighborFinset w ∩ G' := by
        by_contra hnot
        have hm : y₂ ∈ R w := Finset.mem_sdiff.mpr ⟨hy₂G', hnot⟩
        rw [hw_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hy₂_nv₀ (fun h ↦ hy₃_n12.2 h.symm)
      exact U_neighbor_indep hG hy₁_Uw hy₂_Uw (G.ne_of_adj hy₁y₂) hy₁y₂
    subst hy₂_v₀
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G y₂ y₁).mpr hy₁y₂.symm, hy₁G'⟩
  have hcard_v₀_ge : k ≤ (G.neighborFinset v₀ ∩ G').card := by
    have hsub := Finset.card_le_card hall_adj_v₀
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀G'),
      Finset.card_singleton, hcardG'] at hsub; omega
  have hcard_v₀_le : (G.neighborFinset v₀ ∩ G').card ≤ 3 :=
    card_neighborFinset_inter_G'_le_three hG (by omega) u v₀ hv₀G'
  omega

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `2 * k + 3 ≤ n`. -/
theorem sqsrGradeThree_two_mul_add_three_le_n
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    2 * k + 3 ≤ n := by
  classical
  obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
  have hle := sqsrGradeThree_add_two_le_nonNeighborFinset hG hk u
  rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq] at hle
  have hk_lt : k < n := by let _ : Nonempty V := ⟨u⟩; exact hG.isQSRWith.k_lt_n
  omega

private lemma six_fifteen_contra
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 15 6 0 (sqsrGradeThreeTuple 6)) (u : V) : False := by
  classical
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  have hcardU : U.card = 6 := hG.isQSRWith.card_neighborFinset_eq u
  have hcardG' : G'.card = 8 := by
    rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq]
  obtain ⟨u₁, hu₁U⟩ := Finset.card_pos.mp (by rw [hcardU]; decide : 0 < U.card)
  have huu₁ : G.Adj u u₁ := (mem_neighborFinset G u u₁).mp hu₁U
  set U₁ := G.neighborFinset u₁ ∩ G'
  have hcardU₁ : U₁.card = 5 := sqsrGradeThree_card_neighbor_inter_nonNeighbor hG huu₁
  have hdiff_card : (G' \ U₁).card = 3 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hcardG', hcardU₁]
  have hx_exact : ∀ x ∈ G' \ U₁, (G.neighborFinset x ∩ U₁).card = 3 := by
    intro x hx_diff
    rcases Finset.mem_sdiff.mp hx_diff with ⟨hxG', hxU₁⟩
    have hx_ne_u₁ : x ≠ u₁ := fun heq ↦ (mem_nonNeighborFinset.mp (heq ▸ hxG')).2 huu₁
    have hx_nadj_u₁ : ¬ G.Adj x u₁ := fun hadj ↦
      hxU₁ (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ x).mpr hadj.symm, hxG'⟩)
    have hxU_ge : 3 ≤ (G.neighborFinset x ∩ U).card := card_neighborFinset_inter_U_ge hG u x hxG'
    have hxU₁_ge : 3 ≤ (G.neighborFinset x ∩ U₁).card := by
      obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hx_ne_u₁ hx_nadj_u₁
      rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors x u₁] at hi
      have hsub_eq : G.neighborFinset x ∩ G.neighborFinset u₁ = G.neighborFinset x ∩ U₁ := by
        ext w
        simp only [Finset.mem_inter, U₁, G', mem_neighborFinset, mem_nonNeighborFinset]
        refine ⟨fun ⟨hwx, hwu₁⟩ ↦ ⟨hwx, hwu₁, fun h ↦
          (mem_nonNeighborFinset.mp hxG').2 (h ▸ hwx.symm), fun huw ↦
            sqsrGradeThree_indep_neighborFinset hG u hu₁U
              ((mem_neighborFinset G u w).mpr huw) (G.ne_of_adj hwu₁) hwu₁⟩,
          fun ⟨hwx, hwu₁, _⟩ ↦ ⟨hwx, hwu₁⟩⟩
      rw [hsub_eq] at hi
      exact hi ▸ le_sqsrGradeThreeTuple 6 i
    have hdisj : Disjoint (G.neighborFinset x ∩ U) (G.neighborFinset x ∩ U₁) :=
      Finset.disjoint_left.mpr fun w hwU hwU₁ ↦
        (mem_nonNeighborFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hwU₁).2).2).2
          ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hwU).2)
    have hle6 : (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ U₁).card ≤ 6 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)).trans (hG.isQSRWith.card_neighborFinset_eq x).le
    omega
  have hU_eq_U₁ : ∀ w ∈ U, G.neighborFinset w ∩ G' = U₁ := by
    intro w hwU
    set I := G.neighborFinset w ∩ G'
    have hI_card : I.card = 5 :=
      sqsrGradeThree_card_neighbor_inter_nonNeighbor hG ((mem_neighborFinset G u w).mp hwU)
    have hI_indep : (I : Set V).Pairwise fun a b ↦ ¬ G.Adj a b := U_neighbor_indep hG
    have hI_inter_zero : (I ∩ (G' \ U₁)).card = 0 := by
      by_contra hpos
      obtain ⟨x, hx_inter⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      rcases Finset.mem_inter.mp hx_inter with ⟨hxI, hx_diff⟩
      have hxN := hx_exact x hx_diff
      have hdisj_I : Disjoint (I ∩ U₁) (G.neighborFinset x ∩ U₁) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hxz := (mem_neighborFinset G x z).mp (Finset.mem_inter.mp hz2).1
          exact hI_indep hxI (Finset.mem_inter.mp hz1).1 (G.ne_of_adj hxz) hxz
      have hI_U₁_le2 : (I ∩ U₁).card ≤ 2 := by
        have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
          Finset.inter_subset_right : (I ∩ U₁) ∪ (G.neighborFinset x ∩ U₁) ⊆ U₁)
        rw [Finset.card_union_of_disjoint hdisj_I, hxN, hcardU₁] at hle; omega
      have hsplitI : (I ∩ U₁).card + (I ∩ (G' \ U₁)).card = I.card := by
        have hdisj : Disjoint (I ∩ U₁) (I ∩ (G' \ U₁)) :=
          Finset.disjoint_left.mpr fun z h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        have hu : (I ∩ U₁) ∪ (I ∩ (G' \ U₁)) = I := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hzI ↦ ?_⟩
          by_cases hzU₁ : z ∈ U₁
          · exact Or.inl ⟨hzI, hzU₁⟩
          · exact Or.inr ⟨hzI, (Finset.mem_inter.mp hzI).2, hzU₁⟩
        rw [← Finset.card_union_of_disjoint hdisj, hu]
      have hdiff_le3 : (I ∩ (G' \ U₁)).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hdiff_card.le
      have hI_diff_eq3 : (I ∩ (G' \ U₁)).card = 3 := by omega
      have hI_U₁_eq2 : (I ∩ U₁).card = 2 := by omega
      have hdiff_sub_I : G' \ U₁ ⊆ I := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hI_diff_eq3, hdiff_card] : (G' \ U₁).card ≤ (I ∩ (G' \ U₁)).card)
        exact fun z hz ↦ (Finset.mem_inter.mp (heq.symm ▸ hz)).1
      obtain ⟨y, hy_in⟩ := Finset.card_pos.mp (by rw [hI_U₁_eq2]; decide : 0 < (I ∩ U₁).card)
      rcases Finset.mem_inter.mp hy_in with ⟨hyI, hyU₁⟩
      have hy_G'_zero : (G.neighborFinset y ∩ G').card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hyz_nbr, hzG'⟩
        have hyz := (mem_neighborFinset G y z).mp hyz_nbr
        by_cases hzU₁ : z ∈ U₁
        · exact U_neighbor_indep hG hyU₁ hzU₁ (G.ne_of_adj hyz) hyz
        · exact hI_indep hyI (hdiff_sub_I (Finset.mem_sdiff.mpr ⟨hzG', hzU₁⟩))
            (G.ne_of_adj hyz) hyz
      have hy_G'_ge1 : 1 ≤ (G.neighborFinset y ∩ G').card :=
        card_neighborFinset_inter_G'_ge_one hG u y (Finset.mem_inter.mp hyI).2
      omega
    have hI_sub_U₁ : I ⊆ U₁ := fun z hzI ↦ by
      by_contra hz_nU₁
      have hm : z ∈ I ∩ (G' \ U₁) :=
        Finset.mem_inter.mpr ⟨hzI, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hzI).2, hz_nU₁⟩⟩
      exact Finset.notMem_empty z (Finset.card_eq_zero.mp hI_inter_zero ▸ hm)
    exact Finset.eq_of_subset_of_card_le hI_sub_U₁ (by rw [hI_card, hcardU₁])
  obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu₁U, hcardU]; decide : 0 < (U.erase u₁).card)
  rcases Finset.mem_erase.mp hu₂_er with ⟨hu₂_ne_u₁, hu₂U⟩
  exact hu₂_ne_u₁ (congrArg Subtype.val
    (U_neighbor_injective hG (by decide) u (a₁ := ⟨u₂, hu₂U⟩) (a₂ := ⟨u₁, hu₁U⟩)
      (hU_eq_U₁ u₂ hu₂U)))

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` achieving `n = 2 * k + 3`
satisfies `k = 4`. -/
theorem sqsrGradeThree_eq_four_of_eq_two_mul_add_three
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k)
    (hn : n = 2 * k + 3) : k = 4 := by
  classical
  by_contra hk4
  obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  have hcardU : U.card = k := hG.isQSRWith.card_neighborFinset_eq u
  have hcardG' : G'.card = k + 2 := by
    rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq, hn]; omega
  obtain ⟨u₁, hu₁U⟩ := Finset.card_pos.mp (by rw [hcardU]; omega : 0 < U.card)
  have huu₁ : G.Adj u u₁ := (mem_neighborFinset G u u₁).mp hu₁U
  set U₁ := G.neighborFinset u₁ ∩ G'
  have hcardU₁ : U₁.card = k - 1 := sqsrGradeThree_card_neighbor_inter_nonNeighbor hG huu₁
  have hdiff_card : (G' \ U₁).card = 3 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hcardG', hcardU₁]; omega
  have hk_le6 : k ≤ 6 := by
    obtain ⟨x, hx_diff⟩ := Finset.card_pos.mp (by rw [hdiff_card]; decide : 0 < (G' \ U₁).card)
    rcases Finset.mem_sdiff.mp hx_diff with ⟨hxG', hxU₁⟩
    have hx_ne_u₁ : x ≠ u₁ := fun heq ↦ (mem_nonNeighborFinset.mp (heq ▸ hxG')).2 huu₁
    have hx_nadj_u₁ : ¬ G.Adj x u₁ := fun hadj ↦
      hxU₁ (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ x).mpr hadj.symm, hxG'⟩)
    have hxU_ge : k - 3 ≤ (G.neighborFinset x ∩ U).card :=
      card_neighborFinset_inter_U_ge hG u x hxG'
    have hxU₁_ge : k - 3 ≤ (G.neighborFinset x ∩ U₁).card := by
      obtain ⟨i, hi⟩ := hG.isQSRWith.of_not_adj hx_ne_u₁ hx_nadj_u₁
      rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors x u₁] at hi
      have hsub_eq : G.neighborFinset x ∩ G.neighborFinset u₁ = G.neighborFinset x ∩ U₁ := by
        ext w
        simp only [Finset.mem_inter, U₁, G', mem_neighborFinset, mem_nonNeighborFinset]
        refine ⟨fun ⟨hwx, hwu₁⟩ ↦ ⟨hwx, hwu₁, fun h ↦
          (mem_nonNeighborFinset.mp hxG').2 (h ▸ hwx.symm), fun huw ↦
            sqsrGradeThree_indep_neighborFinset hG u hu₁U
              ((mem_neighborFinset G u w).mpr huw) (G.ne_of_adj hwu₁) hwu₁⟩,
          fun ⟨hwx, hwu₁, _⟩ ↦ ⟨hwx, hwu₁⟩⟩
      exact (hsub_eq ▸ hi) ▸ le_sqsrGradeThreeTuple k i
    have hdisj : Disjoint (G.neighborFinset x ∩ U) (G.neighborFinset x ∩ U₁) :=
      Finset.disjoint_left.mpr fun w hwU hwU₁ ↦
        (mem_nonNeighborFinset.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hwU₁).2).2).2
          ((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hwU).2)
    have hle_k : (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ U₁).card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)).trans (hG.isQSRWith.card_neighborFinset_eq x).le
    omega
  have hk_5_or_6 : k = 5 ∨ k = 6 := by omega
  rcases hk_5_or_6 with rfl | rfl
  · subst hn
    have heven : Even (∑ v : V, G.degree v) := by
      rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    have hsum : ∑ v : V, G.degree v = 5 * 13 := by
      calc ∑ v : V, G.degree v
          = ∑ _v : V, 5 := Finset.sum_congr rfl fun v _ ↦ hG.isQSRWith.degree_eq v
        _ = Fintype.card V * 5 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = 5 * 13 := by rw [hG.isQSRWith.card_eq, mul_comm]
    exact (by decide : ¬ Even (5 * 13)) (hsum ▸ heven)
  · subst hn
    exact six_fifteen_contra hG u

end LowerBound

end Papers.arxiv_2105_11787
