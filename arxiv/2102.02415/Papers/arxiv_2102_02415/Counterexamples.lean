/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, "New upper bounds for
the forgotten index among bicyclic graphs", arXiv:2102.02415 (v1),
https://arxiv.org/abs/2102.02415. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Papers.arxiv_2102_02415.DegreeExcess

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2102_02415.Sharpness

/-!
# Connected Bicyclic Counterexamples for Source Discrepancies (`arXiv:2102.02415v1`)

This module provides compiling connected bicyclic counterexamples documenting the three statement
discrepancies in A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez,
*New upper bounds for the forgotten index among bicyclic graphs* (`arXiv:2102.02415v1`), under
standard Lean axioms:

1. At `(n, Δ) = (6, 4)`, the `3`-dominant partition `(3, 3, 2)` of `n + 2 = 8` corresponds to the
   non-graphical degree sequence `(4, 4, 3, 1, 1, 1)`; every connected bicyclic graph on `6`
   vertices with maximum degree `4` satisfies `F(G) ≤ 146 < 158` and has a non-`3`-dominant
   degree-excess partition, while an explicit connected bicyclic graph attains `F = 146`.
2. Literal Theorem 4 (`- (Δ^2 + Δ - 6)` in place of `- (Δ^2 + Δ - 62)`) fails at `(n, Δ) = (5, 3)`
   (`90 > 64`) and at `(n, Δ) = (13, 5)` (`448 > 392`).
3. Literal Theorem 5 (missing the factor `n` on the leading term `Δ^2 + Δ + 2`) fails at
   `(n, Δ, p) = (17, 6, 2)` (`786 > 82`).

## Main declarations

- `Papers.«arxiv-2102.02415».forgottenIndex_le_146_of_card_six_maxDegree_four`,
  `Papers.«arxiv-2102.02415».exists_bicyclic_maxDegree_four_card_six_nonDominant_maximizer`:
  non-graphicality of `(4, 4, 3, 1, 1, 1)` and sharp `F = 146` non-dominant maximizer at
  `(n, Δ) = (6, 4)`.
- `Papers.«arxiv-2102.02415».exists_counterexample_literal_modEq_one_maxDegree_three`,
  `Papers.«arxiv-2102.02415».exists_counterexample_literal_modEq_one_maxDegree_five`:
  connected bicyclic counterexamples refuting literal Theorem 4.
- `Papers.«arxiv-2102.02415».exists_counterexample_literal_modEq`:
  connected bicyclic counterexample refuting literal Theorem 5.

## Source correspondence

- `main.tex` (`arXiv:2102.02415v1`):
  - Section 2, Corollary 1 (`main.tex` lines 176–181):
    `forgottenIndex_le_146_of_card_six_maxDegree_four`,
    `exists_bicyclic_maxDegree_four_card_six_nonDominant_maximizer`.
  - Section 2, Theorem 4 (`main.tex` lines 319–323):
    `exists_counterexample_literal_modEq_one_maxDegree_three`,
    `exists_counterexample_literal_modEq_one_maxDegree_five`.
  - Section 2, Theorem 5 (`main.tex` lines 467–471):
    `exists_counterexample_literal_modEq`.

## Formalization notes

See `README.md` (`## Formalization Notes`, items 1, 2, and 3).
-/

public section

open SimpleGraph
open scoped BigOperators Finset

namespace Papers.arxiv_2102_02415

/-! ### 1. Non-Dominant Maximizer at `(n, Δ) = (6, 4)` (Corollary 1 Discrepancy) -/

section Corollary1Counterexample

universe u

private def cor1WitnessAdj (u v : Fin 6) : Bool :=
  (u = 0 && (v = 1 || v = 2 || v = 3 || v = 4)) ||
  (v = 0 && (u = 1 || u = 2 || u = 3 || u = 4)) ||
  (u = 1 && (v = 2 || v = 3 || v = 5)) ||
  (v = 1 && (u = 2 || u = 3 || u = 5))

private def cor1WitnessGraph : SimpleGraph (Fin 6) where
  Adj u v := cor1WitnessAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelCor1WitnessGraph : DecidableRel cor1WitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cor1WitnessAdj u v = true))

private lemma cor1WitnessGraph_isBicyclic : cor1WitnessGraph.IsBicyclic := by
  refine ⟨⟨fun u v ↦ ?_⟩, by decide⟩
  have hreach0 : ∀ x : Fin 6, cor1WitnessGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (show cor1WitnessGraph.Adj 0 1 by decide)).trans
        (Adj.reachable (show cor1WitnessGraph.Adj 1 5 by decide))
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma cor1WitnessGraph_maxDegree : cor1WitnessGraph.maxDegree = 4 := by
  have hle : cor1WitnessGraph.maxDegree ≤ 4 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
  have hge : 4 ≤ cor1WitnessGraph.maxDegree :=
    (show cor1WitnessGraph.degree 0 = 4 by decide) ▸ cor1WitnessGraph.degree_le_maxDegree 0
  omega

private lemma cor1WitnessGraph_forgottenIndex : cor1WitnessGraph.forgottenIndex = 146 := by
  rw [SimpleGraph.forgottenIndex_eq_sum_degree_cube, Fin.sum_univ_six]
  have d0 : cor1WitnessGraph.degree 0 = 4 := by decide
  have d1 : cor1WitnessGraph.degree 1 = 4 := by decide
  have d2 : cor1WitnessGraph.degree 2 = 2 := by decide
  have d3 : cor1WitnessGraph.degree 3 = 2 := by decide
  have d4 : cor1WitnessGraph.degree 4 = 1 := by decide
  have d5 : cor1WitnessGraph.degree 5 = 1 := by decide
  change ((cor1WitnessGraph.degree 0 : ℝ) ^ 3 + (cor1WitnessGraph.degree 1 : ℝ) ^ 3 +
    (cor1WitnessGraph.degree 2 : ℝ) ^ 3 + (cor1WitnessGraph.degree 3 : ℝ) ^ 3 +
    (cor1WitnessGraph.degree 4 : ℝ) ^ 3 + (cor1WitnessGraph.degree 5 : ℝ) ^ 3) = 146
  rw [d0, d1, d2, d3, d4, d5]
  norm_num

private lemma not_exists_bicyclic_card_six_maxDegree_four_dominant
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hcard : Fintype.card V = 6) (hΔ : G.maxDegree = 4) :
    ¬ IsDominantPartition (G.maxDegree - 1) (degreeExcessPartition G hG) := by
  classical
  intro hdom
  rw [isDominantPartition_iff (by omega : 1 ≤ G.maxDegree - 1)] at hdom
  have hparts : (degreeExcessPartition G hG).parts = {3, 3, 2} := by
    rw [hdom, dominantPartition_parts, hcard, hΔ]
    decide
  let S : Finset V := Finset.univ.filter fun v ↦ 2 ≤ G.degree v
  let Sc : Finset V := Finset.univ.filter fun v ↦ G.degree v < 2
  have h1 : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_isBicyclic hG
  have hS_map : (S.val.map fun v ↦ G.degree v - 1) = {3, 3, 2} := by
    rw [← hparts, degreeExcessPartition_parts]
    have hS_def : S.val = (Finset.univ : Finset V).val.filter (fun v ↦ 2 ≤ G.degree v) := rfl
    rw [hS_def, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun v _ ↦ ?_
    dsimp only [Function.comp_apply]
    have h1v := h1 v
    omega
  have hS_card : S.card = 3 := by
    have hc := congrArg Multiset.card hS_map
    simpa using hc
  have hS_sum : ∑ v ∈ S, G.degree v = 11 := by
    have hmap_sum : (S.val.map fun v ↦ G.degree v - 1).sum = 8 := by
      rw [hS_map]; decide
    rw [← Finset.sum_eq_multiset_sum] at hmap_sum
    have h2 : ∀ v ∈ S, 1 ≤ G.degree v := fun v _ ↦ h1 v
    have hadd : ∑ v ∈ S, ((G.degree v - 1) + 1) = ∑ v ∈ S, G.degree v :=
      Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (h2 v hv)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hS_card] at hadd
    omega
  have hSc_deg : ∀ v ∈ Sc, G.degree v = 1 := fun v hv ↦ by
    simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := h1 v
    omega
  have hS_disj : Disjoint S Sc := Finset.disjoint_filter.mpr fun _ _ hge hlt ↦ by omega
  have hS_union : S ∪ Sc = Finset.univ := by
    ext v
    simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt 2 (G.degree v)
  have hSc_card : Sc.card = 3 := by
    have hcu := Finset.card_union_of_disjoint hS_disj
    rw [hS_union, Finset.card_univ, hcard, hS_card] at hcu
    omega
  have hSc_sum : ∑ v ∈ Sc, G.degree v = 3 := by
    calc ∑ v ∈ Sc, G.degree v = ∑ _v ∈ Sc, 1 := Finset.sum_congr rfl hSc_deg
      _ = Sc.card := by simp
      _ = 3 := hSc_card
  have hsplit_deg : ∀ v ∈ S, G.degree v =
      (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Sc).card := fun v _ ↦ by
    have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sc) :=
      hS_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, S, Sc, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hw; by_cases hw2 : 2 ≤ G.degree w <;> simp [hw, hw2, not_le.mp]
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hS_in : ∑ v ∈ S, (G.neighborFinset v ∩ S).card ≤ 6 := by
    have hbound : ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ 2 := fun v hv ↦ by
      have hsub : G.neighborFinset v ∩ S ⊆ S.erase v := fun w hw ↦ by
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase] at hw ⊢
        exact ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, hS_card] at hc
      exact hc
    calc ∑ v ∈ S, (G.neighborFinset v ∩ S).card ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum hbound
      _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
  have hS_out : ∑ v ∈ S, (G.neighborFinset v ∩ Sc).card ≤ ∑ w ∈ Sc, G.degree w := by
    have hcross : ∑ v ∈ S, (G.neighborFinset v ∩ Sc).card =
        ∑ w ∈ Sc, (G.neighborFinset w ∩ S).card := by
      have hL : ∀ v : V, (G.neighborFinset v ∩ Sc).card =
          ∑ w ∈ Sc, if G.Adj v w then 1 else 0 := fun v ↦ by
        rw [← Finset.card_filter]
        congr 1; ext w
        simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
      have hR : ∀ w : V, (G.neighborFinset w ∩ S).card =
          ∑ v ∈ S, if G.Adj v w then 1 else 0 := fun w ↦ by
        rw [← Finset.card_filter]
        congr 1; ext v
        simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, G.adj_comm, and_comm]
      calc ∑ v ∈ S, (G.neighborFinset v ∩ Sc).card
          = ∑ v ∈ S, ∑ w ∈ Sc, (if G.Adj v w then 1 else 0) :=
            Finset.sum_congr rfl fun v _ ↦ hL v
        _ = ∑ w ∈ Sc, ∑ v ∈ S, (if G.Adj v w then 1 else 0) := Finset.sum_comm
        _ = ∑ w ∈ Sc, (G.neighborFinset w ∩ S).card :=
            Finset.sum_congr rfl fun w _ ↦ (hR w).symm
    rw [hcross]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hS_le : ∑ v ∈ S, G.degree v ≤ 9 := by
    calc ∑ v ∈ S, G.degree v
        = ∑ v ∈ S, ((G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Sc).card) :=
          Finset.sum_congr rfl hsplit_deg
      _ = ∑ v ∈ S, (G.neighborFinset v ∩ S).card + ∑ v ∈ S, (G.neighborFinset v ∩ Sc).card :=
          Finset.sum_add_distrib
      _ ≤ 6 + ∑ w ∈ Sc, G.degree w := add_le_add hS_in hS_out
      _ = 9 := by rw [hSc_sum]
  omega

private lemma shiftedCubeExcess_le_140_of_ne_dominant {p : (8 : ℕ).Partition}
    (hp_bdd : IsBoundedPartition 3 p) (hp_ne : ¬ IsDominantPartition 3 p) :
    shiftedCubeExcess p ≤ 140 := by
  have hne : p ≠ dominantPartition 3 8 (by decide) :=
    (isDominantPartition_iff (by decide) p).not.mp hp_ne
  have hparts_ne : p.parts ≠ {3, 3, 2} := fun h ↦ by
    apply hne
    ext x
    rw [h, dominantPartition_parts]
    have hrhs : (Multiset.replicate (8 / 3) 3 +
        if 8 % 3 = 0 then (0 : Multiset ℕ) else {8 % 3}) = {3, 3, 2} := by decide
    rw [hrhs]
  have h3 : ∀ x ∈ p.parts, x ≤ 3 := (isBoundedPartition_iff 3 p).mp hp_bdd
  have hsum : p.parts.sum = 8 := p.parts_sum
  have hcnt3 : p.parts.count 3 ≤ 2 := by
    have hrep : Multiset.replicate (p.parts.count 3) 3 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hs
    omega
  rcases Nat.eq_or_lt_of_le hcnt3 with h2 | hlt2
  · have hrep : Multiset.replicate 2 3 ≤ p.parts :=
      Multiset.le_count_iff_replicate_le.mp h2.ge
    set r := p.parts - Multiset.replicate 2 3
    have hp_eq : p.parts = Multiset.replicate 2 3 + r := by
      rw [add_comm]; exact (Multiset.sub_add_cancel hrep).symm
    have hr_sum : r.sum = 2 := by
      have hs := congrArg Multiset.sum hp_eq
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hs
      omega
    have hr_pos : ∀ x ∈ r, 0 < x := fun x hx ↦
      p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    have hr_ne2 : r ≠ {2} := fun hr2 ↦ by
      apply hparts_ne
      rw [hp_eq, hr2]
      decide
    have hr_all1 : ∀ x ∈ r, x = 1 := fun x hx ↦ by
      have hxp := hr_pos x hx
      have hle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
      have hle2 : x ≤ 2 := hle.trans hr_sum.le
      rcases eq_or_lt_of_le hle2 with rfl | hlt
      · exfalso; apply hr_ne2
        obtain ⟨r', hr'⟩ := Multiset.exists_cons_of_mem hx
        have hr'0 : r' = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro y hy
          have hyp := hr_pos y (hr'.symm ▸ Multiset.mem_cons_of_mem hy)
          have hys := congrArg Multiset.sum hr'
          rw [Multiset.sum_cons, hr_sum] at hys
          have hyle := Multiset.single_le_sum (fun z _ ↦ Nat.zero_le z) y hy
          omega
        rw [hr', hr'0]; rfl
      · omega
    have hr_eq : r = Multiset.replicate 2 1 := by
      have hr_card : Multiset.card r = 2 := by
        have hsum1 : r.sum = Multiset.card r := by
          have hmap : r.map (fun _ ↦ 1) = r :=
            (Multiset.map_congr rfl fun x hx ↦ (hr_all1 x hx).symm).trans (Multiset.map_id' r)
          calc r.sum = (r.map fun _ ↦ 1).sum := by rw [hmap]
            _ = Multiset.card r := by simp
        omega
      ext x
      by_cases hx1 : x = 1
      · subst hx1
        have heq_cnt : r.count 1 = Multiset.card r :=
          Multiset.count_eq_card.mpr fun y hy ↦ (hr_all1 y hy).symm
        rw [heq_cnt, hr_card, Multiset.count_replicate_self]
      · rw [Multiset.count_replicate]
        split_ifs with heq
        · exact absurd heq.symm hx1
        · rw [Multiset.count_eq_zero]
          intro hxmem
          exact hx1 (hr_all1 x hxmem)
    have hexc : shiftedCubeExcess p = 140 := by
      rw [shiftedCubeExcess_def, hp_eq, hr_eq]
      decide
    exact hexc.le
  · have hsplit : p.parts = p.parts.filter (· = 3) + p.parts.filter (· ≤ 2) := by
      have hpart := (Multiset.filter_add_not (· = 3) p.parts).symm
      have hlt : p.parts.filter (fun x ↦ ¬ x = 3) = p.parts.filter (· ≤ 2) := by
        refine Multiset.filter_congr fun x hx ↦ ?_
        have hle := h3 x hx
        omega
      rwa [hlt] at hpart
    have h3_eq : p.parts.filter (· = 3) = Multiset.replicate (p.parts.count 3) 3 := by
      ext x
      by_cases hx3 : x = 3
      · subst hx3; simp
      · have hne3 : 3 ≠ x := Ne.symm hx3
        rw [Multiset.count_replicate]
        simp only [hne3, ↓reduceIte, Multiset.count_eq_zero]
        intro hm; exact hx3 (Multiset.mem_filter.mp hm).2
    set r := p.parts.filter (· ≤ 2)
    have hr_sum : r.sum + 3 * p.parts.count 3 = 8 := by
      have hs := congrArg Multiset.sum hsplit
      rw [h3_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hs
      omega
    have hr_bound : (r.map fun x ↦ (x + 1) ^ 3 - 1).sum ≤ 13 * r.sum := by
      have hpw : (r.map fun x ↦ (x + 1) ^ 3 - 1).sum ≤ (r.map fun x ↦ 13 * x).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun x hx ↦ ?_
        have hxp := p.parts_pos (Multiset.mem_of_mem_filter hx)
        have hx2 : x ≤ 2 := (Multiset.mem_filter.mp hx).2
        interval_cases x <;> decide
      have hlin : (r.map fun x ↦ 13 * x).sum = 13 * r.sum := by
        rw [Multiset.sum_map_mul_left]
        simp
      exact hpw.trans_eq hlin
    rw [shiftedCubeExcess_def, hsplit, h3_eq, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
    have h63 : ((3 + 1) ^ 3 - 1 : ℕ) = 63 := by decide
    rw [h63]
    omega

/-- Every connected bicyclic graph `G` on `6` vertices with maximum degree `4` satisfies
`G.forgottenIndex ≤ 146` (strictly below the `3`-dominant partition bound `158` of `8`) and has a
non-`3`-dominant degree-excess partition. -/
theorem forgottenIndex_le_146_of_card_six_maxDegree_four
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hcard : Fintype.card V = 6) (hΔ : G.maxDegree = 4) :
    G.forgottenIndex ≤ 146 ∧ ¬ IsDominantPartition 3 (degreeExcessPartition G hG) := by
  have hndom : ¬ IsDominantPartition 3 (degreeExcessPartition G hG) := by
    have := not_exists_bicyclic_card_six_maxDegree_four_dominant G hG hcard hΔ
    simpa [hΔ] using this
  have hbdd : IsBoundedPartition 3 (degreeExcessPartition G hG) := by
    simpa [hΔ] using degreeExcessPartition_isBoundedPartition hG
  have hcast : (degreeExcessPartition G hG).parts.sum = 8 := by
    rw [(degreeExcessPartition G hG).parts_sum, hcard]
  let p : (8 : ℕ).Partition :=
    { parts := (degreeExcessPartition G hG).parts
      parts_pos := (degreeExcessPartition G hG).parts_pos
      parts_sum := hcast }
  have hp_bdd : IsBoundedPartition 3 p :=
    (isBoundedPartition_iff 3 p).mpr
      ((isBoundedPartition_iff 3 (degreeExcessPartition G hG)).mp hbdd)
  have hp_ndom : ¬ IsDominantPartition 3 p := by
    intro hp_dom
    rw [isDominantPartition_def] at hp_dom
    refine hndom ((isDominantPartition_def 3 _).mpr ⟨hbdd, fun q hq ↦ ?_, hp_dom.2.2⟩)
    let q' : (8 : ℕ).Partition :=
      { parts := q.parts, parts_pos := q.parts_pos, parts_sum := by rw [q.parts_sum, hcard] }
    have hq'_bdd : IsBoundedPartition 3 q' :=
      (isBoundedPartition_iff 3 q').mpr ((isBoundedPartition_iff 3 q).mp hq)
    exact hp_dom.2.1 q' hq'_bdd
  have hexc_eq : shiftedCubeExcess (degreeExcessPartition G hG) = shiftedCubeExcess p := by
    rw [shiftedCubeExcess_def, shiftedCubeExcess_def]
  have hexc : shiftedCubeExcess (degreeExcessPartition G hG) ≤ 140 :=
    hexc_eq ▸ shiftedCubeExcess_le_140_of_ne_dominant hp_bdd hp_ndom
  have hF := forgottenIndex_eq_card_add_shiftedCubeExcess hG
  have hcard_r : (Fintype.card V : ℝ) = 6 := by exact_mod_cast hcard
  have hexc_real : (shiftedCubeExcess (degreeExcessPartition G hG) : ℝ) ≤ 140 := by
    exact_mod_cast hexc
  exact ⟨by linarith, hndom⟩

private def uliftCor1Graph : SimpleGraph (ULift.{u} (Fin 6)) where
  Adj x y := cor1WitnessGraph.Adj x.down y.down
  symm := ⟨fun _ _ h ↦ cor1WitnessGraph.adj_symm h⟩
  loopless := ⟨fun x h ↦ cor1WitnessGraph.loopless.irrefl x.down h⟩

private instance instDecidableRelUliftCor1Graph : DecidableRel (uliftCor1Graph.{u}).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (cor1WitnessGraph.Adj x.down y.down))

private def uliftCor1GraphIso : uliftCor1Graph.{u} ≃g cor1WitnessGraph where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- At `(n, Δ) = (6, 4)`, every connected bicyclic graph `G` of order `6` and maximum degree `4`
satisfies `G.forgottenIndex ≤ 146` and has a non-`3`-dominant degree-excess partition, while an
explicit connected bicyclic graph `B` in `Type u` of order `6` and maximum degree `4` attains
`B.forgottenIndex = 146` without having a `3`-dominant degree-excess partition. -/
theorem exists_bicyclic_maxDegree_four_card_six_nonDominant_maximizer :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic),
      Fintype.card V = 6 → G.maxDegree = 4 →
        G.forgottenIndex ≤ 146 ∧ ¬ IsDominantPartition 3 (degreeExcessPartition G hG)) ∧
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj)
      (hB : B.IsBicyclic),
      Fintype.card V = 6 ∧ B.maxDegree = 4 ∧ B.forgottenIndex = 146 ∧
        ¬ IsDominantPartition 3 (degreeExcessPartition B hB) := by
  have hB : (uliftCor1Graph.{u}).IsBicyclic :=
    (uliftCor1GraphIso.{u}).isBicyclic_iff.mpr cor1WitnessGraph_isBicyclic
  have hcard : Fintype.card (ULift.{u} (Fin 6)) = 6 := by simp
  have hdeg : ∀ x : ULift.{u} (Fin 6),
      (uliftCor1Graph.{u}).degree x = cor1WitnessGraph.degree x.down :=
    fun x ↦ ((uliftCor1GraphIso.{u}).degree_eq x).symm
  have hmax : (uliftCor1Graph.{u}).maxDegree = 4 := by
    have hle : (uliftCor1Graph.{u}).maxDegree ≤ 4 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ by
        rw [hdeg x]
        exact (cor1WitnessGraph.degree_le_maxDegree x.down).trans cor1WitnessGraph_maxDegree.le
    have hge : 4 ≤ (uliftCor1Graph.{u}).maxDegree := by
      calc 4 = cor1WitnessGraph.degree 0 := by decide
        _ = (uliftCor1Graph.{u}).degree (ULift.up 0) := (hdeg (ULift.up 0)).symm
        _ ≤ (uliftCor1Graph.{u}).maxDegree := (uliftCor1Graph.{u}).degree_le_maxDegree _
    omega
  have hF : (uliftCor1Graph.{u}).forgottenIndex = 146 :=
    (uliftCor1GraphIso.{u}).forgottenIndex_eq.trans cor1WitnessGraph_forgottenIndex
  refine ⟨fun G _ hG hc hΔ ↦ forgottenIndex_le_146_of_card_six_maxDegree_four hG hc hΔ,
    ULift.{u} (Fin 6), inferInstance, uliftCor1Graph.{u}, inferInstance, hB, hcard, hmax, hF,
    (forgottenIndex_le_146_of_card_six_maxDegree_four hB hcard hmax).2⟩

end Corollary1Counterexample

/-! ### 2. Counterexamples Refuting Literal Bounds in Section 2 -/

section BoundCounterexamples

universe u

private def modEqOneSmallAdj (u v : Fin 5) : Bool :=
  (u = 0 && (v = 1 || v = 2 || v = 3)) ||
  (v = 0 && (u = 1 || u = 2 || u = 3)) ||
  (u = 1 && (v = 2 || v = 3)) ||
  (v = 1 && (u = 2 || u = 3)) ||
  (u = 2 && v = 4) ||
  (v = 2 && u = 4)

private def modEqOneSmallGraph : SimpleGraph (Fin 5) where
  Adj u v := modEqOneSmallAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelModEqOneSmallGraph : DecidableRel modEqOneSmallGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (modEqOneSmallAdj u v = true))

private def uliftModEqOneSmallGraph : SimpleGraph (ULift.{u} (Fin 5)) where
  Adj x y := modEqOneSmallGraph.Adj x.down y.down
  symm := ⟨fun _ _ h ↦ modEqOneSmallGraph.adj_symm h⟩
  loopless := ⟨fun x h ↦ modEqOneSmallGraph.loopless.irrefl x.down h⟩

private instance instDecidableRelUliftModEqOneSmallGraph :
    DecidableRel (uliftModEqOneSmallGraph.{u}).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (modEqOneSmallGraph.Adj x.down y.down))

private def uliftModEqOneSmallGraphIso : uliftModEqOneSmallGraph.{u} ≃g modEqOneSmallGraph where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- There exists a connected bicyclic graph `B` in `Type u` on `5` vertices with maximum degree `3`
and `5 ≡ 1 [MOD 3 - 1]` satisfying `B.forgottenIndex = 90 > 64 = (3^2 + 3 + 2) * 5 - (3^2 + 3 - 6)`.
-/
theorem exists_counterexample_literal_modEq_one_maxDegree_three :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B.IsBicyclic ∧ Fintype.card V = 5 ∧ B.maxDegree = 3 ∧
        Fintype.card V ≡ 1 [MOD B.maxDegree - 1] ∧
        ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
          ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) - 6) < B.forgottenIndex := by
  have hbase_bi : modEqOneSmallGraph.IsBicyclic := by
    refine ⟨⟨fun u v ↦ ?_⟩, by decide⟩
    have hreach0 : ∀ x : Fin 5, modEqOneSmallGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl _
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (show modEqOneSmallGraph.Adj 0 2 by decide)).trans
          (Adj.reachable (show modEqOneSmallGraph.Adj 2 4 by decide))
    exact (hreach0 u).symm.trans (hreach0 v)
  have hbase_max : modEqOneSmallGraph.maxDegree = 3 := by
    have hle : modEqOneSmallGraph.maxDegree ≤ 3 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
    have hge : 3 ≤ modEqOneSmallGraph.maxDegree :=
      calc 3 = modEqOneSmallGraph.degree 0 := by decide
        _ ≤ modEqOneSmallGraph.maxDegree := modEqOneSmallGraph.degree_le_maxDegree 0
    omega
  have hbase_F : modEqOneSmallGraph.forgottenIndex = 90 := by
    rw [SimpleGraph.forgottenIndex_eq_sum_degree_cube, Fin.sum_univ_five]
    have d0 : modEqOneSmallGraph.degree 0 = 3 := by decide
    have d1 : modEqOneSmallGraph.degree 1 = 3 := by decide
    have d2 : modEqOneSmallGraph.degree 2 = 3 := by decide
    have d3 : modEqOneSmallGraph.degree 3 = 2 := by decide
    have d4 : modEqOneSmallGraph.degree 4 = 1 := by decide
    change ((modEqOneSmallGraph.degree 0 : ℝ) ^ 3 + (modEqOneSmallGraph.degree 1 : ℝ) ^ 3 +
      (modEqOneSmallGraph.degree 2 : ℝ) ^ 3 + (modEqOneSmallGraph.degree 3 : ℝ) ^ 3 +
      (modEqOneSmallGraph.degree 4 : ℝ) ^ 3) = 90
    rw [d0, d1, d2, d3, d4]
    norm_num
  have hcard : Fintype.card (ULift.{u} (Fin 5)) = 5 := by simp
  have hdeg : ∀ x : ULift.{u} (Fin 5),
      (uliftModEqOneSmallGraph.{u}).degree x = modEqOneSmallGraph.degree x.down :=
    fun x ↦ ((uliftModEqOneSmallGraphIso.{u}).degree_eq x).symm
  have hmax : (uliftModEqOneSmallGraph.{u}).maxDegree = 3 := by
    have hle : (uliftModEqOneSmallGraph.{u}).maxDegree ≤ 3 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ by
        rw [hdeg x]
        exact (modEqOneSmallGraph.degree_le_maxDegree x.down).trans hbase_max.le
    have hge : 3 ≤ (uliftModEqOneSmallGraph.{u}).maxDegree := by
      calc 3 = modEqOneSmallGraph.degree 0 := by decide
        _ = (uliftModEqOneSmallGraph.{u}).degree (ULift.up 0) := (hdeg (ULift.up 0)).symm
        _ ≤ (uliftModEqOneSmallGraph.{u}).maxDegree :=
          (uliftModEqOneSmallGraph.{u}).degree_le_maxDegree _
    omega
  have hF : (uliftModEqOneSmallGraph.{u}).forgottenIndex = 90 :=
    (uliftModEqOneSmallGraphIso.{u}).forgottenIndex_eq.trans hbase_F
  refine ⟨ULift.{u} (Fin 5), inferInstance, uliftModEqOneSmallGraph.{u}, inferInstance,
    (uliftModEqOneSmallGraphIso.{u}).isBicyclic_iff.mpr hbase_bi, hcard, hmax, ?_, ?_⟩
  · rw [hcard, hmax]; decide
  · rw [hcard, hmax, hF]; norm_num

/-- There exists a connected bicyclic graph `B` in `Type u` of order `13` and maximum degree `5`
with `13 ≡ 1 [MOD 5 - 1]` satisfying
`B.forgottenIndex = 448 > 392 = (5^2 + 5 + 2) * 13 - (5^2 + 5 - 6)`. -/
theorem exists_counterexample_literal_modEq_one_maxDegree_five :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B.IsBicyclic ∧ Fintype.card V = 13 ∧ B.maxDegree = 5 ∧
        Fintype.card V ≡ 1 [MOD B.maxDegree - 1] ∧
        ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
          ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) - 6) < B.forgottenIndex := by
  obtain ⟨V, instF, B, instD, hB, hcard, hmax, hF⟩ :=
    exists_sharp_modEq_one.{u} (Δ := 5) (k := 3) (by decide) (by decide)
  have hcard13 : @Fintype.card V instF = 13 := by omega
  refine ⟨V, instF, B, instD, hB, hcard13, hmax, ?_, ?_⟩
  · rw [hcard13, hmax]; decide
  · rw [hcard13] at hF ⊢
    rw [hmax, hF]
    norm_num

/-- There exists a connected bicyclic graph `B` in `Type u` of order `17` and maximum degree `6`
with `p = 2` (`2 ≤ p < 6 - 3` and `17 ≡ 2 [MOD 6 - 1]`) satisfying
`B.forgottenIndex = 786 > 82 = (6^2 + 6 + 2) - 2 * (6^2 + 6 + 2) + 2^3 + 9 * 2^2 + 28 * 2 + 26`. -/
theorem exists_counterexample_literal_modEq :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj) (p : ℕ),
      B.IsBicyclic ∧ Fintype.card V = 17 ∧ B.maxDegree = 6 ∧
        2 ≤ p ∧ p < B.maxDegree - 3 ∧ Fintype.card V ≡ p [MOD B.maxDegree - 1] ∧
        ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) + 2) -
          (p : ℝ) * ((B.maxDegree : ℝ) ^ 2 + (B.maxDegree : ℝ) + 2) +
          (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 < B.forgottenIndex := by
  obtain ⟨V, instF, B, instD, hB, hcard, hmax, hF⟩ :=
    exists_sharp_modEq.{u} (Δ := 6) (p := 2) (k := 3) (by decide) (by decide)
  have hcard17 : @Fintype.card V instF = 17 := by omega
  refine ⟨V, instF, B, instD, 2, hB, hcard17, hmax, le_rfl, ?_, ?_, ?_⟩
  · rw [hmax]; decide
  · rw [hcard17, hmax]; decide
  · rw [hcard17] at hF
    rw [hmax, hF]
    norm_num

end BoundCounterexamples

end Papers.arxiv_2102_02415
