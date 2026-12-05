/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.DischargingClaims

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Discharging Contradiction and Main Theorem (`φ(G_{2k+1}) = 4 + 1 / (k + 1)`)

This module completes the discharging proof and establishes the main theorem of Robert Lukoťka,
*Circular flow number of Goldberg snarks* (`arXiv:2109.02921`,
`goldberg.tex`):

* **`two_mul_ncard_edgeCut_eq_sum_step1`**: exact cut-edge accounting (`2 * ∂(S)`) in half-units
  over all blocks `i ∈ ZMod (2k + 1)`.
* **`sum_step2_net_eq_zero`** and **`sum_step3_net_eq_zero`**: exact cyclic telescoping of Step-2
  and Step-3 charge transfers over `ZMod (2k + 1)`.
* **`sum_isRbPair_le_six`** and **`sum_isLbPair_le_six`**: boundary-bonus bounds from
  `Claim 3` (`rightBoundary_unique`, `leftBoundary_unique`) and
  `Claim 2` (`connected_compl_of_maximal_optimal_cut`).
* **`four_add_one_div_succ_le_circularFlowNumber_reducedGoldbergGraph`**: lower bound
  `4 + 1 / (k + 1) ≤ φ(H_{2k+1})`.
* **`circularFlowNumber_reducedGoldbergGraph_eq`** and **`circularFlowNumber_goldbergSnark_eq`**:
  for every `k ≥ 1`, `φ(H_{2k+1}) = 4 + 1 / (k + 1)` and `φ(G_{2k+1}) = 4 + 1 / (k + 1)`.
* **`circularFlowNumber_goldbergSnark_one`**: explicit `k = 1` witness `φ(G_3) = 9 / 2`.

## Source correspondence (`goldberg.tex`)

* `L352-359`: `two_mul_ncard_edgeCut_eq_sum_step1`, `sum_step2_net_eq_zero`,
  `sum_step3_net_eq_zero`.
* `L415-434`: `sum_isRbPair_le_six`, `sum_isLbPair_le_six`,
  `not_exists_valuationFlowNumber_lt_reducedGoldbergGraph`,
  `four_add_one_div_succ_le_circularFlowNumber_reducedGoldbergGraph`.
* `L44`, `L78-80`: `circularFlowNumber_reducedGoldbergGraph_eq`,
  `circularFlowNumber_goldbergSnark_eq`, `circularFlowNumber_goldbergSnark_one`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

/-! ### Cyclic Shift Telescoping and Step-1 Cut Accounting -/

section DischargingSums

private theorem sum_zmod_sub_one {k : ℕ} (f : ZMod (2 * k + 1) → ℤ) :
    (∑ i : ZMod (2 * k + 1), f (i - 1)) = ∑ i : ZMod (2 * k + 1), f i :=
  Fintype.sum_equiv (Equiv.subRight (1 : ZMod (2 * k + 1))) (fun i ↦ f (i - 1)) f
    fun _ ↦ rfl

private theorem sum_zmod_add_one {k : ℕ} (f : ZMod (2 * k + 1) → ℤ) :
    (∑ i : ZMod (2 * k + 1), f (i + 1)) = ∑ i : ZMod (2 * k + 1), f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * k + 1))) (fun i ↦ f (i + 1)) f
    fun _ ↦ rfl

private theorem mem_edgeCut_reducedGoldbergGraph_iff {k : ℕ} (S : Set (ReducedVertex k))
    (e : ReducedEdge k) :
    e ∈ (reducedGoldbergGraph k).edgeCut S ↔
      ((reducedEnds e).1 ∈ S ∧ (reducedEnds e).2 ∉ S) ∨
        ((reducedEnds e).2 ∈ S ∧ (reducedEnds e).1 ∉ S) := by
  rw [Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨x, y, hxy, hxS, hyS⟩
    rw [isLink_reducedGoldbergGraph_iff] at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hxS, hyS⟩
    · exact .inr ⟨hxS, hyS⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(reducedEnds e).1, (reducedEnds e).2,
        (isLink_reducedGoldbergGraph_iff e _ _).mpr rfl, h1, h2⟩
    · exact ⟨(reducedEnds e).2, (reducedEnds e).1,
        (isLink_reducedGoldbergGraph_iff e _ _).mpr Sym2.eq_swap, h1, h2⟩

private theorem bool_xor_ite_two (x y : Bool) :
    (if x != y then (2 : ℤ) else 0) =
      (if y && !x then (2 : ℤ) else 0) + (if x && !y then (2 : ℤ) else 0) := by
  cases x <;> cases y <;> rfl

/-- Exact half-unit accounting (`2 * ∂(S)`) of all edge-cut charges in Step 1. -/
theorem two_mul_ncard_edgeCut_eq_sum_step1 {k : ℕ} {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hc : ReducedVertex.center ∈ S)
    (t : ZMod (2 * k + 1) → BlockType) (ht : ∀ j, HasBlockType b S j (t j)) :
    2 * (((reducedGoldbergGraph k).edgeCut S).ncard : ℤ) =
      ∑ i : ZMod (2 * k + 1),
        ((blockBaseCut (t i) : ℤ) +
          ((step1RecvLeft (t (i - 1)) (t i) : ℤ) +
            (step1RecvLeft (t (i + 1)).rev (t i).rev : ℤ))) := by
  classical
  let P : Finset (ReducedEdge k) :=
    Finset.univ.filter fun e : ReducedEdge k ↦ e ∈ (reducedGoldbergGraph k).edgeCut S
  have hP_set : (P : Set (ReducedEdge k)) = (reducedGoldbergGraph k).edgeCut S := by
    ext e; simp [P]
  have hnc_card : ((reducedGoldbergGraph k).edgeCut S).ncard = P.card := by
    rw [← hP_set, Set.ncard_coe_finset]
  have hcard_sum : (P.card : ℤ) =
      ∑ e : ReducedEdge k, if e ∈ (reducedGoldbergGraph k).edgeCut S then (1 : ℤ) else 0 := by
    dsimp only [P]
    rw [Finset.card_filter]
    push_cast
    rfl
  have htwo_sum : 2 * (((reducedGoldbergGraph k).edgeCut S).ncard : ℤ) =
      ∑ i : ZMod (2 * k + 1), ∑ es : ReducedEdgeSlot,
        if (es, i) ∈ (reducedGoldbergGraph k).edgeCut S then (2 : ℤ) else 0 := by
    rw [hnc_card, hcard_sum, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun es _ ↦ ?_
    split_ifs <;> ring
  have huniv : (Finset.univ : Finset ReducedEdgeSlot) =
      {.ab, .ba, .ae, .bc, .cd, .de, .cf, .eg, .fg, .gf, .dh} := by decide
  have hsum_slot : ∀ f : ReducedEdgeSlot → ℤ,
      (∑ es : ReducedEdgeSlot, f es) =
        f .ab + f .ba + f .ae + f .bc + f .cd + f .de +
          f .cf + f .eg + f .fg + f .gf + f .dh := fun f ↦ by
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    abel
  let inSBool : ReducedVertex k → Bool := fun v ↦ decide (v ∈ S)
  have h_inS : ∀ j s, inSBool (ReducedVertex.block s j) = (t j).inS s := fun j s ↦ by
    have hs := ((hasBlockType_def b S j (t j)).mp (ht j)).2.1 s
    dsimp only [inSBool]
    cases h : (t j).inS s
    · rw [decide_eq_false_iff_not]; intro hmem
      exact Bool.false_ne_true (h.symm.trans (hs.mp hmem))
    · rw [decide_eq_true_iff]; exact hs.mpr h
  have h_cut_edge : ∀ (e : ReducedEdge k),
      (if e ∈ (reducedGoldbergGraph k).edgeCut S then (2 : ℤ) else 0) =
        if inSBool (reducedEnds e).1 != inSBool (reducedEnds e).2 then 2 else 0 := by
    intro e
    have hiff : (e ∈ (reducedGoldbergGraph k).edgeCut S) ↔
        (inSBool (reducedEnds e).1 != inSBool (reducedEnds e).2) = true := by
      rw [mem_edgeCut_reducedGoldbergGraph_iff]
      dsimp only [inSBool]
      cases h1 : decide ((reducedEnds e).1 ∈ S) <;>
        cases h2 : decide ((reducedEnds e).2 ∈ S) <;>
        simp [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
        simp [h1, h2]
    by_cases hA : e ∈ (reducedGoldbergGraph k).edgeCut S
    · simp [hA, hiff.mp hA]
    · have hB : (inSBool (reducedEnds e).1 != inSBool (reducedEnds e).2) = false :=
        Bool.eq_false_iff.mpr fun hb ↦ hA (hiff.mpr hb)
      simp [hA, hB]
  have h_inner (i : ZMod (2 * k + 1)) :
      (∑ es : ReducedEdgeSlot,
        if (es, i) ∈ (reducedGoldbergGraph k).edgeCut S then (2 : ℤ) else 0) =
        (blockBaseCut (t i) : ℤ) +
          (step1RecvLeft (t i) (t (i + 1)) : ℤ) +
          (step1RecvLeft (t (i + 1)).rev (t i).rev : ℤ) := by
    rw [hsum_slot]
    simp_rw [h_cut_edge, reducedEnds_ab, reducedEnds_ba, reducedEnds_ae, reducedEnds_bc,
      reducedEnds_cd, reducedEnds_de, reducedEnds_cf, reducedEnds_eg, reducedEnds_fg,
      reducedEnds_gf, reducedEnds_dh, h_inS]
    have hdh : inSBool ReducedVertex.center = true := decide_eq_true hc
    rw [hdh]
    have hdh_ite : (if (t i).inS .d != true then (2 : ℤ) else 0) =
        if (t i).inS .d then 0 else 2 := by
      cases (t i).inS .d <;> rfl
    rw [hdh_ite, bool_xor_ite_two ((t i).inS .b) ((t (i + 1)).inS .a),
      bool_xor_ite_two ((t i).inS .g) ((t (i + 1)).inS .f)]
    rw [blockBaseCut_def, blockIntCut_eq, blockDhCut_def, step1RecvLeft_def, step1RecvLeft_def]
    simp only [BlockType.inS_rev, BlockSlot.rev_a, BlockSlot.rev_b, BlockSlot.rev_f,
      BlockSlot.rev_g]
    push_cast
    have hmul2 (c : Bool) : 2 * (if c then (1 : ℤ) else 0) = if c then 2 else 0 := by
      cases c <;> rfl
    have hdh2 (c : Bool) : 2 * (if c then (0 : ℤ) else 1) = if c then 0 else 2 := by
      cases c <;> rfl
    simp only [mul_add, hmul2, hdh2]
    ring
  rw [htwo_sum]
  simp_rw [h_inner]
  have hshift :
      (∑ i : ZMod (2 * k + 1), (step1RecvLeft (t i) (t (i + 1)) : ℤ)) =
        ∑ i : ZMod (2 * k + 1), (step1RecvLeft (t (i - 1)) (t i) : ℤ) := by
    have heq := sum_zmod_sub_one (k := k) (fun i ↦ (step1RecvLeft (t i) (t (i + 1)) : ℤ))
    refine heq.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [sub_add_cancel]
  simp only [Finset.sum_add_distrib]
  linarith

/-- Step-2 net charge transfers cancel over the cyclic block ring `ZMod (2k + 1)`. -/
theorem sum_step2_net_eq_zero {k : ℕ} (t : ZMod (2 * k + 1) → BlockType) :
    (∑ i : ZMod (2 * k + 1),
      ((step2SendRight (t (i - 1)) : ℤ) + (step2SendLeft (t (i + 1)) : ℤ) -
        (step2SendLeft (t i) : ℤ) - (step2SendRight (t i) : ℤ))) = 0 := by
  have hR := sum_zmod_sub_one (k := k) (fun i ↦ (step2SendRight (t i) : ℤ))
  have hL := sum_zmod_add_one (k := k) (fun i ↦ (step2SendLeft (t i) : ℤ))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Step-3 net charge transfers cancel over the cyclic block ring `ZMod (2k + 1)`. -/
theorem sum_step3_net_eq_zero {k : ℕ} (t : ZMod (2 * k + 1) → BlockType) :
    (∑ i : ZMod (2 * k + 1),
      ((step3RightOut (t (i - 3)) (t (i - 2)) (t (i - 1)) -
          step3RightOut (t (i - 2)) (t (i - 1)) (t i)) +
        (step3LeftOut (t (i + 1)) (t (i + 2)) (t (i + 3)) -
          step3LeftOut (t i) (t (i + 1)) (t (i + 2))))) = 0 := by
  let gR : ZMod (2 * k + 1) → ℤ := fun i ↦ step3RightOut (t (i - 2)) (t (i - 1)) (t i)
  let gL : ZMod (2 * k + 1) → ℤ := fun i ↦ step3LeftOut (t i) (t (i + 1)) (t (i + 2))
  have hR_eq : ∀ i : ZMod (2 * k + 1),
      step3RightOut (t (i - 3)) (t (i - 2)) (t (i - 1)) = gR (i - 1) := fun i ↦ by
    dsimp only [gR]
    have h1 : (i - 1 : ZMod (2 * k + 1)) - 2 = i - 3 := by ring
    have h2 : (i - 1 : ZMod (2 * k + 1)) - 1 = i - 2 := by ring
    rw [h1, h2]
  have hL_eq : ∀ i : ZMod (2 * k + 1),
      step3LeftOut (t (i + 1)) (t (i + 2)) (t (i + 3)) = gL (i + 1) := fun i ↦ by
    dsimp only [gL]
    have h1 : (i + 1 : ZMod (2 * k + 1)) + 1 = i + 2 := by ring
    have h2 : (i + 1 : ZMod (2 * k + 1)) + 2 = i + 3 := by ring
    rw [h1, h2]
  simp_rw [hR_eq, hL_eq]
  have hR := sum_zmod_sub_one (k := k) gR
  have hL := sum_zmod_add_one (k := k) gL
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private theorem sum_ite_six_le_of_unique {ι : Type*} [Fintype ι]
    (p : ι → Bool) (hp : ∀ i j, p i = true → p j = true → i = j) :
    (∑ i : ι, if p i then (6 : ℤ) else 0) ≤ 6 := by
  classical
  by_cases hex : ∃ i₀ : ι, p i₀ = true
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsingle : ∀ i ∈ (Finset.univ : Finset ι),
        (if p i then (6 : ℤ) else 0) = if i = i₀ then 6 else 0 := fun i _ ↦ by
      by_cases hij : i = i₀
      · subst hij; simp [hi₀]
      · have hpf : p i = false := Bool.eq_false_iff.mpr fun hpi ↦ hij (hp i i₀ hpi hi₀)
        simp [hij, hpf]
    rw [Finset.sum_congr rfl hsingle]
    simp
  · push Not at hex
    have hzero : ∀ i ∈ (Finset.univ : Finset ι), (if p i then (6 : ℤ) else 0) = 0 := fun i _ ↦ by
      have hpf : p i = false := Bool.eq_false_iff.mpr (hex i)
      simp [hpf]
    rw [Finset.sum_congr rfl hzero]
    norm_num

/-- Total right-boundary bonus across all blocks is at most `6` (`3` in unit charges). -/
theorem sum_isRbPair_le_six {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (t : ZMod (2 * k + 1) → BlockType) (ht : ∀ j, HasBlockType b S j (t j)) :
    (∑ i : ZMod (2 * k + 1), if isRbPair (t (i - 1)) (t i) then (6 : ℤ) else 0) ≤ 6 := by
  obtain ⟨hb, _, hS_cut, hS_eq, hcenter, hS_conn, hS_max⟩ := (isOptimalMaximalCut_def b S).mp hcut
  have hcompl := connected_compl_of_maximal_optimal_cut hb hS_cut hS_eq hcenter hS_conn hS_max
  refine sum_ite_six_le_of_unique (fun i ↦ isRbPair (t (i - 1)) (t i)) fun i j hi hj ↦ ?_
  exact rightBoundary_unique hk hcenter hcompl
    (isRightBoundary_of_isRbPair hk (ht (i - 1)) (ht i) hi)
    (isRightBoundary_of_isRbPair hk (ht (j - 1)) (ht j) hj)

/-- Total left-boundary bonus across all blocks is at most `6` (`3` in unit charges). -/
theorem sum_isLbPair_le_six {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (t : ZMod (2 * k + 1) → BlockType) (ht : ∀ j, HasBlockType b S j (t j)) :
    (∑ i : ZMod (2 * k + 1), if isLbPair (t i) (t (i + 1)) then (6 : ℤ) else 0) ≤ 6 := by
  obtain ⟨hb, _, hS_cut, hS_eq, hcenter, hS_conn, hS_max⟩ := (isOptimalMaximalCut_def b S).mp hcut
  have hcompl := connected_compl_of_maximal_optimal_cut hb hS_cut hS_eq hcenter hS_conn hS_max
  refine sum_ite_six_le_of_unique (fun i ↦ isLbPair (t i) (t (i + 1))) fun i j hi hj ↦ ?_
  exact leftBoundary_unique hk hcenter hcompl
    (isLeftBoundary_of_isLbPair hk (ht i) (ht (i + 1)) hi)
    (isLeftBoundary_of_isLbPair hk (ht j) (ht (j + 1)) hj)

end DischargingSums

/-! ### Global Contradiction and Main Theorem (`φ(G_{2k+1}) = 4 + 1 / (k + 1)`) -/

section MainTheorem

/-- No orientable balanced valuation `b` on `H_{2k+1}` (`k ≥ 1`) satisfies
`φ(b) < 4 + 1 / (k + 1)`. -/
theorem not_exists_valuationFlowNumber_lt_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1)) :
    False := by
  obtain ⟨b', S, hb', hval_eq, hS_cut, hS_eq, hc, hS_conn, hS_large, hS_max⟩ :=
    exists_optimal_cut_maximal_connected hk hb hval
  have hcut : IsOptimalMaximalCut b' S :=
    (isOptimalMaximalCut_def b' S).mpr ⟨hb', hval_eq ▸ hval, hS_cut, hS_eq, hc, hS_conn, hS_max⟩
  let t : ZMod (2 * k + 1) → BlockType :=
    fun j ↦ Classical.choose (exists_survivingBlockType hk hcut j)
  have htD : ∀ j, (t j).basic ≠ .D3 :=
    fun j ↦ (Classical.choose_spec (exists_survivingBlockType hk hcut j)).1
  have ht : ∀ j, HasBlockType b' S j (t j) :=
    fun j ↦ (Classical.choose_spec (exists_survivingBlockType hk hcut j)).2
  have hsum_le :
      (∑ i : ZMod (2 * k + 1),
        ((blockBaseCut (t i) : ℤ) +
          ((step1RecvLeft (t (i - 1)) (t i) : ℤ) +
            (step1RecvLeft (t (i + 1)).rev (t i).rev : ℤ)) +
          ((step2SendRight (t (i - 1)) : ℤ) + (step2SendLeft (t (i + 1)) : ℤ) -
            (step2SendLeft (t i) : ℤ) - (step2SendRight (t i) : ℤ)) +
          (step3RightOut (t (i - 3)) (t (i - 2)) (t (i - 1)) -
            step3RightOut (t (i - 2)) (t (i - 1)) (t i)) +
          (step3LeftOut (t (i + 1)) (t (i + 2)) (t (i + 3)) -
            step3LeftOut (t i) (t (i + 1)) (t (i + 2))))) ≤
        ∑ i : ZMod (2 * k + 1),
          (4 + (if isRbPair (t (i - 1)) (t i) then (6 : ℤ) else 0) +
            (if isLbPair (t i) (t (i + 1)) then (6 : ℤ) else 0)) :=
    Finset.sum_le_sum fun i _ ↦ block_finalHalfCharge_le hk hcut t htD ht i
  have hstep1 := two_mul_ncard_edgeCut_eq_sum_step1 hc t ht
  have hstep2 := sum_step2_net_eq_zero t
  have hstep3 := sum_step3_net_eq_zero t
  have hrb := sum_isRbPair_le_six hk hcut t ht
  have hlb := sum_isLbPair_le_six hk hcut t ht
  have hcard : (∑ _i : ZMod (2 * k + 1), (4 : ℤ)) = 8 * (k : ℤ) + 4 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  simp only [Finset.sum_add_distrib] at hsum_le hstep1 hstep3
  have h_upper : 2 * (((reducedGoldbergGraph k).edgeCut S).ncard : ℤ) ≤ 8 * (k : ℤ) + 16 := by
    linarith
  have h_lower : 8 * (k : ℤ) + 18 ≤ 2 * (((reducedGoldbergGraph k).edgeCut S).ncard : ℤ) := by
    have hS_int : (4 : ℤ) * (k : ℤ) + 9 ≤ (((reducedGoldbergGraph k).edgeCut S).ncard : ℤ) := by
      exact_mod_cast hS_large
    linarith
  omega

/-- **Lower bound on `H_{2k+1}` (`goldberg.tex:80`)**: `4 + 1 / (k + 1) ≤ φ(H_{2k+1})` for all
`k ≥ 1`. -/
theorem four_add_one_div_succ_le_circularFlowNumber_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k) :
    4 + 1 / ((k : ℝ) + 1) ≤ (reducedGoldbergGraph k).circularFlowNumber := by
  obtain ⟨b, hb, hval⟩ :=
    Graph.exists_valuationFlowNumber_eq_circularFlowNumber (bridgeless_reducedGoldbergGraph hk)
  rw [← hval]
  by_contra hlt
  push Not at hlt
  exact not_exists_valuationFlowNumber_lt_reducedGoldbergGraph hk hb hlt

/-- **Reduced Goldberg graph theorem (`goldberg.tex:80`)**: `φ(H_{2k+1}) = 4 + 1 / (k + 1)` for
every `k ≥ 1`. -/
theorem circularFlowNumber_reducedGoldbergGraph_eq {k : ℕ} (hk : 1 ≤ k) :
    (reducedGoldbergGraph k).circularFlowNumber = 4 + 1 / ((k : ℝ) + 1) := by
  have hge := four_add_one_div_succ_le_circularFlowNumber_reducedGoldbergGraph hk
  have hle :=
    Graph.circularFlowNumber_le_of_hasCircularFlow (hasCircularFlow_reducedGoldbergGraph hk)
  exact le_antisymm hle hge

/-- **Main Theorem (`goldberg.tex:44, 78-80`)**: the circular flow number of every Goldberg
snark `G_{2k+1}` (`k ≥ 1`) equals `4 + 1 / (k + 1)`. -/
theorem circularFlowNumber_goldbergSnark_eq {k : ℕ} (hk : 1 ≤ k) :
    (goldbergSnark k).circularFlowNumber = 4 + 1 / ((k : ℝ) + 1) := by
  have hge := four_add_one_div_succ_le_circularFlowNumber_reducedGoldbergGraph hk
  have hmid := circularFlowNumber_reducedGoldbergGraph_le_goldbergSnark
    ⟨_, hasCircularFlow_goldbergSnark hk⟩
  have hle := circularFlowNumber_goldbergSnark_le hk
  exact le_antisymm hle (hge.trans hmid)

/-- Concrete positive witness (`k = 1`): `G_3` admits a circular nowhere-zero `9 / 2`-flow and has
exact circular flow number `9 / 2`. -/
theorem circularFlowNumber_goldbergSnark_one :
    (goldbergSnark 1).HasCircularFlow (9 / 2) ∧
      (goldbergSnark 1).circularFlowNumber = 9 / 2 := by
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  have hflow := hasCircularFlow_goldbergSnark h1
  have heq := circularFlowNumber_goldbergSnark_eq h1
  norm_num at hflow heq
  exact ⟨hflow, heq⟩

end MainTheorem

end Papers.arxiv_2109_02921
