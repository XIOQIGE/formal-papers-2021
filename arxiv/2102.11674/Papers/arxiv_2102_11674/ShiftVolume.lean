module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RectangleHittingSet
public import Papers.arxiv_2102_11674.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic-Shift Extension Volume, Threshold Sufficiency, and Expander Hitting Sets

This module formalizes the sequential cyclic-shift volume bounds, `ε`-good threshold sufficiency
(together with the literal-exponent counterexample), and the expander-walk rectangle hitting-set
bridge from Jakub Kozik, *"Improving Gebauer's construction of 3-chromatic hypergraphs with few
edges"* (`arXiv:2102.11674v1`, `constructivePropB.arXiv.tex`, Sections 3.1–3.2 and Appendix A).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section 3.1 (`constructivePropB.arXiv.tex`, lines 379–405) & Appendix A (lines 742–764):
  average intersection identity `expected_card_cyclicShift_inter`, strict-inequality probability
  bound `nextShiftVolume_prob_gt`, shift-count lower bounds `nextShiftVolume_card`,
  `nextShiftVolume_card_right`, `nextShiftVolume_card_half`, `nextShiftVolume_card_half_right`,
  prefix restriction `rowPrefixColoring`, sequential volume bound
  `card_epsGoodShifts_prefix_ge`, full-matrix count `card_epsGoodShifts_ge`, and normalized volume
  bound `rectVolume_epsGoodShifts_ge`.
* Section 3.1 (`constructivePropB.arXiv.tex`, lines 359–367): exponential estimate
  `one_sub_inv_pow_pred_ge_exp_neg_one`, threshold sufficiency `epsGoodThreshold_ge_of_s_ge` and
  `card_monoCols_ge_of_isEpsGoodShift`, and the `2 × 44` counterexample
  `literalEpsGoodThreshold_counterexample` to the unadjusted exponent on line 359.
* Section 3.2 (`constructivePropB.arXiv.tex`, lines 422–487): bridges from
  `PaperLib.Combinatorics.SpectralGraph.RectangleHittingSet` to `ZMod m` and `Fin m`
  (`llsz_hitting_zmod`, `llsz_walkSubseqSet_card_zmod`, `cor_hittingSet_explicit`,
  `cor_hittingSet_explicit_fin`, `cor_hittingSet_zmod`, `cor_hittingSet_fin`).

## Formalization notes

See `Papers/arxiv-2102.11674/README.md` (Formalization Notes). In Section 3.1
(`constructivePropB.arXiv.tex`, line 359), an `ε`-good prefix of length `i` is
written literally with threshold `s * ((1 - ε) / 2) ^ i`, whereas lines 360–365 deduce
`s * (1 - ε) ^ (t - 1) / 2 ^ t` red columns (`≥ k / t` when `s ≥ e * (k / t) * 2 ^ t` and
`ε = 1 / t`). `literalEpsGoodThreshold_counterexample` constructs a red-dominated `2 × 44`
coloring and shift `σ` with `e * 4 * 2 ^ 2 ≤ 44` satisfying `IsLiteralEpsGoodShift C (1 / 2) σ`
but having only `3 < 4` red columns (`¬ IsEpsGoodShift C (1 / 2) σ`).
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

section NextShiftVolume

/-- Average intersection identity: summing `#(cyclicShift A x ∩ B)` over all cyclic shifts
`x : ZMod s` yields `#A * #B`. -/
theorem expected_card_cyclicShift_inter {s : ℕ} [NeZero s] (A B : Finset (ZMod s)) :
    ∑ x : ZMod s, #(cyclicShift A x ∩ B) = #A * #B := by
  have hterm : ∀ x : ZMod s,
      #(cyclicShift A x ∩ B) = ∑ b ∈ B, if b - x ∈ A then 1 else 0 := fun x ↦ by
    have hfilt : cyclicShift A x ∩ B = B.filter (fun b ↦ b - x ∈ A) := by
      ext b; simp [and_comm]
    rw [hfilt, Finset.card_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ b : ZMod s,
      (∑ x : ZMod s, if b - x ∈ A then 1 else 0) = #A := fun b ↦ by
    have hsub : (∑ x : ZMod s, if b - x ∈ A then 1 else 0) =
        ∑ y : ZMod s, if y ∈ A then 1 else 0 :=
      Equiv.sum_comp (Equiv.subLeft b) (fun y : ZMod s ↦ if y ∈ A then 1 else 0)
    rw [hsub]
    simp
  simp_rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma one_sub_one_sub_mul_pos {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (B : Finset (ZMod s)) :
    0 < 1 - (1 - ε) * ((#B : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hα_le : (#B : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]
    exact_mod_cast (show #B ≤ s by simpa [ZMod.card s] using Finset.card_le_univ B)
  have hmul_le : (1 - ε) * ((#B : ℝ) / (s : ℝ)) ≤ (1 - ε) * 1 :=
    mul_le_mul_of_nonneg_left hα_le (by linarith)
  linarith

/-- Strict-inequality probability lower bound for cyclic-shift intersection size when `A` is
nonempty. -/
theorem nextShiftVolume_prob_gt {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : Finset (ZMod s)} (hA : A.Nonempty) (B : Finset (ZMod s)) :
    let α : ℝ := (#B : ℝ) / (s : ℝ)
    ε * α / (1 - (1 - ε) * α) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ)) : ℝ) / (s : ℝ) := by
  classical
  dsimp only
  set α : ℝ := (#B : ℝ) / (s : ℝ)
  set G : Finset (ZMod s) :=
    Finset.univ.filter fun x : ZMod s ↦ (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hden_pos : 0 < 1 - (1 - ε) * α := one_sub_one_sub_mul_pos hε0 hε1 B
  have hsum_eq : ∑ x : ZMod s, (#(cyclicShift A x ∩ B) : ℝ) = α * (#A : ℝ) * (s : ℝ) := by
    have hnat : (∑ x : ZMod s, (#(cyclicShift A x ∩ B) : ℝ)) = (#A : ℝ) * (#B : ℝ) := by
      exact_mod_cast expected_card_cyclicShift_inter A B
    rw [hnat]
    dsimp [α]
    field_simp
  have hG_le : ∑ x ∈ G, (#(cyclicShift A x ∩ B) : ℝ) ≤ (#G : ℝ) * (#A : ℝ) := by
    calc ∑ x ∈ G, (#(cyclicShift A x ∩ B) : ℝ)
        ≤ ∑ _x ∈ G, (#A : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          have hle : #(cyclicShift A x ∩ B) ≤ #A := by
            have hsub : cyclicShift A x ∩ B ⊆ cyclicShift A x := Finset.inter_subset_left
            simpa [card_cyclicShift] using Finset.card_le_card hsub
          exact_mod_cast hle
      _ = (#G : ℝ) * (#A : ℝ) := by simp
  let Gc : Finset (ZMod s) :=
    Finset.univ.filter fun x : ZMod s ↦ ¬ ((1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ))
  have hGc_card : (#Gc : ℝ) = (s : ℝ) - (#G : ℝ) := by
    have hnat : #G + #Gc = s := by
      simpa [G, Gc, ZMod.card s] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ZMod s)))
        (p := fun x : ZMod s ↦ (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ))
    have hR : (#G : ℝ) + (#Gc : ℝ) = (s : ℝ) := by exact_mod_cast hnat
    linarith
  have hGc_le : ∑ x ∈ Gc, (#(cyclicShift A x ∩ B) : ℝ) ≤
      ((s : ℝ) - (#G : ℝ)) * ((1 - ε) * α * (#A : ℝ)) := by
    calc ∑ x ∈ Gc, (#(cyclicShift A x ∩ B) : ℝ)
        ≤ ∑ _x ∈ Gc, (1 - ε) * α * (#A : ℝ) := Finset.sum_le_sum fun x hx ↦ by
          have hnot := (Finset.mem_filter.mp hx).2
          exact not_lt.mp hnot
      _ = (#Gc : ℝ) * ((1 - ε) * α * (#A : ℝ)) := by simp
      _ = ((s : ℝ) - (#G : ℝ)) * ((1 - ε) * α * (#A : ℝ)) := by rw [hGc_card]
  have hsplit : ∑ x : ZMod s, (#(cyclicShift A x ∩ B) : ℝ) =
      ∑ x ∈ G, (#(cyclicShift A x ∩ B) : ℝ) + ∑ x ∈ Gc, (#(cyclicShift A x ∩ B) : ℝ) := by
    simpa [G, Gc] using (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (ZMod s)))
      (p := fun x : ZMod s ↦ (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ))
      (f := fun x : ZMod s ↦ (#(cyclicShift A x ∩ B) : ℝ))).symm
  have hcomb : α * (#A : ℝ) * (s : ℝ) ≤
      (#G : ℝ) * (#A : ℝ) + ((s : ℝ) - (#G : ℝ)) * ((1 - ε) * α * (#A : ℝ)) := by
    linarith
  have hcancel : (ε * α * (s : ℝ) - (#G : ℝ) * (1 - (1 - ε) * α)) * (#A : ℝ) ≤ 0 := by
    linarith
  have hle0 : ε * α * (s : ℝ) - (#G : ℝ) * (1 - (1 - ε) * α) ≤ 0 :=
    nonpos_of_mul_nonpos_left hcancel hA_pos
  have hfinal : ε * α * (s : ℝ) ≤ (#G : ℝ) * (1 - (1 - ε) * α) := by linarith
  rw [div_le_div_iff₀ hden_pos hs_pos]
  linarith

/-- Cyclic-shift extension count lower bound: for `0 < ε < 1` and `A, B ⊆ ZMod s` with
`α = #B / s`, at least `(ε / (1 - (1 - ε) * α)) * α * s` shifts `x` satisfy
`(1 - ε) * α * #A ≤ #(cyclicShift A x ∩ B)`. -/
theorem nextShiftVolume_card {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A B : Finset (ZMod s)) :
    let α : ℝ := (#B : ℝ) / (s : ℝ)
    (ε / (1 - (1 - ε) * α)) * α * (s : ℝ) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * α * (#A : ℝ) ≤ (#(cyclicShift A x ∩ B) : ℝ)) : ℝ) := by
  dsimp only
  set α : ℝ := (#B : ℝ) / (s : ℝ)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hden_pos : 0 < 1 - (1 - ε) * α := one_sub_one_sub_mul_pos hε0 hε1 B
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have huniv : (Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * α * (#(∅ : Finset (ZMod s)) : ℝ) ≤
          (#(cyclicShift ∅ x ∩ B) : ℝ)) = Finset.univ := by
      ext x; simp
    rw [huniv, Finset.card_univ, ZMod.card s]
    have hα_le : α ≤ 1 := by
      dsimp [α]; rw [div_le_one hs_pos]
      exact_mod_cast (show #B ≤ s by simpa [ZMod.card s] using Finset.card_le_univ B)
    have hfrac_le : (ε / (1 - (1 - ε) * α)) * α ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hden_pos]
      linarith
    nlinarith
  · have hprob := nextShiftVolume_prob_gt hε0 hε1 hA B
    dsimp only at hprob
    have hcard_mul : (ε / (1 - (1 - ε) * α)) * α * (s : ℝ) ≤
        (#(Finset.univ.filter fun x : ZMod s ↦
          (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ)) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hprob hs_pos.le
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      rw [div_mul_cancel₀ _ hs_ne] at h1
      rw [show (ε / (1 - (1 - ε) * α)) * α * (s : ℝ) =
        ε * α / (1 - (1 - ε) * α) * (s : ℝ) by ring]
      exact h1
    have hsub : (Finset.univ.filter fun x : ZMod s ↦
          (1 - ε) * α * (#A : ℝ) < (#(cyclicShift A x ∩ B) : ℝ)) ⊆
        Finset.univ.filter fun x : ZMod s ↦
          (1 - ε) * α * (#A : ℝ) ≤ (#(cyclicShift A x ∩ B) : ℝ) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.le⟩
    exact hcard_mul.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Right-shift counterpart of `nextShiftVolume_card` bounding shifts `x` with
`(1 - ε) * α * #A ≤ #(A ∩ cyclicShift B x)`. -/
theorem nextShiftVolume_card_right {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A B : Finset (ZMod s)) :
    let α : ℝ := (#B : ℝ) / (s : ℝ)
    (ε / (1 - (1 - ε) * α)) * α * (s : ℝ) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * α * (#A : ℝ) ≤ (#(A ∩ cyclicShift B x) : ℝ)) : ℝ) := by
  dsimp only
  set α : ℝ := (#B : ℝ) / (s : ℝ)
  let G_left := Finset.univ.filter fun x : ZMod s ↦
    (1 - ε) * α * (#A : ℝ) ≤ (#(cyclicShift A x ∩ B) : ℝ)
  let G_right := Finset.univ.filter fun x : ZMod s ↦
    (1 - ε) * α * (#A : ℝ) ≤ (#(A ∩ cyclicShift B x) : ℝ)
  have hmap : G_left.map (Equiv.neg (ZMod s)).toEmbedding = G_right := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply, G_left, G_right,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [card_cyclicShift_inter_eq A B y] using hy
    · intro hx
      refine ⟨-x, ?_, neg_neg x⟩
      simpa [card_cyclicShift_inter_eq A B (-x)] using hx
  have hcard : #G_left = #G_right := by rw [← hmap, Finset.card_map]
  have hbase := nextShiftVolume_card hε0 hε1 A B
  dsimp only at hbase
  change (ε / (1 - (1 - ε) * α)) * α * (s : ℝ) ≤ (#G_right : ℝ)
  rw [← hcard]
  exact hbase

private lemma one_half_le_card_div {s : ℕ} [NeZero s] {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    1 / 2 ≤ (#B : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  rw [div_le_div_iff₀ (by norm_num) hs_pos]
  exact_mod_cast (show 1 * s ≤ #B * 2 by omega)

private lemma div_one_add_le_nextShiftVolume_factor {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    ε / (1 + ε) ≤ (ε / (1 - (1 - ε) * ((#B : ℝ) / (s : ℝ)))) * ((#B : ℝ) / (s : ℝ)) := by
  have hden_pos : 0 < 1 - (1 - ε) * ((#B : ℝ) / (s : ℝ)) := one_sub_one_sub_mul_pos hε0 hε1 B
  have hhalf_le := one_half_le_card_div hB
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hden_pos]
  nlinarith

/-- Half-density specialization of `nextShiftVolume_card` when `s ≤ 2 * #B`. -/
theorem nextShiftVolume_card_half {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : Finset (ZMod s)) {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    (ε / (1 + ε)) * (s : ℝ) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(cyclicShift A x ∩ B) : ℝ)) : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hhalf_le := one_half_le_card_div hB
  have hbase := nextShiftVolume_card hε0 hε1 A B
  dsimp only at hbase
  have hfac := mul_le_mul_of_nonneg_right
    (div_one_add_le_nextShiftVolume_factor hε0 hε1 hB) hs_pos.le
  have hsub : (Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#B : ℝ) / (s : ℝ)) * (#A : ℝ) ≤ (#(cyclicShift A x ∩ B) : ℝ)) ⊆
      Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(cyclicShift A x ∩ B) : ℝ) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, le_trans ?_ hx.2⟩
    have h1 : (1 - ε) * ((#A : ℝ) / 2) = (1 - ε) * (1 / 2) * (#A : ℝ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf_le (by linarith)) (Nat.cast_nonneg _)
  exact (hfac.trans hbase).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Scaled `(2 * ε / (1 + ε)) * (s / 2)` form of `nextShiftVolume_card_half`. -/
theorem nextShiftVolume_card_half_scaled {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : Finset (ZMod s)) {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    (2 * ε / (1 + ε)) * ((s : ℝ) / 2) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(cyclicShift A x ∩ B) : ℝ)) : ℝ) := by
  rw [show (2 * ε / (1 + ε)) * ((s : ℝ) / 2) = (ε / (1 + ε)) * (s : ℝ) by ring]
  exact nextShiftVolume_card_half hε0 hε1 A hB

/-- Right-shift half-density specialization of `nextShiftVolume_card_right` when `s ≤ 2 * #B`. -/
theorem nextShiftVolume_card_half_right {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : Finset (ZMod s)) {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    (ε / (1 + ε)) * (s : ℝ) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(A ∩ cyclicShift B x) : ℝ)) : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hhalf_le := one_half_le_card_div hB
  have hbase := nextShiftVolume_card_right hε0 hε1 A B
  dsimp only at hbase
  have hfac := mul_le_mul_of_nonneg_right
    (div_one_add_le_nextShiftVolume_factor hε0 hε1 hB) hs_pos.le
  have hsub : (Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#B : ℝ) / (s : ℝ)) * (#A : ℝ) ≤ (#(A ∩ cyclicShift B x) : ℝ)) ⊆
      Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(A ∩ cyclicShift B x) : ℝ) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, le_trans ?_ hx.2⟩
    have h1 : (1 - ε) * ((#A : ℝ) / 2) = (1 - ε) * (1 / 2) * (#A : ℝ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf_le (by linarith)) (Nat.cast_nonneg _)
  exact (hfac.trans hbase).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Scaled `(2 * ε / (1 + ε)) * (s / 2)` form of `nextShiftVolume_card_half_right`. -/
theorem nextShiftVolume_card_half_right_scaled {s : ℕ} [NeZero s] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (A : Finset (ZMod s)) {B : Finset (ZMod s)} (hB : s ≤ 2 * #B) :
    (2 * ε / (1 + ε)) * ((s : ℝ) / 2) ≤
      (#(Finset.univ.filter fun x : ZMod s ↦
        (1 - ε) * ((#A : ℝ) / 2) ≤ (#(A ∩ cyclicShift B x) : ℝ)) : ℝ) := by
  rw [show (2 * ε / (1 + ε)) * ((s : ℝ) / 2) = (ε / (1 + ε)) * (s : ℝ) by ring]
  exact nextShiftVolume_card_half_right hε0 hε1 A hB

end NextShiftVolume

section PrefixEpsGoodVolume

/-- Restriction of a `t × s` submatrix coloring `C` to its first `j ≤ t` rows. -/
def rowPrefixColoring {t s : ℕ} (C : SubmatrixVertex t s → Bool) (j : ℕ) (hj : j ≤ t) :
    SubmatrixVertex j s → Bool :=
  fun p ↦ C (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 hj⟩, p.2)

/-- Definitional unfolding of `rowPrefixColoring`. -/
theorem rowPrefixColoring_def {t s : ℕ} (C : SubmatrixVertex t s → Bool) (j : ℕ) (hj : j ≤ t) :
    rowPrefixColoring C j hj = fun p ↦ C (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 hj⟩, p.2) := by
  rfl

/-- Evaluation of `rowPrefixColoring` on a `j × s` submatrix vertex. -/
@[simp, grind =] theorem rowPrefixColoring_apply {t s : ℕ} (C : SubmatrixVertex t s → Bool)
    (j : ℕ) (hj : j ≤ t) (p : SubmatrixVertex j s) :
    rowPrefixColoring C j hj p = C (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 hj⟩, p.2) := by
  rfl

/-- Restricting a `t × s` coloring to all `t` rows returns `C` itself. -/
@[simp] theorem rowPrefixColoring_self {t s : ℕ} (C : SubmatrixVertex t s → Bool) :
    rowPrefixColoring C t le_rfl = C := by
  ext p
  simp

/-- Column sets of color `b` in row `i` of `rowPrefixColoring C j hj` agree with row `i.1` of
`C`. -/
@[simp] theorem rowColorCols_rowPrefixColoring {t s : ℕ} [NeZero s]
    (C : SubmatrixVertex t s → Bool) (j : ℕ) (hj : j ≤ t) (b : Bool) (i : Fin j) :
    rowColorCols (rowPrefixColoring C j hj) b i =
      rowColorCols C b ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩ := by
  ext y; simp

/-- Every row prefix of a red-dominated coloring remains red-dominated. -/
theorem isRedDominated_rowPrefixColoring {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    (hC : IsRedDominated C) (j : ℕ) (hj : j ≤ t) :
    IsRedDominated (rowPrefixColoring C j hj) := by
  rw [isRedDominated_iff, isConsistentlyDominatedBy_iff] at hC ⊢
  intro i
  rw [isRowDominating_iff, rowColorCols_rowPrefixColoring]
  exact (isRowDominating_iff.mp (hC ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩))

/-- Inductive prefix lower bound: for any red-dominated coloring `C`, `0 < ε < 1`, and
`1 ≤ j ≤ t`, the `j`-row prefix admits at least `(ε / (1 + ε) * s) ^ j` `ε`-good shift
sequences. -/
theorem card_epsGoodShifts_prefix_ge {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    (hC : IsRedDominated C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hjt : j ≤ t),
      ((ε / (1 + ε)) * (s : ℝ)) ^ j ≤ (#(epsGoodShifts (rowPrefixColoring C j hjt) ε) : ℝ)
  | 0, hj1, _ => by omega
  | 1, _, h1t => by
      let C₁ := rowPrefixColoring C 1 h1t
      have hC₁ : IsRedDominated C₁ := isRedDominated_rowPrefixColoring hC 1 h1t
      have hdom0 : (s : ℝ) / 2 ≤ (#(rowColorCols C₁ true 0) : ℝ) :=
        isRowDominating_iff_real.mp
          ((isConsistentlyDominatedBy_iff.mp (isRedDominated_iff.mp hC₁)) 0)
      have hall : epsGoodShifts C₁ ε = Finset.univ := by
        ext σ
        simp only [mem_epsGoodShifts_iff, Finset.mem_univ, iff_true, isEpsGoodShift_iff,
          epsGoodThreshold_one]
        have hmono : monoCols C₁ true σ = cyclicShift (rowColorCols C₁ true 0) (σ 0) := by
          ext y
          simp [Fin.forall_fin_one]
        rw [hmono, card_cyclicShift]
        exact hdom0
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card s, pow_one,
        pow_one]
      have hfrac : ε / (1 + ε) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      nlinarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
  | j + 2, _, hjp => by
      have hj_le : j + 1 ≤ t := Nat.le_of_succ_le hjp
      have ih := card_epsGoodShifts_prefix_ge hC hε0 hε1 (j := j + 1) (by omega) hj_le
      set C_prev := rowPrefixColoring C (j + 1) hj_le
      set C_next := rowPrefixColoring C (j + 2) hjp
      have hC_next : IsRedDominated C_next := isRedDominated_rowPrefixColoring hC (j + 2) hjp
      let B : Finset (ZMod s) := rowColorCols C_next true (Fin.last (j + 1))
      have hB : s ≤ 2 * #B := isRowDominating_iff.mp
        ((isConsistentlyDominatedBy_iff.mp (isRedDominated_iff.mp hC_next)) (Fin.last (j + 1)))
      let goodNext : (Fin (j + 1) → ZMod s) → Finset (ZMod s) := fun σ' ↦
        Finset.univ.filter fun x : ZMod s ↦
          (1 - ε) * ((#(monoCols C_prev true σ') : ℝ) / 2) ≤
            (#(monoCols C_prev true σ' ∩ cyclicShift B x) : ℝ)
      let P := (epsGoodShifts C_prev ε).sigma goodNext
      let step : (Σ _ : Fin (j + 1) → ZMod s, ZMod s) → (Fin (j + 2) → ZMod s) :=
        fun p ↦ Fin.snoc p.1 p.2
      have hstep_inj : Function.Injective step := fun ⟨σ₁, x₁⟩ ⟨σ₂, x₂⟩ hEq ↦ by
        have hσ : σ₁ = σ₂ := funext fun i ↦ by
          have := congr_fun hEq i.castSucc
          simpa [step, Fin.snoc_castSucc] using this
        have hx : x₁ = x₂ := by
          have := congr_fun hEq (Fin.last (j + 1))
          simpa [step, Fin.snoc_last] using this
        subst hσ; subst hx; rfl
      have hsub : P.image step ⊆ epsGoodShifts C_next ε := by
        intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨⟨σ', x⟩, hp, rfl⟩
        rcases Finset.mem_sigma.mp hp with ⟨hσ', hx⟩
        have hσ'_good : epsGoodThreshold s ε (j + 1) ≤ (#(monoCols C_prev true σ') : ℝ) :=
          isEpsGoodShift_iff.mp (mem_epsGoodShifts_iff.mp hσ')
        have hx_good : (1 - ε) * ((#(monoCols C_prev true σ') : ℝ) / 2) ≤
            (#(monoCols C_prev true σ' ∩ cyclicShift B x) : ℝ) :=
          (Finset.mem_filter.mp hx).2
        have hC_restr :
            (fun p : SubmatrixVertex (j + 1) s ↦ C_next (p.1.castSucc, p.2)) = C_prev := by
          ext p; rfl
        have hσ_restr : (fun i : Fin (j + 1) ↦ step ⟨σ', x⟩ i.castSucc) = σ' := by
          funext i; simp [step]
        have hmono_eq : monoCols C_next true (step ⟨σ', x⟩) =
            monoCols C_prev true σ' ∩ cyclicShift B x := by
          rw [monoCols_succ, hC_restr, hσ_restr]
          simp [step, B]
        rw [mem_epsGoodShifts_iff, isEpsGoodShift_iff, epsGoodThreshold_succ (by omega),
          hmono_eq]
        have hthresh : ((1 - ε) / 2) * epsGoodThreshold s ε (j + 1) ≤
            (1 - ε) * ((#(monoCols C_prev true σ') : ℝ) / 2) := by
          have h1 := mul_le_mul_of_nonneg_left hσ'_good (show 0 ≤ (1 - ε) / 2 by linarith)
          linarith
        exact hthresh.trans hx_good
      have hcard_P : (#(epsGoodShifts C_prev ε) : ℝ) * ((ε / (1 + ε)) * (s : ℝ)) ≤
          (#P : ℝ) := by
        have hsum : ∑ _σ' ∈ epsGoodShifts C_prev ε, ((ε / (1 + ε)) * (s : ℝ)) ≤
            ∑ σ' ∈ epsGoodShifts C_prev ε, (#(goodNext σ') : ℝ) :=
          Finset.sum_le_sum fun σ' _ ↦ nextShiftVolume_card_half_right hε0 hε1 _ hB
        have hP_card : (#P : ℝ) = ∑ σ' ∈ epsGoodShifts C_prev ε, (#(goodNext σ') : ℝ) := by
          simp only [P, Finset.card_sigma, Nat.cast_sum]
        simpa [hP_card, Finset.sum_const, nsmul_eq_mul] using hsum
      have hcard_img : (#P : ℝ) ≤ (#(epsGoodShifts C_next ε) : ℝ) := by
        have hnat : #P ≤ #(epsGoodShifts C_next ε) := by
          rw [← Finset.card_image_of_injective P hstep_inj]
          exact Finset.card_le_card hsub
        exact_mod_cast hnat
      have hstep_pow : ((ε / (1 + ε)) * (s : ℝ)) ^ (j + 2) =
          ((ε / (1 + ε)) * (s : ℝ)) ^ (j + 1) * ((ε / (1 + ε)) * (s : ℝ)) := by ring
      rw [hstep_pow]
      have hfac_nn : 0 ≤ (ε / (1 + ε)) * (s : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_right ih hfac_nn).trans (hcard_P.trans hcard_img)

/-- Full-matrix lower bound on the number of `ε`-good shift sequences for any red-dominated
`t × s` coloring when `1 ≤ t` and `0 < ε < 1`. -/
theorem card_epsGoodShifts_ge {t s : ℕ} [NeZero s] (ht : 1 ≤ t) {C : SubmatrixVertex t s → Bool}
    (hC : IsRedDominated C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((ε / (1 + ε)) * (s : ℝ)) ^ t ≤ (#(epsGoodShifts C ε) : ℝ) := by
  simpa using card_epsGoodShifts_prefix_ge hC hε0 hε1 ht le_rfl

/-- Normalized rectangle-volume lower bound `(ε / (1 + ε)) ^ t ≤ rectVolume (epsGoodShifts C ε)`
for any red-dominated `t × s` coloring when `1 ≤ t` and `0 < ε < 1`. -/
theorem rectVolume_epsGoodShifts_ge {t s : ℕ} [NeZero s] (ht : 1 ≤ t)
    {C : SubmatrixVertex t s → Bool} (hC : IsRedDominated C) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (ε / (1 + ε)) ^ t ≤ Set.rectVolume (epsGoodShifts C ε : Set (Fin t → ZMod s)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  rw [Set.rectVolume_def, Set.ncard_coe_finset, ZMod.card s, le_div_iff₀ (pow_pos hs_pos t)]
  rw [← mul_pow]
  exact card_epsGoodShifts_ge ht hC hε0 hε1

end PrefixEpsGoodVolume

section ThresholdAndCounterexample

/-- Elementary exponential lower bound `exp (-1) ≤ (1 - 1 / t) ^ (t - 1)` for every `1 ≤ t`. -/
theorem one_sub_inv_pow_pred_ge_exp_neg_one {t : ℕ} (ht : 1 ≤ t) :
    Real.exp (-1) ≤ (1 - 1 / (t : ℝ)) ^ (t - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp [Real.exp_le_one_iff]
  · have ht_pos : (0 : ℝ) < t := by positivity
    have htm1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (1 : ℝ) < t := by exact_mod_cast ht2
      linarith
    have hbase_pos : 0 < 1 - 1 / (t : ℝ) := by
      have : 1 / (t : ℝ) < 1 := (div_lt_one ht_pos).mpr (by exact_mod_cast ht2)
      linarith
    have hinv_eq : (1 - 1 / (t : ℝ))⁻¹ = 1 / ((t : ℝ) - 1) + 1 := by field_simp; ring
    have hinv_le : (1 - 1 / (t : ℝ))⁻¹ ≤ Real.exp (1 / ((t : ℝ) - 1)) := by
      rw [hinv_eq]
      exact Real.add_one_le_exp (1 / ((t : ℝ) - 1))
    have hpow_le : ((1 - 1 / (t : ℝ)) ^ (t - 1))⁻¹ ≤ Real.exp 1 := by
      calc ((1 - 1 / (t : ℝ)) ^ (t - 1))⁻¹
          = ((1 - 1 / (t : ℝ))⁻¹) ^ (t - 1) := (inv_pow _ _).symm
        _ ≤ (Real.exp (1 / ((t : ℝ) - 1))) ^ (t - 1) :=
          pow_le_pow_left₀ (by positivity) hinv_le (t - 1)
        _ = Real.exp (((t - 1 : ℕ) : ℝ) * (1 / ((t : ℝ) - 1))) :=
          (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by
          rw [Nat.cast_sub ht, Nat.cast_one, mul_one_div_cancel htm1_pos.ne']
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (pow_pos hbase_pos _) hpow_le

/-- Threshold sufficiency: for `1 ≤ t`, whenever `e * q * 2 ^ t ≤ s`, the `(1 / t)`-good threshold
is at least `q`. -/
theorem epsGoodThreshold_ge_of_s_ge {t q s : ℕ} (ht : 1 ≤ t)
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t ≤ (s : ℝ)) :
    (q : ℝ) ≤ epsGoodThreshold s (1 / (t : ℝ)) t := by
  rw [epsGoodThreshold_def]
  have hpow := one_sub_inv_pow_pred_ge_exp_neg_one ht
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [le_div_iff₀ h2t_pos]
  calc (q : ℝ) * (2 : ℝ) ^ t
      = (Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t) * Real.exp (-1) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ (s : ℝ) * (1 - 1 / (t : ℝ)) ^ (t - 1) :=
        mul_le_mul hs hpow (Real.exp_pos (-1)).le (Nat.cast_nonneg s)

/-- Every `(1 / t)`-good shift sequence `σ` yields at least `q` red columns whenever
`e * q * 2 ^ t ≤ s` and `1 ≤ t`. -/
theorem card_monoCols_ge_of_isEpsGoodShift {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t ≤ (s : ℝ)) {C : SubmatrixVertex t s → Bool}
    {σ : Fin t → ZMod s} (hσ : IsEpsGoodShift C (1 / (t : ℝ)) σ) :
    q ≤ #(monoCols C true σ) := by
  have hR : (q : ℝ) ≤ (#(monoCols C true σ) : ℝ) :=
    (epsGoodThreshold_ge_of_s_ge ht hs).trans (isEpsGoodShift_iff.mp hσ)
  exact_mod_cast hR

/-- Concrete `2 × 44` counterexample refuting the unadjusted `s * ((1 - ε) / 2) ^ t` exponent:
a red-dominated coloring `C` and shift `σ` satisfy `e * 4 * 2 ^ 2 ≤ 44` and
`IsLiteralEpsGoodShift C (1 / 2) σ`, yet `¬ IsEpsGoodShift C (1 / 2) σ` and
`#(monoCols C true σ) < 4`. -/
theorem literalEpsGoodThreshold_counterexample :
    ∃ (C : SubmatrixVertex 2 44 → Bool) (σ : Fin 2 → ZMod 44),
      IsRedDominated C ∧
        Real.exp 1 * (4 : ℝ) * (2 : ℝ) ^ 2 ≤ (44 : ℝ) ∧
        IsLiteralEpsGoodShift C (1 / 2 : ℝ) σ ∧
        ¬ IsEpsGoodShift C (1 / 2 : ℝ) σ ∧
        #(monoCols C true σ) < 4 := by
  let C : SubmatrixVertex 2 44 → Bool := fun p ↦ decide (p.2.val < 22)
  let σ : Fin 2 → ZMod 44 := fun i ↦ if i = 0 then 0 else 25
  have hrow : #(Finset.univ.filter fun y : ZMod 44 ↦ y.val < 22) = 22 := by decide
  have hdom : IsRedDominated C := by
    rw [isRedDominated_iff, isConsistentlyDominatedBy_iff]
    intro i
    rw [isRowDominating_iff]
    have hcols : rowColorCols C true i =
        Finset.univ.filter (fun y : ZMod 44 ↦ y.val < 22) := by
      ext y; simp [C]
    rw [hcols, hrow]
  have hs : Real.exp 1 * (4 : ℝ) * (2 : ℝ) ^ 2 ≤ (44 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hmono_eq : monoCols C true σ =
      Finset.univ.filter (fun y : ZMod 44 ↦ y.val < 22 ∧ (y - 25).val < 22) := by
    ext y
    simp only [mem_monoCols_iff, Finset.mem_filter, Finset.mem_univ, true_and, C, σ]
    simp [Fin.forall_fin_two]
  have hmono_card : #(monoCols C true σ) = 3 := by
    rw [hmono_eq]
    decide
  refine ⟨C, σ, hdom, hs, ?_, ?_, ?_⟩
  · rw [isLiteralEpsGoodShift_iff, literalEpsGoodThreshold_def, hmono_card]; norm_num
  · rw [isEpsGoodShift_iff, epsGoodThreshold_def, hmono_card]; norm_num
  · omega

end ThresholdAndCounterexample

section ExpanderHittingBridge

/-- Linial–Luby–Saks–Zuckerman expander-walk hitting lemma specialized to `ZMod m`. -/
theorem llsz_hitting_zmod {m Δ d r : ℕ} [NeZero m] (hd : 1 ≤ d) {G : SimpleGraph (ZMod m)}
    {α : ℝ} (hG : G.IsVertexExpander Δ α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {R : Set (Fin d → ZMod m)} (hR : Set.IsCombinatorialRectangle R)
    (hvol : 0 < Set.rectVolume R)
    (hr : ⌊1 + (4 / α) * ((d : ℝ) + Real.logb 2 (1 / Set.rectVolume R))⌋₊ ≤ r) :
    (G.walkSubseqSet r d ∩ R).Nonempty :=
  hG.walkSubseqSet_inter_nonempty hd hα0 hα1 hR hvol hr

/-- Walk-subsequence cardinality bound `|W_{r,d}| ≤ m * (2 * (Δ + 1)) ^ r` specialized to
`ZMod m`. -/
theorem llsz_walkSubseqSet_card_zmod {m Δ d r : ℕ} [NeZero m] (G : SimpleGraph (ZMod m))
    {α : ℝ} (hG : G.IsVertexExpander Δ α) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (G.walkSubseqSet r d).ncard ≤ m * (2 * (Δ + 1)) ^ r := by
  simpa [ZMod.card m] using SimpleGraph.ncard_walkSubseqSet_le G hG.degree_le hr hd

/-- Explicit Gabber–Galil hitting set on `ZMod m` with universal constant
`SimpleGraph.rectangleHittingConst`. -/
theorem cor_hittingSet_explicit {m d : ℕ} [NeZero m] (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    (#(SimpleGraph.rectangleHittingFinset (ZMod m) d ν) : ℝ) ≤
        (m : ℝ) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * ((d : ℝ) + Real.logb 2 (1 / ν))) ∧
      Set.IsHittingSet
        {R : Set (Fin d → ZMod m) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
        (SimpleGraph.rectangleHittingFinset (ZMod m) d ν : Set (Fin d → ZMod m)) := by
  have hcard := SimpleGraph.card_rectangleHittingFinset_le (ZMod m) hd hν
  rw [ZMod.card m] at hcard
  exact ⟨hcard, SimpleGraph.isHittingSet_rectangleHittingFinset (ZMod m) hd hν⟩

/-- Explicit Gabber–Galil hitting set on `Fin m` for `1 ≤ m` with universal constant
`SimpleGraph.rectangleHittingConst`. -/
theorem cor_hittingSet_explicit_fin {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    (#(SimpleGraph.rectangleHittingFinset (Fin m) d ν) : ℝ) ≤
        (m : ℝ) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * ((d : ℝ) + Real.logb 2 (1 / ν))) ∧
      Set.IsHittingSet
        {R : Set (Fin d → Fin m) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
        (SimpleGraph.rectangleHittingFinset (Fin m) d ν : Set (Fin d → Fin m)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcard := SimpleGraph.card_rectangleHittingFinset_le (Fin m) hd hν
  rw [Fintype.card_fin m] at hcard
  exact ⟨hcard, SimpleGraph.isHittingSet_rectangleHittingFinset (Fin m) hd hν⟩

/-- Existential hitting-set bound on `ZMod m` for combinatorial rectangles of volume `≥ ν`. -/
theorem cor_hittingSet_zmod :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) [NeZero m] (d : ℕ), 1 ≤ d → ∀ ν : ℝ, 0 < ν →
        ∃ HS : Finset (Fin d → ZMod m),
          (#HS : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (C * ((d : ℝ) + Real.logb 2 (1 / ν))) ∧
            Set.IsHittingSet
              {R : Set (Fin d → ZMod m) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
              (HS : Set (Fin d → ZMod m)) := by
  rcases SimpleGraph.exists_rectangle_hittingSet with ⟨C, hC, h⟩
  refine ⟨C, hC, fun m _ d hd ν hν ↦ ?_⟩
  simpa [ZMod.card m] using h (ZMod m) d hd ν hν

/-- Existential hitting-set bound on `Fin m` for combinatorial rectangles of volume `≥ ν`. -/
theorem cor_hittingSet_fin :
    ∃ C : ℝ, 0 < C ∧
      ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → ∀ ν : ℝ, 0 < ν →
        ∃ HS : Finset (Fin d → Fin m),
          (#HS : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (C * ((d : ℝ) + Real.logb 2 (1 / ν))) ∧
            Set.IsHittingSet
              {R : Set (Fin d → Fin m) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
              (HS : Set (Fin d → Fin m)) := by
  rcases SimpleGraph.exists_rectangle_hittingSet with ⟨C, hC, h⟩
  refine ⟨C, hC, fun m d hm hd ν hν ↦ ?_⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa [Fintype.card_fin m] using h (Fin m) d hd ν hν

end ExpanderHittingBridge

end Papers.arxiv_2102_11674
