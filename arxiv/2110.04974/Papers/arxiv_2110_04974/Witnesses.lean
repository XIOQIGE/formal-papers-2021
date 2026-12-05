/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.Convergence
public import Papers.arxiv_2110_04974.Hypergradient
public import Papers.arxiv_2110_04974.ConstrainedHypergradient

import Mathlib.Tactic.FinCases

/-!
# Concrete Euclidean Witnesses for Propositions 1–3 and Corollary 1

This module establishes joint non-vacuity witnesses on concrete Euclidean spaces (`ℝ × ℝ`) for the
main hypergradient and convergence theorems of Liu, Liu, Zeng, Zhang, and Zhang
(`arXiv:2110.04974v1`):

- `prop1_euclidean_witness`: Proposition 1 optimistic BVFSM hypergradient.
- `prop2_euclidean_witness`: Proposition 2 constrained BVFSM
  hypergradient with inverse barrier and quadratic penalty.
- `prop3_euclidean_witness`: Proposition 3 pessimistic BVFSM hypergradient.
- `corollary1_euclidean_witness`: Corollary 1 pessimistic convergence at a
  singleton lower-level solution set.

## Main declarations

- `Papers.arxiv_2110_04974.prop1_euclidean_witness`,
  `Papers.arxiv_2110_04974.prop2_euclidean_witness`,
  `Papers.arxiv_2110_04974.prop3_euclidean_witness`,
  `Papers.arxiv_2110_04974.corollary1_euclidean_witness`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Propositions 1–3:
  `prop1_euclidean_witness`, `prop2_euclidean_witness`, `prop3_euclidean_witness`.
- Corollary 1: `corollary1_euclidean_witness`.

## Formalization Notes

See `README.md#formalization-notes` for why Corollary 1 requires an extra lower
semicontinuity or singleton lower-solution condition (satisfied by
`corollary1_euclidean_witness`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization.Bilevel

namespace Papers.arxiv_2110_04974

private lemma ereal_sub_le_of_nonneg {x b : EReal} (hb : 0 ≤ b) : x - b ≤ x := by
  induction x with
  | bot => rw [sub_eq_add_neg, EReal.bot_add]
  | coe a =>
    induction b with
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe 0) hb)
    | coe r =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [EReal.coe_nonneg.1 hb]
    | top =>
      rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  | top => exact le_top

section HeadlineInstantiations

/-- Concrete Euclidean instantiation of **Proposition 1** on `ℝ × ℝ` with
quadratic penalty `quadPenalty`: computes the exact BVFSM hypergradient at `x₀ = 0`. -/
theorem prop1_euclidean_witness :
    HasGradientAt (fun x : ℝ ↦ (bvfsmApproxVal (fun p : ℝ × ℝ ↦ (p.1 - 1) ^ 2 + p.2 ^ 2)
      (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) (fun ω ↦ quadPenalty ω 1) 1 1 x).toReal)
      (-2) 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1) ^ 2 + p.2 ^ 2
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  have hF_c1 : ContDiff ℝ 1 F :=
    (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2))
  have hf_c1 : ContDiff ℝ 1 f := (contDiff_snd.sub contDiff_fst).pow 2
  have hF_bdd : ∃ M_F : ℝ, ∀ p : ℝ × ℝ, M_F ≤ F p := ⟨0, fun p ↦ by dsimp [F]; positivity⟩
  have hf_bdd : ∃ M_f : ℝ, ∀ p : ℝ × ℝ, M_f ≤ f p := ⟨0, fun p ↦ by dsimp [f]; positivity⟩
  have hz0 : (0 : ℝ) ∈ regLowerSolSet f 1 0 := fun z ↦ by
    dsimp [f]; simp only [sq_abs]; nlinarith
  have hz_uniq : ∀ y ∈ regLowerSolSet f 1 0, y = 0 := fun y hy ↦ by
    have hle := hy 0
    dsimp [f] at hle
    simp only [sq_abs] at hle
    nlinarith
  have hy0 : (0 : ℝ) ∈ bvfsmApproxSolSet F f (fun ω ↦ quadPenalty ω 1) 1 1 0 := fun z ↦ by
    rw [regLowerVal_eq_of_mem_regLowerSolSet hz0]
    have h0_val : (F (0, 0) : EReal) +
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) +
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (1 : EReal) := by
      have harg : (f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        dsimp [f]; simp
      rw [harg, erealLift_coe, quadPenalty_apply]
      dsimp [F]; simp
    rw [h0_val]
    have h1 : (1 : EReal) ≤ (F (0, z) : EReal) := EReal.coe_le_coe_iff.2 (by dsimp [F]; nlinarith)
    have h2 : (0 : EReal) ≤ erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, z) : EReal) -
        ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h3 : (0 : EReal) ≤ (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 h2) h3
  have hy_uniq : ∀ y ∈ bvfsmApproxSolSet F f (fun ω ↦ quadPenalty ω 1) 1 1 0, y = 0 := fun y hy ↦ by
    have hle := hy 0
    rw [regLowerVal_eq_of_mem_regLowerSolSet hz0] at hle
    have h0_val : (F (0, 0) : EReal) +
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) +
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (1 : EReal) := by
      have harg : (f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        dsimp [f]; simp
      rw [harg, erealLift_coe, quadPenalty_apply]
      dsimp [F]; simp
    rw [h0_val] at hle
    have h2 : (0 : EReal) ≤ erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, y) : EReal) -
        ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h3 : (0 : EReal) ≤ (((1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    have hF_le : (F (0, y) : EReal) ≤ (1 : EReal) :=
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl h2) h3).trans hle
    rw [← EReal.coe_one, EReal.coe_le_coe_iff] at hF_le
    dsimp [F] at hF_le
    nlinarith
  have hgrad := hasGradientAt_bvfsmApproxVal_of_isStdPenalty hF_c1 hf_c1 hF_bdd hf_bdd
    isStdPenalty_quadPenalty zero_lt_one zero_lt_one zero_lt_one hz0 hz_uniq hy0 hy_uniq
  have hval_grad : gradient (fun u : ℝ ↦ F (u, 0)) 0 +
      deriv (fun ω ↦ (quadPenalty ω 1).toReal) (f (0, 0) - (regLowerVal f 1 0).toReal) •
        (gradient (fun u : ℝ ↦ f (u, 0)) 0 - gradient (fun u : ℝ ↦ f (u, 0)) 0) = -2 := by
    have hgF : gradient (fun u : ℝ ↦ F (u, 0)) 0 = -2 := by
      have hd : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2 + (0 : ℝ) ^ 2) (-2) 0 := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const 1
        simpa using (hsub.pow 2).add_const ((0 : ℝ) ^ 2)
      exact hd.hasGradientAt.gradient
    rw [hgF, sub_self, smul_zero, add_zero]
  exact hval_grad ▸ hgrad

/-- Concrete Euclidean instantiation of **Proposition 2** on `ℝ × ℝ`
with inverse barrier `invBarrier` and quadratic penalty `quadPenalty`. -/
theorem prop2_euclidean_witness :
    HasGradientAt (fun x : ℝ ↦ (constrBvfsmApproxVal
      (fun p : ℝ × ℝ ↦ (p.1 - 1) ^ 2 + p.2 ^ 2)
      (fun p : ℝ × ℝ ↦ p.2 + (1 / 2) * p.2 ^ 2)
      Fin.elim0 (fun (_ : Fin 1) (p : ℝ × ℝ) ↦ -p.2 - 1)
      (fun ω ↦ invBarrier ω 1) (fun ω ↦ quadPenalty ω 1)
      (fun ω ↦ quadPenalty ω 1) (fun ω ↦ quadPenalty ω 1) 1 1 x).toReal)
      (-2) 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 - 1) ^ 2 + p.2 ^ 2
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 + (1 / 2) * p.2 ^ 2
  let h : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ -p.2 - 1
  have hF_c1 : ContDiff ℝ 1 F :=
    ((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)
  have hf_c1 : ContDiff ℝ 1 f :=
    contDiff_snd.add (contDiff_const.mul (contDiff_snd.pow 2))
  have hh_c1 : ∀ j' : Fin 1, ContDiff ℝ 1 (h j') := fun _ ↦ contDiff_snd.neg.sub contDiff_const
  have hF_bdd : ∃ M_F : ℝ, ∀ p : ℝ × ℝ, M_F ≤ F p := ⟨0, fun p ↦ by dsimp [F]; positivity⟩
  have hf_bdd : ∃ M_f : ℝ, ∀ p : ℝ × ℝ, M_f ≤ f p :=
    ⟨-1 / 2, fun p ↦ by dsimp [f]; nlinarith [sq_nonneg (p.2 + 1)]⟩
  have hstrict_feas : ∃ y : ℝ, ∀ j' : Fin 1, h j' (0, y) < 0 :=
    ⟨0, fun j' ↦ by fin_cases j'; dsimp [h]; norm_num⟩
  have hz_ineq : ∀ z : ℝ, (1 : EReal) ≤
      (f (0, z) : EReal) + (∑ j' : Fin 1, invBarrier (h j' (0, z)) 1) +
        (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ∧
      ((f (0, z) : EReal) + (∑ j' : Fin 1, invBarrier (h j' (0, z)) 1) +
        (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) = (1 : EReal) → z = 0) := by
    intro z
    rw [Fin.sum_univ_one]
    by_cases hz_gt : -1 < z
    · have hh_neg : h 0 (0, z) < 0 := by dsimp [h]; linarith
      have hpos : 0 < z + 1 := by linarith
      have hz2_pos : 0 < z + 2 := by linarith
      have hinv : invBarrier (h 0 (0, z)) 1 = ((1 / (z + 1) : ℝ) : EReal) := by
        rw [invBarrier_of_neg hh_neg 1, EReal.coe_eq_coe_iff]
        dsimp [h]
        have hne1 : -z - 1 ≠ 0 := by linarith
        have hne2 : z + 1 ≠ 0 := by linarith
        field_simp
        ring
      have hsum_eq : (f (0, z) : EReal) + invBarrier (h 0 (0, z)) 1 +
          (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) =
          ((1 + z ^ 2 * (z + 2) / (z + 1) : ℝ) : EReal) := by
        rw [hinv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        dsimp [f]
        simp only [sq_abs]
        have hne2 : z + 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hsum_eq, ← EReal.coe_one, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
      have hfrac_nn : 0 ≤ z ^ 2 * (z + 2) / (z + 1) := by positivity
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have hfrac_zero : z ^ 2 * (z + 2) / (z + 1) = 0 := by linarith
      rcases div_eq_zero_iff.1 hfrac_zero with hnum | hden
      · rcases mul_eq_zero.1 hnum with hz2 | hz2
        · exact sq_eq_zero_iff.1 hz2
        · linarith
      · linarith
    · have hh_nn : 0 ≤ h 0 (0, z) := by dsimp [h]; linarith
      rw [invBarrier_of_nonneg hh_nn 1, EReal.coe_add_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact ⟨le_top, fun htop ↦ False.elim (EReal.coe_ne_top 1 htop.symm)⟩
  have hz0_val : (f (0, 0) : EReal) + (∑ j' : Fin 1, invBarrier (h j' (0, 0)) 1) +
      (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (1 : EReal) := by
    rw [Fin.sum_univ_one]
    have hh0 : h 0 (0, 0) = -1 := by dsimp [h]; norm_num
    rw [hh0, invBarrier_of_neg (by norm_num) 1]
    dsimp [f]
    simp
  have hz0 : (0 : ℝ) ∈ constrRegLowerSolSet f h (fun ω ↦ invBarrier ω 1) 1 0 := fun z ↦
    hz0_val ▸ (hz_ineq z).1
  have hz_uniq : ∀ y ∈ constrRegLowerSolSet f h (fun ω ↦ invBarrier ω 1) 1 0, y = 0 := fun y hy ↦
    (hz_ineq y).2 (le_antisymm (hz0_val ▸ hy 0) (hz_ineq y).1)
  have hr0_eq : constrRegLowerVal f h (fun ω ↦ invBarrier ω 1) 1 0 = (1 : EReal) := by
    rw [constrRegLowerVal_def]
    exact le_antisymm ((iInf_le _ 0).trans_eq hz0_val) (le_iInf fun z ↦ (hz_ineq z).1)
  have hy0 : (0 : ℝ) ∈ constrBvfsmApproxSolSet F f Fin.elim0 h (fun ω ↦ invBarrier ω 1)
      (fun ω ↦ quadPenalty ω 1) (fun ω ↦ quadPenalty ω 1) (fun ω ↦ quadPenalty ω 1) 1 1 0 := by
    intro z
    rw [hr0_eq]
    have h0_eq : (F (0, 0) : EReal) +
        (∑ j : Fin 0, quadPenalty ((Fin.elim0 j : ℝ × ℝ → ℝ) (0, 0)) 1) +
        (∑ j' : Fin 1, quadPenalty (h j' (0, 0)) 1) +
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) - (1 : EReal)) +
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (1 : EReal) := by
      rw [Fin.sum_univ_one]
      have hh0 : h 0 (0, 0) = -1 := by dsimp [h]; norm_num
      have hf0 : (f (0, 0) : EReal) - (1 : EReal) = ((-1 : ℝ) : EReal) := by
        have hf0_real : f (0, 0) = 0 := by dsimp [f]; norm_num
        rw [hf0_real, ← EReal.coe_one, ← EReal.coe_sub]
        norm_num
      rw [hh0, hf0, erealLift_coe, quadPenalty_apply, max_eq_right (by norm_num)]
      dsimp [F]
      norm_num
    rw [h0_eq]
    have h1 : (1 : EReal) ≤ (F (0, z) : EReal) := EReal.coe_le_coe_iff.2 (by dsimp [F]; nlinarith)
    have h2 : (0 : EReal) ≤ ∑ j : Fin 0, quadPenalty ((Fin.elim0 j : ℝ × ℝ → ℝ) (0, z)) 1 :=
      Finset.sum_nonneg fun j _ ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one _
    have h3 : (0 : EReal) ≤ ∑ j' : Fin 1, quadPenalty (h j' (0, z)) 1 :=
      Finset.sum_nonneg fun j' _ ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one _
    have h4 : (0 : EReal) ≤
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, z) : EReal) - (1 : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h5 : (0 : EReal) ≤ (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg h1 h2) h3) h4) h5
  have hy_uniq : ∀ y ∈ constrBvfsmApproxSolSet F f Fin.elim0 h (fun ω ↦ invBarrier ω 1)
      (fun ω ↦ quadPenalty ω 1) (fun ω ↦ quadPenalty ω 1) (fun ω ↦ quadPenalty ω 1) 1 1 0,
      y = 0 := by
    intro y hy
    have hle := hy 0
    rw [hr0_eq] at hle
    have h0_eq : (F (0, 0) : EReal) +
        (∑ j : Fin 0, quadPenalty ((Fin.elim0 j : ℝ × ℝ → ℝ) (0, 0)) 1) +
        (∑ j' : Fin 1, quadPenalty (h j' (0, 0)) 1) +
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) - (1 : EReal)) +
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (1 : EReal) := by
      rw [Fin.sum_univ_one]
      have hh0 : h 0 (0, 0) = -1 := by dsimp [h]; norm_num
      have hf0 : (f (0, 0) : EReal) - (1 : EReal) = ((-1 : ℝ) : EReal) := by
        have hf0_real : f (0, 0) = 0 := by dsimp [f]; norm_num
        rw [hf0_real, ← EReal.coe_one, ← EReal.coe_sub]
        norm_num
      rw [hh0, hf0, erealLift_coe, quadPenalty_apply, max_eq_right (by norm_num)]
      dsimp [F]
      norm_num
    rw [h0_eq] at hle
    have h2 : (0 : EReal) ≤ ∑ j : Fin 0, quadPenalty ((Fin.elim0 j : ℝ × ℝ → ℝ) (0, y)) 1 :=
      Finset.sum_nonneg fun j _ ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one _
    have h3 : (0 : EReal) ≤ ∑ j' : Fin 1, quadPenalty (h j' (0, y)) 1 :=
      Finset.sum_nonneg fun j' _ ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one _
    have h4 : (0 : EReal) ≤
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, y) : EReal) - (1 : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h5 : (0 : EReal) ≤ (((1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    have hF_le : (F (0, y) : EReal) ≤ (1 : EReal) :=
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg le_rfl h2) h3) h4) h5).trans hle
    rw [← EReal.coe_one, EReal.coe_le_coe_iff] at hF_le
    dsimp [F] at hF_le
    nlinarith
  have hgrad := hasGradientAt_constrBvfsmApproxVal_of_barrier_penalty hF_c1 hf_c1 hF_bdd hf_bdd
    (fun j ↦ Fin.elim0 j) hh_c1 isStdBarrier_invBarrier isStdPenalty_quadPenalty
    isStdPenalty_quadPenalty isStdPenalty_quadPenalty
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hstrict_feas hz0 hz_uniq hy0 hy_uniq
  have hval_grad : gradient (fun u : ℝ ↦ F (u, 0)) 0 +
      ((∑ j : Fin 0, deriv (fun ω ↦ (quadPenalty ω 1).toReal)
          ((Fin.elim0 j : ℝ × ℝ → ℝ) (0, 0)) •
          gradient (fun u : ℝ ↦ (Fin.elim0 j : ℝ × ℝ → ℝ) (u, 0)) 0) +
        (∑ j' : Fin 1, deriv (fun ω ↦ (quadPenalty ω 1).toReal) (h j' (0, 0)) •
          gradient (fun u : ℝ ↦ h j' (u, 0)) 0)) +
      deriv (fun ω ↦ (quadPenalty ω 1).toReal)
        (f (0, 0) - (constrRegLowerVal f h (fun ω ↦ invBarrier ω 1) 1 0).toReal) •
        (gradient (fun u : ℝ ↦ f (u, 0)) 0 -
          (gradient (fun u : ℝ ↦ f (u, 0)) 0 +
            ∑ j' : Fin 1, deriv (fun ω ↦ (invBarrier ω 1).toReal) (h j' (0, 0)) •
              gradient (fun u : ℝ ↦ h j' (u, 0)) 0)) = -2 := by
    have hgF : gradient (fun u : ℝ ↦ F (u, 0)) 0 = -2 := by
      have hd : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2 + (0 : ℝ) ^ 2) (-2) 0 := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const 1
        simpa using (hsub.pow 2).add_const ((0 : ℝ) ^ 2)
      exact hd.hasGradientAt.gradient
    have hgh : gradient (fun u : ℝ ↦ h 0 (u, 0)) 0 = 0 := by
      have hd : HasDerivAt (fun _ : ℝ ↦ (-0 - 1 : ℝ)) 0 0 := hasDerivAt_const 0 _
      exact hd.hasGradientAt.gradient
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, hgh, smul_zero, add_zero, sub_self, hgF]
  exact hval_grad ▸ hgrad

/-- Concrete Euclidean instantiation of **Proposition 3** on `ℝ × ℝ` with
quadratic penalty `quadPenalty`: computes the exact pessimistic BVFSM hypergradient at `x₀ = 0`. -/
theorem prop3_euclidean_witness :
    HasGradientAt (fun x : ℝ ↦ (pessBvfsmApproxVal (fun p : ℝ × ℝ ↦ -(p.1 - 1) ^ 2 - p.2 ^ 2)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2) (fun ω ↦ quadPenalty ω 1) 1 1 x).toReal)
      2 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ -(p.1 - 1) ^ 2 - p.2 ^ 2
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
  have hF_c1 : ContDiff ℝ 1 F :=
    (((contDiff_fst.sub contDiff_const).pow 2).neg).sub (contDiff_snd.pow 2)
  have hf_c1 : ContDiff ℝ 1 f := contDiff_snd.pow 2
  have hF_bdd : ∃ M_F : ℝ, ∀ p : ℝ × ℝ, M_F ≤ -F p :=
    ⟨0, fun p ↦ by dsimp [F]; nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]⟩
  have hf_bdd : ∃ M_f : ℝ, ∀ p : ℝ × ℝ, M_f ≤ f p := ⟨0, fun p ↦ by dsimp [f]; positivity⟩
  have hz0 : (0 : ℝ) ∈ regLowerSolSet f 1 0 := fun z ↦ by
    dsimp [f]; simp only [sq_abs]; nlinarith
  have hz_uniq : ∀ y ∈ regLowerSolSet f 1 0, y = 0 := fun y hy ↦ by
    have hle := hy 0
    dsimp [f] at hle
    simp only [sq_abs] at hle
    nlinarith
  have hy0 : (0 : ℝ) ∈ pessBvfsmApproxSolSet F f (fun ω ↦ quadPenalty ω 1) 1 1 0 := fun z ↦ by
    rw [regLowerVal_eq_of_mem_regLowerSolSet hz0]
    have h0_val : (F (0, 0) : EReal) -
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) -
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (-1 : EReal) := by
      have harg : (f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        dsimp [f]; simp
      rw [harg, erealLift_coe, quadPenalty_apply]
      dsimp [F]; simp
    rw [h0_val]
    have hF_le : (F (0, z) : EReal) ≤ (-1 : EReal) :=
      EReal.coe_le_coe_iff.2 (by dsimp [F]; nlinarith)
    have h2 : (0 : EReal) ≤ erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, z) : EReal) -
        ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h3 : (0 : EReal) ≤ (((1 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    exact (ereal_sub_le_of_nonneg h3).trans ((ereal_sub_le_of_nonneg h2).trans hF_le)
  have hy_uniq : ∀ y ∈ pessBvfsmApproxSolSet F f (fun ω ↦ quadPenalty ω 1) 1 1 0, y = 0 := by
    intro y hy
    have hle := hy 0
    rw [regLowerVal_eq_of_mem_regLowerSolSet hz0] at hle
    have h0_val : (F (0, 0) : EReal) -
        erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) -
        (((1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = (-1 : EReal) := by
      have harg : (f (0, 0) : EReal) -
          ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        dsimp [f]; simp
      rw [harg, erealLift_coe, quadPenalty_apply]
      dsimp [F]; simp
    rw [h0_val] at hle
    have h2 : (0 : EReal) ≤ erealLift (fun ω ↦ quadPenalty ω 1) ((f (0, y) : EReal) -
        ((f (0, 0) + (1 / 2) * ‖(0 : ℝ)‖ ^ 2 : ℝ) : EReal)) :=
      erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg zero_lt_one ω) _
    have h3 : (0 : EReal) ≤ (((1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    have hF_ge : ((-1 : ℝ) : EReal) ≤ (F (0, y) : EReal) :=
      hle.trans ((ereal_sub_le_of_nonneg h3).trans (ereal_sub_le_of_nonneg h2))
    rw [EReal.coe_le_coe_iff] at hF_ge
    dsimp [F] at hF_ge
    nlinarith
  have hgrad := hasGradientAt_pessBvfsmApproxVal_of_isStdPenalty hF_c1 hf_c1 hF_bdd hf_bdd
    isStdPenalty_quadPenalty zero_lt_one zero_lt_one zero_lt_one hz0 hz_uniq hy0 hy_uniq
  have hval_grad : gradient (fun u : ℝ ↦ F (u, 0)) 0 -
      deriv (fun ω ↦ (quadPenalty ω 1).toReal) (f (0, 0) - (regLowerVal f 1 0).toReal) •
        (gradient (fun u : ℝ ↦ f (u, 0)) 0 - gradient (fun u : ℝ ↦ f (u, 0)) 0) = 2 := by
    have hgF : gradient (fun u : ℝ ↦ F (u, 0)) 0 = 2 := by
      have hd : HasDerivAt (fun u : ℝ ↦ -(u - 1) ^ 2 - (0 : ℝ) ^ 2) 2 0 := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const 1
        simpa using (hsub.pow 2).neg.sub_const ((0 : ℝ) ^ 2)
      exact hd.hasGradientAt.gradient
    rw [hgF, sub_self, smul_zero, sub_zero]
  exact hval_grad ▸ hgrad

/-- Concrete Euclidean instantiation of **Corollary 1** via
`isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet` on `X = [-1, 1]` with
`F(x, y) = x^2 - (y - x)^2` and `f(x, y) = (y - x)^2`. -/
theorem corollary1_euclidean_witness :
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (pessBilevelVal (fun p : ℝ × ℝ ↦ p.1 ^ 2 - (p.2 - p.1) ^ 2)
        (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)) (Set.Icc (-1 : ℝ) 1) 0 ∧
      Tendsto (fun k : ℕ ↦ ⨅ x ∈ Set.Icc (-1 : ℝ) 1,
        pessBvfsmApproxVal (fun p : ℝ × ℝ ↦ p.1 ^ 2 - (p.2 - p.1) ^ 2)
          (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)
          (fun ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1)))
          (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) x)
        atTop (𝓝 (⨅ x ∈ Set.Icc (-1 : ℝ) 1,
          pessBilevelVal (fun p : ℝ × ℝ ↦ p.1 ^ 2 - (p.2 - p.1) ^ 2)
            (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) x)) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - (p.2 - p.1) ^ 2
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let P_f : ℕ → ℝ → EReal := fun k ω ↦ quadPenalty ω (1 / ((k : ℝ) + 1))
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let μ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hne : ∀ x ∈ X, (lowerSolSet f x).Nonempty := fun x _ ↦
    ⟨x, fun z ↦ by dsimp [f]; nlinarith [sq_nonneg (z - x)]⟩
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_fst.pow 2).sub ((contDiff_snd.sub contDiff_fst).pow 2)
  have hf_c1 : ContDiff ℝ 1 f := (contDiff_snd.sub contDiff_fst).pow 2
  have hF_neg_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (-F p : EReal)) X := by
    rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
    intro x₀ _ α
    refine ⟨X, self_mem_nhdsWithin, Real.sqrt (max (2 * α + 4) 0), fun x hx y hy ↦ ?_⟩
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hy
    have hx_sq : x ^ 2 ≤ 1 := by rcases hx with ⟨h1, h2⟩; nlinarith
    have hy_sq : y ^ 2 ≤ 2 * α + 4 := by
      dsimp [F] at hy
      nlinarith [sq_nonneg (y - 2 * x)]
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hy_sq.trans (le_max_left _ _))
  have hf_lb : IsLevelBoundedLocallyUniformlyOn (fun p ↦ (f p : EReal)) X := by
    rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
    intro x₀ _ α
    refine ⟨X, self_mem_nhdsWithin, Real.sqrt (max (2 * α + 4) 0), fun x hx y hy ↦ ?_⟩
    rw [EReal.coe_le_coe_iff] at hy
    have hx_sq : x ^ 2 ≤ 1 := by rcases hx with ⟨h1, h2⟩; nlinarith
    have hy_sq : y ^ 2 ≤ 2 * α + 4 := by
      dsimp [f] at hy
      nlinarith [sq_nonneg (y - 2 * x)]
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hy_sq.trans (le_max_left _ _))
  have hP_f : IsSeqPenaltyOrModifiedBarrier P_f :=
    isStdPenalty_quadPenalty.isSeqPenaltyOrModifiedBarrier
      (fun k ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have hθ_nn : ∀ k : ℕ, 0 ≤ θ k := fun k ↦ by positivity
  have hμ_nn : ∀ k : ℕ, 0 ≤ μ k := fun k ↦ by positivity
  have hmin : ∀ k : ℕ, (0 : ℝ) ∈ X ∧
      IsMinOn (pessBvfsmApproxVal F f (P_f k) (θ k) (μ k)) X 0 := by
    intro k
    refine ⟨⟨by norm_num, by norm_num⟩, fun x _ ↦ ?_⟩
    have hr_nn : ∀ u : ℝ, (0 : EReal) ≤ regLowerVal f (μ k) u := fun u ↦
      le_iInf fun y ↦ EReal.coe_nonneg.2 (by dsimp [f]; positivity)
    have hr0 : regLowerVal f (μ k) 0 = 0 := by
      refine le_antisymm ?_ (hr_nn 0)
      exact (iInf_le _ 0).trans_eq (EReal.coe_eq_coe_iff.2 (by dsimp [f]; simp))
    have h0_val : pessBvfsmApproxVal F f (P_f k) (θ k) (μ k) 0 = 0 := by
      rw [pessBvfsmApproxVal_def, hr0]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun y ↦ ?_
        have h1 : (F (0, y) : EReal) ≤ 0 := EReal.coe_le_coe_iff.2 (by dsimp [F]; nlinarith)
        have h2 : (0 : EReal) ≤ erealLift (P_f k) ((f (0, y) : EReal) - 0) :=
          erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg (by positivity) ω) _
        have h3 : (0 : EReal) ≤ (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal) :=
          EReal.coe_nonneg.2 (by positivity)
        exact (ereal_sub_le_of_nonneg h3).trans ((ereal_sub_le_of_nonneg h2).trans h1)
      · refine (le_iSup (fun y : ℝ ↦ (F (0, y) : EReal) -
          erealLift (P_f k) ((f (0, y) : EReal) - 0) -
          (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) 0).trans_eq' ?_
        have harg : (f (0, 0) : EReal) - 0 = ((0 : ℝ) : EReal) := by
          dsimp [f]; simp
        rw [harg, erealLift_coe]
        dsimp [P_f, F]
        simp
    rw [h0_val]
    have hfx_le : (f (x, x) : EReal) - regLowerVal f (μ k) x ≤ 0 := by
      have hfx0 : (f (x, x) : EReal) = 0 := EReal.coe_eq_coe_iff.2 (by dsimp [f]; ring)
      rw [hfx0, zero_sub, ← neg_zero, EReal.neg_le_neg_iff]
      exact hr_nn x
    have hPx0 : erealLift (P_f k) ((f (x, x) : EReal) - regLowerVal f (μ k) x) = 0 := by
      refine le_antisymm ?_
        (erealLift_nonneg (fun ω ↦ isStdPenalty_quadPenalty.nonneg (by positivity) ω) _)
      have hmono := erealLift_monotone
        (isStdPenalty_quadPenalty (1 / ((k : ℝ) + 1)) (by positivity)).2.2.1 hfx_le
      rw [← EReal.coe_zero, erealLift_coe] at hmono
      exact hmono.trans_eq (by simp [quadPenalty_apply])
    have h_at_x : (0 : EReal) ≤ (F (x, x) : EReal) -
        erealLift (P_f k) ((f (x, x) : EReal) - regLowerVal f (μ k) x) -
        (((θ k / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [hPx0, sub_zero, ← EReal.coe_sub, EReal.coe_nonneg]
      dsimp [F, θ]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        sq_abs]
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith [sq_nonneg x]
    exact h_at_x.trans (le_iSup (fun y : ℝ ↦ (F (x, y) : EReal) -
      erealLift (P_f k) ((f (x, y) : EReal) - regLowerVal f (μ k) x) -
      (((θ k / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) x)
  exact isMinOn_and_tendsto_pessBilevelVal_of_singleton_lowerSolSet isClosed_Icc hne hF_c1 hf_c1
    hF_neg_lb hf_lb hP_f hθ_nn tendsto_one_div_add_atTop_nhds_zero_nat
    hμ_nn tendsto_one_div_add_atTop_nhds_zero_nat tendsto_id hmin tendsto_const_nhds
    (yTilde := (0 : ℝ)) (fun z ↦ by dsimp [f]; nlinarith [sq_nonneg (z - 0)])
    (fun y hy ↦ by have := hy 0; dsimp [f] at this; nlinarith)

end HeadlineInstantiations

end Papers.arxiv_2110_04974
