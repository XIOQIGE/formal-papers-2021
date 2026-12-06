module

/-
Source paper attribution (adapted work):
Title: Isotonic regression for functionals of elicitation complexity greater than one
Authors: Anja Mühlemann, Johanna F. Ziegel
Copyright © 2021 Anja Mühlemann, Johanna F. Ziegel.
Source: https://arxiv.org/abs/2106.15369 (arXiv:2106.15369v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: This Lean 4 formalization is an AI-generated derivative adapted from the
  source preprint above. Pursuant to CC BY 4.0 §5, the source work is provided as-is without
  warranty of any kind, and no endorsement by the original authors is implied.
-/

public import PaperLib.Statistics.IsotonicRegression.Identification
import Papers.arxiv_2106_15369.MixtureLoss

/-!
# Isotonic Regression on Totally Ordered Covariates (Section 3.1)

This module formalizes Section 3.1 of Mühlemann and Ziegel
(`arXiv:2106.15369v1`):

* `isoBregmanObj`: the bivariate isotonic regression objective (eq. (6)) over
  `g₁ ∈ isotoneCone z` and `g₂ ∈ antitoneCone z`.
* `prop_fixgi_antitone`, `prop_fixgi_antitone_unique`, and `prop_fixgi_isotone`:
  Proposition 3.1, characterizing optimal `gHat₂` for fixed `g₁` via
  `antitoneLSE` and optimal `gHat₁` for fixed `g₂` via `[isotoneIdLower, isotoneIdUpper]`.
* `cor_singleton_exists` and `cor_singleton`: Corollary 3.2, proving
  existence of a global minimizer with coupled `min`--`max` / `max`--`min` optimality equations
  for decreasing positive `h`, and characterizing every global minimizer when `h` is strictly
  decreasing and `T` is singleton-valued.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2106_15369

/-! ### Bivariate isotonic objective and Proposition 3.1 -/

/-- Bivariate isotonic regression objective (eq. (6) of `arXiv:2106.15369v1`):
`∑_{i=1}^n (H(g₂(z_i)) + h(g₂(z_i))(L(g₁(z_i), y_i) - g₂(z_i)))`. -/
@[nolint defsWithUnderscore]
noncomputable def isoBregmanObj {n : ℕ} (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (g₁ g₂ y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, bregmanBayesScore (fun _ _ ↦ 0) L h (g₁ i) (g₂ i) (y i)

theorem isoBregmanObj_def {n : ℕ} (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (g₁ g₂ y : Fin n → ℝ) :
    isoBregmanObj L h g₁ g₂ y =
      ∑ i : Fin n,
        ((∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (L (g₁ i) (y i) - g₂ i)) := by
  simp only [isoBregmanObj, bregmanBayesScore_apply, zero_add]

private lemma bregman_second_diff (h : ℝ → ℝ) (ℓ b x₂ : ℝ) :
    ((∫ u in (0 : ℝ)..x₂, h u) + h x₂ * (ℓ - x₂)) -
      ((∫ u in (0 : ℝ)..b, h u) + h b * (ℓ - b)) =
    (h x₂ - h b) * (ℓ - b) +
      ((∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) - h x₂ * (x₂ - b)) := by
  ring

private lemma bregman_concave_nonneg {h : ℝ → ℝ} (hh : Antitone h) (b x₂ : ℝ) :
    0 ≤ (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) - h x₂ * (x₂ - b) := by
  have hint2 : IntervalIntegrable h volume 0 b := hh.intervalIntegrable
  have hint3 : IntervalIntegrable h volume b x₂ := hh.intervalIntegrable
  have hsub : (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) = ∫ u in b..x₂, h u :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsub]
  rcases le_total b x₂ with hbx | hxb
  · have hconst : ∫ _ in b..x₂, h x₂ = h x₂ * (x₂ - b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hpos : 0 ≤ ∫ u in b..x₂, (h u - h x₂) := by
      refine intervalIntegral.integral_nonneg hbx fun u hu ↦ ?_
      exact sub_nonneg.mpr (hh hu.2)
    rw [intervalIntegral.integral_sub hint3 intervalIntegrable_const, hconst] at hpos
    linarith
  · rw [intervalIntegral.integral_symm x₂ b]
    have hconst : ∫ _ in x₂..b, h x₂ = h x₂ * (b - x₂) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hpos : 0 ≤ ∫ u in x₂..b, (h x₂ - h u) := by
      refine intervalIntegral.integral_nonneg hxb fun u hu ↦ ?_
      exact sub_nonneg.mpr (hh hu.1)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint3.symm, hconst] at hpos
    linarith

private lemma bregman_concave_pos {h : ℝ → ℝ} (hh : StrictAnti h) {b x₂ : ℝ} (hne : x₂ ≠ b) :
    0 < (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) - h x₂ * (x₂ - b) := by
  have hint2 : IntervalIntegrable h volume 0 b := hh.antitone.intervalIntegrable
  have hint3 : IntervalIntegrable h volume b x₂ := hh.antitone.intervalIntegrable
  have hsub : (∫ u in (0 : ℝ)..x₂, h u) - (∫ u in (0 : ℝ)..b, h u) = ∫ u in b..x₂, h u :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsub]
  rcases lt_or_gt_of_ne hne.symm with hbx | hxb
  · let m := (b + x₂) / 2
    have hm_def : m = (b + x₂) / 2 := rfl
    have hbm : b < m := by linarith
    have hmx : m < x₂ := by linarith
    have h1 : IntervalIntegrable h volume b m := hh.antitone.intervalIntegrable
    have h2 : IntervalIntegrable h volume m x₂ := hh.antitone.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h1_ge : h m * (m - b) ≤ ∫ u in b..m, h u := by
      have hc : ∫ _ in b..m, h m = h m * (m - b) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hbm.le intervalIntegrable_const h1
        fun u hu ↦ hh.antitone hu.2
    have h2_ge : h x₂ * (x₂ - m) ≤ ∫ u in m..x₂, h u := by
      have hc : ∫ _ in m..x₂, h x₂ = h x₂ * (x₂ - m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hmx.le intervalIntegrable_const h2
        fun u hu ↦ hh.antitone hu.2
    have hpos : 0 < (h m - h x₂) * (m - b) := mul_pos (sub_pos.mpr (hh hmx)) (sub_pos.mpr hbm)
    linarith
  · let m := (x₂ + b) / 2
    have hm_def : m = (x₂ + b) / 2 := rfl
    have hxm : x₂ < m := by linarith
    have hmb : m < b := by linarith
    rw [intervalIntegral.integral_symm x₂ b]
    have h1 : IntervalIntegrable h volume x₂ m := hh.antitone.intervalIntegrable
    have h2 : IntervalIntegrable h volume m b := hh.antitone.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h1_le : ∫ u in x₂..m, h u ≤ h x₂ * (m - x₂) := by
      have hc : ∫ _ in x₂..m, h x₂ = h x₂ * (m - x₂) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hxm.le h1 intervalIntegrable_const
        fun u hu ↦ hh.antitone hu.1
    have h2_le : ∫ u in m..b, h u ≤ h m * (b - m) := by
      have hc : ∫ _ in m..b, h m = h m * (b - m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hmb.le h2 intervalIntegrable_const
        fun u hu ↦ hh.antitone hu.1
    have hpos : 0 < (h x₂ - h m) * (b - m) := mul_pos (sub_pos.mpr (hh hxm)) (sub_pos.mpr hmb)
    linarith

private lemma neg_antitone_comp_mem_antitoneCone {n : ℕ} {X : Type*} [LE X] {z : Fin n → X}
    {h : ℝ → ℝ} (hh : Antitone h) {g₂ : Fin n → ℝ} (hg₂ : g₂ ∈ antitoneCone z) :
    (fun i ↦ -h (g₂ i)) ∈ antitoneCone z :=
  fun _ _ hij ↦ neg_le_neg (hh (hg₂ hij))

private lemma sum_comp_antitoneLSE_mul_sub_eq_zero {n : ℕ} {X : Type*} [LE X] (z : Fin n → X)
    (h : ℝ → ℝ) (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, h (antitoneLSE z (fun _ ↦ 1) ℓ i) * (ℓ i - antitoneLSE z (fun _ ↦ 1) ℓ i) = 0 := by
  have h0 := sum_mul_comp_antitoneLSE_mul_sub_eq_zero (x := z) (z := ℓ)
    (fun _ ↦ zero_lt_one) h
  simpa only [one_mul] using h0

/-- **Proposition 3.1(a)**: For fixed `g₁ : Fin n → ℝ`, setting
`ℓ_i = L(g₁(z_i), y_i)`, the antitonic least-squares regression estimator
`gHat₂ = antitoneLSE z (fun _ ↦ 1) ℓ` lies in `antitoneCone z`, satisfies the `min`--`max` /
`max`--`min` representations, and minimizes `g₂ ↦ isoBregmanObj L h g₁ g₂ y` over
`antitoneCone z`. -/
theorem prop_fixgi_antitone {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) (L : ℝ → ℝ → ℝ)
    {h : ℝ → ℝ} (hh : Antitone h) (g₁ y : Fin n → ℝ) :
    let ℓ : Fin n → ℝ := fun i ↦ L (g₁ i) (y i)
    let gHat₂ : Fin n → ℝ := antitoneLSE z (fun _ ↦ 1) ℓ
    gHat₂ ∈ antitoneCone z ∧
    (∀ j : Fin n,
      gHat₂ j =
        -((lowerSetsContaining z j).inf' (lowerSetsContaining_nonempty z j) fun L' ↦
          (upperSetsContaining z j).sup' (upperSetsContaining_nonempty z j) fun U ↦
            weightedMean (fun _ ↦ (1 : ℝ)) (fun i ↦ -ℓ i) (U ∩ L')) ∧
      gHat₂ j =
        -((upperSetsContaining z j).sup' (upperSetsContaining_nonempty z j) fun U ↦
          (lowerSetsContaining z j).inf' (lowerSetsContaining_nonempty z j) fun L' ↦
            weightedMean (fun _ ↦ (1 : ℝ)) (fun i ↦ -ℓ i) (U ∩ L'))) ∧
    IsMinOn (fun g₂ ↦ isoBregmanObj L h g₁ g₂ y) (antitoneCone z) gHat₂ := by
  intro ℓ gHat₂
  refine ⟨antitoneLSE_mem_antitoneCone z (fun _ ↦ 1) ℓ, fun j ↦ ?_, fun g₂ hg₂ ↦ ?_⟩
  · have hanti : antitoneLSE z (fun _ ↦ 1) ℓ j = -isotoneLSE z (fun _ ↦ 1) (-ℓ) j := by
      rw [isotoneLSE_apply, neg_neg, neg_neg]
    have h1 := isotoneLSE_eq_inf'_sup' (x := z) (fun _ ↦ zero_lt_one) (-ℓ) j
    have h2 := isotoneLSE_eq_sup'_inf' (x := z) (fun _ ↦ zero_lt_one) (-ℓ) j
    refine ⟨?_, ?_⟩
    · change antitoneLSE z (fun _ ↦ 1) ℓ j = _
      rw [hanti, h1]
      refine congrArg Neg.neg
        (Finset.inf'_congr (lowerSetsContaining_nonempty z j) rfl fun L' _ ↦ ?_)
      refine Finset.sup'_congr (upperSetsContaining_nonempty z j) rfl fun U _ ↦ ?_
      simp only [Finset.inter_comm L' U]
      rfl
    · change antitoneLSE z (fun _ ↦ 1) ℓ j = _
      rw [hanti, h2]
      refine congrArg Neg.neg
        (Finset.sup'_congr (upperSetsContaining_nonempty z j) rfl fun U _ ↦ ?_)
      refine Finset.inf'_congr (lowerSetsContaining_nonempty z j) rfl fun L' _ ↦ ?_
      simp only [Finset.inter_comm U L']
      rfl
  · change isoBregmanObj L h g₁ gHat₂ y ≤ isoBregmanObj L h g₁ g₂ y
    rw [← sub_nonneg, isoBregmanObj_def, isoBregmanObj_def, ← Finset.sum_sub_distrib]
    have hpoint :
        (∑ i : Fin n,
          (((∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (ℓ i - g₂ i)) -
            ((∫ u in (0 : ℝ)..(gHat₂ i), h u) + h (gHat₂ i) * (ℓ i - gHat₂ i)))) =
        (∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) +
          ∑ i : Fin n,
            ((∫ u in (0 : ℝ)..(g₂ i), h u) -
              (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
              h (g₂ i) * (g₂ i - gHat₂ i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ bregman_second_diff h (ℓ i) (gHat₂ i) (g₂ i)
    have hvar := variational_antitoneLSE (z := ℓ) (fun _ ↦ zero_lt_one)
      (neg_antitone_comp_mem_antitoneCone hh hg₂)
    have hself := sum_mul_sub_antitoneLSE_mul_self (x := z) (fun _ ↦ zero_lt_one) ℓ
    have hcomp := sum_comp_antitoneLSE_mul_sub_eq_zero z h ℓ
    have hlin : 0 ≤ ∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i) := by
      have hsum_eq :
          (∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) =
          -(∑ i : Fin n, 1 * (ℓ i - gHat₂ i) * (-h (g₂ i) - gHat₂ i)) -
            (∑ i : Fin n, 1 * (ℓ i - gHat₂ i) * gHat₂ i) -
            (∑ i : Fin n, h (gHat₂ i) * (ℓ i - gHat₂ i)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [gHat₂]; ring
      rw [hsum_eq, hself, hcomp]
      linarith
    have hdiv : 0 ≤ ∑ i : Fin n,
        ((∫ u in (0 : ℝ)..(g₂ i), h u) -
          (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
          h (g₂ i) * (g₂ i - gHat₂ i)) :=
      Finset.sum_nonneg fun i _ ↦ bregman_concave_nonneg hh (gHat₂ i) (g₂ i)
    rw [hpoint]
    linarith

/-- Uniqueness of the optimal antitonic `gHat₂` in Proposition 3.1(a) when `h` is strictly
decreasing. -/
theorem prop_fixgi_antitone_unique {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) (L : ℝ → ℝ → ℝ)
    {h : ℝ → ℝ} (hh : StrictAnti h) (g₁ y : Fin n → ℝ) {g₂ : Fin n → ℝ}
    (hg₂ : g₂ ∈ antitoneCone z)
    (hne : g₂ ≠ antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁ i) (y i))) :
    isoBregmanObj L h g₁ (antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁ i) (y i))) y <
      isoBregmanObj L h g₁ g₂ y := by
  let ℓ : Fin n → ℝ := fun i ↦ L (g₁ i) (y i)
  let gHat₂ : Fin n → ℝ := antitoneLSE z (fun _ ↦ 1) ℓ
  rw [← sub_pos, isoBregmanObj_def, isoBregmanObj_def, ← Finset.sum_sub_distrib]
  have hpoint :
      (∑ i : Fin n,
        (((∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (ℓ i - g₂ i)) -
          ((∫ u in (0 : ℝ)..(gHat₂ i), h u) + h (gHat₂ i) * (ℓ i - gHat₂ i)))) =
      (∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) +
        ∑ i : Fin n,
          ((∫ u in (0 : ℝ)..(g₂ i), h u) -
            (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
            h (g₂ i) * (g₂ i - gHat₂ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ bregman_second_diff h (ℓ i) (gHat₂ i) (g₂ i)
  have hvar := variational_antitoneLSE (z := ℓ) (fun _ ↦ zero_lt_one)
    (neg_antitone_comp_mem_antitoneCone hh.antitone hg₂)
  have hself := sum_mul_sub_antitoneLSE_mul_self (x := z) (fun _ ↦ zero_lt_one) ℓ
  have hcomp := sum_comp_antitoneLSE_mul_sub_eq_zero z h ℓ
  have hlin : 0 ≤ ∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i) := by
    have hsum_eq :
        (∑ i : Fin n, (h (g₂ i) - h (gHat₂ i)) * (ℓ i - gHat₂ i)) =
        -(∑ i : Fin n, 1 * (ℓ i - gHat₂ i) * (-h (g₂ i) - gHat₂ i)) -
          (∑ i : Fin n, 1 * (ℓ i - gHat₂ i) * gHat₂ i) -
          (∑ i : Fin n, h (gHat₂ i) * (ℓ i - gHat₂ i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [gHat₂]; ring
    rw [hsum_eq, hself, hcomp]
    linarith
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g₂ j ≠ gHat₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hdiv : 0 < ∑ i : Fin n,
      ((∫ u in (0 : ℝ)..(g₂ i), h u) -
        (∫ u in (0 : ℝ)..(gHat₂ i), h u) -
        h (g₂ i) * (g₂ i - gHat₂ i)) :=
    Finset.sum_pos' (fun i _ ↦ bregman_concave_nonneg hh.antitone (gHat₂ i) (g₂ i))
      ⟨j, Finset.mem_univ j, bregman_concave_pos hh hj⟩
  rw [hpoint]
  linarith

private lemma isoBregmanObj_eq_const_add_weighted_loss {n : ℕ} (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (g₁ g₂ y : Fin n → ℝ) :
    isoBregmanObj L h g₁ g₂ y =
      (∑ i : Fin n, ((∫ u in (0 : ℝ)..(g₂ i), h u) - h (g₂ i) * g₂ i)) +
        ∑ i : Fin n, h (g₂ i) * L (g₁ i) (y i) := by
  rw [isoBregmanObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Proposition 3.1(b)**: For fixed `g₂ : Fin n → ℝ` with weights
`w_i = h(g₂(z_i)) ≥ 0`, `isotoneIdLower z V w y` minimizes `g₁ ↦ isoBregmanObj L h g₁ g₂ y`
over `isotoneCone z`, and when `H₁` puts positive mass on every nonempty open interval, every
minimizer `gHat₁ ∈ isotoneCone z` satisfies
`isotoneIdLower z V w y j ≤ gHat₁ j ≤ isotoneIdUpper z V w y j`. -/
theorem prop_fixgi_isotone {n : ℕ} {X : Type*} [LE X] (z : Fin n → X) {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {h : ℝ → ℝ} (g₂ y : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ h (g₂ i))
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, h (g₂ i) * V a (y i) < 0) ∧
      (∃ b, 0 < ∑ i ∈ S, h (g₂ i) * V b (y i))) :
    let w : Fin n → ℝ := fun i ↦ h (g₂ i)
    isotoneIdLower z V w y ∈ isotoneCone z ∧
    IsMinOn (fun g₁ ↦ isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) (isotoneCone z)
      (isotoneIdLower z V w y) ∧
    ((∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) →
      ∀ {gHat₁ : Fin n → ℝ}, gHat₁ ∈ isotoneCone z →
        IsMinOn (fun g₁ ↦ isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) (isotoneCone z) gHat₁ →
        ∀ j : Fin n, isotoneIdLower z V w y j ≤ gHat₁ j ∧ gHat₁ j ≤ isotoneIdUpper z V w y j) := by
  intro w
  refine ⟨isotoneIdLower_mem_isotoneCone hV hw hbracket, fun g₁ hg₁ ↦ ?_,
    fun hH₁ {gHat₁} hgHat₁ hmin j ↦ ?_⟩
  · change isoBregmanObj (mixtureIdLoss V H₁) h (isotoneIdLower z V w y) g₂ y ≤
      isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y
    rw [isoBregmanObj_eq_const_add_weighted_loss, isoBregmanObj_eq_const_add_weighted_loss]
    linarith [sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hg₁]
  · have hmin' : IsMinOn (fun g ↦ ∑ i, w i * mixtureIdLoss V H₁ (g i) (y i))
        (isotoneCone z) gHat₁ := by
      intro g hg
      have hle := hmin hg
      change isoBregmanObj (mixtureIdLoss V H₁) h gHat₁ g₂ y ≤
        isoBregmanObj (mixtureIdLoss V H₁) h g g₂ y at hle
      rw [isoBregmanObj_eq_const_add_weighted_loss, isoBregmanObj_eq_const_add_weighted_loss] at hle
      change ∑ i, h (g₂ i) * mixtureIdLoss V H₁ (gHat₁ i) (y i) ≤
        ∑ i, h (g₂ i) * mixtureIdLoss V H₁ (g i) (y i)
      linarith
    exact ⟨isotoneIdLower_le_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin' j,
      le_isotoneIdUpper_of_isMinOn hV hH₁ hw hbracket hgHat₁ hmin' j⟩

/-! ### Corollary 3.2: Existence and optimality equations for singleton-valued `T` -/

private lemma abs_mixtureIdLoss_le_on_Icc {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    (a₀ b₀ y₀ : ℝ) :
    ∃ M : ℝ, ∀ x₁ ∈ Icc a₀ b₀, |mixtureIdLoss V H₁ x₁ y₀| ≤ M := by
  let a' := min a₀ y₀
  let b' := max b₀ y₀
  let C := max |V a' y₀| |V b' y₀|
  refine ⟨C * H₁.real (Icc a' b'), fun x₁ hx₁ ↦ ?_⟩
  have hsupp : ∀ η ∉ Icc a' b', elemIdScore V η x₁ y₀ = 0 := by
    intro η hη
    rw [mem_Icc, not_and_or, not_le, not_le] at hη
    rcases hη with hlt | hgt
    · have h1 : η ≤ x₁ := (lt_of_lt_of_le hlt ((min_le_left a₀ y₀).trans hx₁.1)).le
      have h2 : η ≤ y₀ := (lt_of_lt_of_le hlt (min_le_right a₀ y₀)).le
      simp only [elemIdScore_def, h1, h2, ↓reduceIte, sub_self, zero_mul]
    · have h1 : ¬ η ≤ x₁ := not_le.mpr (lt_of_le_of_lt (hx₁.2.trans (le_max_left b₀ y₀)) hgt)
      have h2 : ¬ η ≤ y₀ := not_le.mpr (lt_of_le_of_lt (le_max_right b₀ y₀) hgt)
      simp only [elemIdScore_def, h1, h2, ↓reduceIte, sub_self, zero_mul]
  have hbound : ∀ η ∈ Icc a' b', ‖elemIdScore V η x₁ y₀‖ ≤ C := by
    intro η hη
    rw [Real.norm_eq_abs, elemIdScore_def, abs_mul]
    have hdiff : |(if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y₀ then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hVab : |V η y₀| ≤ C := by
      rw [abs_le]
      have h1 : V a' y₀ ≤ V η y₀ := hmono y₀ hη.1
      have h2 : V η y₀ ≤ V b' y₀ := hmono y₀ hη.2
      constructor
      · linarith [neg_abs_le (V a' y₀), le_max_left |V a' y₀| |V b' y₀|]
      · linarith [le_abs_self (V b' y₀), le_max_right |V a' y₀| |V b' y₀|]
    calc |(if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y₀ then (1 : ℝ) else 0)| * |V η y₀|
        ≤ 1 * |V η y₀| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      _ = |V η y₀| := one_mul _
      _ ≤ C := hVab
  rw [mixtureIdLoss_def, ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hbound

private lemma tendsto_mixtureIdLoss_sub_of_ge {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    {c y₀ : ℝ} {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (nhds c)) (hu_ge : ∀ k, c ≤ u k) :
    Tendsto (fun k ↦ mixtureIdLoss V H₁ c y₀ - mixtureIdLoss V H₁ (u k) y₀) atTop (nhds 0) := by
  have heq : (fun k ↦ mixtureIdLoss V H₁ c y₀ - mixtureIdLoss V H₁ (u k) y₀) =
      fun k ↦ ∫ η, ((if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)) *
        V η y₀ ∂H₁ :=
    funext fun k ↦ mixtureIdLoss_sub_mixtureIdLoss hmono H₁ c (u k) y₀
  rw [heq]
  let C := max |V c y₀| |V (c + 1) y₀|
  let bound : ℝ → ℝ := (Icc c (c + 1)).indicator (fun _ ↦ C)
  have hbound_int : Integrable bound H₁ :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  suffices h : Tendsto (fun k ↦ ∫ η, ((if η ≤ c then (1 : ℝ) else 0) -
      (if η ≤ u k then (1 : ℝ) else 0)) * V η y₀ ∂H₁) atTop (nhds (∫ _ : ℝ, (0 : ℝ) ∂H₁)) by
    simpa only [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (ι := ℕ) (l := atTop) bound ?_ ?_
    hbound_int ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    exact (((measurable_const.ite measurableSet_Iic measurable_const).sub
      (measurable_const.ite measurableSet_Iic measurable_const)).mul
      (hmono y₀).measurable).aestronglyMeasurable
  · have hev : ∀ᶠ k in atTop, u k < c + 1 := hu_lim (Iio_mem_nhds (by linarith))
    filter_upwards [hev] with k hk_lt
    refine ae_of_all H₁ fun η ↦ ?_
    have hk_le : c ≤ u k := hu_ge k
    dsimp only [bound]
    by_cases hη : η ∈ Icc c (c + 1)
    · rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hη]
      have hdiff : |(if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hVc : |V η y₀| ≤ C := by
        rw [abs_le]
        have h1 : V c y₀ ≤ V η y₀ := hmono y₀ hη.1
        have h2 : V η y₀ ≤ V (c + 1) y₀ := hmono y₀ hη.2
        constructor
        · linarith [neg_abs_le (V c y₀), le_max_left |V c y₀| |V (c + 1) y₀|]
        · linarith [le_abs_self (V (c + 1) y₀), le_max_right |V c y₀| |V (c + 1) y₀|]
      calc |(if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)| * |V η y₀|
          ≤ 1 * |V η y₀| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        _ = |V η y₀| := one_mul _
        _ ≤ C := hVc
    · rw [indicator_of_notMem hη, Real.norm_eq_abs]
      rw [mem_Icc, not_and_or, not_le, not_le] at hη
      rcases hη with hlt | hgt
      · have h1 : η ≤ c := hlt.le
        have h2 : η ≤ u k := h1.trans hk_le
        simp [h1, h2]
      · have h1 : ¬ η ≤ c := not_le.mpr (lt_trans (by linarith) hgt)
        have h2 : ¬ η ≤ u k := not_le.mpr (lt_trans hk_lt hgt)
        simp [h1, h2]
  · refine ae_of_all H₁ fun η ↦ ?_
    by_cases hη : η ≤ c
    · have hzero : ∀ k, ((if η ≤ c then (1 : ℝ) else 0) -
          (if η ≤ u k then (1 : ℝ) else 0)) * V η y₀ = 0 := fun k ↦ by
        simp [hη, hη.trans (hu_ge k)]
      simp [hzero]
    · have hnot_c : c < η := not_le.mp hη
      have hev : ∀ᶠ k in atTop, u k < η := hu_lim (Iio_mem_nhds hnot_c)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      simp [hη, not_le.mpr hk]

private lemma tendsto_mixtureIdLoss_sub_of_lt {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    {c y₀ : ℝ} {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (nhds c)) (hu_lt : ∀ k, u k < c) :
    Tendsto (fun k ↦ mixtureIdLoss V H₁ c y₀ - mixtureIdLoss V H₁ (u k) y₀) atTop
      (nhds (H₁.real {c} * V c y₀)) := by
  have heq : (fun k ↦ mixtureIdLoss V H₁ c y₀ - mixtureIdLoss V H₁ (u k) y₀) =
      fun k ↦ ∫ η, ((if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)) *
        V η y₀ ∂H₁ :=
    funext fun k ↦ mixtureIdLoss_sub_mixtureIdLoss hmono H₁ c (u k) y₀
  have hlim_int : (∫ η, ({c} : Set ℝ).indicator (fun _ ↦ V c y₀) η ∂H₁) =
      H₁.real {c} * V c y₀ := by
    rw [integral_indicator (measurableSet_singleton c), setIntegral_const, smul_eq_mul]
  rw [heq, ← hlim_int]
  let C := max |V (c - 1) y₀| |V c y₀|
  let bound : ℝ → ℝ := (Icc (c - 1) c).indicator (fun _ ↦ C)
  have hbound_int : Integrable bound H₁ :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (ι := ℕ) (l := atTop) bound ?_ ?_
    hbound_int ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    exact (((measurable_const.ite measurableSet_Iic measurable_const).sub
      (measurable_const.ite measurableSet_Iic measurable_const)).mul
      (hmono y₀).measurable).aestronglyMeasurable
  · have hev : ∀ᶠ k in atTop, c - 1 < u k := hu_lim (Ioi_mem_nhds (by linarith))
    filter_upwards [hev] with k hk_gt
    refine ae_of_all H₁ fun η ↦ ?_
    have hk_lt : u k < c := hu_lt k
    dsimp only [bound]
    by_cases hη : η ∈ Icc (c - 1) c
    · rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hη]
      have hdiff : |(if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hVc : |V η y₀| ≤ C := by
        rw [abs_le]
        have h1 : V (c - 1) y₀ ≤ V η y₀ := hmono y₀ hη.1
        have h2 : V η y₀ ≤ V c y₀ := hmono y₀ hη.2
        constructor
        · linarith [neg_abs_le (V (c - 1) y₀), le_max_left |V (c - 1) y₀| |V c y₀|]
        · linarith [le_abs_self (V c y₀), le_max_right |V (c - 1) y₀| |V c y₀|]
      calc |(if η ≤ c then (1 : ℝ) else 0) - (if η ≤ u k then (1 : ℝ) else 0)| * |V η y₀|
          ≤ 1 * |V η y₀| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        _ = |V η y₀| := one_mul _
        _ ≤ C := hVc
    · rw [indicator_of_notMem hη, Real.norm_eq_abs]
      rw [mem_Icc, not_and_or, not_le, not_le] at hη
      rcases hη with hlt | hgt
      · have h1 : η ≤ c := (lt_trans hlt (by linarith)).le
        have h2 : η ≤ u k := (lt_trans hlt hk_gt).le
        simp [h1, h2]
      · have h1 : ¬ η ≤ c := not_le.mpr hgt
        have h2 : ¬ η ≤ u k := not_le.mpr (lt_trans hk_lt hgt)
        simp [h1, h2]
  · refine ae_of_all H₁ fun η ↦ ?_
    rcases lt_trichotomy η c with hlt | heq_η | hgt
    · rw [indicator_of_notMem (by simp [hlt.ne])]
      have hev : ∀ᶠ k in atTop, η < u k := hu_lim (Ioi_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      simp [hlt.le, hk.le]
    · rw [heq_η, indicator_of_mem (mem_singleton c)]
      have hconst : (fun k ↦ ((if c ≤ c then (1 : ℝ) else 0) -
          (if c ≤ u k then (1 : ℝ) else 0)) * V c y₀) = fun _ ↦ V c y₀ := funext fun k ↦ by
        simp [not_le.mpr (hu_lt k)]
      rw [hconst]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (by simp [hgt.ne'])]
      have hzero : ∀ k, ((if η ≤ c then (1 : ℝ) else 0) -
          (if η ≤ u k then (1 : ℝ) else 0)) * V η y₀ = 0 := fun k ↦ by
        simp [not_le.mpr hgt, not_le.mpr (lt_trans (hu_lt k) hgt)]
      simp [hzero]

private lemma tendsto_finset_sum_local {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (nhds (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun k ↦ ∑ i ∈ insert a s, f i k) = fun k ↦ f a k + ∑ i ∈ s, f i k := by
      ext k; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma geFinset_mem_inducedUpperSets_local {n : ℕ} {X : Type*} [LE X] {z : Fin n → X}
    {g : Fin n → ℝ} (hg : g ∈ isotoneCone z) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets z := by
  rw [mem_inducedUpperSets_iff, isInducedUpperSet_iff]
  intro i j hi hij
  rw [mem_geFinset_iff] at hi ⊢
  exact hi.trans (hg hij)

private lemma geFinset_isotoneIdLower_isMin_local {n : ℕ} {X : Type*} [LE X] {z : Fin n → X}
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {w y : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset (Fin n), S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) {U : Finset (Fin n)} (hU : U ∈ inducedUpperSets z) :
    ∑ i ∈ geFinset (isotoneIdLower z V w y) η, w i * V η (y i) ≤ ∑ i ∈ U, w i * V η (y i) := by
  let g : Fin n → ℝ := fun i ↦ if i ∈ U then η else η - 1
  have hg : g ∈ isotoneCone z := by
    intro i j hij
    dsimp only [g]
    by_cases hi : i ∈ U
    · have hj : j ∈ U := (mem_inducedUpperSets_iff.mp hU) hi hij
      simp [hi, hj]
    · by_cases hj : j ∈ U <;> simp [hi, hj]
  have hmin := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := Measure.dirac η)
    hV hw hbracket hg
  have hsum_dirac : ∀ a : Fin n → ℝ,
      (∑ j : Fin n, w j * mixtureIdLoss V (Measure.dirac η) (a j) (y j)) =
      (∑ j ∈ geFinset a η, w j * V η (y j)) -
        ∑ j : Fin n, w j * ((if η ≤ y j then (1 : ℝ) else 0) * V η (y j)) := by
    intro a
    have hterm : ∀ j : Fin n,
        w j * mixtureIdLoss V (Measure.dirac η) (a j) (y j) =
        (if η ≤ a j then w j * V η (y j) else 0) -
          w j * ((if η ≤ y j then (1 : ℝ) else 0) * V η (y j)) := by
      intro j
      rw [mixtureIdLoss_def, integral_dirac _ η, elemIdScore_def]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, geFinset_def, Finset.sum_filter]
  have hU_eq : geFinset g η = U := by
    ext i
    simp only [mem_geFinset_iff, g]
    by_cases hi : i ∈ U <;> simp [hi]
  rw [hsum_dirac, hsum_dirac, hU_eq] at hmin
  linarith

private lemma intervalIntegral_antitone_lower_bound {h : ℝ → ℝ}
    (hh_pos : ∀ r : ℝ, 0 < h r) (hh_anti : Antitone h) {M_low r : ℝ}
    (hr_low : M_low ≤ r) :
    (∫ u in (0 : ℝ)..M_low, h u) ≤ ∫ u in (0 : ℝ)..r, h u := by
  have h1 : IntervalIntegrable h volume 0 M_low := hh_anti.intervalIntegrable
  have h2 : IntervalIntegrable h volume M_low r := hh_anti.intervalIntegrable
  have hsub := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 ≤ ∫ u in M_low..r, h u :=
    intervalIntegral.integral_nonneg hr_low fun u _ ↦ (hh_pos u).le
  linarith

/-- Existence of a global minimizer `(gHat₁, gHat₂) ∈ isotoneCone z ×ˢ antitoneCone z` of
`isoBregmanObj (mixtureIdLoss V H₁) h · · y` for any decreasing positive `h` and locally finite
measure `H₁`, with `gHat₂ = antitoneLSE z 1 (L(gHat₁, y))`. -/
theorem cor_singleton_exists {n : ℕ} (hn : 0 < n) {X : Type*} [LE X] (z : Fin n → X)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {h : ℝ → ℝ} (hh_pos : ∀ r : ℝ, 0 < h r) (hh_anti : Antitone h) (y : Fin n → ℝ)
    (hbracket_all : ∀ (S : Finset (Fin n)), S.Nonempty → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i))) :
    ∃ gHat₁ ∈ isotoneCone z, ∃ gHat₂ ∈ antitoneCone z,
      (∀ g₁ ∈ isotoneCone z, ∀ g₂ ∈ antitoneCone z,
        isoBregmanObj (mixtureIdLoss V H₁) h gHat₁ gHat₂ y ≤
          isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) ∧
      gHat₂ = antitoneLSE z (fun _ ↦ 1) (fun i ↦ mixtureIdLoss V H₁ (gHat₁ i) (y i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let L := mixtureIdLoss V H₁
  have hbr_a : ∀ i : Fin n, ∃ a, V a (y i) < 0 := by
    intro i
    obtain ⟨⟨a, ha⟩, _⟩ := hbracket_all {i} (Finset.singleton_nonempty i)
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    simp only [Finset.sum_singleton, one_mul] at ha
    exact ⟨a, ha⟩
  have hbr_b : ∀ i : Fin n, ∃ b, 0 < V b (y i) := by
    intro i
    obtain ⟨_, ⟨b, hb⟩⟩ := hbracket_all {i} (Finset.singleton_nonempty i)
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    simp only [Finset.sum_singleton, one_mul] at hb
    exact ⟨b, hb⟩
  choose a ha using hbr_a
  choose b hb using hbr_b
  let a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  let b₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty b
  have ha₀_lt : ∀ i : Fin n, V a₀ (y i) < 0 := fun i ↦
    lt_of_le_of_lt ((hV.monotone (y i)) (Finset.inf'_le _ (Finset.mem_univ i))) (ha i)
  have hb₀_gt : ∀ i : Fin n, 0 < V b₀ (y i) := fun i ↦
    lt_of_lt_of_le (hb i) ((hV.monotone (y i)) (Finset.le_sup' _ (Finset.mem_univ i)))
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    let i₀ : Fin n := ⟨0, hn⟩
    by_contra hgt; push Not at hgt
    have hmono := (hV.monotone (y i₀)) hgt.le
    linarith [ha₀_lt i₀, hb₀_gt i₀]
  have hbounds_id : ∀ (w : Fin n → ℝ), (∀ i, 0 < w i) → ∀ j : Fin n,
      isotoneIdLower z V w y j ∈ Icc a₀ b₀ := by
    intro w hw j
    refine ⟨?_, ?_⟩
    · rw [isotoneIdLower_def]
      have hU₀ : Finset.univ ∈ upperSetsContaining z j :=
        mem_upperSetsContaining_iff.mpr ⟨univ_mem_inducedUpperSets z, Finset.mem_univ j⟩
      refine le_trans (Finset.le_inf' (lowerSetsContaining_nonempty z j) _ fun L' hL' ↦ ?_)
        (Finset.le_sup' (f := fun U ↦ (lowerSetsContaining z j).inf'
          (lowerSetsContaining_nonempty z j) fun L' ↦ idFunctionalLower V w y (U ∩ L')) hU₀)
      have hne : (Finset.univ ∩ L').Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₀ hL'
      obtain ⟨_, hpos⟩ := hbracket_all (Finset.univ ∩ L') hne w hw
      refine le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ (hw i).le) hpos ?_
      exact Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hw i) (ha₀_lt i)) hne
    · rw [isotoneIdLower_def, Finset.sup'_le_iff]
      intro U hU
      have hL₀ : Finset.univ ∈ lowerSetsContaining z j :=
        mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets z, Finset.mem_univ j⟩
      refine le_trans (Finset.inf'_le _ hL₀) ?_
      have hne : (U ∩ Finset.univ).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL₀
      obtain ⟨hneg, hpos⟩ := hbracket_all (U ∩ Finset.univ) hne w hw
      refine le_trans (idFunctionalLower_le_idFunctionalUpper hV (fun i _ ↦ (hw i).le)
        hneg hpos) ?_
      have hpos_sum : 0 < ∑ i ∈ U ∩ Finset.univ, w i * V b₀ (y i) :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hb₀_gt i)) hne
      exact ((idFunctionalUpper_lt_iff hV (fun i _ ↦ (hw i).le) hneg hpos b₀).mpr hpos_sum).le
  have hL_bdd : ∀ i : Fin n, ∃ M_i : ℝ, ∀ x₁ ∈ Icc a₀ b₀, L x₁ (y i) ∈ Icc (-M_i) M_i := by
    intro i
    obtain ⟨M_i, hM_i⟩ := abs_mixtureIdLoss_le_on_Icc hV.monotone H₁ a₀ b₀ (y i)
    exact ⟨M_i, fun x₁ hx₁ ↦ abs_le.mp (hM_i x₁ hx₁)⟩
  choose M_L hL_mm using hL_bdd
  let M_high : ℝ := Finset.univ.sup' Finset.univ_nonempty M_L
  let M_low : ℝ := -M_high
  have hM_le : M_low ≤ M_high := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hmem := hL_mm i₀ a₀ (left_mem_Icc.mpr ha₀_le_b₀)
    have h0 : 0 ≤ M_L i₀ := by linarith [hmem.1, hmem.2]
    have hle : M_L i₀ ≤ M_high := Finset.le_sup' M_L (Finset.mem_univ i₀)
    dsimp only [M_low]
    linarith
  have hL_in : ∀ (g₁ : Fin n → ℝ), (∀ i, g₁ i ∈ Icc a₀ b₀) → ∀ i : Fin n,
      L (g₁ i) (y i) ∈ Icc M_low M_high := by
    intro g₁ hg₁ i
    have hmem := hL_mm i (g₁ i) (hg₁ i)
    have hle : M_L i ≤ M_high := Finset.le_sup' M_L (Finset.mem_univ i)
    exact ⟨by dsimp only [M_low]; linarith [hmem.1], hmem.2.trans hle⟩
  have hLSE_bounds : ∀ g₁ : Fin n → ℝ, (∀ i, g₁ i ∈ Icc a₀ b₀) → ∀ j : Fin n,
      antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁ i) (y i)) j ∈ Icc M_low M_high := by
    intro g₁ hg₁ j
    have hcell : ∀ i : Fin n, L (g₁ i) (y i) ∈ Icc M_low M_high := hL_in g₁ hg₁
    rw [antitoneLSE_eq_inf'_sup' (x := z) (fun _ ↦ zero_lt_one)]
    refine ⟨?_, ?_⟩
    · refine Finset.le_inf' _ _ fun U hU ↦ ?_
      have hL₀ : Finset.univ ∈ lowerSetsContaining z j :=
        mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets z, Finset.mem_univ j⟩
      refine le_trans ?_ (Finset.le_sup' _ hL₀)
      have hne : (U ∩ Finset.univ).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL₀
      rw [weightedMean_def, setWeight_def,
        le_div_iff₀ (Finset.sum_pos (fun _ _ ↦ zero_lt_one) hne), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by simpa only [mul_one, one_mul] using (hcell i).1
    · have hU₀ : Finset.univ ∈ upperSetsContaining z j :=
        mem_upperSetsContaining_iff.mpr ⟨univ_mem_inducedUpperSets z, Finset.mem_univ j⟩
      refine le_trans (Finset.inf'_le _ hU₀) (Finset.sup'_le _ _ fun L' hL' ↦ ?_)
      have hne : (Finset.univ ∩ L').Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₀ hL'
      rw [weightedMean_def, setWeight_def,
        div_le_iff₀ (Finset.sum_pos (fun _ _ ↦ zero_lt_one) hne), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by simpa only [mul_one, one_mul] using (hcell i).2
  have hreduce : ∀ g₁ ∈ isotoneCone z, ∀ g₂ ∈ antitoneCone z,
      ∃ g₁' ∈ isotoneCone z, ∃ g₂' ∈ antitoneCone z,
        g₁' = isotoneIdLower z V (fun i ↦ h (g₂' i)) y ∧
        (∀ i, g₁' i ∈ Icc a₀ b₀) ∧ (∀ i, g₂' i ∈ Icc M_low M_high) ∧
        isoBregmanObj L h g₁' g₂' y ≤ isoBregmanObj L h g₁ g₂ y := by
    intro g₁ hg₁ g₂ hg₂
    let w₂ : Fin n → ℝ := fun i ↦ h (g₂ i)
    have hw₂ : ∀ i, 0 < w₂ i := fun i ↦ hh_pos (g₂ i)
    let g₁a := isotoneIdLower z V w₂ y
    have hstep1 : isoBregmanObj L h g₁a g₂ y ≤ isoBregmanObj L h g₁ g₂ y :=
      (prop_fixgi_isotone z hV g₂ y (fun i ↦ (hw₂ i).le)
        (fun S hS ↦ hbracket_all S hS w₂ hw₂)).2.1 hg₁
    let g₂b := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁a i) (y i))
    have hstep2 : isoBregmanObj L h g₁a g₂b y ≤ isoBregmanObj L h g₁a g₂ y :=
      (prop_fixgi_antitone z L hh_anti g₁a y).2.2 hg₂
    let g₁c := isotoneIdLower z V (fun i ↦ h (g₂b i)) y
    have hstep3 : isoBregmanObj L h g₁c g₂b y ≤ isoBregmanObj L h g₁a g₂b y :=
      (prop_fixgi_isotone z hV g₂b y (fun i ↦ (hh_pos (g₂b i)).le)
        (fun S hS ↦ hbracket_all S hS _ (fun i ↦ hh_pos (g₂b i)))).2.1
        (isotoneIdLower_mem_isotoneCone hV (fun i ↦ (hw₂ i).le)
          (fun S hS ↦ hbracket_all S hS w₂ hw₂))
    refine ⟨g₁c, isotoneIdLower_mem_isotoneCone hV (fun i ↦ (hh_pos (g₂b i)).le)
        (fun S hS ↦ hbracket_all S hS _ (fun i ↦ hh_pos (g₂b i))),
      g₂b, antitoneLSE_mem_antitoneCone z _ _, rfl,
      hbounds_id (fun i ↦ h (g₂b i)) (fun i ↦ hh_pos (g₂b i)),
      hLSE_bounds g₁a (hbounds_id w₂ hw₂),
      hstep3.trans (hstep2.trans hstep1)⟩
  let S_obj : Set ℝ := {r : ℝ | ∃ g₁ ∈ isotoneCone z, ∃ g₂ ∈ antitoneCone z,
    r = isoBregmanObj L h g₁ g₂ y}
  have hS_ne : S_obj.Nonempty := ⟨isoBregmanObj L h 0 0 y, 0, fun _ _ _ ↦ le_rfl,
    0, fun _ _ _ ↦ le_rfl, rfl⟩
  let C_low : ℝ := n * ((∫ u in (0 : ℝ)..M_low, h u) + h M_low * (M_low - M_high))
  have hbox_lb : ∀ g₁ g₂ : Fin n → ℝ,
      (∀ i, g₁ i ∈ Icc a₀ b₀) → (∀ i, g₂ i ∈ Icc M_low M_high) →
      C_low ≤ isoBregmanObj L h g₁ g₂ y := by
    intro g₁ g₂ hg₁ hg₂
    rw [isoBregmanObj_def]
    have hterm : ∀ i : Fin n,
        (∫ u in (0 : ℝ)..M_low, h u) + h M_low * (M_low - M_high) ≤
          (∫ u in (0 : ℝ)..(g₂ i), h u) + h (g₂ i) * (L (g₁ i) (y i) - g₂ i) := by
      intro i
      have hint_lb := intervalIntegral_antitone_lower_bound hh_pos hh_anti (hg₂ i).1
      have hdiff_ge : M_low - M_high ≤ L (g₁ i) (y i) - g₂ i := by
        have hLi := hL_in g₁ hg₁ i
        linarith [hLi.1, (hg₂ i).2]
      have hh_le : h (g₂ i) ≤ h M_low := hh_anti (hg₂ i).1
      have hprod_lb : h M_low * (M_low - M_high) ≤ h (g₂ i) * (L (g₁ i) (y i) - g₂ i) := by
        have h1 : h M_low * (M_low - M_high) ≤ h (g₂ i) * (M_low - M_high) :=
          mul_le_mul_of_nonpos_right hh_le (by linarith [hM_le])
        have h2 : h (g₂ i) * (M_low - M_high) ≤ h (g₂ i) * (L (g₁ i) (y i) - g₂ i) :=
          mul_le_mul_of_nonneg_left hdiff_ge (hh_pos (g₂ i)).le
        exact h1.trans h2
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    dsimp only [C_low]
    linarith
  have hS_bdd : BddBelow S_obj := by
    refine ⟨C_low, ?_⟩
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    obtain ⟨g₁', _, g₂', _, _, hg₁'_b, hg₂'_b, hle⟩ := hreduce g₁ hg₁ g₂ hg₂
    exact (hbox_lb g₁' g₂' hg₁'_b hg₂'_b).trans hle
  let α : ℝ := sInf S_obj
  have hseq_exists : ∀ k : ℕ, ∃ (g₁ : Fin n → ℝ) (g₂ : Fin n → ℝ),
      g₁ ∈ isotoneCone z ∧ g₂ ∈ antitoneCone z ∧
      g₁ = isotoneIdLower z V (fun i ↦ h (g₂ i)) y ∧
      (∀ i, g₁ i ∈ Icc a₀ b₀) ∧ (∀ i, g₂ i ∈ Icc M_low M_high) ∧
      isoBregmanObj L h g₁ g₂ y < α + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right α hk_pos)
    obtain ⟨g₁', hg₁'_cone, g₂', hg₂'_cone, hg₁'_eq, hg₁'_b, hg₂'_b, hle⟩ :=
      hreduce g₁ hg₁ g₂ hg₂
    exact ⟨g₁', g₂', hg₁'_cone, hg₂'_cone, hg₁'_eq, hg₁'_b, hg₂'_b, lt_of_le_of_lt hle hlt⟩
  choose G₁ G₂ hG₁_cone hG₂_cone hG₁_id hG₁_b hG₂_b hobj_lt using hseq_exists
  let W : ℕ → Fin n → ℝ := fun k i ↦ h (G₂ k i)
  let B : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Set.pi Set.univ (fun _ ↦ Icc a₀ b₀) ×ˢ
    Set.pi Set.univ (fun _ ↦ Icc (h M_high) (h M_low))
  have hB_compact : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hGW_mem : ∀ k : ℕ, (G₁ k, W k) ∈ B := fun k ↦
    ⟨fun i _ ↦ hG₁_b k i, fun i _ ↦ ⟨hh_anti (hG₂_b k i).2, hh_anti (hG₂_b k i).1⟩⟩
  obtain ⟨⟨g₁_star, w_star⟩, _, φ, hφ_strict, hφ_lim⟩ :=
    hB_compact.tendsto_subseq hGW_mem
  let T_lt : ℕ → Finset (Fin n) := fun k ↦ Finset.univ.filter fun i ↦ G₁ (φ k) i < g₁_star i
  obtain ⟨S_lt, hS_inf⟩ := Finite.exists_infinite_fiber T_lt
  have hS_set_inf : (T_lt ⁻¹' {S_lt}).Infinite := Set.infinite_coe_iff.mp hS_inf
  obtain ⟨k₀, hk₀⟩ := hS_set_inf.nonempty
  choose next hnext_mem hnext_gt using fun m : ℕ ↦ hS_set_inf.exists_gt m
  let ψ : ℕ → ℕ := Nat.rec k₀ (fun _ p ↦ next p)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k)
  have hψ_mem : ∀ k : ℕ, T_lt (ψ k) = S_lt := by
    intro k
    induction k with
    | zero => exact hk₀
    | succ k _ => exact hnext_mem (ψ k)
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ_strict : StrictMono χ := hφ_strict.comp hψ_strict
  have hχ_lim : Tendsto (fun k ↦ (G₁ (χ k), W (χ k))) atTop (nhds (g₁_star, w_star)) :=
    hφ_lim.comp hψ_strict.tendsto_atTop
  have hG₁_lim : ∀ i : Fin n, Tendsto (fun k ↦ G₁ (χ k) i) atTop (nhds (g₁_star i)) :=
    fun i ↦ (((continuous_apply i).comp continuous_fst).continuousAt.tendsto).comp hχ_lim
  have hW_lim : ∀ i : Fin n, Tendsto (fun k ↦ W (χ k) i) atTop (nhds (w_star i)) :=
    fun i ↦ (((continuous_apply i).comp continuous_snd).continuousAt.tendsto).comp hχ_lim
  have hg₁_cone : g₁_star ∈ isotoneCone z := by
    intro i j hij
    exact le_of_tendsto_of_tendsto (hG₁_lim i) (hG₁_lim j)
      (Filter.Eventually.of_forall fun k ↦ (hG₁_cone (χ k)) hij)
  have hS_lt_iff : ∀ k : ℕ, ∀ i : Fin n, i ∈ S_lt ↔ G₁ (χ k) i < g₁_star i := by
    intro k i
    rw [← hψ_mem k]
    simp [T_lt, χ]
  let g₂_star : Fin n → ℝ := antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (g₁_star i) (y i))
  have hg₂_cone : g₂_star ∈ antitoneCone z := antitoneLSE_mem_antitoneCone z _ _
  have hstep_k : ∀ k : ℕ, isoBregmanObj L h g₁_star g₂_star y ≤
      isoBregmanObj L h (G₁ (χ k)) (G₂ (χ k)) y +
        ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)) := by
    intro k
    have hfix := (prop_fixgi_antitone z L hh_anti g₁_star y).2.2 (hG₂_cone (χ k))
    have hdiff : isoBregmanObj L h g₁_star (G₂ (χ k)) y =
        isoBregmanObj L h (G₁ (χ k)) (G₂ (χ k)) y +
          ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)) := by
      rw [isoBregmanObj_eq_const_add_weighted_loss, isoBregmanObj_eq_const_add_weighted_loss]
      have hmul :
          (∑ i : Fin n, W (χ k) i * L (g₁_star i) (y i)) -
            ∑ i : Fin n, W (χ k) i * L (G₁ (χ k) i) (y i) =
            ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [W]; ring
      linarith
    exact hfix.trans hdiff.le
  have hlim_tail : Tendsto
      (fun k ↦ ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)))
      atTop
      (nhds (∑ i ∈ S_lt, w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)))) := by
    have hsum_split :
        (∑ i ∈ S_lt, w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i))) =
          ∑ i : Fin n, if i ∈ S_lt then
            w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_split]
    refine tendsto_finset_sum_local Finset.univ _ _ fun i _ ↦ ?_
    by_cases hi : i ∈ S_lt
    · simp only [hi, ↓reduceIte]
      have hL_lim := tendsto_mixtureIdLoss_sub_of_lt hV.monotone H₁ (y₀ := y i) (hG₁_lim i)
        (fun k ↦ (hS_lt_iff k i).mp hi)
      exact (hW_lim i).mul hL_lim
    · simp only [hi, ↓reduceIte]
      have hge : ∀ k, g₁_star i ≤ G₁ (χ k) i := fun k ↦
        not_lt.mp (fun hlt ↦ hi ((hS_lt_iff k i).mpr hlt))
      have hL_lim := tendsto_mixtureIdLoss_sub_of_ge hV.monotone H₁ (y₀ := y i) (hG₁_lim i) hge
      simpa only [mul_zero] using (hW_lim i).mul hL_lim
  have hlevel_nonpos : ∀ c : ℝ,
      ∑ i ∈ S_lt.filter (fun i ↦ g₁_star i = c), w_star i * V c (y i) ≤ 0 := by
    intro c
    let I_c : Finset (Fin n) := S_lt.filter fun i ↦ g₁_star i = c
    by_cases hIc : I_c.Nonempty
    · let v : ℕ → ℝ := fun k ↦ I_c.inf' hIc (G₁ (χ k))
      have hv_lt : ∀ k : ℕ, v k < c := by
        intro k
        obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hIc (G₁ (χ k))
        have hi₀_S : i₀ ∈ S_lt := (Finset.mem_filter.mp hi₀_mem).1
        have hi₀_c : g₁_star i₀ = c := (Finset.mem_filter.mp hi₀_mem).2
        dsimp only [v]
        rw [hi₀_eq, ← hi₀_c]
        exact (hS_lt_iff k i₀).mp hi₀_S
      have hv_lim : Tendsto v atTop (nhds c) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev_i : ∀ i ∈ I_c, ∀ᶠ k in atTop, c - ε < G₁ (χ k) i := by
          intro i hi
          have hi_c : g₁_star i = c := (Finset.mem_filter.mp hi).2
          have hlim_i : Tendsto (fun k ↦ G₁ (χ k) i) atTop (nhds c) := hi_c ▸ hG₁_lim i
          exact hlim_i (Ioi_mem_nhds (by linarith))
        have hev_all : ∀ᶠ k in atTop, ∀ i ∈ I_c, c - ε < G₁ (χ k) i :=
          (Finset.eventually_all I_c).mpr hev_i
        rw [Filter.eventually_atTop] at hev_all
        obtain ⟨N, hN⟩ := hev_all
        refine ⟨N, fun k hk ↦ ?_⟩
        obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hIc (G₁ (χ k))
        have h1 : c - ε < v k := by dsimp only [v]; rw [hi₀_eq]; exact hN k hk i₀ hi₀_mem
        have h2 : v k < c := hv_lt k
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hv_within : Tendsto v atTop (nhdsWithin c (Iic c)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hv_lim, Filter.Eventually.of_forall fun k ↦ (hv_lt k).le⟩
      have htend_Ic : Tendsto (fun k ↦ ∑ i ∈ I_c, W (χ k) i * V (v k) (y i))
          atTop (nhds (∑ i ∈ I_c, w_star i * V c (y i))) :=
        tendsto_finset_sum_local I_c _ _ fun i _ ↦
          (hW_lim i).mul ((hV.leftContinuous (y i) c).tendsto.comp hv_within)
      have hev_lt : ∀ j : Fin n, g₁_star j < c → ∀ᶠ k in atTop, G₁ (χ k) j < v k := by
        intro j hj
        exact (hG₁_lim j).eventually_lt hv_lim hj
      have hev_gt : ∀ j : Fin n, c < g₁_star j → ∀ᶠ k in atTop, c < G₁ (χ k) j := by
        intro j hj
        exact (hG₁_lim j) (Ioi_mem_nhds hj)
      have hev_all : ∀ᶠ k in atTop, ∀ j ∈ Finset.univ,
          (g₁_star j < c → G₁ (χ k) j < v k) ∧ (c < g₁_star j → c < G₁ (χ k) j) :=
        (Finset.eventually_all Finset.univ).mpr fun j _ ↦
          (Filter.eventually_imp_distrib_left.mpr (hev_lt j)).and
            (Filter.eventually_imp_distrib_left.mpr (hev_gt j))
      have hev_nonpos : ∀ᶠ k in atTop, ∑ i ∈ I_c, W (χ k) i * V (v k) (y i) ≤ 0 := by
        filter_upwards [hev_all] with k hk
        have hset_eq : geFinset (G₁ (χ k)) (v k) = I_c ∪ geFinset (G₁ (χ k)) c := by
          ext j
          simp only [mem_geFinset_iff, Finset.mem_union]
          constructor
          · intro hj_v
            rcases lt_trichotomy (g₁_star j) c with hlt | heq | hgt
            · exact absurd hj_v (not_le.mpr ((hk j (Finset.mem_univ j)).1 hlt))
            · by_cases hj_S : j ∈ S_lt
              · exact Or.inl (Finset.mem_filter.mpr ⟨hj_S, heq⟩)
              · exact Or.inr (heq ▸ not_lt.mp (fun h ↦ hj_S ((hS_lt_iff k j).mpr h)))
            · exact Or.inr ((hk j (Finset.mem_univ j)).2 hgt).le
          · rintro (hj_I | hj_c)
            · exact Finset.inf'_le (G₁ (χ k)) hj_I
            · exact (hv_lt k).le.trans hj_c
        have hdisj : Disjoint I_c (geFinset (G₁ (χ k)) c) := by
          rw [Finset.disjoint_left]
          intro j hj_I hj_c
          rw [mem_geFinset_iff] at hj_c
          have hj_S : j ∈ S_lt := (Finset.mem_filter.mp hj_I).1
          have hj_eq : g₁_star j = c := (Finset.mem_filter.mp hj_I).2
          have hj_lt := (hS_lt_iff k j).mp hj_S
          linarith
        have hU_up : geFinset (G₁ (χ k)) c ∈ inducedUpperSets z :=
          geFinset_mem_inducedUpperSets_local (hG₁_cone (χ k)) c
        have hmin := geFinset_isotoneIdLower_isMin_local (z := z) hV
          (fun i ↦ (hh_pos (G₂ (χ k) i)).le)
          (fun S hS ↦ hbracket_all S hS _ (fun i ↦ hh_pos (G₂ (χ k) i))) (v k) hU_up
        rw [← hG₁_id (χ k), hset_eq, Finset.sum_union hdisj] at hmin
        linarith
      exact le_of_tendsto htend_Ic hev_nonpos
    · rw [Finset.not_nonempty_iff_eq_empty] at hIc
      simp [I_c, hIc]
  have hlim_nonpos :
      ∑ i ∈ S_lt, w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)) ≤ 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S_lt) (t := Finset.univ.image g₁_star) (g := g₁_star)
      (f := fun i ↦ w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)))
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [← hfib]
    refine Finset.sum_nonpos fun c _ ↦ ?_
    have hcongr :
        (∑ i ∈ S_lt.filter (fun i ↦ g₁_star i = c),
          w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i))) =
        H₁.real {c} * ∑ i ∈ S_lt.filter (fun i ↦ g₁_star i = c), w_star i * V c (y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
      ring
    rw [hcongr]
    exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (hlevel_nonpos c)
  have hobj_ub : ∀ k : ℕ, isoBregmanObj L h g₁_star g₂_star y ≤
      α + 1 / ((χ k : ℝ) + 1) +
        ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)) :=
    fun k ↦ (hstep_k k).trans (by linarith [hobj_lt (χ k)])
  have htend_rhs : Tendsto
      (fun k ↦ α + 1 / ((χ k : ℝ) + 1) +
        ∑ i : Fin n, W (χ k) i * (L (g₁_star i) (y i) - L (G₁ (χ k) i) (y i)))
      atTop
      (nhds (α + ∑ i ∈ S_lt, w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)))) := by
    have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((χ k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ_strict.tendsto_atTop
    have hα_lim : Tendsto (fun k : ℕ ↦ α + 1 / ((χ k : ℝ) + 1)) atTop (nhds α) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv_lim
    exact hα_lim.add hlim_tail
  have hle_lim : isoBregmanObj L h g₁_star g₂_star y ≤
      α + ∑ i ∈ S_lt, w_star i * (H₁.real {g₁_star i} * V (g₁_star i) (y i)) :=
    ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hobj_ub)
  have hα_le : isoBregmanObj L h g₁_star g₂_star y ≤ α := by linarith
  refine ⟨g₁_star, hg₁_cone, g₂_star, hg₂_cone, fun g₁ hg₁ g₂ hg₂ ↦ ?_, rfl⟩
  exact hα_le.trans (csInf_le hS_bdd ⟨g₁, hg₁, g₂, hg₂, rfl⟩)

/-- **Corollary 3.2**: When `T` is singleton-valued on every weighted
subsample (`idFunctionalLower = idFunctionalUpper`) and `h > 0` is decreasing (`Antitone h`),
a global minimizer `(gHat₁, gHat₂) ∈ isotoneCone z ×ˢ antitoneCone z` of
`isoBregmanObj (mixtureIdLoss V H₁) h · · y` exists and satisfies the coupled `min`--`max` /
`max`--`min` optimality equations. Moreover, any global minimizer satisfies the `gHat₁` equations
under mere `Antitone h`, and satisfies `gHat₂ = antitoneLSE ...` whenever `h` is strictly
decreasing (`StrictAnti h`). -/
theorem cor_singleton {n : ℕ} (hn : 0 < n) {X : Type*} [LE X] (z : Fin n → X)
    {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {h : ℝ → ℝ}
    (hh_pos : ∀ r : ℝ, 0 < h r) (hh_anti : Antitone h) (y : Fin n → ℝ)
    (hV_sing : ∀ (S : Finset (Fin n)), S.Nonempty → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      idFunctionalLower V w y S = idFunctionalUpper V w y S)
    (hbracket_all : ∀ (S : Finset (Fin n)), S.Nonempty → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i))) :
    (∃ gHat₁ ∈ isotoneCone z, ∃ gHat₂ ∈ antitoneCone z,
      (∀ g₁ ∈ isotoneCone z, ∀ g₂ ∈ antitoneCone z,
        isoBregmanObj (mixtureIdLoss V H₁) h gHat₁ gHat₂ y ≤
          isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) ∧
      gHat₂ = antitoneLSE z (fun _ ↦ 1) (fun i ↦ mixtureIdLoss V H₁ (gHat₁ i) (y i)) ∧
      gHat₁ = isotoneIdLower z V (fun i ↦ h (gHat₂ i)) y ∧
      gHat₁ = isotoneIdUpper z V (fun i ↦ h (gHat₂ i)) y) ∧
    (∀ gHat₁ ∈ isotoneCone z, ∀ gHat₂ ∈ antitoneCone z,
      (∀ g₁ ∈ isotoneCone z, ∀ g₂ ∈ antitoneCone z,
        isoBregmanObj (mixtureIdLoss V H₁) h gHat₁ gHat₂ y ≤
          isoBregmanObj (mixtureIdLoss V H₁) h g₁ g₂ y) →
      (StrictAnti h →
        gHat₂ = antitoneLSE z (fun _ ↦ 1) (fun i ↦ mixtureIdLoss V H₁ (gHat₁ i) (y i))) ∧
      gHat₁ = isotoneIdLower z V (fun i ↦ h (gHat₂ i)) y ∧
      gHat₁ = isotoneIdUpper z V (fun i ↦ h (gHat₂ i)) y) := by
  let L := mixtureIdLoss V H₁
  have hchar_g1 : ∀ gHat₁ ∈ isotoneCone z, ∀ gHat₂ ∈ antitoneCone z,
      (∀ g₁ ∈ isotoneCone z, ∀ g₂ ∈ antitoneCone z,
        isoBregmanObj L h gHat₁ gHat₂ y ≤ isoBregmanObj L h g₁ g₂ y) →
      gHat₁ = isotoneIdLower z V (fun i ↦ h (gHat₂ i)) y ∧
      gHat₁ = isotoneIdUpper z V (fun i ↦ h (gHat₂ i)) y := by
    intro gHat₁ hgHat₁ gHat₂ hgHat₂ hglob
    have hmin₁ : IsMinOn (fun g₁ ↦ isoBregmanObj L h g₁ gHat₂ y) (isotoneCone z) gHat₁ :=
      fun g₁ hg₁ ↦ hglob g₁ hg₁ gHat₂ hgHat₂
    have hsand := (prop_fixgi_isotone z hV gHat₂ y (fun i ↦ (hh_pos (gHat₂ i)).le)
      (fun S hS ↦ hbracket_all S hS _ (fun i ↦ hh_pos (gHat₂ i)))).2.2 hH₁ hgHat₁ hmin₁
    have hsing : idFunctionalLower V (fun i ↦ h (gHat₂ i)) y =
        idFunctionalUpper V (fun i ↦ h (gHat₂ i)) y := by
      ext S
      by_cases hS : S.Nonempty
      · exact hV_sing S hS _ (fun i ↦ hh_pos (gHat₂ i))
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        simp [hS, idFunctionalLower_def, idFunctionalUpper_def]
    have heq_est : ∀ j, isotoneIdLower z V (fun i ↦ h (gHat₂ i)) y j =
        isotoneIdUpper z V (fun i ↦ h (gHat₂ i)) y j := fun j ↦ by
      simp [isotoneIdLower_def, isotoneIdUpper_def, hsing]
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · exact le_antisymm ((hsand j).2.trans (heq_est j).symm.le) (hsand j).1
    · exact le_antisymm (hsand j).2 ((heq_est j) ▸ (hsand j).1)
  refine ⟨?_, fun gHat₁ hgHat₁ gHat₂ hgHat₂ hglob ↦ ⟨?_, hchar_g1 gHat₁ hgHat₁ gHat₂ hgHat₂ hglob⟩⟩
  · obtain ⟨gHat₁, hgHat₁, gHat₂, hgHat₂, hglob, hg₂_eq⟩ :=
      cor_singleton_exists hn z hV (H₁ := H₁) hh_pos hh_anti y hbracket_all
    exact ⟨gHat₁, hgHat₁, gHat₂, hgHat₂, hglob, hg₂_eq, hchar_g1 gHat₁ hgHat₁ gHat₂ hgHat₂ hglob⟩
  · intro hh_strict
    by_contra hne
    have hlt := prop_fixgi_antitone_unique z L hh_strict gHat₁ y hgHat₂ hne
    have hle := hglob gHat₁ hgHat₁
      (antitoneLSE z (fun _ ↦ 1) (fun i ↦ L (gHat₁ i) (y i)))
      (antitoneLSE_mem_antitoneCone z _ _)
    linarith

end Papers.arxiv_2106_15369
