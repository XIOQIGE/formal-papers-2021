/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2107_11315.WeightedBergman
public import Papers.arxiv_2107_11315.BlochCompactness
public import Papers.arxiv_2107_11315.BlochLowerBound
public import Papers.arxiv_2107_11315.WeightedParseval

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Asymptotics for Bloch-to-Weighted-Bergman Inclusion Constants

Formalizes the inductive upper bound on $\tilde{C}_\alpha(2n)$ (Theorem 3.7), the asymptotic
$\liminf$ and $\limsup$ bounds on $C_\alpha(p) / p$ as $p \to \infty$ (Corollary 3.8), and the
open asymptotic limit conjecture for $C_\alpha(p)$ (Conjecture 3.9) from Adrián Llinares
(`arXiv:2107.11315`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_11315.blochBergmanNormZero_two_mul_nat_le`:
  inductive upper bound on $\tilde{C}_\alpha(2n)$ for `-1 < α` and `2 ≤ n`, proved via the
  weighted Parseval vanishing-order bound applied to powers $f^{m + 1}$.
* `Papers.arxiv_2107_11315.eventually_blochBergmanNorm_div_le`,
  `Papers.arxiv_2107_11315.isBoundedUnder_blochBergmanNorm_div`,
  `Papers.arxiv_2107_11315.limsup_blochBergmanNorm_div_le`:
  asymptotic upper bound
  $\limsup_{p \to \infty} C_\alpha(p) / p \le \frac{1}{2 e \sqrt{(\alpha + 1)(\alpha + 2)}}$
  and eventual upper boundedness.
* `Papers.arxiv_2107_11315.eventually_le_blochBergmanNorm_div`,
  `Papers.arxiv_2107_11315.liminf_blochBergmanNorm_div_ge`:
  asymptotic lower bound
  $\liminf_{p \to \infty} C_\alpha(p) / p \ge \frac{1}{2 e (\alpha + 2)}$.
* `Papers.arxiv_2107_11315.blochBergmanAsymptoticConjecture`,
  `Papers.arxiv_2107_11315.blochBergmanAsymptoticConjecture_iff`:
  canonical `Prop` statement of the open conjecture
  $\lim_{p \to \infty} \frac{C_\alpha(p)}{p / (2 e \sqrt{(\alpha + 1)(\alpha + 2)})} = 1$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`), lines 543–605: Theorem 3.7 (lines 543–571; note that the derivative in
  the inductive step is $(f^{n+1})'$, matching the immediately following line of the proof),
  Corollary 3.8 (lines 573–589), and Conjecture 3.9 (lines 600–605).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11315

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### 1. Inductive Upper Bound for $\tilde{C}_\alpha(2n)$ -/

section InductiveBound

private lemma iteratedDeriv_pow_eq_zero_of_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0 = 0) :
    ∀ (k j : ℕ), j < k → iteratedDeriv j (fun z ↦ f z ^ k) 0 = 0 := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    have hpow : (fun z ↦ f z ^ (k + 1)) = f * fun z ↦ f z ^ k := by
      funext z; rw [Pi.mul_apply, pow_succ']
    have hcd₁ : ContDiffAt ℂ j f 0 := hf.contDiffAt.of_le le_top
    have hcd₂ : ContDiffAt ℂ j (fun z ↦ f z ^ k) 0 := hcd₁.pow k
    rw [hpow, iteratedDeriv_mul hcd₁ hcd₂]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [iteratedDeriv_zero, hf0]
    · have hsub : j - i < k := by omega
      rw [ih (j - i) hsub, mul_zero]

private lemma bergmanNorm_two_mul_succ_rpow_le {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m)
    {f : Complex.DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) :
    ‖blochToNormalizedBergman (2 * ((m + 1 : ℕ) : ℝ)) α (by positivity) hα f‖ ^
        (2 * ((m + 1 : ℕ) : ℝ)) ≤
      (((m : ℝ) + α + 3) * ((m : ℝ) + 1) / ((α + 1) * (α + 2))) *
        ‖blochToNormalizedBergman (2 * (m : ℝ)) α (by positivity) hα f‖ ^ (2 * (m : ℝ)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let g : ℂ → ℂ := fun z ↦ f z ^ (m + 1)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := f.differentiableOn.pow (m + 1)
  have hg_van : ∀ j < m + 1, iteratedDeriv j g 0 = 0 :=
    iteratedDeriv_pow_eq_zero_of_zero
      (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)) hf0 (m + 1)
  have hderiv_g : ∀ z ∈ ball (0 : ℂ) 1,
      deriv g z = ((m + 1 : ℕ) : ℂ) * f z ^ m * deriv f z := fun z hz ↦ by
    have hf_at : DifferentiableAt ℂ f z :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hd := (hf_at.hasDerivAt.fun_pow (m + 1)).deriv
    simpa [g, Nat.add_sub_cancel] using hd
  have hpt_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ≤
        ((m : ℝ) + 1) ^ 2 * ‖f z‖ ^ (2 * (m : ℝ)) := fun z hz ↦ by
    have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hbloch : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 1 :=
      (f.one_sub_sq_mul_norm_deriv_le hz).trans hf
    have hbloch_sq : ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hz1.le (norm_nonneg (deriv f z))]
    rw [hderiv_g z hz, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, mul_pow]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hrpow : (‖f z‖ ^ m) ^ 2 = ‖f z‖ ^ (2 * (m : ℝ)) := by
      rw [← pow_mul, mul_comm m 2, ← Real.rpow_natCast ‖f z‖ (2 * m)]
      push_cast; rfl
    rw [hcast, hrpow]
    calc ((m : ℝ) + 1) ^ 2 * ‖f z‖ ^ (2 * (m : ℝ)) * ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2
        = ((m : ℝ) + 1) ^ 2 * ‖f z‖ ^ (2 * (m : ℝ)) *
            ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ^ 2 := by ring
      _ ≤ ((m : ℝ) + 1) ^ 2 * ‖f z‖ ^ (2 * (m : ℝ)) * 1 := by
          gcongr
      _ = ((m : ℝ) + 1) ^ 2 * ‖f z‖ ^ (2 * (m : ℝ)) := mul_one _
  have hf_int :
      Integrable (fun z ↦ ‖f z‖ ^ (2 * (m : ℝ))) (Complex.normalizedWeightedDiskAreaMeasure α) :=
    integrable_norm_rpow_of_bloch (by positivity) hα f
  have hg_meas : AEStronglyMeasurable
      (fun z ↦ ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
    have hdg_cont : ContinuousOn (deriv g) (ball (0 : ℂ) 1) :=
      (hg_diff.analyticOnNhd isOpen_ball).deriv.continuousOn
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
        (ball (0 : ℂ) 1) :=
      (hdg_cont.norm.pow 2).mul
        ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.pow 2)
    exact aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn hcont
  have hg_int : Integrable (fun z ↦ ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
    refine (hf_int.const_mul (((m : ℝ) + 1) ^ 2)).mono' hg_meas ?_
    refine (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hpt_le z hz
  have hint_le :
      ∫ z, ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure α ≤
        ((m : ℝ) + 1) ^ 2 *
          ‖blochToNormalizedBergman (2 * (m : ℝ)) α (by positivity) hα f‖ ^ (2 * (m : ℝ)) := by
    have hbm :
        ‖blochToNormalizedBergman (2 * (m : ℝ)) α (by positivity) hα f‖ ^ (2 * (m : ℝ)) =
          ∫ z, ‖f z‖ ^ (2 * (m : ℝ)) ∂Complex.normalizedWeightedDiskAreaMeasure α := by
      rw [norm_normalizedBergman_rpow_eq_integral (by positivity)]
      refine integral_congr_ae
        ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
      dsimp only
      rw [blochToNormalizedBergman_apply_of_mem _ _ _ _ _ hz]
    rw [hbm, ← integral_const_mul]
    exact integral_mono_ae hg_int (hf_int.const_mul _)
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ hpt_le z hz)
  obtain ⟨hl, hparseval⟩ :=
    lemma_parseval_vanishing_bound hα hg_diff hg_int (Nat.succ_pos m) hg_van
  have hlhs :
      ‖blochToNormalizedBergman (2 * ((m + 1 : ℕ) : ℝ)) α (by positivity) hα f‖ ^
          (2 * ((m + 1 : ℕ) : ℝ)) =
        ‖Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α g hg_diff hl‖ ^ 2 := by
    rw [← Real.rpow_two
        ‖Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn 2 α g hg_diff hl‖,
      norm_normalizedBergman_rpow_eq_integral (by positivity),
      norm_normalizedBergman_rpow_eq_integral two_pos]
    refine integral_congr_ae
      ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [blochToNormalizedBergman_apply_of_mem _ _ _ _ _ hz,
      Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 α g hg_diff hl hz]
    dsimp only [g]
    rw [norm_pow, Real.rpow_two, ← pow_mul, mul_comm (m + 1) 2,
      ← Real.rpow_natCast ‖f z‖ (2 * (m + 1))]
    push_cast; rfl
  rw [hlhs]
  refine hparseval.trans ?_
  have hcoeff_nn :
      0 ≤ (((m + 1 : ℕ) : ℝ) + α + 2) / ((α + 1) * (α + 2) * ((m + 1 : ℕ) : ℝ)) :=
    div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]) (by positivity)
  refine (mul_le_mul_of_nonneg_left hint_le hcoeff_nn).trans_eq ?_
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  field_simp [hα1.ne', hα2.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
  ring

private lemma blochBergmanNormZero_two_mul_nat_pow_le {α : ℝ} (hα : -1 < α) :
    ∀ {n : ℕ}, 2 ≤ n →
      blochBergmanNormZero α (2 * (n : ℝ)) ^ (2 * (n : ℝ)) * ((α + 1) * (α + 2)) ^ n ≤
        ((α + 1) * (α + 2) * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) /
          Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2 := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hα4 : 0 < α + 4 := by linarith
  have hG4 : 0 < Real.Gamma (α + 4) := Real.Gamma_pos_of_pos hα4
  let P : ℝ := (α + 1) * (α + 2)
  have hP_pos : 0 < P := mul_pos hα1 hα2
  have hstep_of_le : ∀ {k : ℕ}, 1 ≤ k →
      ∀ {M : ℝ}, 0 ≤ M →
        (∀ f : Complex.DiskBlochSpace, ‖f‖ ≤ 1 → f 0 = 0 →
          ‖blochToNormalizedBergman (2 * ((k + 1 : ℕ) : ℝ)) α (by positivity) hα f‖ ^
              (2 * ((k + 1 : ℕ) : ℝ)) ≤ M) →
        blochBergmanNormZero α (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * ((k + 1 : ℕ) : ℝ)) ≤ M := by
    intro k _ M hM hforall
    have h2k : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
    have hnorm_le : blochBergmanNormZero α (2 * ((k + 1 : ℕ) : ℝ)) ≤
        M ^ (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
      refine (blochBergmanNormZero_le_iff h2k hα).mpr fun f hf hf0 ↦ ?_
      have hf_pow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _) _)
        (hforall f hf hf0) (one_div_nonneg.mpr h2k.le)
      rwa [← Real.rpow_mul (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _),
        mul_one_div_cancel h2k.ne', Real.rpow_one] at hf_pow
    have hpow := Real.rpow_le_rpow
      (blochBergmanNormZero_pos h2k hα).le hnorm_le h2k.le
    rwa [← Real.rpow_mul hM, one_div_mul_cancel h2k.ne', Real.rpow_one] at hpow
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hG5 : Real.Gamma ((2 : ℕ) + α + 3) = (α + 4) * Real.Gamma (α + 4) := by
      rw [show ((2 : ℕ) : ℝ) + α + 3 = (α + 4) + 1 by push_cast; ring,
        Real.Gamma_add_one hα4.ne']
    let M₂ : ℝ := (2 * (α + 4) / P) * blochBergmanNormZero α 2 ^ 2
    have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
    have hC4 : blochBergmanNormZero α (2 * ((1 + 1 : ℕ) : ℝ)) ^
        (2 * ((1 + 1 : ℕ) : ℝ)) ≤ M₂ := by
      refine hstep_of_le (k := 1) le_rfl hM₂_nn fun f hf hf0 ↦ ?_
      have h1 := bergmanNorm_two_mul_succ_rpow_le hα (m := 1) le_rfl hf hf0
      have h2 := bergmanNorm_le_blochBergmanNormZero_mul (p := 2 * ((1 : ℕ) : ℝ))
        (by positivity) hα f hf0
      have hf_le :
          ‖blochToNormalizedBergman (2 * ((1 : ℕ) : ℝ)) α (by positivity) hα f‖ ^
              (2 * ((1 : ℕ) : ℝ)) ≤
            blochBergmanNormZero α 2 ^ 2 := by
        have hle : ‖blochToNormalizedBergman (2 * ((1 : ℕ) : ℝ)) α (by positivity) hα f‖ ≤
            blochBergmanNormZero α 2 := by
          have h2' : ‖blochToNormalizedBergman (2 * ((1 : ℕ) : ℝ)) α (by positivity) hα f‖ ≤
              blochBergmanNormZero α 2 * ‖f‖ := by
            simpa [Nat.cast_one, mul_one] using h2
          exact h2'.trans (mul_le_of_le_one_right (blochBergmanNormZero_pos zero_lt_two hα).le hf)
        simpa [Nat.cast_one, mul_one, Real.rpow_two] using
          pow_le_pow_left₀ (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _) hle 2
      have hcoef : (((1 : ℕ) : ℝ) + α + 3) * (((1 : ℕ) : ℝ) + 1) / ((α + 1) * (α + 2)) =
          2 * (α + 4) / P := by push_cast; dsimp [P]; ring
      rw [hcoef] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hf_le (by positivity))
    have hmain := mul_le_mul_of_nonneg_right hC4 (pow_nonneg hP_pos.le 2)
    refine hmain.trans_eq ?_
    rw [hG5, show (Nat.factorial 2 : ℝ) = 2 by norm_num]
    dsimp only [M₂, P]
    field_simp [hα1.ne', hα2.ne', hG4.ne']
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk1)
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := mul_pos two_pos hk_pos
    have hkα3_pos : 0 < (k : ℝ) + α + 3 := by linarith
    have hkα3_ne : (k : ℝ) + α + 3 ≠ 0 := hkα3_pos.ne'
    have hGk : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 3) =
        ((k : ℝ) + α + 3) * Real.Gamma ((k : ℝ) + α + 3) := by
      rw [show ((k + 1 : ℕ) : ℝ) + α + 3 = ((k : ℝ) + α + 3) + 1 by push_cast; ring,
        Real.Gamma_add_one hkα3_ne]
    let Mk : ℝ := (((k : ℝ) + α + 3) * ((k : ℝ) + 1) / P) *
      blochBergmanNormZero α (2 * (k : ℝ)) ^ (2 * (k : ℝ))
    have hMk_nn : 0 ≤ Mk := by
      dsimp [Mk]
      exact mul_nonneg (div_nonneg (by positivity) hP_pos.le)
        (Real.rpow_nonneg (blochBergmanNormZero_pos h2k_pos hα).le _)
    have hCk1 : blochBergmanNormZero α (2 * ((k + 1 : ℕ) : ℝ)) ^
        (2 * ((k + 1 : ℕ) : ℝ)) ≤ Mk := by
      refine hstep_of_le (k := k) hk1 hMk_nn fun f hf hf0 ↦ ?_
      have h1 := bergmanNorm_two_mul_succ_rpow_le hα (m := k) hk1 hf hf0
      have h2 := bergmanNorm_le_blochBergmanNormZero_mul h2k_pos hα f hf0
      have hf_le :
          ‖blochToNormalizedBergman (2 * (k : ℝ)) α h2k_pos hα f‖ ^ (2 * (k : ℝ)) ≤
            blochBergmanNormZero α (2 * (k : ℝ)) ^ (2 * (k : ℝ)) :=
        Real.rpow_le_rpow (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _)
          (h2.trans (mul_le_of_le_one_right (blochBergmanNormZero_pos h2k_pos hα).le hf))
          h2k_pos.le
      have hcoef_nn : 0 ≤ ((k : ℝ) + α + 3) * ((k : ℝ) + 1) / ((α + 1) * (α + 2)) := by
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_left hf_le hcoef_nn)
    calc blochBergmanNormZero α (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * ((k + 1 : ℕ) : ℝ)) *
            P ^ (k + 1)
        ≤ Mk * P ^ (k + 1) := mul_le_mul_of_nonneg_right hCk1 (pow_nonneg hP_pos.le _)
      _ = ((k : ℝ) + α + 3) * ((k : ℝ) + 1) *
            (blochBergmanNormZero α (2 * (k : ℝ)) ^ (2 * (k : ℝ)) * P ^ k) := by
          dsimp only [Mk]; rw [pow_succ]; field_simp [hP_pos.ne']
      _ ≤ ((k : ℝ) + α + 3) * ((k : ℝ) + 1) *
            ((P * Real.Gamma ((k : ℝ) + α + 3) * (k.factorial : ℝ) / Real.Gamma (α + 4)) *
              blochBergmanNormZero α 2 ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (P * Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 3) * ((k + 1).factorial : ℝ) /
            Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2 := by
          rw [hGk, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

/-- Inductive upper bound on $\tilde{C}_\alpha(2n)$ for `-1 < α` and `2 ≤ n`. -/
theorem blochBergmanNormZero_two_mul_nat_le {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 2 ≤ n) :
    blochBergmanNormZero α (2 * (n : ℝ)) ≤
      (1 / Real.sqrt ((α + 1) * (α + 2))) *
        (((α + 1) * (α + 2) * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) /
          Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2) ^ (1 / (2 * (n : ℝ))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hP_pos : 0 < (α + 1) * (α + 2) := mul_pos hα1 hα2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let P : ℝ := (α + 1) * (α + 2)
  let R : ℝ := (P * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) / Real.Gamma (α + 4)) *
    blochBergmanNormZero α 2 ^ 2
  have hG4 : 0 < Real.Gamma (α + 4) := Real.Gamma_pos_of_pos (by linarith)
  have hGn : 0 < Real.Gamma ((n : ℝ) + α + 3) := Real.Gamma_pos_of_pos (by linarith)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hpow : blochBergmanNormZero α (2 * (n : ℝ)) ^ (2 * (n : ℝ)) ≤ R * (P ^ n)⁻¹ := by
    have h1 := blochBergmanNormZero_two_mul_nat_pow_le hα hn
    exact (le_mul_inv_iff₀ (pow_pos hP_pos n)).mpr h1
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (blochBergmanNormZero_pos h2n hα).le _) hpow
    (one_div_nonneg.mpr h2n.le)
  rw [← Real.rpow_mul (blochBergmanNormZero_pos h2n hα).le, mul_one_div_cancel h2n.ne',
    Real.rpow_one, Real.mul_rpow hR_nn (inv_nonneg.mpr (pow_nonneg hP_pos.le n))] at hrpow
  have hP_root : ((P ^ n)⁻¹) ^ (1 / (2 * (n : ℝ))) = 1 / Real.sqrt P := by
    rw [← Real.rpow_natCast P n, ← Real.rpow_neg hP_pos.le, ← Real.rpow_mul hP_pos.le,
      show -(n : ℝ) * (1 / (2 * (n : ℝ))) = -(1 / 2 : ℝ) by field_simp [hn_pos.ne'],
      Real.rpow_neg hP_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hP_root] at hrpow
  exact hrpow.trans_eq (mul_comm _ _)

end InductiveBound

/-! ### 2. Stirling Limit for the Inductive Upper Bound -/

section StirlingUpperLimit

private lemma abs_log_Gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤
      2 / x := by
  let s : ℂ := (x : ℂ)
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos]
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hs_arg
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hG : ‖Complex.Gamma s‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le]
  have hnorm : ‖s‖ = x := Complex.norm_of_nonneg hx.le
  have him : s.im = 0 := Complex.ofReal_im x
  have hre : s.re = x := Complex.ofReal_re x
  rw [hG, hnorm, him, hre, Real.cos_pi_div_two, sub_zero, one_pow, one_mul, zero_mul, sub_zero]
    at h
  exact h

private lemma tendsto_gamma_mul_factorial_rpow_div {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun n : ℕ ↦
        (Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ)) ^ (1 / (2 * (n : ℝ))) /
          (2 * (n : ℝ)))
      atTop (𝓝 (1 / (2 * Real.exp 1))) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let A : ℕ → ℝ := fun n ↦ (n : ℝ) + α + 3
  let B : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let err₁ : ℕ → ℝ := fun n ↦
    Real.log (Real.Gamma (A n)) -
      ((A n - 1 / 2) * Real.log (A n) - A n + Real.log (2 * Real.pi) / 2)
  let err₂ : ℕ → ℝ := fun n ↦
    Real.log (Real.Gamma (B n)) -
      ((B n - 1 / 2) * Real.log (B n) - B n + Real.log (2 * Real.pi) / 2)
  have hA_pos : ∀ n : ℕ, 0 < A n := fun n ↦ by
    dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n ↦ by
    dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_eq : ∀ᶠ n : ℕ in atTop,
      Real.log
          ((Real.Gamma (A n) * (n.factorial : ℝ)) ^ (1 / (2 * (n : ℝ))) / (2 * (n : ℝ))) =
        (-Real.log 2 - 1) +
          ((1 / (2 * (n : ℝ))) * (err₁ n + err₂ n) +
            ((α + 3) / 2) * (Real.log (n : ℝ) / (n : ℝ)) +
            (1 / 2 + (α + 5 / 2) / (2 * (n : ℝ))) * Real.log (1 + (α + 3) / (n : ℝ)) +
            (1 / 2 + 1 / (4 * (n : ℝ))) * Real.log (1 + 1 / (n : ℝ)) -
            (α + 4) / (2 * (n : ℝ)) + Real.log (2 * Real.pi) / (2 * (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hGA : 0 < Real.Gamma (A n) := Real.Gamma_pos_of_pos (hA_pos n)
    have hfac : (n.factorial : ℝ) = Real.Gamma (B n) := (Real.Gamma_nat_eq_factorial n).symm
    have hGB : 0 < Real.Gamma (B n) := Real.Gamma_pos_of_pos (hB_pos n)
    have hlog_A : Real.log (A n) = Real.log (n : ℝ) + Real.log (1 + (α + 3) / (n : ℝ)) := by
      have h1 : A n = (n : ℝ) * (1 + (α + 3) / (n : ℝ)) := by
        dsimp [A]; field_simp [hn_pos.ne']; ring
      have hpos : 0 < 1 + (α + 3) / (n : ℝ) := by
        rw [show 1 + (α + 3) / (n : ℝ) = ((n : ℝ) + α + 3) / (n : ℝ) by
          field_simp [hn_pos.ne']; ring]
        have ha : 0 < (n : ℝ) + α + 3 := hA_pos n
        exact div_pos ha hn_pos
      rw [h1, Real.log_mul hn_pos.ne' hpos.ne']
    have hlog_B : Real.log (B n) = Real.log (n : ℝ) + Real.log (1 + 1 / (n : ℝ)) := by
      have h1 : B n = (n : ℝ) * (1 + 1 / (n : ℝ)) := by dsimp [B]; field_simp [hn_pos.ne']
      rw [h1, Real.log_mul hn_pos.ne' (by positivity)]
    have hlog_2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
      Real.log_mul two_ne_zero hn_pos.ne'
    rw [Real.log_div (Real.rpow_pos_of_pos (mul_pos hGA (by positivity)) _).ne'
        (mul_pos two_pos hn_pos).ne',
      Real.log_rpow (mul_pos hGA (by positivity)), hfac, Real.log_mul hGA.ne' hGB.ne',
      hlog_2n]
    have hlgA : Real.log (Real.Gamma (A n)) =
        err₁ n + ((A n - 1 / 2) * Real.log (A n) - A n + Real.log (2 * Real.pi) / 2) := by
      dsimp [err₁]; ring
    have hlgB : Real.log (Real.Gamma (B n)) =
        err₂ n + ((B n - 1 / 2) * Real.log (B n) - B n + Real.log (2 * Real.pi) / 2) := by
      dsimp [err₂]; ring
    rw [hlgA, hlgB, hlog_A, hlog_B]
    dsimp only [A, B]
    field_simp [hn_pos.ne']
    ring
  have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    hnat.const_mul_atTop two_pos
  have herr : Tendsto (fun n : ℕ ↦ (1 / (2 * (n : ℝ))) * (err₁ n + err₂ n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (h := fun n : ℕ ↦ (1 / (2 * (n : ℝ))) * (2 / A n + 2 / B n))
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    · have hA_tend : Tendsto A atTop atTop := by
        simpa only [A, add_assoc] using hnat.atTop_add (tendsto_const_nhds (x := α + 3))
      have hB_tend : Tendsto B atTop atTop := hnat.atTop_add tendsto_const_nhds
      have h0 : Tendsto (fun n : ℕ ↦ (1 / (2 * (n : ℝ))) * (2 / A n + 2 / B n)) atTop
          (𝓝 (0 * (0 + 0))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2n).mul
          (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hA_tend).add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hB_tend))
      simpa using h0
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos two_pos hn_pos))]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (mul_pos two_pos hn_pos).le)
      exact (abs_add_le _ _).trans (add_le_add
        (abs_log_Gamma_sub_stirling_le (hA_pos n))
        (abs_log_Gamma_sub_stirling_le (hB_pos n)))
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog_div.comp hnat
  have hlog_1A : Tendsto (fun n : ℕ ↦ Real.log (1 + (α + 3) / (n : ℝ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 + (α + 3) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := α + 3)).div_atTop hnat)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  have hlog_1B : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  have h4n : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by norm_num)
  have hc1 : Tendsto (fun n : ℕ ↦ 1 / 2 + (α + 5 / 2) / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := α + 5 / 2)).div_atTop h2n)
  have hc2 : Tendsto (fun n : ℕ ↦ 1 / 2 + 1 / (4 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h4n)
  have hrest :
      Tendsto (fun n : ℕ ↦
        (1 / (2 * (n : ℝ))) * (err₁ n + err₂ n) +
          ((α + 3) / 2) * (Real.log (n : ℝ) / (n : ℝ)) +
          (1 / 2 + (α + 5 / 2) / (2 * (n : ℝ))) * Real.log (1 + (α + 3) / (n : ℝ)) +
          (1 / 2 + 1 / (4 * (n : ℝ))) * Real.log (1 + 1 / (n : ℝ)) -
          (α + 4) / (2 * (n : ℝ)) + Real.log (2 * Real.pi) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hlim := ((((herr.add ((tendsto_const_nhds (x := (α + 3) / 2)).mul hlog_n)).add
      (hc1.mul hlog_1A)).add (hc2.mul hlog_1B)).sub
      ((tendsto_const_nhds (x := α + 4)).div_atTop h2n)).add
      ((tendsto_const_nhds (x := Real.log (2 * Real.pi))).div_atTop h2n)
    simpa using hlim
  have hlog_tend :
      Tendsto (fun n : ℕ ↦
        Real.log ((Real.Gamma (A n) * (n.factorial : ℝ)) ^ (1 / (2 * (n : ℝ))) / (2 * (n : ℝ))))
        atTop (𝓝 (-Real.log 2 - 1)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := -Real.log 2 - 1)).add hrest).congr'
      (hlog_eq.mono fun _ hn ↦ hn.symm)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tend
  have hlim_val : Real.exp (-Real.log 2 - 1) = 1 / (2 * Real.exp 1) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log two_pos, Real.exp_neg]
    ring
  rw [hlim_val] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGA : 0 < Real.Gamma (A n) := Real.Gamma_pos_of_pos (hA_pos n)
  exact Real.exp_log (div_pos (Real.rpow_pos_of_pos (mul_pos hGA (by positivity)) _)
    (mul_pos two_pos hn_pos))

private lemma tendsto_bound2n_div {α : ℝ} (hα : -1 < α) :
    Tendsto
      (fun n : ℕ ↦
        ((1 / Real.sqrt ((α + 1) * (α + 2))) *
          (((α + 1) * (α + 2) * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) /
            Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2) ^ (1 / (2 * (n : ℝ)))) /
          (2 * (n : ℝ)))
      atTop (𝓝 (1 / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2))))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hG4 : 0 < Real.Gamma (α + 4) := Real.Gamma_pos_of_pos (by linarith)
  have hC2 : 0 < blochBergmanNormZero α 2 := blochBergmanNormZero_pos zero_lt_two hα
  let K : ℝ := ((α + 1) * (α + 2) / Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have htK : Tendsto (fun n : ℕ ↦ K ^ (1 / (2 * (n : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hK.ne' (b := 0)).tendsto.comp h0
  have hlim := ((tendsto_const_nhds (x := 1 / Real.sqrt ((α + 1) * (α + 2)))).mul htK).mul
    (tendsto_gamma_mul_factorial_rpow_div hα)
  rw [mul_one, show (1 / Real.sqrt ((α + 1) * (α + 2))) * (1 / (2 * Real.exp 1)) =
    1 / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2))) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have hGn : 0 < Real.Gamma ((n : ℝ) + α + 3) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbase :
      ((α + 1) * (α + 2) * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) /
          Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2 =
        K * (Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ)) := by
    dsimp only [K]; ring
  rw [hbase, Real.mul_rpow hK.le (mul_nonneg hGn.le (Nat.cast_nonneg _))]
  ring

end StirlingUpperLimit

/-! ### 3. Asymptotic `limsup` and `liminf` Bounds for $C_\alpha(p) / p$ -/

section Asymptotics

private lemma tendsto_ceil_half_atTop :
    Tendsto (fun p : ℝ ↦ ⌈p / 2⌉₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨2 * (N : ℝ), fun p hp ↦ ?_⟩
  exact Nat.cast_le (α := ℝ).mp (by linarith [Nat.le_ceil (p / 2)])

private lemma tendsto_two_mul_ceil_half_div :
    Tendsto (fun p : ℝ ↦ (2 * (⌈p / 2⌉₊ : ℝ)) / p) atTop (𝓝 1) := by
  have hupper : Tendsto (fun p : ℝ ↦ 1 + 2 / p) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hle : p ≤ 2 * (⌈p / 2⌉₊ : ℝ) := by linarith [Nat.le_ceil (p / 2)]
    exact (one_le_div hp).mpr hle
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hlt : (⌈p / 2⌉₊ : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle : 2 * (⌈p / 2⌉₊ : ℝ) ≤ p + 2 := by linarith
    calc (2 * (⌈p / 2⌉₊ : ℝ)) / p
        ≤ (p + 2) / p := div_le_div_of_nonneg_right hle hp.le
      _ = 1 + 2 / p := by field_simp [hp.ne']

/-- Eventual asymptotic upper bound for `blochBergmanNorm α p / p` as `p → ∞`. -/
theorem eventually_blochBergmanNorm_div_le {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop,
      blochBergmanNorm α p / p ≤ 1 / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2))) + ε := by
  let L : ℝ := 1 / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2)))
  let U : ℕ → ℝ := fun n ↦
    (1 / Real.sqrt ((α + 1) * (α + 2))) *
      (((α + 1) * (α + 2) * Real.Gamma ((n : ℝ) + α + 3) * (n.factorial : ℝ) /
        Real.Gamma (α + 4)) * blochBergmanNormZero α 2 ^ 2) ^ (1 / (2 * (n : ℝ)))
  have hU_tend :
      Tendsto (fun p : ℝ ↦ (2 * (⌈p / 2⌉₊ : ℝ)) / p * (U ⌈p / 2⌉₊ / (2 * (⌈p / 2⌉₊ : ℝ))))
        atTop (𝓝 L) := by
    simpa only [one_mul, Function.comp_def] using
      tendsto_two_mul_ceil_half_div.mul ((tendsto_bound2n_div hα).comp tendsto_ceil_half_atTop)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_blochBergmanNormZero_atTop hα).eventually_ge_atTop 1,
    hU_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))] with p hp4 hC0 hpU
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  let n : ℕ := ⌈p / 2⌉₊
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h1 : n ≤ 1 := by omega
    have hle : p / 2 ≤ (n : ℝ) := Nat.le_ceil (p / 2)
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hC_eq : blochBergmanNorm α p = blochBergmanNormZero α p := by
    rw [blochBergmanNorm_eq_max_one_blochBergmanNormZero hp1 hα, max_eq_right hC0]
  have hmono : blochBergmanNormZero α p ≤ blochBergmanNormZero α (2 * (n : ℝ)) :=
    (blochBergmanNormZero_strictMono hα).monotoneOn hp_pos h2n_pos
      (by linarith [Nat.le_ceil (p / 2)])
  have hbound := blochBergmanNormZero_two_mul_nat_le hα hn2
  have hdiv_le : blochBergmanNormZero α (2 * (n : ℝ)) / p ≤
      (2 * (n : ℝ)) / p * (U n / (2 * (n : ℝ))) := by
    calc blochBergmanNormZero α (2 * (n : ℝ)) / p
        ≤ U n / p := div_le_div_of_nonneg_right hbound hp_pos.le
      _ = (2 * (n : ℝ)) / p * (U n / (2 * (n : ℝ))) := by
          field_simp [hp_pos.ne', h2n_pos.ne']
  rw [hC_eq]
  exact ((div_le_div_of_nonneg_right hmono hp_pos.le).trans hdiv_le).trans hpU.le

/-- Eventual upper boundedness of `fun p ↦ blochBergmanNorm α p / p` as `p → ∞`. -/
theorem isBoundedUnder_blochBergmanNorm_div {α : ℝ} (hα : -1 < α) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p : ℝ ↦ blochBergmanNorm α p / p) :=
  Filter.isBoundedUnder_of_eventually_le (eventually_blochBergmanNorm_div_le hα zero_lt_one)

private lemma isCoboundedUnder_le_blochBergmanNorm_div {α : ℝ} (hα : -1 < α) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p : ℝ ↦ blochBergmanNorm α p / p) := by
  refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  exact div_nonneg (zero_le_one.trans (one_le_blochBergmanNorm hp_pos hα)) hp_pos.le

/-- Asymptotic `limsup` upper bound on `blochBergmanNorm α p / p` as `p → ∞`. -/
theorem limsup_blochBergmanNorm_div_le {α : ℝ} (hα : -1 < α) :
    Filter.limsup (fun p : ℝ ↦ blochBergmanNorm α p / p) Filter.atTop ≤
      1 / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2))) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_blochBergmanNorm_div hα)
    (eventually_blochBergmanNorm_div_le hα hε)

/-- Eventual asymptotic lower bound for `blochBergmanNorm α p / p` as `p → ∞`. -/
theorem eventually_le_blochBergmanNorm_div {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop,
      1 / (2 * Real.exp 1 * (α + 2)) - ε ≤ blochBergmanNorm α p / p := by
  let L : ℝ := 1 / (2 * Real.exp 1 * (α + 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_lowerBound_rpow_div hα).eventually (Ioi_mem_nhds (sub_lt_self L hε))] with p hp hlow
  have hpow :
      (((α + 1) * lowerBoundConst α) / ((2 : ℝ) ^ (p - 1) * (α + 2) ^ (p + 1)) *
        Real.Gamma (p + 1)) ^ (1 / p) ≤
          ‖blochToNormalizedBergman p α hp hα negHalfLogOneSub‖ := by
    have hr := Real.rpow_le_rpow
      (by have : 0 < α + 1 := by linarith
          have : 0 < α + 2 := by linarith
          have : 0 < lowerBoundConst α := lowerBoundConst_pos α
          have : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
          positivity)
      (bergmanNorm_negHalfLogOneSub_rpow_ge hα hp) (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul (blochToNormalizedBergman p α hp hα negHalfLogOneSub).norm_nonneg,
      mul_one_div_cancel hp.ne', Real.rpow_one] at hr
  have hbloch : ‖blochToNormalizedBergman p α hp hα negHalfLogOneSub‖ ≤
      blochBergmanNorm α p := by
    simpa [norm_negHalfLogOneSub] using
      bergmanNorm_le_blochBergmanNorm_mul hp hα negHalfLogOneSub
  exact hlow.le.trans (div_le_div_of_nonneg_right (hpow.trans hbloch) hp.le)

/-- Asymptotic `liminf` lower bound on `blochBergmanNorm α p / p` as `p → ∞`. -/
theorem liminf_blochBergmanNorm_div_ge {α : ℝ} (hα : -1 < α) :
    1 / (2 * Real.exp 1 * (α + 2)) ≤
      Filter.liminf (fun p : ℝ ↦ blochBergmanNorm α p / p) Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : 1 / (2 * Real.exp 1 * (α + 2)) - ε ≤
      Filter.liminf (fun p : ℝ ↦ blochBergmanNorm α p / p) Filter.atTop :=
    Filter.le_liminf_of_le (isBoundedUnder_blochBergmanNorm_div hα).isCoboundedUnder_ge
      (eventually_le_blochBergmanNorm_div hα hε)
  linarith

end Asymptotics

/-! ### 4. Open Asymptotic Limit Conjecture for $C_\alpha(p)$ -/

section OpenConjecture

/-- Open conjecture on the exact asymptotic constant of the Bloch-to-Bergman inclusion norm
`blochBergmanNorm α p` as `p → ∞`: for every `-1 < α`, the ratio
`blochBergmanNorm α p / (p / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2))))` tends to `1`. -/
def blochBergmanAsymptoticConjecture : Prop :=
  ∀ α : ℝ, -1 < α →
    Filter.Tendsto
      (fun p : ℝ ↦
        blochBergmanNorm α p / (p / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2)))))
      Filter.atTop (𝓝 1)

/-- Equivalence expanding the open conjecture `blochBergmanAsymptoticConjecture`. -/
@[simp]
theorem blochBergmanAsymptoticConjecture_iff :
    blochBergmanAsymptoticConjecture ↔
      ∀ α : ℝ, -1 < α →
        Filter.Tendsto
          (fun p : ℝ ↦
            blochBergmanNorm α p / (p / (2 * Real.exp 1 * Real.sqrt ((α + 1) * (α + 2)))))
          Filter.atTop (𝓝 1) :=
  Iff.rfl

end OpenConjecture

end Papers.arxiv_2107_11315
