/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08156.Defs
public import Papers.arxiv_2103_08156.WeightedScales

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lifespan Lower Bound for Weighted 1D Wave Equations (General Initial Velocity)

Lower bound on the classical lifespan of solutions to the 1D weighted semilinear wave Cauchy
problem `(∂_t² - ∂_x²) u(t, x) = |u(t, x)| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` on `[0, T) × ℝ`
with compactly supported initial data `(ε * f, ε * g)` (`p > 1`, `a ∈ ℝ`, `R ≥ 1`, `ε > 0`,
`f ∈ C²(ℝ)`, `g ∈ C¹(ℝ)`, `tsupport f ⊆ [-R, R]`, `tsupport g ⊆ [-R, R]`).

Using unweighted Picard contraction iteration on `[0, T_max] × ℝ` for `U = u - ε * u₀` and the
mild-to-classical regularity bootstrap `IsWeightedWaveIntegralSol.isWeightedWaveClassicalSol`, we
construct a classical `C²` solution up to `T_max = lifespanNonZeroBound p a c ε` uniformly across
all regimes `a < 0`, `a = 0`, and `0 < a` without assuming `∫ x, g x ≠ 0`.

## Main declarations

* `Papers.arxiv_2103_08156.exists_classicalSol_at_lifespanNonZeroBound`
* `Papers.arxiv_2103_08156.exists_classicalSol_lowerBound_nonZero`

## Source correspondence

* `main.tex`:
  - Section 2 (``, ``), Section 3:
    `exists_classicalSol_at_lifespanNonZeroBound`, `exists_classicalSol_lowerBound_nonZero`.
    As noted in ``, the lower bound `lifespanNonZeroBound p a c ε` does not
    require `∫ x, g x ≠ 0` and holds for all compactly supported initial data `(f, g)` in
    `[-R, R]`; both theorems are stated in this natural full generality.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Elementary calculus, support, and unweighted Duhamel bounds -/

private lemma eq_zero_of_tsupport_subset_Icc {h : ℝ → ℝ} {R y : ℝ}
    (hsupp : tsupport h ⊆ Icc (-R) R) (hy : R < |y|) : h y = 0 := by
  by_contra hne
  have hmem : y ∈ Icc (-R) R := hsupp (subset_tsupport h hne)
  rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hmem.1, hmem.2]

private lemma abs_rpow_sub_abs_rpow_le {p M : ℝ} (hp : 1 < p) {A B : ℝ}
    (hA : |A| ≤ M) (hB : |B| ≤ M) :
    |(|A| ^ p) - |B| ^ p| ≤ p * M ^ (p - 1) * |A - B| := by
  have hM : 0 ≤ M := (abs_nonneg A).trans hA
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hderiv : ∀ x ∈ uIcc B A,
      HasDerivWithinAt (fun z : ℝ ↦ |z| ^ p) (p * |x| ^ (p - 2) * x) (uIcc B A) x :=
    fun x _ ↦ (hasDerivAt_abs_rpow x hp).hasDerivWithinAt
  have hbd : ∀ x ∈ uIcc B A, ‖p * |x| ^ (p - 2) * x‖ ≤ p * M ^ (p - 1) := by
    intro x hx
    have hx_Icc : x ∈ Icc (-M) M :=
      (convex_Icc (-M) M).ordConnected.uIcc_subset (abs_le.mp hB) (abs_le.mp hA) hx
    have hxM : |x| ≤ M := abs_le.mpr hx_Icc
    by_cases hx0 : x = 0
    · subst hx0
      rw [mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hM _)
    · have hx_pos : 0 < |x| := abs_pos.mpr hx0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), mul_assoc,
        ← Real.rpow_add_one hx_pos.ne' (p - 2), show (p - 2) + 1 = p - 1 by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hxM hp1) (by positivity)
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc B A).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd left_mem_uIcc right_mem_uIcc

private lemma integral_one_add_abs_rpow (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ y in (-L)..L, (1 + |y|) ^ (-(1 + a))) =
      2 * ∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a)) := by
  have hcont : Continuous (fun y : ℝ ↦ (1 + |y|) ^ (-(1 + a))) :=
    (continuous_const.add continuous_abs).rpow_const
      fun y ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
  have hneg : (∫ y in (-L)..0, (1 + |y|) ^ (-(1 + a))) =
      ∫ y in (0 : ℝ)..L, (1 + |y|) ^ (-(1 + a)) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ (1 + |y|) ^ (-(1 + a)))
      (a := -L) (b := 0)
    simpa only [abs_neg, neg_zero, neg_neg] using hcomp
  have hpos : (∫ y in (0 : ℝ)..L, (1 + |y|) ^ (-(1 + a))) =
      ∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a)) := by
    have hcongr : (∫ y in (0 : ℝ)..L, (1 + |y|) ^ (-(1 + a))) =
        ∫ y in (0 : ℝ)..L, (1 + y) ^ (-(1 + a)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hL] at hy
      rw [abs_of_nonneg hy.1]
    rw [hcongr]
    simpa [zero_add] using intervalIntegral.integral_comp_add_left
      (fun u : ℝ ↦ u ^ (-(1 + a))) 1 (a := 0) (b := L)
  rw [hneg, hpos, two_mul]

private def duhamelGainConst (a : ℝ) : ℝ :=
  if a < 0 then (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (4 : ℝ) ^ (-a) / (-a)
  else if a = 0 then 2 * Real.sqrt 2
  else (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a

private lemma duhamelGainConst_of_lt {a : ℝ} (ha : a < 0) :
    duhamelGainConst a = (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (4 : ℝ) ^ (-a) / (-a) := by
  simp [duhamelGainConst, ha]

private lemma duhamelGainConst_of_zero {a : ℝ} (ha : a = 0) :
    duhamelGainConst a = 2 * Real.sqrt 2 := by
  simp [duhamelGainConst, ha]

private lemma duhamelGainConst_of_gt {a : ℝ} (ha : 0 < a) :
    duhamelGainConst a = (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a := by
  simp [duhamelGainConst, not_lt_of_gt ha, ha.ne']

private lemma duhamelGainConst_pos (a : ℝ) : 0 < duhamelGainConst a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [duhamelGainConst_of_lt ha]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) (by linarith)
  · rw [duhamelGainConst_of_zero rfl]; positivity
  · rw [duhamelGainConst_of_gt ha]
    exact div_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _) ha

private def duhamelGrowthFactor (a T : ℝ) : ℝ :=
  if a < 0 then duhamelGainConst a * T ^ (1 - a)
  else if a = 0 then duhamelGainConst a * Real.mulLogPow 1 T
  else duhamelGainConst a * T

private lemma duhamelGrowthFactor_of_lt {a : ℝ} (ha : a < 0) (T : ℝ) :
    duhamelGrowthFactor a T = duhamelGainConst a * T ^ (1 - a) := by
  simp [duhamelGrowthFactor, ha]

private lemma duhamelGrowthFactor_of_zero {a : ℝ} (ha : a = 0) (T : ℝ) :
    duhamelGrowthFactor a T = duhamelGainConst a * Real.mulLogPow 1 T := by
  simp [duhamelGrowthFactor, ha]

private lemma duhamelGrowthFactor_of_gt {a : ℝ} (ha : 0 < a) (T : ℝ) :
    duhamelGrowthFactor a T = duhamelGainConst a * T := by
  simp [duhamelGrowthFactor, not_lt_of_gt ha, ha.ne']

private lemma duhamelGrowthFactor_nonneg (a : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ duhamelGrowthFactor a T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [duhamelGrowthFactor_of_lt ha]
    exact mul_nonneg (duhamelGainConst_pos a).le (Real.rpow_nonneg hT _)
  · rw [duhamelGrowthFactor_of_zero rfl]
    exact mul_nonneg (duhamelGainConst_pos 0).le (Real.mulLogPow_nonneg hT)
  · rw [duhamelGrowthFactor_of_gt ha]
    exact mul_nonneg (duhamelGainConst_pos a).le hT

private lemma mul_integral_one_add_le_duhamelGrowthFactor {a R T : ℝ} (hR : 1 ≤ R)
    (hRT : R ≤ T) :
    T * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) *
        (∫ u in (1 : ℝ)..(1 + (2 * T + R)), u ^ (-(1 + a))) ≤
      duhamelGrowthFactor a T := by
  let M_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hM_a_pos : 0 < M_a := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) hRT
  let L : ℝ := 2 * T + R
  have hL_ge : 3 ≤ L := by dsimp [L]; linarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hint : (∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a))) =
        ((1 + L) ^ (-a) - 1) / (-a) := by
      rw [integral_rpow (Or.inl (by linarith))]
      have hexp : -(1 + a) + 1 = -a := by ring
      rw [hexp, Real.one_rpow]
    have hI_le : (∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a))) ≤ (4 * T) ^ (-a) / (-a) := by
      rw [hint]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have h1L : 1 + L ≤ 4 * T := by dsimp [L]; linarith
      have hrpow := Real.rpow_le_rpow (by linarith) h1L (by linarith : 0 ≤ -a)
      linarith
    have h4T : (4 * T) ^ (-a) = (4 : ℝ) ^ (-a) * T ^ (-a) :=
      Real.mul_rpow (by norm_num) hT_pos.le
    have hTpow : T * T ^ (-a) = T ^ (1 - a) := by
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos, sub_eq_add_neg]
    have hmul := mul_le_mul_of_nonneg_left hI_le (mul_nonneg hT_pos.le hM_a_pos.le)
    refine hmul.trans_eq ?_
    rw [duhamelGrowthFactor_of_lt ha, duhamelGainConst_of_lt ha, h4T]
    calc T * M_a * ((4 : ℝ) ^ (-a) * T ^ (-a) / (-a))
        = (M_a * (4 : ℝ) ^ (-a) / (-a)) * (T * T ^ (-a)) := by ring
      _ = (M_a * (4 : ℝ) ^ (-a) / (-a)) * T ^ (1 - a) := by rw [hTpow]
  · have hint : (∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + (0 : ℝ)))) = Real.log (1 + L) := by
      have heq : (fun u : ℝ ↦ u ^ (-(1 + (0 : ℝ)))) = fun u : ℝ ↦ u⁻¹ := by
        ext u; rw [add_zero, Real.rpow_neg_one]
      rw [heq, integral_inv_of_pos zero_lt_one (by linarith), div_one]
    have hlog_le : Real.log (1 + L) ≤ 2 * Real.log (2 + T) := by
      have hsq : 1 + L ≤ (2 + T) ^ 2 := by
        dsimp [L]; nlinarith [sq_nonneg T]
      have h1 := Real.log_le_log (by linarith) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hM_eq : M_a = Real.sqrt 2 := by
      dsimp [M_a]; rw [add_zero, max_eq_right zero_le_one, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left (hint ▸ hlog_le) (mul_nonneg hT_pos.le hM_a_pos.le)
    refine hmul.trans_eq ?_
    rw [duhamelGrowthFactor_of_zero rfl, duhamelGainConst_of_zero rfl,
      hM_eq, Real.mulLogPow_one_left]
    ring
  · have hnot : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + L) := notMem_uIcc_of_lt zero_lt_one (by linarith)
    have hint : (∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a))) = (1 - (1 + L) ^ (-a)) / a := by
      rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
      have hexp : -(1 + a) + 1 = -a := by ring
      rw [hexp, Real.one_rpow]
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp [ha_ne]
      ring
    have hI_le : (∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a))) ≤ 1 / a := by
      rw [hint]
      refine div_le_div_of_nonneg_right ?_ ha.le
      linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + L) (-a)]
    have hmul := mul_le_mul_of_nonneg_left hI_le (mul_nonneg hT_pos.le hM_a_pos.le)
    refine hmul.trans_eq ?_
    rw [duhamelGrowthFactor_of_gt ha, duhamelGainConst_of_gt ha]
    ring

private lemma abs_duhamelWeightOp_le_duhamelGrowthFactor {a R T B : ℝ}
    (hR : 1 ≤ R) (hRT : R ≤ T) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → v s y = 0)
    (hv_bd : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |v s y| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |duhamelWeightOp a v t x| ≤ duhamelGrowthFactor a T * B := by
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := (abs_nonneg (v t x)).trans (hv_bd t ht x)
  by_cases hx : t + R < |x|
  · rw [duhamelWeightOp_eq_zero_of_lt_abs ht.1 hx
      (fun s hs y hy ↦ hv_supp s ⟨hs.1, hs.2.trans ht.2⟩ y hy), abs_zero]
    exact mul_nonneg (duhamelGrowthFactor_nonneg a hT0) hB
  · push Not at hx
    have hv_cone : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
      hv_cont.mono fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
    have htri := (abs_duhamelWeightOp_le_duhamelWeightOp_abs (a := a) ht.1 hv_cone).trans_eq
      (duhamelWeightOp_eq_integral a (fun s y ↦ |v s y|) t x)
    let L : ℝ := 2 * T + R
    have hL0 : 0 ≤ L := by dsimp [L]; linarith
    let M_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
    have hM_a_nn : 0 ≤ M_a :=
      Real.rpow_nonneg (Real.sqrt_nonneg 2) _
    let I : ℝ := ∫ u in (1 : ℝ)..(1 + L), u ^ (-(1 + a))
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
      Real.rpow_nonneg (by linarith [hu.1]) _
    have hmaj_cont : Continuous (fun y : ℝ ↦ B * M_a * (1 + |y|) ^ (-(1 + a))) :=
      continuous_const.mul ((continuous_const.add continuous_abs).rpow_const
        fun y ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)).ne')
    have hinner_le : ∀ s ∈ Icc 0 t,
        (∫ y in (x - (t - s))..(x + (t - s)), |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2)) ≤
          2 * B * M_a * I := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hv_s : Continuous (fun y : ℝ ↦ |v s y|) := by
        rw [← continuousOn_univ]
        exact hv_cont.abs.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hsT, mem_univ _⟩
      have hf_cont : Continuous (fun y : ℝ ↦ |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2)) := by
        have heq : (fun y : ℝ ↦ |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2)) =
            fun y : ℝ ↦ |v s y| * spatialWeight a y := by
          ext y; rw [div_eq_mul_inv, ← spatialWeight_def]
        rw [heq]
        exact hv_s.mul (contDiff_spatialWeight a).continuous
      have hmono1 :
          (∫ y in (x - (t - s))..(x + (t - s)), |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2)) ≤
            ∫ y in (x - (t - s))..(x + (t - s)), B * M_a * (1 + |y|) ^ (-(1 + a)) := by
        refine intervalIntegral.integral_mono_on (by linarith [hs.2])
          (hf_cont.intervalIntegrable _ _) (hmaj_cont.intervalIntegrable _ _) fun y _ ↦ ?_
        rw [div_eq_mul_inv, ← spatialWeight_def]
        have hw := spatialWeight_le_rpow_one_add_abs a y
        have h1y : 0 < 1 + |y| := by positivity
        rw [div_eq_mul_inv, ← Real.rpow_neg h1y.le] at hw
        calc |v s y| * spatialWeight a y
            ≤ B * (M_a * (1 + |y|) ^ (-(1 + a))) :=
              mul_le_mul (hv_bd s hsT y) hw (spatialWeight_nonneg a y) hB
          _ = B * M_a * (1 + |y|) ^ (-(1 + a)) := by ring
      have hx_le := abs_le.mp hx
      have hmono2 :
          (∫ y in (x - (t - s))..(x + (t - s)), B * M_a * (1 + |y|) ^ (-(1 + a))) ≤
            ∫ y in (-L)..L, B * M_a * (1 + |y|) ^ (-(1 + a)) :=
        intervalIntegral.integral_mono_interval
          (by dsimp [L]; linarith [hx_le.1, hs.1, ht.2])
          (by linarith [hs.2])
          (by dsimp [L]; linarith [hx_le.2, hs.1, ht.2])
          (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg hB hM_a_nn)
            (Real.rpow_nonneg (by positivity) _))
          (hmaj_cont.intervalIntegrable (-L) L)
      have heval : (∫ y in (-L)..L, B * M_a * (1 + |y|) ^ (-(1 + a))) = 2 * B * M_a * I := by
        rw [intervalIntegral.integral_const_mul, integral_one_add_abs_rpow a hL0]
        dsimp [I]; ring
      exact hmono1.trans (hmono2.trans_eq heval)
    have hF_swap : ContinuousOn
        (Function.uncurry fun y s ↦ |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2))
        (Icc (x - t) (x + t) ×ˢ Icc 0 t) := by
      have hbase : ContinuousOn (Function.uncurry fun s y ↦ |v s y| * spatialWeight a y)
          (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
        hv_cone.abs.mul (((contDiff_spatialWeight a).continuous.comp continuous_snd).continuousOn)
      have hswap : ContinuousOn (Function.uncurry fun y s ↦ |v s y| * spatialWeight a y)
          (Icc (x - t) (x + t) ×ˢ Icc 0 t) :=
        hbase.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
      refine hswap.congr ?_
      rintro ⟨y, s⟩ _; dsimp [Function.uncurry]; rw [spatialWeight_def, div_eq_mul_inv]
    have houter_cont : ContinuousOn
        (fun s ↦ ∫ y in (x - (t - s))..(x + (t - s)), |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2))
        (Icc 0 t) :=
      intervalIntegral.continuousOn_integral_of_continuousOn hF_swap
        (continuousOn_const.sub (continuousOn_const.sub continuousOn_id))
        (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
        (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩)
        (fun s hs ↦ ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩)
    have houter_int : IntervalIntegrable
        (fun s ↦ ∫ y in (x - (t - s))..(x + (t - s)), |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2))
        volume 0 t :=
      ContinuousOn.intervalIntegrable (by rwa [← uIcc_of_le ht.1] at houter_cont)
    have houter_le :
        (∫ s in (0 : ℝ)..t,
            ∫ y in (x - (t - s))..(x + (t - s)), |v s y| / (1 + y ^ 2) ^ ((1 + a) / 2)) ≤
          t * (2 * B * M_a * I) := by
      have hmono := intervalIntegral.integral_mono_on ht.1 houter_int
        (continuous_const.intervalIntegrable 0 t) fun s hs ↦ hinner_le s hs
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono
    have hfinal : (2 : ℝ)⁻¹ * (t * (2 * B * M_a * I)) ≤ duhamelGrowthFactor a T * B := by
      have h1 : (2 : ℝ)⁻¹ * (t * (2 * B * M_a * I)) = (t * M_a * I) * B := by ring
      have h2 : (t * M_a * I) * B ≤ (T * M_a * I) * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hM_a_nn) hI_nn) hB
      have h3 := mul_le_mul_of_nonneg_right
        (mul_integral_one_add_le_duhamelGrowthFactor (a := a) hR hRT) hB
      exact h1.trans_le (h2.trans h3)
    exact htri.trans ((mul_le_mul_of_nonneg_left houter_le (by positivity)).trans hfinal)

/-! ### Explicit Picard parameter selection and contraction fixed point -/

private lemma duhamelGrowthFactor_lifespanNonZeroBound {p : ℝ} (a : ℝ)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * ε ^ (p - 1) =
      if a < 0 then duhamelGainConst a * c ^ (1 - a) else duhamelGainConst a * c := by
  have hε_cancel : ε ^ (-(p - 1)) * ε ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [lifespanNonZeroBound_of_lt ha, duhamelGrowthFactor_of_lt ha,
      Real.mul_rpow hc.le (Real.rpow_pos_of_pos hε _).le,
      ← Real.rpow_mul hε.le, div_mul_cancel₀ _ (by linarith : 1 - a ≠ 0)]
    simp only [ha, ↓reduceIte]
    calc duhamelGainConst a * (c ^ (1 - a) * ε ^ (-(p - 1))) * ε ^ (p - 1)
        = duhamelGainConst a * c ^ (1 - a) * (ε ^ (-(p - 1)) * ε ^ (p - 1)) := by ring
      _ = duhamelGainConst a * c ^ (1 - a) := by rw [hε_cancel, mul_one]
  · rw [lifespanNonZeroBound_of_zero rfl, duhamelGrowthFactor_of_zero rfl,
      Real.mulLogPow_invMulLogPow zero_le_one (mul_pos hc (Real.rpow_pos_of_pos hε _)).le]
    simp only [lt_irrefl (0 : ℝ), ↓reduceIte]
    calc duhamelGainConst 0 * (c * ε ^ (-(p - 1))) * ε ^ (p - 1)
        = duhamelGainConst 0 * c * (ε ^ (-(p - 1)) * ε ^ (p - 1)) := by ring
      _ = duhamelGainConst 0 * c := by rw [hε_cancel, mul_one]
  · rw [lifespanNonZeroBound_of_gt ha, duhamelGrowthFactor_of_gt ha]
    simp only [not_lt_of_gt ha, ↓reduceIte]
    calc duhamelGainConst a * (c * ε ^ (-(p - 1))) * ε ^ (p - 1)
        = duhamelGainConst a * c * (ε ^ (-(p - 1)) * ε ^ (p - 1)) := by ring
      _ = duhamelGainConst a * c := by rw [hε_cancel, mul_one]

private lemma exists_picard_params {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R)
    {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ ε₁ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
      R ≤ lifespanNonZeroBound p a c ε ∧
      duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * (2 * ε * M₀) ^ p ≤ ε * M₀ ∧
      duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * p * (2 * ε * M₀) ^ (p - 1) ≤
        1 / 2 := by
  let A : ℝ := max ((2 : ℝ) ^ p * M₀ ^ (p - 1)) (2 * p * (2 * M₀) ^ (p - 1))
  have hA_pos : 0 < A := lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two p) (Real.rpow_pos_of_pos hM₀ _)) (le_max_left _ _)
  let c : ℝ :=
    if a < 0 then (1 / (duhamelGainConst a * A)) ^ (1 / (1 - a))
    else 1 / (duhamelGainConst a * A)
  have hc_pos : 0 < c := by
    dsimp [c]; split_ifs
    · exact Real.rpow_pos_of_pos (div_pos one_pos (mul_pos (duhamelGainConst_pos a) hA_pos)) _
    · exact div_pos one_pos (mul_pos (duhamelGainConst_pos a) hA_pos)
  let ε₁ : ℝ :=
    if a < 0 then (c / R) ^ ((1 - a) / (p - 1))
    else if a = 0 then (c / Real.mulLogPow 1 R) ^ (1 / (p - 1))
    else (c / R) ^ (1 / (p - 1))
  have hR_pos : 0 < R := by linarith
  have hphiR_pos : 0 < Real.mulLogPow 1 R := Real.mulLogPow_pos hR_pos
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]; split_ifs
    · exact Real.rpow_pos_of_pos (div_pos hc_pos hR_pos) _
    · exact Real.rpow_pos_of_pos (div_pos hc_pos hphiR_pos) _
    · exact Real.rpow_pos_of_pos (div_pos hc_pos hR_pos) _
  have hR_le_ε₁ : R ≤ lifespanNonZeroBound p a c ε₁ := by
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [lifespanNonZeroBound_of_lt ha]
      have hε₁_eq : ε₁ = (c / R) ^ ((1 - a) / (p - 1)) := by
        dsimp [ε₁]; simp only [ha, ↓reduceIte]
      rw [hε₁_eq, ← Real.rpow_mul (div_pos hc_pos hR_pos).le]
      have hexp : ((1 - a) / (p - 1)) * (-(p - 1) / (1 - a)) = -1 := by
        field_simp [hp1_ne, (by linarith : 1 - a ≠ 0)]
      rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hc_pos.ne']
    · rw [lifespanNonZeroBound_of_zero rfl]
      have hε₁_eq : ε₁ = (c / Real.mulLogPow 1 R) ^ (1 / (p - 1)) := by
        dsimp [ε₁]; simp only [lt_irrefl (0 : ℝ), ↓reduceIte]
      rw [hε₁_eq, ← Real.rpow_mul (div_pos hc_pos hphiR_pos).le]
      have hexp : (1 / (p - 1)) * (-(p - 1)) = -1 := by field_simp [hp1_ne]
      rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hc_pos.ne',
        Real.invMulLogPow_mulLogPow zero_le_one hR_pos.le]
    · rw [lifespanNonZeroBound_of_gt ha]
      have hε₁_eq : ε₁ = (c / R) ^ (1 / (p - 1)) := by
        dsimp [ε₁]; simp only [not_lt_of_gt ha, ha.ne', ↓reduceIte]
      rw [hε₁_eq, ← Real.rpow_mul (div_pos hc_pos hR_pos).le]
      have hexp : (1 / (p - 1)) * (-(p - 1)) = -1 := by field_simp [hp1_ne]
      rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hc_pos.ne']
  refine ⟨ε₁, hε₁_pos, c, hc_pos, fun ε hε hε_le ↦ ?_⟩
  have hG_eq : duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * ε ^ (p - 1) = 1 / A := by
    rw [duhamelGrowthFactor_lifespanNonZeroBound a hc_pos hε]
    split_ifs with ha
    · have hc_eq : c = (1 / (duhamelGainConst a * A)) ^ (1 / (1 - a)) := by
        dsimp [c]; simp only [ha, ↓reduceIte]
      rw [hc_eq, ← Real.rpow_mul (div_pos one_pos (mul_pos (duhamelGainConst_pos a) hA_pos)).le,
        one_div_mul_cancel (by linarith : 1 - a ≠ 0), Real.rpow_one]
      field_simp [(duhamelGainConst_pos a).ne', hA_pos.ne']
    · have hc_eq : c = 1 / (duhamelGainConst a * A) := by
        dsimp [c]; simp only [ha, ↓reduceIte]
      rw [hc_eq]
      field_simp [(duhamelGainConst_pos a).ne', hA_pos.ne']
  refine ⟨hR_le_ε₁.trans (lifespanNonZeroBound_antitone_eps hp hc_pos.le hε hε_le), ?_, ?_⟩
  · have hεp : ε ^ p = ε ^ (p - 1) * ε := by
      nth_rw 1 [show p = (p - 1) + 1 by ring]
      exact Real.rpow_add_one' hε.le (by linarith)
    have hMp : M₀ ^ p = M₀ ^ (p - 1) * M₀ := by
      nth_rw 1 [show p = (p - 1) + 1 by ring]
      exact Real.rpow_add_one' hM₀.le (by linarith)
    have hp_split : (2 * ε * M₀) ^ p =
        ε ^ (p - 1) * ((2 : ℝ) ^ p * M₀ ^ (p - 1)) * (ε * M₀) := by
      rw [Real.mul_rpow (by positivity) hM₀.le, Real.mul_rpow (by norm_num) hε.le, hεp, hMp]
      ring
    rw [hp_split,
      show duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) *
          (ε ^ (p - 1) * ((2 : ℝ) ^ p * M₀ ^ (p - 1)) * (ε * M₀)) =
        (duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * ε ^ (p - 1)) *
          ((2 : ℝ) ^ p * M₀ ^ (p - 1)) * (ε * M₀) by ring,
      hG_eq]
    calc (1 / A) * ((2 : ℝ) ^ p * M₀ ^ (p - 1)) * (ε * M₀)
        ≤ (1 / A) * A * (ε * M₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      _ = ε * M₀ := by field_simp [hA_pos.ne']
  · have hp1_split : (2 * ε * M₀) ^ (p - 1) = ε ^ (p - 1) * (2 * M₀) ^ (p - 1) := by
      rw [show 2 * ε * M₀ = ε * (2 * M₀) by ring, Real.mul_rpow hε.le (by positivity)]
    rw [hp1_split,
      show duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * p *
          (ε ^ (p - 1) * (2 * M₀) ^ (p - 1)) =
        (duhamelGrowthFactor a (lifespanNonZeroBound p a c ε) * ε ^ (p - 1)) *
          (p * (2 * M₀) ^ (p - 1)) by ring,
      hG_eq]
    have hle_half : p * (2 * M₀) ^ (p - 1) ≤ A / 2 := by
      linarith [le_max_right ((2 : ℝ) ^ p * M₀ ^ (p - 1)) (2 * p * (2 * M₀) ^ (p - 1))]
    calc (1 / A) * (p * (2 * M₀) ^ (p - 1))
        ≤ (1 / A) * (A / 2) := mul_le_mul_of_nonneg_left hle_half (by positivity)
      _ = 1 / 2 := by field_simp [hA_pos.ne']

private lemma abs_add_mul_dAlembert_le {f g : ℝ → ℝ} {M₀ ε T_max : ℝ}
    (hdA_bd : ∀ t ≥ 0, ∀ x : ℝ, |TauCeti.PDE.dAlembert f g t x| ≤ M₀)
    (hε : 0 < ε) {V : ℝ → ℝ → ℝ} (hV_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |V s y| ≤ ε * M₀)
    {s : ℝ} (hs : s ∈ Icc 0 T_max) (y : ℝ) :
    |V s y + ε * TauCeti.PDE.dAlembert f g s y| ≤ 2 * ε * M₀ := by
  have h1 := abs_add_le (V s y) (ε * TauCeti.PDE.dAlembert f g s y)
  have h2 : |ε * TauCeti.PDE.dAlembert f g s y| ≤ ε * M₀ := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hdA_bd s hs.1 y) hε.le
  linarith [hV_bd s hs y]

private lemma picard_step_props {p a R M₀ ε T_max : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    (hdA_bd : ∀ t ≥ 0, ∀ x : ℝ, |TauCeti.PDE.dAlembert f g t x| ≤ M₀)
    (hε : 0 < ε) (hT_ge : R ≤ T_max)
    (hInv : duhamelGrowthFactor a T_max * (2 * ε * M₀) ^ p ≤ ε * M₀)
    {V : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 T_max ×ˢ univ))
    (hV_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → V s y = 0)
    (hV_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |V s y| ≤ ε * M₀) :
    let ΦV := duhamelWeightOp a (fun s y ↦ |V s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p)
    ContinuousOn (Function.uncurry ΦV) (Icc 0 T_max ×ˢ univ) ∧
      (∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → ΦV s y = 0) ∧
      (∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |ΦV s y| ≤ ε * M₀) := by
  have hT0 : 0 ≤ T_max := by linarith
  have hu0_cont : Continuous (Function.uncurry (TauCeti.PDE.dAlembert f g)) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).continuous
  have hforce_cont : ContinuousOn
      (Function.uncurry fun s y ↦ |V s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p)
      (Icc 0 T_max ×ˢ univ) := by
    have hsum : ContinuousOn
        (Function.uncurry fun s y ↦ V s y + ε * TauCeti.PDE.dAlembert f g s y)
        (Icc 0 T_max ×ˢ univ) :=
      hV_cont.add (continuous_const.mul hu0_cont).continuousOn
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_continuousOn hsum.abs
  have hforce_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| →
      |V s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p = 0 := by
    intro s hs y hy
    have hdA0 : TauCeti.PDE.dAlembert f g s y = 0 :=
      PDE.dAlembert_eq_zero_of_lt_abs hs.1 hy
        (fun _ hz ↦ eq_zero_of_tsupport_subset_Icc hf_supp hz)
        (fun _ hz ↦ eq_zero_of_tsupport_subset_Icc hg_supp hz)
    rw [hV_supp s hs y hy, hdA0, mul_zero, add_zero, abs_zero, Real.zero_rpow (by positivity)]
  refine ⟨continuousOn_duhamelWeightOp hT0 hforce_cont, ?_, ?_⟩
  · intro s hs y hy
    exact duhamelWeightOp_eq_zero_of_lt_abs hs.1 hy
      fun r hr z hz ↦ hforce_supp r ⟨hr.1, hr.2.trans hs.2⟩ z hz
  · intro s hs y
    have hforce_bd : ∀ r ∈ Icc 0 T_max, ∀ z : ℝ,
        |(|V r z + ε * TauCeti.PDE.dAlembert f g r z| ^ p)| ≤ (2 * ε * M₀) ^ p := by
      intro r hr z
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_add_mul_dAlembert_le hdA_bd hε hV_bd hr z) (by linarith)
    exact (abs_duhamelWeightOp_le_duhamelGrowthFactor hR hT_ge
      hforce_cont hforce_supp hforce_bd hs y).trans hInv

private lemma picard_contraction {p a R M₀ ε T_max D : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    (hdA_bd : ∀ t ≥ 0, ∀ x : ℝ, |TauCeti.PDE.dAlembert f g t x| ≤ M₀)
    (hε : 0 < ε) (hT_ge : R ≤ T_max)
    (hCon : duhamelGrowthFactor a T_max * p * (2 * ε * M₀) ^ (p - 1) ≤ 1 / 2)
    {V₁ V₂ : ℝ → ℝ → ℝ}
    (hV₁_cont : ContinuousOn (Function.uncurry V₁) (Icc 0 T_max ×ˢ univ))
    (hV₂_cont : ContinuousOn (Function.uncurry V₂) (Icc 0 T_max ×ˢ univ))
    (hV₁_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → V₁ s y = 0)
    (hV₂_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → V₂ s y = 0)
    (hV₁_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |V₁ s y| ≤ ε * M₀)
    (hV₂_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |V₂ s y| ≤ ε * M₀)
    (hD : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |V₁ s y - V₂ s y| ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T_max) (x : ℝ) :
    |duhamelWeightOp a (fun s y ↦ |V₁ s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p) t x -
      duhamelWeightOp a (fun s y ↦ |V₂ s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p) t x| ≤
      (1 / 2) * D := by
  let S : Set (ℝ × ℝ) := Icc 0 T_max ×ˢ univ
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hdA_bd 0 le_rfl 0)
  let u0 : ℝ → ℝ → ℝ := TauCeti.PDE.dAlembert f g
  have hu0_cont : Continuous (Function.uncurry u0) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).continuous
  let W₁ : ℝ → ℝ → ℝ := fun s y ↦ |V₁ s y + ε * u0 s y| ^ p
  let W₂ : ℝ → ℝ → ℝ := fun s y ↦ |V₂ s y + ε * u0 s y| ^ p
  have hW₁_cont : ContinuousOn (Function.uncurry W₁) S :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_continuousOn
      (hV₁_cont.add (continuous_const.mul hu0_cont).continuousOn).abs
  have hW₂_cont : ContinuousOn (Function.uncurry W₂) S :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_continuousOn
      (hV₂_cont.add (continuous_const.mul hu0_cont).continuousOn).abs
  have hrect : uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|) ⊆ S := by
    rw [uIcc_of_le ht.1]
    intro q hq
    exact ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
  rw [← duhamelWeightOp_sub (hW₁_cont.mono hrect) (hW₂_cont.mono hrect)]
  have hdiff_cont : ContinuousOn (Function.uncurry (W₁ - W₂)) S :=
    (hW₁_cont.sub hW₂_cont).congr fun _ _ ↦ rfl
  have hdiff_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → (W₁ - W₂) s y = 0 := by
    intro s hs y hy
    have hdA0 : u0 s y = 0 := PDE.dAlembert_eq_zero_of_lt_abs hs.1 hy
      (fun _ hz ↦ eq_zero_of_tsupport_subset_Icc hf_supp hz)
      (fun _ hz ↦ eq_zero_of_tsupport_subset_Icc hg_supp hz)
    simp only [Pi.sub_apply, W₁, W₂, hV₁_supp s hs y hy, hV₂_supp s hs y hy, hdA0,
      mul_zero, add_zero, sub_self]
  have hdiff_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ,
      |(W₁ - W₂) s y| ≤ p * (2 * ε * M₀) ^ (p - 1) * D := by
    intro s hs y
    have hA := abs_add_mul_dAlembert_le hdA_bd hε hV₁_bd hs y
    have hB := abs_add_mul_dAlembert_le hdA_bd hε hV₂_bd hs y
    have hlip := abs_rpow_sub_abs_rpow_le hp hA hB
    rw [show (V₁ s y + ε * u0 s y) - (V₂ s y + ε * u0 s y) = V₁ s y - V₂ s y by ring] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hD s hs y)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD t ht x)
  have hbd := abs_duhamelWeightOp_le_duhamelGrowthFactor (a := a) hR hT_ge
    hdiff_cont hdiff_supp hdiff_bd ht x
  refine hbd.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCon hD0

private lemma picard_fixedPoint_sol {p a R M₀ ε T_max : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    (hdA_bd : ∀ t ≥ 0, ∀ x : ℝ, |TauCeti.PDE.dAlembert f g t x| ≤ M₀)
    (hε : 0 < ε) (hT_ge : R ≤ T_max)
    (hInv : duhamelGrowthFactor a T_max * (2 * ε * M₀) ^ p ≤ ε * M₀)
    (hCon : duhamelGrowthFactor a T_max * p * (2 * ε * M₀) ^ (p - 1) ≤ 1 / 2) :
    ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T_max u := by
  have hT_pos : 0 < T_max := by linarith
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hdA_bd 0 le_rfl 0)
  let S : Set (ℝ × ℝ) := Icc 0 T_max ×ˢ univ
  let u0 : ℝ → ℝ → ℝ := TauCeti.PDE.dAlembert f g
  let Φ : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) := fun V ↦
    duhamelWeightOp a (fun s y ↦ |V s y + ε * u0 s y| ^ p)
  let U : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ _ ↦ 0) fun _ prev ↦ Φ prev
  have hU_prop : ∀ n : ℕ, ContinuousOn (Function.uncurry (U n)) S ∧
      (∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → U n s y = 0) ∧
      (∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |U n s y| ≤ ε * M₀) := by
    intro n
    induction n with
    | zero =>
      exact ⟨continuousOn_const, fun _ _ _ _ ↦ rfl,
        fun _ _ _ ↦ by change |0| ≤ ε * M₀; rw [abs_zero]; exact mul_nonneg hε.le hM₀⟩
    | succ n ih =>
      exact picard_step_props hp hR hf hg hf_supp hg_supp hdA_bd hε hT_ge hInv ih.1 ih.2.1 ih.2.2
  have hU_diff : ∀ n : ℕ, ∀ s ∈ Icc 0 T_max, ∀ y : ℝ,
      |U (n + 1) s y - U n s y| ≤ ε * M₀ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro s hs y
      simpa [U] using (hU_prop 1).2.2 s hs y
    | succ n ih =>
      intro s hs y
      have h1 := picard_contraction hp hR hf hg hf_supp hg_supp hdA_bd hε hT_ge hCon
        (hU_prop (n + 1)).1 (hU_prop n).1 (hU_prop (n + 1)).2.1 (hU_prop n).2.1
        (hU_prop (n + 1)).2.2 (hU_prop n).2.2 ih hs y
      refine h1.trans_eq ?_
      rw [pow_succ']
      ring
  let ΔU : ℕ → ℝ × ℝ → ℝ := fun n q ↦ U (n + 1) q.1 q.2 - U n q.1 q.2
  let U_lim : ℝ → ℝ → ℝ := fun t x ↦ ∑' n : ℕ, ΔU n (t, x)
  have hsum_eq : ∀ N : ℕ, ∀ q : ℝ × ℝ, ∑ n ∈ Finset.range N, ΔU n q = U N q.1 q.2 := by
    intro N q
    simpa [ΔU, U] using Finset.sum_range_sub (fun n ↦ U n q.1 q.2) N
  have hu_sum : Summable (fun n : ℕ ↦ ε * M₀ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (ε * M₀)
  have hUnif : TendstoUniformlyOn (fun N q ↦ U N q.1 q.2) (Function.uncurry U_lim) atTop S := by
    have ht := tendstoUniformlyOn_tsum_nat hu_sum (f := ΔU) (s := S) fun n q hq ↦ by
      simpa [Real.norm_eq_abs, ΔU] using hU_diff n q.1 hq.1 q.2
    rw [show (fun N q ↦ ∑ n ∈ Finset.range N, ΔU n q) = fun N q ↦ U N q.1 q.2 from
        funext₂ hsum_eq,
      show (fun q ↦ ∑' n : ℕ, ΔU n q) = Function.uncurry U_lim from rfl] at ht
    exact ht
  have hUlim_cont : ContinuousOn (Function.uncurry U_lim) S :=
    hUnif.continuousOn (Frequently.of_forall fun n ↦ (hU_prop n).1)
  have hUlim_supp : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, s + R < |y| → U_lim s y = 0 := by
    intro s hs y hy
    have hpt : Tendsto (fun N ↦ U N s y) atTop (𝓝 (U_lim s y)) :=
      hUnif.tendsto_at (x := (s, y)) ⟨hs, mem_univ y⟩
    have h0 : (fun N ↦ U N s y) = fun _ ↦ 0 := funext fun n ↦ (hU_prop n).2.1 s hs y hy
    rw [h0] at hpt
    exact (tendsto_const_nhds_iff.mp hpt).symm
  have hUlim_bd : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |U_lim s y| ≤ ε * M₀ := by
    intro s hs y
    have hpt : Tendsto (fun N ↦ |U N s y|) atTop (𝓝 |U_lim s y|) :=
      (continuous_abs.tendsto _).comp (hUnif.tendsto_at (x := (s, y)) ⟨hs, mem_univ y⟩)
    exact le_of_tendsto hpt (Eventually.of_forall fun n ↦ (hU_prop n).2.2 s hs y)
  have hUlim_fp : ∀ t ∈ Icc 0 T_max, ∀ x : ℝ, U_lim t x = Φ U_lim t x := by
    intro t ht x
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnif (η / 2) (half_pos hη))
    have hN0 : ∀ s ∈ Icc 0 T_max, ∀ y : ℝ, |U N s y - U_lim s y| ≤ η / 2 := fun s hs y ↦ by
      have hd := (hN N le_rfl (s, y) ⟨hs, mem_univ y⟩).le
      rwa [Real.dist_eq, abs_sub_comm] at hd
    have hN1 : |U (N + 1) t x - U_lim t x| ≤ η / 2 := by
      have hd := (hN (N + 1) (Nat.le_succ N) (t, x) ⟨ht, mem_univ x⟩).le
      rwa [Real.dist_eq, abs_sub_comm] at hd
    have hcontr := picard_contraction hp hR hf hg hf_supp hg_supp hdA_bd hε hT_ge hCon
      (hU_prop N).1 hUlim_cont (hU_prop N).2.1 hUlim_supp (hU_prop N).2.2 hUlim_bd hN0 ht x
    change |U (N + 1) t x - Φ U_lim t x| ≤ (1 / 2) * (η / 2) at hcontr
    calc |U_lim t x - Φ U_lim t x|
        ≤ |U_lim t x - U (N + 1) t x| + |U (N + 1) t x - Φ U_lim t x| := abs_sub_le _ _ _
      _ = |U (N + 1) t x - U_lim t x| + |U (N + 1) t x - Φ U_lim t x| := by rw [abs_sub_comm]
      _ ≤ η / 2 + (1 / 2) * (η / 2) := add_le_add hN1 hcontr
      _ ≤ 0 + η := by linarith
  let u : ℝ → ℝ → ℝ := fun t x ↦ ε * u0 t x + U_lim t x
  have hu_int : IsWeightedWaveIntegralSol p a ε f g T_max u := by
    refine isWeightedWaveIntegralSol_iff.mpr ⟨hT_pos, ?_, ?_⟩
    · have hu_cont : ContinuousOn (Function.uncurry u) S :=
        (continuous_const.mul (TauCeti.PDE.contDiff_dAlembert hf hg).continuous).continuousOn.add
          hUlim_cont
      exact hu_cont.mono fun q hq ↦ ⟨Ico_subset_Icc_self hq.1, hq.2⟩
    · intro t ht x
      have ht_Icc : t ∈ Icc 0 T_max := Ico_subset_Icc_self ht
      dsimp only [u]
      rw [hUlim_fp t ht_Icc x]
      congr 1
      refine duhamelWeightOp_congr fun s _ y _ ↦ ?_
      rw [add_comm]
  exact ⟨u, hu_int.isWeightedWaveClassicalSol hp hf hg⟩

/-! ### Main theorems -/

/-- **Existence of a classical solution up to `lifespanNonZeroBound`**: for `1 < p`, `a : ℝ`,
`1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` (without requiring `∫ x, g x ≠ 0`),
there exist `ε₁ > 0` and `c > 0` (independent of `ε`) such that for every `0 < ε ≤ ε₁`, the
weighted semilinear wave Cauchy problem admits a classical `C²` solution on
`[0, lifespanNonZeroBound p a c ε) × ℝ`. -/
theorem exists_classicalSol_at_lifespanNonZeroBound
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∃ ε₁ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g (lifespanNonZeroBound p a c ε) u := by
  obtain ⟨M₀, hM₀, hdA_bd⟩ :=
    exists_pos_abs_dAlembert_le hf.continuous hg.continuous hf_supp hg_supp
  obtain ⟨ε₁, hε₁, c, hc, hparams⟩ := exists_picard_params hp a hR hM₀
  refine ⟨ε₁, hε₁, c, hc, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨hT_ge, hInv, hCon⟩ := hparams ε hε hε_le
  exact picard_fixedPoint_sol hp hR hf hg hf_supp hg_supp hdA_bd hε hT_ge hInv hCon

/-- **Lower bound on the classical lifespan for general compactly supported data**: for `1 < p`,
`a : ℝ`, `1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` (with no nonzero-mean
condition required on `g`), there exist `ε₁ > 0` and `c > 0` (independent of `ε`) such that for
all `0 < ε ≤ ε₁` and all `0 < T ≤ lifespanNonZeroBound p a c ε`, the weighted semilinear wave
Cauchy problem admits a classical `C²` solution on `[0, T) × ℝ`. -/
theorem exists_classicalSol_lowerBound_nonZero
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∃ ε₁ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ T, 0 < T → T ≤ lifespanNonZeroBound p a c ε →
      ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  obtain ⟨ε₁, hε₁, c, hc, hsol⟩ :=
    exists_classicalSol_at_lifespanNonZeroBound hp a hR hf hg hf_supp hg_supp
  refine ⟨ε₁, hε₁, c, hc, fun ε hε hε_le T hT hT_le ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsol ε hε hε_le
  exact ⟨u, hu.mono hT hT_le⟩

end Papers.arxiv_2103_08156
