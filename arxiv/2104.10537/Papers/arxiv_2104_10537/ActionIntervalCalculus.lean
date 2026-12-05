module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Action Interval Calculus and Truncated-Characteristic Differentiation

This module provides the support-box, indicator-integral, and parametric interval-integral
differentiation infrastructure used to derive the Fubini representation and weak time derivative
$\partial_t H = 2 E$ for the kinetic-energy action potential $H(x, t)$ (`arXiv:2104.10537v1`,
Lemma ``) under standard Lean axioms.

Differentiating $t \mapsto \int_{a_1}^{b_1} \min(X(t) - x, 0)\,\varphi(x, t)\,dx$ and
$t \mapsto \int_{a_1}^{b_1} \max(Y(t) - x, 0)\,\varphi(x, t)\,dx$ directly whenever $X, Y$ are
differentiable at $t_0$ avoids Stampacchia / exceptional-set issues across spatial discontinuities.

## Main declarations

- `exists_compact_box_subset_Ioi_prod`: compact-support rectangle containment in $(0, \infty)^2$.
- `intervalIntegral_neg_indicator_lt_eq`, `intervalIntegral_indicator_gt_eq`: exact indicator
  antiderivatives $-\int_{a_1}^{b_1} \mathbf{1}_{y < x}\,dx = \min(y - b_1, 0) - \min(y - a_1, 0)$
  and $\int_{a_1}^{b_1} \mathbf{1}_{x < y}\,dx = \max(y - a_1, 0) - \max(y - b_1, 0)$.
- `hasDerivAt_integral_min_mul`, `hasDerivAt_integral_max_mul`: Leibniz-type differentiation
  formulas along any pointwise differentiable curve $X$ or $Y$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Supporting calculus for Lemma ``, `\eqref{e3.24}`, and $H_t = 2 E$
    (lines 1130--1193).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### 1. Compact-Support Boxes and Indicator Integral Identities -/

section IndicatorCalculus

/-- Any compactly supported function `φ : ℝ × ℝ → ℝ` with `tsupport φ ⊆ (0, ∞) × (0, ∞)` is
supported in an open box `(a₁, b₁) × (a₂, b₂)` strictly inside `(0, ∞)^2`. -/
theorem exists_compact_box_subset_Ioi_prod {φ : ℝ × ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ < b₁ ∧ 0 < a₂ ∧ a₂ < b₂ ∧
      tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp [hemp]⟩
  · have hK : IsCompact (tsupport φ) := hφ_supp
    obtain ⟨p₁, hp₁, hmin₁⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q₁, hq₁, hmax₁⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨p₂, hp₂, hmin₂⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨q₂, hq₂, hmax₂⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hp₁_pos : 0 < p₁.1 := (hφ_pos hp₁).1
    have hp₂_pos : 0 < p₂.2 := (hφ_pos hp₂).2
    have hle₁ : p₁.1 ≤ q₁.1 := hmin₁ hq₁
    have hle₂ : p₂.2 ≤ q₂.2 := hmin₂ hq₂
    refine ⟨p₁.1 / 2, q₁.1 + 1, p₂.2 / 2, q₂.2 + 1, by linarith, by linarith,
      by linarith, by linarith, fun z hz ↦ Set.mem_prod.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [show p₁.1 ≤ z.1 from hmin₁ hz]
    · linarith [show z.1 ≤ q₁.1 from hmax₁ hz]
    · linarith [show p₂.2 ≤ z.2 from hmin₂ hz]
    · linarith [show z.2 ≤ q₂.2 from hmax₂ hz]

/-- Exact spatial antiderivative for `-(if y < x then 1 else 0)` on `[a₁, b₁]`. -/
theorem intervalIntegral_neg_indicator_lt_eq (a₁ b₁ y : ℝ) (hab : a₁ ≤ b₁) :
    (∫ x in a₁..b₁, -(if y < x then (1 : ℝ) else 0)) =
      min (y - b₁) 0 - min (y - a₁) 0 := by
  have hid : ∀ x : ℝ, (if y < x then (1 : ℝ) else 0) = (Set.Ioi y).indicator (fun _ ↦ 1) x := by
    intro x; simp [Set.indicator]
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg,
    show -(min (y - b₁) 0 - min (y - a₁) 0) = max (b₁ - y) 0 - max (a₁ - y) 0 by
      rw [min_def, min_def, max_def, max_def]; split_ifs <;> linarith]
  simp_rw [hid]
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Set.Ioc_inter_Ioi]
  rcases le_total b₁ y with hby | hyb
  · have hay : a₁ ≤ y := hab.trans hby
    rw [Set.Ioc_eq_empty (not_lt.mpr (le_max_iff.mpr (Or.inr hby))), measureReal_empty,
      max_eq_right (sub_nonpos.mpr hby), max_eq_right (sub_nonpos.mpr hay), sub_self]
  · rcases le_total a₁ y with hay | hya
    · rw [Real.volume_real_Ioc_of_le (max_le hab hyb), max_eq_right hay,
        max_eq_left (sub_nonneg.mpr hyb), max_eq_right (sub_nonpos.mpr hay), sub_zero]
    · rw [Real.volume_real_Ioc_of_le (max_le hab hyb), max_eq_left hya,
        max_eq_left (sub_nonneg.mpr hyb), max_eq_left (sub_nonneg.mpr hya)]
      ring

/-- Exact spatial antiderivative for `if x < y then 1 else 0` on `[a₁, b₁]`. -/
theorem intervalIntegral_indicator_gt_eq (a₁ b₁ y : ℝ) (hab : a₁ ≤ b₁) :
    (∫ x in a₁..b₁, (if x < y then (1 : ℝ) else 0)) =
      max (y - a₁) 0 - max (y - b₁) 0 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  have hid : ∀ x : ℝ, (if x < y then (1 : ℝ) else 0) = (Set.Iio y).indicator (fun _ ↦ 1) x := by
    intro x; simp [Set.indicator]
  simp_rw [hid]
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator measurableSet_Iio, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def]
  have hsub1 : Set.Ioo a₁ (min b₁ y) ⊆ Set.Ioc a₁ b₁ ∩ Set.Iio y := fun x ⟨hx1, hx2⟩ ↦
    ⟨⟨hx1, (hx2.trans_le (min_le_left _ _)).le⟩, hx2.trans_le (min_le_right _ _)⟩
  have hsub2 : Set.Ioc a₁ b₁ ∩ Set.Iio y ⊆ Set.Ioc a₁ (min b₁ y) := fun x ⟨⟨hx1, hx2⟩, hxy⟩ ↦
    ⟨hx1, le_min hx2 hxy.le⟩
  have hIoo_Ioc : volume (Set.Ioo a₁ (min b₁ y)) = volume (Set.Ioc a₁ (min b₁ y)) :=
    measure_congr Ioo_ae_eq_Ioc
  have hvol : volume (Set.Ioc a₁ b₁ ∩ Set.Iio y) = volume (Set.Ioc a₁ (min b₁ y)) :=
    le_antisymm (measure_mono hsub2) (hIoo_Ioc ▸ measure_mono hsub1)
  rw [hvol, ← Measure.real_def]
  rcases le_or_gt (min b₁ y) a₁ with hle | hlt
  · rw [Set.Ioc_eq_empty (not_lt.mpr hle), measureReal_empty]
    have hya : y ≤ a₁ := by
      rcases le_total b₁ y with hby | hyb
      · exfalso; rw [min_eq_left hby] at hle; exact absurd hab_lt (not_lt.mpr hle)
      · exact (min_eq_right hyb) ▸ hle
    have hyb : y ≤ b₁ := hya.trans hab
    rw [max_eq_right (sub_nonpos.mpr hya), max_eq_right (sub_nonpos.mpr hyb), sub_self]
  · rw [Real.volume_real_Ioc_of_le hlt.le]
    rcases le_total b₁ y with hby | hyb
    · rw [min_eq_left hby, max_eq_left (sub_nonneg.mpr (hab.trans hby)),
        max_eq_left (sub_nonneg.mpr hby)]
      ring
    · have hay : a₁ ≤ y := (lt_min_iff.mp hlt).2.le
      rw [min_eq_right hyb, max_eq_left (sub_nonneg.mpr hay), max_eq_right (sub_nonpos.mpr hyb),
        sub_zero]

private lemma min_sub_remainder_bound (y h x : ℝ) :
    |min (y + h - x) 0 - min (y - x) 0 - h * (if y < x then (1 : ℝ) else 0)| ≤
      (Set.uIcc y (y + h)).indicator (fun _ ↦ 2 * |h|) x := by
  by_cases hx : x ∈ Set.uIcc y (y + h)
  · rw [Set.indicator_of_mem hx]
    have h1 : |min (y + h - x) 0 - min (y - x) 0| ≤ |h| := by
      rw [abs_le]; constructor <;>
        (simp only [min_def]; split_ifs <;> linarith [le_abs_self h, neg_abs_le h])
    have h2 : |h * (if y < x then (1 : ℝ) else 0)| ≤ |h| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (by linarith)
  · rw [Set.indicator_of_notMem hx]
    have hlt_or_gt : (x < y ∧ x < y + h) ∨ (y < x ∧ y + h < x) := by
      rw [Set.mem_uIcc] at hx
      by_cases hy : y ≤ y + h
      · by_cases hxy : x < y
        · exact Or.inl ⟨hxy, hxy.trans_le hy⟩
        · have hyhx : y + h < x := by by_contra! h2; exact hx (Or.inl ⟨not_lt.mp hxy, h2⟩)
          exact Or.inr ⟨hy.trans_lt hyhx, hyhx⟩
      · have hy' : y + h ≤ y := (not_le.mp hy).le
        by_cases hxh : x < y + h
        · exact Or.inl ⟨hxh.trans_le hy', hxh⟩
        · have hyx : y < x := by by_contra! h2; exact hx (Or.inr ⟨not_lt.mp hxh, h2⟩)
          exact Or.inr ⟨hyx, hy'.trans_lt hyx⟩
    rcases hlt_or_gt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : 0 ≤ y - x := sub_nonneg.mpr h1.le
      have hb : 0 ≤ y + h - x := sub_nonneg.mpr h2.le
      simp [min_eq_right ha, min_eq_right hb, not_lt.mpr h1.le]
    · have ha : y - x ≤ 0 := sub_nonpos.mpr h1.le
      have hb : y + h - x ≤ 0 := sub_nonpos.mpr h2.le
      rw [min_eq_left hb, min_eq_left ha]
      simp [h1]

private lemma max_sub_remainder_bound (y h x : ℝ) :
    |max (y + h - x) 0 - max (y - x) 0 - h * (if x < y then (1 : ℝ) else 0)| ≤
      (Set.uIcc y (y + h)).indicator (fun _ ↦ 2 * |h|) x := by
  by_cases hx : x ∈ Set.uIcc y (y + h)
  · rw [Set.indicator_of_mem hx]
    have h1 : |max (y + h - x) 0 - max (y - x) 0| ≤ |h| := by
      rw [abs_le]; constructor <;>
        (simp only [max_def]; split_ifs <;> linarith [le_abs_self h, neg_abs_le h])
    have h2 : |h * (if x < y then (1 : ℝ) else 0)| ≤ |h| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (by linarith)
  · rw [Set.indicator_of_notMem hx]
    have hlt_or_gt : (x < y ∧ x < y + h) ∨ (y < x ∧ y + h < x) := by
      rw [Set.mem_uIcc] at hx
      by_cases hy : y ≤ y + h
      · by_cases hxy : x < y
        · exact Or.inl ⟨hxy, hxy.trans_le hy⟩
        · have hyhx : y + h < x := by by_contra! h2; exact hx (Or.inl ⟨not_lt.mp hxy, h2⟩)
          exact Or.inr ⟨hy.trans_lt hyhx, hyhx⟩
      · have hy' : y + h ≤ y := (not_le.mp hy).le
        by_cases hxh : x < y + h
        · exact Or.inl ⟨hxh.trans_le hy', hxh⟩
        · have hyx : y < x := by by_contra! h2; exact hx (Or.inr ⟨not_lt.mp hxh, h2⟩)
          exact Or.inr ⟨hyx, hy'.trans_lt hyx⟩
    rcases hlt_or_gt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : 0 ≤ y - x := sub_nonneg.mpr h1.le
      have hb : 0 ≤ y + h - x := sub_nonneg.mpr h2.le
      rw [max_eq_left hb, max_eq_left ha]
      simp [h1]
    · have ha : y - x ≤ 0 := sub_nonpos.mpr h1.le
      have hb : y + h - x ≤ 0 := sub_nonpos.mpr h2.le
      simp [max_eq_right ha, max_eq_right hb, not_lt.mpr h1.le]

private lemma integrable_indicator_uIcc_const (y h C : ℝ) :
    Integrable ((Set.uIcc y (y + h)).indicator (fun _ ↦ C)) volume := by
  have heq : Set.uIcc y (y + h) = Set.Icc (min y (y + h)) (max y (y + h)) := rfl
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_indicator_uIcc_const_le (a₁ b₁ y h C : ℝ) (hC : 0 ≤ C) :
    ∫ x in Set.Ioc a₁ b₁, (Set.uIcc y (y + h)).indicator (fun _ ↦ C) x ≤ C * |h| := by
  have hint_u : Integrable ((Set.uIcc y (y + h)).indicator (fun _ ↦ C)) volume :=
    integrable_indicator_uIcc_const y h C
  have hvol_uIcc : volume.real (Set.uIcc y (y + h)) = |h| := by
    rcases le_total y (y + h) with h0 | h0
    · rw [Set.uIcc_of_le h0, Real.volume_real_Icc_of_le h0, abs_of_nonneg (by linarith)]
      ring
    · rw [Set.uIcc_of_ge h0, Real.volume_real_Icc_of_le h0, abs_of_nonpos (by linarith)]
      ring
  calc
    ∫ x in Set.Ioc a₁ b₁, (Set.uIcc y (y + h)).indicator (fun _ ↦ C) x
      ≤ ∫ x, (Set.uIcc y (y + h)).indicator (fun _ ↦ C) x :=
        MeasureTheory.integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hC) x) hint_u
    _ = C * volume.real (Set.uIcc y (y + h)) := by
        rw [MeasureTheory.integral_indicator measurableSet_uIcc, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_comm]
    _ = C * |h| := by rw [hvol_uIcc]

end IndicatorCalculus

/-! ### 2. Differentiating `min(X(t) - x, 0)` and `max(Y(t) - x, 0)` Integrals -/

section ParametricDifferentiation

/-- Differentiation of `t ↦ ∫ x in Ioc a₁ b₁, min (X t - x) 0 * φ (x, t)` at any point `t₀`
where `X` is differentiable with derivative `v`. -/
theorem hasDerivAt_integral_min_mul {X : ℝ → ℝ} {t₀ v a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hX : HasDerivAt X v t₀) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    HasDerivAt (fun t ↦ ∫ x in Set.Ioc a₁ b₁, min (X t - x) 0 * φ (x, t))
      (v * (∫ x in Set.Ioc a₁ b₁, if X t₀ < x then φ (x, t₀) else 0) +
        ∫ x in Set.Ioc a₁ b₁, min (X t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) t₀ := by
  let gt : ℝ → ℝ → ℝ := fun x t ↦ fderiv ℝ φ (x, t) (0, 1)
  have hgt_cont : Continuous fun p : ℝ × ℝ ↦ gt p.1 p.2 :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hK : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc a₁ b₁ ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)).Nonempty :=
    (Set.nonempty_Icc.mpr hab).prod (Set.nonempty_Icc.mpr (by linarith))
  obtain ⟨pφ, _, hpφ⟩ := hK.exists_isMaxOn hne hφ.continuous.norm.continuousOn
  obtain ⟨pgt, _, hpgt⟩ := hK.exists_isMaxOn hne hgt_cont.norm.continuousOn
  let Mφ : ℝ := max 1 ‖φ pφ‖
  let Mgt : ℝ := max 1 ‖gt pgt.1 pgt.2‖
  have hMφ : 0 < Mφ := by positivity
  have hMgt : 0 < Mgt := by positivity
  have hφ_bd : ∀ x ∈ Set.Icc a₁ b₁, |φ (x, t₀)| ≤ Mφ := fun x hx ↦ by
    have hx_mem : ((x, t₀) : ℝ × ℝ) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc (t₀ - 1) (t₀ + 1) :=
      ⟨hx, ⟨by linarith, by linarith⟩⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (hpφ hx_mem)).trans (le_max_right _ _)
  have hgt_bd : ∀ x ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc (t₀ - 1) (t₀ + 1), |gt x u| ≤ Mgt :=
    fun x hx u hu ↦ by
      have hxu_mem : ((x, u) : ℝ × ℝ) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨hx, hu⟩
      exact ((Real.norm_eq_abs _).symm.trans_le (hpgt hxu_mem)).trans (le_max_right _ _)
  have hmin_bd : ∃ Mmin > 0, ∀ x ∈ Set.Icc a₁ b₁, |min (X t₀ - x) 0| ≤ Mmin := by
    refine ⟨max 1 (|X t₀| + max |a₁| |b₁|), by positivity, fun x hx ↦ ?_⟩
    have hxm : |x| ≤ max |a₁| |b₁| := abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le a₁, le_max_left |a₁| |b₁|],
        by linarith [hx.2, le_abs_self b₁, le_max_right |a₁| |b₁|]⟩
    have hsub : |X t₀ - x| ≤ |X t₀| + max |a₁| |b₁| :=
      (abs_sub _ _).trans (add_le_add le_rfl hxm)
    have hmn : |min (X t₀ - x) 0| ≤ |X t₀ - x| := by
      rcases le_total (X t₀ - x) 0 with h0 | h0
      · rw [min_eq_left h0, abs_of_nonpos h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg _
    exact (hmn.trans hsub).trans (le_max_right _ _)
  rcases hmin_bd with ⟨Mmin, hMmin, hmin_le⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let L₁ := ∫ x in Set.Ioc a₁ b₁, if X t₀ < x then φ (x, t₀) else 0
  let L₂ := ∫ x in Set.Ioc a₁ b₁, min (X t₀ - x) 0 * gt x t₀
  let D : ℝ := 1 + (b₁ - a₁) * (Mmin + Mφ + Mgt)
  have hD : 0 < D := by
    have : 0 ≤ b₁ - a₁ := sub_nonneg.mpr hab
    positivity
  let ε₁ : ℝ := ε / (4 * D)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hunif := hK.uniformContinuousOn_of_continuous hgt_cont.continuousOn
  obtain ⟨δu, hδu, hδu_spec⟩ := Metric.uniformContinuousOn_iff.mp hunif ε₁ hε₁
  have hX_lim := (hasDerivAt_iff_isLittleO_nhds_zero.mp hX).bound hε₁
  have hX_lip : ∀ᶠ s in 𝓝 (0 : ℝ), |X (t₀ + s) - X t₀| ≤ (|v| + 1) * |s| := by
    filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.mp hX).bound zero_lt_one] with s hs
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs] at hs
    have htri := abs_sub_abs_le_abs_sub (X (t₀ + s) - X t₀) (s * v)
    rw [one_mul] at hs
    calc
      |X (t₀ + s) - X t₀| ≤ |s * v| + |s| := by linarith [htri.trans hs]
      _ = (|v| + 1) * |s| := by rw [abs_mul]; ring
  have hS_small : ∀ᶠ s in 𝓝 (0 : ℝ),
      |s| ≤ min 1 (δu / 2) ∧ 2 * Mφ * (|v| + 1) ^ 2 * |s| ≤ ε / 4 ∧
        (|v| + 1) * Mgt * (b₁ - a₁) * |s| ≤ ε / 4 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ min 1 (δu / 2) :=
      Metric.eventually_nhds_iff.mpr ⟨min 1 (δu / 2), lt_min zero_lt_one (half_pos hδu),
        fun s hs ↦ by simpa [Real.dist_eq] using hs.le⟩
    let C₁ := 2 * Mφ * (|v| + 1) ^ 2 + 1
    let C₂ := (|v| + 1) * Mgt * (b₁ - a₁) + 1
    have hC₁ : 0 < C₁ := by positivity
    have hC₂ : 0 < C₂ := by have : 0 ≤ b₁ - a₁ := sub_nonneg.mpr hab; positivity
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ (ε / 4) / C₁ :=
      Metric.eventually_nhds_iff.mpr ⟨(ε / 4) / C₁, div_pos (by positivity) hC₁,
        fun s hs ↦ by simpa [Real.dist_eq] using hs.le⟩
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ (ε / 4) / C₂ :=
      Metric.eventually_nhds_iff.mpr ⟨(ε / 4) / C₂, div_pos (by positivity) hC₂,
        fun s hs ↦ by simpa [Real.dist_eq] using hs.le⟩
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    refine ⟨hs1, ?_, ?_⟩
    · calc
        2 * Mφ * (|v| + 1) ^ 2 * |s| ≤ C₁ * |s| := by gcongr; linarith
        _ ≤ C₁ * ((ε / 4) / C₁) := mul_le_mul_of_nonneg_left hs2 hC₁.le
        _ = ε / 4 := mul_div_cancel₀ _ hC₁.ne'
    · calc
        (|v| + 1) * Mgt * (b₁ - a₁) * |s| ≤ C₂ * |s| := by gcongr; linarith
        _ ≤ C₂ * ((ε / 4) / C₂) := mul_le_mul_of_nonneg_left hs3 hC₂.le
        _ = ε / 4 := mul_div_cancel₀ _ hC₂.ne'
  filter_upwards [hX_lim, hX_lip, hS_small] with s hXs hXlip ⟨hs_small, hs_c1, hs_c2⟩
  have hs1 : |s| ≤ 1 := hs_small.trans (min_le_left _ _)
  have hint_t : ∀ t : ℝ, IntegrableOn (fun x ↦ min (X t - x) 0 * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
    fun t ↦ (((continuous_const.sub continuous_id).min continuous_const).mul
      (hφ.continuous.comp (continuous_id.prodMk
        continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_L1 : IntegrableOn (fun x ↦ v * (if X t₀ < x then φ (x, t₀) else 0))
      (Set.Ioc a₁ b₁) volume := by
    have hm : Measurable (fun x ↦ v * (if X t₀ < x then φ (x, t₀) else 0)) :=
      measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).measurable measurable_const)
    refine (integrableOn_const (C := |v| * Mφ) (hs := measure_Ioc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hif : |if X t₀ < x then φ (x, t₀) else 0| ≤ Mφ := by
      split_ifs
      · exact hφ_bd x ⟨hx.1.le, hx.2⟩
      · rw [abs_zero]; exact hMφ.le
    exact mul_le_mul_of_nonneg_left hif (abs_nonneg v)
  have hint_L2 : IntegrableOn (fun x ↦ min (X t₀ - x) 0 * gt x t₀) (Set.Ioc a₁ b₁) volume :=
    ((((continuous_const.sub continuous_id).min continuous_const).mul
      (hgt_cont.comp (continuous_id.prodMk
        continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hrew : (∫ x in Set.Ioc a₁ b₁, min (X (t₀ + s) - x) 0 * φ (x, t₀ + s)) -
      (∫ x in Set.Ioc a₁ b₁, min (X t₀ - x) 0 * φ (x, t₀)) - s • (v * L₁ + L₂) =
      ∫ x in Set.Ioc a₁ b₁,
        ((min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0 -
            (X (t₀ + s) - X t₀) * (if X t₀ < x then 1 else 0)) * φ (x, t₀) +
          ((X (t₀ + s) - X t₀ - s * v) * (if X t₀ < x then φ (x, t₀) else 0)) +
          ((min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0) * (φ (x, t₀ + s) - φ (x, t₀))) +
          min (X t₀ - x) 0 * (φ (x, t₀ + s) - φ (x, t₀) - s * gt x t₀)) := by
    rw [smul_eq_mul, mul_add, ← mul_assoc, show s * v * L₁ = ∫ x in Set.Ioc a₁ b₁,
        s * (v * (if X t₀ < x then φ (x, t₀) else 0)) by
        dsimp only [L₁]; rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring,
      show s * L₂ = ∫ x in Set.Ioc a₁ b₁, s * (min (X t₀ - x) 0 * gt x t₀) by
        dsimp only [L₂]; rw [← MeasureTheory.integral_const_mul]]
    have hA : IntegrableOn (fun x ↦ min (X (t₀ + s) - x) 0 * φ (x, t₀ + s) -
        min (X t₀ - x) 0 * φ (x, t₀)) (Set.Ioc a₁ b₁) volume := (hint_t (t₀ + s)).sub (hint_t t₀)
    have hB : IntegrableOn (fun x ↦ s * (v * (if X t₀ < x then φ (x, t₀) else 0)) +
        s * (min (X t₀ - x) 0 * gt x t₀)) (Set.Ioc a₁ b₁) volume :=
      (hint_L1.const_mul s).add (hint_L2.const_mul s)
    rw [← MeasureTheory.integral_sub (hint_t (t₀ + s)) (hint_t t₀),
      ← MeasureTheory.integral_add (hint_L1.const_mul s) (hint_L2.const_mul s),
      ← MeasureTheory.integral_sub hA hB]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    split_ifs <;> ring
  let h := X (t₀ + s) - X t₀
  let T1 : ℝ → ℝ := fun x ↦
    (min (X t₀ + h - x) 0 - min (X t₀ - x) 0 - h * (if X t₀ < x then 1 else 0)) * φ (x, t₀)
  let T2 : ℝ → ℝ := fun x ↦ (h - s * v) * (if X t₀ < x then φ (x, t₀) else 0)
  let T3 : ℝ → ℝ := fun x ↦
    (min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0) * (φ (x, t₀ + s) - φ (x, t₀))
  let T4 : ℝ → ℝ := fun x ↦
    min (X t₀ - x) 0 * (φ (x, t₀ + s) - φ (x, t₀) - s * gt x t₀)
  have hT_int : IntegrableOn T1 (Set.Ioc a₁ b₁) volume ∧
      IntegrableOn T2 (Set.Ioc a₁ b₁) volume ∧
      IntegrableOn T3 (Set.Ioc a₁ b₁) volume ∧
      IntegrableOn T4 (Set.Ioc a₁ b₁) volume := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm : Measurable T1 := by
        refine ((((measurable_const.sub measurable_id).min measurable_const).sub
          ((measurable_const.sub measurable_id).min measurable_const)).sub
          (measurable_const.mul (Measurable.ite
            (measurableSet_lt measurable_const measurable_id) measurable_const
            measurable_const))).mul
          (hφ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
      refine (integrableOn_const (C := 2 * |h| * Mφ) (hs := measure_Ioc_lt_top.ne)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hind_le : (Set.uIcc (X t₀) (X t₀ + h)).indicator (fun _ ↦ 2 * |h|) x ≤ 2 * |h| := by
        by_cases hm' : x ∈ Set.uIcc (X t₀) (X t₀ + h) <;> simp [hm', abs_nonneg]
      exact mul_le_mul ((min_sub_remainder_bound (X t₀) h x).trans hind_le)
        (hφ_bd x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) (by positivity)
    · have hm : Measurable T2 :=
        measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (hφ.continuous.comp (continuous_id.prodMk continuous_const)).measurable measurable_const)
      refine (integrableOn_const (C := |h - s * v| * Mφ) (hs := measure_Ioc_lt_top.ne)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hif : |if X t₀ < x then φ (x, t₀) else 0| ≤ Mφ := by
        split_ifs
        · exact hφ_bd x ⟨hx.1.le, hx.2⟩
        · rw [abs_zero]; exact hMφ.le
      exact mul_le_mul_of_nonneg_left hif (abs_nonneg _)
    · exact (((((continuous_const.sub continuous_id).min continuous_const).sub
        ((continuous_const.sub continuous_id).min continuous_const)).mul
        ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).sub
          (hφ.continuous.comp (continuous_id.prodMk
            continuous_const)))).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact (((((continuous_const.sub continuous_id).min continuous_const).mul
        (((hφ.continuous.comp (continuous_id.prodMk continuous_const)).sub
          (hφ.continuous.comp (continuous_id.prodMk continuous_const))).sub
          (continuous_const.mul (hgt_cont.comp
            (continuous_id.prodMk continuous_const)))))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hmvt_diff : ∀ x ∈ Set.Icc a₁ b₁,
      |φ (x, t₀ + s) - φ (x, t₀) - s * gt x t₀| ≤ ε₁ * |s| ∧
        |φ (x, t₀ + s) - φ (x, t₀)| ≤ Mgt * |s| := fun x hx ↦ by
    have hgt_int : IntervalIntegrable (fun u ↦ gt x u) volume t₀ (t₀ + s) :=
      (hgt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hftc : φ (x, t₀ + s) - φ (x, t₀) = ∫ u in t₀..(t₀ + s), gt x u := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ φ (x, u))
        (fun u _ ↦ ?_) hgt_int).symm
      have hf := ((hφ.differentiable one_ne_zero).differentiableAt (x := (x, u))).hasFDerivAt
      simpa [gt, Function.comp_def] using
        (hf.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))).hasDerivAt
    have hsub_u : ∀ u ∈ Set.uIcc t₀ (t₀ + s), u ∈ Set.Icc (t₀ - 1) (t₀ + 1) := fun u hu ↦ by
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · exact ⟨by linarith [(abs_le.mp hs1).1], by linarith [(abs_le.mp hs1).2]⟩
      · exact ⟨by linarith [(abs_le.mp hs1).1], by linarith [(abs_le.mp hs1).2]⟩
    have hsub_gt : ∀ u ∈ Set.uIcc t₀ (t₀ + s), ‖gt x u - gt x t₀‖ ≤ ε₁ := fun u hu ↦ by
      have hu_mem := hsub_u u hu
      have hdist : dist (x, u) (x, t₀) < δu := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        have hsub : |u - t₀| ≤ |s| := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith : 0 ≤ s)]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith : s ≤ 0)]; linarith
        linarith [hs_small.trans (min_le_right 1 (δu / 2))]
      exact (hδu_spec (x, u) ⟨hx, hu_mem⟩ (x, t₀) ⟨hx, ⟨by linarith, by linarith⟩⟩ hdist).le
    have h1 : |φ (x, t₀ + s) - φ (x, t₀) - s * gt x t₀| ≤ ε₁ * |s| := by
      rw [hftc, show s * gt x t₀ = ∫ _ in t₀..(t₀ + s), gt x t₀ by
        simp [intervalIntegral.integral_const, smul_eq_mul]]
      rw [← intervalIntegral.integral_sub hgt_int intervalIntegrable_const, ← Real.norm_eq_abs]
      calc
        ‖∫ u in t₀..(t₀ + s), (gt x u - gt x t₀)‖
          ≤ ε₁ * |(t₀ + s) - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
              hsub_gt u (Set.uIoc_subset_uIcc hu)
        _ = ε₁ * |s| := by ring_nf
    have h2 : |φ (x, t₀ + s) - φ (x, t₀)| ≤ Mgt * |s| := by
      rw [hftc, ← Real.norm_eq_abs]
      calc
        ‖∫ u in t₀..(t₀ + s), gt x u‖
          ≤ Mgt * |(t₀ + s) - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              simpa [Real.norm_eq_abs] using hgt_bd x hx u (hsub_u u (Set.uIoc_subset_uIcc hu))
        _ = Mgt * |s| := by ring_nf
    exact ⟨h1, h2⟩
  have hb1 : ‖∫ x in Set.Ioc a₁ b₁, T1 x‖ ≤ 2 * Mφ * |h| ^ 2 := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x in Set.Ioc a₁ b₁, ‖T1 x‖ ≤
        ∫ x in Set.Ioc a₁ b₁, (Set.uIcc (X t₀) (X t₀ + h)).indicator (fun _ ↦ 2 * |h| * Mφ) x := by
      refine MeasureTheory.integral_mono_ae hT_int.1.norm
        (integrable_indicator_uIcc_const (X t₀) h (2 * |h| * Mφ)).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]
      dsimp only [T1]
      rw [abs_mul]
      calc
        |min (X t₀ + h - x) 0 - min (X t₀ - x) 0 - h * (if X t₀ < x then 1 else 0)| * |φ (x, t₀)|
          ≤ (Set.uIcc (X t₀) (X t₀ + h)).indicator (fun _ ↦ 2 * |h|) x * Mφ :=
            mul_le_mul (min_sub_remainder_bound (X t₀) h x) (hφ_bd x ⟨hx.1.le, hx.2⟩)
              (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
        _ = (Set.uIcc (X t₀) (X t₀ + h)).indicator (fun _ ↦ 2 * |h| * Mφ) x := by
            by_cases hm : x ∈ Set.uIcc (X t₀) (X t₀ + h) <;> simp [hm]
    calc
      ∫ x in Set.Ioc a₁ b₁, ‖T1 x‖
        ≤ (2 * |h| * Mφ) * |h| :=
          hmono.trans (integral_indicator_uIcc_const_le a₁ b₁ (X t₀) h (2 * |h| * Mφ)
            (by positivity))
      _ = 2 * Mφ * |h| ^ 2 := by ring
  have hb2 : ‖∫ x in Set.Ioc a₁ b₁, T2 x‖ ≤ |h - s * v| * Mφ * (b₁ - a₁) := by
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤))
      (C := |h - s * v| * Mφ) fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hif : |if X t₀ < x then φ (x, t₀) else 0| ≤ Mφ := by
        split_ifs
        · exact hφ_bd x ⟨hx.1.le, hx.2⟩
        · rw [abs_zero]; exact hMφ.le
      exact mul_le_mul_of_nonneg_left hif (abs_nonneg _)
    rw [Real.volume_real_Ioc_of_le hab] at hb
    exact hb
  have hb3 : ‖∫ x in Set.Ioc a₁ b₁, T3 x‖ ≤ |h| * (Mgt * |s|) * (b₁ - a₁) := by
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤))
      (C := |h| * (Mgt * |s|)) fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hmin_diff : |min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0| ≤ |h| := by
        have h1 : |min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0| ≤
            |(X (t₀ + s) - x) - (X t₀ - x)| := by
          rw [abs_le]; constructor <;>
            (simp only [min_def]; split_ifs <;>
              linarith [le_abs_self ((X (t₀ + s) - x) - (X t₀ - x)),
                neg_abs_le ((X (t₀ + s) - x) - (X t₀ - x))])
        simpa [h, show (X (t₀ + s) - x) - (X t₀ - x) = X (t₀ + s) - X t₀ by ring] using h1
      exact mul_le_mul hmin_diff (hmvt_diff x ⟨hx.1.le, hx.2⟩).2 (abs_nonneg _) (abs_nonneg _)
    rw [Real.volume_real_Ioc_of_le hab] at hb
    exact hb
  have hb4 : ‖∫ x in Set.Ioc a₁ b₁, T4 x‖ ≤ Mmin * (ε₁ * |s|) * (b₁ - a₁) := by
    have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤))
      (C := Mmin * (ε₁ * |s|)) fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hmin_le x ⟨hx.1.le, hx.2⟩) (hmvt_diff x ⟨hx.1.le, hx.2⟩).1
        (abs_nonneg _) hMmin.le
    rw [Real.volume_real_Ioc_of_le hab] at hb
    exact hb
  rw [hrew]
  have hsum_eq : (fun x ↦
      ((min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0 -
          (X (t₀ + s) - X t₀) * (if X t₀ < x then 1 else 0)) * φ (x, t₀) +
        ((X (t₀ + s) - X t₀ - s * v) * (if X t₀ < x then φ (x, t₀) else 0)) +
        ((min (X (t₀ + s) - x) 0 - min (X t₀ - x) 0) * (φ (x, t₀ + s) - φ (x, t₀))) +
        min (X t₀ - x) 0 * (φ (x, t₀ + s) - φ (x, t₀) - s * gt x t₀))) =
      fun x ↦ T1 x + T2 x + T3 x + T4 x := by
    ext x; dsimp only [T1, T2, T3, T4, h]; ring_nf
  have hT12 : IntegrableOn (fun x ↦ T1 x + T2 x) (Set.Ioc a₁ b₁) volume :=
    hT_int.1.add hT_int.2.1
  have hT123 : IntegrableOn (fun x ↦ T1 x + T2 x + T3 x) (Set.Ioc a₁ b₁) volume :=
    hT12.add hT_int.2.2.1
  rw [hsum_eq, MeasureTheory.integral_add hT123 hT_int.2.2.2,
    MeasureTheory.integral_add hT12 hT_int.2.2.1,
    MeasureTheory.integral_add hT_int.1 hT_int.2.1]
  have hb1' : ‖∫ x in Set.Ioc a₁ b₁, T1 x‖ ≤ (ε / 4) * |s| := by
    have hsq : |h| ^ 2 ≤ ((|v| + 1) * |s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hXlip 2
    calc
      ‖∫ x in Set.Ioc a₁ b₁, T1 x‖ ≤ 2 * Mφ * |h| ^ 2 := hb1
      _ ≤ 2 * Mφ * ((|v| + 1) * |s|) ^ 2 := by gcongr
      _ = (2 * Mφ * (|v| + 1) ^ 2 * |s|) * |s| := by ring
      _ ≤ (ε / 4) * |s| := mul_le_mul_of_nonneg_right hs_c1 (abs_nonneg _)
  have hb2' : ‖∫ x in Set.Ioc a₁ b₁, T2 x‖ ≤ (ε / 4) * |s| := by
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs] at hXs
    calc
      ‖∫ x in Set.Ioc a₁ b₁, T2 x‖ ≤ |h - s * v| * Mφ * (b₁ - a₁) := hb2
      _ ≤ (ε₁ * |s|) * Mφ * (b₁ - a₁) := by gcongr
      _ = ε₁ * ((b₁ - a₁) * Mφ) * |s| := by ring
      _ ≤ ε₁ * D * |s| := by
          gcongr
          have : 0 ≤ b₁ - a₁ := sub_nonneg.mpr hab
          dsimp only [D]; linarith [mul_nonneg this hMmin.le, mul_nonneg this hMgt.le]
      _ = (ε / 4) * |s| := by dsimp only [ε₁]; field_simp
  have hb3' : ‖∫ x in Set.Ioc a₁ b₁, T3 x‖ ≤ (ε / 4) * |s| := by
    calc
      ‖∫ x in Set.Ioc a₁ b₁, T3 x‖ ≤ |h| * (Mgt * |s|) * (b₁ - a₁) := hb3
      _ ≤ ((|v| + 1) * |s|) * (Mgt * |s|) * (b₁ - a₁) := by gcongr
      _ = ((|v| + 1) * Mgt * (b₁ - a₁) * |s|) * |s| := by ring
      _ ≤ (ε / 4) * |s| := mul_le_mul_of_nonneg_right hs_c2 (abs_nonneg _)
  have hb4' : ‖∫ x in Set.Ioc a₁ b₁, T4 x‖ ≤ (ε / 4) * |s| := by
    calc
      ‖∫ x in Set.Ioc a₁ b₁, T4 x‖ ≤ Mmin * (ε₁ * |s|) * (b₁ - a₁) := hb4
      _ = ε₁ * ((b₁ - a₁) * Mmin) * |s| := by ring
      _ ≤ ε₁ * D * |s| := by
          gcongr
          have : 0 ≤ b₁ - a₁ := sub_nonneg.mpr hab
          dsimp only [D]; linarith [mul_nonneg this hMφ.le, mul_nonneg this hMgt.le]
      _ = (ε / 4) * |s| := by dsimp only [ε₁]; field_simp
  have htri1 : ‖((∫ x in Set.Ioc a₁ b₁, T1 x) + (∫ x in Set.Ioc a₁ b₁, T2 x) +
      (∫ x in Set.Ioc a₁ b₁, T3 x)) + ∫ x in Set.Ioc a₁ b₁, T4 x‖ ≤
      ‖(∫ x in Set.Ioc a₁ b₁, T1 x) + (∫ x in Set.Ioc a₁ b₁, T2 x) +
        (∫ x in Set.Ioc a₁ b₁, T3 x)‖ + ‖∫ x in Set.Ioc a₁ b₁, T4 x‖ := norm_add_le _ _
  have htri2 : ‖((∫ x in Set.Ioc a₁ b₁, T1 x) + (∫ x in Set.Ioc a₁ b₁, T2 x)) +
      ∫ x in Set.Ioc a₁ b₁, T3 x‖ ≤
      ‖(∫ x in Set.Ioc a₁ b₁, T1 x) + (∫ x in Set.Ioc a₁ b₁, T2 x)‖ +
        ‖∫ x in Set.Ioc a₁ b₁, T3 x‖ := norm_add_le _ _
  have htri3 : ‖(∫ x in Set.Ioc a₁ b₁, T1 x) + ∫ x in Set.Ioc a₁ b₁, T2 x‖ ≤
      ‖∫ x in Set.Ioc a₁ b₁, T1 x‖ + ‖∫ x in Set.Ioc a₁ b₁, T2 x‖ := norm_add_le _ _
  rw [Real.norm_eq_abs s]
  linarith

/-- Differentiation of `t ↦ ∫ x in Ioc a₁ b₁, max (Y t - x) 0 * φ (x, t)` at any point `t₀`
where `Y` is differentiable with derivative `v`. -/
theorem hasDerivAt_integral_max_mul {Y : ℝ → ℝ} {t₀ v a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hY : HasDerivAt Y v t₀) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    HasDerivAt (fun t ↦ ∫ x in Set.Ioc a₁ b₁, max (Y t - x) 0 * φ (x, t))
      (v * (∫ x in Set.Ioc a₁ b₁, if x < Y t₀ then φ (x, t₀) else 0) +
        ∫ x in Set.Ioc a₁ b₁, max (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) t₀ := by
  have hgt_cont : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h1 : HasDerivAt (fun t ↦ ∫ x in Set.Ioc a₁ b₁, (Y t - x) * φ (x, t))
      (v * (∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) +
        ∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1)) t₀ := by
    let g₁ : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioc a₁ b₁, φ (x, t)
    let g₂ : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioc a₁ b₁, x * φ (x, t)
    have ha0 := hasDerivAt_integral_min_mul (X := fun _ ↦ a₁ - 1) hab (hasDerivAt_const t₀ _) hφ
    have ha1 := hasDerivAt_integral_min_mul (X := fun _ ↦ a₁ - 2) hab (hasDerivAt_const t₀ _) hφ
    simp only [zero_mul, zero_add] at ha0 ha1
    have hsub_min : ∀ t : ℝ, g₁ t = (∫ x in Set.Ioc a₁ b₁, min (a₁ - 1 - x) 0 * φ (x, t)) -
        ∫ x in Set.Ioc a₁ b₁, min (a₁ - 2 - x) 0 * φ (x, t) := fun t ↦ by
      have hi1 : IntegrableOn (fun x ↦ min (a₁ - 1 - x) 0 * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
        (((continuous_const.sub continuous_id).min continuous_const).mul
          (hφ.continuous.comp (continuous_id.prodMk
            continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun x ↦ min (a₁ - 2 - x) 0 * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
        (((continuous_const.sub continuous_id).min continuous_const).mul
          (hφ.continuous.comp (continuous_id.prodMk
            continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← MeasureTheory.integral_sub hi1 hi2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [min_eq_left (by linarith [hx.1] : a₁ - 1 - x ≤ 0),
        min_eq_left (by linarith [hx.1] : a₁ - 2 - x ≤ 0)]
      ring
    have hg1 : HasDerivAt g₁ (∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t₀) (0, 1)) t₀ := by
      have hderiv_g1 : (∫ x in Set.Ioc a₁ b₁, min (a₁ - 1 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) -
          (∫ x in Set.Ioc a₁ b₁, min (a₁ - 2 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) =
          ∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t₀) (0, 1) := by
        have hi1 : IntegrableOn (fun x ↦ min (a₁ - 1 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1))
            (Set.Ioc a₁ b₁) volume :=
          (((continuous_const.sub continuous_id).min continuous_const).mul
            (hgt_cont.comp (continuous_id.prodMk
              continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hi2 : IntegrableOn (fun x ↦ min (a₁ - 2 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1))
            (Set.Ioc a₁ b₁) volume :=
          (((continuous_const.sub continuous_id).min continuous_const).mul
            (hgt_cont.comp (continuous_id.prodMk
              continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [← MeasureTheory.integral_sub hi1 hi2]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [min_eq_left (by linarith [hx.1] : a₁ - 1 - x ≤ 0),
          min_eq_left (by linarith [hx.1] : a₁ - 2 - x ≤ 0)]
        ring
      exact ((ha0.sub ha1).congr_of_eventuallyEq (Eventually.of_forall hsub_min)).congr_deriv
        hderiv_g1
    have hg2 : HasDerivAt g₂ (∫ x in Set.Ioc a₁ b₁, x * fderiv ℝ φ (x, t₀) (0, 1)) t₀ := by
      have heq_sub : ∀ t : ℝ, g₂ t = (a₁ - 1) * g₁ t -
          ∫ x in Set.Ioc a₁ b₁, min (a₁ - 1 - x) 0 * φ (x, t) := fun t ↦ by
        have hi_g1 : IntegrableOn (fun x ↦ (a₁ - 1) * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
          (continuous_const.mul (hφ.continuous.comp (continuous_id.prodMk
            continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hi1 : IntegrableOn (fun x ↦ min (a₁ - 1 - x) 0 * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
          (((continuous_const.sub continuous_id).min continuous_const).mul
            (hφ.continuous.comp (continuous_id.prodMk
              continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        dsimp only [g₁, g₂]
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi_g1 hi1]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [min_eq_left (by linarith [hx.1] : a₁ - 1 - x ≤ 0)]; ring
      have hderiv_g2 : (a₁ - 1) * (∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t₀) (0, 1)) -
          (∫ x in Set.Ioc a₁ b₁, min (a₁ - 1 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) =
          ∫ x in Set.Ioc a₁ b₁, x * fderiv ℝ φ (x, t₀) (0, 1) := by
        have hi_g1 : IntegrableOn (fun x ↦ (a₁ - 1) * fderiv ℝ φ (x, t₀) (0, 1))
            (Set.Ioc a₁ b₁) volume :=
          (continuous_const.mul (hgt_cont.comp (continuous_id.prodMk
            continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hi1 : IntegrableOn (fun x ↦ min (a₁ - 1 - x) 0 * fderiv ℝ φ (x, t₀) (0, 1))
            (Set.Ioc a₁ b₁) volume :=
          (((continuous_const.sub continuous_id).min continuous_const).mul
            (hgt_cont.comp (continuous_id.prodMk
              continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi_g1 hi1]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [min_eq_left (by linarith [hx.1] : a₁ - 1 - x ≤ 0)]; ring
      exact ((HasDerivAt.sub (HasDerivAt.const_mul (a₁ - 1) hg1) ha0).congr_of_eventuallyEq
        (Eventually.of_forall heq_sub)).congr_deriv hderiv_g2
    have heq_main : ∀ t : ℝ, (∫ x in Set.Ioc a₁ b₁, (Y t - x) * φ (x, t)) =
        Y t * g₁ t - g₂ t := fun t ↦ by
      have hi_Y : IntegrableOn (fun x ↦ Y t * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
        (continuous_const.mul (hφ.continuous.comp (continuous_id.prodMk
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hi_x : IntegrableOn (fun x ↦ x * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
        (continuous_id.mul (hφ.continuous.comp (continuous_id.prodMk
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      dsimp only [g₁, g₂]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi_Y hi_x]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
    have hderiv_main :
        (v * g₁ t₀ + Y t₀ * ∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t₀) (0, 1)) -
          (∫ x in Set.Ioc a₁ b₁, x * fderiv ℝ φ (x, t₀) (0, 1)) =
        v * (∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) +
          ∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1) := by
      have hi_Y : IntegrableOn (fun x ↦ Y t₀ * fderiv ℝ φ (x, t₀) (0, 1))
          (Set.Ioc a₁ b₁) volume :=
        (continuous_const.mul (hgt_cont.comp (continuous_id.prodMk
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hi_x : IntegrableOn (fun x ↦ x * fderiv ℝ φ (x, t₀) (0, 1))
          (Set.Ioc a₁ b₁) volume :=
        (continuous_id.mul (hgt_cont.comp (continuous_id.prodMk
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hsub_eq : Y t₀ * (∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t₀) (0, 1)) -
          (∫ x in Set.Ioc a₁ b₁, x * fderiv ℝ φ (x, t₀) (0, 1)) =
          ∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hi_Y hi_x]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
      dsimp only [g₁]; linarith
    exact ((HasDerivAt.sub (HasDerivAt.mul hY hg1) hg2).congr_of_eventuallyEq
      (Eventually.of_forall heq_main)).congr_deriv hderiv_main
  have h2 := hasDerivAt_integral_min_mul hab hY hφ
  have hfun_eq : ∀ t : ℝ,
      (∫ x in Set.Ioc a₁ b₁, max (Y t - x) 0 * φ (x, t)) =
      (∫ x in Set.Ioc a₁ b₁, (Y t - x) * φ (x, t)) -
        ∫ x in Set.Ioc a₁ b₁, min (Y t - x) 0 * φ (x, t) := fun t ↦ by
    have hi1 : IntegrableOn (fun x ↦ (Y t - x) * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
      (((continuous_const.sub continuous_id).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
        ).mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun x ↦ min (Y t - x) 0 * φ (x, t)) (Set.Ioc a₁ b₁) volume :=
      ((((continuous_const.sub continuous_id).min continuous_const).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
        ).mono_set Set.Ioc_subset_Icc_self
    rw [← MeasureTheory.integral_sub hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hmm : max (Y t - x) 0 = (Y t - x) - min (Y t - x) 0 := by
      rcases le_total (Y t - x) 0 with h0 | h0 <;> simp [h0]
    rw [hmm]; ring
  have hi_a : IntegrableOn (fun x ↦ (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1))
      (Set.Ioc a₁ b₁) volume :=
    (((continuous_const.sub continuous_id).mul
      (hgt_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hi_b : IntegrableOn (fun x ↦ min (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1))
      (Set.Ioc a₁ b₁) volume :=
    ((((continuous_const.sub continuous_id).min continuous_const).mul
      (hgt_cont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hi_φ : IntegrableOn (fun x ↦ φ (x, t₀)) (Set.Ioc a₁ b₁) volume :=
    (hφ.continuous.comp (continuous_id.prodMk
      continuous_const)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi_if : IntegrableOn (fun x ↦ if Y t₀ < x then φ (x, t₀) else 0) (Set.Ioc a₁ b₁) volume := by
    refine (hi_φ.norm).mono' (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
      measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs <;> simp
  have hsplit_if : (∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) -
      ∫ x in Set.Ioc a₁ b₁, (if Y t₀ < x then φ (x, t₀) else 0) =
      ∫ x in Set.Ioc a₁ b₁, (if x < Y t₀ then φ (x, t₀) else 0) := by
    rw [← MeasureTheory.integral_sub hi_φ hi_if]
    refine MeasureTheory.integral_congr_ae ?_
    have hne : ∀ᵐ x ∂volume.restrict (Set.Ioc a₁ b₁), x ≠ Y t₀ :=
      ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp))
    filter_upwards [hne] with x hx
    rcases lt_trichotomy x (Y t₀) with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · exact absurd rfl hx
    · simp [hgt, not_lt.mpr hgt.le]
  have hsplit_dt : (∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1)) -
      ∫ x in Set.Ioc a₁ b₁, min (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1) =
      ∫ x in Set.Ioc a₁ b₁, max (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1) := by
    rw [← MeasureTheory.integral_sub hi_a hi_b]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hmm : max (Y t₀ - x) 0 = (Y t₀ - x) - min (Y t₀ - x) 0 := by
      rcases le_total (Y t₀ - x) 0 with h0 | h0 <;> simp [h0]
    rw [hmm]; ring
  have hderiv_eq :
      (v * (∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) +
          ∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1)) -
        (v * (∫ x in Set.Ioc a₁ b₁, if Y t₀ < x then φ (x, t₀) else 0) +
          ∫ x in Set.Ioc a₁ b₁, min (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) =
      v * (∫ x in Set.Ioc a₁ b₁, if x < Y t₀ then φ (x, t₀) else 0) +
        ∫ x in Set.Ioc a₁ b₁, max (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1) := by
    calc
      (v * (∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) +
          ∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1)) -
        (v * (∫ x in Set.Ioc a₁ b₁, if Y t₀ < x then φ (x, t₀) else 0) +
          ∫ x in Set.Ioc a₁ b₁, min (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1))
        = v * ((∫ x in Set.Ioc a₁ b₁, φ (x, t₀)) -
            ∫ x in Set.Ioc a₁ b₁, if Y t₀ < x then φ (x, t₀) else 0) +
          ((∫ x in Set.Ioc a₁ b₁, (Y t₀ - x) * fderiv ℝ φ (x, t₀) (0, 1)) -
            ∫ x in Set.Ioc a₁ b₁, min (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1)) := by ring
      _ = v * (∫ x in Set.Ioc a₁ b₁, if x < Y t₀ then φ (x, t₀) else 0) +
          ∫ x in Set.Ioc a₁ b₁, max (Y t₀ - x) 0 * fderiv ℝ φ (x, t₀) (0, 1) := by
          rw [hsplit_if, hsplit_dt]
  exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall hfun_eq)).congr_deriv hderiv_eq

end ParametricDifferentiation

end Papers.arxiv_2104_10537
