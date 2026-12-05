module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2110_13147.Defs

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linear Fractional Volterra Variation-of-Constants Formula and Kernel Positivity

Establishes strict positivity of $E_{\alpha, \beta}(z)$ on all of $\mathbb{R}$ for
$\alpha \in (0, 1]$ and $\beta \ge \alpha$ (in particular $E_{\alpha, \alpha}(c r^\alpha) > 0$
and $E_\alpha(c r^\alpha) > 0$ for all $c \in \mathbb{R}$, $r \ge 0$), and proves the
variation-of-constants representation and sign comparison bounds for nonhomogeneous linear
fractional Volterra equations
$$u(t) = u_0 + c (I_{0+}^\alpha u)(t) + (I_{0+}^\alpha g)(t) \qquad (t \in [0, T]),$$
used in Sections 2–4 of Diethelm and Tuan (`arXiv:2110.13147`).

## Main declarations

- `Papers.arxiv_2110_13147.mittagLeffler_pos_of_le_one`,
  `Papers.arxiv_2110_13147.mittagLefflerOne_pos_of_le_one`: strict positivity of
  `Real.mittagLeffler α β z` and `Real.mittagLefflerOne α z` for $0 < \alpha \le 1$,
  $\alpha \le \beta$, $z \in \mathbb{R}$.
- `Papers.arxiv_2110_13147.volterra_linear_unique_of_eq`: Gronwall uniqueness for linear
  fractional Volterra equations on $[0, T]$.
- `Papers.arxiv_2110_13147.volterra_linear_variation_of_constants`: exact variation-of-constants
  formula on $[0, T]$ in terms of $E_\alpha$ and $E_{\alpha, \alpha}$.
- `Papers.arxiv_2110_13147.volterra_linear_ge_homogeneous`,
  `Papers.arxiv_2110_13147.volterra_linear_le_homogeneous`: comparison inequalities when
  $g \ge 0$ or $g \le 0$ on $[0, T]$.

## Source correspondence

- `arXiv:2110.13147` (`Diethelm-Tuan-arxiv.tex`): variation-of-constants representation used in
  `\label{thm.convergence.rate}`, and `\label{thm:nonlin0}`
  (citing Cong--Tuan 2017, Lemma 3.1 and Diethelm 2010, Theorem 7.2).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2110_13147

open Filter MeasureTheory Set
open scoped Topology

/-! ### Global Positivity of Mittag-Leffler Kernels for `α ∈ (0, 1]` -/

/-- Strict positivity of `Real.mittagLeffler α β z` on all of $\mathbb{R}$ for
$0 < \alpha \le 1$ and $\alpha \le \beta$. -/
theorem mittagLeffler_pos_of_le_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hαβ : α ≤ β)
    (z : ℝ) :
    0 < Real.mittagLeffler α β z := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  rcases le_or_gt 0 z with hz0 | hz0
  · exact Real.mittagLeffler_pos hα0 hβ0 hz0
  · rw [show z = -(-z) by ring]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hαβ (neg_pos.mpr hz0).le

/-- Strict positivity of `Real.mittagLefflerOne α z` on all of $\mathbb{R}$ for
$0 < \alpha \le 1$. -/
theorem mittagLefflerOne_pos_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (z : ℝ) :
    0 < Real.mittagLefflerOne α z := by
  rw [Real.mittagLefflerOne_def]
  exact mittagLeffler_pos_of_le_one hα0 hα1 hα1 z

/-! ### Linear Volterra Kernel Continuity, Uniqueness, and Variation of Constants -/

private lemma integrableOn_linearKernel_sub_mul_Ioo {α T c : ℝ} (hα : 0 < α)
    (_hT : 0 ≤ T) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s : ℝ ↦
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s) (Ioo 0 t) := by
  have hcont_ml : Continuous (fun r : ℝ ↦ Real.mittagLeffler α α (c * r ^ α)) :=
    (Real.contDiff_mittagLeffler hα α).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le))
  obtain ⟨K_ml, hK_ml⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_ml.continuousOn (s := Icc 0 T))
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hdom : IntegrableOn (fun s : ℝ ↦ (max 0 K_ml * max 0 M_g) * (t - s) ^ (α - 1))
      (Ioo 0 t) :=
    (Real.integrableOn_sub_rpow_Ioo hα t).const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro s hs
    have hts : t - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
    have hc1 : ContinuousWithinAt (fun u : ℝ ↦ (t - u) ^ (α - 1)) (Ioo 0 t) s :=
      ((continuousAt_const.sub continuousAt_id).rpow_const (.inl hts)).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun u : ℝ ↦ Real.mittagLeffler α α (c * (t - u) ^ α))
        (Ioo 0 t) s :=
      (hcont_ml.comp (continuous_const.sub continuous_id)).continuousAt.continuousWithinAt
    have hc3 : ContinuousWithinAt g (Ioo 0 t) s :=
      (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))) s hs
    exact (hc1.mul hc2).mul hc3
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts_nn : 0 ≤ t - s := (sub_pos.mpr hs.2).le
    have hts_le : t - s ≤ T := by linarith [hs.1, ht.2]
    have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hml_bd : |Real.mittagLeffler α α (c * (t - s) ^ α)| ≤ max 0 K_ml :=
      (Real.norm_eq_abs _ ▸ hK_ml (t - s) ⟨hts_nn, hts_le⟩).trans (le_max_right 0 K_ml)
    have hg_bd : |g s| ≤ max 0 M_g :=
      (Real.norm_eq_abs _ ▸ hM_g s hs_Icc).trans (le_max_right 0 M_g)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)]
    calc (t - s) ^ (α - 1) * |Real.mittagLeffler α α (c * (t - s) ^ α)| * |g s|
        ≤ (t - s) ^ (α - 1) * max 0 K_ml * max 0 M_g := by
          gcongr
      _ = max 0 K_ml * max 0 M_g * (t - s) ^ (α - 1) := by ring

private lemma continuousOn_volterraLinearCandidate {α T c u₀ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦
      u₀ * Real.mittagLefflerOne α (c * t ^ α) +
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s)
      (Icc 0 T) := by
  have hterm1 : Continuous (fun t : ℝ ↦ u₀ * Real.mittagLefflerOne α (c * t ^ α)) :=
    continuous_const.mul ((Real.contDiff_mittagLefflerOne hα).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le)))
  refine hterm1.continuousOn.add ?_
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [continuousOn_singleton]
  · have hcont_ml : Continuous (fun r : ℝ ↦ Real.mittagLeffler α α (c * r ^ α)) :=
      (Real.contDiff_mittagLeffler hα α).continuous.comp
        (continuous_const.mul (Real.continuous_rpow_const hα.le))
    obtain ⟨K_ml, hK_ml⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont_ml.continuousOn (s := Icc 0 T))
    obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let gext : ℝ → ℝ := fun s ↦ g (max 0 (min T s))
    have hgext_cont : Continuous gext :=
      hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
        ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hgext_eq : EqOn gext g (Icc 0 T) := fun s hs ↦ by
      dsimp only [gext]
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hgext_bd : ∀ s : ℝ, |gext s| ≤ max 0 M_g := fun s ↦
      (Real.norm_eq_abs _ ▸ hM_g _ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩).trans
        (le_max_right 0 M_g)
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let F : ℝ → ℝ → ℝ := fun t u ↦
      (Ioo 0 t).indicator
        (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (c * u ^ α) * gext (t - u)) u
    have hdom : Integrable (fun u : ℝ ↦ (max 0 K_ml * max 0 M_g) * u ^ (α - 1)) μ := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp h0).const_mul _
    have hcont : Continuous (fun t ↦ ∫ u, F t u ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator
          ((((measurable_id.pow_const (α - 1)).mul
            (hcont_ml.measurable)).aestronglyMeasurable).mul
              (hgext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          measurableSet_Ioo
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hut : u ∈ Ioo 0 t
        · simp only [F, indicator_of_mem hut, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
          have hu_nn : 0 ≤ u ^ (α - 1) := (Real.rpow_pos_of_pos hu.1 (α - 1)).le
          have hml_bd : |Real.mittagLeffler α α (c * u ^ α)| ≤ max 0 K_ml :=
            (Real.norm_eq_abs _ ▸ hK_ml u (Ioo_subset_Icc_self hu)).trans (le_max_right 0 K_ml)
          calc u ^ (α - 1) * |Real.mittagLeffler α α (c * u ^ α)| * |gext (t - u)|
              ≤ u ^ (α - 1) * max 0 K_ml * max 0 M_g := by
                gcongr
                exact hgext_bd (t - u)
            _ = max 0 K_ml * max 0 M_g * u ^ (α - 1) := by ring
        · simp only [F, indicator_of_notMem hut, norm_zero]
          exact mul_nonneg (mul_nonneg (le_max_left 0 K_ml) (le_max_left 0 M_g))
            (Real.rpow_nonneg hu.1.le _)
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · have hc_at : ContinuousAt
              (fun t ↦ u ^ (α - 1) * Real.mittagLeffler α α (c * u ^ α) * gext (t - u)) t₀ :=
            continuousAt_const.mul (hgext_cont.continuousAt.comp
              (continuousAt_id.sub continuousAt_const))
          refine hc_at.congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          dsimp only [F]
          rw [indicator_of_mem (s := Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioo 0 t) fun h ↦ by linarith [h.2, mem_Iio.mp ht]]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (c * u ^ α) * gext (t - u)) t
        (a := 0) (b := t)
      simp only [sub_self, sub_zero] at hcomp
      have h1 : (∫ s in Ioo 0 t, (t - s) ^ (α - 1) *
            Real.mittagLeffler α α (c * (t - s) ^ α) * g s) =
          ∫ s in Ioo 0 t, (t - s) ^ (α - 1) *
            Real.mittagLeffler α α (c * (t - s) ^ α) * gext (t - (t - s)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [sub_sub_cancel, hgext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      rw [h1]; symm
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le, ← intervalIntegral.integral_of_le ht_pos.le,
        ← hcomp]

/-- Uniqueness for linear fractional Volterra equations on $[0, T]$ via the fractional Gronwall
inequality. -/
theorem volterra_linear_unique_of_eq {α T c u₀ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {u v g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (h1 : ∀ t ∈ Icc 0 T, u t = u₀ + c * riemannLiouvilleIntegral α 0 u t +
      riemannLiouvilleIntegral α 0 g t)
    (h2 : ∀ t ∈ Icc 0 T, v t = u₀ + c * riemannLiouvilleIntegral α 0 v t +
      riemannLiouvilleIntegral α 0 g t) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hu0 := h1 0 ⟨le_rfl, hT⟩
    have hv0 := h2 0 ⟨le_rfl, hT⟩
    simp only [riemannLiouvilleIntegral_same] at hu0 hv0
    linarith
  · let w : ℝ → ℝ := fun s ↦ |u s - v s|
    have hw_cont : ContinuousOn w (Icc 0 T) := (hu.sub hv).abs
    have hw_nn : ∀ s ∈ Ioc 0 T, 0 ≤ w s := fun _ _ ↦ abs_nonneg _
    have hw_int : IntervalIntegrable w volume 0 T := hw_cont.intervalIntegrable_of_Icc hT
    have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hstep : ∀ r ∈ Ioc 0 T,
        w r ≤ 0 * r ^ ((1 : ℝ) - 1) +
          (|c| / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
      intro r hr
      have hr_Icc : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
      have hur := h1 r hr_Icc
      have hvr := h2 r hr_Icc
      have hsub_rl : riemannLiouvilleIntegral α 0 u r - riemannLiouvilleIntegral α 0 v r =
          riemannLiouvilleIntegral α 0 (fun s ↦ u s - v s) r :=
        (riemannLiouvilleIntegral_sub
          ((hu.mono (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hα)
          ((hv.mono (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hα)).symm
      have hdiff_eq : u r - v r = c * riemannLiouvilleIntegral α 0 (fun s ↦ u s - v s) r := by
        rw [← hsub_rl]; linarith
      have hint_w : IntegrableOn (fun s ↦ (r - s) ^ (α - 1) * w s) (Ioo 0 r) := by
        have hint := ((hw_cont.mono (Icc_subset_Icc_right hr.2)).riemannLiouvilleIntegrable hα)
        rw [riemannLiouvilleIntegrable_iff] at hint
        have hpull : (fun s ↦ (r - s) ^ (α - 1) * w s) =
            fun s ↦ Real.Gamma α * (((r - s) ^ (α - 1) / Real.Gamma α) • w s) := by
          ext s; rw [smul_eq_mul]; field_simp [hG_pos.ne']
        rw [hpull]
        exact hint.const_mul (Real.Gamma α)
      have hbd_rl : |riemannLiouvilleIntegral α 0 (fun s ↦ u s - v s) r| ≤
          (1 / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
        rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG_pos]
        dsimp only [w]
        ring
      have h0 : w r ≤ |c| * ((1 / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s) := by
        dsimp only [w]
        rw [hdiff_eq, abs_mul]
        exact mul_le_mul_of_nonneg_left hbd_rl (abs_nonneg c)
      simpa [mul_assoc, div_eq_mul_inv] using h0
    have hgron := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hα one_pos le_rfl
      hw_nn hw_int (fun _ _ ↦ div_nonneg (abs_nonneg c) hG_pos.le)
      (fun _ _ _ _ _ ↦ le_rfl) hstep ⟨ht_pos, ht.2⟩ (w := |c| / Real.Gamma α) le_rfl
    have hw_le0 : w t ≤ 0 := by simpa using hgron
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hw_le0)

private lemma riemannLiouvilleIntegral_mlKernel_conv {α T c : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht_pos : 0 < t) (htT : t ≤ T) :
    c * riemannLiouvilleIntegral α 0 (fun s ↦
        ∫ r in Ioo 0 s, (s - r) ^ (α - 1) * Real.mittagLeffler α α (c * (s - r) ^ α) * g r) t +
      riemannLiouvilleIntegral α 0 g t =
      ∫ r in Ioo 0 t, (t - r) ^ (α - 1) * Real.mittagLeffler α α (c * (t - r) ^ α) * g r := by
  let Kml : ℝ → ℝ := fun r ↦ r ^ (α - 1) * Real.mittagLeffler α α (c * r ^ α)
  have hcont_ml : Continuous (fun r : ℝ ↦ Real.mittagLeffler α α (c * r ^ α)) :=
    (Real.contDiff_mittagLeffler hα α).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le))
  obtain ⟨K_bd, hK_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_ml.continuousOn (s := Icc 0 T))
  obtain ⟨M_bd, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let K_pos : ℝ := max 0 K_bd
  let M_pos : ℝ := max 0 M_bd
  let gext : ℝ → ℝ := fun s ↦ g (max 0 (min T s))
  have hgext_cont : Continuous gext :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hgext_eq : EqOn gext g (Icc 0 T) := fun s hs ↦ by
    dsimp only [gext]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let H : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((t - p.1) ^ (α - 1) / Real.Gamma α) * (Kml (p.1 - p.2) * gext p.2)
  have hH_meas : AEStronglyMeasurable H (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      ((measurable_const.sub measurable_fst).pow_const _).div_const _
    have hm2 : Measurable fun p : ℝ × ℝ ↦ Kml (p.1 - p.2) :=
      ((measurable_fst.sub measurable_snd).pow_const _).mul
        (hcont_ml.measurable.comp (measurable_fst.sub measurable_snd))
    exact (hm1.mul (hm2.mul (hgext_cont.measurable.comp measurable_snd))).aestronglyMeasurable
  have hH_slice_s : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 t, H (s, r) = (Ioo 0 s).indicator
      (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (Kml (s - r) * g r)) r := by
    intro s hs r hr
    by_cases hrs : r < s
    · have hmem : r ∈ Ioo 0 s := ⟨hr.1, hrs⟩
      simp [H, S, hrs, indicator_of_mem hmem, hgext_eq ⟨hr.1.le, hr.2.le.trans htT⟩]
    · simp [H, S, hrs]
  have hH_int : IntegrableOn H (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hint_in : Integrable
          ((Ioo 0 s).indicator fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (Kml (s - r) * g r))
          μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (integrableOn_linearKernel_sub_mul_Ioo hα hT hg
          ⟨hs.1.le, hs.2.le.trans htT⟩).const_mul _
      exact hint_in.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact (hH_slice_s s hs r hr).symm)
    · have hdom_s : Integrable
          (fun s : ℝ ↦ (K_pos * M_pos * t ^ α / (Real.Gamma α * α)) * (t - s) ^ (α - 1)) μ :=
        (Real.integrableOn_sub_rpow_Ioo hα t).const_mul _
      refine hdom_s.mono' hH_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hnn : 0 ≤ ∫ r, ‖H (s, r)‖ ∂μ := integral_nonneg fun r ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq_norm : ∫ r, ‖H (s, r)‖ ∂μ =
          ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Ioo 0 s, |Kml (s - r) * g r| := by
        calc ∫ r, ‖H (s, r)‖ ∂μ
            = ∫ r, (Ioo 0 s).indicator
                (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * |Kml (s - r) * g r|) r ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              rw [hH_slice_s s hs r hr, norm_indicator_eq_indicator_norm]
              by_cases hrs : r ∈ Ioo 0 s
              · simp [indicator_of_mem hrs, Real.norm_eq_abs, abs_mul,
                  abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGα]
              · simp [indicator_of_notMem hrs]
          _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
                integral_const_mul]
      rw [heq_norm]
      have hinner : ∫ r in Ioo 0 s, |Kml (s - r) * g r| ≤ K_pos * M_pos * (t ^ α / α) := by
        have hint1 : IntegrableOn (fun r ↦ |Kml (s - r) * g r|) (Ioo 0 s) :=
          (integrableOn_linearKernel_sub_mul_Ioo hα hT hg ⟨hs.1.le, hs.2.le.trans htT⟩).norm
        have hdom_r : IntegrableOn (fun r ↦ (K_pos * M_pos) * (s - r) ^ (α - 1)) (Ioo 0 s) :=
          (Real.integrableOn_sub_rpow_Ioo hα s).const_mul _
        have h1 : ∫ r in Ioo 0 s, |Kml (s - r) * g r| ≤
            ∫ r in Ioo 0 s, (K_pos * M_pos) * (s - r) ^ (α - 1) := by
          refine setIntegral_mono_on hint1 hdom_r measurableSet_Ioo fun r hr ↦ ?_
          dsimp only [Kml]
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _)]
          have hml_le : |Real.mittagLeffler α α (c * (s - r) ^ α)| ≤ K_pos :=
            (Real.norm_eq_abs _ ▸
              hK_bd (s - r) ⟨(sub_pos.mpr hr.2).le, by linarith [hr.1, hs.2]⟩).trans
              (le_max_right 0 K_bd)
          have hg_le : |g r| ≤ M_pos :=
            (Real.norm_eq_abs _ ▸ hM_bd r ⟨hr.1.le, hr.2.le.trans (hs.2.le.trans htT)⟩).trans
              (le_max_right 0 M_bd)
          have hpos1 : 0 ≤ (s - r) ^ (α - 1) :=
            (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) (α - 1)).le
          calc (s - r) ^ (α - 1) * |Real.mittagLeffler α α (c * (s - r) ^ α)| * |g r|
              ≤ (s - r) ^ (α - 1) * K_pos * M_pos :=
                mul_le_mul (mul_le_mul_of_nonneg_left hml_le hpos1) hg_le (abs_nonneg _)
                  (mul_nonneg hpos1 (le_max_left 0 K_bd))
            _ = (K_pos * M_pos) * (s - r) ^ (α - 1) := by ring
        have h2 : ∫ r in Ioo 0 s, (K_pos * M_pos) * (s - r) ^ (α - 1) =
            K_pos * M_pos * (s ^ α / α) := by
          rw [integral_const_mul, Real.integral_sub_rpow_Ioo hα hs.1.le]
        have hs_pow : s ^ α / α ≤ t ^ α / α :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hs.1.le hs.2.le hα.le) hα.le
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hs_pow
          (mul_nonneg (le_max_left _ _) (le_max_left _ _))))
      have hts_nn : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGα.le
      calc ((t - s) ^ (α - 1) / Real.Gamma α) * ∫ r in Ioo 0 s, |Kml (s - r) * g r|
          ≤ ((t - s) ^ (α - 1) / Real.Gamma α) * (K_pos * M_pos * (t ^ α / α)) :=
            mul_le_mul_of_nonneg_left hinner hts_nn
        _ = K_pos * M_pos * t ^ α / (Real.Gamma α * α) * (t - s) ^ (α - 1) := by ring
  have hlhs : riemannLiouvilleIntegral α 0 (fun s ↦
        ∫ r in Ioo 0 s, Kml (s - r) * g r) t =
      ∫ s in Ioo 0 t, ∫ r in Ioo 0 t, H (s, r) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
    have hslice : ∫ r in Ioo 0 t, H (s, r) = ∫ r in Ioo 0 t, (Ioo 0 s).indicator
        (fun r ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * (Kml (s - r) * g r)) r :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hH_slice_s s hs r hr
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_const_mul, smul_eq_mul]
  have hrhs_swap : (∫ r in Ioo 0 t, ∫ s in Ioo 0 t, H (s, r)) =
      ∫ r in Ioo 0 t,
        (t - r) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α) * g r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hsub : Ioo r t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hr.1.le
    have hslice : ∫ s in Ioo 0 t, H (s, r) = ∫ s in Ioo 0 t, (Ioo r t).indicator
        (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * Kml (s - r) * g r) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hrs : r < s
      · have hmem : s ∈ Ioo r t := ⟨hrs, hs.2⟩
        simp [H, S, hrs, indicator_of_mem hmem, hgext_eq ⟨hr.1.le, hr.2.le.trans htT⟩, mul_assoc]
      · simp [H, S, hrs]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const]
    congr 1
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have hshift : ∫ s in Ioo r t, ((t - s) ^ (α - 1) / Real.Gamma α) * Kml (s - r) =
        riemannLiouvilleIntegral α 0 Kml (t - r) := by
      rw [riemannLiouvilleIntegral_def]
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun u ↦ ((t - r - u) ^ (α - 1) / Real.Gamma α) * Kml u) r (a := r) (b := t)
      simp only [sub_self] at h1
      have hsub_eq : (fun x : ℝ ↦ (t - x) ^ (α - 1) / Real.Gamma α * Kml (x - r)) =
          fun x : ℝ ↦ (t - r - (x - r)) ^ (α - 1) / Real.Gamma α * Kml (x - r) := by
        ext x; rw [sub_sub_sub_cancel_right]
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.2.le, ← intervalIntegral.integral_of_le htr.le]
      simp_rw [smul_eq_mul]
      rw [hsub_eq, h1]
    rw [hshift]
    dsimp only [Kml]
    rw [riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα hα hα c htr,
      show α + α = 2 * α by ring]
  have hfubini : riemannLiouvilleIntegral α 0 (fun s ↦
        ∫ r in Ioo 0 s, Kml (s - r) * g r) t =
      ∫ r in Ioo 0 t,
        (t - r) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α) * g r := by
    rw [hlhs, ← setIntegral_prod H hH_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ H p.swap) hH_int.swap]
    exact hrhs_swap
  have hml_shift : ∀ r ∈ Ioo 0 t,
      c * ((t - r) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α) * g r) +
        ((t - r) ^ (α - 1) / Real.Gamma α) * g r =
      Kml (t - r) * g r := fun r hr ↦ by
    have htr : 0 < t - r := sub_pos.mpr hr.2
    have hpow : (t - r) ^ (2 * α - 1) = (t - r) ^ (α - 1) * (t - r) ^ α := by
      rw [← Real.rpow_add htr]; congr 1; ring
    have hrec := Real.mul_mittagLeffler_add_left hα α (c * (t - r) ^ α)
    rw [show α + α = 2 * α by ring] at hrec
    dsimp only [Kml]
    calc c * ((t - r) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α) * g r) +
          ((t - r) ^ (α - 1) / Real.Gamma α) * g r
        = (t - r) ^ (α - 1) *
            ((c * (t - r) ^ α) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α)) * g r +
            ((t - r) ^ (α - 1) / Real.Gamma α) * g r := by
          rw [hpow]; ring
      _ = (t - r) ^ (α - 1) * (Real.mittagLeffler α α (c * (t - r) ^ α) - (Real.Gamma α)⁻¹) *
            g r + ((t - r) ^ (α - 1) / Real.Gamma α) * g r := by
          rw [hrec]
      _ = (t - r) ^ (α - 1) * Real.mittagLeffler α α (c * (t - r) ^ α) * g r := by
          ring
  have hint_shift : IntegrableOn (fun r : ℝ ↦
      c * ((t - r) ^ (2 * α - 1) * Real.mittagLeffler α (2 * α) (c * (t - r) ^ α) * g r))
      (Ioo 0 t) := by
    have hsub : IntegrableOn (fun r ↦ Kml (t - r) * g r - ((t - r) ^ (α - 1) / Real.Gamma α) * g r)
        (Ioo 0 t) := by
      have hi1 := integrableOn_linearKernel_sub_mul_Ioo (c := c) hα hT hg ⟨ht_pos.le, htT⟩
      have hi2 : IntegrableOn (fun r ↦ ((t - r) ^ (α - 1) / Real.Gamma α) * g r) (Ioo 0 t) := by
        simpa [smul_eq_mul] using
          ((hg.mono (Icc_subset_Icc_right htT)).riemannLiouvilleIntegrable hα)
      exact hi1.sub hi2
    refine hsub.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    linarith [hml_shift r hr]
  have hint_g : IntegrableOn (fun r : ℝ ↦ ((t - r) ^ (α - 1) / Real.Gamma α) * g r) (Ioo 0 t) := by
    simpa [smul_eq_mul] using ((hg.mono (Icc_subset_Icc_right htT)).riemannLiouvilleIntegrable hα)
  rw [hfubini, ← integral_const_mul, riemannLiouvilleIntegral_def]
  simp_rw [smul_eq_mul]
  rw [← integral_add hint_shift hint_g]
  exact setIntegral_congr_fun measurableSet_Ioo hml_shift

/-- **Variation-of-constants formula** for nonhomogeneous linear fractional Volterra equations on
$[0, T]$: if $u, g \in C([0, T])$ satisfy
$$u(t) = u_0 + c (I_{0+}^\alpha u)(t) + (I_{0+}^\alpha g)(t) \qquad (t \in [0, T]),$$
then for all $t \in [0, T]$,
$$u(t) = u_0 E_\alpha(c t^\alpha) + \int_0^t (t - s)^{\alpha - 1}
  E_{\alpha, \alpha}(c (t - s)^\alpha) g(s)\,\mathrm{d}s.$$ -/
theorem volterra_linear_variation_of_constants {α T c u₀ : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, u t = u₀ + c * riemannLiouvilleIntegral α 0 u t +
      riemannLiouvilleIntegral α 0 g t) :
    ∀ t ∈ Icc 0 T, u t = u₀ * Real.mittagLefflerOne α (c * t ^ α) +
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s := by
  let v : ℝ → ℝ := fun t ↦ u₀ * Real.mittagLefflerOne α (c * t ^ α) +
    ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    continuousOn_volterraLinearCandidate hα hT hg
  have hv_eq : ∀ t ∈ Icc 0 T,
      v t = u₀ + c * riemannLiouvilleIntegral α 0 v t + riemannLiouvilleIntegral α 0 g t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [v, Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero, riemannLiouvilleIntegral_same]
    · have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hterm1_cont : ContinuousOn (fun s ↦ u₀ * Real.mittagLefflerOne α (c * s ^ α))
          (Icc 0 t) :=
        (continuous_const.mul ((Real.contDiff_mittagLefflerOne hα).continuous.comp
          (continuous_const.mul (Real.continuous_rpow_const hα.le)))).continuousOn
      have hterm2_c : ContinuousOn (fun s ↦ ∫ r in Ioo 0 s,
          (s - r) ^ (α - 1) * Real.mittagLeffler α α (c * (s - r) ^ α) * g r) (Icc 0 t) := by
        have hcand := continuousOn_volterraLinearCandidate (c := c) (u₀ := 0)
          hα ht.1 (hg.mono hsub)
        simpa using hcand
      have hrl_add : riemannLiouvilleIntegral α 0 v t =
          riemannLiouvilleIntegral α 0 (fun s ↦ u₀ * Real.mittagLefflerOne α (c * s ^ α)) t +
          riemannLiouvilleIntegral α 0 (fun s ↦ ∫ r in Ioo 0 s,
            (s - r) ^ (α - 1) * Real.mittagLeffler α α (c * (s - r) ^ α) * g r) t :=
        riemannLiouvilleIntegral_add (hterm1_cont.riemannLiouvilleIntegrable hα)
          (hterm2_c.riemannLiouvilleIntegrable hα)
      have hrl_hom : u₀ + c * riemannLiouvilleIntegral α 0
          (fun s ↦ u₀ * Real.mittagLefflerOne α (c * s ^ α)) t =
          u₀ * Real.mittagLefflerOne α (c * t ^ α) := by
        have hpull : riemannLiouvilleIntegral α 0
            (fun s ↦ u₀ * Real.mittagLefflerOne α (c * s ^ α)) t =
            u₀ * riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (c * s ^ α)) t :=
          riemannLiouvilleIntegral_const_smul α 0 u₀ _ t
        have hcongr : riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (c * s ^ α)) t =
            riemannLiouvilleIntegral α 0
              (fun s ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (c * s ^ α)) t :=
          riemannLiouvilleIntegral_congr fun s _ ↦ by
            simp [Real.mittagLefflerOne_def, sub_self, Real.rpow_zero]
        have heval := riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα hα one_pos c ht_pos
        rw [hcongr, heval] at hpull
        rw [Real.mittagLefflerOne_def]
        have hrec := Real.mul_mittagLeffler_add_left hα 1 (c * t ^ α)
        simp only [Real.Gamma_one, inv_one] at hrec
        rw [hpull]
        calc u₀ + c * (u₀ * (t ^ (α + 1 - 1) * Real.mittagLeffler α (α + 1) (c * t ^ α)))
            = u₀ * (1 + (c * t ^ α) * Real.mittagLeffler α (α + 1) (c * t ^ α)) := by
              rw [show α + 1 - 1 = α by ring]; ring
          _ = u₀ * Real.mittagLeffler α 1 (c * t ^ α) := by rw [hrec]; ring
      have hrl_inhom := riemannLiouvilleIntegral_mlKernel_conv (c := c) hα hT hg ht_pos ht.2
      rw [hrl_add]
      dsimp only [v]
      linear_combination -hrl_hom - hrl_inhom
  exact fun t ht ↦ volterra_linear_unique_of_eq hα hT hu hv_cont heq hv_eq ht

/-- Lower comparison bound from the linear variation-of-constants formula: if $g \ge 0$ on
$[0, T]$, then $u(t) \ge u_0 E_\alpha(c t^\alpha)$ for all $t \in [0, T]$. -/
theorem volterra_linear_ge_homogeneous {α T c u₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, u t = u₀ + c * riemannLiouvilleIntegral α 0 u t +
      riemannLiouvilleIntegral α 0 g t)
    (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s) :
    ∀ t ∈ Icc 0 T, u₀ * Real.mittagLefflerOne α (c * t ^ α) ≤ u t := by
  intro t ht
  rw [volterra_linear_variation_of_constants hα0 hT hu hg heq t ht]
  have hint_nn : 0 ≤ ∫ s in Ioo 0 t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
    have hker := mittagLeffler_pos_of_le_one hα0 hα1 le_rfl (c * (t - s) ^ α)
    have hrpow : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg hts _
    exact mul_nonneg (mul_nonneg hrpow hker.le) (hg_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  linarith

/-- Upper comparison bound from the linear variation-of-constants formula: if $g \le 0$ on
$[0, T]$, then $u(t) \le u_0 E_\alpha(c t^\alpha)$ for all $t \in [0, T]$. -/
theorem volterra_linear_le_homogeneous {α T c u₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, u t = u₀ + c * riemannLiouvilleIntegral α 0 u t +
      riemannLiouvilleIntegral α 0 g t)
    (hg_np : ∀ s ∈ Icc 0 T, g s ≤ 0) :
    ∀ t ∈ Icc 0 T, u t ≤ u₀ * Real.mittagLefflerOne α (c * t ^ α) := by
  intro t ht
  rw [volterra_linear_variation_of_constants hα0 hT hu hg heq t ht]
  have hint_np : ∫ s in Ioo 0 t,
      (t - s) ^ (α - 1) * Real.mittagLeffler α α (c * (t - s) ^ α) * g s ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
    have hker := mittagLeffler_pos_of_le_one hα0 hα1 le_rfl (c * (t - s) ^ α)
    have hrpow : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg hts _
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrpow hker.le)
      (hg_np s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  linarith

end Papers.arxiv_2110_13147
