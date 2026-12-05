module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.AndoNecessity
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Distortion Functions and Schmeidler Core Scenario Sets

This module formalizes convex distortion functions and core scenario sets from Section 4
(`lines 311–316`) of Freddy Delbaen's *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

1. **Convex distortion functions (`IsConvexDistortion`, `distortionDeriv`)**: Convex functions
   $f : [0, 1] \to [0, 1]$ with $f(0) = 0$, $f(1) = 1$, and left-continuity at $1$, together with
   their monotone right-derivative $f' = \text{distortionDeriv } f$ satisfying
   $\int_0^u f'(t)\,dt = f(u)$, $\int_u^1 f'(t)\,dt = 1 - f(u)$, and the Hardy–Littlewood
   upper-tail inequality $\int_B f'(t)\,dt \le 1 - f(u)$ whenever $m(B) \le 1 - u$.
2. **Core scenario set (`choquetScenarioSet`)**: The Schmeidler core
   $\mathcal{S}_f = \{h \in L^1(P) \mid \mathbb{E}[h] = 1,\, \forall A \in \mathcal{F},\,
   \mathbb{E}[h\mathbf{1}_A] \ge f(P(A))\}$, shown to automatically force $h \ge 0$ a.e., form a
   convex $L^1(P)$-closed rearrangement-invariant scenario set
   (`choquetScenarioSet_isRearrangementClosed`), and satisfy the call-option upper bound
   $\mathbb{E}[(h - c)_+] \le \int_0^1 (f'(t) - c)_+\,dt$
   (`integral_max_sub_le_of_mem_choquetScenarioSet`).

## Main declarations

* `Papers.arxiv_2109_10612.IsConvexDistortion`
* `Papers.arxiv_2109_10612.distortionDeriv`
* `Papers.arxiv_2109_10612.choquetScenarioSet`
* `Papers.arxiv_2109_10612.mem_choquetScenarioSet_iff_without_nonneg`
* `Papers.arxiv_2109_10612.choquetScenarioSet_isRearrangementClosed`
* `Papers.arxiv_2109_10612.choquetScenarioSet_isLawInvariant`
* `Papers.arxiv_2109_10612.integral_max_sub_le_of_mem_choquetScenarioSet`

## Source correspondence

* `main.tex`, Section 4 (`lines 311–316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section ConvexDistortion

/-- **Delbaen Section 4 (`line 316`)**: A convex distortion function $f : [0, 1] \to [0, 1]$ with
$f(0) = 0$, $f(1) = 1$, and left-continuity at $1$. -/
def IsConvexDistortion (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ f 0 = 0 ∧ f 1 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) ∧ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1

theorem isConvexDistortion_iff {f : ℝ → ℝ} :
    IsConvexDistortion f ↔
      ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ f 0 = 0 ∧ f 1 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) ∧ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 :=
  Iff.rfl

/-- Right-derivative $f'(t) = \lim_{s \to t^+} \frac{f(s) - f(t)}{s - t}$ on $[0, 1)$
(totalized to `0` outside `[0, 1)`). -/
def distortionDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ico (0 : ℝ) 1 then derivWithin f (Ioi t) t else 0

theorem distortionDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    distortionDeriv f t = if t ∈ Ico (0 : ℝ) 1 then derivWithin f (Ioi t) t else 0 := by
  rw [distortionDeriv]

namespace IsConvexDistortion

variable {f : ℝ → ℝ} (hf : IsConvexDistortion f)

include hf

theorem convexOn : ConvexOn ℝ (Icc (0 : ℝ) 1) f := hf.1
theorem map_zero : f 0 = 0 := hf.2.1
theorem map_one : f 1 = 1 := hf.2.2.1
theorem nonneg_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ f t := hf.2.2.2.1 t ht
theorem continuousWithinAt_one : ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := hf.2.2.2.2

/-- Convexity with `f 0 = 0` and `f 1 = 1` implies `f t ≤ t` (and hence `f t ≤ 1`) on `[0, 1]`. -/
theorem le_self_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ t := by
  have hc := hf.convexOn.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa [smul_eq_mul, hf.map_zero, hf.map_one] using hc

theorem le_one_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ 1 :=
  (hf.le_self_on_Icc ht).trans ht.2

/-- A convex distortion function is nondecreasing on `[0, 1]`. -/
theorem monotoneOn : MonotoneOn f (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hf.map_zero]; exact hf.nonneg_on_Icc hy
  · have hsec := hf.convexOn.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one) hy hx_pos hlt
    rw [hf.map_zero, sub_zero, sub_zero] at hsec
    have h0 : 0 ≤ f x / x := div_nonneg (hf.nonneg_on_Icc hx) hx_pos.le
    have h1 : 0 ≤ (f y - f x) / (y - x) := h0.trans hsec
    have hyx : 0 < y - x := sub_pos.mpr hlt
    rcases div_nonneg_iff.mp h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- A convex distortion function is continuous on the closed interval `[0, 1]`. -/
theorem continuousOn : ContinuousOn f (Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
    rw [Real.dist_eq, hf.map_zero, sub_zero, abs_of_nonneg (hf.nonneg_on_Icc ht)]
    exact (hf.le_self_on_Icc ht).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact hf.continuousWithinAt_one
    · have hcont_ioo : ContinuousOn f (Ioo (0 : ℝ) 1) := by
        simpa [interior_Icc] using ConvexOn.continuousOn_interior hf.convexOn
      exact (hcont_ioo.continuousAt (Ioo_mem_nhds hx0 hx1)).continuousWithinAt

/-- At every interior point `t ∈ (0, 1)`, `distortionDeriv f t` is the right derivative of `f`. -/
theorem hasDerivWithinAt_distortionDeriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt f (distortionDeriv f t) (Ioi t) t := by
  have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have ht_int : t ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ht
  rw [distortionDeriv_def]
  split_ifs
  exact (hf.convexOn.differentiableWithinAt_Ioi_of_mem_interior ht_int).hasDerivWithinAt

/-- Nonnegativity of `distortionDeriv f` everywhere on `ℝ`. -/
theorem distortionDeriv_nonneg (t : ℝ) : 0 ≤ distortionDeriv f t := by
  rw [distortionDeriv_def]
  split_ifs with ht
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · by_cases hdiff : DifferentiableWithinAt ℝ f (Ioi (0 : ℝ)) 0
      · have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          hdiff.hasDerivWithinAt
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        rw [slope_def_field, hf.map_zero, sub_zero, sub_zero]
        exact div_nonneg (hf.nonneg_on_Icc ⟨hs.1.le, hs.2.le⟩) hs.1.le
      · rw [derivWithin_zero_of_not_differentiableWithinAt hdiff]
    · have ht_int : t ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨ht0, ht.2⟩
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      have hle1 := hf.convexOn.slope_le_leftDeriv_of_mem_interior h0_mem ht_int ht0
      have hle2 := hf.convexOn.leftDeriv_le_rightDeriv_of_mem_interior ht_int
      have h0 : 0 ≤ slope f 0 t := by
        rw [slope_def_field, hf.map_zero, sub_zero, sub_zero]
        exact div_nonneg (hf.nonneg_on_Icc ⟨ht0.le, ht.2.le⟩) ht0.le
      exact h0.trans (hle1.trans hle2)
  · exact le_rfl

/-- The right-derivative `distortionDeriv f` is monotone nondecreasing on `(0, 1)`. -/
theorem monotoneOn_distortionDeriv : MonotoneOn (distortionDeriv f) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hx
  have hy_int : y ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hy
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hy_ico : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  rw [distortionDeriv_def, distortionDeriv_def]
  split_ifs
  have h1 := hf.convexOn.rightDeriv_le_slope_of_mem_interior hx_int
    ⟨hy.1.le, hy.2.le⟩ hlt
  have h2 := hf.convexOn.slope_le_leftDeriv_of_mem_interior
    ⟨hx.1.le, hx.2.le⟩ hy_int hlt
  have h3 := hf.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hy_int
  exact h1.trans (h2.trans h3)

/-- `distortionDeriv f` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_distortionDeriv : Measurable (distortionDeriv f) := by
  let g_sub : Ioo (0 : ℝ) 1 → ℝ := fun x ↦ distortionDeriv f x.1
  have hg_sub_mono : Monotone g_sub := fun a b hab ↦ hf.monotoneOn_distortionDeriv a.2 b.2 hab
  have hg_sub_meas : Measurable g_sub := hg_sub_mono.measurable
  have hemb : MeasurableEmbedding (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  let g_ext : ℝ → ℝ := Function.extend (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) g_sub 0
  have hg_ext_meas : Measurable g_ext := hemb.measurable_extend hg_sub_meas measurable_const
  have heq : distortionDeriv f =
      g_ext + ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ distortionDeriv f 0) := by
    ext t
    rw [Pi.add_apply]
    by_cases ht_ioo : t ∈ Ioo (0 : ℝ) 1
    · have ht0 : t ∉ ({(0 : ℝ)} : Set ℝ) := by simp [ht_ioo.1.ne']
      have hext : g_ext t = distortionDeriv f t :=
        Subtype.val_injective.extend_apply g_sub 0 ⟨t, ht_ioo⟩
      rw [hext, indicator_of_notMem ht0, add_zero]
    · have hext : g_ext t = 0 :=
        Function.extend_apply' (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) g_sub 0 t
          (by rintro ⟨⟨y, hy⟩, rfl⟩; exact ht_ioo hy)
      rw [hext, zero_add]
      by_cases ht0 : t = 0
      · subst ht0
        rw [indicator_of_mem (mem_singleton _)]
      · have ht_not_ico : t ∉ Ico (0 : ℝ) 1 := by
          rintro ⟨h1, h2⟩
          exact ht_ioo ⟨lt_of_le_of_ne h1 (Ne.symm ht0), h2⟩
        rw [indicator_of_notMem (show t ∉ ({(0 : ℝ)} : Set ℝ) from ht0)]
        simp [distortionDeriv_def, ht_not_ico]
  rw [heq]
  exact hg_ext_meas.add (measurable_const.indicator (measurableSet_singleton 0))

/-- Fundamental Theorem of Calculus for `f`: `∫ t in 0..u, distortionDeriv f t = f u` for every
`u ∈ [0, 1]`. -/
theorem integral_distortionDeriv_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..u, distortionDeriv f t = f u := by
  have hint_unit : IntegrableOn (distortionDeriv f) (Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg hf.continuousOn
      (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv hx)
      (fun x _ ↦ hf.distortionDeriv_nonneg x)
  have hint_ivl : IntervalIntegrable (distortionDeriv f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_unit
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · have hint_icc : IntegrableOn (distortionDeriv f) (uIcc (0 : ℝ) 1) volume := by
      have hset : uIcc (0 : ℝ) 1 = {(0 : ℝ)} ∪ Ioc (0 : ℝ) 1 := by
        ext x; simp [le_iff_eq_or_lt]
      rw [hset]
      exact (integrableOn_singleton (hfx := by simp) (hx := by simp)).union hint_unit
    have hcont_prim : ContinuousOn (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, distortionDeriv f t)
        (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval hint_icc
    have hseq_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop
        (𝓝[Icc (0 : ℝ) 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ⟨?_, ?_⟩⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      · have : (0 : ℝ) < n + 2 := by positivity
        have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · have : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
        linarith
    have hlim1 : Tendsto (fun n : ℕ ↦
        ∫ t in (0 : ℝ)..((1 : ℝ) - 1 / (n + 2 : ℝ)), distortionDeriv f t)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, distortionDeriv f t)) :=
      (hcont_prim 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hseq_tend
    have hlim2 : Tendsto (fun n : ℕ ↦ f ((1 : ℝ) - 1 / (n + 2 : ℝ))) atTop (𝓝 (f 1)) :=
      hf.continuousWithinAt_one.tendsto.comp hseq_tend
    have heq_n : ∀ n : ℕ,
        ∫ t in (0 : ℝ)..((1 : ℝ) - 1 / (n + 2 : ℝ)), distortionDeriv f t =
          f ((1 : ℝ) - 1 / (n + 2 : ℝ)) := by
      intro n
      have hpos : (0 : ℝ) < 1 - 1 / (n + 2 : ℝ) := by
        have : (1 : ℝ) / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hlt : (1 : ℝ) - 1 / (n + 2 : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        linarith
      have hint_u : IntervalIntegrable (distortionDeriv f) volume 0 (1 - 1 / (n + 2 : ℝ)) :=
        hint_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (Icc_subset_uIcc ⟨hpos.le, hlt.le⟩))
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpos.le
        (hf.continuousOn.mono (Icc_subset_Icc le_rfl hlt.le))
        (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv ⟨hx.1, hx.2.trans hlt⟩) hint_u,
        hf.map_zero, sub_zero]
    simp_rw [heq_n] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  · have hint_u : IntervalIntegrable (distortionDeriv f) volume 0 u :=
      hint_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu))
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
      (hf.continuousOn.mono (Icc_subset_Icc le_rfl hu1.le))
      (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv ⟨hx.1, hx.2.trans hu1⟩) hint_u,
      hf.map_zero, sub_zero]

theorem integrable_distortionDeriv_unit : Integrable (distortionDeriv f) unitProbMeasure := by
  rw [unitProbMeasure_def]
  change IntegrableOn (distortionDeriv f) (Ioo (0 : ℝ) 1) volume
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact intervalIntegral.integrableOn_deriv_right_of_nonneg hf.continuousOn
    (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv hx)
    (fun x _ ↦ hf.distortionDeriv_nonneg x)

theorem integral_distortionDeriv_unit :
    ∫ t, distortionDeriv f t ∂unitProbMeasure = 1 := by
  rw [unitProbMeasure_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    hf.integral_distortionDeriv_eq (right_mem_Icc.mpr zero_le_one), hf.map_one]

/-- Upper-tail integral of `distortionDeriv f`: `∫ t in Ioo u 1, distortionDeriv f t = 1 - f u`
for every `u ∈ [0, 1]`. -/
theorem setIntegral_distortionDeriv_Ioo {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioo u 1, distortionDeriv f t = 1 - f u := by
  have hint_unit : IntegrableOn (distortionDeriv f) (Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg hf.continuousOn
      (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv hx)
      (fun x _ ↦ hf.distortionDeriv_nonneg x)
  have hint_ivl : IntervalIntegrable (distortionDeriv f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_unit
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu)))
    (hint_ivl.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) right_mem_uIcc))
  rw [hf.integral_distortionDeriv_eq hu,
    hf.integral_distortionDeriv_eq (right_mem_Icc.mpr zero_le_one), hf.map_one] at hadd
  linarith

/-- Hardy–Littlewood upper-tail dominance for the nondecreasing density `distortionDeriv f`:
for any measurable `B ⊆ ℝ` with `unitProbMeasure.real B ≤ 1 - u` (`u ∈ [0, 1]`),
`∫ t in B, distortionDeriv f t ∂unitProbMeasure ≤ 1 - f u`. -/
theorem setIntegral_distortionDeriv_le_one_sub {B : Set ℝ} (hB : MeasurableSet B)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hB_mass : unitProbMeasure.real B ≤ 1 - u) :
    ∫ t in B, distortionDeriv f t ∂unitProbMeasure ≤ 1 - f u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [hf.map_zero, sub_zero, ← hf.integral_distortionDeriv_unit]
    exact setIntegral_le_integral hf.integrable_distortionDeriv_unit
      (Eventually.of_forall fun t ↦ hf.distortionDeriv_nonneg t)
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt1
  · simp only [hf.map_one, sub_self] at hB_mass ⊢
    have hB0 : unitProbMeasure.real B = 0 :=
      le_antisymm hB_mass measureReal_nonneg
    exact (setIntegral_measure_zero _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hB0)).le
  have hint_u : Integrable (distortionDeriv f) unitProbMeasure := hf.integrable_distortionDeriv_unit
  let c : ℝ := distortionDeriv f u
  let B₁ : Set ℝ := B ∩ Ioc (0 : ℝ) u
  let B₂ : Set ℝ := B ∩ Ioo u 1
  let R₂ : Set ℝ := Ioo u 1 \ B
  have hB₁_m : MeasurableSet B₁ := hB.inter measurableSet_Ioc
  have hB₂_m : MeasurableSet B₂ := hB.inter measurableSet_Ioo
  have hR₂_m : MeasurableSet R₂ := measurableSet_Ioo.diff hB
  have hB_eq : B ∩ Ioo 0 1 = B₁ ∪ B₂ := by
    ext t
    simp only [B₁, B₂, mem_inter_iff, mem_union, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨htB, ht0, ht1⟩
      rcases le_or_gt t u with htu | htu
      · exact Or.inl ⟨htB, ht0, htu⟩
      · exact Or.inr ⟨htB, htu, ht1⟩
    · rintro (⟨htB, ht0, htu⟩ | ⟨htB, htu, ht1⟩)
      · exact ⟨htB, ht0, htu.trans_lt hu_lt1⟩
      · exact ⟨htB, hu_pos.trans htu, ht1⟩
  have hR₂_eq : R₂ = Ioo u 1 \ B₂ := by ext t; simp [R₂, B₂]
  have hIoo_eq : Ioo u 1 = B₂ ∪ R₂ := by
    rw [hR₂_eq]; exact (union_sdiff_cancel (inter_subset_right : B₂ ⊆ Ioo u 1)).symm
  have hdisj_B : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2.2, h2.2.1]
  have hdisj_R : Disjoint B₂ R₂ := by rw [hR₂_eq]; exact disjoint_sdiff_right
  have hmass_B : unitProbMeasure.real B = unitProbMeasure.real B₁ + unitProbMeasure.real B₂ := by
    have hB1_eq : B₁ ∩ Ioo 0 1 = B₁ := inter_eq_left.mpr (inter_subset_right.trans
      (Ioc_subset_Ioo_right hu_lt1))
    have hB2_eq : B₂ ∩ Ioo 0 1 = B₂ := inter_eq_left.mpr (inter_subset_right.trans
      (Ioo_subset_Ioo_left hu_pos.le))
    have hsub1 : B ∩ Ioo 0 1 ⊆ Ioo 0 1 := inter_subset_right
    have hfin1 : unitProbMeasure B₁ ≠ ∞ := measure_ne_top _ _
    have hfin2 : unitProbMeasure B₂ ≠ ∞ := measure_ne_top _ _
    have hm1 : unitProbMeasure.real B₁ = (volume B₁).toReal := by
      rw [unitProbMeasure_def, Measure.real, Measure.restrict_apply hB₁_m, hB1_eq]
    have hm2 : unitProbMeasure.real B₂ = (volume B₂).toReal := by
      rw [unitProbMeasure_def, Measure.real, Measure.restrict_apply hB₂_m, hB2_eq]
    rw [hm1, hm2, unitProbMeasure_def, Measure.real, Measure.restrict_apply hB, hB_eq,
      measure_union hdisj_B hB₂_m, ENNReal.toReal_add]
    · exact ne_top_of_le_ne_top (by simp) (measure_mono (hB1_eq ▸ inter_subset_right))
    · exact ne_top_of_le_ne_top (by simp) (measure_mono (hB2_eq ▸ inter_subset_right))
  have hmass_Ioo : 1 - u = unitProbMeasure.real B₂ + unitProbMeasure.real R₂ := by
    have h1 : unitProbMeasure.real (Ioo u 1) = 1 - u := by
      rw [unitProbMeasure_def, Measure.real, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_left hu_pos.le), Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu_lt1.le)]
    rw [← h1, hIoo_eq, measureReal_union hdisj_R hR₂_m]
  have hmass_le : unitProbMeasure.real B₁ ≤ unitProbMeasure.real R₂ := by linarith
  have hB₁_le : ∫ t in B₁, distortionDeriv f t ∂unitProbMeasure ≤ c * unitProbMeasure.real B₁ := by
    have hpt : ∀ t ∈ B₁, distortionDeriv f t ≤ c := by
      intro t ht
      rcases eq_or_lt_of_le ht.2.2 with rfl | htu
      · exact le_rfl
      · exact hf.monotoneOn_distortionDeriv ⟨ht.2.1, htu.trans hu_lt1⟩ ⟨hu_pos, hu_lt1⟩ htu.le
    calc ∫ t in B₁, distortionDeriv f t ∂unitProbMeasure
        ≤ ∫ _ in B₁, c ∂unitProbMeasure :=
          setIntegral_mono_on hint_u.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hB₁_m hpt
      _ = c * unitProbMeasure.real B₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hR₂_ge : c * unitProbMeasure.real R₂ ≤ ∫ t in R₂, distortionDeriv f t ∂unitProbMeasure := by
    have hpt : ∀ t ∈ R₂, c ≤ distortionDeriv f t := by
      intro t ht
      exact hf.monotoneOn_distortionDeriv ⟨hu_pos, hu_lt1⟩
        ⟨hu_pos.trans ht.1.1, ht.1.2⟩ ht.1.1.le
    calc c * unitProbMeasure.real R₂
        = ∫ _ in R₂, c ∂unitProbMeasure := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in R₂, distortionDeriv f t ∂unitProbMeasure :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint_u.integrableOn
            hR₂_m hpt
  have hc_nn : 0 ≤ c := hf.distortionDeriv_nonneg u
  have hsplit_B : ∫ t in B, distortionDeriv f t ∂unitProbMeasure =
      (∫ t in B₁, distortionDeriv f t ∂unitProbMeasure) +
      ∫ t in B₂, distortionDeriv f t ∂unitProbMeasure := by
    have hB1_eq : B₁ ∩ Ioo 0 1 = B₁ := inter_eq_left.mpr (inter_subset_right.trans
      (Ioc_subset_Ioo_right hu_lt1))
    have hB2_eq : B₂ ∩ Ioo 0 1 = B₂ := inter_eq_left.mpr (inter_subset_right.trans
      (Ioo_subset_Ioo_left hu_pos.le))
    have h1 : ∫ t in B, distortionDeriv f t ∂unitProbMeasure =
        ∫ t in B₁ ∪ B₂, distortionDeriv f t ∂unitProbMeasure := by
      rw [unitProbMeasure_def, Measure.restrict_restrict hB, hB_eq,
        Measure.restrict_restrict (hB₁_m.union hB₂_m), union_inter_distrib_right,
        hB1_eq, hB2_eq]
    rw [h1, setIntegral_union hdisj_B hB₂_m hint_u.integrableOn hint_u.integrableOn]
  have hsplit_Ioo : ∫ t in Ioo u 1, distortionDeriv f t ∂unitProbMeasure =
      (∫ t in B₂, distortionDeriv f t ∂unitProbMeasure) +
      ∫ t in R₂, distortionDeriv f t ∂unitProbMeasure := by
    rw [hIoo_eq, setIntegral_union hdisj_R hR₂_m hint_u.integrableOn hint_u.integrableOn]
  have hIoo_val : ∫ t in Ioo u 1, distortionDeriv f t ∂unitProbMeasure = 1 - f u := by
    rw [unitProbMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left hu_pos.le)]
    exact hf.setIntegral_distortionDeriv_Ioo ⟨hu_pos.le, hu_lt1.le⟩
  nlinarith

end IsConvexDistortion

end ConvexDistortion

section CoreScenarioSet

/-- **Delbaen Section 4 (`lines 313–316`)**: The core scenario set $\mathcal{S}_f$ associated to a
convex distortion function $f : [0, 1] \to [0, 1]$ on $(\Omega, \mathcal{F}, P)$:
$\mathcal{S}_f = \{h \in L^1(P) \mid h \ge_{\text{a.e.}} 0,\, \mathbb{E}[h] = 1,\,
\forall A \in \mathcal{F},\, \mathbb{E}[h \mathbf{1}_A] \ge f(P(A))\}$. -/
def choquetScenarioSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) : ScenarioSet Ω P where
  densities :=
    {h : Ω → ℝ | Integrable h P ∧ (∀ᵐ ω ∂P, 0 ≤ h ω) ∧ (∫ ω, h ω ∂P = 1) ∧
      ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h ω ∂P}
  nonempty := by
    refine ⟨fun _ ↦ 1, integrable_const 1, Eventually.of_forall fun _ ↦ zero_le_one, ?_, ?_⟩
    · simp
    · intro A _
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact hf.le_self_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩
  convex := by
    rintro h₁ ⟨hi₁, hnn₁, hone₁, hcore₁⟩ h₂ ⟨hi₂, hnn₂, hone₂, hcore₂⟩ a b ha hb hab
    refine ⟨(hi₁.const_mul a).add (hi₂.const_mul b), ?_, ?_, ?_⟩
    · filter_upwards [hnn₁, hnn₂] with ω h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hone₁, hone₂]
      linarith
    · intro A hA
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hi₁.const_mul a).integrableOn (hi₂.const_mul b).integrableOn,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      calc f (P.real A) = a * f (P.real A) + b * f (P.real A) := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * (∫ ω in A, h₁ ω ∂P) + b * (∫ ω in A, h₂ ω ∂P) :=
            add_le_add (mul_le_mul_of_nonneg_left (hcore₁ A hA) ha)
              (mul_le_mul_of_nonneg_left (hcore₂ A hA) hb)
  mem_L1 := fun _ hh ↦ hh.1
  nonneg := fun _ hh ↦ hh.2.1
  integral_one := fun _ hh ↦ hh.2.2.1
  closed_L1 := by
    intro h hh_int hap
    refine ⟨hh_int, ?_, ?_, ?_⟩
    · let h' := hh_int.1.mk h
      have hh'_m : Measurable h' := hh_int.1.stronglyMeasurable_mk.measurable
      have hh'_ae : h =ᵐ[P] h' := hh_int.1.ae_eq_mk
      suffices hnn' : ∀ᵐ ω ∂P, 0 ≤ h' ω by
        filter_upwards [hnn', hh'_ae] with ω h0 hxx; rwa [hxx]
      rw [ae_iff]
      by_contra hpos
      have hlt : 0 < ∫ ω in {ω | ¬ 0 ≤ h' ω}, |h' ω| ∂P := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hh_int.congr hh'_ae).abs.integrableOn]
        refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun ω hx ↦ ?_)
        have hneg : h' ω < 0 := not_le.mp hx
        exact ⟨by simp [abs_ne_zero.mpr hneg.ne], hx⟩
      set δ := ∫ ω in {ω | ¬ 0 ≤ h' ω}, |h' ω| ∂P
      obtain ⟨g, ⟨hg_int, hg_nn, _, _⟩, hdist⟩ := hap (δ / 2) (half_pos hlt)
      have hmax_int : Integrable (fun ω ↦ max (-h' ω) 0) P :=
        (hh_int.congr hh'_ae).neg.sup (integrable_zero Ω ℝ P)
      have hpt : ∀ᵐ ω ∂P, max (-h' ω) 0 ≤ |h ω - g ω| := by
        filter_upwards [hg_nn, hh'_ae] with ω hg0 hxx
        rw [hxx]
        rcases le_or_gt 0 (h' ω) with h0 | h0
        · simp [max_eq_right (neg_nonpos.mpr h0)]
        · rw [max_eq_left (neg_nonneg.mpr h0.le)]
          calc -h' ω ≤ -h' ω + g ω := le_add_of_nonneg_right hg0
            _ = |h' ω - g ω| := by rw [abs_of_neg (by linarith)]; ring
      have h1 : δ ≤ ∫ ω, max (-h' ω) 0 ∂P := by
        have hsub : δ ≤ ∫ ω in {ω | ¬ 0 ≤ h' ω}, max (-h' ω) 0 ∂P := by
          refine setIntegral_mono_on (hh_int.congr hh'_ae).abs.integrableOn
            hmax_int.integrableOn (measurableSet_le measurable_const hh'_m).compl fun ω hx ↦ ?_
          simp only [mem_ofPred_eq, not_le] at hx
          rw [abs_of_neg hx, max_eq_left (neg_nonneg.mpr hx.le)]
        exact hsub.trans (setIntegral_le_integral hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _))
      have h2 := integral_mono_ae hmax_int (hh_int.sub hg_int).abs hpt
      simp only [Pi.sub_apply] at h2
      linarith
    · refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨g, ⟨hg_int, _, hg_one, _⟩, hdist⟩ := hap ε hε
      rw [Real.dist_eq, ← hg_one, ← integral_sub hh_int hg_int, ← Real.norm_eq_abs]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (by simpa [Real.norm_eq_abs] using hdist.le)
    · intro A hA
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨g, ⟨hg_int, _, _, hg_core⟩, hdist⟩ := hap ε hε
      have hsub_le : (∫ ω in A, g ω ∂P) - (∫ ω in A, h ω ∂P) ≤ ε := by
        rw [← integral_sub hg_int.integrableOn hh_int.integrableOn]
        calc ∫ ω in A, (g - h) ω ∂P
            ≤ ∫ ω in A, |h ω - g ω| ∂P := by
              refine setIntegral_mono_on (hg_int.sub hh_int).integrableOn
                (hh_int.sub hg_int).abs.integrableOn hA fun ω _ ↦ ?_
              simp only [Pi.sub_apply]
              rw [abs_sub_comm]
              exact le_abs_self _
          _ ≤ ∫ ω, |h ω - g ω| ∂P :=
              setIntegral_le_integral (hh_int.sub hg_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
          _ ≤ ε := hdist.le
      linarith [hg_core A hA]

theorem mem_choquetScenarioSet_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f) {h : Ω → ℝ} :
    h ∈ (choquetScenarioSet P hf).densities ↔
      Integrable h P ∧ (∀ᵐ ω ∂P, 0 ≤ h ω) ∧ (∫ ω, h ω ∂P = 1) ∧
        ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h ω ∂P :=
  Iff.rfl

/-- On a probability space, the nonnegativity condition `0 ≤ᵐ[P] h` is automatic from
`∫ ω, h ω ∂P = 1` and `∀ A, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h ω ∂P`. -/
theorem mem_choquetScenarioSet_iff_without_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} :
    h ∈ (choquetScenarioSet P hf).densities ↔
      Integrable h P ∧ (∫ ω, h ω ∂P = 1) ∧
        ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h ω ∂P := by
  refine ⟨fun hh ↦ ⟨hh.1, hh.2.2.1, hh.2.2.2⟩, fun ⟨hi, hone, hcore⟩ ↦ ?_⟩
  refine ⟨hi, ?_, hone, hcore⟩
  let h' := hi.1.mk h
  have hh'_m : Measurable h' := hi.1.stronglyMeasurable_mk.measurable
  have hh'_ae : h =ᵐ[P] h' := hi.1.ae_eq_mk
  suffices hnn' : ∀ᵐ ω ∂P, 0 ≤ h' ω by
    filter_upwards [hnn', hh'_ae] with ω h0 hxx; rwa [hxx]
  rw [ae_iff]
  by_contra hpos
  set B := {ω | ¬ 0 ≤ h' ω}
  have hB_m : MeasurableSet B := (measurableSet_le measurable_const hh'_m).compl
  have hlt : ∫ ω in B, h' ω ∂P < 0 := by
    rw [← neg_pos, ← MeasureTheory.integral_neg]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi.congr hh'_ae).neg.integrableOn).mpr ?_
    · refine (ae_restrict_mem hB_m).mono fun ω hω ↦ ?_
      simp only [B, mem_ofPred_eq, not_le] at hω
      exact neg_nonneg.mpr hω.le
    · refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun ω hx ↦ ?_)
      have hneg : h' ω < 0 := not_le.mp hx
      exact ⟨by simp [hneg.ne], hx⟩
  have hB_int : ∫ ω in B, h ω ∂P = ∫ ω in B, h' ω ∂P :=
    setIntegral_congr_ae hB_m (hh'_ae.mono fun _ hxx _ ↦ hxx)
  have hge := (hf.nonneg_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩).trans (hcore B hB_m)
  linarith

theorem setIntegral_le_one_sub_of_mem_choquetScenarioSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    {A : Set Ω} (hA : MeasurableSet A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hA_mass : P.real A ≤ 1 - u) :
    ∫ ω in A, h ω ∂P ≤ 1 - f u := by
  have hcompl : (∫ ω in A, h ω ∂P) + ∫ ω in Aᶜ, h ω ∂P = 1 := by
    rw [MeasureTheory.integral_add_compl hA hh.1, hh.2.2.1]
  have hAc_mass : u ≤ P.real Aᶜ := by
    have h1 : P.real A + P.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
    linarith
  have hAc_ge : f u ≤ ∫ ω in Aᶜ, h ω ∂P :=
    (hf.monotoneOn hu ⟨measureReal_nonneg, measureReal_le_one⟩ hAc_mass).trans
      (hh.2.2.2 Aᶜ hA.compl)
  linarith

/-- Level-set lower bound for `h ∈ choquetScenarioSet P hf`: for any `c : ℝ` and `u ∈ [0, 1]`
with `P.real {ω | h ω < c} ≤ u ≤ P.real {ω | h ω ≤ c}`,
`f u ≤ ∫ ω in {ω | h ω < c}, h ω ∂P + (u - P.real {ω | h ω < c}) * c`. -/
lemma f_le_integral_lt_add_level {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    (hh_m : Measurable h) (c u : ℝ)
    (h1 : P.real {ω | h ω < c} ≤ u) (h2 : u ≤ P.real {ω | h ω ≤ c}) :
    f u ≤ (∫ ω in {ω | h ω < c}, h ω ∂P) + (u - P.real {ω | h ω < c}) * c := by
  set A₂ : Set Ω := {ω | h ω < c}
  set A₁ : Set Ω := {ω | h ω ≤ c}
  have hA₂ : MeasurableSet A₂ := measurableSet_lt hh_m measurable_const
  have hA₁ : MeasurableSet A₁ := measurableSet_le hh_m measurable_const
  have hsub : A₂ ⊆ A₁ := fun _ hx ↦ le_of_lt (show h _ < c from hx)
  have hd_m : MeasurableSet (A₁ \ A₂) := hA₁.diff hA₂
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg.trans h1, h2.trans measureReal_le_one⟩
  rcases eq_or_lt_of_le (h1.trans h2) with heq_mass | hlt_mass
  · have hu_eq : u = P.real A₂ := le_antisymm (h2.trans heq_mass.symm.le) h1
    rw [hu_eq, sub_self, zero_mul, add_zero]
    exact hh.2.2.2 A₂ hA₂
  · let θ : ℝ := (P.real A₁ - u) / (P.real A₁ - P.real A₂)
    have hden : 0 < P.real A₁ - P.real A₂ := sub_pos.mpr hlt_mass
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h2) hden.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      linarith
    have hsum : θ + (1 - θ) = 1 := by ring
    have hu_comb : θ * P.real A₂ + (1 - θ) * P.real A₁ = u := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    have hf_conv := hf.convexOn.2 (⟨measureReal_nonneg, measureReal_le_one⟩ : P.real A₂ ∈ Icc 0 1)
      (⟨measureReal_nonneg, measureReal_le_one⟩ : P.real A₁ ∈ Icc 0 1) hθ0 hθ1 hsum
    simp only [smul_eq_mul] at hf_conv
    rw [hu_comb] at hf_conv
    have hA₁_split : ∫ ω in A₁, h ω ∂P =
        (∫ ω in A₂, h ω ∂P) + (P.real A₁ - P.real A₂) * c := by
      have huni : A₁ = A₂ ∪ (A₁ \ A₂) := (union_sdiff_cancel hsub).symm
      have hdisj : Disjoint A₂ (A₁ \ A₂) := disjoint_sdiff_right
      have hdiff_eq : ∀ ω ∈ A₁ \ A₂, h ω = c := fun ω ⟨hx₁, hx₂⟩ ↦
        le_antisymm hx₁ (not_lt.mp hx₂)
      have hdiff_int : ∫ ω in A₁ \ A₂, h ω ∂P = P.real (A₁ \ A₂) * c := by
        calc ∫ ω in A₁ \ A₂, h ω ∂P
            = ∫ _ in A₁ \ A₂, c ∂P := setIntegral_congr_fun hd_m hdiff_eq
          _ = P.real (A₁ \ A₂) * c := by rw [setIntegral_const, smul_eq_mul]
      have hmass_diff : P.real (A₁ \ A₂) = P.real A₁ - P.real A₂ := by
        have hu := measureReal_union (μ := P) hdisj hd_m
        rw [← huni] at hu
        linarith
      calc ∫ ω in A₁, h ω ∂P
          = (∫ ω in A₂, h ω ∂P) + ∫ ω in A₁ \ A₂, h ω ∂P := by
            conv_lhs => rw [huni]
            exact setIntegral_union hdisj hd_m hh.1.integrableOn hh.1.integrableOn
        _ = (∫ ω in A₂, h ω ∂P) + (P.real A₁ - P.real A₂) * c := by rw [hdiff_int, hmass_diff]
    have hc₁ := hh.2.2.2 A₁ hA₁
    have hc₂ := hh.2.2.2 A₂ hA₂
    have hbound : θ * f (P.real A₂) + (1 - θ) * f (P.real A₁) ≤
        θ * (∫ ω in A₂, h ω ∂P) + (1 - θ) * (∫ ω in A₁, h ω ∂P) :=
      add_le_add (mul_le_mul_of_nonneg_left hc₂ hθ0) (mul_le_mul_of_nonneg_left hc₁ hθ1)
    have hid : θ * (∫ ω in A₂, h ω ∂P) + (1 - θ) * ((∫ ω in A₂, h ω ∂P) +
        (P.real A₁ - P.real A₂) * c) =
        (∫ ω in A₂, h ω ∂P) + (u - P.real A₂) * c := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    rw [hA₁_split, hid] at hbound
    exact hf_conv.trans hbound

/-- On any probability space, `choquetScenarioSet P hf` is closed under equimeasurable
rearrangements (`IsRearrangementClosed`). -/
theorem choquetScenarioSet_isRearrangementClosed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    (choquetScenarioSet P hf).IsRearrangementClosed := by
  rw [ScenarioSet.isRearrangementClosed_def]
  intro h g hh hh_m hg_m hmap
  rw [mem_choquetScenarioSet_iff_without_nonneg]
  have hg_int : Integrable g P := by
    have h1 : Integrable id (P.map h) :=
      (integrable_map_measure aestronglyMeasurable_id hh_m.aemeasurable).mpr hh.1
    rw [← hmap] at h1
    exact (integrable_map_measure aestronglyMeasurable_id hg_m.aemeasurable).mp h1
  have hg_one : ∫ ω, g ω ∂P = 1 := by
    have h1 : ∫ x, id x ∂(P.map h) = ∫ ω, h ω ∂P :=
      integral_map hh_m.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ x, id x ∂(P.map g) = ∫ ω, g ω ∂P :=
      integral_map hg_m.aemeasurable aestronglyMeasurable_id
    rw [← h2, hmap, h1, hh.2.2.1]
  refine ⟨hg_int, hg_one, fun A hA ↦ ?_⟩
  let u : ℝ := P.real A
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hnn_g : ∀ᵐ ω ∂P, 0 ≤ g ω := by
    have hpos_m : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
    have hpre : P {ω | 0 ≤ g ω} = P {ω | 0 ≤ h ω} := by
      calc P {ω | 0 ≤ g ω} = (P.map g) {x : ℝ | 0 ≤ x} :=
            (Measure.map_apply hg_m hpos_m).symm
        _ = (P.map h) {x : ℝ | 0 ≤ x} := by rw [hmap]
        _ = P {ω | 0 ≤ h ω} := Measure.map_apply hh_m hpos_m
    have hc : P {ω | ¬ 0 ≤ h ω} = 0 := ae_iff.mp hh.2.1
    have hcompl_eq : P {ω | ¬ 0 ≤ g ω} = 0 := by
      have h1 : P {ω | 0 ≤ g ω} + P {ω | ¬ 0 ≤ g ω} = P univ :=
        measure_add_measure_compl (hg_m hpos_m)
      have h2 : P {ω | 0 ≤ h ω} + P {ω | ¬ 0 ≤ h ω} = P univ :=
        measure_add_measure_compl (hh_m hpos_m)
      rw [hc, add_zero, ← hpre] at h2
      have hfin : P {ω | 0 ≤ g ω} ≠ ∞ := measure_ne_top _ _
      have heq : P {ω | 0 ≤ g ω} + P {ω | ¬ 0 ≤ g ω} = P {ω | 0 ≤ g ω} + 0 := by
        rw [h1, h2, add_zero]
      have hsub := congrArg (· - P {ω | 0 ≤ g ω}) heq
      simpa [ENNReal.add_sub_cancel_left hfin] using hsub
    exact ae_iff.mpr hcompl_eq
  rcases eq_or_lt_of_le hu_mem.1 with hu0 | hu_pos
  · change f u ≤ ∫ ω in A, g ω ∂P
    rw [← hu0, hf.map_zero]
    exact setIntegral_nonneg_ae hA (hnn_g.mono fun _ hx _ ↦ hx)
  rcases eq_or_lt_of_le hu_mem.2 with hu1 | hu_lt1
  · have hAc0 : P Aᶜ = 0 := by
      have h1 : P.real A + P.real Aᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
      have hu_eq : P.real Aᶜ = 0 := by dsimp only [u] at hu1; linarith
      exact (measureReal_eq_zero_iff (measure_ne_top P Aᶜ)).mp hu_eq
    have hA_int : ∫ ω in A, g ω ∂P = 1 := by
      rw [← hg_one, ← MeasureTheory.integral_add_compl hA hg_int,
        setIntegral_measure_zero _ hAc0, add_zero]
    change f u ≤ ∫ ω in A, g ω ∂P
    rw [hu1, hf.map_one, hA_int]
  let c : ℝ := (P.map g).quantile u
  have hcdf_le : ∀ y < c, cdf (P.map g) y ≤ u := fun y hy ↦ by
    by_contra hgt
    push Not at hgt
    have hq : c ≤ y := (Measure.quantile_le_iff (P.map g) hu_pos hu_lt1).mpr hgt.le
    linarith
  have hc_lt_le : P.real {ω | g ω < c} ≤ u := by
    have hlt_pre : P {ω | g ω < c} ≤ ENNReal.ofReal u := by
      have hIio : (Iio c) = ⋃ n : ℕ, Iic (c - 1 / ((n : ℝ) + 1)) := by
        ext x
        simp only [mem_Iio, mem_iUnion, mem_Iic]
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have hpre : {ω | g ω < c} = g ⁻¹' Iio c := rfl
      have hmono : Monotone fun n : ℕ ↦ Iic (c - 1 / ((n : ℝ) + 1)) := by
        intro n m hnm x hx
        have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact le_trans hx (by linarith)
      rw [hpre, ← Measure.map_apply hg_m measurableSet_Iio, hIio, hmono.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle := hcdf_le (c - 1 / ((n : ℝ) + 1)) (by linarith)
      rw [cdf_eq_real, Measure.real] at hle
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map g) (Iic (c - 1 / ((n : ℝ) + 1))))]
      exact ENNReal.ofReal_le_ofReal hle
    rw [Measure.real, ← ENNReal.toReal_ofReal hu_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt_pre
  have hc_le_ge : u ≤ P.real {ω | g ω ≤ c} := by
    have hge_cdf : u ≤ cdf (P.map g) c := Measure.le_cdf_quantile (P.map g) hu_lt1
    rw [cdf_eq_real, Measure.real, Measure.map_apply hg_m measurableSet_Iic] at hge_cdf
    exact hge_cdf
  have hmass_eq1 : P.real {ω | h ω < c} = P.real {ω | g ω < c} := by
    rw [Measure.real, Measure.real, show {ω | h ω < c} = h ⁻¹' Iio c from rfl,
      show {ω | g ω < c} = g ⁻¹' Iio c from rfl, ← Measure.map_apply hh_m measurableSet_Iio,
      ← Measure.map_apply hg_m measurableSet_Iio, hmap]
  have hmass_eq2 : P.real {ω | h ω ≤ c} = P.real {ω | g ω ≤ c} := by
    rw [Measure.real, Measure.real, show {ω | h ω ≤ c} = h ⁻¹' Iic c from rfl,
      show {ω | g ω ≤ c} = g ⁻¹' Iic c from rfl, ← Measure.map_apply hh_m measurableSet_Iic,
      ← Measure.map_apply hg_m measurableSet_Iic, hmap]
  have hint_eq_lt : ∫ ω in {ω | h ω < c}, h ω ∂P = ∫ ω in {ω | g ω < c}, g ω ∂P := by
    have h1 : ∫ ω in {ω | h ω < c}, h ω ∂P = ∫ x in Iio c, x ∂(P.map h) :=
      (setIntegral_map measurableSet_Iio aestronglyMeasurable_id hh_m.aemeasurable).symm
    have h2 : ∫ ω in {ω | g ω < c}, g ω ∂P = ∫ x in Iio c, x ∂(P.map g) :=
      (setIntegral_map measurableSet_Iio aestronglyMeasurable_id hg_m.aemeasurable).symm
    rw [h1, h2, hmap]
  have hf_bound :=
    f_le_integral_lt_add_level hf hh hh_m c u (by rwa [hmass_eq1]) (by rwa [hmass_eq2])
  rw [hmass_eq1, hint_eq_lt] at hf_bound
  set L : Set Ω := {ω | g ω < c}
  have hL : MeasurableSet L := measurableSet_lt hg_m measurable_const
  have hsplit_A : ∫ ω in A, g ω ∂P = (∫ ω in A ∩ L, g ω ∂P) + ∫ ω in A \ L, g ω ∂P := by
    conv_lhs => rw [← inter_union_sdiff A L]
    exact setIntegral_union disjoint_inf_sdiff (hA.diff hL) hg_int.integrableOn hg_int.integrableOn
  have hsplit_L : ∫ ω in L, g ω ∂P = (∫ ω in L ∩ A, g ω ∂P) + ∫ ω in L \ A, g ω ∂P := by
    conv_lhs => rw [← inter_union_sdiff L A]
    exact setIntegral_union disjoint_inf_sdiff (hL.diff hA) hg_int.integrableOn hg_int.integrableOn
  have hge_AL : P.real (A \ L) * c ≤ ∫ ω in A \ L, g ω ∂P := by
    calc P.real (A \ L) * c
        = ∫ _ in A \ L, c ∂P := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in A \ L, g ω ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P (A \ L)))
            hg_int.integrableOn (hA.diff hL) fun ω ⟨_, hωL⟩ ↦ not_lt.mp hωL
  have hle_LA : ∫ ω in L \ A, g ω ∂P ≤ P.real (L \ A) * c := by
    calc ∫ ω in L \ A, g ω ∂P
        ≤ ∫ _ in L \ A, c ∂P :=
          setIntegral_mono_on hg_int.integrableOn
            (integrableOn_const (hs := measure_ne_top P (L \ A))) (hL.diff hA)
            fun ω ⟨hωL, _⟩ ↦ (show g ω < c from hωL).le
      _ = P.real (L \ A) * c := by rw [setIntegral_const, smul_eq_mul]
  have hmass_diff : P.real (A \ L) - P.real (L \ A) = u - P.real L := by
    have hm1 : P.real A = P.real (A ∩ L) + P.real (A \ L) := by
      have hu := measureReal_union (μ := P) disjoint_inf_sdiff (hA.diff hL)
      rwa [inter_union_sdiff A L] at hu
    have hm2 : P.real L = P.real (L ∩ A) + P.real (L \ A) := by
      have hu := measureReal_union (μ := P) disjoint_inf_sdiff (hL.diff hA)
      rwa [inter_union_sdiff L A] at hu
    rw [inter_comm L A] at hm2
    dsimp only [u]
    linarith
  have hinter_comm : A ∩ L = L ∩ A := inter_comm A L
  have hcomp_g : (∫ ω in L, g ω ∂P) + (u - P.real L) * c ≤ ∫ ω in A, g ω ∂P := by
    rw [hsplit_A, hsplit_L, hinter_comm, ← hmass_diff]
    nlinarith
  exact hf_bound.trans hcomp_g

/-- **Delbaen Section 4 (`line 316`, law invariance of $\mathcal{S}_f$)**: On an atomless
probability space `(Ω, P)`, `choquetScenarioSet P hf` is law invariant (`IsLawInvariant`). -/
theorem choquetScenarioSet_isLawInvariant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    (choquetScenarioSet P hf).IsLawInvariant :=
  (ScenarioSet.isLawInvariant_iff_isRearrangementClosed (choquetScenarioSet P hf)).mpr
    (choquetScenarioSet_isRearrangementClosed P hf)

/-- **Call-option upper bound (`line 316`)**: for every `h ∈ choquetScenarioSet P hf` and every
threshold `c : ℝ`,
$\mathbb{E}[(h - c)_+] \le \int_0^1 (f'(t) - c)_+\,dt$. -/
theorem integral_max_sub_le_of_mem_choquetScenarioSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities) (c : ℝ) :
    ∫ ω, max (h ω - c) 0 ∂P ≤
      ∫ t, max (distortionDeriv f t - c) 0 ∂unitProbMeasure := by
  let h' : Ω → ℝ := hh.1.1.mk h
  have hh'_m : Measurable h' := hh.1.1.stronglyMeasurable_mk.measurable
  have hh'_ae : h =ᵐ[P] h' := hh.1.1.ae_eq_mk
  have hh' : h' ∈ (choquetScenarioSet P hf).densities :=
    (choquetScenarioSet P hf).mem_of_ae_eq hh hh'_ae
  have hmax_ae : (fun ω ↦ max (h ω - c) 0) =ᵐ[P] fun ω ↦ max (h' ω - c) 0 :=
    hh'_ae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae hmax_ae]
  let A : Set Ω := {ω | c < h' ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hh'_m
  have hA_int : ∫ ω, max (h' ω - c) 0 ∂P = (∫ ω in A, h' ω ∂P) - c * P.real A := by
    have heq : (fun ω ↦ max (h' ω - c) 0) = A.indicator (fun ω ↦ h' ω - c) := by
      ext ω
      by_cases hω : ω ∈ A
      · have hlt : c < h' ω := hω
        rw [indicator_of_mem hω, max_eq_left (sub_nonneg.mpr hlt.le)]
      · have hle : h' ω ≤ c := not_lt.mp hω
        rw [indicator_of_notMem hω, max_eq_right (sub_nonpos.mpr hle)]
    rw [heq, MeasureTheory.integral_indicator hA,
      MeasureTheory.integral_sub hh'.1.integrableOn
        (integrableOn_const (hs := measure_ne_top P A)),
      setIntegral_const, smul_eq_mul, mul_comm c]
  rw [hA_int]
  let u : ℝ := 1 - P.real A
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr measureReal_le_one,
    sub_le_self 1 measureReal_nonneg⟩
  have hA_mass : P.real A ≤ 1 - u := by dsimp only [u]; linarith
  have hdom := setIntegral_le_one_sub_of_mem_choquetScenarioSet hf hh' hA hu hA_mass
  have hrhs_lb : (1 - f u) - c * (1 - u) ≤
      ∫ t, max (distortionDeriv f t - c) 0 ∂unitProbMeasure := by
    have hIoo_m : MeasurableSet (Ioo u 1) := measurableSet_Ioo
    have hint_f' : Integrable (distortionDeriv f) unitProbMeasure :=
      hf.integrable_distortionDeriv_unit
    have hint_max : Integrable (fun t ↦ max (distortionDeriv f t - c) 0) unitProbMeasure :=
      (hint_f'.sub (integrable_const c)).sup (integrable_zero ℝ ℝ unitProbMeasure)
    calc (1 - f u) - c * (1 - u)
        = (∫ t in Ioo u 1, distortionDeriv f t ∂unitProbMeasure) -
            c * unitProbMeasure.real (Ioo u 1) := by
          rw [unitProbMeasure_def, Measure.restrict_restrict hIoo_m,
            inter_eq_left.mpr (Ioo_subset_Ioo_left hu.1), hf.setIntegral_distortionDeriv_Ioo hu,
            Measure.real, Measure.restrict_apply hIoo_m,
            inter_eq_left.mpr (Ioo_subset_Ioo_left hu.1), Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
      _ = ∫ t in Ioo u 1, (distortionDeriv f t - c) ∂unitProbMeasure := by
          rw [MeasureTheory.integral_sub hint_f'.integrableOn
            (integrableOn_const (hs := measure_ne_top unitProbMeasure (Ioo u 1))),
            setIntegral_const, smul_eq_mul, mul_comm c]
      _ ≤ ∫ t in Ioo u 1, max (distortionDeriv f t - c) 0 ∂unitProbMeasure :=
          setIntegral_mono_on (hint_f'.sub (integrable_const c)).integrableOn
            hint_max.integrableOn hIoo_m fun _ _ ↦ le_max_left _ _
      _ ≤ ∫ t, max (distortionDeriv f t - c) 0 ∂unitProbMeasure :=
          setIntegral_le_integral hint_max (Eventually.of_forall fun _ ↦ le_max_right _ _)
  have hu_eq : 1 - u = P.real A := by dsimp only [u]; ring
  rw [hu_eq] at hrhs_lb
  linarith

end CoreScenarioSet

end Papers.arxiv_2109_10612
