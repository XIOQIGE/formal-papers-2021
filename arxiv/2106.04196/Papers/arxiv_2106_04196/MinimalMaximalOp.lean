module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.Defs

import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Semiclassical Analysis in the Limit Circle Case: Minimal and Maximal Operators

Formalization of the Green's identity, symmetry, density, and closability results in Section 3
of D. R. Yafaev, *Semiclassical analysis in the limit circle case* (`arXiv:2106.04196`).

## Main declarations

* `Papers.«arxiv-2106.04196».greens_identity_Icc_of_isMaxPair`,
  `Papers.«arxiv-2106.04196».greens_identity_maxOp`:
  finite-interval and asymptotic Green's identity (`\label{eq:qres4}`) on $\mathcal{D}(H_{\max})$.
* `Papers.«arxiv-2106.04196».isFormalAdjoint_minPreOp_maxOp`,
  `Papers.«arxiv-2106.04196».isFormalAdjoint_minPreOp`,
  `Papers.«arxiv-2106.04196».dense_minPreOp_domain`,
  `Papers.«arxiv-2106.04196».isClosable_minPreOp`,
  `Papers.«arxiv-2106.04196».isFormalAdjoint_minOp`,
  `Papers.«arxiv-2106.04196».isFormalAdjoint_minOp_maxOp`:
  symmetry, density, and closability of the minimal pre-operator $H_{00}$ and its closure
  $H_{\min}$.

## Source correspondence

* `main.tex` (Section 3, lines 616–670: `\label{eq:qres4}`).
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2106_04196

/-! ### 3.1 Minimal and Maximal Operators and Green's Identity -/

theorem continuousOn_intervalIntegral_Icc {f : ℝ → ℂ} {b : ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) b)) :
    ContinuousOn (fun s ↦ ∫ y in (0 : ℝ)..s, f y) (Set.Icc (0 : ℝ) b) := by
  have hprim : ContinuousOn (fun s ↦ ∫ y in (0 : ℝ)..s, (Set.Icc (0 : ℝ) b).indicator f y)
      (Set.Icc (0 : ℝ) b) :=
    (intervalIntegral.continuous_primitive
      (fun u v ↦ (hf.integrable_indicator measurableSet_Icc).intervalIntegrable) 0).continuousOn
  refine hprim.congr fun s hs ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) b from ⟨hy.1.le, hy.2.trans hs.2⟩)]

theorem ibp_indefinite_integral {F f g g' : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) b))
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) b, F x - F 0 = ∫ y in (0 : ℝ)..x, f y)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivWithinAt g (g' x) (Set.Icc (0 : ℝ) b) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) b)) :
    ∫ s in (0 : ℝ)..b, (F s * g' s + f s * g s) = F b * g b - F 0 * g 0 := by
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) b) := fun x hx ↦ (hg x hx).continuousWithinAt
  have hf_ioc : IntegrableOn f (Set.Ioc (0 : ℝ) b) := hf.mono_set Ioc_subset_Icc_self
  have hg'_ioc : IntegrableOn g' (Set.Ioc (0 : ℝ) b) :=
    hg'_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_ftc_g : ∀ y ∈ Set.Icc (0 : ℝ) b, ∫ s in y..b, g' s = g b - g y := fun y hy ↦ by
    have hsub : Set.Icc y b ⊆ Set.Icc (0 : ℝ) b := Icc_subset_Icc_left hy.1
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.2 (hg_cont.mono hsub)
      (fun s hs ↦ ((hg s (hsub (Ioo_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self hs)))
      ((hg'_cont.mono hsub).intervalIntegrable_of_Icc hy.2)
  let μb : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) b)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have h_prod_int : Integrable (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (μb.prod μb) :=
    hg'_ioc.mul_prod hf_ioc
  have h_ind_int : Integrable
      (Function.uncurry fun s y ↦ S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y))
      (μb.prod μb) :=
    h_prod_int.indicator hS_meas
  have h_swap := MeasureTheory.integral_integral_swap h_ind_int
  have h_lhs_swap : (∫ s in Set.Ioc (0 : ℝ) b,
      ∫ y in Set.Ioc (0 : ℝ) b, S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y)) =
      ∫ s in (0 : ℝ)..b, (∫ y in (0 : ℝ)..s, f y) * g' s := by
    rw [intervalIntegral.integral_of_le hb.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hslice : ∫ y in Set.Ioc (0 : ℝ) b, S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y) =
        ∫ y in Set.Ioc (0 : ℝ) b, (Set.Ioc (0 : ℝ) s).indicator (fun y ↦ g' s * f y) y := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioc]
      by_cases hys : y ≤ s <;> simp [hys, hy.1]
    rw [hslice, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset
      (Ioc_subset_Ioc_right hs.2), integral_const_mul,
      ← intervalIntegral.integral_of_le hs.1.le, mul_comm]
  have h_rhs_swap : (∫ y in Set.Ioc (0 : ℝ) b,
      ∫ s in Set.Ioc (0 : ℝ) b, S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y)) =
      (∫ y in (0 : ℝ)..b, f y) * g b - ∫ y in (0 : ℝ)..b, f y * g y := by
    have h1 : (∫ y in Set.Ioc (0 : ℝ) b,
        ∫ s in Set.Ioc (0 : ℝ) b, S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y)) =
        ∫ y in (0 : ℝ)..b, (f y * g b - f y * g y) := by
      rw [intervalIntegral.integral_of_le hb.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hslice : ∫ s in Set.Ioc (0 : ℝ) b, S.indicator (fun q : ℝ × ℝ ↦ g' q.1 * f q.2) (s, y) =
          ∫ s in Set.Ioc (0 : ℝ) b, (Set.Icc y b).indicator (fun s ↦ g' s * f y) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Icc]
        by_cases hys : y ≤ s <;> simp [hys, hs.2]
      rw [hslice, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict_of_subset (Icc_subset_Ioc_left hy.1),
        integral_Icc_eq_integral_Ioc, integral_mul_const,
        ← intervalIntegral.integral_of_le hy.2, h_ftc_g y ⟨hy.1.le, hy.2⟩]
      ring
    rw [h1, intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hf_ioc.mul_const (g b)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        (hf_ioc.mul_continuousOn_of_subset hg_cont measurableSet_Ioc isCompact_Icc
          Ioc_subset_Icc_self)),
      intervalIntegral.integral_mul_const]
  have h_F_split : ∫ s in (0 : ℝ)..b, F s * g' s =
      F 0 * (g b - g 0) + ∫ s in (0 : ℝ)..b, (∫ y in (0 : ℝ)..s, f y) * g' s := by
    have hcongr : ∫ s in (0 : ℝ)..b, F s * g' s =
        ∫ s in (0 : ℝ)..b, (F 0 * g' s + (∫ y in (0 : ℝ)..s, f y) * g' s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hb.le] at hs
      rw [← hF s hs]; ring
    have hint1 : IntervalIntegrable (fun s ↦ F 0 * g' s) volume 0 b :=
      (continuousOn_const.mul hg'_cont).intervalIntegrable_of_Icc hb.le
    have hint2 : IntervalIntegrable (fun s ↦ (∫ y in (0 : ℝ)..s, f y) * g' s) volume 0 b :=
      ((continuousOn_intervalIntegral_Icc hf).mul hg'_cont).intervalIntegrable_of_Icc hb.le
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      h_ftc_g 0 ⟨le_rfl, hb.le⟩]
  have hint_Fg' : IntervalIntegrable (fun s ↦ F s * g' s) volume 0 b := by
    have hF_cont : ContinuousOn F (Set.Icc 0 b) :=
      ((continuousOn_const (c := F 0)).add (continuousOn_intervalIntegral_Icc hf)).congr
        fun s hs ↦ by dsimp only [Pi.add_apply]; linear_combination hF s hs
    exact (hF_cont.mul hg'_cont).intervalIntegrable_of_Icc hb.le
  have hint_fg : IntervalIntegrable (fun s ↦ f s * g s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
      (hf.mul_continuousOn_of_subset hg_cont measurableSet_Icc isCompact_Icc subset_rfl)
  rw [intervalIntegral.integral_add hint_Fg' hint_fg, h_F_split, ← h_lhs_swap, h_swap, h_rhs_swap]
  linear_combination -(hF b ⟨hb.le, le_rfl⟩) * g b

theorem greens_identity_Icc_with_zero_term {p q : ℝ → ℝ}
    {u w_u v w_v : L2HalfLine} {ũ ũ' f_u v₁ v₁' f_v : ℝ → ℂ}
    (hu_ae : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ)))
    (hf_u : ∀ b > 0, IntegrableOn f_u (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * ũ' x - (p 0 : ℂ) * ũ' 0 = ∫ y in (0 : ℝ)..x, f_u y)
    (hw_u : (w_u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_u x - (q x : ℂ) * ũ x)
    (hv_ae : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] v₁)
    (hv₁_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v₁ (v₁' x) (Set.Ici (0 : ℝ)) x)
    (hv₁'_cont : ContinuousOn v₁' (Set.Ici (0 : ℝ)))
    (hf_v : ∀ b > 0, IntegrableOn f_v (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * v₁' x - (p 0 : ℂ) * v₁' 0 = ∫ y in (0 : ℝ)..x, f_v y)
    (hw_v : (w_v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_v x - (q x : ℂ) * v₁ x)
    {b : ℝ} (hb : 0 ≤ b) :
    (p b : ℂ) * (ũ b * starRingEnd ℂ (v₁' b) - ũ' b * starRingEnd ℂ (v₁ b)) -
      (p 0 : ℂ) * (ũ 0 * starRingEnd ℂ (v₁' 0) - ũ' 0 * starRingEnd ℂ (v₁ 0)) =
      ∫ y in (0 : ℝ)..b,
        (starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
          starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  · obtain ⟨hfu_int, hfu_ftc⟩ := hf_u b hb_pos
    obtain ⟨hfv_int, hfv_ftc⟩ := hf_v b hb_pos
    have h1 := ibp_indefinite_integral hb_pos hfu_int hfu_ftc
      (fun x hx ↦
        Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x
          ((hv₁_deriv x hx.1).mono Icc_subset_Ici_self))
      (Complex.continuous_conj.comp_continuousOn (hv₁'_cont.mono Icc_subset_Ici_self))
    dsimp only [Function.comp_apply, Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe] at h1
    have hfv_conj_int : IntegrableOn (fun y ↦ starRingEnd ℂ (f_v y)) (Set.Icc 0 b) :=
      ContinuousLinearMap.integrable_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hfv_int
    have hfv_conj_ftc : ∀ x ∈ Set.Icc (0 : ℝ) b,
        (p x : ℂ) * starRingEnd ℂ (v₁' x) - (p 0 : ℂ) * starRingEnd ℂ (v₁' 0) =
          ∫ y in (0 : ℝ)..x, starRingEnd ℂ (f_v y) := fun x hx ↦ by
      have hc := congrArg (starRingEnd ℂ) (hfv_ftc x hx)
      simp only [map_sub, map_mul, Complex.conj_ofReal] at hc
      rw [hc]
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hfv_int.mono_set (Set.Icc_subset_Icc_right hx.2)))).symm
    have h2 := ibp_indefinite_integral hb_pos hfv_conj_int hfv_conj_ftc
      (fun x hx ↦ (hũ_deriv x hx.1).mono Icc_subset_Ici_self)
      (hũ'_cont.mono Icc_subset_Ici_self)
    have h_ae_ioc : (fun y ↦ starRingEnd ℂ (f_v y) * ũ y - f_u y * starRingEnd ℂ (v₁ y))
        =ᵐ[volume.restrict (Set.Ioc 0 b)]
        (fun y ↦ starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
          starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) := by
      have hsub : Set.Ioc (0 : ℝ) b ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦ hy.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu_ae,
        ae_restrict_of_ae_restrict_of_subset hsub hv_ae,
        ae_restrict_of_ae_restrict_of_subset hsub hw_u,
        ae_restrict_of_ae_restrict_of_subset hsub hw_v] with y huy hvy hwuy hwvy
      rw [huy, hvy, hwuy, hwvy]
      simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal]; ring
    have hint_eq : ∫ y in (0 : ℝ)..b,
        (starRingEnd ℂ (f_v y) * ũ y - f_u y * starRingEnd ℂ (v₁ y)) =
        ∫ y in (0 : ℝ)..b,
          (starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
            starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) := by
      rw [intervalIntegral.integral_of_le hb_pos.le, intervalIntegral.integral_of_le hb_pos.le]
      exact integral_congr_ae h_ae_ioc
    have hF2_cont : ContinuousOn (fun s ↦ (p s : ℂ) * starRingEnd ℂ (v₁' s)) (Set.Icc 0 b) :=
      ((continuousOn_const (c := (p 0 : ℂ) * starRingEnd ℂ (v₁' 0))).add
        (continuousOn_intervalIntegral_Icc hfv_conj_int)).congr
        fun s hs ↦ by dsimp only [Pi.add_apply]; linear_combination hfv_conj_ftc s hs
    have hF1_cont : ContinuousOn (fun s ↦ (p s : ℂ) * ũ' s) (Set.Icc 0 b) :=
      ((continuousOn_const (c := (p 0 : ℂ) * ũ' 0)).add
        (continuousOn_intervalIntegral_Icc hfu_int)).congr
        fun s hs ↦ by dsimp only [Pi.add_apply]; linear_combination hfu_ftc s hs
    have hint_a : IntervalIntegrable
        (fun s ↦ (p s : ℂ) * starRingEnd ℂ (v₁' s) * ũ' s + starRingEnd ℂ (f_v s) * ũ s)
        volume 0 b :=
      (hF2_cont.mul (hũ'_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hb_pos.le |>.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hb_pos.le).mpr
          (hfv_conj_int.mul_continuousOn
            (fun (x : ℝ) hx ↦ (hũ_deriv x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
            isCompact_Icc))
    have hint_b : IntervalIntegrable
        (fun s ↦ (p s : ℂ) * ũ' s * starRingEnd ℂ (v₁' s) + f_u s * starRingEnd ℂ (v₁ s))
        volume 0 b :=
      (hF1_cont.mul (Complex.continuous_conj.comp_continuousOn
        (hv₁'_cont.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hb_pos.le |>.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hb_pos.le).mpr
          (hfu_int.mul_continuousOn (Complex.continuous_conj.comp_continuousOn
            fun (x : ℝ) hx ↦ (hv₁_deriv x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
            isCompact_Icc))
    have h_sub_int := intervalIntegral.integral_sub hint_a hint_b
    rw [h2, h1] at h_sub_int
    have h_alg_int : (fun s ↦
        ((p s : ℂ) * starRingEnd ℂ (v₁' s) * ũ' s + starRingEnd ℂ (f_v s) * ũ s -
          ((p s : ℂ) * ũ' s * starRingEnd ℂ (v₁' s) + f_u s * starRingEnd ℂ (v₁ s)))) =
        (fun s ↦ starRingEnd ℂ (f_v s) * ũ s - f_u s * starRingEnd ℂ (v₁ s)) := by
      ext s; ring
    rw [h_alg_int, hint_eq] at h_sub_int
    linear_combination -h_sub_int

/-- Finite-interval Green's identity on $[0, b]$ ($b \ge 0$) for two graph pairs $(u, w_u)$ and
$(v, w_v)$ of $H_{\max}$. -/
theorem greens_identity_Icc_of_isMaxPair {p q : ℝ → ℝ} {α : SturmLiouville.BoundaryParam}
    {u w_u v w_v : L2HalfLine} {ũ ũ' f_u v₁ v₁' f_v : ℝ → ℂ}
    (hu_ae : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ)))
    (hbc_u : SturmLiouville.satisfiesBCZero α (ũ 0) (ũ' 0))
    (hf_u : ∀ b > 0, IntegrableOn f_u (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * ũ' x - (p 0 : ℂ) * ũ' 0 = ∫ y in (0 : ℝ)..x, f_u y)
    (hw_u : (w_u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_u x - (q x : ℂ) * ũ x)
    (hv_ae : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] v₁)
    (hv₁_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v₁ (v₁' x) (Set.Ici (0 : ℝ)) x)
    (hv₁'_cont : ContinuousOn v₁' (Set.Ici (0 : ℝ)))
    (hbc_v : SturmLiouville.satisfiesBCZero α (v₁ 0) (v₁' 0))
    (hf_v : ∀ b > 0, IntegrableOn f_v (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * v₁' x - (p 0 : ℂ) * v₁' 0 = ∫ y in (0 : ℝ)..x, f_v y)
    (hw_v : (w_v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_v x - (q x : ℂ) * v₁ x)
    {b : ℝ} (hb : 0 ≤ b) :
    (p b : ℂ) * (ũ b * starRingEnd ℂ (v₁' b) - ũ' b * starRingEnd ℂ (v₁ b)) =
      ∫ y in (0 : ℝ)..b,
        (starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
          starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) := by
  have h0 : (p 0 : ℂ) * (ũ 0 * starRingEnd ℂ (v₁' 0) - ũ' 0 * starRingEnd ℂ (v₁ 0)) = 0 := by
    have hdet := SturmLiouville.det_eq_zero_of_satisfiesBCZero hbc_u
      (SturmLiouville.satisfiesBCZero_conj hbc_v)
    have heq : ũ 0 * starRingEnd ℂ (v₁' 0) - ũ' 0 * starRingEnd ℂ (v₁ 0) =
        -(ũ' 0 * starRingEnd ℂ (v₁ 0) - ũ 0 * starRingEnd ℂ (v₁' 0)) := by ring
    rw [heq, hdet, neg_zero, mul_zero]
  have hfull := greens_identity_Icc_with_zero_term hu_ae hũ_deriv hũ'_cont hf_u hw_u
    hv_ae hv₁_deriv hv₁'_cont hf_v hw_v hb
  linear_combination hfull + h0

/-- Asymptotic Green's identity (`\label{eq:qres4}`) for two graph pairs $(u, w_u), (v, w_v) \in
\mathrm{graph}(H_{\max})$:
$$\lim_{x \to \infty} p(x)\bigl(\tilde{u}(x)\overline{\tilde{v}'(x)} -
  \tilde{u}'(x)\overline{\tilde{v}(x)}\bigr) = \langle v, w_u \rangle_{\mathbb{C}} -
  \langle w_v, u \rangle_{\mathbb{C}}.$$ -/
theorem greens_identity_maxOp {p q : ℝ → ℝ} {α : SturmLiouville.BoundaryParam}
    {u w_u v w_v : L2HalfLine} {ũ ũ' f_u v₁ v₁' f_v : ℝ → ℂ}
    (hu_ae : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ)))
    (hbc_u : SturmLiouville.satisfiesBCZero α (ũ 0) (ũ' 0))
    (hf_u : ∀ b > 0, IntegrableOn f_u (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * ũ' x - (p 0 : ℂ) * ũ' 0 = ∫ y in (0 : ℝ)..x, f_u y)
    (hw_u : (w_u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_u x - (q x : ℂ) * ũ x)
    (hv_ae : (v : ℝ → ℂ) =ᵐ[halfLineMeasure] v₁)
    (hv₁_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v₁ (v₁' x) (Set.Ici (0 : ℝ)) x)
    (hv₁'_cont : ContinuousOn v₁' (Set.Ici (0 : ℝ)))
    (hbc_v : SturmLiouville.satisfiesBCZero α (v₁ 0) (v₁' 0))
    (hf_v : ∀ b > 0, IntegrableOn f_v (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * v₁' x - (p 0 : ℂ) * v₁' 0 = ∫ y in (0 : ℝ)..x, f_v y)
    (hw_v : (w_v : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f_v x - (q x : ℂ) * v₁ x) :
    Tendsto (fun x ↦ (p x : ℂ) * (ũ x * starRingEnd ℂ (v₁' x) - ũ' x * starRingEnd ℂ (v₁ x)))
      atTop (𝓝 (⟪v, w_u⟫_ℂ - ⟪w_v, u⟫_ℂ)) := by
  have hint1 : IntegrableOn
      (fun y ↦ starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y) (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp v).star.integrable_mul (Lp.memLp w_u)
  have hint2 : IntegrableOn
      (fun y ↦ starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp w_v).star.integrable_mul (Lp.memLp u)
  have hint : IntegrableOn
      (fun y ↦ starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
        starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y) (Set.Ioi (0 : ℝ)) :=
    hint1.sub hint2
  have htend := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
  have hval : (∫ y in Set.Ioi (0 : ℝ),
      (starRingEnd ℂ ((v : ℝ → ℂ) y) * (w_u : ℝ → ℂ) y -
        starRingEnd ℂ ((w_v : ℝ → ℂ) y) * (u : ℝ → ℂ) y)) = ⟪v, w_u⟫_ℂ - ⟪w_v, u⟫_ℂ := by
    rw [integral_sub hint1 hint2, inner_L2HalfLine_eq_integral v w_u,
      inner_L2HalfLine_eq_integral w_v u]
  rw [hval] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (greens_identity_Icc_of_isMaxPair hu_ae hũ_deriv hũ'_cont hbc_u hf_u hw_u
    hv_ae hv₁_deriv hv₁'_cont hbc_v hf_v hw_v hx).symm

theorem contDiffOn_two_sl_ftc {p : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p (Set.Ici (0 : ℝ)))
    {ũ : ℝ → ℂ} (hũ : ContDiffOn ℝ 2 ũ (Set.Ici (0 : ℝ))) :
    let ũ' := derivWithin ũ (Set.Ici (0 : ℝ))
    let f := derivWithin (fun t ↦ (p t : ℂ) * ũ' t) (Set.Ici (0 : ℝ))
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' t) (Set.Ici (0 : ℝ)) t) ∧
      ContinuousOn ũ' (Set.Ici (0 : ℝ)) ∧
      ContinuousOn f (Set.Ici (0 : ℝ)) ∧
      (∀ b > 0, IntegrableOn f (Set.Icc 0 b) ∧
        ∀ t ∈ Set.Icc 0 b, (p t : ℂ) * ũ' t - (p 0 : ℂ) * ũ' 0 = ∫ s in (0 : ℝ)..t, f s) := by
  intro ũ' f
  have hũ_c1 : ContDiffOn ℝ 1 ũ (Set.Ici (0 : ℝ)) := hũ.of_le one_le_two
  have hũ_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' t) (Set.Ici (0 : ℝ)) t :=
    fun t ht ↦
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hũ_c1).1 t ht).hasDerivWithinAt
  have hũ'_c1 : ContDiffOn ℝ 1 ũ' (Set.Ici (0 : ℝ)) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
      (show ContDiffOn ℝ ((1 : ℕ) + 1) ũ (Set.Ici (0 : ℝ)) from hũ)).2.2
  have hp_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (p t : ℂ)) (Set.Ici (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hp
  have hpũ'_c1 : ContDiffOn ℝ 1 (fun t ↦ (p t : ℂ) * ũ' t) (Set.Ici (0 : ℝ)) := hp_c1.mul hũ'_c1
  have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hpũ'_c1).2
  refine ⟨hũ_deriv, hũ'_c1.continuousOn, hf_cont, fun b _ ↦
    ⟨(hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc, fun t ht ↦ ?_⟩⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hpũ'_c1.continuousOn.mono fun s hs ↦ hs.1)
    (fun s hs ↦
      ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hpũ'_c1).1 s
        (Ioo_subset_Icc_self hs).1).hasDerivWithinAt).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi,
          by change (-1 : ℝ) < s; have hs0 : (0 : ℝ) < s := hs.1; linarith,
          fun z hz ↦ by
            change (0 : ℝ) ≤ z; have hs0 : (0 : ℝ) < s := hs.1
            have hsz : s < z := hz.2; linarith⟩))
    ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
  exact hftc.symm

/-- The minimal pre-operator $H_{00}$ and maximal operator $H_{\max}$ are mutually formal
adjoints: $\langle H_{00} u, v \rangle = \langle u, H_{\max} v \rangle$. -/
theorem isFormalAdjoint_minPreOp_maxOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    (minPreOp hcoeff α).IsFormalAdjoint (maxOp p q α) := by
  intro x y
  have hx := (mem_minPreOp_graph_iff hcoeff α _ _).mp
    ((minPreOp hcoeff α).mem_graph_iff.mpr ⟨x, rfl, rfl⟩)
  have hy := (mem_maxOp_graph_iff p q α _ _).mp
    ((maxOp p q α).mem_graph_iff.mpr ⟨y, rfl, rfl⟩)
  obtain ⟨ũ, R, _, hu_ae, hũ_c2, hbc_u, hsupp, hw_u⟩ := hx
  obtain ⟨v₁, v₁', f_v, hv_ae, hv₁_deriv, hv₁'_cont, hbc_v, hf_v, hw_v⟩ := hy
  obtain ⟨hũ_deriv, hũ'_cont, _, hf_u_prop⟩ := contDiffOn_two_sl_ftc hcoeff.hp_contDiff hũ_c2
  have hlim := greens_identity_maxOp hu_ae hũ_deriv hũ'_cont hbc_u hf_u_prop hw_u
    hv_ae hv₁_deriv hv₁'_cont hbc_v hf_v hw_v
  have hzero : Tendsto
      (fun t ↦ (p t : ℂ) * (ũ t * starRingEnd ℂ (v₁' t) -
        derivWithin ũ (Set.Ici (0 : ℝ)) t * starRingEnd ℂ (v₁ t)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with t ht
    have hcongr : ũ =ᶠ[𝓝[Set.Ici (0 : ℝ)] t] Function.const ℝ (0 : ℂ) :=
      eventually_nhdsWithin_of_eventually_nhds
        ((eventually_gt_nhds ht).mono fun s hs ↦ hsupp s hs.le)
    have hũ'_t : derivWithin ũ (Set.Ici (0 : ℝ)) t = 0 := by
      rw [hcongr.derivWithin_eq (hsupp t ht.le), derivWithin_const]; rfl
    simp [hsupp t ht.le, hũ'_t]
  have heq0 : ⟪(y : L2HalfLine), minPreOp hcoeff α x⟫_ℂ -
      ⟪maxOp p q α y, (x : L2HalfLine)⟫_ℂ = 0 :=
    tendsto_nhds_unique hlim hzero
  have hconj := congrArg (starRingEnd ℂ) (sub_eq_zero.mp heq0)
  simpa only [inner_conj_symm] using hconj

/-- The minimal pre-operator $H_{00}$ is symmetric (formally self-adjoint). -/
theorem isFormalAdjoint_minPreOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    (minPreOp hcoeff α).IsFormalAdjoint (minPreOp hcoeff α) :=
  (isFormalAdjoint_minPreOp_maxOp hcoeff α).mono le_rfl (minPreOp_le_maxOp hcoeff α)

private lemma mem_minPreOp_domain_of_contDiff_tsupport_Ioo {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : tsupport ψ ⊆ Set.Ioo a b) :
    ∃ (hu : MemLp (fun x : ℝ ↦ (ψ x : ℂ)) 2 halfLineMeasure),
      toL2HalfLine hu ∈ (minPreOp hcoeff α).domain := by
  let ũ : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
  have hũ_c2 : ContDiff ℝ 2 ũ :=
    Complex.ofRealCLM.contDiff.comp (hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hψ_zero_out : ∀ x, x ∉ Set.Ioo a b → ψ x = 0 :=
    fun x hx ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψ_supp hm)).eq_of_nhds
  have hũ_near_zero : ũ =ᶠ[𝓝 (0 : ℝ)] Function.const ℝ (0 : ℂ) :=
    (eventually_lt_nhds ha).mono fun x hx ↦ by
      simp [ũ, hψ_zero_out x fun hm ↦ not_lt.mpr hx.le hm.1]
  have hũ0 : ũ 0 = 0 := hũ_near_zero.eq_of_nhds
  have hũ'0 : derivWithin ũ (Set.Ici (0 : ℝ)) 0 = 0 := by
    rw [(hũ_near_zero.filter_mono nhdsWithin_le_nhds).derivWithin_eq hũ0, derivWithin_const]; rfl
  have hũ_supp_b : ∀ x, b ≤ x → ũ x = 0 := fun x hx ↦ by
    simp [ũ, hψ_zero_out x fun hm ↦ not_lt.mpr hx hm.2]
  let w_fn : ℝ → ℂ := fun x ↦
    -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
      (q x : ℂ) * ũ x
  obtain ⟨_, _, hf_cont, _⟩ := contDiffOn_two_sl_ftc hcoeff.hp_contDiff hũ_c2.contDiffOn
  have hw_cont : ContinuousOn w_fn (Set.Ici (0 : ℝ)) :=
    hf_cont.neg.sub ((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).mul
      hũ_c2.continuous.continuousOn)
  have hw_zero_b : ∀ x, b < x → w_fn x = 0 := fun x hx ↦ by
    have hnear : (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝 x]
        Function.const ℝ (0 : ℂ) :=
      (eventually_gt_nhds hx).mono fun t ht ↦ by
        have hnear_t : ũ =ᶠ[𝓝 t] Function.const ℝ (0 : ℂ) :=
          (eventually_gt_nhds ht).mono fun s hs ↦ hũ_supp_b s hs.le
        have hd : derivWithin ũ (Set.Ici (0 : ℝ)) t = 0 := by
          rw [(hnear_t.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hũ_supp_b t ht.le),
            derivWithin_const]; rfl
        simp [hd]
    have hd2 : derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t)
        (Set.Ici (0 : ℝ)) x = 0 := by
      rw [(hnear.filter_mono nhdsWithin_le_nhds).derivWithin_eq hnear.eq_of_nhds,
        derivWithin_const]; rfl
    simp [w_fn, hd2, hũ_supp_b x hx.le]
  have hb_pos : 0 < b := ha.trans hab
  have hu_int : IntegrableOn (fun x ↦ ‖ũ x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb_pos.le]
    refine IntegrableOn.union
      ((hũ_c2.continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
        (fun x hx ↦ by simp [hũ_supp_b x hx.out.le]) measurableSet_Ioi)
  have hw_int : IntegrableOn (fun x ↦ ‖w_fn x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb_pos.le]
    refine IntegrableOn.union
      (((hw_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
        (fun x hx ↦ by simp [hw_zero_b x hx.out]) measurableSet_Ioi)
  have hu_mem := memLp2_of_continuousOn_integrableOn_norm_sq hũ_c2.continuous.continuousOn hu_int
  have hw_mem := memLp2_of_continuousOn_integrableOn_norm_sq hw_cont hw_int
  refine ⟨hu_mem, ?_⟩
  have hpair : IsPreMinPair p q α (toL2HalfLine hu_mem) (toL2HalfLine hw_mem) :=
    ⟨ũ, b, hb_pos, coeFn_toL2HalfLine_ae hu_mem, hũ_c2.contDiffOn,
      by rw [hũ0, hũ'0]; exact SturmLiouville.satisfiesBCZero_zero α, hũ_supp_b,
      coeFn_toL2HalfLine_ae hw_mem⟩
  obtain ⟨z, hz1, _⟩ := (minPreOp hcoeff α).mem_graph_iff.mp
    ((mem_minPreOp_graph_iff hcoeff α _ _).mpr hpair)
  dsimp only at hz1; rw [← hz1]; exact z.property

theorem ae_eq_zero_Ioc_of_forall_tsupport_Ioo_integral_eq_zero {f : ℝ → ℂ} {B : ℝ}
    (hB : 0 < B) (hf_loc : IntegrableOn f (Set.Icc (0 : ℝ) B))
    (h_orth : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ B → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Set.Ioo a b →
        ∫ x in (0 : ℝ)..B, (ψ x : ℂ) * f x = 0) :
    f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) B)] 0 := by
  have h_ioo : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ B → ∫ x in Set.Ioo a b, f x = 0 := by
    intro a b ha hab hbB
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - a))
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n + N + 1 : ℕ) : ℝ)
    have hex : ∀ n : ℕ, ∃ ψ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Set.range ψ ⊆ Set.Icc 0 1 ∧
        Set.Icc (a + δ n) (b - δ n) ⊆ interior (ψ ⁻¹' {1}) ∧
        tsupport ψ ⊆ Set.Ioo a b := fun n ↦ by
      have hδn : 0 < δ n := by simp only [δ]; positivity
      obtain ⟨ψ, h1, h2, h3, _, h5⟩ := isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo
        (fun x (hx : x ∈ Set.Icc (a + δ n) (b - δ n)) ↦
          (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Set.Ioo a b))
      exact ⟨ψ, h1, h2, h3, h5⟩
    choose ψ hψ_sm hψ_rng hψ_one hψ_supp using hex
    have hsub_B : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) B :=
      fun x hx ↦ ⟨(ha.trans hx.1).le, hx.2.le.trans hbB⟩
    have hsub_0 : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) B :=
      fun x hx ↦ ⟨ha.trans hx.1, hx.2.le.trans hbB⟩
    have hint_ioo : IntegrableOn f (Set.Ioo a b) := hf_loc.mono_set hsub_B
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_0] at hint_ioo
    have hint_dom : Integrable (Set.indicator (Set.Ioo a b) fun x ↦ ‖f x‖)
        (volume.restrict (Set.Ioc (0 : ℝ) B)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint_ioo.norm
    have h_lim : Tendsto (fun n ↦ ∫ x in Set.Ioc (0 : ℝ) B, (ψ n x : ℂ) * f x)
        atTop (𝓝 (∫ x in Set.Ioc (0 : ℝ) B, (Set.Ioo a b).indicator f x)) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hint_dom
        (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · refine ((Complex.continuous_ofReal.comp (hψ_sm n).continuous).aestronglyMeasurable.mul
          ((integrable_indicator_iff measurableSet_Ioo).mpr hint_ioo).aestronglyMeasurable).congr
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Set.Ioo a b
        · simp [hx]
        · have h0 : ψ n x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψ_supp n hm)).eq_of_nhds
          simp [h0]
      · by_cases hx : x ∈ Set.Ioo a b
        · have h01 := hψ_rng n (Set.mem_range_self x)
          rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1]
          exact mul_le_of_le_one_left (norm_nonneg _) h01.2
        · have h0 : ψ n x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψ_supp n hm)).eq_of_nhds
          simp [h0, hx]
      · by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx]
          obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / (x - a)) (1 / (b - x)))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop M] with n hn
          have hge : (M : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show M ≤ n + N + 1 by omega)
          have hpos_n : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
          have h1 : δ n ≤ x - a := by
            have hlt : 1 / (x - a) < ((n + N + 1 : ℕ) : ℝ) :=
              ((le_max_left _ _).trans_lt hM).trans_le hge
            rw [div_lt_iff₀ (sub_pos.mpr hx.1)] at hlt
            simp only [δ]; rw [div_le_iff₀ hpos_n]; linarith
          have h2 : δ n ≤ b - x := by
            have hlt : 1 / (b - x) < ((n + N + 1 : ℕ) : ℝ) :=
              ((le_max_right _ _).trans_lt hM).trans_le hge
            rw [div_lt_iff₀ (sub_pos.mpr hx.2)] at hlt
            simp only [δ]; rw [div_le_iff₀ hpos_n]; linarith
          have hψ1 : ψ n x = 1 := interior_subset (hψ_one n ⟨by linarith, by linarith⟩)
          simp [hψ1]
        · have h0 : ∀ n, ψ n x = 0 := fun n ↦
            (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hψ_supp n hm)).eq_of_nhds
          simp [hx, h0]
    have h_zero_seq : (fun n ↦ ∫ x in Set.Ioc (0 : ℝ) B, (ψ n x : ℂ) * f x) = 0 := by
      ext n
      rw [← intervalIntegral.integral_of_le hB.le]
      exact h_orth ha hab hbB (hψ_sm n) (hψ_supp n)
    rw [h_zero_seq] at h_lim
    have heq := tendsto_nhds_unique h_lim tendsto_const_nhds
    rwa [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_0] at heq
  have h_ioc : ∀ b, 0 < b → b ≤ B → ∫ x in (0 : ℝ)..b, f x = 0 := by
    intro b hb hbB
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
    let a : ℕ → ℝ := fun n ↦ 1 / ((n + N + 1 : ℕ) : ℝ)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ by simp only [a]; positivity
    have ha_lt : ∀ n, a n < b := fun n ↦ by
      have hlt : 1 / b < ((n + N + 1 : ℕ) : ℝ) :=
        hN.trans (by exact_mod_cast (show N < n + N + 1 by omega))
      rw [div_lt_iff₀ hb] at hlt
      simp only [a]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hf_b : IntegrableOn f (Set.Ioc (0 : ℝ) b) :=
      (hf_loc.mono_set (Set.Icc_subset_Icc_right hbB)).mono_set Ioc_subset_Icc_self
    have h_lim : Tendsto
        (fun n ↦ ∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioo (a n) b).indicator f x)
        atTop (𝓝 (∫ x in Set.Ioc (0 : ℝ) b, f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ hf_b.aestronglyMeasurable.indicator measurableSet_Ioo)
        hf_b.norm
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Set.Ioo (a n) b <;> simp [hx]) ?_
      have hne_b : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) b), x ≠ b := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hx _; exact hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with x hx hxb_ne
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with n hn
      have hlt : 1 / x < ((n + N + 1 : ℕ) : ℝ) :=
        hM.trans_le (by exact_mod_cast (show M ≤ n + N + 1 by omega))
      rw [div_lt_iff₀ hx.1] at hlt
      have hax : a n < x := by simp only [a]; rw [div_lt_iff₀ (by positivity)]; linarith
      rw [Set.indicator_of_mem (show x ∈ Set.Ioo (a n) b from ⟨hax, lt_of_le_of_ne hx.2 hxb_ne⟩)]
    have h_zero_seq :
        (fun n ↦ ∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioo (a n) b).indicator f x) = 0 := by
      ext n
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioc_self.trans
          (Set.Ioc_subset_Ioc_left (ha_pos n).le))]
      exact h_ioo (ha_pos n) (ha_lt n) hbB
    rw [h_zero_seq] at h_lim
    rw [intervalIntegral.integral_of_le hb.le]
    exact tendsto_nhds_unique h_lim tendsto_const_nhds
  let g : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) B) f
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hf_loc.mono_set Ioc_subset_Icc_self)
  have hg_univ : ∫ x, g x = 0 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hB.le]
    exact h_ioc B hB le_rfl
  have hg_ae : g =ᵐ[volume] 0 :=
    hg_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦
      TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl (borel_eq_generateFrom_Iic ℝ)
        isPiSystem_Iic hg_int hg_univ (by
          rintro _ ⟨a, rfl⟩
          have h_inter : Set.Iic a ∩ Set.Ioc (0 : ℝ) B = Set.Ioc (0 : ℝ) (min a B) := by
            ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; grind
          rw [setIntegral_indicator measurableSet_Ioc, h_inter]
          by_cases ha : 0 ≤ a
          · have hab : 0 ≤ min a B := le_min ha hB.le
            rw [← intervalIntegral.integral_of_le hab]
            rcases hab.eq_or_lt with h0 | hpos
            · rw [← h0, intervalIntegral.integral_same]
            · exact h_ioc (min a B) hpos (min_le_right a B)
          · rw [Set.Ioc_eq_empty_of_le (by linarith [min_le_left a B]), setIntegral_empty])
        s hs
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hg_ae] with x hx hxm
  dsimp only [g, Pi.zero_apply] at hx
  rwa [Set.indicator_of_mem hxm] at hx

private lemma eq_zero_of_forall_tsupport_Ioo_integral_eq_zero {f : ℝ → ℂ}
    (hf_loc : ∀ b > 0, IntegrableOn f (Set.Icc (0 : ℝ) b))
    (h_orth : ∀ {a b : ℝ}, 0 < a → a < b → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Set.Ioo a b →
        ∫ x in Set.Ioi (0 : ℝ), (ψ x : ℂ) * f x = 0) :
    f =ᵐ[halfLineMeasure] 0 := by
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hx0 ↦ ?_, fun ⟨n, hx0, _⟩ ↦ hx0⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx0, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
  change f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0
  rw [Filter.EventuallyEq, hunion, ae_restrict_iUnion_iff]
  intro n
  let B : ℝ := ((n + 1 : ℕ) : ℝ)
  have hB : 0 < B := by positivity
  refine ae_eq_zero_Ioc_of_forall_tsupport_Ioo_integral_eq_zero hB (hf_loc B hB)
    fun {a b} ha hab hbB {ψ} hψ hsupp ↦ ?_
  have hψ_out : ∀ x, x ∉ Set.Ioo a b → ψ x = 0 :=
    fun x hx ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hsupp hm)).eq_of_nhds
  have hint_ioi : IntegrableOn (fun x ↦ (ψ x : ℂ) * f x) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB.le]
    refine IntegrableOn.union
      (((hf_loc B hB).mono_set Ioc_subset_Icc_self).continuousOn_mul_of_subset
        (Complex.continuous_ofReal.comp hψ.continuous).continuousOn
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self |>.congr_fun
        (fun _ _ ↦ rfl) measurableSet_Ioc)
      ((integrableOn_zero (μ := volume) (s := Set.Ioi B)).congr_fun
        (fun x hx ↦ by
          have hnot : x ∉ Set.Ioo a b := fun hm ↦ not_lt.mpr (hbB.trans hx.out.le) hm.2
          simp [hψ_out x hnot]) measurableSet_Ioi)
  have h_split : (∫ x in Set.Ioi (0 : ℝ), (ψ x : ℂ) * f x) =
      ∫ x in (0 : ℝ)..B, (ψ x : ℂ) * f x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_ioi.mono_set Ioc_subset_Ioi_self) (hint_ioi.mono_set (Ioi_subset_Ioi hB.le)),
      intervalIntegral.integral_of_le hB.le]
    have h0 : ∫ x in Set.Ioi B, (ψ x : ℂ) * f x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hnot : x ∉ Set.Ioo a b := fun hm ↦ not_lt.mpr (hbB.trans hx.out.le) hm.2
        simp [hψ_out x hnot]
    rw [h0, add_zero]
  rw [← h_split]
  exact h_orth ha hab hψ hsupp

/-- The domain $\mathcal{D}(H_{00})$ of the minimal pre-operator is dense in $L^2(\mathbb{R}_+)$.
-/
theorem dense_minPreOp_domain {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    Dense ((minPreOp hcoeff α).domain : Set L2HalfLine) := by
  let K : Submodule ℂ L2HalfLine := (minPreOp hcoeff α).domain
  have horth : K.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    rw [Submodule.mem_orthogonal] at hh
    have hf_loc : ∀ b > 0, IntegrableOn (h : ℝ → ℂ) (Set.Icc (0 : ℝ) b) := fun b hb ↦ by
      have h1 : IntegrableOn (h : ℝ → ℂ) (Set.Ioc (0 : ℝ) b) := by
        have hmem : MemLp (h : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (0 : ℝ) b)) :=
          (Lp.memLp h).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        exact hmem.integrable one_le_two
      rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    have hae : (h : ℝ → ℂ) =ᵐ[halfLineMeasure] 0 := by
      refine eq_zero_of_forall_tsupport_Ioo_integral_eq_zero hf_loc
        fun {a b} ha hab {ψ} hψ hsupp ↦ ?_
      obtain ⟨hu_mem, hu_dom⟩ :=
        mem_minPreOp_domain_of_contDiff_tsupport_Ioo hcoeff α ha hab hψ hsupp
      have h0 : ⟪toL2HalfLine hu_mem, h⟫_ℂ = 0 :=
        hh (toL2HalfLine hu_mem) (K.le_topologicalClosure hu_dom)
      rw [inner_L2HalfLine_eq_integral] at h0
      have hcongr : ∫ x in Set.Ioi (0 : ℝ),
          starRingEnd ℂ ((toL2HalfLine hu_mem : ℝ → ℂ) x) * (h : ℝ → ℂ) x =
          ∫ x in Set.Ioi (0 : ℝ), (ψ x : ℂ) * (h : ℝ → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_toL2HalfLine_ae hu_mem] with x hx
        rw [hx]
        simp [Complex.conj_ofReal]
      rwa [hcongr] at h0
    ext1
    exact hae.trans (Lp.coeFn_zero ℂ 2 halfLineMeasure).symm
  have htop : K.topologicalClosure = ⊤ := (Submodule.orthogonal_eq_bot_iff).mp horth
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

/-- The minimal pre-operator $H_{00}$ is closable in $L^2(\mathbb{R}_+)$. -/
theorem isClosable_minPreOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    (minPreOp hcoeff α).IsClosable :=
  (isFormalAdjoint_minPreOp hcoeff α).isClosable (dense_minPreOp_domain hcoeff α)

/-- The minimal closed operator $H_{\min} = \overline{H_{00}}$ is symmetric. -/
theorem isFormalAdjoint_minOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    (minOp hcoeff α).IsFormalAdjoint (minOp hcoeff α) :=
  (isFormalAdjoint_minPreOp hcoeff α).closure

/-- The minimal closed operator $H_{\min}$ and maximal operator $H_{\max}$ are mutually formal
adjoints. -/
theorem isFormalAdjoint_minOp_maxOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    (minOp hcoeff α).IsFormalAdjoint (maxOp p q α) :=
  (isFormalAdjoint_minPreOp_maxOp hcoeff α).closure.mono le_rfl (maxOp p q α).le_closure


end Papers.arxiv_2106_04196
