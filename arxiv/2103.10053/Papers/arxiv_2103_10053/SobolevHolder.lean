module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# One-Dimensional Sobolev–Hölder Embedding and $s^{-1/2}$ Integrability

This module provides two analytical estimates used in Section 4 (`Proposition 4.1(3)`,
`ConjugationProp4Jump`, and `Proposition 4.1(6)`, `ConjugationDbar`) of Lin Deng and
Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with weighted Sobolev initial data"*
(`arXiv:2103.10053v1`):

1. `Papers.arxiv_2103_10053.norm_sub_le_of_memWeightedH11_continuousOn`: the 1D Sobolev
   embedding $H^{1,1}(\mathbb{R}) \cap C^0([a, b]) \hookrightarrow C^{0, 1/2}([a, b])$, showing
   that any continuous function on $[a, b]$ belonging to $H^{1,1}(\mathbb{R})$ is
   $1/2$-Hölder continuous on $[a, b]$.
2. `Papers.arxiv_2103_10053.abs_rpow_neg_half_intervalIntegrable`: interval integrability of
   $s \mapsto (\sqrt{s})^{-1}$ on $[0, \delta]$ for $\delta \ge 0$ together with its exact
   integral $2\sqrt{\delta}$.
-/

public section

namespace Papers.arxiv_2103_10053

open MeasureTheory Set

/-- One-dimensional Sobolev–Hölder embedding $H^{1,1}(\mathbb{R}) \cap C^0([a, b])
\hookrightarrow C^{0, 1/2}([a, b])$: any function in `MemWeightedH11` that is continuous on
$[a, b]$ satisfies $\|f(x) - f(y)\| \le C \sqrt{|x - y|}$ on $[a, b]$. -/
theorem norm_sub_le_of_memWeightedH11_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} (_hab : a ≤ b)
    (hf_h11 : MemWeightedH11 f) (hf_cont : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ C * Real.sqrt |x - y| := by
  rcases hf_h11.exists_weakDeriv with ⟨f', hf'_lp, hwf⟩
  have hf'2_int : Integrable (fun s : ℝ ↦ ‖f' s‖ ^ 2) volume := by
    simpa using hf'_lp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  let B : ℝ := ∫ s : ℝ, ‖f' s‖ ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun s ↦ sq_nonneg _
  let C : ℝ := Real.sqrt (B + 1)
  refine ⟨C, Real.sqrt_nonneg _, fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy_ne
  · simp
  have h_ord : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v →
      ‖f v - f u‖ ≤ C * Real.sqrt (v - u) := by
    intro u v hu hv huv
    let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo u v, isOpen_Ioo⟩
    have hwf_uv : TauCeti.HasWeakLineDerivOn volume Ω f f' (1 : ℝ) := hwf.mono (by simp)
    have hfin : IsFiniteMeasure (volume.restrict (Ioo u v)) := by
      rw [isFiniteMeasure_restrict, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hf'_Ioo : IntegrableOn f' (Ioo u v) volume :=
      (hf'_lp.restrict (Ioo u v)).integrable (by norm_num)
    have hf_cont_uv : ContinuousOn f (Icc u v) :=
      hf_cont.mono fun z hz ↦ ⟨le_trans hu.1 hz.1, le_trans hz.2 hv.2⟩
    have hae : f =ᵐ[volume.restrict (Ioo u v)] f := Filter.EventuallyEq.rfl
    have hftc : ∫ s in u..v, f' s = f v - f u :=
      hwf_uv.integral_eq_sub hf'_Ioo hf_cont_uv hae ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩
    have hnorm_int : ‖f v - f u‖ ≤ ∫ s in u..v, ‖f' s‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm huv.le
    have hf'_norm_int : IntervalIntegrable (fun s : ℝ ↦ ‖f' s‖) volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le]
      have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc u v)) := by
        rw [isFiniteMeasure_restrict, Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      exact (hf'_lp.restrict (Ioc u v)).integrable (by norm_num) |>.norm
    have hf'2_int_uv : IntervalIntegrable (fun s : ℝ ↦ ‖f' s‖ ^ 2) volume u v :=
      hf'2_int.intervalIntegrable
    let t : ℝ := Real.sqrt ((v - u) / (B + 1))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr huv) (by linarith))
    have ht_sq : t ^ 2 = (v - u) / (B + 1) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr huv.le) (by linarith))
    have hamgm : ∀ s : ℝ, ‖f' s‖ ≤ 1 / (2 * t) + (t / 2) * ‖f' s‖ ^ 2 := by
      intro s
      have hsq : 0 ≤ (1 - t * ‖f' s‖) ^ 2 := sq_nonneg _
      have h2t : (2 * t) * ‖f' s‖ ≤ 1 + t ^ 2 * ‖f' s‖ ^ 2 := by nlinarith
      have hmul : (2 * t) * ‖f' s‖ ≤ (2 * t) * (1 / (2 * t) + (t / 2) * ‖f' s‖ ^ 2) := by
        calc
          (2 * t) * ‖f' s‖ ≤ 1 + t ^ 2 * ‖f' s‖ ^ 2 := h2t
          _ = (2 * t) * (1 / (2 * t) + (t / 2) * ‖f' s‖ ^ 2) := by
              field_simp [ht_pos.ne']
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ 1 / (2 * t)) volume u v :=
      intervalIntegrable_const
    have hsq_int : IntervalIntegrable (fun s : ℝ ↦ (t / 2) * ‖f' s‖ ^ 2) volume u v :=
      hf'2_int_uv.const_mul (t / 2)
    have hmono : ∫ s in u..v, ‖f' s‖ ≤
        ∫ s in u..v, (1 / (2 * t) + (t / 2) * ‖f' s‖ ^ 2) :=
      intervalIntegral.integral_mono huv.le hf'_norm_int (hconst_int.add hsq_int) hamgm
    have hsplit : ∫ s in u..v, (1 / (2 * t) + (t / 2) * ‖f' s‖ ^ 2) =
        (v - u) / (2 * t) + (t / 2) * ∫ s in u..v, ‖f' s‖ ^ 2 := by
      rw [intervalIntegral.integral_add hconst_int hsq_int, intervalIntegral.integral_const,
        smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    have hB_bound : ∫ s in u..v, ‖f' s‖ ^ 2 ≤ B := by
      rw [intervalIntegral.integral_of_le huv.le]
      exact setIntegral_le_integral hf'2_int (Filter.Eventually.of_forall fun s ↦ sq_nonneg _)
    have hB_le : (v - u) / (2 * t) + (t / 2) * ∫ s in u..v, ‖f' s‖ ^ 2 ≤
        (v - u) / (2 * t) + (t / 2) * (B + 1) := by
      have h1 : (t / 2) * ∫ s in u..v, ‖f' s‖ ^ 2 ≤ (t / 2) * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have heq_main : (v - u) / (2 * t) + (t / 2) * (B + 1) = C * Real.sqrt (v - u) := by
      have hB1_pos : 0 < B + 1 := by linarith
      have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr huv.le
      have ht_mul : t * Real.sqrt (B + 1) = Real.sqrt (v - u) := by
        dsimp [t]
        rw [Real.sqrt_div hvu_nn]
        field_simp [(Real.sqrt_pos.mpr hB1_pos).ne']
      have hsq_C : t * (B + 1) = C * Real.sqrt (v - u) := by
        calc
          t * (B + 1) = t * (Real.sqrt (B + 1) * Real.sqrt (B + 1)) := by
              rw [Real.mul_self_sqrt hB1_pos.le]
          _ = Real.sqrt (B + 1) * (t * Real.sqrt (B + 1)) := by ring
          _ = C * Real.sqrt (v - u) := by rw [ht_mul]
      have hfirst : (v - u) / (2 * t) = (t / 2) * (B + 1) := by
        have hvu_eq : v - u = t ^ 2 * (B + 1) := by
          rw [ht_sq]
          field_simp [hB1_pos.ne']
        rw [hvu_eq]
        field_simp [ht_pos.ne']
      linarith
    linarith [hnorm_int, hmono, hsplit, hB_le, heq_main]
  rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
  · rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact h_ord hx hy hlt
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact h_ord hy hx hgt

/-- Specialization of `norm_sub_le_of_memWeightedH11_continuousOn` to complex-valued
functions $r : \mathbb{R} \to \mathbb{C}$ on $[-\lambda_0, \lambda_0]$ ($\lambda_0 \ge 0$). -/
theorem reflection_halfHolder_of_memWeightedH11 {r : ℝ → ℂ} {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hr_h11 : MemWeightedH11 r) (hr_cont : ContinuousOn r (Icc (-lam0) lam0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc (-lam0) lam0, ∀ y ∈ Icc (-lam0) lam0, ‖r x - r y‖ ≤ C * Real.sqrt |x - y| :=
  norm_sub_le_of_memWeightedH11_continuousOn (by linarith) hr_h11 hr_cont

/-- Interval integrability of $s \mapsto (\sqrt{s})^{-1}$ on $[0, \delta]$ for $\delta \ge 0$,
with exact integral $\int_0^\delta (\sqrt{s})^{-1}\,ds = 2\sqrt{\delta}$. -/
theorem abs_rpow_neg_half_intervalIntegrable {δ : ℝ} (hδ : 0 ≤ δ) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt s)⁻¹) volume 0 δ ∧
      (∫ s in (0 : ℝ)..δ, (Real.sqrt s)⁻¹) = 2 * Real.sqrt δ := by
  have heq_pt : ∀ s : ℝ, 0 ≤ s → s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := fun s hs ↦ by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs]
  have heq : (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) =ᵐ[volume.restrict (Ioc 0 δ)]
      fun s : ℝ ↦ (Real.sqrt s)⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ heq_pt s hs.1.le
  have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hint : IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt s)⁻¹) volume 0 δ := by
    refine hrpow_int.congr_ae ?_
    rwa [Set.uIoc_of_le hδ]
  refine ⟨hint, ?_⟩
  have hint_eq : ∫ s in (0 : ℝ)..δ, (Real.sqrt s)⁻¹ =
      ∫ s in (0 : ℝ)..δ, s ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hδ] at hs
    exact (heq_pt s hs.1).symm
  rw [hint_eq, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by norm_num
  have h1 : (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 := by norm_num
  rw [h0, sub_zero, h1, ← Real.sqrt_eq_rpow]
  ring

end Papers.arxiv_2103_10053
