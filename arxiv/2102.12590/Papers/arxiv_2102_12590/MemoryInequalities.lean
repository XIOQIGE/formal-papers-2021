module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2102_12590.Coercivity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Memory Cauchy–Schwarz, Fractional Hölder, and Weighted Jensen Inequalities

This module formalizes the remaining integral inequalities from Section 2 of `arXiv:2102.12590v1`:
1. **Lemma 2.3** (`\label{l3s2}`, `main.tex:447-449`): `L²` memory Cauchy–Schwarz and Poincaré
   estimates (`norm_intervalIntegral_memory_sq_le`,
   `norm_intervalIntegral_kernel_h1ValL_sq_le`, `exists_memory_poincare_bound`).
2. **Fractional Memory Hölder Inequality** (`main.tex:450-455, 838-858`), the shared analytical
   core of Lemmas 2.4 (`\label{l4s2}`) and 5.2 (`\label{l6s2}`).
3. **Lemma 2.5** (`\label{l8s2}`, `main.tex:466-469`): weighted integral Jensen's inequality for
   arbitrary concave functions and its `y ↦ y^{1 / p}` (`p > 1`) specialization.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-! ### 1. Lemma 2.3 (`\label{l3s2}`): Memory Cauchy–Schwarz and Poincaré Bounds -/

/-- Direct `L²` Cauchy–Schwarz memory bound for any nonnegative integrable kernel `K`. -/
theorem norm_intervalIntegral_memory_sq_le {L : ℝ} {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_int : IntervalIntegrable K volume 0 t)
    {u : ℝ → SpaceL2 L} (hu_cont : ContinuousOn u (Icc 0 t)) :
    ‖∫ s in (0 : ℝ)..t, K (t - s) • (u t - u s)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..t, K s) * memoryConv K u t := by
  have hKt_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hK_int.comp_sub_left t).symm
  let w : ℝ → SpaceL2 L := fun s ↦ u t - u s
  have hw_cont : ContinuousOn w (Icc 0 t) := continuousOn_const.sub hu_cont
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hKn_int : IntervalIntegrable (fun s ↦ K (t - s) * ‖w s‖) volume 0 t :=
    (hKt_int.smul_continuousOn (huc ▸ hw_cont.norm)).congr fun _ _ ↦ smul_eq_mul _ _
  have hKn2_int : IntervalIntegrable (fun s ↦ K (t - s) * ‖w s‖ ^ 2) volume 0 t :=
    (hKt_int.smul_continuousOn (huc ▸ hw_cont.norm.pow 2)).congr fun _ _ ↦ by
      simp [smul_eq_mul]
  have hKt_nn : ∀ s ∈ Icc 0 t, 0 ≤ K (t - s) := fun s hs ↦
    hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, K (t - s) • w s‖ ≤ ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖ :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [huc] at hs; rw [norm_smul, Real.norm_of_nonneg (hKt_nn s hs)])
  let A := ∫ s in (0 : ℝ)..t, K (t - s)
  let B := ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖
  let C := ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖ ^ 2
  have hA_eq : A = ∫ s in (0 : ℝ)..t, K s := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) K t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg ht hKt_nn
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (norm_nonneg _)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := fun r ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, K (t - s) * (‖w s‖ - r) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (sq_nonneg _)
    have hexp : (fun s ↦ K (t - s) * (‖w s‖ - r) ^ 2) =
        fun s ↦ (K (t - s) * ‖w s‖ ^ 2 - (2 * r) * (K (t - s) * ‖w s‖)) + r ^ 2 * K (t - s) :=
      funext fun _ ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hKn2_int.sub (hKn_int.const_mul (2 * r)))
      (hKt_int.const_mul (r ^ 2)), intervalIntegral.integral_sub hKn2_int
      (hKn_int.const_mul (2 * r)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hB0 : B = 0 := by
        by_contra hB_ne
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
        have hq := hquad ((C + 1) / (2 * B)); rw [← hA0] at hq
        have hc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [ne_of_gt hB_pos]
        linarith
      rw [hB0, ← hA0]; simp
    · have hmul := mul_le_mul_of_nonneg_left (hquad (B / A)) hA_nn
      have hsimp : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
        field_simp [ne_of_gt hA_pos]; ring
      linarith
  rw [← hA_eq, memoryConv_def]; exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- `L²` Cauchy–Schwarz memory bound for `u ∈ L²(0, t; L²(0, L))` and continuous nonnegative `K`. -/
theorem norm_intervalIntegral_memory_sq_le_of_memLp {L : ℝ} {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_cont : ContinuousOn K (Icc 0 t))
    {u : ℝ → SpaceL2 L} (hu_mem : MemLp u 2 (volume.restrict (Icc 0 t))) :
    ‖∫ s in (0 : ℝ)..t, K (t - s) • (u t - u s)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..t, K s) * memoryConv K u t := by
  let μt : Measure ℝ := volume.restrict (Icc 0 t)
  let _ : IsFiniteMeasure μt := Real.isFiniteMeasure_restrict_Icc 0 t
  let w : ℝ → SpaceL2 L := fun s ↦ u t - u s
  have hw_mem : MemLp w 2 μt := (memLp_const (u t)).sub hu_mem
  have hwn_int : Integrable (fun s ↦ ‖w s‖) μt := (hw_mem.integrable one_le_two).norm
  have hwn2_int : Integrable (fun s ↦ ‖w s‖ ^ 2) μt := hw_mem.norm.integrable_sq
  have hKt_cont : ContinuousOn (fun s ↦ K (t - s)) (Icc 0 t) :=
    hK_cont.comp (continuousOn_const.sub continuousOn_id)
      fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hKt_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t :=
    hKt_cont.intervalIntegrable_of_Icc ht
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKt_cont
  have hKt_top : MemLp (fun s ↦ K (t - s)) ⊤ μt :=
    memLp_top_of_bound (hKt_cont.aestronglyMeasurable measurableSet_Icc) MK
      (ae_restrict_of_forall_mem measurableSet_Icc hMK)
  have hKn_int : IntervalIntegrable (fun s ↦ K (t - s) * ‖w s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (IntegrableOn.mono_set (hwn_int.smul_of_top_right hKt_top) Ioc_subset_Icc_self)
  have hKn2_int : IntervalIntegrable (fun s ↦ K (t - s) * ‖w s‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (IntegrableOn.mono_set (hwn2_int.smul_of_top_right hKt_top) Ioc_subset_Icc_self)
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hKt_nn : ∀ s ∈ Icc 0 t, 0 ≤ K (t - s) := fun s hs ↦
    hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, K (t - s) • w s‖ ≤ ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖ :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [huc] at hs; rw [norm_smul, Real.norm_of_nonneg (hKt_nn s hs)])
  let A := ∫ s in (0 : ℝ)..t, K (t - s)
  let B := ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖
  let C := ∫ s in (0 : ℝ)..t, K (t - s) * ‖w s‖ ^ 2
  have hA_eq : A = ∫ s in (0 : ℝ)..t, K s := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) K t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg ht hKt_nn
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (norm_nonneg _)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := fun r ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, K (t - s) * (‖w s‖ - r) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hKt_nn s hs) (sq_nonneg _)
    have hexp : (fun s ↦ K (t - s) * (‖w s‖ - r) ^ 2) =
        fun s ↦ (K (t - s) * ‖w s‖ ^ 2 - (2 * r) * (K (t - s) * ‖w s‖)) + r ^ 2 * K (t - s) :=
      funext fun _ ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hKn2_int.sub (hKn_int.const_mul (2 * r)))
      (hKt_int.const_mul (r ^ 2)), intervalIntegral.integral_sub hKn2_int
      (hKn_int.const_mul (2 * r)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hB0 : B = 0 := by
        by_contra hB_ne
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
        have hq := hquad ((C + 1) / (2 * B)); rw [← hA0] at hq
        have hc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [ne_of_gt hB_pos]
        linarith
      rw [hB0, ← hA0]; simp
    · have hmul := mul_le_mul_of_nonneg_left (hquad (B / A)) hA_nn
      have hsimp : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
        field_simp [ne_of_gt hA_pos]; ring
      linarith
  rw [← hA_eq, memoryConv_def]; exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

private lemma memory_h1_poincare_step_of_memLp {L : ℝ} {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_cont : ContinuousOn K (Icc 0 t))
    {v : ℝ → SpaceH1 L} (hv_memLp : MemLp v 2 (volume.restrict (Icc 0 t)))
    (hpoinc : ∀ s ∈ Icc 0 t,
      ‖h1ValL L (v t - v s)‖ ^ 2 ≤ poincareConst L * ‖h1DerivL L (v t - v s)‖ ^ 2) :
    ‖∫ s in (0 : ℝ)..t, K (t - s) • (h1ValL L (v t) - h1ValL L (v s))‖ ^ 2 ≤
      poincareConst L * (∫ s in (0 : ℝ)..t, K s) * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
  let μt : Measure ℝ := volume.restrict (Icc 0 t)
  let _ : IsFiniteMeasure μt := Real.isFiniteMeasure_restrict_Icc 0 t
  have hu : MemLp (fun s ↦ h1ValL L (v s)) 2 μt := (h1ValL L).comp_memLp' hv_memLp
  have hux : MemLp (fun s ↦ h1DerivL L (v s)) 2 μt := (h1DerivL L).comp_memLp' hv_memLp
  have hwu_sq : Integrable (fun s ↦ ‖h1ValL L (v t) - h1ValL L (v s)‖ ^ 2) μt :=
    ((memLp_const (h1ValL L (v t))).sub hu).norm.integrable_sq
  have hwux_sq : Integrable (fun s ↦ ‖h1DerivL L (v t) - h1DerivL L (v s)‖ ^ 2) μt :=
    ((memLp_const (h1DerivL L (v t))).sub hux).norm.integrable_sq
  have hKt_cont : ContinuousOn (fun s ↦ K (t - s)) (Icc 0 t) :=
    hK_cont.comp (continuousOn_const.sub continuousOn_id)
      fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKt_cont
  have hKt_top : MemLp (fun s ↦ K (t - s)) ⊤ μt :=
    memLp_top_of_bound (hKt_cont.aestronglyMeasurable measurableSet_Icc) MK
      (ae_restrict_of_forall_mem measurableSet_Icc hMK)
  have hint1 : IntervalIntegrable
      (fun s ↦ K (t - s) * ‖h1ValL L (v t) - h1ValL L (v s)‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (IntegrableOn.mono_set (hwu_sq.smul_of_top_right hKt_top) Ioc_subset_Icc_self)
  have hint2 : IntervalIntegrable
      (fun s ↦ K (t - s) * ‖h1DerivL L (v t) - h1DerivL L (v s)‖ ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (IntegrableOn.mono_set (hwux_sq.smul_of_top_right hKt_top) Ioc_subset_Icc_self)
  have hmc : memoryConv K (fun s ↦ h1ValL L (v s)) t ≤
      poincareConst L * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
    rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hint1 (hint2.const_mul _) fun s hs ↦ ?_
    have hp := hpoinc s hs; rw [map_sub, map_sub] at hp
    exact (mul_le_mul_of_nonneg_left hp
      (hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩)).trans_eq (by ring)
  exact (norm_intervalIntegral_memory_sq_le_of_memLp ht hK_nn hK_cont hu).trans
    ((mul_le_mul_of_nonneg_left hmc (intervalIntegral.integral_nonneg ht hK_nn)).trans_eq (by ring))

/-- General `MeanZeroH1` memory Poincaré bound for any nonnegative integrable kernel `K`. -/
theorem norm_intervalIntegral_memory_h1ValL_sq_le_of_mem_meanZeroH1 {L : ℝ} (hL : 0 < L)
    {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_int : IntervalIntegrable K volume 0 t)
    {v : ℝ → SpaceH1 L} (hv_cont : ContinuousOn v (Icc 0 t))
    (hv_mem : ∀ s ∈ Icc 0 t, v s ∈ MeanZeroH1 L) :
    ‖∫ s in (0 : ℝ)..t, K (t - s) • (h1ValL L (v t) - h1ValL L (v s))‖ ^ 2 ≤
      poincareConst L * (∫ s in (0 : ℝ)..t, K s) * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
  have hKt_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hK_int.comp_sub_left t).symm
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hu := (h1ValL L).continuous.comp_continuousOn hv_cont
  have hux := (h1DerivL L).continuous.comp_continuousOn hv_cont
  have hmc : memoryConv K (fun s ↦ h1ValL L (v s)) t ≤
      poincareConst L * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
    rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      (hKt_int.smul_continuousOn (huc ▸ ((continuousOn_const.sub hu).norm.pow 2)))
      ((hKt_int.smul_continuousOn (huc ▸ ((continuousOn_const.sub hux).norm.pow 2))).const_mul _)
      fun s hs ↦ ?_
    have hp := norm_h1ValL_sq_le_poincare_meanZero hL
      (Submodule.sub_mem _ (hv_mem t (right_mem_Icc.mpr ht)) (hv_mem s hs))
    rw [map_sub, map_sub] at hp
    exact (mul_le_mul_of_nonneg_left hp
      (hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩)).trans_eq (by ring)
  exact (norm_intervalIntegral_memory_sq_le ht hK_nn hK_int hu).trans
    ((mul_le_mul_of_nonneg_left hmc (intervalIntegral.integral_nonneg ht hK_nn)).trans_eq (by ring))

/-- General `DirichletH1` memory Poincaré bound for any nonnegative integrable kernel `K`. -/
theorem norm_intervalIntegral_memory_h1ValL_sq_le_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L)
    {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hK_nn : ∀ s ∈ Icc 0 t, 0 ≤ K s) (hK_int : IntervalIntegrable K volume 0 t)
    {v : ℝ → SpaceH1 L} (hv_cont : ContinuousOn v (Icc 0 t))
    (hv_mem : ∀ s ∈ Icc 0 t, v s ∈ DirichletH1 L) :
    ‖∫ s in (0 : ℝ)..t, K (t - s) • (h1ValL L (v t) - h1ValL L (v s))‖ ^ 2 ≤
      poincareConst L * (∫ s in (0 : ℝ)..t, K s) * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
  have hKt_int : IntervalIntegrable (fun s ↦ K (t - s)) volume 0 t := by
    simpa only [sub_self, sub_zero] using (hK_int.comp_sub_left t).symm
  have huc : uIcc (0 : ℝ) t = Icc 0 t := uIcc_of_le ht
  have hu := (h1ValL L).continuous.comp_continuousOn hv_cont
  have hux := (h1DerivL L).continuous.comp_continuousOn hv_cont
  have hmc : memoryConv K (fun s ↦ h1ValL L (v s)) t ≤
      poincareConst L * memoryConv K (fun s ↦ h1DerivL L (v s)) t := by
    rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht
      (hKt_int.smul_continuousOn (huc ▸ ((continuousOn_const.sub hu).norm.pow 2)))
      ((hKt_int.smul_continuousOn (huc ▸ ((continuousOn_const.sub hux).norm.pow 2))).const_mul _)
      fun s hs ↦ ?_
    have hp := norm_h1ValL_sq_le_poincare_dirichlet hL
      (Submodule.sub_mem _ (hv_mem t (right_mem_Icc.mpr ht)) (hv_mem s hs))
    rw [map_sub, map_sub] at hp
    exact (mul_le_mul_of_nonneg_left hp
      (hK_nn (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩)).trans_eq (by ring)
  exact (norm_intervalIntegral_memory_sq_le ht hK_nn hK_int hu).trans
    ((mul_le_mul_of_nonneg_left hmc (intervalIntegral.integral_nonneg ht hK_nn)).trans_eq (by ring))

/-- **Lemma 2.3** (`\label{l3s2}`, `main.tex:447-449`, explicit constant `c = L² g₀`) for
`v ∈ L²_loc(ℝ₊; H¹_*(0, L))`. -/
theorem norm_intervalIntegral_kernel_h1ValL_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → SpaceH1 P.L} (hv_memLp : MemLp v 2 (volume.restrict (Icc 0 t)))
    (hv_mem : ∀ s ∈ Icc 0 t, v s ∈ MeanZeroH1 P.L) :
    ‖∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (v t) - h1ValL P.L (v s))‖ ^ 2 ≤
      poincareConst P.L * kernelMass g * memoryConv g (fun s ↦ h1DerivL P.L (v s)) t :=
  (memory_h1_poincare_step_of_memLp ht (fun s hs ↦ hA1.nonneg s hs.1)
    (hA1.continuousOn.mono fun _ hs ↦ hs.1) hv_memLp fun s hs ↦
      norm_h1ValL_sq_le_poincare_meanZero P.hL
        (Submodule.sub_mem _ (hv_mem t (right_mem_Icc.mpr ht)) (hv_mem s hs))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_kernel_le_kernelMass hA1 ht) (poincareConst_pos P.hL).le)
      (memoryConv_nonneg hA1.nonneg _ ht))

/-- Existential form of Lemma 2.3 (`\label{l3s2}`, `main.tex:447-449`) with `c > 0` for
`v ∈ L²_loc(ℝ₊; H¹_*(0, L))`. -/
theorem exists_memory_poincare_bound {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g) :
    ∃ c > 0, ∀ {t : ℝ}, 0 ≤ t → ∀ {v : ℝ → SpaceH1 P.L},
      MemLp v 2 (volume.restrict (Icc 0 t)) → (∀ s ∈ Icc 0 t, v s ∈ MeanZeroH1 P.L) →
      ‖∫ s in (0 : ℝ)..t, g (t - s) • (h1ValL P.L (v t) - h1ValL P.L (v s))‖ ^ 2 ≤
        c * memoryConv g (fun s ↦ h1DerivL P.L (v s)) t :=
  ⟨poincareConst P.L * kernelMass g, mul_pos (poincareConst_pos P.hL) hA1.kernelMass_pos,
    fun ht _ hv_memLp hv_mem ↦ norm_intervalIntegral_kernel_h1ValL_sq_le hA1 ht hv_memLp hv_mem⟩

/-! ### 2. General Fractional Memory Hölder Inequality (`main.tex:450-455, 838-858`) -/

private lemma intervalIntegral_rpow_mul_rpow_le {a b : ℝ → ℝ} {t θ₁ θ₂ : ℝ} (ht : 0 ≤ t)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ : θ₁ + θ₂ = 1)
    (ha_cont : ContinuousOn a (Icc 0 t)) (hb_cont : ContinuousOn b (Icc 0 t))
    (ha_nn : ∀ s ∈ Icc 0 t, 0 ≤ a s) (hb_nn : ∀ s ∈ Icc 0 t, 0 ≤ b s) :
    ∫ s in (0 : ℝ)..t, (a s) ^ θ₁ * (b s) ^ θ₂ ≤
      (∫ s in (0 : ℝ)..t, a s) ^ θ₁ * (∫ s in (0 : ℝ)..t, b s) ^ θ₂ := by
  set Ia := ∫ s in (0 : ℝ)..t, a s; set Ib := ∫ s in (0 : ℝ)..t, b s
  have hIa_nn : 0 ≤ Ia := intervalIntegral.integral_nonneg ht ha_nn
  have hIb_nn : 0 ≤ Ib := intervalIntegral.integral_nonneg ht hb_nn
  have ha_int := ha_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hb_int := hb_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hab_int := ((ha_cont.rpow_const fun _ _ ↦ Or.inr hθ₁.le).mul
    (hb_cont.rpow_const fun _ _ ↦ Or.inr hθ₂.le)).intervalIntegrable_of_Icc (μ := volume) ht
  have hε_le : ∀ ε : ℝ, 0 < ε →
      ∫ s in (0 : ℝ)..t, (a s) ^ θ₁ * (b s) ^ θ₂ ≤ (Ia + ε) ^ θ₁ * (Ib + ε) ^ θ₂ := fun ε hε ↦ by
    set Aε := Ia + ε; set Bε := Ib + ε
    have hAε : 0 < Aε := by linarith
    have hBε : 0 < Bε := by linarith
    have hmono : ∫ s in (0 : ℝ)..t, (a s) ^ θ₁ * (b s) ^ θ₂ ≤
        ∫ s in (0 : ℝ)..t, (Aε ^ θ₁ * Bε ^ θ₂) * ((θ₁ / Aε) * a s + (θ₂ / Bε) * b s) := by
      refine intervalIntegral.integral_mono_on ht hab_int
        (((ha_int.const_mul _).add (hb_int.const_mul _)).const_mul _) fun s hs ↦ ?_
      have hym := Real.geom_mean_le_arith_mean2_weighted hθ₁.le hθ₂.le
        (div_nonneg (ha_nn s hs) hAε.le) (div_nonneg (hb_nn s hs) hBε.le) hθ
      rw [Real.div_rpow (ha_nn s hs) hAε.le, Real.div_rpow (hb_nn s hs) hBε.le] at hym
      have hmul := mul_le_mul_of_nonneg_left hym
        (mul_nonneg (Real.rpow_nonneg hAε.le θ₁) (Real.rpow_nonneg hBε.le θ₂))
      have hlhs : (Aε ^ θ₁ * Bε ^ θ₂) * ((a s) ^ θ₁ / Aε ^ θ₁ * ((b s) ^ θ₂ / Bε ^ θ₂)) =
          (a s) ^ θ₁ * (b s) ^ θ₂ := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hAε θ₁), ne_of_gt (Real.rpow_pos_of_pos hBε θ₂)]
      exact (hlhs ▸ hmul).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ha_int.const_mul _) (hb_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have ha1 : (θ₁ / Aε) * Ia ≤ θ₁ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hAε]; dsimp only [Aε]; nlinarith
    have hb1 : (θ₂ / Bε) * Ib ≤ θ₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hBε]; dsimp only [Bε]; nlinarith
    have hsum1 : (θ₁ / Aε) * Ia + (θ₂ / Bε) * Ib ≤ 1 := by linarith
    exact hmono.trans ((mul_le_mul_of_nonneg_left hsum1
      (mul_nonneg (Real.rpow_nonneg hAε.le _) (Real.rpow_nonneg hBε.le _))).trans_eq (mul_one _))
  have hcont_lim : ContinuousAt (fun ε : ℝ ↦ (Ia + ε) ^ θ₁ * (Ib + ε) ^ θ₂) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hθ₁.le)).mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hθ₂.le))
  have htend : Tendsto
      (fun n : ℕ ↦ (Ia + 1 / ((n : ℝ) + 1)) ^ θ₁ * (Ib + 1 / ((n : ℝ) + 1)) ^ θ₂)
      atTop (nhds (Ia ^ θ₁ * Ib ^ θ₂)) := by
    simpa only [Function.comp_def, add_zero] using
      hcont_lim.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto htend
    (Eventually.of_forall fun n ↦ hε_le _ (one_div_pos.mpr (Nat.cast_add_one_pos n)))

/-- **Fractional Memory Hölder Inequality** (core of Lemmas 2.4 `\label{l4s2}` and 5.2
`\label{l6s2}`, `main.tex:450-455, 838-858`). -/
theorem memoryConv_le_rpow_mul_rpow_of_norm_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {p σ : ℝ} (hp : 1 ≤ p) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {t M : ℝ} (ht : 0 ≤ t) (_hM : 0 ≤ M)
    {u : ℝ → SpaceL2 P.L} (hu_cont : ContinuousOn u (Icc 0 t))
    (hu_le : ∀ s ∈ Icc 0 t, ‖u s‖ ^ 2 ≤ M) :
    memoryConv g u t ≤
      (4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 - σ)) ^ ((p - 1) / (p + σ - 1)) *
        (memoryConv (fun s ↦ (g s) ^ p) u t) ^ (σ / (p + σ - 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hexp1 : ((1 : ℝ) - 1) / (1 + σ - 1) = 0 := by ring
    have hexp2 : σ / (1 + σ - 1) = 1 := (div_eq_one_iff_eq (by linarith)).mpr (by ring)
    rw [hexp1, hexp2, Real.rpow_zero, one_mul, Real.rpow_one, memoryConv_def, memoryConv_def]
    exact le_of_eq (intervalIntegral.integral_congr fun _ _ ↦ by rw [Real.rpow_one])
  · set D := p + σ - 1
    have hD : 0 < D := by dsimp only [D]; linarith
    set θ₁ := (p - 1) / D; set θ₂ := σ / D
    have hθ₁ : 0 < θ₁ := div_pos (by linarith) hD
    have hθ₂ : 0 < θ₂ := div_pos hσ0 hD
    have hθ : θ₁ + θ₂ = 1 := by
      dsimp only [θ₁, θ₂]; rw [← add_div]
      exact (div_eq_one_iff_eq (ne_of_gt hD)).mpr (by dsimp only [D]; ring)
    let a : ℝ → ℝ := fun s ↦ (g (t - s)) ^ (1 - σ) * ‖u t - u s‖ ^ 2
    let b : ℝ → ℝ := fun s ↦ (g (t - s)) ^ p * ‖u t - u s‖ ^ 2
    have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Icc 0 t) :=
      hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_nonneg.mpr hs.2
    have hw_cont : ContinuousOn (fun s ↦ ‖u t - u s‖ ^ 2) (Icc 0 t) :=
      (continuousOn_const.sub hu_cont).norm.pow 2
    have ha_cont : ContinuousOn a (Icc 0 t) :=
      (hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul hw_cont
    have hb_cont : ContinuousOn b (Icc 0 t) :=
      (hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul hw_cont
    have ha_nn : ∀ s ∈ Icc 0 t, 0 ≤ a s := fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)) _) (sq_nonneg _)
    have hb_nn : ∀ s ∈ Icc 0 t, 0 ≤ b s := fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)) _) (sq_nonneg _)
    have hpt : ∀ s ∈ uIcc (0 : ℝ) t, g (t - s) * ‖u t - u s‖ ^ 2 = (a s) ^ θ₁ * (b s) ^ θ₂ := by
      intro s hs; rw [uIcc_of_le ht] at hs; dsimp only [a, b]
      set G := g (t - s); set W := ‖u t - u s‖ ^ 2
      have hG_nn : 0 ≤ G := hA1.nonneg _ (sub_nonneg.mpr hs.2)
      have hW_nn : 0 ≤ W := sq_nonneg _
      rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
      · rw [← hG0, zero_mul, Real.zero_rpow (ne_of_gt (by linarith : 0 < 1 - σ)), zero_mul,
          Real.zero_rpow (ne_of_gt hθ₁), zero_mul]
      · rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
        · rw [← hW0, mul_zero, mul_zero, Real.zero_rpow (ne_of_gt hθ₁), zero_mul]
        · rw [Real.mul_rpow (Real.rpow_nonneg hG_pos.le _) hW_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hG_pos.le _) hW_pos.le,
            ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul hG_pos.le]
          have hG_exp : (1 - σ) * θ₁ + p * θ₂ = 1 := by
            dsimp only [θ₁, θ₂]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
            exact (div_eq_one_iff_eq (ne_of_gt hD)).mpr (by dsimp only [D]; ring)
          calc G * W = G ^ ((1 - σ) * θ₁ + p * θ₂) * W ^ (θ₁ + θ₂) := by
                rw [hG_exp, hθ, Real.rpow_one, Real.rpow_one]
            _ = (G ^ ((1 - σ) * θ₁) * W ^ θ₁) * (G ^ (p * θ₂) * W ^ θ₂) := by
                rw [Real.rpow_add hG_pos, Real.rpow_add hW_pos]; ring
    have hhold : memoryConv g u t ≤
        (∫ s in (0 : ℝ)..t, a s) ^ θ₁ * (memoryConv (fun s ↦ (g s) ^ p) u t) ^ θ₂ := by
      rw [memoryConv_def, intervalIntegral.integral_congr hpt, memoryConv_def]
      exact intervalIntegral_rpow_mul_rpow_le ht hθ₁ hθ₂ hθ ha_cont hb_cont ha_nn hb_nn
    have ha_int_le : ∫ s in (0 : ℝ)..t, a s ≤ 4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 - σ) := by
      have hg1σ : ContinuousOn (fun s ↦ (g (t - s)) ^ (1 - σ)) (Icc 0 t) :=
        hg_sub.rpow_const fun _ _ ↦ Or.inr (by linarith)
      have h1 : ∫ s in (0 : ℝ)..t, a s ≤ ∫ s in (0 : ℝ)..t, 4 * M * (g (t - s)) ^ (1 - σ) := by
        refine intervalIntegral.integral_mono_on ht (ha_cont.intervalIntegrable_of_Icc ht)
          ((hg1σ.const_mul (4 * M)).intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
        have hw4 : ‖u t - u s‖ ^ 2 ≤ 4 * M := by
          have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u t) (u s)) 2
          nlinarith [hu_le t (right_mem_Icc.mpr ht), hu_le s hs, sq_nonneg (‖u t‖ - ‖u s‖)]
        exact (mul_le_mul_of_nonneg_left hw4
          (Real.rpow_nonneg (hA1.nonneg _ (sub_nonneg.mpr hs.2)) _)).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at h1
      have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
        (fun s ↦ (g s) ^ (1 - σ)) t
      simp only [sub_self, sub_zero] at hsub; rwa [hsub] at h1
    exact hhold.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (intervalIntegral.integral_nonneg ht ha_nn) ha_int_le hθ₁.le)
      (Real.rpow_nonneg (memoryConv_nonneg (fun s hs ↦ Real.rpow_nonneg (hA1.nonneg s hs) _) u ht)
        _))

/-- Specialization of `memoryConv_le_rpow_mul_rpow_of_norm_sq_le` at `σ = 1 / 2`
(`\eqref{e3s2}`, `\eqref{e7s2}`). -/
theorem memoryConv_le_rpow_mul_rpow_half_of_norm_sq_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {p : ℝ} (hp : 1 ≤ p)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    {u : ℝ → SpaceL2 P.L} (hu_cont : ContinuousOn u (Icc 0 t))
    (hu_le : ∀ s ∈ Icc 0 t, ‖u s‖ ^ 2 ≤ M) :
    memoryConv g u t ≤
      (4 * M * ∫ s in (0 : ℝ)..t, (g s) ^ (1 / 2 : ℝ)) ^ ((2 * p - 2) / (2 * p - 1)) *
        (memoryConv (fun s ↦ (g s) ^ p) u t) ^ (1 / (2 * p - 1)) := by
  have h := memoryConv_le_rpow_mul_rpow_of_norm_sq_le hA1 hp (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ht hM hu_cont hu_le
  have he1 : (p - 1) / (p + 1 / 2 - 1) = (2 * p - 2) / (2 * p - 1) :=
    (div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))).mpr (by ring)
  have he2 : (1 / 2 : ℝ) / (p + 1 / 2 - 1) = 1 / (2 * p - 1) :=
    (div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt (by linarith))).mpr (by ring)
  simpa only [he1, he2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h

/-! ### 3. Lemma 2.5 (`\label{l8s2}`): Weighted Jensen's Inequality (`main.tex:466-469`) -/

private lemma weighted_jensen_endpoint_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Ω : Set α} {f h : α → ℝ} {c s : ℝ} (G : ℝ → ℝ) (hs : s ≠ 0)
    (hnn : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ s * (f x - c) * h x)
    (hh_int : IntegrableOn h Ω μ) (hfh_int : IntegrableOn (fun x ↦ f x * h x) Ω μ)
    (hk : 0 < ∫ x in Ω, h x ∂μ) (hmean : ∫ x in Ω, f x * h x ∂μ = (∫ x in Ω, h x ∂μ) * c) :
    (1 / ∫ x in Ω, h x ∂μ) * (∫ x in Ω, G (f x) * h x ∂μ) ≤ G c := by
  have hfun : (fun x ↦ s * (f x - c) * h x) = fun x ↦ s * (f x * h x) - (s * c) * h x :=
    funext fun _ ↦ by ring
  have hint : Integrable (fun x ↦ s * (f x - c) * h x) (μ.restrict Ω) :=
    hfun ▸ (hfh_int.const_mul s).sub (hh_int.const_mul (s * c))
  have hz : ∫ x in Ω, s * (f x - c) * h x ∂μ = 0 := by
    rw [hfun, integral_sub (hfh_int.const_mul s) (hh_int.const_mul (s * c)),
      integral_const_mul, integral_const_mul, hmean]; ring
  have hae : (fun x ↦ G (f x) * h x) =ᵐ[μ.restrict Ω] fun x ↦ G c * h x := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hz] with x hx
    simp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.mp hx with hsf | hh0
    · rw [sub_eq_zero.mp ((mul_eq_zero.mp hsf).resolve_left hs)]
    · simp [hh0]
  rw [integral_congr_ae hae, integral_const_mul]; exact le_of_eq (by field_simp [ne_of_gt hk])

/-- **Lemma 2.5 (General Concave Case)** (`\label{l8s2}`, `main.tex:466-468`): weighted integral
Jensen's inequality on `(Ω : Set α)` for any `ConcaveOn ℝ (Icc a b) G`. -/
theorem weighted_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    (hΩ : MeasurableSet Ω) {a b : ℝ} {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Icc a b) G)
    {f h : α → ℝ} (hf_mem : ∀ x ∈ Ω, f x ∈ Icc a b) (hh_nn : ∀ x ∈ Ω, 0 ≤ h x)
    (hh_int : IntegrableOn h Ω μ) (hfh_int : IntegrableOn (fun x ↦ f x * h x) Ω μ)
    (hk : 0 < ∫ x in Ω, h x ∂μ) :
    (1 / ∫ x in Ω, h x ∂μ) * (∫ x in Ω, G (f x) * h x ∂μ) ≤
      G ((1 / ∫ x in Ω, h x ∂μ) * (∫ x in Ω, f x * h x ∂μ)) := by
  have hf_ae := ae_restrict_of_forall_mem (μ := μ) hΩ hf_mem
  have hh_ae := ae_restrict_of_forall_mem (μ := μ) hΩ hh_nn
  set k := ∫ x in Ω, h x ∂μ; set m := (1 / k) * ∫ x in Ω, f x * h x ∂μ
  have hkm : k * m = ∫ x in Ω, f x * h x ∂μ := by dsimp only [m]; field_simp [ne_of_gt hk]
  have hm_a : a ≤ m := by
    have hle : a * k ≤ k * m := by
      rw [hkm, ← integral_const_mul]
      exact integral_mono_ae (hh_int.const_mul a) hfh_int
        (hf_ae.and hh_ae |>.mono fun _ ⟨hx, hhx⟩ ↦ mul_le_mul_of_nonneg_right hx.1 hhx)
    nlinarith
  have hm_b : m ≤ b := by
    have hle : k * m ≤ b * k := by
      rw [hkm, ← integral_const_mul]
      exact integral_mono_ae hfh_int (hh_int.const_mul b)
        (hf_ae.and hh_ae |>.mono fun _ ⟨hx, hhx⟩ ↦ mul_le_mul_of_nonneg_right hx.2 hhx)
    nlinarith
  rcases eq_or_lt_of_le hm_a with hma_eq | hma_lt
  · rw [← hma_eq]
    exact weighted_jensen_endpoint_eq G one_ne_zero
      (hf_ae.and hh_ae |>.mono fun _ ⟨hx, hhx⟩ ↦ by simp only [Pi.zero_apply]; nlinarith [hx.1])
      hh_int hfh_int hk (by rw [← hkm, ← hma_eq])
  · rcases eq_or_lt_of_le hm_b with hmb_eq | hmb_lt
    · rw [hmb_eq]
      exact weighted_jensen_endpoint_eq (s := -1) G (by norm_num)
        (hf_ae.and hh_ae |>.mono fun _ ⟨hx, hhx⟩ ↦ by simp only [Pi.zero_apply]; nlinarith [hx.2])
        hh_int hfh_int hk (by rw [← hkm, hmb_eq])
    · have hab : a < b := hma_lt.trans hmb_lt
      have hab_pos : 0 < b - a := sub_pos.mpr hab
      set S : Set ℝ := (fun z ↦ (G z - G m) / (z - m)) '' Ioc m b
      have hS_ne : S.Nonempty := ⟨_, ⟨b, ⟨hmb_lt, le_rfl⟩, rfl⟩⟩
      have hS_bdd : BddAbove S := ⟨(G m - G a) / (m - a), by
        rintro _ ⟨z, hz, rfl⟩
        exact hG.slope_anti_adjacent (left_mem_Icc.mpr hab.le)
          ⟨(hma_lt.trans hz.1).le, hz.2⟩ hma_lt hz.1⟩
      set c := sSup S
      have haff : ∀ y ∈ Icc a b, G y ≤ G m + c * (y - m) := fun y hy ↦ by
        rcases lt_trichotomy y m with hym | rfl | hmy
        · have hle : c ≤ (G m - G y) / (m - y) := csSup_le hS_ne (by
            rintro _ ⟨z, hz, rfl⟩
            exact hG.slope_anti_adjacent hy ⟨(hma_lt.trans hz.1).le, hz.2⟩ hym hz.1)
          linarith [(le_div_iff₀ (sub_pos.mpr hym)).mp hle]
        · simp
        · linarith [(div_le_iff₀ (sub_pos.mpr hmy)).mp (le_csSup hS_bdd ⟨y, ⟨hmy, hy.2⟩, rfl⟩)]
      let L_G : ℝ := min (G a) (G b)
      let U_G : ℝ := max (G m + c * (a - m)) (G m + c * (b - m))
      let M_G : ℝ := max |L_G| |U_G|
      have hG_low : ∀ y ∈ Icc a b, L_G ≤ G y := fun y hy ↦ by
        let t₁ : ℝ := (b - y) / (b - a)
        let t₂ : ℝ := (y - a) / (b - a)
        have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hy.2) hab_pos.le
        have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hy.1) hab_pos.le
        have ht12 : t₁ + t₂ = 1 := by
          dsimp only [t₁, t₂]; rw [← add_div, div_eq_one_iff_eq hab_pos.ne']; ring
        have htcomb : t₁ • a + t₂ • b = y := by
          simp only [smul_eq_mul, t₁, t₂]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hab_pos.ne']; ring
        have hconc := hG.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) ht₁ ht₂ ht12
        rw [htcomb, smul_eq_mul, smul_eq_mul] at hconc
        have h1 : t₁ * L_G ≤ t₁ * G a := mul_le_mul_of_nonneg_left (min_le_left _ _) ht₁
        have h2 : t₂ * L_G ≤ t₂ * G b := mul_le_mul_of_nonneg_left (min_le_right _ _) ht₂
        have hmin : L_G ≤ t₁ * G a + t₂ * G b := by
          calc L_G = (t₁ + t₂) * L_G := by rw [ht12, one_mul]
            _ = t₁ * L_G + t₂ * L_G := add_mul _ _ _
            _ ≤ t₁ * G a + t₂ * G b := add_le_add h1 h2
        exact hmin.trans hconc
      have hG_up : ∀ y ∈ Icc a b, G y ≤ U_G := fun y hy ↦ by
        refine (haff y hy).trans ?_
        rcases le_total c 0 with hc0 | hc0
        · exact le_trans (by nlinarith [hy.1]) (le_max_left _ _)
        · exact le_trans (by nlinarith [hy.2]) (le_max_right _ _)
      have hG_abs : ∀ y ∈ Icc a b, |G y| ≤ M_G := fun y hy ↦
        abs_le.mpr
          ⟨by linarith [neg_abs_le L_G, le_max_left |L_G| |U_G|, hG_low y hy],
           by linarith [le_abs_self U_G, le_max_right |L_G| |U_G|, hG_up y hy]⟩
      have hG_ind_meas : Measurable (Set.indicator (Ioo a b) G) := by
        classical
        have hG_cont : ContinuousOn G (Ioo a b) :=
          interior_Icc (a := a) (b := b) ▸ hG.continuousOn_interior
        refine measurable_of_isClosed fun s hs ↦ ?_
        have hpre : Set.indicator (Ioo a b) G ⁻¹' s =
            ((Ioo a b ∩ G ⁻¹' sᶜ) ∪ if (0 : ℝ) ∈ sᶜ then (Ioo a b)ᶜ else ∅)ᶜ := by
          ext x
          by_cases hx : x ∈ Ioo a b
          · simp [hx]
          · simp [hx]
        rw [hpre]
        refine MeasurableSet.compl (MeasurableSet.union
          (hG_cont.isOpen_inter_preimage isOpen_Ioo hs.isOpen_compl).measurableSet ?_)
        by_cases h0 : (0 : ℝ) ∈ sᶜ
        · simp [h0, measurableSet_Ioo]
        · simp [h0]
      let G_trunc : ℝ → ℝ := fun y ↦
        if y = a then G a else if y = b then G b else Set.indicator (Ioo a b) G y
      have hG_trunc_meas : Measurable G_trunc :=
        Measurable.ite (MeasurableSet.singleton a) measurable_const
          (Measurable.ite (MeasurableSet.singleton b) measurable_const hG_ind_meas)
      have hG_trunc_eq : ∀ y ∈ Icc a b, G_trunc y = G y := fun y hy ↦ by
        dsimp only [G_trunc]
        split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · exact Set.indicator_of_mem
            (Set.mem_Ioo.mpr ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩) G
      let comb : ℝ × ℝ → ℝ := fun p ↦ if p.2 = 0 then m else p.1 / p.2
      have hcomb_meas : Measurable comb :=
        Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage measurable_snd) measurable_const
          (measurable_fst.div measurable_snd)
      let f_mod : α → ℝ := fun x ↦ comb (f x * h x, h x)
      have hf_mod_meas : AEMeasurable f_mod (μ.restrict Ω) :=
        hcomb_meas.comp_aemeasurable
          (hfh_int.aestronglyMeasurable.aemeasurable.prodMk
            hh_int.aestronglyMeasurable.aemeasurable)
      have hGfh_aesm : AEStronglyMeasurable (fun x ↦ G (f x) * h x) (μ.restrict Ω) := by
        refine ((hG_trunc_meas.comp_aemeasurable hf_mod_meas).mul
          hh_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr ?_
        refine ae_restrict_of_forall_mem hΩ fun x hx ↦ ?_
        dsimp only [Pi.mul_apply, Function.comp_apply, f_mod, comb]
        split_ifs with hx0
        · simp [hx0]
        · rw [mul_div_cancel_right₀ _ hx0, hG_trunc_eq (f x) (hf_mem x hx)]
      have hGfh_int : IntegrableOn (fun x ↦ G (f x) * h x) Ω μ := by
        refine (hh_int.const_mul M_G).mono' hGfh_aesm
          (ae_restrict_of_forall_mem hΩ fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn x hx)]
        exact mul_le_mul_of_nonneg_right (hG_abs (f x) (hf_mem x hx)) (hh_nn x hx)
      have hint_le : ∫ x in Ω, G (f x) * h x ∂μ ≤
          ∫ x in Ω, ((G m - c * m) * h x + c * (f x * h x)) ∂μ :=
        integral_mono_ae hGfh_int ((hh_int.const_mul _).add (hfh_int.const_mul c))
          (hf_ae.and hh_ae |>.mono fun x ⟨hfx, hhx⟩ ↦
            (mul_le_mul_of_nonneg_right (haff (f x) hfx) hhx).trans_eq (by ring))
      rw [integral_add (hh_int.const_mul _) (hfh_int.const_mul c),
        integral_const_mul, integral_const_mul, ← hkm] at hint_le
      calc (1 / k) * ∫ x in Ω, G (f x) * h x ∂μ
          ≤ (1 / k) * (G m * k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = G m := by field_simp [ne_of_gt hk]

/-- **Lemma 2.5 (Power Specialization)** (`\label{l8s2}`, `main.tex:468-469`): for `p > 1`,
`f ≥ 0`, `h ≥ 0` on `Ω` with `k = ∫_Ω h > 0`,
`(1 / k) ∫_Ω f(x)^{1 / p} h(x) dx ≤ ((1 / k) ∫_Ω f(x) h(x) dx)^{1 / p}`. -/
theorem weighted_jensen_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    (hΩ : MeasurableSet Ω) {p : ℝ} (hp : 1 < p) {f h : α → ℝ}
    (hf_nn : ∀ x ∈ Ω, 0 ≤ f x) (hh_nn : ∀ x ∈ Ω, 0 ≤ h x)
    (hh_int : IntegrableOn h Ω μ) (hfh_int : IntegrableOn (fun x ↦ f x * h x) Ω μ)
    (hk : 0 < ∫ x in Ω, h x ∂μ) :
    (1 / ∫ x in Ω, h x ∂μ) * (∫ x in Ω, (f x) ^ (1 / p) * h x ∂μ) ≤
      ((1 / ∫ x in Ω, h x ∂μ) * (∫ x in Ω, f x * h x ∂μ)) ^ (1 / p) := by
  have hf_ae := ae_restrict_of_forall_mem (μ := μ) hΩ hf_nn
  have hh_ae := ae_restrict_of_forall_mem (μ := μ) hΩ hh_nn
  set k := ∫ x in Ω, h x ∂μ; set M := (1 / k) * ∫ x in Ω, f x * h x ∂μ
  have hp_pos : 0 < p := by linarith
  have hq : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have h1q : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp.le hp_pos.le)
  have hfh_nn : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ f x * h x :=
    hf_ae.and hh_ae |>.mono fun _ ⟨hfx, hhx⟩ ↦ mul_nonneg hfx hhx
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg_of_ae hfh_nn)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · rw [← hM0, Real.zero_rpow (ne_of_gt hq)]
    have hkm : k * M = ∫ x in Ω, f x * h x ∂μ := by dsimp only [M]; field_simp [ne_of_gt hk]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hfh_nn hfh_int).mp
      (by rw [← hkm, ← hM0, mul_zero])
    have hrpow0 : (fun x ↦ (f x) ^ (1 / p) * h x) =ᵐ[μ.restrict Ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with x hx
      simp only [Pi.zero_apply] at hx
      rcases mul_eq_zero.mp hx with hf0 | hh0
      · rw [hf0, Real.zero_rpow (ne_of_gt hq), zero_mul]
      · rw [hh0, mul_zero]
    rw [integral_congr_ae hrpow0, integral_zero, mul_zero]
  · let comb : ℝ × ℝ → ℝ := fun q ↦ if q.2 = 0 then 0 else q.1 / q.2
    have hcomb_meas : Measurable comb :=
      Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage measurable_snd) measurable_const
        (measurable_fst.div measurable_snd)
    let f_mod : α → ℝ := fun x ↦ comb (f x * h x, h x)
    have hf_mod_meas : AEMeasurable f_mod (μ.restrict Ω) :=
      hcomb_meas.comp_aemeasurable
        (hfh_int.aestronglyMeasurable.aemeasurable.prodMk
          hh_int.aestronglyMeasurable.aemeasurable)
    have hrpow_aesm : AEStronglyMeasurable (fun x ↦ (f x) ^ (1 / p) * h x) (μ.restrict Ω) := by
      refine (((measurable_id.pow_const (1 / p)).comp_aemeasurable hf_mod_meas).mul
        hh_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem hΩ fun x _ ↦ ?_
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq, f_mod, comb]
      split_ifs with hx0
      · simp [hx0]
      · rw [mul_div_cancel_right₀ _ hx0]
    have hpt_le : ∀ᵐ x ∂μ.restrict Ω, (f x) ^ (1 / p) * h x ≤
        M ^ (1 / p) * ((1 / p / M) * (f x * h x) + (1 - 1 / p) * h x) := by
      refine hf_ae.and hh_ae |>.mono fun x ⟨hfx, hhx⟩ ↦ ?_
      have hym := Real.geom_mean_le_arith_mean2_weighted hq.le h1q
        (div_nonneg hfx hM_pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hfx hM_pos.le] at hym
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hym (Real.rpow_nonneg hM_pos.le (1 / p))) hhx
      have hlhs : M ^ (1 / p) * ((f x) ^ (1 / p) / M ^ (1 / p)) * h x =
          (f x) ^ (1 / p) * h x := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hM_pos (1 / p))]
      exact (hlhs ▸ hm).trans_eq (by ring)
    have hdom_int : IntegrableOn
        (fun x ↦ M ^ (1 / p) * ((1 / p / M) * (f x * h x) + (1 - 1 / p) * h x)) Ω μ :=
      ((hfh_int.const_mul _).add (hh_int.const_mul _)).const_mul _
    have hInt : IntegrableOn (fun x ↦ (f x) ^ (1 / p) * h x) Ω μ := by
      refine hdom_int.mono' hrpow_aesm
        (hf_ae.and hh_ae |>.and hpt_le |>.mono fun x ⟨⟨hfx, hhx⟩, hle⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hfx _) hhx)]
      exact hle
    have hkm : k * M = ∫ x in Ω, f x * h x ∂μ := by dsimp only [M]; field_simp [ne_of_gt hk]
    have hint_le : ∫ x in Ω, (f x) ^ (1 / p) * h x ∂μ ≤
        ∫ x in Ω, M ^ (1 / p) * ((1 / p / M) * (f x * h x) + (1 - 1 / p) * h x) ∂μ :=
      integral_mono_ae hInt hdom_int hpt_le
    rw [integral_const_mul, integral_add (hfh_int.const_mul _) (hh_int.const_mul _),
      integral_const_mul, integral_const_mul, ← hkm] at hint_le
    have hsimp : (1 / p / M) * (k * M) + (1 - 1 / p) * k = k := by
      field_simp [ne_of_gt hM_pos]; ring
    rw [hsimp] at hint_le
    calc (1 / k) * ∫ x in Ω, (f x) ^ (1 / p) * h x ∂μ
        ≤ (1 / k) * (M ^ (1 / p) * k) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M ^ (1 / p) := by field_simp [ne_of_gt hk]

end Papers.arxiv_2102_12590
end
