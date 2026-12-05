module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.Potential

import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Energetic Bilinear Form and `L^2(\Sigma)`-Ellipticity for the 1D Wave Equation

This module formalizes the energetic bilinear form `a(w, v) = \langle v, \partial_t V w
\rangle_{L^2(\Sigma)}`, its continuity bound, the causal time-slice decomposition
`n = \lceil T / L \rceil`, the `L^2(\Sigma)`-ellipticity estimate (Theorem 2.1,
``), and the resulting Lax–Milgram topological linear isomorphism
`\partial_t V : L^2(\Sigma) \simeq_L L^2(\Sigma)` from Section 2 of Steinbach, Urzúa-Torres, and
Zank (`arXiv:2106.01646v1`).

## Main declarations

* `Papers.arxiv_2106_01646.energeticForm`, `Papers.arxiv_2106_01646.abs_energeticForm_le`:
  energetic bilinear form `a(w, v)` and continuity estimate `|a(w, v)| \le ‖v‖ ‖w‖`.
* `Papers.arxiv_2106_01646.numTimeSlices`, `Papers.arxiv_2106_01646.numTimeSlices_eq_sInf`,
  `Papers.arxiv_2106_01646.timeSlice`: causal time slices `T_j`.
* `Papers.arxiv_2106_01646.theorem_aimi_ellipticity`,
  `Papers.arxiv_2106_01646.isCoercive_energeticForm`,
  `Papers.arxiv_2106_01646.dtSingleLayerCLE`: Theorem 2.1 `L^2(\Sigma)`-ellipticity and
  Lax–Milgram isomorphism.

## Source correspondence

* `paper.tex`, Section 2 (`lines 207–431`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### Energetic Bilinear Form, Continuity, and `L^2(\Sigma)`-Ellipticity -/

section EnergeticEllipticity

/-- Energetic bilinear form `a : L^2(\Sigma) \to L^2(\Sigma) \to \mathbb{R}` defined by
`a(w, v) = ⟪v, \partial_t V w⟫_{L^2(\Sigma)} = ⟪\partial_t V w, v⟫_{L^2(\Sigma)}`. -/
def energeticForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    L2Sigma T →L[ℝ] L2Sigma T →L[ℝ] ℝ :=
  (innerSL ℝ (E := L2Sigma T)).comp (dtSingleLayerOp hL hT)

/-- Definitional expansion of `energeticForm`. -/
theorem energeticForm_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    energeticForm hL hT = (innerSL ℝ (E := L2Sigma T)).comp (dtSingleLayerOp hL hT) := by rfl

/-- Evaluation formula `a(w, v) = ⟪v, \partial_t V w⟫_{L^2(\Sigma)}`. -/
@[simp]
theorem energeticForm_apply {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w v : L2Sigma T) :
    energeticForm hL hT w v = ⟪v, dtSingleLayerOp hL hT w⟫_ℝ := by
  rw [energeticForm_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Continuity estimate `|a(w, v)| \le ‖v‖_{L^2(\Sigma)} ‖w‖_{L^2(\Sigma)}` on `L^2(\Sigma)`. -/
theorem abs_energeticForm_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w v : L2Sigma T) :
    |energeticForm hL hT w v| ≤ ‖v‖ * ‖w‖ := by
  rw [energeticForm_apply, inner_l2Sigma, WithLp.ofLp_fst (dtSingleLayerOp hL hT w),
    WithLp.ofLp_snd (dtSingleLayerOp hL hT w), dtSingleLayerOp_fst, dtSingleLayerOp_snd,
    ← WithLp.ofLp_fst, ← WithLp.ofLp_snd,
    inner_smul_right, inner_smul_right, inner_add_right, inner_add_right]
  set v₀ := (WithLp.ofLp v).1
  set vL := (WithLp.ofLp v).2
  set w₀ := (WithLp.ofLp w).1
  set wL := (WithLp.ofLp w).2
  have h1 : |⟪v₀, w₀⟫_ℝ| ≤ ‖v₀‖ * ‖w₀‖ := abs_real_inner_le_norm v₀ w₀
  have h2 : |⟪v₀, shiftDelayCLM hL hT wL⟫_ℝ| ≤ ‖v₀‖ * ‖wL‖ :=
    (abs_real_inner_le_norm v₀ _).trans
      (mul_le_mul_of_nonneg_left (norm_shiftDelayCLM_apply_le hL hT wL) (norm_nonneg v₀))
  have h3 : |⟪vL, shiftDelayCLM hL hT w₀⟫_ℝ| ≤ ‖vL‖ * ‖w₀‖ :=
    (abs_real_inner_le_norm vL _).trans
      (mul_le_mul_of_nonneg_left (norm_shiftDelayCLM_apply_le hL hT w₀) (norm_nonneg vL))
  have h4 : |⟪vL, wL⟫_ℝ| ≤ ‖vL‖ * ‖wL‖ := abs_real_inner_le_norm vL wL
  have htri : |1 / 2 * (⟪v₀, w₀⟫_ℝ + ⟪v₀, shiftDelayCLM hL hT wL⟫_ℝ) +
      1 / 2 * (⟪vL, shiftDelayCLM hL hT w₀⟫_ℝ + ⟪vL, wL⟫_ℝ)| ≤
      (1 / 2) * (‖v₀‖ + ‖vL‖) * (‖w₀‖ + ‖wL‖) := by
    have ha := abs_add_le ⟪v₀, w₀⟫_ℝ ⟪v₀, shiftDelayCLM hL hT wL⟫_ℝ
    have hb := abs_add_le ⟪vL, shiftDelayCLM hL hT w₀⟫_ℝ ⟪vL, wL⟫_ℝ
    have hc : |1 / 2 * (⟪v₀, w₀⟫_ℝ + ⟪v₀, shiftDelayCLM hL hT wL⟫_ℝ) +
        1 / 2 * (⟪vL, shiftDelayCLM hL hT w₀⟫_ℝ + ⟪vL, wL⟫_ℝ)| ≤
        (1 / 2) * |⟪v₀, w₀⟫_ℝ + ⟪v₀, shiftDelayCLM hL hT wL⟫_ℝ| +
          (1 / 2) * |⟪vL, shiftDelayCLM hL hT w₀⟫_ℝ + ⟪vL, wL⟫_ℝ| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
  refine htri.trans ?_
  have hsq : ((1 / 2) * (‖v₀‖ + ‖vL‖) * (‖w₀‖ + ‖wL‖)) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow ‖v‖ ‖w‖, norm_sq_l2Sigma v, norm_sq_l2Sigma w]
    have hv2 : (‖v₀‖ + ‖vL‖) ^ 2 ≤ 2 * (‖v₀‖ ^ 2 + ‖vL‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v₀‖ - ‖vL‖)]
    have hw2 : (‖w₀‖ + ‖wL‖) ^ 2 ≤ 2 * (‖w₀‖ ^ 2 + ‖wL‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w₀‖ - ‖wL‖)]
    have hm := mul_le_mul hv2 hw2 (sq_nonneg _) (by positivity)
    linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs

/-- Number of causal time slices `n = \lceil T / L \rceil` (``). -/
def numTimeSlices (T L : ℝ) : ℕ := Nat.ceil (T / L)

/-- Definitional expansion of `numTimeSlices`. -/
theorem numTimeSlices_def (T L : ℝ) : numTimeSlices T L = Nat.ceil (T / L) := by rfl

/-- For `L > 0` and `T > 0`, the number of time slices satisfies `1 \le n`. -/
theorem numTimeSlices_pos {T L : ℝ} (hL : 0 < L) (hT : 0 < T) : 1 ≤ numTimeSlices T L :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hT hL)).ne'

/-- Characterization `n = \min \{ m \in \mathbb{N} : T \le m L \}` matching Eq. (2.5)
(``). -/
theorem numTimeSlices_eq_sInf {T L : ℝ} (hL : 0 < L) :
    numTimeSlices T L = sInf {m : ℕ | T ≤ (m : ℝ) * L} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨Nat.ceil (T / L), (div_le_iff₀ hL).mp (Nat.le_ceil (T / L))⟩ fun m hm ↦ ?_
    exact Nat.ceil_le.mpr ((div_le_iff₀ hL).mpr hm)
  · exact Nat.sInf_le ((div_le_iff₀ hL).mp (Nat.le_ceil (T / L)))

/-- The `j`-th open time slice `T_{j+1} = (j L, \min((j + 1) L, T))` (0-indexed by `j`). -/
def timeSlice (T L : ℝ) (j : ℕ) : Set ℝ := Set.Ioo ((j : ℝ) * L) (min (((j : ℝ) + 1) * L) T)

/-- Definitional expansion of `timeSlice`. -/
theorem timeSlice_def (T L : ℝ) (j : ℕ) :
    timeSlice T L j = Set.Ioo ((j : ℝ) * L) (min (((j : ℝ) + 1) * L) T) := by rfl

private lemma sum_setIntegral_timeSlice {T L : ℝ} (hL : 0 < L) (hT : 0 < T)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioo 0 T) volume) :
    ∫ t in Set.Ioo 0 T, F t =
      ∑ j : Fin (numTimeSlices T L), ∫ t in timeSlice T L j.1, F t := by
  let n := numTimeSlices T L
  let a : ℕ → ℝ := fun k ↦ min ((k : ℝ) * L) T
  have ha0 : a 0 = 0 := by simp [a, hT.le]
  have han : a n = T := min_eq_right ((div_le_iff₀ hL).mp (Nat.le_ceil (T / L)))
  have hF_cc : IntegrableOn F (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hF
  have hint : ∀ k < n, IntervalIntegrable F volume (a k) (a (k + 1)) := fun k _ ↦ by
    rw [intervalIntegrable_iff]
    refine hF_cc.mono_set (Set.uIoc_subset_uIcc.trans fun s hs ↦ ?_)
    have hak0 : 0 ≤ a k := le_min (by positivity) hT.le
    have hak10 : 0 ≤ a (k + 1) := le_min (by positivity) hT.le
    exact ⟨le_trans (le_min hak0 hak10) hs.1,
      le_trans hs.2 (max_le (min_le_right _ _) (min_le_right _ _))⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hint
  rw [ha0, han, intervalIntegral.integral_of_le hT.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : a j.1 ≤ a (j.1 + 1) := by
    dsimp only [a]; push_cast; exact min_le_min_right T (by nlinarith)
  rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  dsimp only [a, timeSlice]
  push_cast
  rcases le_or_gt ((j.1 : ℝ) * L) T with hjT | hjT
  · rw [min_eq_left hjT]
  · have he1 : Set.Ioo (min ((j.1 : ℝ) * L) T) (min (((j.1 : ℝ) + 1) * L) T) = ∅ :=
      Set.Ioo_eq_empty (not_lt.mpr (by rw [min_eq_right hjT.le, min_eq_right (by linarith)]))
    have he2 : Set.Ioo ((j.1 : ℝ) * L) (min (((j.1 : ℝ) + 1) * L) T) = ∅ :=
      Set.Ioo_eq_empty (not_lt.mpr ((min_le_right _ _).trans hjT.le))
    rw [he1, he2]

private lemma slice_cross_zero {T L : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u v : L2Interval T) :
    ∫ t in timeSlice T L 0, u t * shiftDelayCLM hL hT v t = 0 := by
  have hsub : timeSlice T L 0 ⊆ Set.Ioo 0 T := fun t ht ↦
    ⟨by simpa [timeSlice_def] using ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hcoe : ∀ᵐ t ∂volume.restrict (timeSlice T L 0),
      shiftDelayCLM hL hT v t = if L < t then v (t - L) else 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (coeFn_shiftDelayCLM hL hT v)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hcoe, ae_restrict_mem (measurableSet_Ioo : MeasurableSet (timeSlice T L 0))]
    with t ht ht_mem
  have hLt : ¬ (L < t) := by
    have h2 : t < min (((0 : ℕ) + 1 : ℝ) * L) T := ht_mem.2
    have h3 : min (((0 : ℕ) + 1 : ℝ) * L) T ≤ L := by simp
    linarith
  simp [ht, hLt]

private lemma abs_slice_cross_succ_le {T L : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u v : L2Interval T) (k : ℕ) (hk : k + 1 < numTimeSlices T L) :
    |∫ t in timeSlice T L (k + 1), u t * shiftDelayCLM hL hT v t| ≤
      Real.sqrt (∫ t in timeSlice T L (k + 1), (u t) ^ 2) *
        Real.sqrt (∫ t in timeSlice T L k, (v t) ^ 2) := by
  have hk_lt_T : ((k : ℝ) + 1) * L < T := by
    by_contra hge
    have hceil : numTimeSlices T L ≤ k + 1 :=
      Nat.ceil_le.mpr ((div_le_iff₀ hL).mpr (by push_cast; linarith))
    omega
  have hsub_succ : timeSlice T L (k + 1) ⊆ Set.Ioo 0 T := fun t ht ↦
    ⟨lt_of_le_of_lt (by positivity) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hsub_k : timeSlice T L k ⊆ Set.Ioo 0 T := fun t ht ↦
    ⟨lt_of_le_of_lt (by positivity) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hcongr : ∫ t in timeSlice T L (k + 1), u t * shiftDelayCLM hL hT v t =
      ∫ t in timeSlice T L (k + 1), u t * v (t - L) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_succ le_rfl) (coeFn_shiftDelayCLM hL hT v),
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (timeSlice T L (k + 1)))]
      with t ht ht_mem
    have hLt : L < t := by
      have h1 : ((k + 1 : ℕ) : ℝ) * L < t := ht_mem.1
      push_cast at h1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * L := by positivity
      linarith
    simp [ht, hLt]
  rw [hcongr]
  let b : ℝ := min (((k + 1 : ℕ) : ℝ) * L + L) T
  have hts_eq : timeSlice T L (k + 1) = Set.Ioo (((k + 1 : ℕ) : ℝ) * L) b := by
    simp [timeSlice, b, add_one_mul]
  have hu_lp : MemLp u 2 (volume.restrict (timeSlice T L (k + 1))) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono hsub_succ le_rfl)
  have hv_src_sub : Set.Ioo (((k + 1 : ℕ) : ℝ) * L - L) (b - L) ⊆ timeSlice T L k := by
    intro s hs
    rw [timeSlice_def, min_eq_left hk_lt_T.le]
    refine ⟨by push_cast at hs; linarith [hs.1], ?_⟩
    have hb_le : b ≤ (((k + 1 : ℕ) : ℝ) * L + L) := min_le_left _ _
    push_cast at hs hb_le
    linarith [hs.2]
  have hv_lp_src : MemLp v 2 (volume.restrict (Set.Ioo (((k + 1 : ℕ) : ℝ) * L - L) (b - L))) :=
    ((Lp.memLp v).mono_measure (Measure.restrict_mono hsub_k le_rfl)).mono_measure
      (Measure.restrict_mono hv_src_sub le_rfl)
  have hv_lp_shift : MemLp (fun t : ℝ ↦ v (t - L)) 2 (volume.restrict (timeSlice T L (k + 1))) := by
    rw [hts_eq]
    exact hv_lp_src.comp_measurePreserving
      (measurePreserving_shift (a := ((k + 1 : ℕ) : ℝ) * L) (b := b) (L := L))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_lp hv_lp_shift
  have hshift_sq : ∫ t in timeSlice T L (k + 1), (v (t - L)) ^ 2 ≤
      ∫ s in timeSlice T L k, (v s) ^ 2 := by
    have ha_le_b : ((k + 1 : ℕ) : ℝ) * L ≤ b :=
      le_min (by linarith) (by push_cast; exact hk_lt_T.le)
    rw [hts_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha_le_b,
      intervalIntegral.integral_comp_sub_right (fun s ↦ (v s) ^ 2) L,
      intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_mono_set
      (((Lp.memLp v).mono_measure (Measure.restrict_mono hsub_k le_rfl)).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun s hs ↦ hv_src_sub hs)
  have hnn1 : 0 ≤ ∫ t in timeSlice T L (k + 1), (u t) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ t in timeSlice T L k, (v t) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hsq_bound : (∫ t in timeSlice T L (k + 1), u t * v (t - L)) ^ 2 ≤
      (Real.sqrt (∫ t in timeSlice T L (k + 1), (u t) ^ 2) *
        Real.sqrt (∫ t in timeSlice T L k, (v t) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    exact hcs.trans (mul_le_mul_of_nonneg_left hshift_sq hnn1)
  have habs := sq_le_sq.mp hsq_bound
  rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs

/-- **Aimi–Steinbach–Urzúa-Torres–Zank `L^2(\Sigma)`-ellipticity of the energetic bilinear form**
(``, Eq. ``):
for all `w \in L^2(\Sigma)`,
`\sin^2(\pi / (2 (n + 1))) ‖w‖_{L^2(\Sigma)}^2 \le a(w, w)` with `n = \lceil T / L \rceil`. -/
theorem theorem_aimi_ellipticity {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 * ‖w‖ ^ 2 ≤
      energeticForm hL hT w w := by
  have hm_pos : 0 < numTimeSlices T L := numTimeSlices_pos hL hT
  set w₀ := (WithLp.ofLp w).1
  set wL := (WithLp.ofLp w).2
  have h2a : 2 * energeticForm hL hT w w =
      ‖w₀‖ ^ 2 + ‖wL‖ ^ 2 +
        (∫ t in Set.Ioo 0 T, w₀ t * shiftDelayCLM hL hT wL t) +
        (∫ t in Set.Ioo 0 T, wL t * shiftDelayCLM hL hT w₀ t) := by
    rw [energeticForm_apply, inner_l2Sigma, WithLp.ofLp_fst (dtSingleLayerOp hL hT w),
      WithLp.ofLp_snd (dtSingleLayerOp hL hT w), dtSingleLayerOp_fst, dtSingleLayerOp_snd,
      ← WithLp.ofLp_fst, ← WithLp.ofLp_snd,
      inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      inner_l2Interval w₀ (shiftDelayCLM hL hT wL),
      inner_l2Interval wL (shiftDelayCLM hL hT w₀)]
    have hcomm1 : ∫ t in Set.Ioo 0 T, shiftDelayCLM hL hT wL t * w₀ t =
        ∫ t in Set.Ioo 0 T, w₀ t * shiftDelayCLM hL hT wL t :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    have hcomm2 : ∫ t in Set.Ioo 0 T, shiftDelayCLM hL hT w₀ t * wL t =
        ∫ t in Set.Ioo 0 T, wL t * shiftDelayCLM hL hT w₀ t :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    linarith
  let a₀ : Fin (numTimeSlices T L) → ℝ :=
    fun j ↦ Real.sqrt (∫ t in timeSlice T L j.1, (w₀ t) ^ 2)
  let aL : Fin (numTimeSlices T L) → ℝ :=
    fun j ↦ Real.sqrt (∫ t in timeSlice T L j.1, (wL t) ^ 2)
  have ha₀_sq : ∑ j : Fin (numTimeSlices T L), (a₀ j) ^ 2 = ‖w₀‖ ^ 2 := by
    rw [norm_sq_l2Interval, sum_setIntegral_timeSlice hL hT (Lp.memLp w₀).integrable_sq]
    exact Finset.sum_congr rfl fun j _ ↦
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have haL_sq : ∑ j : Fin (numTimeSlices T L), (aL j) ^ 2 = ‖wL‖ ^ 2 := by
    rw [norm_sq_l2Interval, sum_setIntegral_timeSlice hL hT (Lp.memLp wL).integrable_sq]
    exact Finset.sum_congr rfl fun j _ ↦
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hcross1_int : IntegrableOn (fun t ↦ w₀ t * shiftDelayCLM hL hT wL t) (Set.Ioo 0 T) volume :=
    (Lp.memLp w₀).integrable_mul (Lp.memLp (shiftDelayCLM hL hT wL))
  have hcross2_int : IntegrableOn (fun t ↦ wL t * shiftDelayCLM hL hT w₀ t) (Set.Ioo 0 T) volume :=
    (Lp.memLp wL).integrable_mul (Lp.memLp (shiftDelayCLM hL hT w₀))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let x₁ : Fin (n + 1) → ℝ := fun j ↦
    if j.1 % 2 = 0 then a₀ (j.cast hn.symm) else aL (j.cast hn.symm)
  let x₂ : Fin (n + 1) → ℝ := fun j ↦
    if j.1 % 2 = 0 then aL (j.cast hn.symm) else a₀ (j.cast hn.symm)
  have hx_dot_sum : dotProduct x₁ x₁ + dotProduct x₂ x₂ = ‖w₀‖ ^ 2 + ‖wL‖ ^ 2 := by
    have hpt : ∀ j : Fin (n + 1), (x₁ j) ^ 2 + (x₂ j) ^ 2 =
        (a₀ (j.cast hn.symm)) ^ 2 + (aL (j.cast hn.symm)) ^ 2 := fun j ↦ by
      dsimp only [x₁, x₂]
      by_cases he : j.1 % 2 = 0
      · simp [he]
      · simp [he, add_comm]
    have hcast_sum : ∑ j : Fin (n + 1), ((a₀ (j.cast hn.symm)) ^ 2 + (aL (j.cast hn.symm)) ^ 2) =
        ∑ j : Fin (numTimeSlices T L), ((a₀ j) ^ 2 + (aL j) ^ 2) :=
      Finset.sum_bij (fun j _ ↦ j.cast hn.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun j _ ↦ ⟨j.cast hn, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ rfl)
    calc dotProduct x₁ x₁ + dotProduct x₂ x₂
        = ∑ j : Fin (n + 1), ((x₁ j) ^ 2 + (x₂ j) ^ 2) := by
            simp [dotProduct, sq, Finset.sum_add_distrib]
      _ = ∑ j : Fin (n + 1), ((a₀ (j.cast hn.symm)) ^ 2 + (aL (j.cast hn.symm)) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = ‖w₀‖ ^ 2 + ‖wL‖ ^ 2 := by rw [hcast_sum, Finset.sum_add_distrib, ha₀_sq, haL_sq]
  have hx_offdiag : ∀ k : Fin n,
      x₁ k.castSucc * x₁ k.succ + x₂ k.castSucc * x₂ k.succ =
        a₀ ⟨k.1 + 1, by omega⟩ * aL ⟨k.1, by omega⟩ +
          aL ⟨k.1 + 1, by omega⟩ * a₀ ⟨k.1, by omega⟩ := fun k ↦ by
    dsimp only [x₁, x₂]
    have hcs : k.castSucc.cast hn.symm = ⟨k.1, by omega⟩ := by ext; simp
    have hsu : k.succ.cast hn.symm = ⟨k.1 + 1, by omega⟩ := by ext; simp
    rw [hcs, hsu, Fin.val_castSucc, Fin.val_succ]
    by_cases he : k.1 % 2 = 0
    · have hne : (k.1 + 1) % 2 ≠ 0 := by omega
      simp only [he, hne, ↓reduceIte]
      ring
    · have he1 : (k.1 + 1) % 2 = 0 := by omega
      simp only [he, he1, ↓reduceIte]
      ring
  have hcross_lower :
      -(∑ k : Fin n, (a₀ ⟨k.1 + 1, by omega⟩ * aL ⟨k.1, by omega⟩ +
          aL ⟨k.1 + 1, by omega⟩ * a₀ ⟨k.1, by omega⟩)) ≤
        (∫ t in Set.Ioo 0 T, w₀ t * shiftDelayCLM hL hT wL t) +
          (∫ t in Set.Ioo 0 T, wL t * shiftDelayCLM hL hT w₀ t) := by
    rw [sum_setIntegral_timeSlice hL hT hcross1_int,
      sum_setIntegral_timeSlice hL hT hcross2_int, ← Finset.sum_add_distrib]
    let g : ℕ → ℝ := fun r ↦
      (∫ t in timeSlice T L r, w₀ t * shiftDelayCLM hL hT wL t) +
        (∫ t in timeSlice T L r, wL t * shiftDelayCLM hL hT w₀ t)
    have hg0 : g 0 = 0 := by simp [g, slice_cross_zero hL hT]
    have hreindex : (∑ j : Fin (numTimeSlices T L), g j.1) = ∑ k : Fin n, g (k.1 + 1) := by
      have hc : (∑ j : Fin (numTimeSlices T L), g j.1) = ∑ j : Fin (n + 1), g j.1 :=
        Finset.sum_bij (fun j _ ↦ j.cast hn) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
          (fun j _ ↦ ⟨j.cast hn.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ rfl)
      rw [hc, Fin.sum_univ_succ, Fin.val_zero, hg0, zero_add]
      rfl
    change _ ≤ ∑ j : Fin (numTimeSlices T L), g j.1
    rw [hreindex, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hb1 := neg_le_of_abs_le (abs_slice_cross_succ_le hL hT w₀ wL k.1 (by omega))
    have hb2 := neg_le_of_abs_le (abs_slice_cross_succ_le hL hT wL w₀ k.1 (by omega))
    dsimp only [g, a₀, aL]
    linarith
  have hquad_id :
      (1 / 2 : ℝ) * (dotProduct x₁ ((Matrix.poissonTridiag (n + 1)).mulVec x₁) +
        dotProduct x₂ ((Matrix.poissonTridiag (n + 1)).mulVec x₂)) ≤
        2 * energeticForm hL hT w w := by
    have htrid : ∀ c : Fin (n + 1) → ℝ,
        dotProduct c ((Matrix.poissonTridiag (n + 1)).mulVec c) =
          2 * dotProduct c c - 2 * ∑ k : Fin n, c k.castSucc * c k.succ := fun c ↦ by
      have hp := Matrix.dotProduct_mulVec_poissonTridiag_succ n c
      have h1 := Fin.sum_univ_succ fun i : Fin (n + 1) ↦ (c i) ^ 2
      have h2 := Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ (c i) ^ 2
      have hdot : dotProduct c c = ∑ i : Fin (n + 1), (c i) ^ 2 := by
        simp [dotProduct, sq]
      have hmid : (∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2) =
          (∑ k : Fin n, (c k.succ) ^ 2) + (∑ k : Fin n, (c k.castSucc) ^ 2) -
            2 * ∑ k : Fin n, c k.castSucc * c k.succ := by
        have hpt : ∀ k : Fin n, (c k.succ - c k.castSucc) ^ 2 =
            (c k.succ) ^ 2 + (c k.castSucc) ^ 2 - 2 * (c k.castSucc * c k.succ) := fun _ ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    rw [htrid x₁, htrid x₂]
    have hsum_off : (∑ k : Fin n, x₁ k.castSucc * x₁ k.succ) +
        (∑ k : Fin n, x₂ k.castSucc * x₂ k.succ) =
        ∑ k : Fin n, (a₀ ⟨k.1 + 1, by omega⟩ * aL ⟨k.1, by omega⟩ +
          aL ⟨k.1 + 1, by omega⟩ * a₀ ⟨k.1, by omega⟩) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hx_offdiag k
    linarith [hx_dot_sum, hcross_lower, h2a]
  have hray1 := (Matrix.isSymm_poissonTridiag (n + 1)).minEigenvalue_mul_dotProduct_le x₁
  have hray2 := (Matrix.isSymm_poissonTridiag (n + 1)).minEigenvalue_mul_dotProduct_le x₂
  have hmin_eq : (Matrix.isSymm_poissonTridiag (n + 1)).minEigenvalue =
      4 * Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 := by
    rw [Matrix.minEigenvalue_poissonTridiag (n + 1)]
    have hn_eq : (n + 1 : ℕ) = numTimeSlices T L := hn.symm
    rw [hn_eq]
  rw [hmin_eq] at hray1 hray2
  have hray_sum :
      4 * Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 *
        (dotProduct x₁ x₁ + dotProduct x₂ x₂) ≤
        dotProduct x₁ ((Matrix.poissonTridiag (n + 1)).mulVec x₁) +
          dotProduct x₂ ((Matrix.poissonTridiag (n + 1)).mulVec x₂) := by
    linarith [hray1, hray2]
  rw [hx_dot_sum, ← norm_sq_l2Sigma w] at hray_sum
  linarith [hquad_id, hray_sum]

/-- Strict positivity of the Aimi ellipticity constant `\sin^2(\pi / (2(n + 1))) > 0`. -/
theorem sin_sq_aimi_pos {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    0 < Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 := by
  have hm : (1 : ℝ) ≤ (numTimeSlices T L : ℝ) := by exact_mod_cast numTimeSlices_pos hL hT
  have hang_pos : 0 < Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1)) := by positivity
  have hang_lt : Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt)

/-- Coercivity (`IsCoercive`) of the energetic bilinear form `a` on `L^2(\Sigma)`. -/
theorem isCoercive_energeticForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsCoercive (energeticForm hL hT) :=
  ⟨Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2, sin_sq_aimi_pos hL hT, fun w ↦ by
    simpa only [mul_assoc, ← sq] using theorem_aimi_ellipticity hL hT w⟩

/-- Lax–Milgram topological linear isomorphism `\partial_t V : L^2(\Sigma) \simeq_L L^2(\Sigma)`. -/
def dtSingleLayerCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) : L2Sigma T ≃L[ℝ] L2Sigma T :=
  (isCoercive_energeticForm hL hT).continuousLinearEquivOfBilin

/-- `dtSingleLayerCLE` coincides pointwise with `dtSingleLayerOp`. -/
@[simp]
theorem dtSingleLayerCLE_apply {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    dtSingleLayerCLE hL hT w = dtSingleLayerOp hL hT w :=
  ((isCoercive_energeticForm hL hT).unique_continuousLinearEquivOfBilin fun v ↦ by
    rw [energeticForm_apply, real_inner_comm]).symm

/-- Coercion of `dtSingleLayerCLE` to a continuous linear map is `dtSingleLayerOp`. -/
@[simp]
theorem toContinuousLinearMap_dtSingleLayerCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (dtSingleLayerCLE hL hT).toContinuousLinearMap = dtSingleLayerOp hL hT :=
  ContinuousLinearMap.ext fun w ↦ dtSingleLayerCLE_apply hL hT w

end EnergeticEllipticity

end Papers.arxiv_2106_01646
