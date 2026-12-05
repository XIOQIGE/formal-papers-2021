module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2111_05121.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Continuous Stability and Local-Term Reduction for Derivative-Memory Problems

Continuous-time stability theory and local-term reductions for first-order Volterra
integrodifferential Cauchy problems with solution derivative memory
$B u'(t) + \int_0^t k(t - s)\, C u'(s)\,ds + A u(t) = f(t)$ ($t > 0$), $u(0) = u_0$, on general
real Hilbert spaces $H$ without finite-dimensionality hypotheses.

## Main declarations

* `Papers.arxiv_2111_05121.isPositiveTypeKernelOn_mono`,
  `Papers.arxiv_2111_05121.isPositiveTypeKernel_of_continuousOn_Ici_halanay`,
  `Papers.arxiv_2111_05121.integral_mul_kernel_nonneg_of_halanay`,
  `Papers.arxiv_2111_05121.integral_mul_kernel_nonneg_of_contDiffOn`,
  `Papers.arxiv_2111_05121.integral_inner_kernel_nonneg_of_halanay`,
  `Papers.arxiv_2111_05121.integral_inner_kernel_nonneg_of_contDiffOn`:
  horizon restriction for positive-type kernels and scalar/Hilbert-space positive-type integral
  inequalities from Halanay's criterion ($k \ge 0$, $k' \le 0$, $k'' \ge 0$ on $(0, \infty)$).
* `Papers.arxiv_2111_05121.hasDerivWithinAt_half_deformedNorm_sq`,
  `Papers.arxiv_2111_05121.hasDerivAt_half_deformedNorm_sq`,
  `Papers.arxiv_2111_05121.deriv_half_deformedNorm_sq_add_memory_le`,
  `Papers.arxiv_2111_05121.integral_deformedNorm_add_memory_le_quarter_inv`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_le_of_isDerivativeMemorySolOn`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_le_of_isDerivativeMemorySol`:
  weighted-energy derivative identity, pointwise and integrated energy-dissipation inequalities,
  and continuous a priori stability estimate
  $\|u(t)\|_A^2 \le \|u_0\|_A^2 + \frac{1}{2} \int_0^t \|f(s)\|_{B^{-1}}^2\,ds$ on finite
  horizons and on the half-line.
* `Papers.arxiv_2111_05121.integral_smul_derivWithin_eq_sub`,
  `Papers.arxiv_2111_05121.integral_dirac_add_withDensity_derivWithin_eq`,
  `Papers.arxiv_2111_05121.IsCoerciveSelfAdjoint.add_smul_of_nonneg`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySolOn_add_const_iff`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySol_add_const_iff`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySolOn_localShift_iff`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySol_localShift_iff`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySolOn_localShift_measure_iff`,
  `Papers.arxiv_2111_05121.isDerivativeMemorySol_localShift_measure_iff`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_le_of_localShift_measure_on`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_le_of_localShift_measure`:
  exact evaluation of constant and $\delta_0$-mass kernel components, repaired operator and
  right-hand-side transition equivalences ($B \mapsto B + \gamma_2 C$, $A \mapsto A + \gamma_1 C$,
  $f(t) \mapsto f(t) + \gamma_1 C u_0$), coercivity preservation, and shifted stability estimates.
* `Papers.arxiv_2111_05121.exists_nonscalar_hilbert_derivativeMemory_witness`:
  joint intended-domain consistency witness on an arbitrary nontrivial real Hilbert space product
  with non-scalar coercive self-adjoint operators.

## Source correspondence

Corresponds to Section 2 of `arXiv:2111.05121v1` (`atxiv.tex`):
* Equations `2.4`–`2.5`: `isPositiveTypeKernelOn_mono`,
  `isPositiveTypeKernel_of_continuousOn_Ici_halanay`, `integral_mul_kernel_nonneg_of_halanay`,
  `integral_mul_kernel_nonneg_of_contDiffOn`, `integral_inner_kernel_nonneg_of_halanay`,
  `integral_inner_kernel_nonneg_of_contDiffOn`.
* Theorem 1 and equation `2.6`: `hasDerivWithinAt_half_deformedNorm_sq`,
  `hasDerivAt_half_deformedNorm_sq`, `deriv_half_deformedNorm_sq_add_memory_le`,
  `integral_deformedNorm_add_memory_le_quarter_inv`,
  `deformedNorm_sq_le_of_isDerivativeMemorySolOn`, `deformedNorm_sq_le_of_isDerivativeMemorySol`.
* Equations `2.7`–`2.8`: `integral_smul_derivWithin_eq_sub`,
  `integral_dirac_add_withDensity_derivWithin_eq`, `IsCoerciveSelfAdjoint.add_smul_of_nonneg`,
  `isDerivativeMemorySolOn_add_const_iff`, `isDerivativeMemorySol_add_const_iff`,
  `isDerivativeMemorySolOn_localShift_iff`, `isDerivativeMemorySol_localShift_iff`,
  `isDerivativeMemorySolOn_localShift_measure_iff`, `isDerivativeMemorySol_localShift_measure_iff`,
  `deformedNorm_sq_le_of_localShift_measure_on`, `deformedNorm_sq_le_of_localShift_measure`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2111_05121

/-! ### 1. Positive-Type Horizon Restriction and Halanay's Criterion -/

section HalanayAndRestriction

/-- A positive-type Volterra kernel on `[0, T]` remains of positive type on every subhorizon
`[0, t]` with `0 ≤ t ≤ T`. -/
theorem isPositiveTypeKernelOn_mono {k : ℝ → ℝ} {t T : ℝ}
    (hk : MeasureTheory.IsPositiveTypeKernelOn k T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    MeasureTheory.IsPositiveTypeKernelOn k t := by
  rw [MeasureTheory.isPositiveTypeKernelOn_iff]
  refine ⟨hk.integrableOn.mono_set (Set.Ioc_subset_Ioc_right htT), fun ψ hψ ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · let ψext : ℝ → ℝ := fun s ↦ ψ (Set.projIcc 0 t ht0 s)
    have hψext_cont : Continuous ψext :=
      hψ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (Set.projIcc 0 t ht0 s).2
    have hψext_eq : ∀ s ∈ Set.Icc 0 t, ψext s = ψ s :=
      fun s hs ↦ by simp [ψext, Set.projIcc_of_mem ht0 hs]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht0⟩)
    have hψext_bound : ∀ s : ℝ, |ψext s| ≤ M :=
      fun s ↦ hM (Set.projIcc 0 t ht0 s) (Set.projIcc 0 t ht0 s).2
    let χ : ℕ → ℝ → ℝ := fun n s ↦ max (min 1 (1 - ((n : ℝ) + 1) * (s - t))) 0
    have hχ_cont : ∀ n : ℕ, Continuous (χ n) := fun n ↦ by dsimp only [χ]; fun_prop
    have hχ_nonneg : ∀ n s, 0 ≤ χ n s := fun _ _ ↦ le_max_right _ _
    have hχ_le_one : ∀ n s, χ n s ≤ 1 := fun _ _ ↦ max_le (min_le_left _ _) zero_le_one
    have hχ_eq_one : ∀ n {s : ℝ}, s ≤ t → χ n s = 1 := fun n s hst ↦ by
      have hsub : s - t ≤ 0 := sub_nonpos.mpr hst
      have hmul : ((n : ℝ) + 1) * (s - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
      have hge : 1 ≤ 1 - ((n : ℝ) + 1) * (s - t) := by linarith
      simp [χ, min_eq_left hge]
    have hχ_ev_zero : ∀ {s : ℝ}, t < s → ∀ᶠ n in atTop, χ n s = 0 := fun {s} hts ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hts)
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have h1 : 1 < ((n : ℝ) + 1) * (s - t) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        calc (1 : ℝ) = ((N : ℝ) + 1) * ((N : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
          _ < ((N : ℝ) + 1) * (s - t) :=
              mul_lt_mul_of_pos_left (by simpa [one_div] using hN) hN_pos
          _ ≤ ((n : ℝ) + 1) * (s - t) :=
              mul_le_mul_of_nonneg_right hN_le (sub_pos.mpr hts).le
      have hmin : min 1 (1 - ((n : ℝ) + 1) * (s - t)) ≤ 0 := min_le_of_right_le (by linarith)
      exact max_eq_right hmin
    let ψn : ℕ → ℝ → ℝ := fun n s ↦ χ n s * ψext s
    have hψn_cont : ∀ n : ℕ, Continuous (ψn n) := fun n ↦ (hχ_cont n).mul hψext_cont
    have hψn_bound : ∀ n s, |ψn n s| ≤ M := fun n s ↦ by
      rw [show ψn n s = χ n s * ψext s from rfl, abs_mul, abs_of_nonneg (hχ_nonneg n s)]
      calc χ n s * |ψext s| ≤ 1 * M :=
            mul_le_mul (hχ_le_one n s) (hψext_bound s) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    let F : ℕ → ℝ → ℝ := fun n s ↦ ψn n s * ∫ r in (0 : ℝ)..s, k (s - r) * ψn n r
    let G : ℝ → ℝ := fun s ↦ if s ≤ t then ψ s * ∫ r in (0 : ℝ)..s, k (s - r) * ψ r else 0
    have hFG_le : ∀ n {s : ℝ}, s ∈ Set.Icc 0 t → F n s = G s := fun n {s} hs ↦ by
      have hψn_s : ψn n s = ψ s := by simp [ψn, hχ_eq_one n hs.2, hψext_eq s hs]
      have h_in : ∫ r in (0 : ℝ)..s, k (s - r) * ψn n r = ∫ r in (0 : ℝ)..s, k (s - r) * ψ r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hr
        have hr_mem : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans hs.2⟩
        simp [ψn, hχ_eq_one n hr_mem.2, hψext_eq r hr_mem]
      simp [F, G, hs.2, hψn_s, h_in]
    have hnonneg_n : ∀ n : ℕ, 0 ≤ ∫ s in (0 : ℝ)..T, F n s := fun n ↦
      hk.integral_nonneg (hψn_cont n).continuousOn
    have hk_abs : IntegrableOn (fun u ↦ |k u|) (Set.Ioc 0 T) :=
      IntegrableOn.congr_fun hk.integrableOn.norm (fun _ _ ↦ Real.norm_eq_abs _)
        measurableSet_Ioc
    let B : ℝ := M ^ 2 * ∫ u in Set.Ioc 0 T, |k u|
    have h_tend : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, F n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..T, G s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
        intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦ ?_
        rw [Set.uIoc_of_le (ht0.trans htT)]
        exact (MeasureTheory.intervalIntegrable_mul_integral_kernel_sub_mul (ht0.trans htT)
          hk.integrableOn (hψn_cont n).continuousOn).1.1
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards with s hs
        rw [Set.uIoc_of_le (ht0.trans htT)] at hs
        have hdom_r : IntervalIntegrable (fun r ↦ |k (s - r)| * M) volume 0 s := by
          simpa only [smul_eq_mul] using MeasureTheory.intervalIntegrable_kernel_sub_smul hk_abs
            (continuousOn_const (c := M)) (Set.Ioc_subset_Icc_self hs)
        have h_norm_le : ‖∫ r in (0 : ℝ)..s, k (s - r) * ψn n r‖ ≤
            ∫ r in (0 : ℝ)..s, |k (s - r)| * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1.le ?_ hdom_r
          filter_upwards with r _
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hψn_bound n r) (abs_nonneg _)
        have hcomp_r : ∫ r in (0 : ℝ)..s, |k (s - r)| * M = M * ∫ u in Set.Ioc 0 s, |k u| := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_comp_sub_left (fun u ↦ |k u|) s]
          simp only [sub_zero, sub_self, intervalIntegral.integral_of_le hs.1.le]; ring
        have hmono_k : ∫ u in Set.Ioc 0 s, |k u| ≤ ∫ u in Set.Ioc 0 T, |k u| :=
          setIntegral_mono_set hk_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc_right hs.2 hx)
        calc ‖F n s‖ = |ψn n s| * ‖∫ r in (0 : ℝ)..s, k (s - r) * ψn n r‖ := by
              simp [F, Real.norm_eq_abs]
          _ ≤ M * (M * ∫ u in Set.Ioc 0 T, |k u|) :=
              mul_le_mul (hψn_bound n s)
                (h_norm_le.trans (hcomp_r.le.trans (mul_le_mul_of_nonneg_left hmono_k hM_nn)))
                (norm_nonneg _) hM_nn
          _ = B := by dsimp only [B]; ring
      · filter_upwards with s hs
        rw [Set.uIoc_of_le (ht0.trans htT)] at hs
        rcases le_or_gt s t with hst | hts
        · exact tendsto_const_nhds.congr fun n ↦ (hFG_le n ⟨hs.1.le, hst⟩).symm
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hχ_ev_zero hts] with n hχ0
          simp [F, G, ψn, hχ0, hts.not_ge]
    have hG_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, G s :=
      ge_of_tendsto h_tend (Eventually.of_forall hnonneg_n)
    have hG_left_int : IntervalIntegrable G volume 0 t := by
      have h_base : IntervalIntegrable (fun s ↦ ψ s * ∫ r in (0 : ℝ)..s, k (s - r) * ψ r)
          volume 0 t :=
        MeasureTheory.intervalIntegrable_mul_integral_kernel_sub_mul ht0
          (hk.integrableOn.mono_set (Set.Ioc_subset_Ioc_right htT)) hψ
      refine h_base.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht0] at hs
      simp [G, hs.2]
    have hG_right_int : IntervalIntegrable G volume t T := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le htT] at hs
      simp [G, hs.1.not_ge]
    have hG_right_eq : ∫ s in t..T, G s = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards with s hs
      rw [Set.uIoc_of_le htT] at hs
      simp [G, hs.1.not_ge]
    have hG_left_eq : ∫ s in (0 : ℝ)..t, G s =
        ∫ s in (0 : ℝ)..t, ψ s * ∫ r in (0 : ℝ)..s, k (s - r) * ψ r := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht0] at hs
      simp [G, hs.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals hG_left_int hG_right_int,
      hG_left_eq, hG_right_eq, add_zero] at hG_nonneg
    exact hG_nonneg

/-- If `k` is continuous on `[0, ∞)` and `C^2` on `(0, ∞)` with `k ≥ 0`, `k' ≤ 0`, and `k'' ≥ 0` on
`(0, ∞)`, then `k` is of positive type on the half-line. -/
theorem isPositiveTypeKernel_of_continuousOn_Ici_halanay {k : ℝ → ℝ}
    (hk_cont : ContinuousOn k (Set.Ici 0)) (hk_diff : ContDiffOn ℝ 2 k (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ deriv k t ≤ 0 ∧ 0 ≤ iteratedDeriv 2 k t) :
    MeasureTheory.IsPositiveTypeKernel k :=
  MeasureTheory.isPositiveTypeKernel_of_contDiffOn_halanay
    (fun _ _ ↦ (hk_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
    hk_diff hsign

/-- Scalar Volterra positive-type integral inequality under explicit Halanay derivative conditions
`k ≥ 0`, `k' ≤ 0`, `k'' ≥ 0` on `(0, ∞)`. -/
theorem integral_mul_kernel_nonneg_of_halanay {k k' k'' ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_cont : ContinuousOn k (Set.Ioi 0))
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ k' t ≤ 0 ∧ 0 ≤ k'' t)
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s :=
  (MeasureTheory.isPositiveTypeKernelOn_of_halanay hT hk_int hk_cont hk' hk'' hk''_cont
    hsign).integral_nonneg hψ

/-- Scalar Volterra positive-type integral inequality under `ContDiffOn ℝ 2` Halanay conditions
`k ≥ 0`, `deriv k ≤ 0`, `iteratedDeriv 2 k ≥ 0` on `(0, ∞)`. -/
theorem integral_mul_kernel_nonneg_of_contDiffOn {k ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_diff : ContDiffOn ℝ 2 k (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ deriv k t ≤ 0 ∧ 0 ≤ iteratedDeriv 2 k t)
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ψ t * ∫ s in (0 : ℝ)..t, k (t - s) * ψ s :=
  (MeasureTheory.isPositiveTypeKernelOn_of_contDiffOn_halanay hT hk_int hk_diff
    hsign).integral_nonneg hψ

/-- Hilbert-space Volterra positive-type integral inequality under explicit Halanay derivative
conditions `k ≥ 0`, `k' ≤ 0`, `k'' ≥ 0` on `(0, ∞)` (for any real inner product space). -/
theorem integral_inner_kernel_nonneg_of_halanay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k k' k'' : ℝ → ℝ} {Ψ : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_cont : ContinuousOn k (Set.Ioi 0))
    (hk' : ∀ t > 0, HasDerivAt k (k' t) t) (hk'' : ∀ t > 0, HasDerivAt k' (k'' t) t)
    (hk''_cont : ContinuousOn k'' (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ k' t ≤ 0 ∧ 0 ≤ k'' t)
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ :=
  (MeasureTheory.isPositiveTypeKernelOn_of_halanay hT hk_int hk_cont hk' hk'' hk''_cont
    hsign).integral_inner_nonneg hT hΨ

/-- Hilbert-space Volterra positive-type integral inequality under `ContDiffOn ℝ 2` Halanay
conditions `k ≥ 0`, `deriv k ≤ 0`, `iteratedDeriv 2 k ≥ 0` on `(0, ∞)`. -/
theorem integral_inner_kernel_nonneg_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℝ → ℝ} {Ψ : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hk_diff : ContDiffOn ℝ 2 k (Set.Ioi 0))
    (hsign : ∀ t > 0, 0 ≤ k t ∧ deriv k t ≤ 0 ∧ 0 ≤ iteratedDeriv 2 k t)
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) :
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, k (t - s) * ⟪Ψ s, Ψ t⟫_ℝ :=
  (MeasureTheory.isPositiveTypeKernelOn_of_contDiffOn_halanay hT hk_int hk_diff
    hsign).integral_inner_nonneg hT hΨ

end HalanayAndRestriction

/-! ### 2. Continuous-Time Energy Identity and A Priori Stability -/

section ContinuousStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Chain rule for the half-squared deformed norm: if `A` is self-adjoint and nonnegative and
`HasDerivWithinAt u w S t`, then `s ↦ (1 / 2) * A.deformedNorm (u s) ^ 2` has derivative
`⟪A (u t), w⟫_ℝ` within `S` at `t`. -/
theorem hasDerivWithinAt_half_deformedNorm_sq {A : H →L[ℝ] H}
    (hAsa : IsSelfAdjoint A) (hAnn : 0 ≤ A) {u : ℝ → H} {w : H} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u w S t) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (u s) ^ 2) ⟪A (u t), w⟫_ℝ S t := by
  have hinner_eq : (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (u s) ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * ⟪A (u s), u s⟫_ℝ := by
    ext s; rw [deformedNorm_sq_eq_inner hAnn (u s)]
  rw [hinner_eq]
  have hAu : HasDerivWithinAt (fun s ↦ A (u s)) (A w) S t :=
    A.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hpair := hAu.inner ℝ hu
  have hsymm : ⟪A (u t), w⟫_ℝ + ⟪A w, u t⟫_ℝ = 2 * ⟪A (u t), w⟫_ℝ := by
    rw [hAsa.isSymmetric.apply_clm w (u t), real_inner_comm w (A (u t)), two_mul]
  have hscaled := hpair.const_mul (1 / 2 : ℝ)
  simpa [hsymm] using hscaled

/-- Unconstrained-domain version of `hasDerivWithinAt_half_deformedNorm_sq`: if `A` is
self-adjoint and nonnegative and `HasDerivAt u w t`, then
`s ↦ (1 / 2) * A.deformedNorm (u s) ^ 2` has derivative `⟪A (u t), w⟫_ℝ` at `t`. -/
theorem hasDerivAt_half_deformedNorm_sq {A : H →L[ℝ] H}
    (hAsa : IsSelfAdjoint A) (hAnn : 0 ≤ A) {u : ℝ → H} {w : H} {t : ℝ}
    (hu : HasDerivAt u w t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (u s) ^ 2) ⟪A (u t), w⟫_ℝ t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢
  exact hasDerivWithinAt_half_deformedNorm_sq hAsa hAnn hu

omit [CompleteSpace H] in
private lemma continuousOn_forcing_of_isDerivativeMemorySolOn {B C A : H →L[ℝ] H}
    {k : ℝ → ℝ} {u : ℝ → H} {T : ℝ}
    (hk_int : IntegrableOn k (Set.Ioc 0 T)) (hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ B (derivWithin u (Set.Icc 0 T) s) +
      (∫ r in (0 : ℝ)..s, k (s - r) • C (derivWithin u (Set.Icc 0 T) r)) + A (u s))
      (Set.Icc 0 T) := by
  have hCu'_cont : ContinuousOn (fun s ↦ C (derivWithin u (Set.Icc 0 T) s)) (Set.Icc 0 T) :=
    C.continuous.comp_continuousOn hu'_cont
  have hconv_cont := MeasureTheory.continuousOn_integral_kernel_sub_smul hk_int hCu'_cont
  exact ((B.continuous.comp_continuousOn hu'_cont).add hconv_cont).add
    (A.continuous.comp_continuousOn hu_diff.continuousOn)

private lemma inner_A_add_memory_le_quarter_inv {A B C : H →L[ℝ] H} {νB : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {T s : ℝ} {u : ℝ → H}
    (hB : IsCoerciveSelfAdjoint B νB) (hCnn : 0 ≤ C) (hk : IntegrableOn k (Set.Ioc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
    (heq : B (derivWithin u (Set.Icc 0 T) s) +
      (∫ r in (0 : ℝ)..s, k (s - r) • C (derivWithin u (Set.Icc 0 T) r)) + A (u s) = f s)
    (hs : s ∈ Set.Icc 0 T) :
    ⟪A (u s), derivWithin u (Set.Icc 0 T) s⟫_ℝ +
        (∫ r in (0 : ℝ)..s, k (s - r) *
          ⟪CFC.sqrt C (derivWithin u (Set.Icc 0 T) r),
            CFC.sqrt C (derivWithin u (Set.Icc 0 T) s)⟫_ℝ) ≤
      (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  let u' : ℝ → H := derivWithin u (Set.Icc 0 T)
  have hCu'_cont : ContinuousOn (fun r ↦ C (u' r)) (Set.Icc 0 T) :=
    C.continuous.comp_continuousOn hu'_cont
  have h_inner_eq : ⟪B (u' s) + (∫ r in (0 : ℝ)..s, k (s - r) • C (u' r)) + A (u s), u' s⟫_ℝ =
      ⟪f s, u' s⟫_ℝ := congrArg (fun z ↦ ⟪z, u' s⟫_ℝ) heq
  have h_mem_eq : ⟪∫ r in (0 : ℝ)..s, k (s - r) • C (u' r), u' s⟫_ℝ =
      ∫ r in (0 : ℝ)..s, k (s - r) * ⟪CFC.sqrt C (u' r), CFC.sqrt C (u' s)⟫_ℝ := by
    have hi_r : IntervalIntegrable (fun r ↦ k (s - r) • C (u' r)) volume 0 s :=
      MeasureTheory.intervalIntegrable_kernel_sub_smul hk hCu'_cont hs
    have hcomm : (innerSL ℝ (u' s)) (∫ r in (0 : ℝ)..s, k (s - r) • C (u' r)) =
        ∫ r in (0 : ℝ)..s, (innerSL ℝ (u' s)) (k (s - r) • C (u' r)) :=
      ((innerSL ℝ (u' s)).intervalIntegral_comp_comm hi_r).symm
    simp only [innerSL_apply_apply] at hcomm
    rw [real_inner_comm] at hcomm
    rw [hcomm]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [real_inner_smul_right, ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hCnn,
      real_inner_comm]
  rw [inner_add_left, inner_add_left, h_mem_eq] at h_inner_eq
  have hyoung := inner_le_inner_add_quarter_deformedNorm_inv hB (f s) (u' s)
  linarith

/-- Pointwise weighted-energy differential inequality on `(0, T)`: for a finite-horizon solution
of the derivative-memory Cauchy problem with an $L^1(0, T)$ kernel `k` and coercive self-adjoint
operators `A, B, C`, at every `s ∈ Set.Ioo 0 T`,
`deriv (fun x ↦ (1 / 2) * A.deformedNorm (u x) ^ 2) s +`
`∫ r in 0..s, k (s - r) * ⟪CFC.sqrt C (u' r), CFC.sqrt C (u' s)⟫_ℝ`
`≤ (1 / 4) * (Ring.inverse B).deformedNorm (f s) ^ 2`. -/
theorem deriv_half_deformedNorm_sq_add_memory_le {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {T s : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hk : IntegrableOn k (Set.Ioc 0 T))
    (hsol : IsDerivativeMemorySolOn B C A k f u₀ T u) (hs : s ∈ Set.Ioo 0 T) :
    deriv (fun x ↦ (1 / 2 : ℝ) * A.deformedNorm (u x) ^ 2) s +
        ∫ r in (0 : ℝ)..s,
          k (s - r) * ⟪CFC.sqrt C (derivWithin u (Set.Icc 0 T) r),
            CFC.sqrt C (derivWithin u (Set.Icc 0 T) s)⟫_ℝ ≤
      (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  rw [isDerivativeMemorySolOn_iff] at hsol
  rcases hsol with ⟨hu_diff, hu'_cont, _, heq⟩
  have hs_Icc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
  have hs_Ioc : s ∈ Set.Ioc 0 T := Set.Ioo_subset_Ioc_self hs
  have hu_s : HasDerivAt u (derivWithin u (Set.Icc 0 T) s) s :=
    (hu_diff s hs_Icc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [(hasDerivAt_half_deformedNorm_sq hA.isSelfAdjoint hA.nonneg hu_s).deriv]
  exact inner_A_add_memory_le_quarter_inv hB hC.nonneg hk hu'_cont (heq s hs_Ioc) hs_Icc

/-- Integrated energy-dissipation inequality on `[0, t]` (`0 < t ≤ T`) for a finite-horizon
solution of the derivative-memory Cauchy problem with an $L^1(0, T)$ kernel `k`:
`(1 / 2) * (A.deformedNorm (u t) ^ 2 - A.deformedNorm u₀ ^ 2) +`
`∫ s in 0..t, ∫ r in 0..s, k (s - r) * ⟪CFC.sqrt C (u' r), CFC.sqrt C (u' s)⟫_ℝ`
`≤ (1 / 4) * ∫ s in 0..t, (Ring.inverse B).deformedNorm (f s) ^ 2`,
where interval integrability of `(Ring.inverse B).deformedNorm (f s) ^ 2` is derived from the
equation itself without external regularity hypotheses on `f`. -/
theorem integral_deformedNorm_add_memory_le_quarter_inv {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {T t : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hk : IntegrableOn k (Set.Ioc 0 T))
    (hsol : IsDerivativeMemorySolOn B C A k f u₀ T u) (ht : t ∈ Set.Ioc 0 T) :
    (1 / 2 : ℝ) * (A.deformedNorm (u t) ^ 2 - A.deformedNorm u₀ ^ 2) +
        ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          k (s - r) * ⟪CFC.sqrt C (derivWithin u (Set.Icc 0 T) r),
            CFC.sqrt C (derivWithin u (Set.Icc 0 T) s)⟫_ℝ ≤
      (1 / 4 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  rw [isDerivativeMemorySolOn_iff] at hsol
  rcases hsol with ⟨hu_diff, hu'_cont, hu0, heq⟩
  let u' : ℝ → H := derivWithin u (Set.Icc 0 T)
  let ftilde : ℝ → H :=
    fun s ↦ B (u' s) + (∫ r in (0 : ℝ)..s, k (s - r) • C (u' r)) + A (u s)
  have hftilde_cont : ContinuousOn ftilde (Set.Icc 0 T) :=
    continuousOn_forcing_of_isDerivativeMemorySolOn hk hu_diff hu'_cont
  have hBinv_nn : 0 ≤ Ring.inverse B := hB.ringInverse_isStrictlyPositive.nonneg
  have hftilde_norm_cont :
      ContinuousOn (fun s ↦ (Ring.inverse B).deformedNorm (ftilde s) ^ 2) (Set.Icc 0 T) := by
    have heq_in : (fun s ↦ (Ring.inverse B).deformedNorm (ftilde s) ^ 2) =
        fun s ↦ ⟪Ring.inverse B (ftilde s), ftilde s⟫_ℝ := by
      ext s; exact deformedNorm_sq_eq_inner hBinv_nn (ftilde s)
    rw [heq_in]
    exact ((Ring.inverse B).continuous.comp_continuousOn hftilde_cont).inner hftilde_cont
  have hf_eq_on : ∀ s ∈ Set.Ioc 0 t, f s = ftilde s :=
    fun s hs ↦ (heq s ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hf_norm_int :
      IntervalIntegrable (fun s ↦ (Ring.inverse B).deformedNorm (f s) ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    have hftilde_int :
        IntegrableOn (fun s ↦ (Ring.inverse B).deformedNorm (ftilde s) ^ 2) (Set.Ioc 0 t) :=
      (hftilde_norm_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact hftilde_int.congr_fun
      (fun s hs ↦ by rw [hf_eq_on s hs]) measurableSet_Ioc
  have hAu'_cont : ContinuousOn (fun s ↦ ⟪A (u s), u' s⟫_ℝ) (Set.Icc 0 t) :=
    (A.continuous.comp_continuousOn
      (hu_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))).inner
      (hu'_cont.mono (Set.Icc_subset_Icc_right ht.2))
  have hAu'_int : IntervalIntegrable (fun s ↦ ⟪A (u s), u' s⟫_ℝ) volume 0 t :=
    hAu'_cont.intervalIntegrable_of_Icc ht.1.le
  have h_ftc : ∫ s in (0 : ℝ)..t, ⟪A (u s), u' s⟫_ℝ =
      (1 / 2 : ℝ) * (A.deformedNorm (u t) ^ 2 - A.deformedNorm u₀ ^ 2) := by
    have hcont_g : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (u s) ^ 2) (Set.Icc 0 t) := by
      have heq_g : (fun s ↦ (1 / 2 : ℝ) * A.deformedNorm (u s) ^ 2) =
          fun s ↦ (1 / 2 : ℝ) * ⟪A (u s), u s⟫_ℝ := by
        ext s; rw [deformedNorm_sq_eq_inner hA.nonneg (u s)]
      rw [heq_g]
      exact continuousOn_const.mul
        ((A.continuous.comp_continuousOn
          (hu_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))).inner
          (hu_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)))
    have hderiv_g : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (fun x ↦ (1 / 2 : ℝ) * A.deformedNorm (u x) ^ 2) ⟪A (u s), u' s⟫_ℝ s := by
      intro s hs
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hu_s : HasDerivAt u (u' s) s :=
        (hu_diff s hs_T).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      exact hasDerivAt_half_deformedNorm_sq hA.isSelfAdjoint hA.nonneg hu_s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont_g hderiv_g hAu'_int, hu0]
    ring
  have hΨ_cont : ContinuousOn (fun s ↦ CFC.sqrt C (u' s)) (Set.Icc 0 t) :=
    (CFC.sqrt C).continuous.comp_continuousOn (hu'_cont.mono (Set.Icc_subset_Icc_right ht.2))
  have hmem_int :
      IntervalIntegrable (fun s ↦ ∫ r in (0 : ℝ)..s,
        k (s - r) * ⟪CFC.sqrt C (u' r), CFC.sqrt C (u' s)⟫_ℝ) volume 0 t :=
    MeasureTheory.intervalIntegrable_integral_kernel_sub_inner ht.1.le
      (hk.mono_set (Set.Ioc_subset_Ioc_right ht.2)) hΨ_cont
  have h_ptwise : ∀ s ∈ Set.Ioo 0 t,
      ⟪A (u s), u' s⟫_ℝ +
          (∫ r in (0 : ℝ)..s, k (s - r) * ⟪CFC.sqrt C (u' r), CFC.sqrt C (u' s)⟫_ℝ) ≤
        (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm (f s) ^ 2 := fun s hs ↦
    inner_A_add_memory_le_quarter_inv hB hC.nonneg hk hu'_cont
      (heq s ⟨hs.1, hs.2.le.trans ht.2⟩) ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have h_mono := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
    (hAu'_int.add hmem_int) (hf_norm_int.const_mul (1 / 4 : ℝ)) h_ptwise
  rw [intervalIntegral.integral_add hAu'_int hmem_int, h_ftc,
    intervalIntegral.integral_const_mul] at h_mono
  exact h_mono

/-- **Continuous stability estimate on `[0, T]`**: if `A, B, C` are coercive self-adjoint operators
on a real Hilbert space `H`, `k` is a positive-type kernel on `[0, T]`, and `u` satisfies
`IsDerivativeMemorySolOn B C A k f u₀ T u`, then for every `t ∈ (0, T]`,
`A.deformedNorm (u t) ^ 2 ≤ A.deformedNorm u₀ ^ 2 +`
`(1 / 2) * ∫ s in 0..t, (Ring.inverse B).deformedNorm (f s) ^ 2`. -/
theorem deformedNorm_sq_le_of_isDerivativeMemorySolOn {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {T t : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hk : MeasureTheory.IsPositiveTypeKernelOn k T)
    (hsol : IsDerivativeMemorySolOn B C A k f u₀ T u) (ht : t ∈ Set.Ioc 0 T) :
    A.deformedNorm (u t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 := by
  have hdiss := integral_deformedNorm_add_memory_le_quarter_inv hA hB hC hk.integrableOn hsol ht
  rw [isDerivativeMemorySolOn_iff] at hsol
  have hk_t : MeasureTheory.IsPositiveTypeKernelOn k t :=
    isPositiveTypeKernelOn_mono hk ht.1.le ht.2
  have hΨ_cont : ContinuousOn (fun s ↦ CFC.sqrt C (derivWithin u (Set.Icc 0 T) s)) (Set.Icc 0 t) :=
    (CFC.sqrt C).continuous.comp_continuousOn (hsol.2.1.mono (Set.Icc_subset_Icc_right ht.2))
  have hmem_nn :
      0 ≤ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        k (s - r) * ⟪CFC.sqrt C (derivWithin u (Set.Icc 0 T) r),
          CFC.sqrt C (derivWithin u (Set.Icc 0 T) s)⟫_ℝ :=
    hk_t.integral_inner_nonneg ht.1 hΨ_cont
  linarith

/-- **Continuous stability estimate on `[0, ∞)`**: if `A, B, C` are coercive self-adjoint operators
on a real Hilbert space `H`, `k` is a positive-type kernel on `(0, ∞)`, and `u` satisfies
`IsDerivativeMemorySol B C A k f u₀ u`, then for every `t > 0`,
`A.deformedNorm (u t) ^ 2 ≤ A.deformedNorm u₀ ^ 2 +`
`(1 / 2) * ∫ s in 0..t, (Ring.inverse B).deformedNorm (f s) ^ 2`. -/
theorem deformedNorm_sq_le_of_isDerivativeMemorySol {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {t : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hk : MeasureTheory.IsPositiveTypeKernel k)
    (hsol : IsDerivativeMemorySol B C A k f u₀ u) (ht : 0 < t) :
    A.deformedNorm (u t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
  deformedNorm_sq_le_of_isDerivativeMemorySolOn hA hB hC (hk.isPositiveTypeKernelOn ht)
    (hsol.isDerivativeMemorySolOn ht) ⟨ht, le_rfl⟩

end ContinuousStability

/-! ### 3. Local-Term Reduction: Constant and Dirac-Delta Kernel Shifts -/

section LocalShiftReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fundamental theorem of calculus for the constant-kernel memory contribution on `[0, t]`:
`∫ s in 0..t, γ₁ • C (derivWithin u (Set.Icc 0 T) s) = γ₁ • C (u t) - γ₁ • C u₀`. -/
theorem integral_smul_derivWithin_eq_sub {C : H →L[ℝ] H} {γ₁ T t : ℝ} {u : ℝ → H} {u₀ : H}
    (hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
    (hu0 : u 0 = u₀) (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, γ₁ • C (derivWithin u (Set.Icc 0 T) s) =
      γ₁ • C (u t) - γ₁ • C u₀ := by
  let L : H →L[ℝ] H := γ₁ • C
  have hcont : ContinuousOn (fun s ↦ L (u s)) (Set.Icc 0 t) :=
    L.continuous.comp_continuousOn (hu_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
  have hint : IntervalIntegrable (fun s ↦ L (derivWithin u (Set.Icc 0 T) s)) volume 0 t :=
    (L.continuous.comp_continuousOn
      (hu'_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun x ↦ L (u x)) (L (derivWithin u (Set.Icc 0 T) s)) s := by
    intro s hs
    have hu_s : HasDerivAt u (derivWithin u (Set.Icc 0 T) s) s :=
      (hu_diff s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    exact L.hasFDerivAt.comp_hasDerivAt s hu_s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint
  simpa only [L, smul_apply, hu0] using hftc

/-- Exact Bochner integral evaluation of a derivative-memory convolution against the Dirac-plus-
Lebesgue measure
`μ = ENNReal.ofReal γ₂ • Measure.dirac 0 + volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))`
on `[0, t]` (`0 ≤ γ₂`, `0 ≤ γ₁ + k r` on `(0, T]`). -/
theorem integral_dirac_add_withDensity_derivWithin_eq {C : H →L[ℝ] H} {k : ℝ → ℝ}
    {γ₁ γ₂ T t : ℝ} {u : ℝ → H} {u₀ : H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : IntegrableOn k (Set.Ioc 0 T))
    (hk_nonneg : ∀ r ∈ Set.Ioc 0 T, 0 ≤ γ₁ + k r)
    (hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
    (hu0 : u 0 = u₀) (ht : t ∈ Set.Icc 0 T) :
    ∫ r in Set.Icc 0 t, C (derivWithin u (Set.Icc 0 T) (t - r))
        ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
          volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))) =
      γ₂ • C (derivWithin u (Set.Icc 0 T) t) + (γ₁ • C (u t) - γ₁ • C u₀) +
        ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s) := by
  let u' : ℝ → H := derivWithin u (Set.Icc 0 T)
  let g : ℝ → H := fun r ↦ C (u' (t - r))
  let μ₁ : Measure ℝ := ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ)
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (γ₁ + k r)
  let μ₂ : Measure ℝ := volume.withDensity w
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hmap : ContinuousOn (fun r : ℝ ↦ t - r) (Set.Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    have hsub : Set.MapsTo (fun r : ℝ ↦ t - r) (Set.Icc 0 t) (Set.Icc 0 T) := by
      intro r hr
      exact ⟨sub_nonneg.mpr hr.2, (sub_le_self t hr.1).trans ht.2⟩
    exact C.continuous.comp_continuousOn (hu'_cont.comp hmap hsub)
  have h1_int : IntegrableOn g (Set.Icc 0 t) μ₁ := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact ((integrable_dirac eNorm_lt_top).mono_measure Measure.restrict_le_self).smul_measure
      ENNReal.ofReal_ne_top
  have hw_int : IntegrableOn (fun r ↦ γ₁ + k r) (Set.Ioc 0 t) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      (hk_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
  have hw_aem : AEMeasurable w (volume.restrict (Set.Icc 0 t)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw_top : ∀ᵐ r ∂(volume.restrict (Set.Icc 0 t)), w r < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have h2_vol_int : IntegrableOn (fun r ↦ (w r).toReal • g r) (Set.Icc 0 t) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h_ae : (fun r ↦ (w r).toReal • g r) =ᵐ[volume.restrict (Set.Ioc 0 t)]
        fun r ↦ (γ₁ + k r) • g r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [ENNReal.toReal_ofReal (hk_nonneg r ⟨hr.1, hr.2.trans ht.2⟩)]
    have h_smul_int : IntegrableOn (fun r ↦ (γ₁ + k r) • g r) (Set.Ioc 0 t) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      have hg_aesm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 t)) :=
        (hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine (hw_int.norm.mul_const M).mono'
        (hw_int.aestronglyMeasurable.smul hg_aesm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM r (Set.Ioc_subset_Icc_self hr)) (abs_nonneg _)
    exact h_smul_int.congr h_ae.symm
  have h2_int : IntegrableOn g (Set.Icc 0 t) μ₂ := by
    rw [IntegrableOn, restrict_withDensity measurableSet_Icc]
    exact (integrable_withDensity_iff_integrable_smul₀' hw_aem hw_top).mpr h2_vol_int
  have h_split : ∫ r in Set.Icc 0 t, g r ∂(μ₁ + μ₂) =
      (∫ r in Set.Icc 0 t, g r ∂μ₁) + ∫ r in Set.Icc 0 t, g r ∂μ₂ := by
    rw [Measure.restrict_add]
    exact integral_add_measure h1_int h2_int
  have h1_val : ∫ r in Set.Icc 0 t, g r ∂μ₁ = γ₂ • C (u' t) := by
    change ∫ r, g r ∂((ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ)).restrict (Set.Icc 0 t)) = _
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hγ₂]
    change γ₂ • (∫ r in Set.Icc 0 t, g r ∂Measure.dirac (0 : ℝ)) = γ₂ • C (u' t)
    rw [setIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, ht.1⟩)]
    simp [g]
  have h2_val : ∫ r in Set.Icc 0 t, g r ∂μ₂ =
      (γ₁ • C (u t) - γ₁ • C u₀) + ∫ s in (0 : ℝ)..t, k (t - s) • C (u' s) := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw_aem hw_top g measurableSet_Icc]
    have h_ioc : ∫ r in Set.Icc 0 t, (w r).toReal • g r =
        ∫ r in Set.Ioc 0 t, (γ₁ + k r) • g r := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [ENNReal.toReal_ofReal (hk_nonneg r ⟨hr.1, hr.2.trans ht.2⟩)]
    rw [h_ioc, ← intervalIntegral.integral_of_le ht.1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r ↦ (γ₁ + k r) • g r) t (a := (0 : ℝ)) (b := t)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    have h_rew : ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • g (t - s) =
        ∫ s in (0 : ℝ)..t, γ₁ • C (u' s) + k (t - s) • C (u' s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [g, add_smul]
    have hi₁ : IntervalIntegrable (fun s ↦ γ₁ • C (u' s)) volume 0 t :=
      ((continuousOn_const.smul (C.continuous.comp_continuousOn
        (hu'_cont.mono (Set.Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
    have hi₂ : IntervalIntegrable (fun s ↦ k (t - s) • C (u' s)) volume 0 t :=
      MeasureTheory.intervalIntegrable_kernel_sub_smul hk_int
        (C.continuous.comp_continuousOn hu'_cont) ⟨ht.1, ht.2⟩
    rw [h_rew, intervalIntegral.integral_add hi₁ hi₂,
      integral_smul_derivWithin_eq_sub hu_diff hu'_cont hu0 ht]
  rw [h_split, h1_val, h2_val, add_assoc]

/-- Perturbing a coercive self-adjoint operator `D` (`D ≥ νD I`) by `γ • C` (`γ ≥ 0`, `C ≥ νC I`)
yields a coercive self-adjoint operator `D + γ • C ≥ (νD + γ * νC) I`. -/
theorem IsCoerciveSelfAdjoint.add_smul_of_nonneg {D C : H →L[ℝ] H} {νD νC γ : ℝ}
    (hD : IsCoerciveSelfAdjoint D νD) (hC : IsCoerciveSelfAdjoint C νC) (hγ : 0 ≤ γ) :
    IsCoerciveSelfAdjoint (D + γ • C) (νD + γ * νC) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simpa using hD
  · exact isCoerciveSelfAdjoint_add hD (hC.smul hγ_pos)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma shift_eq_iff {b g a c₁ c₀ i f : H} :
    b + (g + (i + (a + c₁))) = f + c₀ ↔ b + (g + (c₁ - c₀ + (i + a))) = f := by
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> abel

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma shift_const_eq_iff {b a c₁ c₀ i f : H} :
    b + ((c₁ - c₀) + i) + a = f ↔ b + i + (a + c₁) = f + c₀ := by
  constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> abel

private lemma integral_const_add_kernel_derivWithin_eq {C : H →L[ℝ] H} {k : ℝ → ℝ}
    {γ₁ T t : ℝ} {u : ℝ → H} {u₀ : H}
    (hk_int : IntegrableOn k (Set.Ioc 0 T))
    (hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
    (hu0 : u 0 = u₀) (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Icc 0 T) s) =
      (γ₁ • C (u t) - γ₁ • C u₀) +
        ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 T) s) := by
  have hi₁ : IntervalIntegrable (fun s ↦ γ₁ • C (derivWithin u (Set.Icc 0 T) s)) volume 0 t :=
    ((continuousOn_const.smul (C.continuous.comp_continuousOn
      (hu'_cont.mono (Set.Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
  have hi₂ : IntervalIntegrable (fun s ↦ k (t - s) • C (derivWithin u (Set.Icc 0 T) s))
      volume 0 t :=
    MeasureTheory.intervalIntegrable_kernel_sub_smul hk_int
      (C.continuous.comp_continuousOn hu'_cont) ht
  have h_add : ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Icc 0 T) s) =
      ∫ s in (0 : ℝ)..t, γ₁ • C (derivWithin u (Set.Icc 0 T) s) +
        k (t - s) • C (derivWithin u (Set.Icc 0 T) s) :=
    intervalIntegral.integral_congr fun s _ ↦ add_smul _ _ _
  rw [h_add, intervalIntegral.integral_add hi₁ hi₂,
    integral_smul_derivWithin_eq_sub hu_diff hu'_cont hu0 ht]

private lemma integral_dirac_eval_eq (C : H →L[ℝ] H) (v : ℝ → H) {γ₂ t : ℝ}
    (hγ₂ : 0 ≤ γ₂) (ht0 : 0 ≤ t) :
    ∫ r in Set.Icc 0 t, C (v (t - r)) ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ)) =
      γ₂ • C (v t) := by
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hγ₂]
  change γ₂ • (∫ r in Set.Icc 0 t, C (v (t - r)) ∂Measure.dirac (0 : ℝ)) = _
  rw [setIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, ht0⟩), sub_zero]

private lemma integral_const_add_kernel_derivWithin_Ici_eq {C : H →L[ℝ] H} {k : ℝ → ℝ}
    {γ₁ t : ℝ} {u : ℝ → H} {u₀ : H}
    (hk_int : IntegrableOn k (Set.Ioc 0 t))
    (hu_diff : DifferentiableOn ℝ u (Set.Ici 0))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0))
    (hu0 : u 0 = u₀) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Ici 0) s) =
      (γ₁ • C (u t) - γ₁ • C u₀) +
        ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s) := by
  have hu_diff_t : DifferentiableOn ℝ u (Set.Icc 0 t) := hu_diff.mono Set.Icc_subset_Ici_self
  have hderiv_eq : ∀ s ∈ Set.Icc 0 t,
      derivWithin u (Set.Icc 0 t) s = derivWithin u (Set.Ici 0) s :=
    fun s hs ↦ derivWithin_Icc_eq_Ici ht hu_diff hs
  have hu'_cont_t : ContinuousOn (derivWithin u (Set.Icc 0 t)) (Set.Icc 0 t) :=
    (hu'_cont.mono Set.Icc_subset_Ici_self).congr hderiv_eq
  have h_eq1 : ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Ici 0) s) =
      ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Icc 0 t) s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs; rw [hderiv_eq s hs]
  have h_eq2 : ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 t) s) =
      ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs; rw [hderiv_eq s hs]
  rw [h_eq1, integral_const_add_kernel_derivWithin_eq hk_int hu_diff_t hu'_cont_t hu0
    ⟨ht.le, le_rfl⟩, h_eq2]

private lemma integral_dirac_add_withDensity_derivWithin_Ici_eq {C : H →L[ℝ] H} {k : ℝ → ℝ}
    {γ₁ γ₂ t : ℝ} {u : ℝ → H} {u₀ : H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : IntegrableOn k (Set.Ioc 0 t))
    (hk_nonneg : ∀ r ∈ Set.Ioc 0 t, 0 ≤ γ₁ + k r)
    (hu_diff : DifferentiableOn ℝ u (Set.Ici 0))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0))
    (hu0 : u 0 = u₀) (ht : 0 < t) :
    ∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
        ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
          volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))) =
      γ₂ • C (derivWithin u (Set.Ici 0) t) + (γ₁ • C (u t) - γ₁ • C u₀) +
        ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s) := by
  have hu_diff_t : DifferentiableOn ℝ u (Set.Icc 0 t) := hu_diff.mono Set.Icc_subset_Ici_self
  have hderiv_eq : ∀ s ∈ Set.Icc 0 t,
      derivWithin u (Set.Icc 0 t) s = derivWithin u (Set.Ici 0) s :=
    fun s hs ↦ derivWithin_Icc_eq_Ici ht hu_diff hs
  have hu'_cont_t : ContinuousOn (derivWithin u (Set.Icc 0 t)) (Set.Icc 0 t) :=
    (hu'_cont.mono Set.Icc_subset_Ici_self).congr hderiv_eq
  have h_meas_eq :
      ∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
          ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
            volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))) =
        ∫ r in Set.Icc 0 t, C (derivWithin u (Set.Icc 0 t) (t - r))
          ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
            volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    rw [hderiv_eq (t - r) ⟨sub_nonneg.mpr hr.2, sub_le_self t hr.1⟩]
  have h_eval := integral_dirac_add_withDensity_derivWithin_eq (C := C) hγ₂ hk_int hk_nonneg
    hu_diff_t hu'_cont_t hu0 ⟨ht.le, le_rfl⟩
  have h_int_eq : ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Icc 0 t) s) =
      ∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs; rw [hderiv_eq s hs]
  rw [h_meas_eq, h_eval, hderiv_eq t ⟨ht.le, le_rfl⟩, h_int_eq]

/-- Constant-kernel shift equivalence on `[0, T]`: shifting `k(t) ↦ γ₁ + k(t)` in the
integrodifferential Cauchy problem is equivalent to shifting `A ↦ A + γ₁ • C` and
`f(t) ↦ f(t) + γ₁ • C u₀`. -/
theorem isDerivativeMemorySolOn_add_const_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ T : ℝ} {u : ℝ → H} (hk_int : IntegrableOn k (Set.Ioc 0 T)) :
    IsDerivativeMemorySolOn B C A (fun r ↦ γ₁ + k r) f u₀ T u ↔
      IsDerivativeMemorySolOn B C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ T u := by
  rw [isDerivativeMemorySolOn_iff, isDerivativeMemorySolOn_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_const_add_kernel_derivWithin_eq hk_int hu_diff hu'_cont hu0
    (Set.Ioc_subset_Icc_self ht)]
  simp only [add_apply, smul_apply]; exact shift_const_eq_iff (H := H)

/-- Half-line constant-kernel shift equivalence: shifting `k(t) ↦ γ₁ + k(t)` on `[0, ∞)` is
equivalent to shifting `A ↦ A + γ₁ • C` and `f(t) ↦ f(t) + γ₁ • C u₀`. -/
theorem isDerivativeMemorySol_add_const_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ : ℝ} {u : ℝ → H}
    (hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T)) :
    IsDerivativeMemorySol B C A (fun r ↦ γ₁ + k r) f u₀ u ↔
      IsDerivativeMemorySol B C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u := by
  rw [isDerivativeMemorySol_iff, isDerivativeMemorySol_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_const_add_kernel_derivWithin_Ici_eq (hk_int t ht) hu_diff hu'_cont hu0 ht]
  simp only [add_apply, smul_apply]; exact shift_const_eq_iff (H := H)

/-- Repaired local-term reduction on `[0, T]` for arbitrary `L¹(0, T)` kernel `k` (without
assuming `γ₁ + k ≥ 0`): separating the Dirac term `γ₂ • δ₀` (`0 ≤ γ₂`) and constant term `γ₁`
from the memory integral transforms `(B, A, f)` into `(B + γ₂ • C, A + γ₁ • C, f + γ₁ • C u₀)`. -/
theorem isDerivativeMemorySolOn_localShift_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ γ₂ T : ℝ} {u : ℝ → H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : IntegrableOn k (Set.Ioc 0 T)) :
    IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ T u ↔
      DifferentiableOn ℝ u (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T,
          B (derivWithin u (Set.Icc 0 T) t) +
            ((∫ r in Set.Icc 0 t, C (derivWithin u (Set.Icc 0 T) (t - r))
                ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ))) +
              ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Icc 0 T) s)) +
            A (u t) = f t := by
  rw [isDerivativeMemorySolOn_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_dirac_eval_eq C (derivWithin u (Set.Icc 0 T)) hγ₂ ht.1.le,
    integral_const_add_kernel_derivWithin_eq hk_int hu_diff hu'_cont hu0
      (Set.Ioc_subset_Icc_self ht)]
  simp only [add_apply, smul_apply, add_assoc]; exact shift_eq_iff (H := H)

/-- Half-line repaired local-term reduction for arbitrary `L¹_loc([0, ∞))` kernel `k` (without
assuming `γ₁ + k ≥ 0`): separating the Dirac term `γ₂ • δ₀` (`0 ≤ γ₂`) and constant term `γ₁`
from the memory integral transforms `(B, A, f)` into `(B + γ₂ • C, A + γ₁ • C, f + γ₁ • C u₀)`. -/
theorem isDerivativeMemorySol_localShift_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ γ₂ : ℝ} {u : ℝ → H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T)) :
    IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u ↔
      DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
        u 0 = u₀ ∧ ∀ t > 0,
          B (derivWithin u (Set.Ici 0) t) +
            ((∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
                ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ))) +
              ∫ s in (0 : ℝ)..t, (γ₁ + k (t - s)) • C (derivWithin u (Set.Ici 0) s)) +
            A (u t) = f t := by
  rw [isDerivativeMemorySol_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_dirac_eval_eq C (derivWithin u (Set.Ici 0)) hγ₂ ht.le,
    integral_const_add_kernel_derivWithin_Ici_eq (hk_int t ht) hu_diff hu'_cont hu0 ht]
  simp only [add_apply, smul_apply, add_assoc]; exact shift_eq_iff (H := H)

/-- Repaired local-term reduction on `[0, T]` with the combined Dirac-plus-Lebesgue measure
`μ = ENNReal.ofReal γ₂ • Measure.dirac 0 + volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))`:
when `0 ≤ γ₂`, `k ∈ L¹(0, T]`, and `0 ≤ γ₁ + k r` on `(0, T]`, solving the `μ`-memory Cauchy
problem for `(B, A, f)` is equivalent to
`IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ T u`. -/
theorem isDerivativeMemorySolOn_localShift_measure_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ γ₂ T : ℝ} {u : ℝ → H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : IntegrableOn k (Set.Ioc 0 T))
    (hk_nonneg : ∀ r ∈ Set.Ioc 0 T, 0 ≤ γ₁ + k r) :
    IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ T u ↔
      DifferentiableOn ℝ u (Set.Icc 0 T) ∧
        ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ ∀ t ∈ Set.Ioc 0 T,
          B (derivWithin u (Set.Icc 0 T) t) +
            (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Icc 0 T) (t - r))
              ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
                volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
            A (u t) = f t := by
  rw [isDerivativeMemorySolOn_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_dirac_add_withDensity_derivWithin_eq hγ₂ hk_int hk_nonneg hu_diff hu'_cont hu0
    (Set.Ioc_subset_Icc_self ht)]
  simp only [add_apply, smul_apply, add_assoc]; exact shift_eq_iff (H := H)

/-- Half-line repaired local-term reduction with the combined Dirac-plus-Lebesgue measure
`μ = ENNReal.ofReal γ₂ • Measure.dirac 0 + volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))`:
when `0 ≤ γ₂`, `k ∈ L¹_loc([0, ∞))`, and `0 ≤ γ₁ + k r` on `(0, ∞)`, solving the `μ`-memory
Cauchy problem for `(B, A, f)` on `[0, ∞)` is equivalent to
`IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u`. -/
theorem isDerivativeMemorySol_localShift_measure_iff {B C A : H →L[ℝ] H} {k : ℝ → ℝ}
    {f : ℝ → H} {u₀ : H} {γ₁ γ₂ : ℝ} {u : ℝ → H}
    (hγ₂ : 0 ≤ γ₂) (hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T))
    (hk_nonneg : ∀ r > 0, 0 ≤ γ₁ + k r) :
    IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k (fun t ↦ f t + γ₁ • C u₀) u₀ u ↔
      DifferentiableOn ℝ u (Set.Ici 0) ∧ ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) ∧
        u 0 = u₀ ∧ ∀ t > 0,
          B (derivWithin u (Set.Ici 0) t) +
            (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r))
              ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
                volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
            A (u t) = f t := by
  rw [isDerivativeMemorySol_iff]
  refine and_congr_right fun hu_diff ↦ and_congr_right fun hu'_cont ↦
    and_congr_right fun hu0 ↦ forall₂_congr fun t ht ↦ ?_
  rw [integral_dirac_add_withDensity_derivWithin_Ici_eq hγ₂ (hk_int t ht)
    (fun r hr ↦ hk_nonneg r hr.1) hu_diff hu'_cont hu0 ht]
  simp only [add_apply, smul_apply, add_assoc]; exact shift_eq_iff (H := H)

/-- Stability estimate on `[0, T]` for the local-term shifted problem under the combined
Dirac-plus-Lebesgue memory measure
`μ = ENNReal.ofReal γ₂ • Measure.dirac 0 + volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))`
with `0 ≤ γ₁`, `0 ≤ γ₂`, and `0 ≤ γ₁ + k r` on `(0, T]`. -/
theorem deformedNorm_sq_le_of_localShift_measure_on {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {γ₁ γ₂ T t : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hk : MeasureTheory.IsPositiveTypeKernelOn k T)
    (hk_nonneg : ∀ r ∈ Set.Ioc 0 T, 0 ≤ γ₁ + k r)
    (hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
    (hu0 : u 0 = u₀)
    (heq : ∀ s ∈ Set.Ioc 0 T,
      B (derivWithin u (Set.Icc 0 T) s) +
        (∫ r in Set.Icc 0 s, C (derivWithin u (Set.Icc 0 T) (s - r))
          ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
            volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
        A (u s) = f s)
    (ht : t ∈ Set.Ioc 0 T) :
    (A + γ₁ • C).deformedNorm (u t) ^ 2 ≤
      (A + γ₁ • C).deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          (Ring.inverse (B + γ₂ • C)).deformedNorm (f s + γ₁ • C u₀) ^ 2 := by
  have hsol : IsDerivativeMemorySolOn (B + γ₂ • C) C (A + γ₁ • C) k
      (fun s ↦ f s + γ₁ • C u₀) u₀ T u :=
    (isDerivativeMemorySolOn_localShift_measure_iff hγ₂ hk.integrableOn hk_nonneg).mpr
      ⟨hu_diff, hu'_cont, hu0, heq⟩
  exact deformedNorm_sq_le_of_isDerivativeMemorySolOn (hA.add_smul_of_nonneg hC hγ₁)
    (hB.add_smul_of_nonneg hC hγ₂) hC hk hsol ht

/-- Half-line stability estimate for the local-term shifted problem under the combined
Dirac-plus-Lebesgue memory measure
`μ = ENNReal.ofReal γ₂ • Measure.dirac 0 + volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r))`
with `0 ≤ γ₁`, `0 ≤ γ₂`, and `0 ≤ γ₁ + k r` on `(0, ∞)`. -/
theorem deformedNorm_sq_le_of_localShift_measure {A B C : H →L[ℝ] H} {νA νB νC : ℝ}
    {k : ℝ → ℝ} {f : ℝ → H} {u₀ : H} {γ₁ γ₂ t : ℝ} {u : ℝ → H}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hk : MeasureTheory.IsPositiveTypeKernel k)
    (hk_nonneg : ∀ r > 0, 0 ≤ γ₁ + k r)
    (hu_diff : DifferentiableOn ℝ u (Set.Ici 0))
    (hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0))
    (hu0 : u 0 = u₀)
    (heq : ∀ s > 0,
      B (derivWithin u (Set.Ici 0) s) +
        (∫ r in Set.Icc 0 s, C (derivWithin u (Set.Ici 0) (s - r))
          ∂(ENNReal.ofReal γ₂ • Measure.dirac (0 : ℝ) +
            volume.withDensity (fun r ↦ ENNReal.ofReal (γ₁ + k r)))) +
        A (u s) = f s)
    (ht : 0 < t) :
    (A + γ₁ • C).deformedNorm (u t) ^ 2 ≤
      (A + γ₁ • C).deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          (Ring.inverse (B + γ₂ • C)).deformedNorm (f s + γ₁ • C u₀) ^ 2 := by
  have hsol : IsDerivativeMemorySol (B + γ₂ • C) C (A + γ₁ • C) k
      (fun s ↦ f s + γ₁ • C u₀) u₀ u :=
    (isDerivativeMemorySol_localShift_measure_iff hγ₂
      (fun T hT ↦ (hk.isPositiveTypeKernelOn hT).integrableOn) hk_nonneg).mpr
      ⟨hu_diff, hu'_cont, hu0, heq⟩
  exact deformedNorm_sq_le_of_isDerivativeMemorySol (hA.add_smul_of_nonneg hC hγ₁)
    (hB.add_smul_of_nonneg hC hγ₂) hC hk hsol ht

end LocalShiftReduction

/-! ### 4. Joint Intended-Domain Consistency Witness -/

section Witness

private def prodDiagOp {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    (c₁ c₂ : ℝ) : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) :=
  ContinuousLinearMap.blockOp (c₁ • (1 : H₀ →L[ℝ] H₀)) 0 0 (c₂ • (1 : H₀ →L[ℝ] H₀))

private lemma prodDiagOp_apply {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    (c₁ c₂ : ℝ) (x : WithLp 2 (H₀ × H₀)) :
    prodDiagOp c₁ c₂ x = WithLp.toLp 2 (c₁ • x.fst, c₂ • x.snd) := by
  rw [prodDiagOp, ContinuousLinearMap.blockOp_apply]
  simp

private lemma isCoerciveSelfAdjoint_prodDiagOp {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCoerciveSelfAdjoint (prodDiagOp (H₀ := H₀) c₁ c₂) (min c₁ c₂) := by
  have hsym : (prodDiagOp (H₀ := H₀) c₁ c₂).IsSymmetric := by
    intro x y
    change ⟪prodDiagOp c₁ c₂ x, y⟫_ℝ = ⟪x, prodDiagOp c₁ c₂ y⟫_ℝ
    simp only [prodDiagOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      real_inner_smul_left, real_inner_smul_right]
  refine ⟨hsym.isSelfAdjoint, lt_min hc₁ hc₂, fun x ↦ ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
  simp only [prodDiagOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- Joint non-vacuity witness on an arbitrary nontrivial real Hilbert space product
`WithLp 2 (H₀ × H₀)`: there exist non-scalar coercive self-adjoint operators `A, B, C`, a
non-constant positive-type kernel `k(t) = exp(-t)`, a nonzero initial state `u₀`, a smooth
solution `u(t) = exp(-t) • u₀`, and forcing functions `f, f₀` satisfying `IsDerivativeMemorySol`,
the continuous stability bound for every `t > 0`, and the repaired Dirac-plus-Lebesgue
local-shift equivalence and shifted stability estimate for `γ₁ = 1`, `γ₂ = 2`. -/
theorem exists_nonscalar_hilbert_derivativeMemory_witness {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [Nontrivial H₀] :
    ∃ (A B C : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀))
      (νA νB νC : ℝ) (k : ℝ → ℝ) (f f₀ : ℝ → WithLp 2 (H₀ × H₀))
      (u₀ : WithLp 2 (H₀ × H₀)) (u : ℝ → WithLp 2 (H₀ × H₀)),
      u₀ ≠ 0 ∧ A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        IsCoerciveSelfAdjoint A νA ∧ IsCoerciveSelfAdjoint B νB ∧ IsCoerciveSelfAdjoint C νC ∧
        MeasureTheory.IsPositiveTypeKernel k ∧
        IsDerivativeMemorySol B C A k f u₀ u ∧
        (∀ t > 0, A.deformedNorm (u t) ^ 2 ≤
          A.deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2) ∧
        IsDerivativeMemorySol (B + (2 : ℝ) • C) C (A + (1 : ℝ) • C) k
          (fun t ↦ f₀ t + (1 : ℝ) • C u₀) u₀ u ∧
        (∀ t > 0, (A + (1 : ℝ) • C).deformedNorm (u t) ^ 2 ≤
          (A + (1 : ℝ) • C).deformedNorm u₀ ^ 2 +
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
              (Ring.inverse (B + (2 : ℝ) • C)).deformedNorm (f₀ s + (1 : ℝ) • C u₀) ^ 2) := by
  let A : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) := prodDiagOp 1 2
  let B : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) := prodDiagOp 2 3
  let C : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) := prodDiagOp 1 4
  have hA : IsCoerciveSelfAdjoint A (min 1 2) := isCoerciveSelfAdjoint_prodDiagOp one_pos two_pos
  have hB : IsCoerciveSelfAdjoint B (min 2 3) :=
    isCoerciveSelfAdjoint_prodDiagOp two_pos (by norm_num)
  have hC : IsCoerciveSelfAdjoint C (min 1 4) :=
    isCoerciveSelfAdjoint_prodDiagOp one_pos (by norm_num)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₀)
  let u₀ : WithLp 2 (H₀ × H₀) := WithLp.toLp 2 (x₀, x₀)
  have hu₀ : u₀ ≠ 0 := fun h ↦ hx₀ (congrArg (fun z : WithLp 2 (H₀ × H₀) ↦ z.fst) h)
  have hAB : A ≠ B := fun h ↦ by
    have h1 := congrArg (fun T : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) ↦ (T u₀).fst) h
    have h2 : x₀ = (2 : ℝ) • x₀ := by
      simpa [A, B, prodDiagOp_apply, u₀] using h1
    exact hx₀ (by
      have h3 : (1 : ℝ) • x₀ - (2 : ℝ) • x₀ = 0 := by rw [one_smul]; exact sub_eq_zero.mpr h2
      rw [← sub_smul] at h3; exact (smul_eq_zero.mp h3).resolve_left (by norm_num))
  have hBC : B ≠ C := fun h ↦ by
    have h1 := congrArg (fun T : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) ↦ (T u₀).fst) h
    have h2 : (2 : ℝ) • x₀ = x₀ := by
      simpa [B, C, prodDiagOp_apply, u₀] using h1
    exact hx₀ (by
      have h3 : (2 : ℝ) • x₀ - (1 : ℝ) • x₀ = 0 := by rw [one_smul]; exact sub_eq_zero.mpr h2
      rw [← sub_smul] at h3; exact (smul_eq_zero.mp h3).resolve_left (by norm_num))
  have hAC : A ≠ C := fun h ↦ by
    have h1 := congrArg (fun T : WithLp 2 (H₀ × H₀) →L[ℝ] WithLp 2 (H₀ × H₀) ↦ (T u₀).snd) h
    have h2 : (2 : ℝ) • x₀ = (4 : ℝ) • x₀ := by
      simpa [A, C, prodDiagOp_apply, u₀] using h1
    exact hx₀ (by
      have h3 : (2 : ℝ) • x₀ - (4 : ℝ) • x₀ = 0 := sub_eq_zero.mpr h2
      rw [← sub_smul] at h3; exact (smul_eq_zero.mp h3).resolve_left (by norm_num))
  let k : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hk : MeasureTheory.IsPositiveTypeKernel k := by
    simpa [k] using MeasureTheory.isPositiveTypeKernel_exp (a := 1) (b := 1) zero_le_one zero_le_one
  let u : ℝ → WithLp 2 (H₀ × H₀) := fun t ↦ Real.exp (-t) • u₀
  have hu_hasDeriv : ∀ t : ℝ, HasDerivAt u (-Real.exp (-t) • u₀) t := fun t ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg_one] using hneg.exp
    exact hexp.smul_const u₀
  have hu_diff : DifferentiableOn ℝ u (Set.Ici 0) :=
    fun t _ ↦ (hu_hasDeriv t).differentiableAt.differentiableWithinAt
  have hu'_eq : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin u (Set.Ici 0) t = -Real.exp (-t) • u₀ :=
    fun t ht ↦ (hu_hasDeriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hu'_cont : ContinuousOn (derivWithin u (Set.Ici 0)) (Set.Ici 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (-t) • u₀).continuousOn).congr
      (fun t ht ↦ hu'_eq t ht)
  let f : ℝ → WithLp 2 (H₀ × H₀) := fun t ↦
    B (derivWithin u (Set.Ici 0) t) +
      (∫ s in (0 : ℝ)..t, k (t - s) • C (derivWithin u (Set.Ici 0) s)) + A (u t)
  have hsol : IsDerivativeMemorySol B C A k f u₀ u :=
    isDerivativeMemorySol_iff.mpr ⟨hu_diff, hu'_cont, by simp [u], fun _ _ ↦ rfl⟩
  have hstab : ∀ t > 0, A.deformedNorm (u t) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f s) ^ 2 :=
    fun t ht ↦ deformedNorm_sq_le_of_isDerivativeMemorySol hA hB hC hk hsol ht
  let μ : Measure ℝ :=
    ENNReal.ofReal (2 : ℝ) • Measure.dirac (0 : ℝ) +
      volume.withDensity (fun r ↦ ENNReal.ofReal ((1 : ℝ) + k r))
  let f₀ : ℝ → WithLp 2 (H₀ × H₀) := fun t ↦
    B (derivWithin u (Set.Ici 0) t) +
      (∫ r in Set.Icc 0 t, C (derivWithin u (Set.Ici 0) (t - r)) ∂μ) + A (u t)
  have hk_int : ∀ T > 0, IntegrableOn k (Set.Ioc 0 T) :=
    fun T hT ↦ (hk.isPositiveTypeKernelOn hT).integrableOn
  have hk_nn : ∀ r > 0, 0 ≤ (1 : ℝ) + k r := fun r _ ↦ by dsimp only [k]; positivity
  have hsol_shift : IsDerivativeMemorySol (B + (2 : ℝ) • C) C (A + (1 : ℝ) • C) k
      (fun t ↦ f₀ t + (1 : ℝ) • C u₀) u₀ u :=
    (isDerivativeMemorySol_localShift_measure_iff (by norm_num) hk_int hk_nn).mpr
      ⟨hu_diff, hu'_cont, by simp [u], fun _ _ ↦ rfl⟩
  have hstab_shift : ∀ t > 0, (A + (1 : ℝ) • C).deformedNorm (u t) ^ 2 ≤
      (A + (1 : ℝ) • C).deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          (Ring.inverse (B + (2 : ℝ) • C)).deformedNorm (f₀ s + (1 : ℝ) • C u₀) ^ 2 :=
    fun t ht ↦ deformedNorm_sq_le_of_localShift_measure hA hB hC (by norm_num) (by norm_num)
      hk hk_nn hu_diff hu'_cont (by simp [u]) (fun _ _ ↦ rfl) ht
  exact ⟨A, B, C, min 1 2, min 2 3, min 1 4, k, f, f₀, u₀, u,
    hu₀, hAB, hBC, hAC, hA, hB, hC, hk, hsol, hstab, hsol_shift, hstab_shift⟩

end Witness

end Papers.arxiv_2111_05121
