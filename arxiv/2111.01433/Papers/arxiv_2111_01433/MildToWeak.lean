module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.LinearInhomogeneous
public import Papers.arxiv_2111_01433.WeakSolution

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_01433.LinearStrong
import Papers.arxiv_2111_01433.MildToWeakDuhamel
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mild-to-Weak Equivalence for Semilinear Strongly Damped Wave Solutions

Every semilinear mild solution `u ∈ C([0, T]; H¹(ℝⁿ))` of
`u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `[0, T]` (`T > 0`) admits a jointly measurable
space-time representative `u_rep : ℝ → Space n → ℝ` that is a weak solution on `(0, T) × ℝⁿ`
(and every jointly `AEStronglyMeasurable` space-time representative of `u` is a weak solution),
and consequently every global semilinear mild solution defines a global weak solution on
`(0, ∞) × ℝⁿ`.

## Main declarations

* `IsMildSolutionOn.isWeakSolutionOn_of_aestronglyMeasurable`: any jointly
  `AEStronglyMeasurable` space-time representative of a semilinear mild solution on `[0, T]` is a
  weak solution on `(0, T)`.
* `IsMildSolutionOn.exists_isWeakSolutionOn`: existence of a jointly measurable space-time
  representative of a semilinear mild solution on `[0, T]` solving the weak formulation on `(0, T)`.
* `IsGlobalMildSolution.isGlobalWeakSolution_of_aestronglyMeasurable`: global version for any
  jointly `AEStronglyMeasurable` space-time representative.
* `IsGlobalMildSolution.exists_isGlobalWeakSolution`: existence of a global jointly measurable
  space-time representative solving the weak formulation on `(0, T)` for all `T > 0`.

## Source correspondence

* Remark `\ref{mildweak}` (`\mbox{Mild $\rightarrow$ Weak}`) in Section 4 of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Interval Laplacian
  Real RealInnerProductSpace

namespace Papers.arxiv_2111_01433

/-! ### Integration by parts on `[s, T]`, density extension, and Fubini assembly -/

section WeakIdentity

variable {n : ℕ}

private lemma continuous_weakTestLapDtL2 {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Continuous (weakTestLapDtL2 ψ hψ) := by
  refine continuous_iff_continuousAt.mpr fun (t : ℝ) ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : Set (Space n) := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψ.2.1.isCompact.image continuous_snd
  have huc := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).uniformContinuousOn_of_continuous
    hψ.continuous_weakTestLapDt.continuousOn
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / (√(volume.real K) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun (τ : ℝ) hτ ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hτ1 : |τ - t| < 1 := by simpa only [Real.dist_eq] using hτ.trans_le (min_le_left _ _)
  have hτδ : dist τ t < δ := hτ.trans_le (min_le_right _ _)
  have hae : ((weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t : L2Space n) : Space n → ℝ)
      =ᵐ[volume] fun x ↦ @weakTestLapDt n ψ τ x - @weakTestLapDt n ψ t x := by
    have h1 := (memLp_of_continuous_hasCompactSupport
      (continuous_slice_of_uncurry hψ.continuous_weakTestLapDt τ)
      (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLapDt τ)).coeFn_toLp
    have h2 := (memLp_of_continuous_hasCompactSupport
      (continuous_slice_of_uncurry hψ.continuous_weakTestLapDt t)
      (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLapDt t)).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (weakTestLapDtL2 ψ hψ τ) (weakTestLapDtL2 ψ hψ t),
      h1, h2] with x hx h1x h2x
    rw [hx, Pi.sub_apply]
    exact congrArg₂ (· - ·) h1x h2x
  have hK0 : 0 ≤ volume.real K := measureReal_nonneg
  have hsq :
      ‖weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t‖ ^ 2 ≤ (√(volume.real K) * η) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hint1 : Integrable (fun x : Space n ↦
        ‖(weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t) x‖ ^ 2) volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (K.indicator fun _ : Space n ↦ η ^ 2) volume :=
      (integrableOn_const (hs := hK.measure_ne_top)).integrable_indicator hK.measurableSet
    calc ∫ x : Space n, ‖(weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t) x‖ ^ 2
        ≤ ∫ x : Space n, K.indicator (fun _ ↦ η ^ 2) x := by
          refine integral_mono_ae hint1 hint2 ?_
          filter_upwards [hae] with x hx; rw [Real.norm_eq_abs, hx]
          by_cases hxK : x ∈ K
          · rw [indicator_of_mem hxK]
            have hpd : dist (τ, x) (t, x) < δ := by
              simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hτδ
            have hlt := hδ_uc (τ, x) ⟨⟨by linarith [abs_lt.mp hτ1], by linarith [abs_lt.mp hτ1]⟩,
              hxK⟩ (t, x) ⟨⟨by linarith, by linarith⟩, hxK⟩ hpd
            simp only [Function.uncurry_apply_pair, Real.dist_eq] at hlt
            exact (sq_le_sq₀ (abs_nonneg _) hη.le).mpr hlt.le
          · have hsupp (ρ : ℝ) : @weakTestLapDt n ψ ρ x = 0 := by
              have hp : (ρ, x) ∉ tsupport ψ := fun hp ↦ hxK ⟨(ρ, x), hp, rfl⟩
              have h0 : ψ =ᶠ[𝓝 (ρ, x)] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hp
              have hfd : (fun q ↦ fderiv ℝ ψ q (1, 0)) =ᶠ[𝓝 (ρ, x)] fun _ ↦ (0 : ℝ) := by
                filter_upwards [h0.fderiv (𝕜 := ℝ)] with q hq; simp [hq]
              have hid : iteratedFDeriv ℝ 2 (fun q : ℝ × Space n ↦ fderiv ℝ ψ q (1, 0)) (ρ, x) =
                  0 := by
                rw [(hfd.iteratedFDeriv ℝ 2).eq_of_nhds]; simp
              rw [weakTestLapDt_eq_sum_iteratedFDeriv hψ.1 ρ x, hid]; simp
            rw [indicator_of_notMem hxK, hsupp τ, hsupp t]; simp
      _ = volume.real K * η ^ 2 := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul]
      _ = (√(volume.real K) * η) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK0]
  have hnorm : ‖weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t‖ ≤ √(volume.real K) * η :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖weakTestLapDtL2 ψ hψ τ - weakTestLapDtL2 ψ hψ t‖ ≤ √(volume.real K) * η := hnorm
    _ < ε := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (volume.real K)]

private lemma strong_weak_ibp {β s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    {w wv : ℝ → H2Space n}
    (hderiv1 : ∀ t ∈ Icc s T,
      HasDerivWithinAt (fun τ ↦ h2ToL2L n (w τ)) (h2ToL2L n (wv t)) (Ici s) t)
    (hderiv2 : ∀ t ∈ Icc s T,
      HasDerivWithinAt (fun τ ↦ h2ToL2L n (wv τ))
        (weakLaplacianL n (w t) + (1 + t) ^ (-β) • weakLaplacianL n (wv t)) (Ici s) t)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    ⟪h2ToL2L n (wv s), weakTestL2 ψ hψ s⟫_ℝ - ⟪h2ToL2L n (w s), weakTestDtL2 ψ hψ s⟫_ℝ -
        (1 + s) ^ (-β) * ⟪h2ToL2L n (w s), weakTestLapL2 ψ hψ s⟫_ℝ =
      ∫ t in s..T, weakTestPairing β ψ hψ t (h2ToL2L n (w t)) := by
  let y : ℝ → L2Space n := fun t ↦ h2ToL2L n (w t)
  let z : ℝ → L2Space n := fun t ↦ h2ToL2L n (wv t)
  let F : ℝ → ℝ := fun t ↦
    ⟪z t, weakTestL2 ψ hψ t⟫_ℝ - ⟪y t, weakTestDtL2 ψ hψ t⟫_ℝ -
      (1 + t) ^ (-β) * ⟪y t, weakTestLapL2 ψ hψ t⟫_ℝ
  let F' : ℝ → ℝ := fun t ↦ -weakTestPairing β ψ hψ t (y t)
  have hF_deriv : ∀ t ∈ Ioo s T, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_mem : t ∈ Icc s T := Ioo_subset_Icc_self ht
    have hy_d : HasDerivAt y (z t) t := (hderiv1 t ht_mem).hasDerivAt (Ici_mem_nhds ht.1)
    have hz_d : HasDerivAt z
        (weakLaplacianL n (w t) + (1 + t) ^ (-β) • weakLaplacianL n (wv t)) t :=
      (hderiv2 t ht_mem).hasDerivAt (Ici_mem_nhds ht.1)
    have h1t_pos : 0 < 1 + t := by linarith [hs.trans ht.1.le]
    have hrpow_d : HasDerivAt (fun τ : ℝ ↦ (1 + τ) ^ (-β))
        (-(β * (1 + t) ^ (-(β + 1)))) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1t_pos.ne')).comp t
        ((hasDerivAt_id t).const_add 1))
      refine h1.congr_deriv ?_
      have hexp : -β - 1 = -(β + 1) := by ring
      rw [hexp]; simp
    have htot := ((hz_d.inner ℝ (hasDerivAt_weakTestL2 hψ t)).sub
      (hy_d.inner ℝ (hasDerivAt_weakTestDtL2 hψ t))).sub
      (hrpow_d.mul (hy_d.inner ℝ (hasDerivAt_weakTestLapL2 hψ t)))
    refine htot.congr_deriv ?_
    dsimp only [F']; rw [weakTestPairing_def]
    rw [inner_add_left, inner_smul_left, inner_weakLaplacianL_weakTestL2 (w t) hψ t,
      inner_weakLaplacianL_weakTestL2 (wv t) hψ t]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hy_cont : ContinuousOn y (Icc s T) :=
    fun t ht ↦ (hderiv1 t ht).continuousWithinAt.mono Icc_subset_Ici_self
  have hz_cont : ContinuousOn z (Icc s T) :=
    fun t ht ↦ (hderiv2 t ht).continuousWithinAt.mono Icc_subset_Ici_self
  have hrpow1_cont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-β)) (Icc s T) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [hs.trans ht.1])
  have hrpow2_cont : ContinuousOn (fun t : ℝ ↦ β * (1 + t) ^ (-(β + 1))) (Icc s T) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [hs.trans ht.1]))
  have hΦ_cont : Continuous (weakTestL2 ψ hψ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weakTestL2 hψ t).continuousAt
  have hΦt_cont : Continuous (weakTestDtL2 ψ hψ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weakTestDtL2 hψ t).continuousAt
  have hΔΦ_cont : Continuous (weakTestLapL2 ψ hψ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weakTestLapL2 hψ t).continuousAt
  have hΔΦt_cont : Continuous (weakTestLapDtL2 ψ hψ) := continuous_weakTestLapDtL2 hψ
  have hF_cont : ContinuousOn F (Icc s T) :=
    ((hz_cont.inner hΦ_cont.continuousOn).sub (hy_cont.inner hΦt_cont.continuousOn)).sub
      (hrpow1_cont.mul (hy_cont.inner hΔΦ_cont.continuousOn))
  have hF'_cont : ContinuousOn F' (Icc s T) :=
    (((hy_cont.inner (continuous_weakTestDttL2 hψ).continuousOn).add
      (hrpow1_cont.mul (hy_cont.inner hΔΦt_cont.continuousOn))).sub
      (hy_cont.inner hΔΦ_cont.continuousOn)).sub
      (hrpow2_cont.mul (hy_cont.inner hΔΦ_cont.continuousOn)) |>.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT.le hF_cont hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc hsT.le)
  have hFT : F T = 0 := by
    simp [F, weakTestL2_end hψ, weakTestDtL2_end hψ, weakTestLapL2_end hψ]
  rw [hFT, zero_sub] at hftc
  have hneg := congrArg Neg.neg hftc
  dsimp only [F, F'] at hneg
  simp only [intervalIntegral.integral_neg, neg_neg] at hneg
  exact hneg.symm

private lemma continuous_integral_weakTestPairing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {K : ℝ → E → L2Space n} (hK_lin : ∀ t, IsLinearMap ℝ (K t))
    (hK_cont : ∀ v : E, ContinuousOn (fun t ↦ K t v) (Icc a b))
    {C : ℝ} (hC : 0 ≤ C) (hK_bd : ∀ t ∈ Icc a b, ∀ v : E, ‖K t v‖ ≤ C * ‖v‖)
    {T : ℝ} {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    Continuous fun v : E ↦ ∫ t in a..b, weakTestPairing β ψ hψ t (K t v) := by
  let g (v : E) (t : ℝ) : ℝ := weakTestPairing β ψ hψ t (K t v)
  let W (t : ℝ) : ℝ :=
    ‖weakTestDttL2 ψ hψ t‖ + |(1 + t) ^ (-β)| * ‖weakTestLapDtL2 ψ hψ t‖ +
      ‖weakTestLapL2 ψ hψ t‖ + |β * (1 + t) ^ (-(β + 1))| * ‖weakTestLapL2 ψ hψ t‖
  have hΔΦ_cont : Continuous (weakTestLapL2 ψ hψ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weakTestLapL2 hψ t).continuousAt
  have hΔΦt_cont : Continuous (weakTestLapDtL2 ψ hψ) := continuous_weakTestLapDtL2 hψ
  have hr1 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-β)) (Icc a b) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ha.trans ht.1])
  have hr2 : ContinuousOn (fun t : ℝ ↦ β * (1 + t) ^ (-(β + 1))) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ha.trans ht.1]))
  have hg_cont (v : E) : ContinuousOn (g v) (Icc a b) :=
    ((((hK_cont v).inner (continuous_weakTestDttL2 hψ).continuousOn).add
      (hr1.mul ((hK_cont v).inner hΔΦt_cont.continuousOn))).sub
      ((hK_cont v).inner hΔΦ_cont.continuousOn)).sub
      (hr2.mul ((hK_cont v).inner hΔΦ_cont.continuousOn))
  have hW_cont : ContinuousOn W (Icc a b) :=
    (((continuous_weakTestDttL2 hψ).norm.continuousOn.add
      (hr1.norm.mul hΔΦt_cont.norm.continuousOn)).add hΔΦ_cont.norm.continuousOn).add
      (hr2.norm.mul hΔΦ_cont.norm.continuousOn)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hg_diff (v w : E) {t : ℝ} (ht : t ∈ Icc a b) : |g v t - g w t| ≤ M * C * ‖v - w‖ := by
    have hlin : K t v - K t w = K t (v - w) := by
      rw [sub_eq_add_neg, ← (hK_lin t).map_neg, ← (hK_lin t).map_add, ← sub_eq_add_neg]
    have h1 := (abs_real_inner_le_norm (K t (v - w)) (weakTestDttL2 ψ hψ t)).trans
      (mul_le_mul_of_nonneg_right (hK_bd t ht (v - w)) (norm_nonneg _))
    have h2 := (abs_real_inner_le_norm (K t (v - w)) (weakTestLapDtL2 ψ hψ t)).trans
      (mul_le_mul_of_nonneg_right (hK_bd t ht (v - w)) (norm_nonneg _))
    have h3 := (abs_real_inner_le_norm (K t (v - w)) (weakTestLapL2 ψ hψ t)).trans
      (mul_le_mul_of_nonneg_right (hK_bd t ht (v - w)) (norm_nonneg _))
    have hrew : g v t - g w t = weakTestPairing β ψ hψ t (K t (v - w)) := by
      dsimp only [g]
      rw [weakTestPairing_def, weakTestPairing_def, weakTestPairing_def, ← hlin,
        inner_sub_left, inner_sub_left, inner_sub_left]
      ring
    rw [hrew]; rw [weakTestPairing_def]
    have hW_le : W t ≤ M := by
      have := hM₀ t ht
      rw [Real.norm_of_nonneg (by dsimp only [W]; positivity)] at this
      exact this.trans (le_max_left _ _)
    have t1 := abs_sub (⟪K t (v - w), weakTestDttL2 ψ hψ t⟫_ℝ +
      (1 + t) ^ (-β) * ⟪K t (v - w), weakTestLapDtL2 ψ hψ t⟫_ℝ -
      ⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ)
      (β * (1 + t) ^ (-(β + 1)) * ⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ)
    have t2 := abs_sub (⟪K t (v - w), weakTestDttL2 ψ hψ t⟫_ℝ +
      (1 + t) ^ (-β) * ⟪K t (v - w), weakTestLapDtL2 ψ hψ t⟫_ℝ)
      (⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ)
    have t3 := abs_add_le (⟪K t (v - w), weakTestDttL2 ψ hψ t⟫_ℝ)
      ((1 + t) ^ (-β) * ⟪K t (v - w), weakTestLapDtL2 ψ hψ t⟫_ℝ)
    rw [abs_mul] at t1 t3
    calc |⟪K t (v - w), weakTestDttL2 ψ hψ t⟫_ℝ +
            (1 + t) ^ (-β) * ⟪K t (v - w), weakTestLapDtL2 ψ hψ t⟫_ℝ -
            ⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ -
            β * (1 + t) ^ (-(β + 1)) * ⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ|
        ≤ |⟪K t (v - w), weakTestDttL2 ψ hψ t⟫_ℝ| +
            |(1 + t) ^ (-β)| * |⟪K t (v - w), weakTestLapDtL2 ψ hψ t⟫_ℝ| +
            |⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ| +
            |β * (1 + t) ^ (-(β + 1))| * |⟪K t (v - w), weakTestLapL2 ψ hψ t⟫_ℝ| := by linarith
      _ ≤ W t * (C * ‖v - w‖) := by
          dsimp only [W]
          nlinarith [abs_nonneg ((1 + t) ^ (-β)), abs_nonneg (β * (1 + t) ^ (-(β + 1)))]
      _ ≤ M * (C * ‖v - w‖) := mul_le_mul_of_nonneg_right hW_le (by positivity)
      _ = M * C * ‖v - w‖ := by ring
  refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  refine ⟨ε / (M * C * (b - a) + 1), by positivity, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  rw [← intervalIntegral.integral_sub ((hg_cont v).intervalIntegrable_of_Icc hab)
    ((hg_cont w).intervalIntegrable_of_Icc hab)]
  have hbound : ‖∫ t in a..b, (g v t - g w t)‖ ≤ (M * C * ‖v - w‖) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using hg_diff v w (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  have hlt : (M * C * (b - a)) * ‖v - w‖ < ε := by
    have hmul := mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ M * C * (b - a))
    refine hmul.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sub_nonneg.mpr hab]
  linarith

private lemma hom_weak_ibp {β T : ℝ} (hT : 0 < T) (v : H1Space n × L2Space n)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    ⟪v.2, weakTestL2 ψ hψ 0⟫_ℝ - ⟪h1ValueL n v.1, weakTestLapL2 ψ hψ 0⟫_ℝ -
        ⟪h1ValueL n v.1, weakTestDtL2 ψ hψ 0⟫_ℝ =
      ∫ t in (0 : ℝ)..T, weakTestPairing β ψ hψ t (h1ValueL n (homFlow n β t 0 v)) := by
  have hlhs_cont : Continuous fun w : H1Space n × L2Space n ↦
      ⟪w.2, weakTestL2 ψ hψ 0⟫_ℝ - ⟪h1ValueL n w.1, weakTestLapL2 ψ hψ 0⟫_ℝ -
        ⟪h1ValueL n w.1, weakTestDtL2 ψ hψ 0⟫_ℝ :=
    ((continuous_snd.inner continuous_const).sub
      (((h1ValueL n).continuous.comp continuous_fst).inner continuous_const)).sub
      (((h1ValueL n).continuous.comp continuous_fst).inner continuous_const)
  obtain ⟨C, hC_pos, hC⟩ := homFlow_add_homVel_le n β
  have hrhs_cont : Continuous fun w : H1Space n × L2Space n ↦
      ∫ t in (0 : ℝ)..T, weakTestPairing β ψ hψ t (h1ValueL n (homFlow n β t 0 w)) := by
    refine continuous_integral_weakTestPairing le_rfl hT.le
      (fun t ↦ ((h1ValueL n).comp (homFlow n β t 0)).isLinear)
      (fun w ↦ (((h1ValueL n).continuous.comp (continuous_homFlow_uncurry n β w)).comp
        (continuous_id.prodMk continuous_const)).continuousOn)
      (by positivity : 0 ≤ C * (1 + T)) (fun t ht w ↦ ?_) hψ
    calc ‖h1ValueL n (homFlow n β t 0 w)‖ ≤ ‖homFlow n β t 0 w‖ := norm_h1ValueL_le _
      _ ≤ ‖homFlow n β t 0 w‖ + ‖homVel n β t 0 w‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * (1 + T) * ‖w‖ := hC T hT t ht.1 ht.2 w
  refine ((denseRange_h2ToH1L n).prodMap (denseRange_h2ToL2L n)).induction_on v
    (isClosed_eq hlhs_cont hrhs_cont) fun ⟨w₀, w₁⟩ ↦ ?_
  have hibp :=
    strong_weak_ibp le_rfl hT (w := strongHomFlow n β w₀ w₁) (wv := strongHomVel n β w₀ w₁)
    (fun t ht ↦ (h2ToL2L n).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_strongHomFlow n β w₀ w₁ ht.1))
    (fun t ht ↦ hasDerivWithinAt_h2ToL2L_strongHomVel n β w₀ w₁ ht.1) hψ
  simp only [strongHomFlow_zero, strongHomVel_zero, add_zero, Real.one_rpow, one_mul] at hibp
  have heq_int : (∫ t in (0 : ℝ)..T,
      weakTestPairing β ψ hψ t (h2ToL2L n (strongHomFlow n β w₀ w₁ t))) =
      ∫ t in (0 : ℝ)..T,
        weakTestPairing β ψ hψ t (h1ValueL n (homFlow n β t 0 (h2ToH1L n w₀, h2ToL2L n w₁))) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [h2ToL2L_strongHomFlow]
  rw [heq_int] at hibp
  simp only [Prod.map_apply]
  rw [h2ToL2L_apply w₀] at hibp
  linarith [hibp]

private lemma duhamel_weak_ibp {β s T : ℝ} (hs : 0 ≤ s) (hsT : s < T) (g : L2Space n)
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    ⟪g, weakTestL2 ψ hψ s⟫_ℝ =
      ∫ t in s..T, weakTestPairing β ψ hψ t (h1ValueL n (duhamelKernel n β t s g)) := by
  have hlhs_cont : Continuous fun f : L2Space n ↦ ⟪f, weakTestL2 ψ hψ s⟫_ℝ :=
    continuous_id.inner continuous_const
  have hrhs_cont : Continuous fun f : L2Space n ↦
      ∫ t in s..T, weakTestPairing β ψ hψ t (h1ValueL n (duhamelKernel n β t s f)) := by
    refine continuous_integral_weakTestPairing hs hsT.le
      (fun t ↦ ((h1ValueL n).comp (duhamelKernel n β t s)).isLinear)
      (fun f ↦ (((h1ValueL n).continuous.comp (continuous_duhamelKernel_uncurry n β f)).comp
        (continuous_id.prodMk continuous_const)).continuousOn)
      (by positivity : 0 ≤ √(1 + (T - s) ^ 2)) (fun t ht f ↦ ?_) hψ
    calc ‖h1ValueL n (duhamelKernel n β t s f)‖ ≤ ‖duhamelKernel n β t s f‖ := norm_h1ValueL_le _
      _ ≤ √(1 + (t - s) ^ 2) * ‖f‖ := norm_duhamelKernel_le n β hs ht.1 f
      _ ≤ √(1 + (T - s) ^ 2) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])) (norm_nonneg _)
  refine (denseRange_h2ToL2L n).induction_on g (isClosed_eq hlhs_cont hrhs_cont) fun w₁ ↦ ?_
  have hibp :=
    strong_weak_ibp hs hsT (w := strongDuhamel n β s w₁) (wv := strongDuhamelVel n β s w₁)
    (fun t ht ↦ ((hasDerivWithinAt_h1ValueL_duhamelKernel n β (h2ToL2L n w₁) hs ht.1).congr
      (fun _ hτ ↦ h2ToL2L_strongDuhamel w₁ hs hτ)
      (h2ToL2L_strongDuhamel w₁ hs ht.1)).congr_deriv
      (h2ToL2L_strongDuhamelVel w₁ hs ht.1).symm)
    (fun t ht ↦ hasDerivWithinAt_h2ToL2L_strongDuhamelVel w₁ hs ht.1) hψ
  rw [h2ToL2L_strongDuhamelVel w₁ hs le_rfl, duhamelKernelVel_self,
    h2ToL2L_strongDuhamel w₁ hs le_rfl, duhamelKernel_self, map_zero, inner_zero_left,
    inner_zero_left, sub_zero, mul_zero, sub_zero] at hibp
  refine hibp.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hsT.le] at ht
  rw [h2ToL2L_strongDuhamel w₁ hs ht.1]

private lemma integral_integral_triangle {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc 0 T ×ˢ Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, K t s) =
      ∫ s in (0 : ℝ)..T, ∫ t in s..T, K t s := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → ℝ := S.indicator (Function.uncurry K)
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (hK.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0
  have hG_int : Integrable G (μ.prod μ) := by
    refine (integrable_const M).mono' (hK_meas.indicator hS_meas) ?_
    have hae : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioo 0 T ×ˢ Ioo 0 T := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae] with p hp
    dsimp only [G]
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      exact (hM₀ p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hpS, norm_zero]; exact le_max_right _ _
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry G) hG_int
  have hlhs : (∫ t, ∫ s, G (t, s) ∂μ ∂μ) = ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, K t s := by
    rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hslice : (fun s ↦ G (t, s)) = (Iio t).indicator (fun s ↦ K t s) := by
      ext s; by_cases hs : s < t
      · simp [G, S, hs, indicator_of_mem]
      · simp [G, S, hs, indicator_of_notMem]
    rw [hslice, setIntegral_indicator measurableSet_Iio,
      show Ioo 0 T ∩ Iio t = Ioo 0 t by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
  have hrhs : (∫ s, ∫ t, G (t, s) ∂μ ∂μ) = ∫ s in (0 : ℝ)..T, ∫ t in s..T, K t s := by
    rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hslice : (fun t ↦ G (t, s)) = (Ioi s).indicator (fun t ↦ K t s) := by
      ext t; by_cases ht : s < t
      · simp [G, S, ht, indicator_of_mem]
      · simp [G, S, ht, indicator_of_notMem]
    rw [hslice, setIntegral_indicator measurableSet_Ioi,
      show Ioo 0 T ∩ Ioi s = Ioo s T by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
  dsimp only [Function.curry] at hswap
  rwa [hlhs, hrhs] at hswap

private lemma continuousOn_intervalIntegral_diag {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc 0 T ×ˢ Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, K t s) (Icc 0 T) := by
  intro t₀ ht₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK
  let η : ℝ := ε / (2 * (T + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η (by positivity)
  let δ₂ : ℝ := ε / (2 * (M + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun {t} ht_dist ht_mem ↦ ?_⟩
  have ht1 : dist t t₀ < δ₁ := ht_dist.trans_le (min_le_left _ _)
  have ht2 : |t - t₀| < δ₂ := by simpa only [Real.dist_eq] using ht_dist.trans_le (min_le_right _ _)
  have hint (τ ρ : ℝ) (hτ : τ ∈ Icc 0 T) (hρ : ρ ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ K τ s) volume 0 ρ :=
    ((hK.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hτ, hs⟩).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) hρ)).intervalIntegrable
  have hint_t0_t : IntervalIntegrable (fun s ↦ K t s) volume t₀ t :=
    ((hK.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht_mem, hs⟩).mono
      (uIcc_subset_Icc ht₀ ht_mem)).intervalIntegrable
  have hadj : (∫ s in (0 : ℝ)..t, K t s) =
      (∫ s in (0 : ℝ)..t₀, K t s) + ∫ s in t₀..t, K t s :=
    (intervalIntegral.integral_add_adjacent_intervals (hint t t₀ ht_mem ht₀) hint_t0_t).symm
  rw [Real.dist_eq, hadj, add_sub_right_comm]
  have hb1 : |(∫ s in (0 : ℝ)..t₀, K t s) - ∫ s in (0 : ℝ)..t₀, K t₀ s| ≤ η * t₀ := by
    rw [← intervalIntegral.integral_sub (hint t t₀ ht_mem ht₀) (hint t₀ t₀ ht₀ ht₀)]
    have h : ‖∫ s in (0 : ℝ)..t₀, (K t s - K t₀ s)‖ ≤ η * |t₀ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le ht₀.1] at hs
        have hpd : dist (t, s) (t₀, s) < δ₁ := by
          simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using ht1
        have hlt := hδ₁ (t, s) ⟨ht_mem, ⟨hs.1.le, hs.2.trans ht₀.2⟩⟩
          (t₀, s) ⟨ht₀, ⟨hs.1.le, hs.2.trans ht₀.2⟩⟩ hpd
        rw [Real.norm_eq_abs]
        simpa only [Function.uncurry_apply_pair, Real.dist_eq] using hlt.le
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₀.1] using h
  have hb2 : |∫ s in t₀..t, K t s| ≤ M * |t - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      (hM₀ (t, s) ⟨ht_mem, uIcc_subset_Icc ht₀ ht_mem (Ioc_subset_Icc_self hs)⟩).trans
        (le_max_left _ _)
  have h1_lt : η * t₀ < ε / 2 := by
    have hη_eq : η * (T + 1) = ε / 2 := by dsimp only [η]; field_simp
    calc η * t₀ < η * (T + 1) := mul_lt_mul_of_pos_left (by linarith [ht₀.2]) (by positivity)
      _ = ε / 2 := hη_eq
  have h2_lt : M * |t - t₀| < ε / 2 := by
    have hδ_eq : (M + 1) * δ₂ = ε / 2 := by
      dsimp only [δ₂]; field_simp; exact div_self (by positivity)
    calc M * |t - t₀| ≤ (M + 1) * |t - t₀| := by gcongr; linarith
      _ < (M + 1) * δ₂ := mul_lt_mul_of_pos_left ht2 (by positivity)
      _ = ε / 2 := hδ_eq
  linarith [abs_add_le ((∫ s in (0 : ℝ)..t₀, K t s) - ∫ s in (0 : ℝ)..t₀, K t₀ s)
    (∫ s in t₀..t, K t s)]

private lemma integral_u_rep_mul_eq {T : ℝ} (hT : 0 < T) {u : ℝ → H1Space n}
    {u_rep : ℝ → Space n → ℝ}
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ))
    (w : ℝ → ℝ) (g : ℝ → Space n → ℝ) (hg_cont : ∀ t, Continuous (g t))
    (hg_cpt : ∀ t, HasCompactSupport (g t)) :
    (∫ t in (0 : ℝ)..T, w t * ∫ x : Space n, u_rep t x * g t x) =
      ∫ t in (0 : ℝ)..T,
        w t * ⟪h1ValueL n (u t), toL2OfCompact (g t) (hg_cont t) (hg_cpt t)⟫_ℝ := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at hae'
  filter_upwards [hae'] with t ht ht_mem
  rw [uIoc_of_le hT.le] at ht_mem; congr 1; rw [inner_toL2OfCompact]
  refine integral_congr_ae ?_
  filter_upwards [ht ht_mem] with x hx; rw [hx]

private lemma continuousOn_intervalIntegral_duhamel_inner {n : ℕ} {β T : ℝ} (hT : 0 < T)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T))
    {Φ : ℝ → L2Space n} (hΦ : Continuous Φ) :
    ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t, ⟪h1ValueL n (duhamelKernel n β t s (F s)), Φ t⟫_ℝ)
      (Icc 0 T) :=
  continuousOn_intervalIntegral_diag hT
    (K := fun t s ↦ ⟪h1ValueL n (duhamelKernel n β t s (F s)), Φ t⟫_ℝ)
    (((h1ValueL n).continuous.comp_continuousOn (continuousOn_duhamelKernel_comp_Icc n β hF)).inner
      (hΦ.comp continuous_fst).continuousOn)

private lemma inner_h1ValueL_intervalIntegral_duhamel {n : ℕ} {β T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) {F : ℝ → L2Space n} (hF_cont : ContinuousOn F (Icc 0 T))
    (φ : L2Space n) :
    ⟪h1ValueL n (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)), φ⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪h1ValueL n (duhamelKernel n β t s (F s)), φ⟫_ℝ := by
  have hint_K : IntervalIntegrable (fun s ↦ duhamelKernel n β t s (F s)) volume 0 t :=
    (((continuousOn_duhamelKernel_comp_Icc n β hF_cont).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht)).intervalIntegrable
  rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ), ← ContinuousLinearMap.comp_apply]
  refine (((innerSL ℝ φ).comp (h1ValueL n)).intervalIntegral_comp_comm hint_K).symm.trans
    (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

private lemma continuous_weakTestLapL2 {n : ℕ} {T : ℝ} {ψ : ℝ × Space n → ℝ}
    (hψ : IsWeakTestFun n T ψ) : Continuous (weakTestLapL2 ψ hψ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weakTestLapL2 hψ t).continuousAt

private lemma continuousOn_one_add_rpow_neg {β a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-β)) (Icc a b) :=
  (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
    Or.inl (by dsimp; linarith [ha.trans ht.1])

private lemma continuousOn_beta_one_add_rpow {β a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ β * (1 + t) ^ (-(β + 1))) (Icc a b) :=
  continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
    Or.inl (by dsimp; linarith [ha.trans ht.1]))

private lemma integral_mul_inner_mild_eq {n : ℕ} {hn : 1 ≤ n} {β p T : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsMildSolutionOn hn β hp T u₀ u₁ u)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T)) (Φ : ℝ → L2Space n) (hΦ : Continuous Φ) :
    (∫ t in (0 : ℝ)..T, w t * ⟪h1ValueL n (u t), Φ t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T, w t * ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, w t * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))), Φ t⟫_ℝ := by
  have hF_cont : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (u s)) (Icc 0 T) :=
    (continuous_powerNonlinL2 hn hp).comp_continuousOn hu.2.1
  have hI1 : IntervalIntegrable
      (fun t ↦ w t * ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ) volume 0 T :=
    (hw.mul (((h1ValueL n).continuous.comp ((continuous_homFlow_uncurry n β (u₀, u₁)).comp
      (continuous_id.prodMk continuous_const))).inner (𝕜 := ℝ) hΦ).continuousOn
      ).intervalIntegrable_of_Icc (μ := volume) hu.1.le
  have hI2 : IntervalIntegrable
      (fun t ↦ w t * ∫ s in (0 : ℝ)..t,
        ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))), Φ t⟫_ℝ)
      volume 0 T :=
    (hw.mul (continuousOn_intervalIntegral_duhamel_inner hu.1 hF_cont hΦ)
      ).intervalIntegrable_of_Icc (μ := volume) hu.1.le
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
    (intervalIntegral.integral_add hI1 hI2)
  rw [uIcc_of_le hu.1.le] at ht
  have hval : h1ValueL n (u t) =
      h1ValueL n (homFlow n β t 0 (u₀, u₁)) +
        h1ValueL n (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))) :=
    ((congrArg (h1ValueL n) (hu.2.2.2.2.2 t ht)).trans
      (congrArg (h1ValueL n) (inhomFlow_def ..))).trans (map_add (h1ValueL n) _ _)
  calc w t * ⟪h1ValueL n (u t), Φ t⟫_ℝ
      = w t * (⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ +
          ⟪h1ValueL n (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            Φ t⟫_ℝ) := by rw [hval, inner_add_left]
    _ = w t * ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ +
          w t * ⟪h1ValueL n
            (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            Φ t⟫_ℝ := mul_add _ _ _
    _ = w t * ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ +
          w t * ∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))), Φ t⟫_ℝ :=
        congrArg (w t * ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), Φ t⟫_ℝ + ·)
          (congrArg (w t * ·) (inner_h1ValueL_intervalIntegral_duhamel hu.1.le ht hF_cont (Φ t)))

private lemma hom_weak_pairing_split {n : ℕ} {β T : ℝ} (hT : 0 < T)
    (u₀ : H1Space n) (u₁ : L2Space n) {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    (∫ t in (0 : ℝ)..T, weakTestPairing β ψ hψ t (h1ValueL n (homFlow n β t 0 (u₀, u₁)))) =
      (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) := by
  have hV_hom : ContinuousOn (fun t ↦ h1ValueL n (homFlow n β t 0 (u₀, u₁))) (Icc 0 T) :=
    ((h1ValueL n).continuous.comp ((continuous_homFlow_uncurry n β (u₀, u₁)).comp
      (continuous_id.prodMk continuous_const))).continuousOn
  have i1 := (hV_hom.inner (𝕜 := ℝ)
    (continuous_weakTestDttL2 hψ).continuousOn).intervalIntegrable_of_Icc (μ := volume) hT.le
  have i2 := ((continuousOn_one_add_rpow_neg (β := β) (b := T) le_rfl).mul
    (hV_hom.inner (𝕜 := ℝ) (continuous_weakTestLapDtL2 hψ).continuousOn)
    ).intervalIntegrable_of_Icc (μ := volume) hT.le
  have i3 := (hV_hom.inner (𝕜 := ℝ)
    (continuous_weakTestLapL2 hψ).continuousOn).intervalIntegrable_of_Icc (μ := volume) hT.le
  have i4 := ((continuousOn_beta_one_add_rpow (β := β) (b := T) le_rfl).mul
    (hV_hom.inner (𝕜 := ℝ) (continuous_weakTestLapL2 hψ).continuousOn)
    ).intervalIntegrable_of_Icc (μ := volume) hT.le
  refine (intervalIntegral.integral_congr fun t _ ↦ weakTestPairing_def β ψ hψ t _).trans ?_
  refine (intervalIntegral.integral_sub ((i1.add i2).sub i3) i4).trans ?_
  refine congrArg₂ (· - ·) ?_ rfl
  refine (intervalIntegral.integral_sub (i1.add i2) i3).trans ?_
  exact congrArg₂ (· - ·) (intervalIntegral.integral_add i1 i2) rfl

private lemma duhamel_weak_pairing_split {n : ℕ} {β T : ℝ} (hT : 0 < T)
    {F : ℝ → L2Space n} (hF_cont : ContinuousOn F (Icc 0 T))
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      weakTestPairing β ψ hψ t (h1ValueL n (duhamelKernel n β t s (F s)))) =
      (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapL2 ψ hψ t⟫_ℝ) := by
  have hV_joint : ContinuousOn (fun p : ℝ × ℝ ↦ h1ValueL n (duhamelKernel n β p.1 p.2 (F p.2)))
      (Icc 0 T ×ˢ Icc 0 T) :=
    (h1ValueL n).continuous.comp_continuousOn (continuousOn_duhamelKernel_comp_Icc n β hF_cont)
  have j1 := (continuousOn_intervalIntegral_duhamel_inner (β := β) hT hF_cont
    (continuous_weakTestDttL2 hψ)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have j2 := ((continuousOn_one_add_rpow_neg (β := β) (b := T) le_rfl).mul
    (continuousOn_intervalIntegral_duhamel_inner (β := β) hT hF_cont
      (continuous_weakTestLapDtL2 hψ))).intervalIntegrable_of_Icc (μ := volume) hT.le
  have j3 := (continuousOn_intervalIntegral_duhamel_inner (β := β) hT hF_cont
    (continuous_weakTestLapL2 hψ)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have j4 := ((continuousOn_beta_one_add_rpow (β := β) (b := T) le_rfl).mul
    (continuousOn_intervalIntegral_duhamel_inner (β := β) hT hF_cont
      (continuous_weakTestLapL2 hψ))).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hinner : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      weakTestPairing β ψ hψ t (h1ValueL n (duhamelKernel n β t s (F s)))) =
      ∫ t in (0 : ℝ)..T,
        ((∫ s in (0 : ℝ)..t, ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestDttL2 ψ hψ t⟫_ℝ) +
          (1 + t) ^ (-β) * (∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapL2 ψ hψ t⟫_ℝ) -
          β * (1 + t) ^ (-(β + 1)) * (∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (F s)), weakTestLapL2 ψ hψ t⟫_ℝ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    have hV_s : ContinuousOn (fun s ↦ h1ValueL n (duhamelKernel n β t s (F s))) (Icc 0 T) :=
      hV_joint.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩
    have s1 := ((hV_s.inner (𝕜 := ℝ) (continuousOn_const (c := weakTestDttL2 ψ hψ t))).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht)).intervalIntegrable (μ := volume)
    have s2 := ((hV_s.inner (𝕜 := ℝ) (continuousOn_const (c := weakTestLapDtL2 ψ hψ t))).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht)).intervalIntegrable (μ := volume)
    have s3 := ((hV_s.inner (𝕜 := ℝ) (continuousOn_const (c := weakTestLapL2 ψ hψ t))).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht)).intervalIntegrable (μ := volume)
    let c₁ : ℝ := (1 + t) ^ (-β)
    let c₂ : ℝ := β * (1 + t) ^ (-(β + 1))
    refine (intervalIntegral.integral_congr fun s _ ↦ weakTestPairing_def β ψ hψ t _).trans ?_
    refine (intervalIntegral.integral_sub ((s1.add (s2.const_mul c₁)).sub s3)
      (s3.const_mul c₂)).trans ?_
    refine congrArg₂ (· - ·) ?_ (intervalIntegral.integral_const_mul c₂ _)
    refine (intervalIntegral.integral_sub (s1.add (s2.const_mul c₁)) s3).trans ?_
    refine congrArg₂ (· - ·) ?_ rfl
    refine (intervalIntegral.integral_add s1 (s2.const_mul c₁)).trans ?_
    exact congrArg₂ (· + ·) rfl (intervalIntegral.integral_const_mul c₁ _)
  refine hinner.trans ?_
  refine (intervalIntegral.integral_sub ((j1.add j2).sub j3) j4).trans ?_
  refine congrArg₂ (· - ·) ?_ rfl
  refine (intervalIntegral.integral_sub (j1.add j2) j3).trans ?_
  exact congrArg₂ (· - ·) (intervalIntegral.integral_add j1 j2) rfl

private lemma weak_identity_of_isMildSolutionOn {n : ℕ} {hn : 1 ≤ n} {β p T : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) {u_rep : ℝ → Space n → ℝ}
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ))
    {ψ : ℝ × Space n → ℝ} (hψ : IsWeakTestFun n T ψ) :
    (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u_rep t x| ^ p * ψ (t, x)) +
        (∫ x : Space n, (u₁ : Space n → ℝ) x * ψ (0, x)) -
        (∫ x : Space n, (h1ValueL n u₀ : Space n → ℝ) x * weakTestLap ψ 0 x) -
        (∫ x : Space n, (h1ValueL n u₀ : Space n → ℝ) x * weakTestDt ψ 0 x) =
      (∫ t in (0 : ℝ)..T, ∫ x : Space n, u_rep t x * weakTestDtt ψ t x) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ x : Space n, u_rep t x * weakTestLapDt ψ t x) -
        (∫ t in (0 : ℝ)..T, ∫ x : Space n, u_rep t x * weakTestLap ψ t x) -
        (∫ t in (0 : ℝ)..T,
          β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u_rep t x * weakTestLap ψ t x) := by
  have hF_cont : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (u s)) (Icc 0 T) :=
    (continuous_powerNonlinL2 hn hp).comp_continuousOn hu.2.1
  have hnonlin_eq : (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u_rep t x| ^ p * ψ (t, x)) =
      ∫ s in (0 : ℝ)..T, ⟪powerNonlinL2 n p hn hp (u s), weakTestL2 ψ hψ s⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae' : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) := by
      rwa [← restrict_Ioo_eq_restrict_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioc] at hae'
    filter_upwards [hae'] with t ht ht_mem
    rw [uIoc_of_le hu.1.le] at ht_mem; rw [inner_weakTestL2]
    refine integral_congr_ae ?_
    filter_upwards [ht ht_mem, powerNonlinL2_ae_eq hn hp (u t)] with x hx1 hx2; rw [hx1, hx2]
  have hdtt_eq := integral_u_rep_mul_eq hu.1 hae (fun _ ↦ (1 : ℝ)) (@weakTestDtt n ψ)
    (continuous_slice_of_uncurry hψ.continuous_weakTestDtt)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestDtt)
  have hlapdt_eq := integral_u_rep_mul_eq hu.1 hae (fun t ↦ (1 + t) ^ (-β)) (@weakTestLapDt n ψ)
    (continuous_slice_of_uncurry hψ.continuous_weakTestLapDt)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLapDt)
  have hlap_eq := integral_u_rep_mul_eq hu.1 hae (fun _ ↦ (1 : ℝ)) (@weakTestLap n ψ)
    (continuous_slice_of_uncurry hψ.continuous_weakTestLap)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLap)
  have hdamp_eq := integral_u_rep_mul_eq hu.1 hae (fun t ↦ β * (1 + t) ^ (-(β + 1)))
    (@weakTestLap n ψ)
    (continuous_slice_of_uncurry hψ.continuous_weakTestLap)
    (hasCompactSupport_slice_of_uncurry hψ.hasCompactSupport_weakTestLap)
  simp only [one_mul] at hdtt_eq hlap_eq
  have h1 := integral_mul_inner_mild_eq hu (fun _ ↦ (1 : ℝ)) continuousOn_const
    (weakTestDttL2 ψ hψ) (continuous_weakTestDttL2 hψ)
  simp only [one_mul] at h1
  have h2 := integral_mul_inner_mild_eq hu (fun t ↦ (1 + t) ^ (-β))
    (continuousOn_one_add_rpow_neg (β := β) (b := T) le_rfl)
    (weakTestLapDtL2 ψ hψ) (continuous_weakTestLapDtL2 hψ)
  have h3 := integral_mul_inner_mild_eq hu (fun _ ↦ (1 : ℝ)) continuousOn_const
    (weakTestLapL2 ψ hψ) (continuous_weakTestLapL2 hψ)
  simp only [one_mul] at h3
  have h4 := integral_mul_inner_mild_eq hu (fun t ↦ β * (1 + t) ^ (-(β + 1)))
    (continuousOn_beta_one_add_rpow (β := β) (b := T) le_rfl)
    (weakTestLapL2 ψ hψ) (continuous_weakTestLapL2 hψ)
  have hV_joint : ContinuousOn
      (fun q : ℝ × ℝ ↦ h1ValueL n (duhamelKernel n β q.1 q.2 (powerNonlinL2 n p hn hp (u q.2))))
      (Icc 0 T ×ˢ Icc 0 T) :=
    (h1ValueL n).continuous.comp_continuousOn (continuousOn_duhamelKernel_comp_Icc n β hF_cont)
  have hK_joint_all : ContinuousOn (fun q : ℝ × ℝ ↦
      weakTestPairing β ψ hψ q.1
        (h1ValueL n (duhamelKernel n β q.1 q.2 (powerNonlinL2 n p hn hp (u q.2)))))
      (Icc 0 T ×ˢ Icc 0 T) :=
    (((hV_joint.inner (𝕜 := ℝ)
      ((continuous_weakTestDttL2 hψ).comp continuous_fst).continuousOn).add
      (((continuousOn_one_add_rpow_neg (β := β) (b := T) le_rfl).comp
          (continuous_fst.continuousOn (s := Icc 0 T ×ˢ Icc 0 T)) fun _ hq ↦ hq.1).mul
        (hV_joint.inner (𝕜 := ℝ)
          ((continuous_weakTestLapDtL2 hψ).comp continuous_fst).continuousOn))).sub
      (hV_joint.inner (𝕜 := ℝ)
        ((continuous_weakTestLapL2 hψ).comp continuous_fst).continuousOn)).sub
      (((continuousOn_beta_one_add_rpow (β := β) (b := T) le_rfl).comp
          (continuous_fst.continuousOn (s := Icc 0 T ×ˢ Icc 0 T)) fun _ hq ↦ hq.1).mul
        (hV_joint.inner (𝕜 := ℝ)
          ((continuous_weakTestLapL2 hψ).comp continuous_fst).continuousOn))
  have hduhamel_tot :
      (∫ s in (0 : ℝ)..T, ⟪powerNonlinL2 n p hn hp (u s), weakTestL2 ψ hψ s⟫_ℝ) =
        ∫ s in (0 : ℝ)..T, ∫ t in s..T,
          weakTestPairing β ψ hψ t
            (h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s)))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne_T : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by
      rw [ae_iff]; simp
    filter_upwards [hne_T] with s hs_ne hs
    rw [uIoc_of_le hu.1.le] at hs
    exact duhamel_weak_ibp hs.1.le (lt_of_le_of_ne hs.2 hs_ne)
      (powerNonlinL2 n p hn hp (u s)) hψ
  have h12 :
      (∫ s in (0 : ℝ)..T, ⟪powerNonlinL2 n p hn hp (u s), weakTestL2 ψ hψ s⟫_ℝ) +
        (⟪u₁, weakTestL2 ψ hψ 0⟫_ℝ - ⟪h1ValueL n u₀, weakTestLapL2 ψ hψ 0⟫_ℝ -
          ⟪h1ValueL n u₀, weakTestDtL2 ψ hψ 0⟫_ℝ) =
      ((∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ)) +
      ((∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ)) :=
    congrArg₂ (· + ·)
      ((hduhamel_tot.trans (integral_integral_triangle hu.1
        (K := fun t s ↦ weakTestPairing β ψ hψ t
          (h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s)))))
        hK_joint_all).symm).trans
        (duhamel_weak_pairing_split hu.1 hF_cont hψ))
      ((hom_weak_ibp hu.1 (u₀, u₁) hψ).trans (hom_weak_pairing_split hu.1 u₀ u₁ hψ))
  have h34_step :
      (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestDttL2 ψ hψ t⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ⟪h1ValueL n (u t), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T,
            β * (1 + t) ^ (-(β + 1)) * ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) =
      ((∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestDttL2 ψ hψ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestDttL2 ψ hψ t⟫_ℝ) +
      ((∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapDtL2 ψ hψ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapDtL2 ψ hψ t⟫_ℝ) -
      ((∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ) -
      ((∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ) :=
    congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2) h3) h4
  have h34 :
      (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestDttL2 ψ hψ t⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ⟪h1ValueL n (u t), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T,
            β * (1 + t) ^ (-(β + 1)) * ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) =
      ((∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ s in (0 : ℝ)..t,
          ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
            weakTestLapL2 ψ hψ t⟫_ℝ)) +
      ((∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestDttL2 ψ hψ t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) *
          ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ)) := by
    refine h34_step.trans ?_; abel
  calc (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u_rep t x| ^ p * ψ (t, x)) +
          (∫ x : Space n, (u₁ : Space n → ℝ) x * ψ (0, x)) -
          (∫ x : Space n, (h1ValueL n u₀ : Space n → ℝ) x * weakTestLap ψ 0 x) -
          (∫ x : Space n, (h1ValueL n u₀ : Space n → ℝ) x * weakTestDt ψ 0 x)
      = (∫ s in (0 : ℝ)..T, ⟪powerNonlinL2 n p hn hp (u s), weakTestL2 ψ hψ s⟫_ℝ) +
          (⟪u₁, weakTestL2 ψ hψ 0⟫_ℝ - ⟪h1ValueL n u₀, weakTestLapL2 ψ hψ 0⟫_ℝ -
            ⟪h1ValueL n u₀, weakTestDtL2 ψ hψ 0⟫_ℝ) :=
        (congrArg₂ (· - ·)
          (congrArg₂ (· - ·) (congrArg₂ (· + ·) hnonlin_eq (inner_weakTestL2 u₁ hψ 0).symm)
            (inner_weakTestLapL2 (h1ValueL n u₀) hψ 0).symm)
          (inner_weakTestDtL2 (h1ValueL n u₀) hψ 0).symm).trans (by abel)
    _ = ((∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
              weakTestDttL2 ψ hψ t⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
              weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
              weakTestLapL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ s in (0 : ℝ)..t,
            ⟪h1ValueL n (duhamelKernel n β t s (powerNonlinL2 n p hn hp (u s))),
              weakTestLapL2 ψ hψ t⟫_ℝ)) +
        ((∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestDttL2 ψ hψ t⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) *
            ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) *
            ⟪h1ValueL n (homFlow n β t 0 (u₀, u₁)), weakTestLapL2 ψ hψ t⟫_ℝ)) := h12
    _ = (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestDttL2 ψ hψ t⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ⟪h1ValueL n (u t), weakTestLapDtL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T, ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) -
          (∫ t in (0 : ℝ)..T,
            β * (1 + t) ^ (-(β + 1)) * ⟪h1ValueL n (u t), weakTestLapL2 ψ hψ t⟫_ℝ) := h34.symm
    _ = (∫ t in (0 : ℝ)..T, ∫ x : Space n, u_rep t x * weakTestDtt ψ t x) +
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ x : Space n, u_rep t x * weakTestLapDt ψ t x) -
          (∫ t in (0 : ℝ)..T, ∫ x : Space n, u_rep t x * weakTestLap ψ t x) -
          (∫ t in (0 : ℝ)..T,
            β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u_rep t x * weakTestLap ψ t x) :=
        congrArg₂ (· - ·)
          (congrArg₂ (· - ·) (congrArg₂ (· + ·) hdtt_eq.symm hlapdt_eq.symm) hlap_eq.symm)
          hdamp_eq.symm

/-! ### Main mild-to-weak equivalence theorems -/

/-- Any jointly `AEStronglyMeasurable` space-time representative of a semilinear mild solution on
`[0, T]` (`T > 0`) is a weak solution on `(0, T) × ℝⁿ`. -/
theorem IsMildSolutionOn.isWeakSolutionOn_of_aestronglyMeasurable {n : ℕ} {hn : 1 ≤ n} {β p T : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) {u_rep : ℝ → Space n → ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry u_rep)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ)) :
    IsWeakSolutionOn n β p T (h1ValueL n u₀ : Space n → ℝ) (u₁ : Space n → ℝ) u_rep :=
  isWeakSolutionOn_iff.mpr
    ⟨hu.1, (Lp.memLp (h1ValueL n u₀)).locallyIntegrable (by norm_num),
      (Lp.memLp u₁).locallyIntegrable (by norm_num), hmeas,
      fun _ hK ↦ integrableOn_rpow_of_aestronglyMeasurable_ae_eq hn hp hu.2.1 hmeas hae hK,
      fun _ hψ ↦ weak_identity_of_isMildSolutionOn hu hae hψ⟩

/-- Every semilinear mild solution `u` on `[0, T]` (`T > 0`) admits a jointly measurable space-time
representative `u_rep : ℝ → Space n → ℝ` matching `u₀` at `t = 0` and solving the weak formulation
on `(0, T) × ℝⁿ`. -/
theorem IsMildSolutionOn.exists_isWeakSolutionOn {n : ℕ} {hn : 1 ≤ n} {β p T : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) :
    ∃ u_rep : ℝ → Space n → ℝ,
      Measurable (Function.uncurry u_rep) ∧
      u_rep 0 = (h1ValueL n u₀ : Space n → ℝ) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ)) ∧
      IsWeakSolutionOn n β p T (h1ValueL n u₀ : Space n → ℝ) (u₁ : Space n → ℝ) u_rep := by
  obtain ⟨F, hF_meas, hF_ae⟩ := exists_measurable_ae_eq_of_continuousOn_Icc hu.1
    ((h1ValueL n).continuous.comp_continuousOn hu.2.1)
  let u_rep : ℝ → Space n → ℝ := fun t x ↦
    if t = 0 then (h1ValueL n u₀ : Space n → ℝ) x else F (t, x)
  have hu_meas : Measurable (Function.uncurry u_rep) := by
    have heq : Function.uncurry u_rep = fun tx : ℝ × Space n ↦
        if tx.1 = 0 then (h1ValueL n u₀ : Space n → ℝ) tx.2 else F tx := by
      ext ⟨t, x⟩; rfl
    rw [heq]
    exact Measurable.ite ((measurableSet_singleton 0).preimage measurable_fst)
      ((Lp.stronglyMeasurable (h1ValueL n u₀)).measurable.comp measurable_snd) hF_meas
  have hu_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) := by
    filter_upwards [hF_ae, ae_restrict_mem measurableSet_Ioo] with t ht_ae ht
    have hne : t ≠ 0 := ne_of_gt ht.1
    have hslice : u_rep t = fun x ↦ F (t, x) := funext fun x ↦ by simp [u_rep, hne]
    rwa [hslice]
  exact ⟨u_rep, hu_meas, funext fun x ↦ by simp [u_rep], hu_ae,
    hu.isWeakSolutionOn_of_aestronglyMeasurable hu_meas.aestronglyMeasurable hu_ae⟩

/-- Any jointly `AEStronglyMeasurable` space-time representative of a global semilinear mild
solution is a global weak solution on `(0, ∞) × ℝⁿ`. -/
theorem IsGlobalMildSolution.isGlobalWeakSolution_of_aestronglyMeasurable {n : ℕ} {hn : 1 ≤ n}
    {β p : ℝ} {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsGlobalMildSolution hn β hp u₀ u₁ u)
    {u_rep : ℝ → Space n → ℝ}
    (hmeas : ∀ T > 0, AEStronglyMeasurable (Function.uncurry u_rep)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Space n))))
    (hae : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ)) :
    IsGlobalWeakSolution n β p (h1ValueL n u₀ : Space n → ℝ) (u₁ : Space n → ℝ) u_rep :=
  fun T hT ↦ (hu T hT).isWeakSolutionOn_of_aestronglyMeasurable (hmeas T hT) (hae T hT)

/-- Every global semilinear mild solution `u` admits a single global jointly measurable space-time
representative `u_rep : ℝ → Space n → ℝ` matching `u₀` at `t = 0` and solving the weak formulation
on `(0, T) × ℝⁿ` for every `T > 0`. -/
theorem IsGlobalMildSolution.exists_isGlobalWeakSolution {n : ℕ} {hn : 1 ≤ n} {β p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsGlobalMildSolution hn β hp u₀ u₁ u) :
    ∃ u_rep : ℝ → Space n → ℝ,
      Measurable (Function.uncurry u_rep) ∧
      u_rep 0 = (h1ValueL n u₀ : Space n → ℝ) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ)) ∧
      IsGlobalWeakSolution n β p (h1ValueL n u₀ : Space n → ℝ) (u₁ : Space n → ℝ) u_rep := by
  have hex (k : ℕ) : ∃ Fk : ℝ × Space n → ℝ, Measurable Fk ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 ((k + 1 : ℕ) : ℝ))),
        (fun x ↦ Fk (t, x)) =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) :=
    exists_measurable_ae_eq_of_continuousOn_Icc (by positivity)
      ((h1ValueL n).continuous.comp_continuousOn (hu ((k + 1 : ℕ) : ℝ) (by positivity)).2.1)
  choose F hF_meas hF_ae using hex
  let u_rep : ℝ → Space n → ℝ := fun t x ↦
    if t ≤ 0 then (h1ValueL n u₀ : Space n → ℝ) x else F (Nat.floor t) (t, x)
  have hu_meas : Measurable (Function.uncurry u_rep) := by
    have heq : Function.uncurry u_rep = fun tx : ℝ × Space n ↦
        if tx.1 ≤ 0 then (h1ValueL n u₀ : Space n → ℝ) tx.2 else F (Nat.floor tx.1) tx := by
      ext ⟨t, x⟩; rfl
    rw [heq]
    have hpiece : Measurable (fun tx : ℝ × Space n ↦ F (Nat.floor tx.1) tx) := by
      intro s hs
      have hset : (fun tx : ℝ × Space n ↦ F (Nat.floor tx.1) tx) ⁻¹' s =
          ⋃ k : ℕ, ((Nat.floor ∘ Prod.fst) ⁻¹' {k}) ∩ (F k ⁻¹' s) := by
        ext tx; simp [eq_comm]
      rw [hset]
      refine MeasurableSet.iUnion fun k ↦ ?_
      exact ((Nat.measurable_floor.comp measurable_fst) (measurableSet_singleton k)).inter
        (hF_meas k hs)
    exact Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      ((Lp.stronglyMeasurable (h1ValueL n u₀)).measurable.comp measurable_snd) hpiece
  have hu_ae (T : ℝ) (hT : 0 < T) : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      u_rep t =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) := by
    have hall : ∀ᵐ t : ℝ, ∀ k : ℕ, t ∈ Ioo 0 ((k + 1 : ℕ) : ℝ) →
        (fun x ↦ F k (t, x)) =ᵐ[volume] (h1ValueL n (u t) : Space n → ℝ) := by
      rw [ae_all_iff]; intro k
      exact (ae_restrict_iff' measurableSet_Ioo).mp (hF_ae k)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hall] with t ht ht_mem
    have hnot : ¬ t ≤ 0 := not_le.mpr ht_mem.1
    have hslice : u_rep t = fun x ↦ F (Nat.floor t) (t, x) := funext fun x ↦ by simp [u_rep, hnot]
    rw [hslice]
    refine ht (Nat.floor t) ⟨ht_mem.1, ?_⟩
    push_cast; exact Nat.lt_floor_add_one t
  exact ⟨u_rep, hu_meas, funext fun x ↦ by simp [u_rep], hu_ae,
    hu.isGlobalWeakSolution_of_aestronglyMeasurable
      (fun _ _ ↦ hu_meas.aestronglyMeasurable) hu_ae⟩

end WeakIdentity

end Papers.arxiv_2111_01433
