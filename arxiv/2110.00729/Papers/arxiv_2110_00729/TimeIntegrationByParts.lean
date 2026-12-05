module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.SliceCalculus
public import Papers.arxiv_2110_00729.TestCutoffs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Temporal and Space-Time Fractional Integration by Parts

This module formalizes the power-coercivity growth bound and flux integrability, separable
space-time test functions and shifted nonlinear multipliers, absolutely continuous temporal slice
representatives matching the initial trace $u_0$, linear and shifted-power temporal integration by
parts, and space-time fractional integration by parts for Kirane–Fino–Kerbal
(`arXiv:2110.00729v1`) under standard Lean axioms.

## Main declarations

* Power-coercivity flux growth and integrability (`Papers.arxiv_2110_00729`):
  `IsFluxPowerCoercive.norm_le`, `IsFluxPowerCoercive.integrableOn_flux_inner_testFun`.
* Separable space-time test functions and nonlinear multipliers:
  `separableSpaceTime`, `paperTestPhi_eq_separableSpaceTime_nat`,
  `setIntegral_spaceTimeSlab_eq_localizedCylinder`,
  `setIntegral_spaceTimeSlab_eq_localizedCylinder_of_ae`,
  `isAdmissibleTestFun_separableSpaceTime`, `halfSpaceWeakGrad_separableSpaceTime_ae_eq`,
  `isAdmissibleTestFun_shiftedPowerTest_separable`,
  `halfSpaceWeakGrad_shiftedPowerTest_separable_ae_eq`.
* Absolutely continuous temporal slice trace:
  `exists_ac_slice_of_contTimeL2Loc_memW12`.
* Linear and shifted-power temporal integration by parts:
  `integral_slabWeakTimeDeriv_separableSpaceTime_eq`,
  `shiftedPower_J1_J2_J3_combination`,
  `integral_slabWeakTimeDeriv_shiftedPowerTest_separableSpaceTime_eq`.
* Space-time fractional integration by parts and cutoff derivatives:
  `integral_riemannLiouville_mul_paperTestPhi_eq`,
  `gamma_mul_integral_riemannLiouville_mul_paperTestPhi_eq`,
  `deriv_timePart_paperTestPhi`, `contDiff_one_timePart_paperTestPhi`,
  `timePart_paperTestPhi_eq_zero_of_ge`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Remark 1.3
  (`\label{condition2}`), Section 2 (`\label{IP}`, `\label{I3}`, Lemma 2.7), Section 3
  (`\label{testfunction}`, `\label{estiA}`, `\label{Eq1}`, `J_1`–`J_3`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

/-! ### 1. Power-Coercivity Automatic Growth Bound and Flux Integrability -/

section PowerCoercivity

/-- Power coercivity $\langle A(t, x, u, w), w \rangle \ge c_3 \|A(t, x, u, w)\|^{p/(p - 1)}$
automatically implies the upper growth bound $\|A(t, x, u, w)\| \le c_3^{-(p - 1)} \|w\|^{p - 1}$
for $p > 1$, $t > 0$, and $u \ge 0$. -/
theorem IsFluxPowerCoercive.norm_le {d : ℕ} {p c₃ : ℝ} (hp : 1 < p)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hA : IsFluxPowerCoercive d p c₃ A)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {u : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hu : 0 ≤ u) :
    ‖A t x u w‖ ≤ c₃ ^ (-(p - 1)) * ‖w‖ ^ (p - 1) := by
  have hc₃ : 0 < c₃ := hA.1
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_lt_of_le (norm_nonneg (A t x u w)) with ha0 | ha
  · rw [← ha0]
    exact mul_nonneg (Real.rpow_nonneg hc₃.le _) (Real.rpow_nonneg (norm_nonneg w) _)
  · have hco : c₃ * ‖A t x u w‖ ^ (p / (p - 1)) ≤ ‖A t x u w‖ * ‖w‖ :=
      (hA.2 t x u w ht hu).trans (real_inner_le_norm _ _)
    have hexp : p / (p - 1) = 1 / (p - 1) + 1 := by field_simp [hp1.ne']; ring
    rw [hexp, Real.rpow_add ha, Real.rpow_one, ← mul_assoc, mul_comm ‖A t x u w‖ ‖w‖] at hco
    have h1 : c₃ * ‖A t x u w‖ ^ (1 / (p - 1)) ≤ ‖w‖ := le_of_mul_le_mul_right hco ha
    have h2 : ‖A t x u w‖ ^ (1 / (p - 1)) ≤ c₃⁻¹ * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₃.le)
      rwa [inv_mul_cancel_left₀ hc₃.ne'] at this
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) h2 hp1.le
    rwa [← Real.rpow_mul ha.le, one_div_mul_cancel hp1.ne', Real.rpow_one,
      Real.mul_rpow (inv_nonneg.mpr hc₃.le) (norm_nonneg w), ← Real.rpow_neg_one c₃,
      ← Real.rpow_mul hc₃.le, show (-1 : ℝ) * (p - 1) = -(p - 1) by ring] at hpow

/-- Spatial flux term $\int_{Q_T} \langle A(t, x, u, \nabla u), \nabla \varphi \rangle$ is
integrable on $Q_T$ for every Carathéodory flux satisfying the power-coercivity condition and
every admissible test function $\varphi$. -/
theorem IsFluxPowerCoercive.integrableOn_flux_inner_testFun {d : ℕ} {p c₃ : ℝ} (hp : 1 < p)
    {T : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (spaceTimeSlab d T)))
    (hu_w : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsAdmissibleTestFun d (ENNReal.ofReal p) T φ) :
    IntegrableOn
      (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z))
      (spaceTimeSlab d T) volume := by
  let A_reg : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) := fun t x v w ↦ A t x v w + pLaplacianFlux p w
  have hReg_c : IsCaratheodoryFlux d A_reg := by
    refine ⟨?_, fun v w hv ↦ (hAc.2 v w hv).add aestronglyMeasurable_const⟩
    filter_upwards [hAc.1] with z hz
    exact hz.add ((continuous_pLaplacianFlux hp).comp continuous_snd).continuousOn
  have hc₃_pow : 0 < c₃ ^ (-(p - 1)) := Real.rpow_pos_of_pos hAp.1 _
  have hReg_g : IsCoerciveBoundedFlux d p 1 (c₃ ^ (-(p - 1)) + 1) A_reg := by
    refine ⟨one_pos, by positivity, fun t x v w ht hv ↦ ⟨?_, ?_⟩⟩
    · have hA_nn : 0 ≤ inner ℝ (A t x v w) w :=
        (mul_nonneg hAp.1.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hAp.2 t x v w ht hv)
      rw [one_mul, inner_add_left, inner_pLaplacianFlux_self hp w]
      linarith
    · calc ‖A t x v w + pLaplacianFlux p w‖
          ≤ ‖A t x v w‖ + ‖pLaplacianFlux p w‖ := norm_add_le _ _
        _ ≤ c₃ ^ (-(p - 1)) * ‖w‖ ^ (p - 1) + ‖w‖ ^ (p - 1) :=
            add_le_add (hAp.norm_le hp ht hv) (norm_pLaplacianFlux hp w).le
        _ = (c₃ ^ (-(p - 1)) + 1) * ‖w‖ ^ (p - 1) := by ring
  have h1 := Papers.arxiv_2110_00729.integrableOn_flux_inner_testFun hp hReg_c hReg_g
    hu_nonneg hu_meas hu_w hφ
  have h2 := Papers.arxiv_2110_00729.integrableOn_flux_inner_testFun hp
    (pLaplacianFlux_isCaratheodoryFlux hp) (pLaplacianFlux_isCoerciveBoundedFlux hp)
    hu_nonneg hu_meas hu_w hφ
  refine (h1.sub h2).congr_fun (fun z _ ↦ ?_) (measurableSet_spaceTimeSlab d T)
  dsimp only [A_reg]; rw [Pi.sub_apply, inner_add_left, add_sub_cancel_right]

end PowerCoercivity

/-! ### 2. Separable Space-Time Test Functions and Nonlinear Multipliers -/

section SeparableTestFunctions

/-- Separable space-time function $(t, x) \mapsto \psi_t(t) \psi_x(x)$ on
$\mathbb{R} \times \mathbb{R}^d$. -/
def separableSpaceTime {d : ℕ} (ψ_t : ℝ → ℝ) (ψ_x : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ_t z.1 * ψ_x z.2

/-- Unapplied definitional equality for `separableSpaceTime`. -/
theorem separableSpaceTime_def {d : ℕ} (ψ_t : ℝ → ℝ) (ψ_x : EuclideanSpace ℝ (Fin d) → ℝ) :
    separableSpaceTime ψ_t ψ_x = fun z ↦ ψ_t z.1 * ψ_x z.2 := rfl

/-- Pointwise evaluation of `separableSpaceTime`. -/
@[simp, grind =]
theorem separableSpaceTime_apply {d : ℕ} (ψ_t : ℝ → ℝ) (ψ_x : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    separableSpaceTime ψ_t ψ_x z = ψ_t z.1 * ψ_x z.2 := rfl

/-- Representation of `paperTestPhi` as `separableSpaceTime` for $k \in \mathbb{N}$. -/
theorem paperTestPhi_eq_separableSpaceTime_nat {d : ℕ} {B T δ η : ℝ} (k : ℕ) :
    paperTestPhi (d := d) B T δ (k : ℝ) η =
      separableSpaceTime
        (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η))
        (fun x ↦ paperSpatialProfile B x ^ k) := by
  ext z; simp [paperTestPhi_apply, separableSpaceTime_apply, Real.rpow_natCast, mul_comm]

/-- Spatial gradient of `separableSpaceTime ψ_t ψ_x` at fixed time `z.1`. -/
theorem gradient_separableSpaceTime {d : ℕ} (ψ_t : ℝ → ℝ)
    (ψ_x : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ separableSpaceTime ψ_t ψ_x (z.1, y)) z.2 = ψ_t z.1 • ∇ ψ_x z.2 := by
  have hfun : (fun y ↦ separableSpaceTime ψ_t ψ_x (z.1, y)) = ψ_t z.1 • ψ_x := by
    ext y; simp [separableSpaceTime_apply, smul_eq_mul]
  rw [hfun, TauCeti.gradient_const_smul, RCLike.conj_to_real]

/-- Explicit expansion of `shiftedPowerGrad` on `separableSpaceTime ψ_t ψ_x`. -/
theorem shiftedPowerGrad_separableSpaceTime {d : ℕ} (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ε α : ℝ)
    (ψ_t : ℝ → ℝ) (ψ_x : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftedPowerGrad T u ε α (separableSpaceTime ψ_t ψ_x) z =
      (α * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2)) • slabWeakGrad T u z +
        ((u z + ε) ^ α * ψ_t z.1) • ∇ ψ_x z.2 := by
  rw [shiftedPowerGrad_def, separableSpaceTime_apply, gradient_separableSpaceTime, smul_smul]

/-- A smooth spatial profile supported in `closedBall 0 (2 * B)` ($B > 0$) vanishes together with
its gradient everywhere outside the open ball `openBall2B d B = ball 0 (2 * B)`. -/
theorem eq_zero_and_gradient_eq_zero_of_notMem_openBall2B {d : ℕ} {B : ℝ} (hB : 0 < B)
    {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ} (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ openBall2B d B) :
    ψ_x x = 0 ∧ ∇ ψ_x x = 0 := by
  have hx_ge : 2 * B ≤ ‖x‖ := not_lt.mp (hx ∘ mem_openBall2B_iff.mpr)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx_ge
  have h_gt : ∀ {y : EuclideanSpace ℝ (Fin d)}, 2 * B < ‖y‖ → ψ_x y = 0 ∧ ∇ ψ_x y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport ψ_x := fun h ↦
      not_le_of_gt hy (by simpa [Metric.mem_closedBall, dist_zero_right] using hψx_supp h)
    have hev : ψ_x =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
      refine image_eq_zero_of_notMem_tsupport fun h ↦ not_le_of_gt hw ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hψx_supp h
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by rw [gradient, hev.fderiv_eq]; simp⟩
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (1 + 1 / (n + 1 : ℝ)) • x
  have hseq_gt : ∀ n, 2 * B < ‖seq n‖ := fun n ↦ by
    have h1 : (1 : ℝ) < 1 + 1 / (n + 1 : ℝ) := by linarith [show 0 < 1 / (n + 1 : ℝ) by positivity]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc 2 * B ≤ 1 * ‖x‖ := by linarith
      _ < (1 + 1 / (n + 1 : ℝ)) * ‖x‖ := mul_lt_mul_of_pos_right h1 hx_pos
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [seq, one_div, add_zero, one_smul] using h1.smul_const x
  have hg_cont : Continuous (∇ ψ_x) := (hψx_cd.of_le (by simp)).continuous_gradient one_ne_zero
  refine ⟨tendsto_nhds_unique (hψx_cd.continuous.continuousAt.tendsto.comp hseq_lim) ?_,
    tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hseq_lim) ?_⟩
  · exact tendsto_const_nhds.congr fun n ↦ ((h_gt (hseq_gt n)).1).symm
  · exact tendsto_const_nhds.congr fun n ↦ ((h_gt (hseq_gt n)).2).symm

/-- Slab integral localization: any function on `spaceTimeSlab d T` that vanishes almost everywhere
when the spatial coordinate lies outside `openBall2B d B` has the same integral on
`localizedCylinder d T B`. -/
theorem setIntegral_spaceTimeSlab_eq_localizedCylinder_of_ae {d : ℕ} {T B : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), z.2 ∉ openBall2B d B → F z = 0) :
    ∫ z in spaceTimeSlab d T, F z = ∫ z in localizedCylinder d T B, F z := by
  rw [← integral_indicator (measurableSet_spaceTimeSlab d T),
    ← integral_indicator (measurableSet_localizedCylinder d T B)]
  have hF' := (ae_restrict_iff' (measurableSet_spaceTimeSlab d T)).mp hF
  refine integral_congr_ae ?_
  filter_upwards [hF'] with z hz
  by_cases hzc : z ∈ localizedCylinder d T B
  · simp [hzc, localizedCylinder_subset_spaceTimeSlab d T B hzc]
  · by_cases hzs : z ∈ spaceTimeSlab d T
    · simp [hzc, hzs, hz hzs (fun hx ↦ hzc ⟨mem_spaceTimeSlab_iff.mp hzs, hx⟩)]
    · simp [hzc, hzs]

/-- Pointwise slab integral localization from `spaceTimeSlab d T` to `localizedCylinder d T B`. -/
theorem setIntegral_spaceTimeSlab_eq_localizedCylinder {d : ℕ} {T B : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ z ∈ spaceTimeSlab d T, z.2 ∉ openBall2B d B → F z = 0) :
    ∫ z in spaceTimeSlab d T, F z = ∫ z in localizedCylinder d T B, F z :=
  setIntegral_spaceTimeSlab_eq_localizedCylinder_of_ae
    ((ae_restrict_iff' (measurableSet_spaceTimeSlab d T)).mpr (Filter.Eventually.of_forall hF))

private lemma continuousOn_and_zero_separable {d : ℕ} {T B : ℝ} (hB : 0 < B)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T)) (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x) (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    ContinuousOn (separableSpaceTime ψ_t ψ_x) (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) ∧
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t z.1 • ∇ ψ_x z.2)
        (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) ∧
      (∀ z : ℝ × EuclideanSpace ℝ (Fin d), 0 < z.1 →
        z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) →
        separableSpaceTime ψ_t ψ_x z = 0 ∧
          (ψ_t z.1 • ∇ ψ_x z.2 : EuclideanSpace ℝ (Fin d)) = 0) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hψt_K : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t z.1) K :=
    hψt_cont.comp continuous_fst.continuousOn fun _ hz ↦ hz.1
  refine ⟨hψt_K.mul (hψx_cd.continuous.comp continuous_snd).continuousOn,
    hψt_K.smul (((hψx_cd.of_le (by simp)).continuous_gradient one_ne_zero).comp
      continuous_snd).continuousOn, fun z hz0 hzK ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hzK
  rcases hzK with (h0 | hT') | hxB
  · linarith
  · simp [separableSpaceTime_apply, hψt_zero z.1 hT'.le]
  · have hx_not : z.2 ∉ openBall2B d B := fun hx ↦ hxB (Metric.ball_subset_closedBall hx)
    obtain ⟨h0x, hg0x⟩ := eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd
      hψx_supp hx_not
    simp [separableSpaceTime_apply, h0x, hg0x]

private lemma memLp_halfSpace_of_box {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {S : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioi 0 ×ˢ Set.univ) {r : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    (hf_S : MemLp f r (volume.restrict S))
    (hf_zero : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), 0 < z.1 → z ∉ S → f z = 0) :
    MemLp f r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  have hind : MemLp (S.indicator f) r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
    rwa [memLp_indicator_iff_restrict hS_meas.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hS_sub]
  refine hind.ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
  by_cases hzS : z ∈ S
  · exact Set.indicator_of_mem hzS f
  · rw [Set.indicator_of_notMem hzS, hf_zero z hz.1 hzS]

private lemma memLp_halfSpace_of_continuousOn_Icc_closedBall {d : ℕ} {T B : ℝ}
    {E : Type*} [NormedAddCommGroup E] {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    (hf_cont : ContinuousOn f (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)))
    (hf_zero : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) → f z = 0) (r : ℝ≥0∞) :
    MemLp f r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  have _ : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK_cpt.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hf_cont
  have hK_lp : MemLp f r (volume.restrict K) :=
    MemLp.of_bound (hf_cont.aestronglyMeasurable hK_cpt.measurableSet) M
      (ae_restrict_of_forall_mem hK_cpt.measurableSet hM)
  have hind_vol : MemLp (K.indicator f) r volume :=
    (memLp_indicator_iff_restrict hK_cpt.measurableSet.nullMeasurableSet).mpr hK_lp
  refine (hind_vol.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
  by_cases hzK : z ∈ K
  · exact Set.indicator_of_mem hzK f
  · rw [Set.indicator_of_notMem hzK, hf_zero z hz.1 hzK]

/-- A separable function `separableSpaceTime ψ_t ψ_x` with `ψ_t` continuous on `[0, T]` and
vanishing on `[T, ∞)`, and `ψ_x` smooth and supported in `closedBall 0 (2 * B)`, is an admissible
test function on `(0, T)`. -/
theorem isAdmissibleTestFun_separableSpaceTime {d : ℕ} {T B : ℝ} (hB : 0 < B)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T))
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B))
    (p : ℝ≥0∞) :
    IsAdmissibleTestFun d p T (separableSpaceTime ψ_t ψ_x) := by
  obtain ⟨hf_cont, hg_cont, hzero⟩ := continuousOn_and_zero_separable hB hψt_cont hψt_zero
    hψx_cd hψx_supp
  refine ⟨memLp_halfSpace_of_continuousOn_Icc_closedBall hf_cont
      (fun z hz0 hzK ↦ (hzero z hz0 hzK).1) 2,
    memLp_halfSpace_of_continuousOn_Icc_closedBall hf_cont
      (fun z hz0 hzK ↦ (hzero z hz0 hzK).1) p,
    ⟨fun z ↦ ψ_t z.1 • ∇ ψ_x z.2, ?_,
      memLp_halfSpace_of_continuousOn_Icc_closedBall hg_cont
        (fun z hz0 hzK ↦ (hzero z hz0 hzK).2) p⟩,
    ?_⟩
  · rw [hasHalfSpaceWeakGrad_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hslice : ContDiff ℝ 1 (fun y ↦ separableSpaceTime ψ_t ψ_x (t, y)) :=
      ((contDiff_const (c := ψ_t t)).mul hψx_cd).of_le (by simp)
    refine (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hslice.contDiffOn).congr_ae_deriv
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    exact congrArg (innerSL ℝ) (gradient_separableSpaceTime ψ_t ψ_x (t, y))
  · rw [hasCompactSlabSupport_iff_exists_radius]
    refine ⟨2 * B, by positivity, fun t _ x hx ↦ ?_⟩
    rw [separableSpaceTime_apply] at hx
    refine ⟨le_of_not_gt fun hgt ↦ hx (by simp [hψt_zero t hgt.le]),
      le_of_not_gt fun hgt ↦ hx ?_⟩
    have hx_not : x ∉ openBall2B d B := fun h ↦ not_lt_of_ge hgt.le (mem_openBall2B_iff.mp h)
    simp [(eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp hx_not).1]

/-- Spatial weak gradient of `separableSpaceTime ψ_t ψ_x` on `(0, ∞) × ℝ^d`. -/
theorem halfSpaceWeakGrad_separableSpaceTime_ae_eq {d : ℕ} {T B : ℝ} (hB : 0 < B)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T))
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    halfSpaceWeakGrad (separableSpaceTime ψ_t ψ_x) =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)]
      fun z ↦ ψ_t z.1 • ∇ ψ_x z.2 := by
  have hadm := isAdmissibleTestFun_separableSpaceTime hB hψt_cont hψt_zero hψx_cd hψx_supp 2
  obtain ⟨_, hg_cont, hzero⟩ := continuousOn_and_zero_separable hB hψt_cont hψt_zero
    hψx_cd hψx_supp
  have hgm := (memLp_halfSpace_of_continuousOn_Icc_closedBall hg_cont
    (fun z hz0 hzK ↦ (hzero z hz0 hzK).2) 2).aestronglyMeasurable
  refine hadm.hasHalfSpaceWeakGrad.ae_eq (Filter.Eventually.of_forall fun t ↦ ?_)
    hadm.halfSpaceWeakGrad_aestronglyMeasurable hgm
  have hslice : ContDiff ℝ 1 (fun y ↦ separableSpaceTime ψ_t ψ_x (t, y)) :=
    ((contDiff_const (c := ψ_t t)).mul hψx_cd).of_le (by simp)
  refine (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hslice.contDiffOn).congr_ae_deriv
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  exact congrArg (innerSL ℝ) (gradient_separableSpaceTime ψ_t ψ_x (t, y))

private lemma hasHalfSpaceWeakGrad_shiftedPowerTest_separable {d : ℕ} {p T B ε α : ℝ}
    (hp : 1 < p) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    HasHalfSpaceWeakGrad (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x))
      (shiftedPowerGrad T u ε α (separableSpaceTime ψ_t ψ_x)) := by
  let φ := separableSpaceTime ψ_t ψ_x
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (2 * B + 1), Metric.isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{y | 2 * B < ‖y‖}, isOpen_lt continuous_const continuous_norm⟩
  have hcover : Ω ⊔ V = ⊤ := by
    ext y
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true, Ω, V,
      Opens.coe_mk, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    by_cases hy : ‖y‖ < 2 * B + 1
    · exact Or.inl hy
    · exact Or.inr (by linarith)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * B + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B + 1)
  have hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := Metric.ball_subset_closedBall
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    lt_of_le_of_lt (measure_mono hΩK) hK.measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_fin.ne
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hp_ne : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hu_Lp := hu.1 K hK
  have hg_Lp := hu.slabWeakGrad_memLp hK
  have hslice_u : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (fun y ↦ u (t, y)) (ENNReal.ofReal p) (volume.restrict K) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hu_Lp
    exact hu_Lp.ae_memLp_prod_right
  have hslice_g : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (fun y ↦ slabWeakGrad T u (t, y)) (ENNReal.ofReal p) (volume.restrict K) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_Lp
    exact hg_Lp.ae_memLp_prod_right
  have hslice_nn : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ y ∂volume, 0 ≤ u (t, y) := by
    have h := hu_nonneg
    rw [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    simpa [Measure.restrict_univ] using Measure.ae_ae_of_ae_prod h
  have hIoo : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.HasWeakFDerivOn volume ⊤ (fun y ↦ shiftedPowerTest u ε α φ (t, y))
        (fun y ↦ innerSL ℝ (shiftedPowerGrad T u ε α φ (t, y))) := by
    filter_upwards [hu.hasSlabWeakGrad, hslice_u, hslice_g, hslice_nn] with t hwt hut hgt hnt
    have htop : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) = ⨆ b : Bool, cond b Ω V := by
      rw [iSup_bool_eq]; exact hcover.symm
    rw [htop, TauCeti.hasWeakFDerivOn_iSup_iff]
    intro b
    cases b
    · have h0' : (fun _ : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by ext; simp
      have h0 : TauCeti.HasWeakFDerivOn volume V (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
          (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) := by
        rw [h0']; exact TauCeti.hasWeakFDerivOn_zero
      refine (h0.congr_ae (ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy ↦ ?_)
        ).congr_ae_deriv (ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy ↦ ?_)
      · have hy_not : y ∉ openBall2B d B := fun h ↦ not_lt_of_ge hy.le (mem_openBall2B_iff.mp h)
        obtain ⟨h0x, _⟩ := eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp
          hy_not
        simp [shiftedPowerTest_def, φ, separableSpaceTime_apply, h0x]
      · have hy_not : y ∉ openBall2B d B := fun h ↦ not_lt_of_ge hy.le (mem_openBall2B_iff.mp h)
        obtain ⟨h0x, hg0x⟩ := eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd
          hψx_supp hy_not
        simp [shiftedPowerGrad_separableSpaceTime, φ, h0x, hg0x]
    · have hwtΩ : TauCeti.HasWeakFDerivOn volume Ω (fun y ↦ u (t, y))
          (fun y ↦ innerSL ℝ (slabWeakGrad T u (t, y))) := hwt.mono le_top
      have hutΩ : MemLp (fun y ↦ u (t, y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
        hut.mono_measure (Measure.restrict_mono hΩK le_rfl)
      have hgtΩ : MemLp (fun y ↦ innerSL ℝ (slabWeakGrad T u (t, y))) (ENNReal.ofReal p)
          (volume.restrict Ω) :=
        (hgt.mono_measure (Measure.restrict_mono hΩK le_rfl)).of_le
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
            (hgt.mono_measure (Measure.restrict_mono hΩK le_rfl)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      obtain ⟨uΩ, huΩ_val, huΩ_grad⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hutΩ hgtΩ hwtΩ
      have huΩ_grad' : ⇑(TauCeti.W1p.gradient uΩ) =ᵐ[volume.restrict Ω]
          fun y ↦ slabWeakGrad T u (t, y) := by
        filter_upwards [huΩ_grad] with y hy
        rw [hy, InnerProductSpace.toDual_symm_innerSL]
      let uεΩ := uΩ + TauCeti.W1p.const ε
      have huε_val : ⇑(TauCeti.W1p.value uεΩ) =ᵐ[volume.restrict Ω] fun y ↦ u (t, y) + ε := by
        filter_upwards [TauCeti.W1p.value_add_const_ae uΩ ε, huΩ_val] with y h1 h2
        rw [h1, h2]
      have huε_grad : ⇑(TauCeti.W1p.gradient uεΩ) =ᵐ[volume.restrict Ω]
          fun y ↦ slabWeakGrad T u (t, y) := by
        simpa [uεΩ, TauCeti.W1p.gradient_add_const] using huΩ_grad'
      have huε_lb : ∀ᵐ y ∂volume.restrict Ω, ε ≤ TauCeti.W1p.value uεΩ y := by
        filter_upwards [huε_val, ae_mono Measure.restrict_le_self hnt] with y h1 h2
        rw [h1]; linarith
      obtain ⟨wΩ, hwΩ_val, hwΩ_grad⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_rpow hp_ne hε (hα.le.trans zero_le_one) huε_lb
      have hw_weak : TauCeti.HasWeakFDerivOn volume Ω (fun y ↦ (u (t, y) + ε) ^ α)
          (fun y ↦ innerSL ℝ ((α * (u (t, y) + ε) ^ (α - 1)) • slabWeakGrad T u (t, y))) := by
        refine ((TauCeti.W1p.hasWeakFDerivOn wΩ).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [hwΩ_val, huε_val] with y h1 h2; rw [h1, h2]
        · filter_upwards [hwΩ_grad, huε_val, huε_grad] with y h1 h2 h3; rw [h1, h2, h3]
      have hφ_slice : ContDiffOn ℝ ∞ (fun y ↦ φ (t, y)) Ω :=
        ((contDiff_const (c := ψ_t t)).mul hψx_cd).contDiffOn
      have hprod := hw_weak.contDiffOn_smul_gradient hφ_slice
      refine (hprod.congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_ae_deriv
        (Filter.Eventually.of_forall fun y ↦ ?_)
      · simp [shiftedPowerTest_def, smul_eq_mul, mul_comm]
      · exact congrArg (innerSL ℝ) (by
          rw [shiftedPowerGrad_def, smul_smul,
            show φ (t, y) * (α * (u (t, y) + ε) ^ (α - 1)) =
              α * (u (t, y) + ε) ^ (α - 1) * φ (t, y) by ring])
  have hIciT : ∀ t, T ≤ t →
      TauCeti.HasWeakFDerivOn volume ⊤ (fun y ↦ shiftedPowerTest u ε α φ (t, y))
        (fun y ↦ innerSL ℝ (shiftedPowerGrad T u ε α φ (t, y))) := by
    intro t ht
    have h0' : (fun _ : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by ext; simp
    have h0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) := by
      rw [h0']; exact TauCeti.hasWeakFDerivOn_zero
    refine (h0.congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).congr_ae_deriv
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · simp [shiftedPowerTest_def, φ, separableSpaceTime_apply, hψt_zero t ht]
    · simp [shiftedPowerGrad_separableSpaceTime, φ, hψt_zero t ht]
  rw [hasHalfSpaceWeakGrad_iff, ae_restrict_iff' measurableSet_Ioi]
  rw [ae_restrict_iff' measurableSet_Ioo] at hIoo
  filter_upwards [hIoo] with t ht ht0
  rcases lt_or_ge t T with htT | htT
  · exact ht ⟨ht0, htT⟩
  · exact hIciT t htT

private lemma shiftedPowerTest_separable_and_grad_memLp {d : ℕ} {p T B ε α : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T))
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    MemLp (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)) 2
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
      MemLp (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
      MemLp (shiftedPowerGrad T u ε α (separableSpaceTime ψ_t ψ_x)) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  let φ := separableSpaceTime ψ_t ψ_x
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B)
  let K_cpt : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_box_meas : MeasurableSet K_box := measurableSet_Ioo.prod measurableSet_closedBall
  have hK_box_sub_cpt : K_box ⊆ K_cpt := Set.prod_mono Ioo_subset_Icc_self Set.Subset.rfl
  have hK_box_hs : K_box ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
  have hK_box_fin : volume K_box < ⊤ := by
    change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) K_box < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (isCompact_closedBall 0 (2 * B)).measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict K_box) := isFiniteMeasure_restrict.2 hK_box_fin.ne
  have hK_box_sub : K_box ⊆ spaceTimeSlab d T := Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hK_cpt_isCpt : IsCompact K_cpt := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  have hK_ne : K_cpt.Nonempty :=
    ⟨(0, 0), left_mem_Icc.2 hT.le, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨hφ_cont, hgφ_cont, _⟩ := continuousOn_and_zero_separable hB hψt_cont hψt_zero
    hψx_cd hψx_supp
  obtain ⟨Mφ, hMφ⟩ := hK_cpt_isCpt.exists_bound_of_continuousOn hφ_cont
  obtain ⟨Mg, hMg⟩ := hK_cpt_isCpt.exists_bound_of_continuousOn hgφ_cont
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ _ hK_ne.some_mem)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg _ hK_ne.some_mem)
  have hu_box_Lp := hu.1 (Metric.closedBall 0 (2 * B)) (isCompact_closedBall 0 (2 * B))
  have hg_box_Lp := hu.slabWeakGrad_memLp (isCompact_closedBall 0 (2 * B))
  have hu_box_nn : ∀ᵐ z ∂volume.restrict K_box, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hK_box_sub le_rfl) hu_nonneg
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict K_box) :=
    (hφ_cont.mono hK_box_sub_cpt).aestronglyMeasurable hK_box_meas
  have hgφ_meas : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t z.1 • ∇ ψ_x z.2) (volume.restrict K_box) :=
    (hgφ_cont.mono hK_box_sub_cpt).aestronglyMeasurable hK_box_meas
  have htest_zero : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ K_box → shiftedPowerTest u ε α φ z = 0 := by
    intro z hz0 hznot
    simp only [K_box, Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hznot
    rcases hznot with (h0 | hT') | hxB
    · linarith
    · simp [shiftedPowerTest_def, φ, separableSpaceTime_apply, hψt_zero z.1 hT']
    · have hx_not : z.2 ∉ openBall2B d B := fun hx ↦ hxB (Metric.ball_subset_closedBall hx)
      simp [shiftedPowerTest_def, φ, separableSpaceTime_apply,
        (eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp hx_not).1]
  have hgrad_zero : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ K_box → shiftedPowerGrad T u ε α φ z = 0 := by
    intro z hz0 hznot
    simp only [K_box, Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hznot
    rcases hznot with (h0 | hT') | hxB
    · linarith
    · simp [shiftedPowerGrad_separableSpaceTime, φ, hψt_zero z.1 hT']
    · have hx_not : z.2 ∉ openBall2B d B := fun hx ↦ hxB (Metric.ball_subset_closedBall hx)
      obtain ⟨h0x, hg0x⟩ := eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd
        hψx_supp hx_not
      simp [shiftedPowerGrad_separableSpaceTime, φ, h0x, hg0x]
  have htest_box_meas : AEStronglyMeasurable (shiftedPowerTest u ε α φ) (volume.restrict K_box) :=
    (((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
      α).aestronglyMeasurable).mul hφ_meas
  have htest_box_bd : ∀ᵐ z ∂volume.restrict K_box, ‖shiftedPowerTest u ε α φ z‖ ≤ ε ^ α * Mφ := by
    filter_upwards [ae_restrict_mem hK_box_meas, hu_box_nn] with z hz huz
    rw [shiftedPowerTest_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) hα.le)
      (by simpa only [Real.norm_eq_abs] using hMφ z (hK_box_sub_cpt hz)) (abs_nonneg _)
      (Real.rpow_nonneg hε.le _)
  have hgrad_box_meas :
      AEStronglyMeasurable (shiftedPowerGrad T u ε α φ) (volume.restrict K_box) := by
    have h1 : AEStronglyMeasurable (fun z ↦ α * (u z + ε) ^ (α - 1) * φ z)
        (volume.restrict K_box) :=
      (aestronglyMeasurable_const.mul
        (((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
          (α - 1)).aestronglyMeasurable)).mul hφ_meas
    have h2 : AEStronglyMeasurable (fun z ↦ (u z + ε) ^ α) (volume.restrict K_box) :=
      ((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
        α).aestronglyMeasurable
    have heq : shiftedPowerGrad T u ε α φ =
        fun z ↦ (α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z +
          (u z + ε) ^ α • (ψ_t z.1 • ∇ ψ_x z.2) := by
      ext z; rw [shiftedPowerGrad_def, gradient_separableSpaceTime]
    rw [heq]; exact (h1.smul hg_box_Lp.aestronglyMeasurable).add (h2.smul hgφ_meas)
  have hgrad_box_Lp : MemLp (shiftedPowerGrad T u ε α φ) (ENNReal.ofReal p)
      (volume.restrict K_box) := by
    have hterm1 : MemLp (fun z ↦ (|α| * ε ^ (α - 1) * Mφ) • slabWeakGrad T u z)
        (ENNReal.ofReal p) (volume.restrict K_box) :=
      hg_box_Lp.const_smul (|α| * ε ^ (α - 1) * Mφ)
    have hterm2 : MemLp (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ ε ^ α * Mg)
        (ENNReal.ofReal p) (volume.restrict K_box) := memLp_const (ε ^ α * Mg)
    refine (hterm1.norm.add hterm2).of_le hgrad_box_meas ?_
    filter_upwards [ae_restrict_mem hK_box_meas, hu_box_nn] with z hz huz
    have hz_cpt : z ∈ K_cpt := hK_box_sub_cpt hz
    have h1 : ‖(α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z‖ ≤
        (|α| * ε ^ (α - 1) * Mφ) * ‖slabWeakGrad T u z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)) (abs_nonneg _))
        (by simpa only [Real.norm_eq_abs] using hMφ z hz_cpt) (abs_nonneg _) (by positivity)
    have h2 : ‖(u z + ε) ^ α • ∇ (fun y ↦ φ (z.1, y)) z.2‖ ≤ ε ^ α * Mg := by
      rw [gradient_separableSpaceTime, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) hα.le) (hMg z hz_cpt)
        (norm_nonneg _) (Real.rpow_nonneg hε.le _)
    have hnn_sum : 0 ≤ ‖(|α| * ε ^ (α - 1) * Mφ) • slabWeakGrad T u z‖ + ε ^ α * Mg := by
      positivity
    rw [Pi.add_apply, Real.norm_of_nonneg hnn_sum, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ |α| * ε ^ (α - 1) * Mφ)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨memLp_halfSpace_of_box hK_box_meas hK_box_hs
      (MemLp.of_bound htest_box_meas (ε ^ α * Mφ) htest_box_bd) htest_zero,
    memLp_halfSpace_of_box hK_box_meas hK_box_hs
      (MemLp.of_bound htest_box_meas (ε ^ α * Mφ) htest_box_bd) htest_zero,
    memLp_halfSpace_of_box hK_box_meas hK_box_hs hgrad_box_Lp hgrad_zero⟩

/-- Shifted power multiplier `(u + ε)^α * separableSpaceTime ψ_t ψ_x` is an admissible test
function on `(0, T)`. -/
theorem isAdmissibleTestFun_shiftedPowerTest_separable {d : ℕ} {p T B ε α : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T))
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    IsAdmissibleTestFun d (ENNReal.ofReal p) T
      (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)) := by
  obtain ⟨hm2, hmp, hgm⟩ := shiftedPowerTest_separable_and_grad_memLp hT hB hε hα hu hu_nonneg
    hψt_cont hψt_zero hψx_cd hψx_supp
  refine ⟨hm2, hmp, ⟨shiftedPowerGrad T u ε α (separableSpaceTime ψ_t ψ_x),
    hasHalfSpaceWeakGrad_shiftedPowerTest_separable hp hB hε hα hu hu_nonneg hψt_zero hψx_cd
      hψx_supp, hgm⟩, ?_⟩
  rw [hasCompactSlabSupport_iff_exists_radius]
  refine ⟨2 * B, by positivity, fun t _ x hx ↦ ?_⟩
  rw [shiftedPowerTest_def, separableSpaceTime_apply] at hx
  refine ⟨le_of_not_gt fun hgt ↦ hx (by simp [hψt_zero t hgt.le]),
    le_of_not_gt fun hgt ↦ hx ?_⟩
  have hx_not : x ∉ openBall2B d B := fun h ↦ not_lt_of_ge hgt.le (mem_openBall2B_iff.mp h)
  simp [(eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp hx_not).1]

/-- Almost everywhere on `localizedCylinder d T B`, the spatial weak gradient of
`shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)` equals `shiftedPowerGrad`. -/
theorem halfSpaceWeakGrad_shiftedPowerTest_separable_ae_eq {d : ℕ} {p T B ε α : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cont : ContinuousOn ψ_t (Set.Icc 0 T))
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    ∀ᵐ z ∂volume.restrict (localizedCylinder d T B),
      halfSpaceWeakGrad (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)) z =
        shiftedPowerGrad T u ε α (separableSpaceTime ψ_t ψ_x) z := by
  have hadm := isAdmissibleTestFun_shiftedPowerTest_separable hp hT hB hε hα hu hu_nonneg
    hψt_cont hψt_zero hψx_cd hψx_supp
  have hgrad := hasHalfSpaceWeakGrad_shiftedPowerTest_separable hp hB hε hα hu hu_nonneg
    hψt_zero hψx_cd hψx_supp
  obtain ⟨_, _, hgm⟩ := shiftedPowerTest_separable_and_grad_memLp hT hB hε hα hu hu_nonneg
    hψt_cont hψt_zero hψx_cd hψx_supp
  have hae := hadm.hasHalfSpaceWeakGrad.ae_eq hgrad
    hadm.halfSpaceWeakGrad_aestronglyMeasurable hgm.aestronglyMeasurable
  have hsub : localizedCylinder d T B ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hae

end SeparableTestFunctions

/-! ### 3. Absolutely Continuous Slice Representative Matching Initial Trace -/

section ACSliceTrace

private lemma volume_openBall2B_lt_top (d : ℕ) (B : ℝ) :
    volume (openBall2B d B) < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)).measure_lt_top

private lemma volume_localizedCylinder_lt_top (d : ℕ) (T B : ℝ) :
    volume (localizedCylinder d T B) < ⊤ := by
  change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (localizedCylinder d T B) < ⊤
  rw [localizedCylinder_def, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (volume_openBall2B_lt_top d B)

private lemma integrableOn_u_and_ut_localizedCylinder {d : ℕ} {T B : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu_w12 : MemW12TimeL2Loc d T u) :
    IntegrableOn u (localizedCylinder d T B) volume ∧
      IntegrableOn (slabWeakTimeDeriv T u) (localizedCylinder d T B) volume := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have _ : IsFiniteMeasure (volume.restrict (localizedCylinder d T B)) :=
    isFiniteMeasure_restrict.2 (volume_localizedCylinder_lt_top d T B).ne
  have hsub : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ K :=
    Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall
  have hu_lp : MemLp u 2 (volume.restrict (localizedCylinder d T B)) :=
    (hu_w12.1 K hK).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hut_lp : MemLp (slabWeakTimeDeriv T u) 2 (volume.restrict (localizedCylinder d T B)) :=
    (hu_w12.slabWeakTimeDeriv_memLp hK).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact ⟨hu_lp.integrable one_le_two, hut_lp.integrable one_le_two⟩

private lemma exists_ac_slice_core {d : ℕ} {T B : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContTimeL2Loc d T u)
    (hu_w12 : MemW12TimeL2Loc d T u)
    (hu0 : (fun x ↦ u (0, x)) =ᵐ[volume] u₀) :
    ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∃ v : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 T) ∧
        AbsolutelyContinuousOnInterval v 0 T ∧
        (fun t ↦ u (t, x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] v ∧
        IntegrableOn (fun t ↦ slabWeakTimeDeriv T u (t, x)) (Set.Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          HasDerivAt v (slabWeakTimeDeriv T u (t, x)) t) ∧
        v 0 = u₀ x := by
  let ut := slabWeakTimeDeriv T u
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have hBK : openBall2B d B ⊆ K := Metric.ball_subset_closedBall
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hsub_cyl : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ K := Set.prod_mono Set.Subset.rfl hBK
  have hu_cyl_Lp : MemLp u 2 (volume.restrict (localizedCylinder d T B)) :=
    (hu_w12.1 K hK).mono_measure (Measure.restrict_mono hsub_cyl le_rfl)
  have hut_cyl_Lp : MemLp ut 2 (volume.restrict (localizedCylinder d T B)) :=
    (hu_w12.slabWeakTimeDeriv_memLp hK).mono_measure (Measure.restrict_mono hsub_cyl le_rfl)
  let um := hu_cyl_Lp.aestronglyMeasurable.mk u
  let utm := hut_cyl_Lp.aestronglyMeasurable.mk ut
  have hum_meas : Measurable um := hu_cyl_Lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hutm_meas : Measurable utm :=
    hut_cyl_Lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let F_prim : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ :=
    fun p ↦ if p.2 < p.1.1 then utm (p.2, p.1.2) else 0
  have hFp_meas : Measurable F_prim :=
    Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
      (hutm_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      measurable_const
  let prim : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ s in Set.Ioo 0 T, F_prim (z, s)
  have hprim_meas : Measurable prim :=
    hFp_meas.stronglyMeasurable.integral_prod_right'.measurable
  let c_m : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ T⁻¹ * ∫ t in Set.Ioo 0 T, (um (t, x) - prim (t, x))
  have hcm_meas : Measurable c_m := by
    have hdiff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        um (p.2, p.1) - prim (p.2, p.1)) :=
      (hum_meas.comp (measurable_snd.prodMk measurable_fst)).sub
        (hprim_meas.comp (measurable_snd.prodMk measurable_fst))
    exact (hdiff.stronglyMeasurable.integral_prod_right'.measurable).const_mul T⁻¹
  let Vm : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c_m z.2 + prim z
  have hVm_meas : Measurable Vm := (hcm_meas.comp measurable_snd).add hprim_meas
  have hum_slice : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), u (t, x) = um (t, x) := by
    have h : u =ᵐ[volume.restrict (localizedCylinder d T B)] um :=
      hu_cyl_Lp.aestronglyMeasurable.ae_eq_mk
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T))).quasiMeasurePreserving.ae h)
  have hutm_slice : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ut (t, x) = utm (t, x) := by
    have h : ut =ᵐ[volume.restrict (localizedCylinder d T B)] utm :=
      hut_cyl_Lp.aestronglyMeasurable.ae_eq_mk
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T))).quasiMeasurePreserving.ae h)
  have hprim_eq : ∀ {x : EuclideanSpace ℝ (Fin d)},
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ut (s, x) = utm (s, x)) →
      ∀ t ∈ Set.Icc 0 T, prim (t, x) = ∫ s in (0 : ℝ)..t, ut (s, x) := by
    intro x hutx_eq t ht
    have h1 : prim (t, x) = ∫ s in Set.Ioo 0 t, utm (s, x) := by
      dsimp only [prim, F_prim]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs0 : 0 < s
      · by_cases hst : s < t
        · have hsT : s < T := hst.trans_le ht.2
          simp [Set.indicator, hs0, hst, hsT]
        · simp [Set.indicator, hs0, hst]
      · simp [Set.indicator, hs0]
    have hsub_eq : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), utm (s, x) = ut (s, x) :=
      ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl)
        (hutx_eq.mono fun _ hs ↦ hs.symm)
    rw [h1, integral_congr_ae hsub_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1]
  have hVm_slice : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      (∀ t ∈ Set.Icc 0 T, Vm (t, x) = c_m x + ∫ s in (0 : ℝ)..t, ut (s, x)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), um (t, x) = Vm (t, x)) := by
    filter_upwards [ae_hasWeakLineDerivOn_slice_of_memW12TimeL2Loc hT hu_w12,
      hum_slice, hutm_slice] with x ⟨_, hutx, hwx⟩ hux_eq hutx_eq
    have hutx_int : IntegrableOn (fun t ↦ ut (t, x)) (Set.Ioo 0 T) volume :=
      hutx.integrable one_le_two
    have hp_x : ∀ t ∈ Set.Icc 0 T, Vm (t, x) = c_m x + ∫ s in (0 : ℝ)..t, ut (s, x) :=
      fun t ht ↦ by dsimp [Vm]; rw [hprim_eq hutx_eq t ht]
    obtain ⟨c, hc⟩ := hwx.exists_ae_eq_add_intervalIntegral_left hutx_int
    have hdiff_c : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), um (t, x) - prim (t, x) = c := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_eq, hc] with t ht h1 h2
      rw [← h1, hprim_eq hutx_eq t (Ioo_subset_Icc_self ht), h2, add_sub_cancel_right]
    have hcm_eq : c_m x = c := by
      dsimp [c_m]
      rw [integral_congr_ae hdiff_c, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul, inv_mul_cancel_left₀ hT.ne']
    refine ⟨hp_x, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_eq, hc] with t ht h1 h2
    rw [← h1, h2, hp_x t (Ioo_subset_Icc_self ht), hcm_eq]
  have hu_ae_Vm : u =ᵐ[volume.restrict (localizedCylinder d T B)] Vm := by
    have hum_Vm_swap : ∀ᵐ p ∂(volume.restrict (openBall2B d B)).prod
        (volume.restrict (Set.Ioo 0 T)), um (p.2, p.1) = Vm (p.2, p.1) := by
      have hm_set : MeasurableSet
          {p : EuclideanSpace ℝ (Fin d) × ℝ | um (p.2, p.1) = Vm (p.2, p.1)} :=
        measurableSet_eq_fun (hum_meas.comp (measurable_snd.prodMk measurable_fst))
          (hVm_meas.comp (measurable_snd.prodMk measurable_fst))
      exact (Measure.ae_prod_iff_ae_ae hm_set).mpr (hVm_slice.mono fun _ hx ↦ hx.2)
    have hum_Vm : um =ᵐ[volume.restrict (localizedCylinder d T B)] Vm := by
      rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (Measure.measurePreserving_swap (μ := volume.restrict (Set.Ioo 0 T))
        (ν := volume.restrict (openBall2B d B))).quasiMeasurePreserving.ae hum_Vm_swap
    exact hu_cyl_Lp.aestronglyMeasurable.ae_eq_mk.trans hum_Vm
  have ht_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (openBall2B d B), u (t, x) = Vm (t, x) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hu_ae_Vm
    exact Measure.ae_ae_of_ae_prod hu_ae_Vm
  obtain ⟨U, hUc, hUeq⟩ := hu_cont.2 K hK
  have hex_ts : ∀ m : ℕ, ∃ t : ℝ, t ∈ Set.Ioo 0 (min T (1 / (m + 1 : ℝ))) ∧
      ∀ᵐ x ∂volume.restrict (openBall2B d B), u (t, x) = Vm (t, x) := by
    intro m
    have hpos : 0 < min T (1 / (m + 1 : ℝ)) := lt_min hT (by positivity)
    have _ : (ae (volume.restrict (Set.Ioo 0 (min T (1 / (m + 1 : ℝ)))))).NeBot :=
      ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; positivity)
    have hsub : Set.Ioo 0 (min T (1 / (m + 1 : ℝ))) ⊆ Set.Ioo 0 T :=
      Set.Ioo_subset_Ioo_right (min_le_left _ _)
    exact ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and
      (ae_mono (Measure.restrict_mono hsub le_rfl) ht_slice)).exists
  choose ts hts_mem hts_eq using hex_ts
  have hts_Icc : ∀ m, ts m ∈ Set.Icc 0 T :=
    fun m ↦ ⟨(hts_mem m).1.le, (hts_mem m).2.le.trans (min_le_left _ _)⟩
  have hts_tend0 : Tendsto ts atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hts_mem m).1.le)
      (fun m ↦ (hts_mem m).2.le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hU_tend : Tendsto (fun m ↦ U ⟨ts m, hts_Icc m⟩) atTop (𝓝 (U ⟨0, le_rfl, hT.le⟩)) :=
    hUc.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hts_tend0)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hU_tend).exists_seq_tendsto_ae
  have hns_ae_ball : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      Tendsto (fun k ↦ U ⟨ts (ns k), hts_Icc (ns k)⟩ x) atTop (𝓝 (U ⟨0, le_rfl, hT.le⟩ x)) :=
    ae_mono (Measure.restrict_mono hBK le_rfl) hns_ae
  have hU_ts_ball : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ k, U ⟨ts (ns k), hts_Icc (ns k)⟩ x = u (ts (ns k), x) :=
    ae_all_iff.mpr fun k ↦
      ae_mono (Measure.restrict_mono hBK le_rfl) (hUeq ⟨ts (ns k), hts_Icc (ns k)⟩)
  have hu_Vm_ball : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ k, u (ts (ns k), x) = Vm (ts (ns k), x) :=
    ae_all_iff.mpr fun k ↦ hts_eq (ns k)
  have hU0_ball : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      U ⟨0, le_rfl, hT.le⟩ x = u₀ x := by
    filter_upwards [ae_mono (Measure.restrict_mono hBK le_rfl) (hUeq ⟨0, le_rfl, hT.le⟩),
      ae_mono Measure.restrict_le_self hu0] with x h1 h2
    exact h1.trans h2
  filter_upwards [ae_hasWeakLineDerivOn_slice_of_memW12TimeL2Loc hT hu_w12, hum_slice,
    hVm_slice, hns_ae_ball, hU_ts_ball, hu_Vm_ball, hU0_ball] with
    x ⟨_, hutx, hwx⟩ hux_eq ⟨hp_x, hVm_eq⟩ hx_lim hx_Uts hx_uVm hx_U0
  have hutx_int : IntegrableOn (fun t ↦ ut (t, x)) (Set.Ioo 0 T) volume :=
    hutx.integrable one_le_two
  have hutx_ii : IntervalIntegrable (fun s ↦ ut (s, x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hutx_int
  let v : ℝ → ℝ := fun t ↦ c_m x + ∫ s in (0 : ℝ)..t, ut (s, x)
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    (LipschitzWith.const (c_m x)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hutx_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using hv_ac.continuousOn
  have hv_ae : (fun t ↦ u (t, x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_eq, hVm_eq] with t ht h1 h2
    rw [h1, h2, hp_x t (Ioo_subset_Icc_self ht)]
  have hv_der : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), HasDerivAt v (ut (t, x)) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hwx.ae_hasDerivAt (hv_cont.mono Ioo_subset_Icc_self) hv_ae hT.le] with t ht hmem
    exact ht (uIoc_of_le hT.le ▸ ⟨hmem.1, hmem.2.le⟩)
  have hv_lim : Tendsto (fun k ↦ v (ts (ns k))) atTop (𝓝 (v 0)) := by
    have hsub_tend : Tendsto (fun k ↦ ts (ns k)) atTop (𝓝[Set.Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hts_tend0.comp hns_mono.tendsto_atTop)
        (Filter.Eventually.of_forall fun k ↦ hts_Icc (ns k))
    exact (hv_cont 0 (left_mem_Icc.mpr hT.le)).tendsto.comp hsub_tend
  have hv_lim' : Tendsto (fun k ↦ v (ts (ns k))) atTop (𝓝 (u₀ x)) := by
    rw [← hx_U0]
    refine hx_lim.congr fun k ↦ ?_
    rw [hx_Uts k, hx_uVm k, hp_x (ts (ns k)) (hts_Icc (ns k))]
  exact ⟨v, hv_cont, hv_ac, hv_ae, hutx_int, hv_der, tendsto_nhds_unique hv_lim hv_lim'⟩

/-- For $u \in C([0, T], L^2_{\mathrm{loc}}(\mathbb{R}^d)) \cap
W^{1,2}((0, T), L^2_{\mathrm{loc}}(\mathbb{R}^d))$ nonnegative a.e. on $Q_T$ with initial trace
$u(0, \cdot) = u_0$ a.e., almost every spatial slice $x \in \Omega(B)$ admits an absolutely
continuous nonnegative representative $v$ on $[0, T]$ with $v(0) = u_0(x) \ge 0$ and a.e.
derivative $\partial_t u(\cdot, x)$. -/
theorem exists_ac_slice_of_contTimeL2Loc_memW12 {d : ℕ} {T B : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContTimeL2Loc d T u)
    (hu_w12 : MemW12TimeL2Loc d T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu0 : (fun x ↦ u (0, x)) =ᵐ[volume] u₀) :
    ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∃ v : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 T) ∧
        AbsolutelyContinuousOnInterval v 0 T ∧
        (fun t ↦ u (t, x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] v ∧
        IntegrableOn (fun t ↦ slabWeakTimeDeriv T u (t, x)) (Set.Ioo 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          HasDerivAt v (slabWeakTimeDeriv T u (t, x)) t) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ v t) ∧
        v 0 = u₀ x ∧ 0 ≤ u₀ x := by
  have hnn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hnn_slice : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), 0 ≤ u (t, x) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hnn_cyl
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T))).quasiMeasurePreserving.ae hnn_cyl)
  filter_upwards [exists_ac_slice_core hT hu_cont hu_w12 hu0, hnn_slice] with
    x ⟨v, hv_cont, hv_ac, hv_ae, hut_int, hv_der, hv0⟩ hnx
  have hv_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ v t := by
    have hmin_ae : (fun t ↦ min (v t) 0) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hv_ae, hnx] with t htu htu0
      exact min_eq_right (htu ▸ htu0)
    have hmin_cont : ContinuousOn (fun t ↦ min (v t) 0) (Set.Icc 0 T) :=
      hv_cont.inf continuousOn_const
    have heq : Set.EqOn (fun t ↦ min (v t) 0) (fun _ ↦ (0 : ℝ)) (Set.Icc 0 T) :=
      (Measure.eqOn_open_of_ae_eq hmin_ae isOpen_Ioo (hmin_cont.mono Ioo_subset_Icc_self)
        continuousOn_const).of_subset_closure hmin_cont continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo hT.ne).ge
    exact fun t ht ↦ min_eq_right_iff.mp (heq ht)
  have hu0_nn : 0 ≤ u₀ x := hv0 ▸ hv_nn 0 (left_mem_Icc.mpr hT.le)
  exact ⟨v, hv_cont, hv_ac, hv_ae, hut_int, hv_der, hv_nn, hv0, hu0_nn⟩

end ACSliceTrace

/-! ### 4. Linear and Shifted-Power Temporal Integration by Parts -/

section TemporalIBP

private lemma integrableOn_mul_bounded_on_localizedCylinder {d : ℕ} {T B : ℝ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (localizedCylinder d T B) volume)
    (hg_cont : Continuous g) :
    IntegrableOn (fun z ↦ f z * g z) (localizedCylinder d T B) volume := by
  let K_cpt : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_cpt : IsCompact K_cpt := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
  have hsub : localizedCylinder d T B ⊆ K_cpt :=
    Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hprod : Integrable (fun z ↦ g z * f z) (volume.restrict (localizedCylinder d T B)) :=
    hf.bdd_mul hg_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_localizedCylinder d T B)
        fun z hz ↦ hM z (hsub hz))
  simpa only [IntegrableOn, mul_comm] using hprod

private lemma integrableOn_mul_bounded_on_openBall2B {d : ℕ} {B : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (openBall2B d B) volume)
    (hg_cont : Continuous g) :
    IntegrableOn (fun x ↦ f x * g x) (openBall2B d B) volume := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  have hprod : Integrable (fun x ↦ g x * f x) (volume.restrict (openBall2B d B)) :=
    hf.bdd_mul hg_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_openBall2B d B)
        fun x hx ↦ hM x (Metric.ball_subset_closedBall hx))
  simpa only [IntegrableOn, mul_comm] using hprod

private lemma fubini_localizedCylinder {d : ℕ} {T B : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IntegrableOn F (localizedCylinder d T B) volume) :
    Integrable (fun x ↦ ∫ t in Set.Ioo 0 T, F (t, x)) (volume.restrict (openBall2B d B)) ∧
      (∫ z in localizedCylinder d T B, F z) =
        ∫ x in openBall2B d B, ∫ t in Set.Ioo 0 T, F (t, x) := by
  have hi : Integrable F
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (openBall2B d B))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← localizedCylinder_def]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hi]

private lemma integrableOn_u0_openBall2B {d : ℕ} {T B : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContTimeL2Loc d T u)
    (hu0 : (fun x ↦ u (0, x)) =ᵐ[volume] u₀) :
    IntegrableOn u₀ (openBall2B d B) volume := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have hBK : openBall2B d B ⊆ K := Metric.ball_subset_closedBall
  have _ : IsFiniteMeasure (volume.restrict (openBall2B d B)) :=
    isFiniteMeasure_restrict.2 (volume_openBall2B_lt_top d B).ne
  obtain ⟨U, _, hUeq⟩ := hu_cont.2 K hK
  have hU0_ae : (U ⟨0, le_rfl, hT.le⟩ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K] u₀ := by
    filter_upwards [hUeq ⟨0, le_rfl, hT.le⟩, ae_mono Measure.restrict_le_self hu0] with x h1 h2
    exact h1.trans h2
  have hU0_lp : MemLp u₀ 2 (volume.restrict (openBall2B d B)) :=
    ((Lp.memLp (U ⟨0, le_rfl, hT.le⟩)).ae_eq hU0_ae).mono_measure
      (Measure.restrict_mono hBK le_rfl)
  exact hU0_lp.integrable one_le_two

/-- Linear temporal integration by parts against a separable test function
`separableSpaceTime ψ_t ψ_x` with $\psi_t(T) = 0$. -/
theorem integral_slabWeakTimeDeriv_separableSpaceTime_eq {d : ℕ} {T B : ℝ}
    (hT : 0 < T) (hB : 0 < B)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContTimeL2Loc d T u)
    (hu_w12 : MemW12TimeL2Loc d T u)
    (hu0 : (fun x ↦ u (0, x)) =ᵐ[volume] u₀)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cd : ContDiff ℝ 1 ψ_t) (hψt_T : ψ_t T = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    IntegrableOn (fun z ↦ u z * (deriv ψ_t z.1 * ψ_x z.2)) (localizedCylinder d T B) volume ∧
      IntegrableOn (fun x ↦ u₀ x * (ψ_t 0 * ψ_x x)) (openBall2B d B) volume ∧
      ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * separableSpaceTime ψ_t ψ_x z =
        -(∫ z in localizedCylinder d T B, u z * (deriv ψ_t z.1 * ψ_x z.2)) -
          ∫ x in openBall2B d B, u₀ x * (ψ_t 0 * ψ_x x) := by
  let ut := slabWeakTimeDeriv T u
  obtain ⟨hu_cyl, hut_cyl⟩ := integrableOn_u_and_ut_localizedCylinder (B := B) hu_w12
  have h_rhs1_int : IntegrableOn (fun z ↦ u z * (deriv ψ_t z.1 * ψ_x z.2))
      (localizedCylinder d T B) volume :=
    integrableOn_mul_bounded_on_localizedCylinder hu_cyl
      (((hψt_cd.continuous_deriv le_rfl).comp continuous_fst).mul
        (hψx_cd.continuous.comp continuous_snd))
  have h_lhs_int : IntegrableOn (fun z ↦ ut z * separableSpaceTime ψ_t ψ_x z)
      (localizedCylinder d T B) volume :=
    integrableOn_mul_bounded_on_localizedCylinder hut_cyl
      ((hψt_cd.continuous.comp continuous_fst).mul (hψx_cd.continuous.comp continuous_snd))
  have h_u0_int : IntegrableOn (fun x ↦ u₀ x * (ψ_t 0 * ψ_x x)) (openBall2B d B) volume :=
    integrableOn_mul_bounded_on_openBall2B (integrableOn_u0_openBall2B hT hu_cont hu0)
      ((continuous_const (y := ψ_t 0)).mul hψx_cd.continuous)
  refine ⟨h_rhs1_int, h_u0_int, ?_⟩
  have hloc : ∫ z in spaceTimeSlab d T, ut z * separableSpaceTime ψ_t ψ_x z =
      ∫ z in localizedCylinder d T B, ut z * separableSpaceTime ψ_t ψ_x z :=
    setIntegral_spaceTimeSlab_eq_localizedCylinder fun z _ hx ↦ by
      simp [separableSpaceTime_apply,
        (eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp hx).1]
  obtain ⟨_, hfub_lhs⟩ := fubini_localizedCylinder h_lhs_int
  obtain ⟨h_rhs1_slice_int, hfub_rhs⟩ := fubini_localizedCylinder h_rhs1_int
  have hψt_ac : AbsolutelyContinuousOnInterval ψ_t 0 T :=
    hψt_cd.contDiffOn.absolutelyContinuousOnInterval
  have hψt_der : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt ψ_t (deriv ψ_t t) t :=
    Filter.Eventually.of_forall fun t _ ↦ (hψt_cd.differentiable one_ne_zero t).hasDerivAt
  have hslice_eq : (fun x ↦ ∫ t in Set.Ioo 0 T, ut (t, x) * separableSpaceTime ψ_t ψ_x (t, x)) =ᵐ[
      volume.restrict (openBall2B d B)]
      fun x ↦ -(∫ t in Set.Ioo 0 T, u (t, x) * (deriv ψ_t t * ψ_x x)) -
        u₀ x * (ψ_t 0 * ψ_x x) := by
    filter_upwards [exists_ac_slice_core hT hu_cont hu_w12 hu0] with
      x ⟨v, _, hv_ac, hv_ae, _, hv_der, hv0⟩
    have hv_der' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt v (ut (t, x)) t := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hv_der
      filter_upwards [hv_der, volume.ae_ne T] with t ht htT hmem
      rw [uIoc_of_le hT.le] at hmem
      exact ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
    have hibp := hψt_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac hψt_der hv_der'
    rw [hψt_T, zero_mul, zero_sub, hv0, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo] at hibp
    have hv_congr : ∫ t in Set.Ioo 0 T, deriv ψ_t t * v t =
        ∫ t in Set.Ioo 0 T, deriv ψ_t t * u (t, x) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with t ht; rw [ht]
    rw [hv_congr] at hibp
    have hlhs_pull : ∫ t in Set.Ioo 0 T, ut (t, x) * separableSpaceTime ψ_t ψ_x (t, x) =
        ψ_x x * ∫ t in Set.Ioo 0 T, ψ_t t * ut (t, x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp only [separableSpaceTime_apply]; ring
    have hrhs_pull : ∫ t in Set.Ioo 0 T, u (t, x) * (deriv ψ_t t * ψ_x x) =
        ψ_x x * ∫ t in Set.Ioo 0 T, deriv ψ_t t * u (t, x) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    rw [hlhs_pull, hrhs_pull, hibp]; ring
  have hneg_int : Integrable
      (fun x ↦ -∫ t in Set.Ioo 0 T, u (t, x) * (deriv ψ_t t * ψ_x x))
      (volume.restrict (openBall2B d B)) := h_rhs1_slice_int.neg
  rw [hloc, hfub_lhs, integral_congr_ae hslice_eq, integral_sub hneg_int h_u0_int,
    integral_neg, hfub_rhs]

/-- Algebraic combination identity for the decomposed integrals $J_1, J_2, J_3$:
$-\alpha J_1 - J_2 - J_3 = -\frac{1}{\alpha + 1} A - \frac{1}{\alpha + 1} B$ for
$\alpha + 1 \neq 0$ and $\alpha \neq 0$. -/
theorem shiftedPower_J1_J2_J3_combination {α ε A B C D : ℝ} (hα1 : α + 1 ≠ 0) (hα0 : α ≠ 0) :
    -α * ((1 / (α + 1)) * (-A - B) + (ε / α) * (C + D)) - (A - ε * C) - (B - ε * D) =
      -(1 / (α + 1)) * A - (1 / (α + 1)) * B := by
  field_simp [hα1, hα0]; ring

private lemma rpow_le_add_one_of_nonneg_of_le_one {y β : ℝ} (hy : 0 ≤ y) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : y ^ β ≤ y + 1 := by
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (Real.rpow_le_one hy hy1 hβ0).trans (by linarith)
  · calc y ^ β ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hβ1
      _ = y := Real.rpow_one y
      _ ≤ y + 1 := by linarith

/-- Shifted-power temporal integration by parts against
`shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x)` for $\varepsilon > 0$, $-1 < \alpha < 0$,
and $\psi_t(T) = 0$. -/
theorem integral_slabWeakTimeDeriv_shiftedPowerTest_separableSpaceTime_eq {d : ℕ}
    {T B ε α : ℝ} (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα_gt : -1 < α) (hα_lt : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContTimeL2Loc d T u)
    (hu_w12 : MemW12TimeL2Loc d T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu0 : (fun x ↦ u (0, x)) =ᵐ[volume] u₀)
    {ψ_t : ℝ → ℝ} {ψ_x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψt_cd : ContDiff ℝ 1 ψ_t) (hψt_T : ψ_t T = 0)
    (hψx_cd : ContDiff ℝ ∞ ψ_x)
    (hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B)) :
    IntegrableOn (fun z ↦ (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2))
        (localizedCylinder d T B) volume ∧
      IntegrableOn (fun x ↦ (u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x))
        (openBall2B d B) volume ∧
      ∫ z in spaceTimeSlab d T,
          slabWeakTimeDeriv T u z *
            shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) z =
        -(1 / (α + 1)) *
            (∫ z in localizedCylinder d T B,
              (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2)) -
          (1 / (α + 1)) *
            ∫ x in openBall2B d B, (u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x) := by
  let ut := slabWeakTimeDeriv T u
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have hα1_pos : 0 < α + 1 := by linarith
  have hα1_lt : α + 1 < 1 := by linarith
  obtain ⟨hu_cyl, hut_cyl⟩ := integrableOn_u_and_ut_localizedCylinder (B := B) hu_w12
  have hu_cyl_nn : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have huε_pow_int : IntegrableOn (fun z ↦ (u z + ε) ^ (α + 1))
      (localizedCylinder d T B) volume := by
    have hmaj : IntegrableOn (fun z ↦ u z + (ε + 1)) (localizedCylinder d T B) volume :=
      hu_cyl.add (integrableOn_const (volume_localizedCylinder_lt_top d T B).ne)
    have hmeas : AEStronglyMeasurable (fun z ↦ (u z + ε) ^ (α + 1))
        (volume.restrict (localizedCylinder d T B)) :=
      ((hu_cyl.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
        (α + 1)).aestronglyMeasurable
    refine hmaj.mono' hmeas ?_
    filter_upwards [hu_cyl_nn] with z huz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact (rpow_le_add_one_of_nonneg_of_le_one (by linarith) hα1_pos.le hα1_lt.le).trans_eq
      (add_assoc _ _ _)
  have h_rhs1_int : IntegrableOn (fun z ↦ (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2))
      (localizedCylinder d T B) volume :=
    integrableOn_mul_bounded_on_localizedCylinder huε_pow_int
      (((hψt_cd.continuous_deriv le_rfl).comp continuous_fst).mul
        (hψx_cd.continuous.comp continuous_snd))
  have h_ac_slices := exists_ac_slice_of_contTimeL2Loc_memW12 hT hu_cont hu_w12 hu_nn hu0
    (B := B)
  have hu0_pow_int : IntegrableOn (fun x ↦ (u₀ x + ε) ^ (α + 1)) (openBall2B d B) volume := by
    have hu0_int := integrableOn_u0_openBall2B hT hu_cont hu0 (B := B)
    have hmaj : IntegrableOn (fun x ↦ u₀ x + (ε + 1)) (openBall2B d B) volume :=
      hu0_int.add (integrableOn_const (volume_openBall2B_lt_top d B).ne)
    have hmeas : AEStronglyMeasurable (fun x ↦ (u₀ x + ε) ^ (α + 1))
        (volume.restrict (openBall2B d B)) :=
      ((hu0_int.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
        (α + 1)).aestronglyMeasurable
    refine hmaj.mono' hmeas ?_
    filter_upwards [h_ac_slices] with x ⟨_, _, _, _, _, _, _, _, hu0x⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact (rpow_le_add_one_of_nonneg_of_le_one (by linarith) hα1_pos.le hα1_lt.le).trans_eq
      (add_assoc _ _ _)
  have h_u0_int : IntegrableOn (fun x ↦ (u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x))
      (openBall2B d B) volume :=
    integrableOn_mul_bounded_on_openBall2B hu0_pow_int
      ((continuous_const (y := ψ_t 0)).mul hψx_cd.continuous)
  have h_lhs_int : IntegrableOn
      (fun z ↦ ut z * shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) z)
      (localizedCylinder d T B) volume := by
    let K_cpt : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ K
    have hK_cpt : IsCompact K_cpt := isCompact_Icc.prod hK
    have hφ_cont : Continuous (separableSpaceTime ψ_t ψ_x) :=
      (hψt_cd.continuous.comp continuous_fst).mul (hψx_cd.continuous.comp continuous_snd)
    obtain ⟨Mφ, hMφ⟩ := hK_cpt.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hmult_meas : AEStronglyMeasurable
        (shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x))
        (volume.restrict (localizedCylinder d T B)) :=
      (((hu_cyl.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
        α).aestronglyMeasurable).mul hφ_cont.aestronglyMeasurable
    have hp := hut_cyl.bdd_mul (c := ε ^ α * Mφ) hmult_meas ?_
    · simpa only [IntegrableOn, mul_comm] using hp
    · filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B),
        hu_cyl_nn] with z hz huz
      have hz_cpt : z ∈ K_cpt := ⟨Ioo_subset_Icc_self hz.1, Metric.ball_subset_closedBall hz.2⟩
      rw [shiftedPowerTest_def, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) hα_lt.le)
        (by simpa only [Real.norm_eq_abs] using hMφ z hz_cpt) (abs_nonneg _)
        (Real.rpow_nonneg hε.le _)
  refine ⟨h_rhs1_int, h_u0_int, ?_⟩
  have hloc : ∫ z in spaceTimeSlab d T,
        ut z * shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) z =
      ∫ z in localizedCylinder d T B,
        ut z * shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) z :=
    setIntegral_spaceTimeSlab_eq_localizedCylinder fun z _ hx ↦ by
      simp [shiftedPowerTest_def, separableSpaceTime_apply,
        (eq_zero_and_gradient_eq_zero_of_notMem_openBall2B hB hψx_cd hψx_supp hx).1]
  obtain ⟨_, hfub_lhs⟩ := fubini_localizedCylinder h_lhs_int
  obtain ⟨h_rhs1_slice_int, hfub_rhs⟩ := fubini_localizedCylinder h_rhs1_int
  have hψt_ac : AbsolutelyContinuousOnInterval ψ_t 0 T :=
    hψt_cd.contDiffOn.absolutelyContinuousOnInterval
  have hψt_der : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt ψ_t (deriv ψ_t t) t :=
    Filter.Eventually.of_forall fun t _ ↦ (hψt_cd.differentiable one_ne_zero t).hasDerivAt
  have hslice_eq :
      (fun x ↦ ∫ t in Set.Ioo 0 T,
        ut (t, x) * shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) (t, x)) =ᵐ[
        volume.restrict (openBall2B d B)]
      fun x ↦ -(1 / (α + 1)) *
          (∫ t in Set.Ioo 0 T, (u (t, x) + ε) ^ (α + 1) * (deriv ψ_t t * ψ_x x)) -
        (1 / (α + 1)) * ((u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x)) := by
    filter_upwards [h_ac_slices] with x ⟨v, _, hv_ac, hv_ae, _, hv_der, hv_nn, hv0, _⟩
    let w : ℝ → ℝ := fun t ↦ (v t + ε) ^ (α + 1)
    have hw_ac : AbsolutelyContinuousOnInterval w 0 T := by
      refine hv_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ (y + ε) ^ (α + 1)) ?_
      rintro y ⟨t, ht, rfl⟩; rw [uIcc_of_le hT.le] at ht
      exact (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne
        (ne_of_gt (by dsimp; linarith [hv_nn t ht]))
    have hw_der : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt w ((α + 1) * (v t + ε) ^ α * ut (t, x)) t := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hv_der
      filter_upwards [hv_der, volume.ae_ne T] with t ht htT hmem
      rw [uIoc_of_le hT.le] at hmem
      have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
      have hpos : v t + ε ≠ 0 := by linarith [hv_nn t (Ioo_subset_Icc_self ht_Ioo)]
      refine ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hpos)).comp t
        ((ht ht_Ioo).add_const ε)).congr_deriv ?_
      rw [add_sub_cancel_right]
    have hibp := hψt_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac hψt_der hw_der
    have hw0 : w 0 = (u₀ x + ε) ^ (α + 1) := by dsimp [w]; rw [hv0]
    rw [hψt_T, zero_mul, zero_sub, hw0, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo] at hibp
    have hlhs_ae : ∫ t in Set.Ioo 0 T, ψ_t t * ((α + 1) * (v t + ε) ^ α * ut (t, x)) =
        (α + 1) * ∫ t in Set.Ioo 0 T, ψ_t t * ((u (t, x) + ε) ^ α * ut (t, x)) := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hv_ae] with t ht; rw [ht]; ring
    have hrhs_ae : ∫ t in Set.Ioo 0 T, deriv ψ_t t * w t =
        ∫ t in Set.Ioo 0 T, deriv ψ_t t * (u (t, x) + ε) ^ (α + 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with t ht; dsimp [w]; rw [ht]
    rw [hlhs_ae, hrhs_ae] at hibp
    have hlhs_pull : ∫ t in Set.Ioo 0 T,
          ut (t, x) * shiftedPowerTest u ε α (separableSpaceTime ψ_t ψ_x) (t, x) =
        ψ_x x * ∫ t in Set.Ioo 0 T, ψ_t t * ((u (t, x) + ε) ^ α * ut (t, x)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp only [shiftedPowerTest_def, separableSpaceTime_apply]; ring
    have hrhs_pull : ∫ t in Set.Ioo 0 T, (u (t, x) + ε) ^ (α + 1) * (deriv ψ_t t * ψ_x x) =
        ψ_x x * ∫ t in Set.Ioo 0 T, deriv ψ_t t * (u (t, x) + ε) ^ (α + 1) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    have hdiv : ∫ t in Set.Ioo 0 T, ψ_t t * ((u (t, x) + ε) ^ α * ut (t, x)) =
        (1 / (α + 1)) * (-(ψ_t 0 * (u₀ x + ε) ^ (α + 1)) -
          ∫ t in Set.Ioo 0 T, deriv ψ_t t * (u (t, x) + ε) ^ (α + 1)) := by
      rw [← hibp]; field_simp [hα1_pos.ne']
    rw [hlhs_pull, hrhs_pull, hdiv]; ring
  rw [hloc, hfub_lhs, integral_congr_ae hslice_eq,
    integral_sub (h_rhs1_slice_int.const_mul _) (h_u0_int.const_mul _),
    integral_const_mul, integral_const_mul, hfub_rhs]

end TemporalIBP

/-! ### 5. Space-Time Fractional Integration by Parts and Cutoff Derivatives -/

section SpaceTimeFractionalIBP

/-- Derivative relation between the first-order and second-order right-sided Riemann–Liouville
fractional derivatives. -/
theorem deriv_riemannLiouvilleDerivRightOrder_one (δ T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T f) t =
      -MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T f t := by
  rw [show MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T f =
      -fun s ↦ deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - δ) T f) s from
      funext (riemannLiouvilleDerivRightOrder_one_eq_neg_deriv δ T f),
    deriv.neg, riemannLiouvilleDerivRightOrder_two_eq_iteratedDeriv,
    iteratedDeriv_succ, iteratedDeriv_one]

/-- Derivative of the temporal profile of `paperTestPhi`:
$\partial_t (D_{t|T}^\delta \varphi_2)(t) = -D_{t|T}^{2, 1 + \delta} \varphi_2(t)$. -/
theorem deriv_timePart_paperTestPhi (T δ η t : ℝ) :
    deriv (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)) t =
      -MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) t :=
  deriv_riemannLiouvilleDerivRightOrder_one δ T (timeCutoffPower T η) t

/-- Continuous differentiability ($C^1$) of the temporal profile of `paperTestPhi` when
$0 < T$, $0 < \delta < 1$, and $1 + \delta < \eta$. -/
theorem contDiff_one_timePart_paperTestPhi {T δ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hη : 1 + δ < η) :
    ContDiff ℝ 1 (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)) := by
  have hcd2 := (riemannLiouvilleDerivRightTwo_timeCutoffPower hT hδ0 hδ1 hη).1
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv] at hcd2
  have heq : MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) =
      -deriv (MeasureTheory.riemannLiouvilleIntegralRight (1 - δ) T (timeCutoffPower T η)) :=
    funext (riemannLiouvilleDerivRightOrder_one_eq_neg_deriv δ T (timeCutoffPower T η))
  rw [heq]
  exact hcd2.2.2.neg

/-- Vanishing of the temporal profile of `paperTestPhi` for $t \ge T$. -/
theorem timePart_paperTestPhi_eq_zero_of_ge {T δ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hη : δ < η) {t : ℝ} (ht : T ≤ t) :
    MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) t = 0 := by
  rw [(riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 hη).2 t,
    timeCutoffPower_of_ge hT (sub_pos.mpr hη) ht, mul_zero]

/-- Space-time fractional integration by parts transferring the left-sided Riemann–Liouville
integral $I_{0^+}^{1 - \gamma}(u^q)$ against `paperTestPhi` onto `paperTildePhi` on
`localizedCylinder d T B`. -/
theorem integral_riemannLiouville_mul_paperTestPhi_eq {d : ℕ} {B T q γ ℓ η : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hq : 0 < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hℓ : 2 ≤ ℓ) (hη : 2 + (1 - γ) < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u) :
    IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T ℓ η z) (localizedCylinder d T B) volume ∧
      ∫ z in spaceTimeSlab d T,
          MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
            paperTestPhi B T (1 - γ) ℓ η z =
        ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T ℓ η z := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hℓ0 : 0 < ℓ := by linarith
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have hBK : openBall2B d B ⊆ K := Metric.ball_subset_closedBall
  have _ : IsFiniteMeasure (volume.restrict (localizedCylinder d T B)) :=
    isFiniteMeasure_restrict.2 (volume_localizedCylinder_lt_top d T B).ne
  have hu_memLp : MemLp u (ENNReal.ofReal (2 * q)) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
    hu_2q K hK
  have h2q0 : 0 < 2 * q := by linarith
  have hu2q_int : IntegrableOn (fun z ↦ ‖u z‖ ^ (2 * q)) (Set.Ioo 0 T ×ˢ K) volume := by
    have h := memLp_one_iff_integrable.mp (hu_memLp.norm_rpow (ENNReal.ofReal_pos.mpr h2q0).ne'
      ENNReal.ofReal_ne_top)
    simpa [IntegrableOn, ENNReal.toReal_ofReal hq.le] using h
  have h_uq2_K : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q) 2
      (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
    have hm_uq : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q)
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (hu_memLp.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm_uq).mpr ?_
    refine hu2q_int.mono' (hm_uq.aemeasurable.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two,
      show (u z ^ q) ^ (2 : ℝ) = |u z ^ q| ^ (2 : ℝ) from by
        rw [Real.rpow_two, Real.rpow_two, sq_abs]]
    calc |u z ^ q| ^ (2 : ℝ) ≤ (‖u z‖ ^ q) ^ (2 : ℝ) := by
          gcongr; rw [Real.norm_eq_abs]; exact Real.abs_rpow_le_abs_rpow (u z) q
      _ = ‖u z‖ ^ (2 * q) := by rw [← Real.rpow_mul (norm_nonneg _), mul_comm q 2]
  have h_uq2_cyl : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q) 2
      (volume.restrict (localizedCylinder d T B)) :=
    h_uq2_K.mono_measure (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl hBK) le_rfl)
  have htilde_cont : Continuous (paperTildePhi (d := d) B T ℓ η) := by
    have heq : paperTildePhi (d := d) B T ℓ η =
        fun z ↦ paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 := rfl
    rw [heq]
    exact (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hℓ0.le).mul ((continuous_timeCutoffPower T (by linarith)).comp continuous_fst)
  have h_rhs_int : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T ℓ η z)
      (localizedCylinder d T B) volume :=
    integrableOn_mul_bounded_on_localizedCylinder (h_uq2_cyl.integrable one_le_two) htilde_cont
  have hadm := isAdmissibleTestFun_paperTestPhi (d := d) hB hT hδ0 hδ1 hℓ hη 2
  have h_lhs_cyl_int : IntegrableOn
      (fun z ↦ MeasureTheory.riemannLiouvilleIntegral δ 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
        paperTestPhi B T δ ℓ η z)
      (localizedCylinder d T B) volume :=
    (integrableOn_riemannLiouvilleIntegral_rpow_mul_testFun hγ1 hq hu_2q hadm).mono_set
      (localizedCylinder_subset_spaceTimeSlab d T B)
  refine ⟨h_rhs_int, ?_⟩
  have hloc : ∫ z in spaceTimeSlab d T,
        MeasureTheory.riemannLiouvilleIntegral δ 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
          paperTestPhi B T δ ℓ η z =
      ∫ z in localizedCylinder d T B,
        MeasureTheory.riemannLiouvilleIntegral δ 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
          paperTestPhi B T δ ℓ η z :=
    setIntegral_spaceTimeSlab_eq_localizedCylinder fun z _ hx ↦ by
      have hx_ge : 2 * B ≤ ‖z.2‖ := not_lt.mp (hx ∘ mem_openBall2B_iff.mpr)
      rw [paperTestPhi_apply, paperSpatialProfile_eq_zero_of_le_norm hB hx_ge,
        Real.zero_rpow hℓ0.ne', zero_mul, mul_zero]
  obtain ⟨_, hfub_lhs⟩ := fubini_localizedCylinder h_lhs_cyl_int
  obtain ⟨_, hfub_rhs⟩ := fubini_localizedCylinder h_rhs_int
  have hslice_uq : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      MemLp (fun t ↦ u (t, x) ^ q) 2 (volume.restrict (Set.Ioo 0 T)) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_uq2_cyl
    exact (h_uq2_cyl.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T)))).ae_memLp_prod_right
  have hf_img : MemRightRLImage δ 0 T (ENNReal.ofReal 2) (timeCutoffPower T η) := by
    simpa using memRightRLImage_timeCutoffPower hT hδ0 (by linarith : δ < η)
  rw [hloc, hfub_lhs, hfub_rhs]
  refine integral_congr_ae ?_
  filter_upwards [hslice_uq] with x hhx
  let h_x : ℝ → ℝ := fun t ↦ u (t, x) ^ q
  let g_x : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral δ 0 h_x
  have hg_img : MemLeftRLImage δ 0 T (ENNReal.ofReal 2) g_x :=
    ⟨h_x, by simpa using hhx, fun _ _ ↦ rfl⟩
  have hfibp := (fractional_integration_by_parts hδ0 hδ1 hT one_lt_two one_lt_two
    (by linarith) hf_img hg_img).2.2
  have habel := ae_hasDerivAt_and_riemannLiouvilleDeriv_riemannLiouvilleIntegral
    hδ0 hδ1 hT one_le_two hhx
  have hderiv_eq : ∫ t in Set.Ioo 0 T,
        timeCutoffPower T η t * MeasureTheory.riemannLiouvilleDeriv δ 0 g_x t =
      ∫ t in Set.Ioo 0 T, timeCutoffPower T η t * h_x t := by
    refine integral_congr_ae ?_
    filter_upwards [habel] with t ⟨_, hdt⟩; rw [hdt]
  have hlhs_pull : ∫ t in Set.Ioo 0 T, g_x t * paperTestPhi B T δ ℓ η (t, x) =
      paperSpatialProfile B x ^ ℓ *
        ∫ t in Set.Ioo 0 T,
          g_x t * MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [paperTestPhi_apply]; ring
  have hrhs_pull : ∫ t in Set.Ioo 0 T, h_x t * paperTildePhi B T ℓ η (t, x) =
      paperSpatialProfile B x ^ ℓ * ∫ t in Set.Ioo 0 T, timeCutoffPower T η t * h_x t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [paperTildePhi_apply]; ring
  change ∫ t in Set.Ioo 0 T, g_x t * paperTestPhi B T δ ℓ η (t, x) =
    ∫ t in Set.Ioo 0 T, h_x t * paperTildePhi B T ℓ η (t, x)
  rw [hlhs_pull, hrhs_pull, ← hfibp, hderiv_eq]

/-- $\Gamma(1 - \gamma)$-scaled space-time fractional integration by parts matching the weak
formulation LHS. -/
theorem gamma_mul_integral_riemannLiouville_mul_paperTestPhi_eq {d : ℕ} {B T q γ ℓ η : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hq : 0 < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hℓ : 2 ≤ ℓ) (hη : 2 + (1 - γ) < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u) :
    Real.Gamma (1 - γ) *
        ∫ z in spaceTimeSlab d T,
          MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
            paperTestPhi B T (1 - γ) ℓ η z =
      Real.Gamma (1 - γ) *
        ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T ℓ η z := by
  rw [(integral_riemannLiouville_mul_paperTestPhi_eq hB hT hq hγ0 hγ1 hℓ hη hu_2q).2]

end SpaceTimeFractionalIBP

end Papers.arxiv_2110_00729

end
