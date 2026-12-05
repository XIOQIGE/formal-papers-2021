module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2108_00203.StandingAssumptions

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Global Well-Posedness and Energy Dissipation for the `(TRIGS)` Cauchy Problem

Formalization of the global existence, uniqueness, and energy dissipation theory (Appendix A) of
Attouch, Balhag, Chbani, and Riahi (`arXiv:2108.00203v1`) for the damped inertial dynamical system
`(TRIGS)` with vanishing Tikhonov regularization on an arbitrary real Hilbert space `H`:

1. **Global energy derivative, monotonicity, and dissipation integrability**:
   - `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsGlobalEnergy`: within-interval derivative of
     the
     global energy `W(t) = (1 / 2) ‖x'(t)‖ ^ 2 + f(x(t)) + (ε(t) / 2) ‖x(t)‖ ^ 2` along any
     `(TRIGS)` trajectory.
   - `Papers.arxiv_2108_00203.antitoneOn_trigsGlobalEnergy`: monotonicity (`AntitoneOn`) of `W` on
     `[t₀, +∞)` when `0 ≤ δ`.
   - `Papers.arxiv_2108_00203.intervalIntegral_sqrt_eps_mul_norm_sq_le` and
     `Papers.arxiv_2108_00203.integrableOn_sqrt_eps_mul_norm_sq`: finite-horizon dissipation bound
     and
     global `L¹([t₀, +∞))` integrability of `t ↦ √(ε(t)) * ‖x'(t)‖ ^ 2`.
2. **Global uniqueness of `(TRIGS)` trajectories**:
   - `Papers.arxiv_2108_00203.trigsSol_unique`: any two `(TRIGS)` trajectories on `[t₀, +∞)`
     sharing
     initial position and velocity coincide together with their velocities and accelerations on
     `[t₀, +∞)`, proved via closed-ball radial retraction (`TauCeti.projClosedBall`) and Grönwall
     uniqueness (`ODE.eq_nonautFlow_of_hasDerivWithinAt`) on `H × H`.
3. **Global existence and well-posedness**:
   - `Papers.arxiv_2108_00203.existsUnique_trigsSol`: for every `(x₀, v₀) : H × H`, there exists a
     unique global `(TRIGS)` trajectory on `[t₀, +∞)` starting at `(x₀, v₀)`, with nonincreasing
     global energy `W` and integrable viscous dissipation `t ↦ √(ε(t)) * ‖x'(t)‖ ^ 2`, constructed
     by energy trapping of the radially retracted Picard flow across exhausting compact horizons
     `[t₀, t₀ + n + 1]`.
4. **Concrete non-vacuity witness**:
   - `Papers.arxiv_2108_00203.exists_trigsSol_half_sq_sub_one_real`: explicit instantiation on `ℝ`
     with
     `f(x) = (x - 1) ^ 2 / 2`, `ε(t) = 1 / t`, `δ = 1`, `t₀ = 1`, and `(x₀, v₀) = (0, 0)`.

## Main declarations

* `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsGlobalEnergy`,
  `Papers.arxiv_2108_00203.antitoneOn_trigsGlobalEnergy`,
  `Papers.arxiv_2108_00203.intervalIntegral_sqrt_eps_mul_norm_sq_le`,
  `Papers.arxiv_2108_00203.integrableOn_sqrt_eps_mul_norm_sq`.
* `Papers.arxiv_2108_00203.trigsSol_unique`, `Papers.arxiv_2108_00203.existsUnique_trigsSol`.
* `Papers.arxiv_2108_00203.exists_trigsSol_half_sq_sub_one_real`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`, lines 1201–1249:
  - `\eqref{energy2}` (lines 1233–1236):
    `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsGlobalEnergy`.
  - `\eqref{energy3}` and monotonicity of `W` (lines 1211–1214, 1237–1240, 1244–1247):
    `Papers.arxiv_2108_00203.antitoneOn_trigsGlobalEnergy`,
    `Papers.arxiv_2108_00203.intervalIntegral_sqrt_eps_mul_norm_sq_le`.
  - `\eqref{energy1}` (lines 1216–1218, 1248):
    `Papers.arxiv_2108_00203.integrableOn_sqrt_eps_mul_norm_sq`.
  - `\label{Cauchy-weel-posed}`, `\eqref{DynSys-1}`, `\eqref{DynSys-2}` (lines 1201–1249):
    `Papers.arxiv_2108_00203.trigsSol_unique`, `Papers.arxiv_2108_00203.existsUnique_trigsSol`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### 1. Energy dissipation, monotonicity, and finite dissipation integral -/

section EnergyDissipation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivWithinAt_globalEnergy_on {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {s : Set ℝ} {t₀ t : ℝ}
    (hf : ContDiff ℝ 1 f) (hε_deriv : HasDerivWithinAt ε (derivWithin ε (Set.Ici t₀) t) s t)
    (hx : HasDerivWithinAt x (x' t) s t) (hx' : HasDerivWithinAt x' (x'' t) s t)
    (hode : x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0) :
    HasDerivWithinAt (trigsGlobalEnergy f ε x x')
      (-(δ * Real.sqrt (ε t)) * ‖x' t‖ ^ 2 +
        (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * ‖x t‖ ^ 2)
      s t := by
  have hkin : HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * ‖x' r‖ ^ 2) ⟪x' t, x'' t⟫ s t := by
    convert hx'.norm_sq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (x t))) (x t) :=
    (hf.differentiable_one (x t)).hasGradientAt.hasFDerivAt
  have hpot : HasDerivWithinAt (fun r ↦ f (x r)) ⟪gradient f (x t), x' t⟫ s t := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfd.comp_hasDerivWithinAt t hx
  have hreg1 : HasDerivWithinAt (fun r ↦ ε r / 2)
      (derivWithin ε (Set.Ici t₀) t / 2) s t := hε_deriv.div_const 2
  have hreg2 : HasDerivWithinAt (fun r ↦ ‖x r‖ ^ 2) (2 * ⟪x t, x' t⟫) s t := hx.norm_sq
  have hreg : HasDerivWithinAt (fun r ↦ ε r / 2 * ‖x r‖ ^ 2)
      ((1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) s t := by
    convert hreg1.mul hreg2 using 1
    ring
  have hx'' : x'' t = -((δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) := by
    calc x'' t
        = (x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) -
            ((δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) := by module
      _ = -((δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) := by
        rw [hode, zero_sub]
  have hcomm1 : ⟪x' t, gradient f (x t)⟫ = ⟪gradient f (x t), x' t⟫ := real_inner_comm _ _
  have hcomm2 : ⟪x' t, x t⟫ = ⟪x t, x' t⟫ := real_inner_comm _ _
  have halg : ⟪x' t, x'' t⟫ + ⟪gradient f (x t), x' t⟫ +
      ((1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) =
      -(δ * Real.sqrt (ε t)) * ‖x' t‖ ^ 2 +
        (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * ‖x t‖ ^ 2 := by
    rw [hx'']
    simp only [inner_neg_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hcomm1, hcomm2]
    ring
  simpa only [trigsGlobalEnergy_def, halg] using (hkin.fun_add hpot).fun_add hreg

/-- Within-interval derivative identity for the global energy `trigsGlobalEnergy f ε x x'` along
any `(TRIGS)` solution on `[t₀, +∞)`:
`W'(t) = -δ √(ε(t)) ‖x'(t)‖ ^ 2 + (1 / 2) ε'(t) ‖x(t)‖ ^ 2`. -/
theorem hasDerivWithinAt_trigsGlobalEnergy {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : IsTikhonovSchedule ε t₀) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (trigsGlobalEnergy f ε x x')
      (-(δ * Real.sqrt (ε t)) * ‖x' t‖ ^ 2 +
        (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) t * ‖x t‖ ^ 2)
      (Set.Ici t₀) t :=
  hasDerivWithinAt_globalEnergy_on hf (hε.hasDerivWithinAt ht)
    (hsol.hasDerivWithinAt ht) (hsol.hasDerivWithinAt' ht) (hsol.ode_eq ht)

private lemma antitoneOn_globalEnergy_Icc {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {t₀ s : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : IsTikhonovSchedule ε t₀) (hδ : 0 ≤ δ)
    (hx : ∀ r ∈ Set.Icc t₀ s, HasDerivWithinAt x (x' r) (Set.Icc t₀ s) r)
    (hx' : ∀ r ∈ Set.Icc t₀ s, HasDerivWithinAt x' (x'' r) (Set.Icc t₀ s) r)
    (hode : ∀ r ∈ Set.Icc t₀ s,
      x'' r + (δ * Real.sqrt (ε r)) • x' r + gradient f (x r) + ε r • x r = 0) :
    AntitoneOn (trigsGlobalEnergy f ε x x') (Set.Icc t₀ s) := by
  let W := trigsGlobalEnergy f ε x x'
  let W' : ℝ → ℝ := fun r ↦
    -(δ * Real.sqrt (ε r)) * ‖x' r‖ ^ 2 +
      (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) r * ‖x r‖ ^ 2
  have hW_deriv : ∀ r ∈ Set.Icc t₀ s, HasDerivWithinAt W (W' r) (Set.Icc t₀ s) r := fun r hr ↦
    hasDerivWithinAt_globalEnergy_on hf ((hε.hasDerivWithinAt hr.1).mono fun _ hu ↦ hu.1)
      (hx r hr) (hx' r hr) (hode r hr)
  have hW_cont : ContinuousOn W (Set.Icc t₀ s) := fun r hr ↦ (hW_deriv r hr).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Icc t₀ s) hW_cont ?_ ?_
  · exact fun r hr ↦ (hW_deriv r (interior_subset hr)).mono interior_subset
  · intro r hr
    have hr₀ : t₀ ≤ r := (interior_subset hr).1
    have hterm1 : -(δ * Real.sqrt (ε r)) * ‖x' r‖ ^ 2 ≤ 0 := by
      have hnn : 0 ≤ δ * Real.sqrt (ε r) * ‖x' r‖ ^ 2 := by positivity
      linarith
    have hterm2 : (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) r * ‖x r‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hε.derivWithin_nonpos hr₀)) (sq_nonneg _)
    dsimp only [W']
    linarith

/-- When `0 ≤ δ`, the global energy `trigsGlobalEnergy f ε x x'` is nonincreasing on `[t₀, +∞)`
along any `(TRIGS)` solution. -/
theorem antitoneOn_trigsGlobalEnergy {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : IsTikhonovSchedule ε t₀) (hδ : 0 ≤ δ)
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) :
    AntitoneOn (trigsGlobalEnergy f ε x x') (Set.Ici t₀) := by
  intro a ha b hb hab
  have hanti := antitoneOn_globalEnergy_Icc (s := b) hf hε hδ
    (fun r hr ↦ (hsol.hasDerivWithinAt hr.1).mono fun _ hu ↦ hu.1)
    (fun r hr ↦ (hsol.hasDerivWithinAt' hr.1).mono fun _ hu ↦ hu.1)
    (fun r hr ↦ hsol.ode_eq hr.1)
  exact hanti ⟨ha, hab⟩ ⟨hb, le_rfl⟩ hab

/-- Finite-horizon viscous dissipation estimate: along any `(TRIGS)` solution with `0 < δ`,
`∫ s in t₀..t, √(ε(s)) * ‖x'(s)‖ ^ 2 ≤ (W(t₀) - f(x^*)) / δ` for every `t ≥ t₀`. -/
theorem intervalIntegral_sqrt_eps_mul_norm_sq_le {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hf : IsConvexC1Min f) (hε : IsTikhonovSchedule ε t₀) (hδ : 0 < δ)
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    (∫ s in t₀..t, Real.sqrt (ε s) * ‖x' s‖ ^ 2) ≤
      (trigsGlobalEnergy f ε x x' t₀ - f (trigsMinNorm f)) / δ := by
  let W := trigsGlobalEnergy f ε x x'
  let W' : ℝ → ℝ := fun s ↦
    -(δ * Real.sqrt (ε s)) * ‖x' s‖ ^ 2 +
      (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) s * ‖x s‖ ^ 2
  have hsub_Ici : Set.Icc t₀ t ⊆ Set.Ici t₀ := fun _ hs ↦ hs.1
  have hW_Ici : ContinuousOn W (Set.Ici t₀) :=
    fun s hs ↦ (hasDerivWithinAt_trigsGlobalEnergy hf.contDiff hε hsol hs).continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Icc t₀ t) := hW_Ici.mono hsub_Ici
  have hW_right : ∀ s ∈ Set.Ioo t₀ t, HasDerivWithinAt W (W' s) (Set.Ioi s) s := by
    intro s hs
    exact (hasDerivWithinAt_trigsGlobalEnergy hf.contDiff hε hsol hs.1.le).mono
      (fun u hu ↦ le_of_lt (hs.1.trans hu))
  have hW'_cont : ContinuousOn W' (Set.Icc t₀ t) := by
    have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (ε s)) (Set.Icc t₀ t) :=
      Real.continuous_sqrt.comp_continuousOn (hε.continuousOn.mono hsub_Ici)
    have hx'_sq : ContinuousOn (fun s ↦ ‖x' s‖ ^ 2) (Set.Icc t₀ t) :=
      (continuous_norm.comp_continuousOn (hsol.continuousOn'.mono hsub_Ici)).pow 2
    have hx_sq : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Set.Icc t₀ t) :=
      (continuous_norm.comp_continuousOn (hsol.continuousOn.mono hsub_Ici)).pow 2
    have hdε : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Icc t₀ t) :=
      hε.continuousOn_derivWithin.mono hsub_Ici
    exact (((continuousOn_const.mul hsqrt_cont).neg).mul hx'_sq).add
      ((continuousOn_const.mul hdε).mul hx_sq)
  have hftc : (∫ s in t₀..t, W' s) = W t - W t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hW_cont hW_right
      (hW'_cont.intervalIntegrable_of_Icc ht)
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (ε s) * ‖x' s‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
    (Real.continuous_sqrt.comp_continuousOn (hε.continuousOn.mono hsub_Ici)).mul
      ((continuous_norm.comp_continuousOn (hsol.continuousOn'.mono hsub_Ici)).pow 2)
  have hg_int : IntervalIntegrable g volume t₀ t := hg_cont.intervalIntegrable_of_Icc ht
  have hW'_int : IntervalIntegrable W' volume t₀ t := hW'_cont.intervalIntegrable_of_Icc ht
  have hpt : ∀ s ∈ Set.Icc t₀ t, δ * g s ≤ -W' s := by
    intro s hs
    have hder := hε.derivWithin_nonpos hs.1
    have hterm2 : (1 / 2 : ℝ) * derivWithin ε (Set.Ici t₀) s * ‖x s‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hder) (sq_nonneg _)
    dsimp only [g, W']
    linarith
  have hint_le : (∫ s in t₀..t, δ * g s) ≤ ∫ s in t₀..t, -W' s :=
    intervalIntegral.integral_mono_on ht (hg_int.const_mul δ) hW'_int.neg hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hint_le
  have hW_lower : f (trigsMinNorm f) ≤ W t := by
    have hmin : f (trigsMinNorm f) ≤ f (x t) :=
      isMinOn_trigsMinNorm hf (Set.mem_univ (x t))
    have hε_pos : 0 < ε t := hε.pos ht
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ‖x' t‖ ^ 2 := by positivity
    have hreg_nn : 0 ≤ ε t / 2 * ‖x t‖ ^ 2 := by positivity
    dsimp only [W]
    rw [trigsGlobalEnergy_apply]
    linarith
  rw [le_div_iff₀ hδ]
  linarith

/-- Global integrability on `[t₀, +∞)` of the viscous dissipation density
`t ↦ √(ε(t)) * ‖x'(t)‖ ^ 2` along any `(TRIGS)` solution with `0 < δ`. -/
theorem integrableOn_sqrt_eps_mul_norm_sq {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x x' x'' : ℝ → H} {t₀ : ℝ}
    (hf : IsConvexC1Min f) (hε : IsTikhonovSchedule ε t₀) (hδ : 0 < δ)
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) :
    IntegrableOn (fun t ↦ Real.sqrt (ε t) * ‖x' t‖ ^ 2) (Set.Ici t₀) volume := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (ε t) * ‖x' t‖ ^ 2
  let I : ℝ := (trigsGlobalEnergy f ε x x' t₀ - f (trigsMinNorm f)) / δ
  have hg_cont : ContinuousOn g (Set.Ici t₀) :=
    (Real.continuous_sqrt.comp_continuousOn hε.continuousOn).mul
      ((continuous_norm.comp_continuousOn hsol.continuousOn').pow 2)
  have hIoi : IntegrableOn g (Set.Ioi t₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I t₀ (b := fun b : ℝ ↦ b)
      (l := atTop) ?_ tendsto_id ?_
    · intro b
      rcases le_or_gt b t₀ with hb | hb
      · rw [Set.Ioc_eq_empty (not_lt.mpr hb)]
        exact integrableOn_empty
      · have hg_Icc : ContinuousOn g (Set.Icc t₀ b) := hg_cont.mono fun _ hs ↦ hs.1
        exact (hg_Icc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop t₀] with b hb
      have hcongr : EqOn (fun s ↦ ‖g s‖) g (Set.uIcc t₀ b) := by
        intro s _
        exact Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      rw [intervalIntegral.integral_congr hcongr]
      exact intervalIntegral_sqrt_eps_mul_norm_sq_le hf hε hδ hsol hb
  exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm

end EnergyDissipation

/-! ### 2. Retracted Hamiltonian vector field, uniqueness, and global existence -/

section ExitHelpers

private lemma closed_exitSet_Icc {E : Type*} [NormedAddCommGroup E] {u v : ℝ → E} {t₀ T R : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ T)) (hv_cont : ContinuousOn v (Set.Icc t₀ T)) :
    IsClosed {t ∈ Set.Icc t₀ T | R ≤ ‖u t‖ ∨ R ≤ ‖v t‖} := by
  have heq : {t ∈ Set.Icc t₀ T | R ≤ ‖u t‖ ∨ R ≤ ‖v t‖} =
      (Set.Icc t₀ T ∩ {t | R ≤ ‖u t‖}) ∪ (Set.Icc t₀ T ∩ {t | R ≤ ‖v t‖}) := by
    ext t
    simp [and_or_left]
  rw [heq]
  have hc1 : IsClosed (Set.Icc t₀ T ∩ {t | R ≤ ‖u t‖}) :=
    (continuous_norm.comp_continuousOn hu_cont).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hc2 : IsClosed (Set.Icc t₀ T ∩ {t | R ≤ ‖v t‖}) :=
    (continuous_norm.comp_continuousOn hv_cont).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  exact hc1.union hc2

private lemma norm_le_on_Icc_of_lt_on_Ico {E : Type*} [NormedAddCommGroup E] {u v : ℝ → E}
    {t₀ s T R : ℝ} (hu_cont : ContinuousOn u (Set.Icc t₀ T))
    (hv_cont : ContinuousOn v (Set.Icc t₀ T)) (hs_gt : t₀ < s) (hsT : s ≤ T)
    (hlt : ∀ t ∈ Set.Ico t₀ s, ‖u t‖ < R ∧ ‖v t‖ < R) :
    ∀ t ∈ Set.Icc t₀ s, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
  have hsub_s : Set.Icc t₀ s ⊆ Set.Icc t₀ T := fun r hr ↦ ⟨hr.1, hr.2.trans hsT⟩
  have hs_Icc : s ∈ Set.Icc t₀ T := ⟨hs_gt.le, hsT⟩
  intro t ht
  rcases ht.2.eq_or_lt with hts | hts
  · rw [hts]
    have hne_Ico : (𝓝[Set.Ico t₀ s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs_gt.ne]
      exact ⟨hs_gt.le, le_rfl⟩
    have hlim_u : Tendsto (fun r ↦ ‖u r‖) (𝓝[Set.Ico t₀ s] s) (𝓝 ‖u s‖) :=
      ((continuous_norm.comp_continuousOn hu_cont).continuousWithinAt hs_Icc).mono
        fun r hr ↦ hsub_s (Ico_subset_Icc_self hr)
    have hlim_v : Tendsto (fun r ↦ ‖v r‖) (𝓝[Set.Ico t₀ s] s) (𝓝 ‖v s‖) :=
      ((continuous_norm.comp_continuousOn hv_cont).continuousWithinAt hs_Icc).mono
        fun r hr ↦ hsub_s (Ico_subset_Icc_self hr)
    have hev_u : ∀ᶠ r in 𝓝[Set.Ico t₀ s] s, ‖u r‖ ≤ R :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hlt r hr).1.le
    have hev_v : ∀ᶠ r in 𝓝[Set.Ico t₀ s] s, ‖v r‖ ≤ R :=
      eventually_nhdsWithin_of_forall fun r hr ↦ (hlt r hr).2.le
    exact ⟨le_of_tendsto hlim_u hev_u, le_of_tendsto hlim_v hev_v⟩
  · exact ⟨(hlt t ⟨ht.1, hts⟩).1.le, (hlt t ⟨ht.1, hts⟩).2.le⟩

private lemma icc_mem_nhdsWithin_Ici {t₀ T t : ℝ} (htT : t < T) :
    Set.Icc t₀ T ∈ 𝓝[Set.Ici t₀] t := by
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin] with s hsT hs₀
  exact ⟨hs₀, le_of_lt hsT⟩

end ExitHelpers

section WellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Acceleration map `-(δ √(ε t)) • v - ∇f(x) - ε(t) • x` of the `(TRIGS)` ODE. -/
private def trigsAccel (f : H → ℝ) (ε : ℝ → ℝ) (δ : ℝ) (t : ℝ) (x v : H) : H :=
  -(δ * Real.sqrt (ε t)) • v - gradient f x - ε t • x

private lemma trigsAccel_eq_of_ode {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {t : ℝ} {x v a : H}
    (hode : a + (δ * Real.sqrt (ε t)) • v + gradient f x + ε t • x = 0) :
    a = trigsAccel f ε δ t x v := by
  dsimp only [trigsAccel]
  calc a
      = (a + (δ * Real.sqrt (ε t)) • v + gradient f x + ε t • x) -
          (δ * Real.sqrt (ε t)) • v - gradient f x - ε t • x := by module
    _ = -(δ * Real.sqrt (ε t)) • v - gradient f x - ε t • x := by
      rw [hode, zero_sub, neg_smul]

private lemma ode_of_eq_trigsAccel {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {t : ℝ} {x v a : H}
    (ha : a = trigsAccel f ε δ t x v) :
    a + (δ * Real.sqrt (ε t)) • v + gradient f x + ε t • x = 0 := by
  rw [ha]
  dsimp only [trigsAccel]
  module

/-- Closed-ball radially retracted first-order vector field on `H × H` associated with `(TRIGS)`. -/
private def trigsRetractedField (f : H → ℝ) (ε : ℝ → ℝ) (δ R : ℝ) (t : ℝ) (p : H × H) :
    H × H :=
  (TauCeti.projClosedBall (0 : H) R p.2,
    -(δ * Real.sqrt (ε t)) • TauCeti.projClosedBall (0 : H) R p.2 -
      gradient f (TauCeti.projClosedBall (0 : H) R p.1) -
      ε t • TauCeti.projClosedBall (0 : H) R p.1)

private lemma trigsRetractedField_of_norm_le {f : H → ℝ} {ε : ℝ → ℝ} {δ R t : ℝ} {x v : H}
    (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ R) :
    trigsRetractedField f ε δ R t (x, v) = (v, trigsAccel f ε δ t x v) := by
  have hx' : ‖x - (0 : H)‖ ≤ R := by simpa only [sub_zero] using hx
  have hv' : ‖v - (0 : H)‖ ≤ R := by simpa only [sub_zero] using hv
  simp only [trigsRetractedField, TauCeti.projClosedBall_of_norm_sub_le hx',
    TauCeti.projClosedBall_of_norm_sub_le hv', trigsAccel]

private lemma continuousOn_trigsRetractedField {f : H → ℝ} {ε : ℝ → ℝ} {δ R t₀ T : ℝ}
    (hgrad_cont : Continuous (gradient f)) (hε : IsTikhonovSchedule ε t₀) (hR : 0 ≤ R) :
    ContinuousOn (uncurry (trigsRetractedField f ε δ R)) (Set.Icc t₀ T ×ˢ Set.univ) := by
  have hε_cont : ContinuousOn (fun q : ℝ × (H × H) ↦ ε q.1) (Set.Icc t₀ T ×ˢ Set.univ) :=
    hε.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1.1
  have hsqrt_cont : ContinuousOn (fun q : ℝ × (H × H) ↦ Real.sqrt (ε q.1))
      (Set.Icc t₀ T ×ˢ Set.univ) :=
    Real.continuous_sqrt.comp_continuousOn hε_cont
  have hproj_cont : Continuous (TauCeti.projClosedBall (0 : H) R) :=
    TauCeti.continuous_projClosedBall (0 : H) hR
  have hp1 : Continuous (fun q : ℝ × (H × H) ↦ TauCeti.projClosedBall (0 : H) R q.2.1) :=
    hproj_cont.comp (continuous_fst.comp continuous_snd)
  have hp2 : Continuous (fun q : ℝ × (H × H) ↦ TauCeti.projClosedBall (0 : H) R q.2.2) :=
    hproj_cont.comp (continuous_snd.comp continuous_snd)
  have hg1 : Continuous (fun q : ℝ × (H × H) ↦
      gradient f (TauCeti.projClosedBall (0 : H) R q.2.1)) :=
    hgrad_cont.comp hp1
  have hfst : ContinuousOn (fun q : ℝ × (H × H) ↦ TauCeti.projClosedBall (0 : H) R q.2.2)
      (Set.Icc t₀ T ×ˢ Set.univ) := hp2.continuousOn
  have hsnd : ContinuousOn (fun q : ℝ × (H × H) ↦
      -(δ * Real.sqrt (ε q.1)) • TauCeti.projClosedBall (0 : H) R q.2.2 -
        gradient f (TauCeti.projClosedBall (0 : H) R q.2.1) -
        ε q.1 • TauCeti.projClosedBall (0 : H) R q.2.1)
      (Set.Icc t₀ T ×ˢ Set.univ) :=
    ((((continuousOn_const.mul hsqrt_cont).neg).smul hp2.continuousOn).sub hg1.continuousOn).sub
      (hε_cont.smul hp1.continuousOn)
  exact hfst.prodMk hsnd

private lemma exists_lipschitz_trigsRetractedField {f : H → ℝ} {ε : ℝ → ℝ} {δ R t₀ T : ℝ}
    (hLip : IsLipschitzOnBounded (gradient f)) (hε : IsTikhonovSchedule ε t₀)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc t₀ T, ∀ p q : H × H,
      ‖trigsRetractedField f ε δ R t p - trigsRetractedField f ε δ R t q‖ ≤ K * ‖p - q‖ := by
  obtain ⟨L, hL_nn, hL_ball⟩ := (isLipschitzOnBounded_iff.mp hLip) R
  let K : ℝ := 1 + δ * Real.sqrt (ε t₀) + L + ε t₀
  have hε0_pos : 0 < ε t₀ := hε.pos le_rfl
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun t ht p q ↦ ?_⟩
  have hε_le : ε t ≤ ε t₀ := hε.antitoneOn self_mem_Ici ht.1 ht.1
  have hε_nn : 0 ≤ ε t := (hε.pos ht.1).le
  have hsqrt_le : Real.sqrt (ε t) ≤ Real.sqrt (ε t₀) := Real.sqrt_le_sqrt hε_le
  set px := TauCeti.projClosedBall (0 : H) R p.1
  set qx := TauCeti.projClosedBall (0 : H) R q.1
  set pv := TauCeti.projClosedBall (0 : H) R p.2
  set qv := TauCeti.projClosedBall (0 : H) R q.2
  have hpx_mem : px ∈ closedBall (0 : H) R := TauCeti.mem_closedBall_projClosedBall hR p.1
  have hqx_mem : qx ∈ closedBall (0 : H) R := TauCeti.mem_closedBall_projClosedBall hR q.1
  have hpq1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖
  have hpq2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖
  have hdx : ‖px - qx‖ ≤ ‖p - q‖ :=
    (TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : H) hR p.1 q.1).trans hpq1
  have hdv : ‖pv - qv‖ ≤ ‖p - q‖ :=
    (TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : H) hR p.2 q.2).trans hpq2
  have hfst_le : ‖pv - qv‖ ≤ K * ‖p - q‖ := by
    have h1K : (1 : ℝ) ≤ K := by
      dsimp only [K]
      linarith [mul_nonneg hδ (Real.sqrt_nonneg (ε t₀))]
    calc ‖pv - qv‖
        ≤ 1 * ‖p - q‖ := by simpa only [one_mul] using hdv
      _ ≤ K * ‖p - q‖ := mul_le_mul_of_nonneg_right h1K (norm_nonneg _)
  have hsnd_eq :
      (-(δ * Real.sqrt (ε t)) • pv - gradient f px - ε t • px) -
        (-(δ * Real.sqrt (ε t)) • qv - gradient f qx - ε t • qx) =
      -(δ * Real.sqrt (ε t)) • (pv - qv) - (gradient f px - gradient f qx) -
        ε t • (px - qx) := by module
  have hdamp_le : ‖-(δ * Real.sqrt (ε t)) • (pv - qv)‖ ≤
      δ * Real.sqrt (ε t₀) * ‖p - q‖ := by
    rw [neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hδ (Real.sqrt_nonneg _))]
    calc δ * Real.sqrt (ε t) * ‖pv - qv‖
        ≤ δ * Real.sqrt (ε t₀) * ‖pv - qv‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hδ) (norm_nonneg _)
      _ ≤ δ * Real.sqrt (ε t₀) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_left hdv (mul_nonneg hδ (Real.sqrt_nonneg _))
  have hgrad_le : ‖gradient f px - gradient f qx‖ ≤ L * ‖p - q‖ :=
    (hL_ball px hpx_mem qx hqx_mem).trans (mul_le_mul_of_nonneg_left hdx hL_nn)
  have htik_le : ‖ε t • (px - qx)‖ ≤ ε t₀ * ‖p - q‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε_nn]
    calc ε t * ‖px - qx‖
        ≤ ε t₀ * ‖px - qx‖ := mul_le_mul_of_nonneg_right hε_le (norm_nonneg _)
      _ ≤ ε t₀ * ‖p - q‖ := mul_le_mul_of_nonneg_left hdx hε0_pos.le
  have hsnd_le :
      ‖(-(δ * Real.sqrt (ε t)) • pv - gradient f px - ε t • px) -
        (-(δ * Real.sqrt (ε t)) • qv - gradient f qx - ε t • qx)‖ ≤ K * ‖p - q‖ := by
    rw [hsnd_eq]
    have htri1 := norm_sub_le
      (-(δ * Real.sqrt (ε t)) • (pv - qv) - (gradient f px - gradient f qx))
      (ε t • (px - qx))
    have htri2 := norm_sub_le (-(δ * Real.sqrt (ε t)) • (pv - qv))
      (gradient f px - gradient f qx)
    have hsum : ‖-(δ * Real.sqrt (ε t)) • (pv - qv) - (gradient f px - gradient f qx) -
        ε t • (px - qx)‖ ≤
        (δ * Real.sqrt (ε t₀) + L + ε t₀) * ‖p - q‖ := by
      linarith
    have hsubK : δ * Real.sqrt (ε t₀) + L + ε t₀ ≤ K := by dsimp only [K]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hsubK (norm_nonneg _))
  rw [Prod.norm_def]
  exact max_le hfst_le hsnd_le

private lemma continuous_gradient_of_contDiff {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcont_dual : Continuous (fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp hcont_fderiv
  refine hcont_dual.congr fun x ↦ ?_
  rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x), LinearIsometryEquiv.symm_apply_apply]

private lemma eqOn_Icc_of_trigsSol {f : H → ℝ} {ε : ℝ → ℝ} {δ t₀ T : ℝ}
    {x₁ x₁' x₁'' x₂ x₂' x₂'' : ℝ → H}
    (hf : ContDiff ℝ 1 f) (hLip : IsLipschitzOnBounded (gradient f))
    (hε : IsTikhonovSchedule ε t₀) (hδ : 0 ≤ δ) (hT : t₀ ≤ T)
    (h1_x : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x₁ (x₁' t) (Set.Icc t₀ T) t)
    (h1_v : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x₁' (x₁'' t) (Set.Icc t₀ T) t)
    (h1_ode : ∀ t ∈ Set.Icc t₀ T,
      x₁'' t + (δ * Real.sqrt (ε t)) • x₁' t + gradient f (x₁ t) + ε t • x₁ t = 0)
    (h2_x : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x₂ (x₂' t) (Set.Icc t₀ T) t)
    (h2_v : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x₂' (x₂'' t) (Set.Icc t₀ T) t)
    (h2_ode : ∀ t ∈ Set.Icc t₀ T,
      x₂'' t + (δ * Real.sqrt (ε t)) • x₂' t + gradient f (x₂ t) + ε t • x₂ t = 0)
    (hx₀ : x₁ t₀ = x₂ t₀) (hv₀ : x₁' t₀ = x₂' t₀) :
    ∀ t ∈ Set.Icc t₀ T, x₁ t = x₂ t ∧ x₁' t = x₂' t := by
  let γ₁ : ℝ → H × H := fun t ↦ (x₁ t, x₁' t)
  let γ₂ : ℝ → H × H := fun t ↦ (x₂ t, x₂' t)
  have hx₁_cont : ContinuousOn x₁ (Set.Icc t₀ T) := fun t ht ↦ (h1_x t ht).continuousWithinAt
  have hv₁_cont : ContinuousOn x₁' (Set.Icc t₀ T) := fun t ht ↦ (h1_v t ht).continuousWithinAt
  have hx₂_cont : ContinuousOn x₂ (Set.Icc t₀ T) := fun t ht ↦ (h2_x t ht).continuousWithinAt
  have hv₂_cont : ContinuousOn x₂' (Set.Icc t₀ T) := fun t ht ↦ (h2_v t ht).continuousWithinAt
  have hγ₁_cont : ContinuousOn γ₁ (Set.Icc t₀ T) := hx₁_cont.prodMk hv₁_cont
  have hγ₂_cont : ContinuousOn γ₂ (Set.Icc t₀ T) := hx₂_cont.prodMk hv₂_cont
  have hne : (Set.Icc t₀ T).Nonempty := nonempty_Icc.mpr hT
  obtain ⟨t₁, -, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm.comp_continuousOn hγ₁_cont)
  obtain ⟨t₂, -, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm.comp_continuousOn hγ₂_cont)
  let R : ℝ := max ‖γ₁ t₁‖ ‖γ₂ t₂‖
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hF_cont := continuousOn_trigsRetractedField (δ := δ) (T := T)
    (continuous_gradient_of_contDiff hf) hε hR_nn
  obtain ⟨K, -, hF_lip⟩ := exists_lipschitz_trigsRetractedField (f := f) (δ := δ) (T := T)
    hLip hε hδ hR_nn
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, hT⟩
  have hγ₁_flow : EqOn γ₁ (ODE.nonautFlow (trigsRetractedField f ε δ R) t₀ T t₀ (γ₁ t₀))
      (Set.Icc t₀ T) := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_mem hF_cont hF_lip hγ₁_cont rfl ?_
    intro t ht
    have hnorm : ‖γ₁ t‖ ≤ R := (ht₁_max ht).trans (le_max_left _ _)
    have hx_le : ‖x₁ t‖ ≤ R := (le_max_left ‖x₁ t‖ ‖x₁' t‖).trans hnorm
    have hv_le : ‖x₁' t‖ ≤ R := (le_max_right ‖x₁ t‖ ‖x₁' t‖).trans hnorm
    rw [trigsRetractedField_of_norm_le hx_le hv_le, ← trigsAccel_eq_of_ode (h1_ode t ht)]
    exact (h1_x t ht).prodMk (h1_v t ht)
  have hγ₂_flow : EqOn γ₂ (ODE.nonautFlow (trigsRetractedField f ε δ R) t₀ T t₀ (γ₁ t₀))
      (Set.Icc t₀ T) := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_mem hF_cont hF_lip hγ₂_cont
      (Prod.ext hx₀.symm hv₀.symm) ?_
    intro t ht
    have hnorm : ‖γ₂ t‖ ≤ R := (ht₂_max ht).trans (le_max_right _ _)
    have hx_le : ‖x₂ t‖ ≤ R := (le_max_left ‖x₂ t‖ ‖x₂' t‖).trans hnorm
    have hv_le : ‖x₂' t‖ ≤ R := (le_max_right ‖x₂ t‖ ‖x₂' t‖).trans hnorm
    rw [trigsRetractedField_of_norm_le hx_le hv_le, ← trigsAccel_eq_of_ode (h2_ode t ht)]
    exact (h2_x t ht).prodMk (h2_v t ht)
  intro t ht
  have heq : γ₁ t = γ₂ t := (hγ₁_flow ht).trans (hγ₂_flow ht).symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- **Global uniqueness for `(TRIGS)`**: under `ContDiff ℝ 1 f`,
`IsLipschitzOnBounded (gradient f)`, `IsTikhonovSchedule ε t₀`, and `0 ≤ δ`, any two `(TRIGS)`
trajectories on `[t₀, +∞)` sharing the same initial position and velocity agree in position,
velocity, and acceleration for all `t ≥ t₀`. -/
theorem trigsSol_unique {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ}
    {x₁ x₁' x₁'' x₂ x₂' x₂'' : ℝ → H} {t₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hLip : IsLipschitzOnBounded (gradient f))
    (hε : IsTikhonovSchedule ε t₀) (hδ : 0 ≤ δ)
    (hsol₁ : IsTrigsSol f ε δ x₁ x₁' x₁'' t₀) (hsol₂ : IsTrigsSol f ε δ x₂ x₂' x₂'' t₀)
    (hx₀ : x₁ t₀ = x₂ t₀) (hv₀ : x₁' t₀ = x₂' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    x₁ t = x₂ t ∧ x₁' t = x₂' t ∧ x₁'' t = x₂'' t := by
  obtain ⟨hx_eq, hv_eq⟩ := eqOn_Icc_of_trigsSol hf hLip hε hδ ht
    (fun s hs ↦ (hsol₁.hasDerivWithinAt hs.1).mono fun _ hu ↦ hu.1)
    (fun s hs ↦ (hsol₁.hasDerivWithinAt' hs.1).mono fun _ hu ↦ hu.1)
    (fun s hs ↦ hsol₁.ode_eq hs.1)
    (fun s hs ↦ (hsol₂.hasDerivWithinAt hs.1).mono fun _ hu ↦ hu.1)
    (fun s hs ↦ (hsol₂.hasDerivWithinAt' hs.1).mono fun _ hu ↦ hu.1)
    (fun s hs ↦ hsol₂.ode_eq hs.1)
    hx₀ hv₀ t ⟨ht, le_rfl⟩
  refine ⟨hx_eq, hv_eq, ?_⟩
  rw [trigsAccel_eq_of_ode (hsol₁.ode_eq ht), trigsAccel_eq_of_ode (hsol₂.ode_eq ht),
    hx_eq, hv_eq]

private lemma norm_velocity_le_of_globalEnergy_le {f : H → ℝ} {ε : ℝ → ℝ} {t₀ t W₀ : ℝ}
    (hf : IsConvexC1Min f) (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t) {x v : H}
    (hW : 1 / 2 * ‖v‖ ^ 2 + f x + ε t / 2 * ‖x‖ ^ 2 ≤ W₀) :
    ‖v‖ ≤ Real.sqrt (2 * max (W₀ - f (trigsMinNorm f)) 0) := by
  have hmin : f (trigsMinNorm f) ≤ f x := isMinOn_trigsMinNorm hf (Set.mem_univ x)
  have hreg_nn : 0 ≤ ε t / 2 * ‖x‖ ^ 2 :=
    mul_nonneg (div_nonneg (hε.pos ht).le (by norm_num)) (sq_nonneg _)
  have hm : W₀ - f (trigsMinNorm f) ≤ max (W₀ - f (trigsMinNorm f)) 0 := le_max_left _ _
  have hsq : ‖v‖ ^ 2 ≤ 2 * max (W₀ - f (trigsMinNorm f)) 0 := by linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma exists_trigsSol_on_Icc {f : H → ℝ} {ε : ℝ → ℝ} {δ t₀ T : ℝ}
    (hf : IsConvexC1Min f) (hLip : IsLipschitzOnBounded (gradient f))
    (hε : IsTikhonovSchedule ε t₀) (hδ : 0 < δ) (hT : t₀ < T) (x₀ v₀ : H) :
    ∃ x x' x'' : ℝ → H,
      x t₀ = x₀ ∧ x' t₀ = v₀ ∧
      (∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (x' t) (Set.Icc t₀ T) t) ∧
      (∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x' (x'' t) (Set.Icc t₀ T) t) ∧
      (∀ t ∈ Set.Icc t₀ T,
        x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0) := by
  let W₀ : ℝ := 1 / 2 * ‖v₀‖ ^ 2 + f x₀ + ε t₀ / 2 * ‖x₀‖ ^ 2
  let Rv : ℝ := Real.sqrt (2 * max (W₀ - f (trigsMinNorm f)) 0) + 1
  let Rx : ℝ := ‖x₀‖ + (T - t₀) * Rv + 1
  let R : ℝ := max Rx Rv + 1
  have hRv_pos : 0 < Rv := by
    dsimp only [Rv]
    linarith [Real.sqrt_nonneg (2 * max (W₀ - f (trigsMinNorm f)) 0)]
  have hRx_gt_x₀ : ‖x₀‖ < Rx := by
    dsimp only [Rx]
    linarith [mul_pos (sub_pos.mpr hT) hRv_pos]
  have hR_gt_Rx : Rx < R := by dsimp only [R]; linarith [le_max_left Rx Rv]
  have hR_gt_Rv : Rv < R := by dsimp only [R]; linarith [le_max_right Rx Rv]
  have hR_nn : 0 ≤ R := le_of_lt (hRv_pos.trans hR_gt_Rv)
  have hv₀_le : ‖v₀‖ ≤ Rv - 1 := by
    have hv₀_rt := norm_velocity_le_of_globalEnergy_le hf hε le_rfl (le_rfl : W₀ ≤ W₀)
    dsimp only [Rv]
    linarith
  let F_R := trigsRetractedField f ε δ R
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, hT.le⟩
  have hF_cont := continuousOn_trigsRetractedField (δ := δ) (T := T) hLip.continuous hε hR_nn
  obtain ⟨K, -, hF_lip⟩ := exists_lipschitz_trigsRetractedField (f := f) (δ := δ) (T := T)
    hLip hε hδ.le hR_nn
  let γ : ℝ → H × H := ODE.nonautFlow F_R t₀ T t₀ (x₀, v₀)
  let u : ℝ → H := fun t ↦ (γ t).1
  let v : ℝ → H := fun t ↦ (γ t).2
  have hγ_init : γ t₀ = (x₀, v₀) := ODE.nonautFlow_init F_R ht₀_mem (x₀, v₀)
  have hu_init : u t₀ = x₀ := congrArg Prod.fst hγ_init
  have hv_init : v t₀ = v₀ := congrArg Prod.snd hγ_init
  have hγ_cont : ContinuousOn γ (Set.Icc t₀ T) :=
    ODE.continuousOn_nonautFlow ht₀_mem hF_cont hF_lip (x₀, v₀)
  have hu_cont : ContinuousOn u (Set.Icc t₀ T) := continuous_fst.comp_continuousOn hγ_cont
  have hv_cont : ContinuousOn v (Set.Icc t₀ T) := continuous_snd.comp_continuousOn hγ_cont
  have hγ_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt γ (F_R t (γ t)) (Set.Icc t₀ T) t :=
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀_mem hF_cont hF_lip (x₀, v₀) ht
  have hu_deriv_proj : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt u (TauCeti.projClosedBall (0 : H) R (v t)) (Set.Icc t₀ T) t := by
    intro t ht
    have hd := (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hγ_deriv t ht)
    exact hd
  have hv_deriv_proj : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt v
        (-(δ * Real.sqrt (ε t)) • TauCeti.projClosedBall (0 : H) R (v t) -
          gradient f (TauCeti.projClosedBall (0 : H) R (u t)) -
          ε t • TauCeti.projClosedBall (0 : H) R (u t))
        (Set.Icc t₀ T) t := by
    intro t ht
    have hd := (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hγ_deriv t ht)
    exact hd
  have htrap : ∀ t ∈ Set.Icc t₀ T, ‖u t‖ < R ∧ ‖v t‖ < R := by
    let S_exit : Set ℝ := {t ∈ Set.Icc t₀ T | R ≤ ‖u t‖ ∨ R ≤ ‖v t‖}
    by_cases hne : S_exit.Nonempty
    · exfalso
      have hS_comp : IsCompact S_exit :=
        IsCompact.of_isClosed_subset isCompact_Icc (closed_exitSet_Icc hu_cont hv_cont)
          (fun t ht ↦ ht.1)
      let s : ℝ := sInf S_exit
      have hs_mem : s ∈ S_exit := hS_comp.sInf_mem hne
      have hs_Icc : s ∈ Set.Icc t₀ T := hs_mem.1
      have ht₀_not : t₀ ∉ S_exit := by
        intro ht₀S
        rcases ht₀S.2 with hu₀R | hv₀R
        · rw [hu_init] at hu₀R
          linarith [hRx_gt_x₀.trans hR_gt_Rx]
        · rw [hv_init] at hv₀R
          linarith
      have hs_gt : t₀ < s := lt_of_le_of_ne hs_Icc.1 fun heq ↦ ht₀_not (heq ▸ hs_mem)
      have hlt_before : ∀ t ∈ Set.Ico t₀ s, ‖u t‖ < R ∧ ‖v t‖ < R := by
        intro t ht
        by_contra hnot
        push Not at hnot
        have htS : t ∈ S_exit := by
          refine ⟨⟨ht.1, ht.2.le.trans hs_Icc.2⟩, ?_⟩
          by_cases hu_lt : ‖u t‖ < R
          · exact Or.inr (hnot hu_lt)
          · exact Or.inl (not_lt.mp hu_lt)
        linarith [csInf_le hS_comp.bddBelow htS, ht.2]
      have hsub_s : Set.Icc t₀ s ⊆ Set.Icc t₀ T := fun r hr ↦ ⟨hr.1, hr.2.trans hs_Icc.2⟩
      have hle_upto := norm_le_on_Icc_of_lt_on_Ico hu_cont hv_cont hs_gt hs_Icc.2 hlt_before
      let a_s : ℝ → H := fun t ↦ trigsAccel f ε δ t (u t) (v t)
      have hu_s : ∀ t ∈ Set.Icc t₀ s, HasDerivWithinAt u (v t) (Set.Icc t₀ s) t := by
        intro t ht
        have hv_proj : TauCeti.projClosedBall (0 : H) R (v t) = v t :=
          TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (hle_upto t ht).2)
        have hd := (hu_deriv_proj t (hsub_s ht)).mono hsub_s
        rwa [hv_proj] at hd
      have hv_s : ∀ t ∈ Set.Icc t₀ s, HasDerivWithinAt v (a_s t) (Set.Icc t₀ s) t := by
        intro t ht
        have hu_proj : TauCeti.projClosedBall (0 : H) R (u t) = u t :=
          TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (hle_upto t ht).1)
        have hv_proj : TauCeti.projClosedBall (0 : H) R (v t) = v t :=
          TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (hle_upto t ht).2)
        have hd := (hv_deriv_proj t (hsub_s ht)).mono hsub_s
        rwa [hu_proj, hv_proj] at hd
      have hode_s : ∀ t ∈ Set.Icc t₀ s,
          a_s t + (δ * Real.sqrt (ε t)) • v t + gradient f (u t) + ε t • u t = 0 :=
        fun t _ ↦ ode_of_eq_trigsAccel rfl
      have hW_anti := antitoneOn_globalEnergy_Icc hf.contDiff hε hδ.le hu_s hv_s hode_s
      have hW_t₀ : trigsGlobalEnergy f ε u v t₀ = W₀ := by
        simp only [trigsGlobalEnergy_apply, hu_init, hv_init, W₀]
      have hv_bound_s : ∀ t ∈ Set.Icc t₀ s, ‖v t‖ ≤ Rv - 1 := by
        intro t ht
        have hWt : trigsGlobalEnergy f ε u v t ≤ W₀ := by
          rw [← hW_t₀]
          exact hW_anti ⟨le_rfl, hs_gt.le⟩ ht ht.1
        rw [trigsGlobalEnergy_apply] at hWt
        have hv_rt := norm_velocity_le_of_globalEnergy_le hf hε ht.1 hWt
        dsimp only [Rv]
        linarith
      have hu_disp : ‖u s - u t₀‖ ≤ (Rv - 1) * (s - t₀) :=
        norm_image_sub_le_of_norm_deriv_le_segment' hu_s
          (fun t ht ↦ hv_bound_s t (Ico_subset_Icc_self ht)) s ⟨hs_gt.le, le_rfl⟩
      have hu_s_lt : ‖u s‖ < R := by
        have htri : ‖u s‖ ≤ ‖u t₀‖ + ‖u s - u t₀‖ := by
          simpa only [add_sub_cancel] using norm_add_le (u t₀) (u s - u t₀)
        rw [hu_init] at htri hu_disp
        have hstep1 : (Rv - 1) * (s - t₀) ≤ Rv * (s - t₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hs_gt.le)
        have hstep2 : Rv * (s - t₀) ≤ (T - t₀) * Rv := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hs_Icc.2 t₀) hRv_pos.le
        dsimp only [Rx] at hR_gt_Rx
        linarith
      have hv_s_lt : ‖v s‖ < R := by linarith [hv_bound_s s ⟨hs_gt.le, le_rfl⟩]
      rcases hs_mem.2 with huR | hvR <;> linarith
    · intro t ht
      by_contra hnot
      push Not at hnot
      apply hne
      refine ⟨t, ht, ?_⟩
      by_cases hu_lt : ‖u t‖ < R
      · exact Or.inr (hnot hu_lt)
      · exact Or.inl (not_lt.mp hu_lt)
  refine ⟨u, v, fun t ↦ trigsAccel f ε δ t (u t) (v t), hu_init, hv_init, ?_, ?_, ?_⟩
  · intro t ht
    have hv_proj : TauCeti.projClosedBall (0 : H) R (v t) = v t :=
      TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (htrap t ht).2.le)
    have hd := hu_deriv_proj t ht
    rwa [hv_proj] at hd
  · intro t ht
    have hu_proj : TauCeti.projClosedBall (0 : H) R (u t) = u t :=
      TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (htrap t ht).1.le)
    have hv_proj : TauCeti.projClosedBall (0 : H) R (v t) = v t :=
      TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using (htrap t ht).2.le)
    have hd := hv_deriv_proj t ht
    rwa [hu_proj, hv_proj] at hd
  · exact fun t _ ↦ ode_of_eq_trigsAccel rfl

/-- **Global existence, uniqueness, and energy dissipation for `(TRIGS)`**: under
`IsConvexC1Min f`, `IsLipschitzOnBounded (gradient f)`, `IsTikhonovSchedule ε t₀`, and `0 < δ`,
every initial state `(x₀, v₀) ∈ H × H` admits a unique global classical solution `x` on
`[t₀, +∞)` of `(TRIGS)` with `x t₀ = x₀` and `x' t₀ = v₀`, whose global energy
`trigsGlobalEnergy f ε x x'` is nonincreasing on `[t₀, +∞)` and whose viscous dissipation
`t ↦ √(ε(t)) * ‖x'(t)‖ ^ 2` is integrable on `[t₀, +∞)`. -/
theorem existsUnique_trigsSol {f : H → ℝ} {ε : ℝ → ℝ} {δ t₀ : ℝ}
    (hf : IsConvexC1Min f) (hLip : IsLipschitzOnBounded (gradient f))
    (hε : IsTikhonovSchedule ε t₀) (hδ : 0 < δ) (x₀ v₀ : H) :
    ∃ x x' x'' : ℝ → H,
      x t₀ = x₀ ∧ x' t₀ = v₀ ∧ IsTrigsSol f ε δ x x' x'' t₀ ∧
      AntitoneOn (trigsGlobalEnergy f ε x x') (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ Real.sqrt (ε t) * ‖x' t‖ ^ 2) (Set.Ici t₀) volume ∧
      (∀ y y' y'' : ℝ → H, y t₀ = x₀ → y' t₀ = v₀ → IsTrigsSol f ε δ y y' y'' t₀ →
        ∀ t ≥ t₀, y t = x t ∧ y' t = x' t ∧ y'' t = x'' t) := by
  classical
  let Tseq : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 1
  have hT_gt : ∀ n : ℕ, t₀ < Tseq n := fun n ↦ by
    dsimp only [Tseq]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hex : ∀ n : ℕ, ∃ u v a : ℝ → H,
      u t₀ = x₀ ∧ v t₀ = v₀ ∧
      (∀ t ∈ Set.Icc t₀ (Tseq n), HasDerivWithinAt u (v t) (Set.Icc t₀ (Tseq n)) t) ∧
      (∀ t ∈ Set.Icc t₀ (Tseq n), HasDerivWithinAt v (a t) (Set.Icc t₀ (Tseq n)) t) ∧
      (∀ t ∈ Set.Icc t₀ (Tseq n),
        a t + (δ * Real.sqrt (ε t)) • v t + gradient f (u t) + ε t • u t = 0) :=
    fun n ↦ exists_trigsSol_on_Icc hf hLip hε hδ (hT_gt n) x₀ v₀
  let uSeq : ℕ → ℝ → H := fun n ↦ (hex n).choose
  let vSeq : ℕ → ℝ → H := fun n ↦ (hex n).choose_spec.choose
  let aSeq : ℕ → ℝ → H := fun n ↦ (hex n).choose_spec.choose_spec.choose
  have hspec := fun n ↦ (hex n).choose_spec.choose_spec.choose_spec
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Set.Icc t₀ (Tseq m),
      uSeq m t = uSeq n t ∧ vSeq m t = vSeq n t := by
    intro m n hmn
    have hTm_le_Tn : Tseq m ≤ Tseq n := by
      dsimp only [Tseq]
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hsub : Set.Icc t₀ (Tseq m) ⊆ Set.Icc t₀ (Tseq n) :=
      fun s hs ↦ ⟨hs.1, hs.2.trans hTm_le_Tn⟩
    exact eqOn_Icc_of_trigsSol hf.contDiff hLip hε hδ.le (hT_gt m).le
      (hspec m).2.2.1 (hspec m).2.2.2.1 (hspec m).2.2.2.2
      (fun s hs ↦ ((hspec n).2.2.1 s (hsub hs)).mono hsub)
      (fun s hs ↦ ((hspec n).2.2.2.1 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hspec n).2.2.2.2 s (hsub hs))
      ((hspec m).1.trans (hspec n).1.symm)
      ((hspec m).2.1.trans (hspec n).2.1.symm)
  let idx : ℝ → ℕ := fun t ↦ ⌈max (t - t₀) 0⌉₊
  have hidx_lt : ∀ {t : ℝ} {n : ℕ}, idx t ≤ n → t < Tseq n := by
    intro t n hle
    have h1 : max (t - t₀) 0 ≤ (idx t : ℝ) := Nat.le_ceil _
    have h2 : (idx t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
    have h3 : t - t₀ ≤ max (t - t₀) 0 := le_max_left _ _
    dsimp only [Tseq]
    linarith
  have hidx_t₀ : idx t₀ = 0 := by simp [idx]
  let x : ℝ → H := fun t ↦ uSeq (idx t) t
  let x' : ℝ → H := fun t ↦ vSeq (idx t) t
  let x'' : ℝ → H := fun t ↦ trigsAccel f ε δ t (x t) (x' t)
  have hx_eq : ∀ {t : ℝ} {n : ℕ}, t₀ ≤ t → idx t ≤ n →
      x t = uSeq n t ∧ x' t = vSeq n t := by
    intro t n ht₀ hle
    have hmem : t ∈ Set.Icc t₀ (Tseq (idx t)) := ⟨ht₀, (hidx_lt le_rfl).le⟩
    exact hagree (idx t) n hle t hmem
  have hx_init : x t₀ = x₀ := by
    dsimp only [x]
    rw [hidx_t₀]
    exact (hspec 0).1
  have hv_init : x' t₀ = v₀ := by
    dsimp only [x']
    rw [hidx_t₀]
    exact (hspec 0).2.1
  have hsol : IsTrigsSol f ε δ x x' x'' t₀ := by
    refine isTrigsSol_iff.mpr ⟨?_, ?_, ?_⟩
    · intro t ht₀
      let n : ℕ := idx t
      have ht_lt : t < Tseq n := hidx_lt le_rfl
      have ht_mem : t ∈ Set.Icc t₀ (Tseq n) := ⟨ht₀, ht_lt.le⟩
      have hd_n : HasDerivWithinAt (uSeq n) (x' t) (Set.Icc t₀ (Tseq n)) t := by
        rw [(hx_eq ht₀ (le_rfl : idx t ≤ n)).2]
        exact (hspec n).2.2.1 t ht_mem
      have hd_Ici : HasDerivWithinAt (uSeq n) (x' t) (Set.Ici t₀) t :=
        hd_n.mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici ht_lt)
      refine hd_Ici.congr_of_eventuallyEq ?_ (hx_eq ht₀ le_rfl).1.symm
      filter_upwards [icc_mem_nhdsWithin_Ici ht_lt] with s hs
      by_cases hsn : idx s ≤ n
      · exact (hx_eq hs.1 hsn).1
      · have hns : n ≤ idx s := le_of_not_ge hsn
        exact ((hx_eq hs.1 le_rfl).1.trans (hagree n (idx s) hns s hs).1.symm)
    · intro t ht₀
      let n : ℕ := idx t
      have ht_lt : t < Tseq n := hidx_lt le_rfl
      have ht_mem : t ∈ Set.Icc t₀ (Tseq n) := ⟨ht₀, ht_lt.le⟩
      have ha_ode : aSeq n t + (δ * Real.sqrt (ε t)) • vSeq n t +
          gradient f (uSeq n t) + ε t • uSeq n t = 0 := (hspec n).2.2.2.2 t ht_mem
      have ha_eq : aSeq n t = x'' t :=
        trigsAccel_eq_of_ode ha_ode
      have hd_n : HasDerivWithinAt (vSeq n) (x'' t) (Set.Icc t₀ (Tseq n)) t := by
        rw [← ha_eq]
        exact (hspec n).2.2.2.1 t ht_mem
      have hd_Ici : HasDerivWithinAt (vSeq n) (x'' t) (Set.Ici t₀) t :=
        hd_n.mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici ht_lt)
      refine hd_Ici.congr_of_eventuallyEq ?_ (hx_eq ht₀ le_rfl).2.symm
      filter_upwards [icc_mem_nhdsWithin_Ici ht_lt] with s hs
      by_cases hsn : idx s ≤ n
      · exact (hx_eq hs.1 hsn).2
      · have hns : n ≤ idx s := le_of_not_ge hsn
        exact ((hx_eq hs.1 le_rfl).2.trans (hagree n (idx s) hns s hs).2.symm)
    · exact fun t _ ↦ ode_of_eq_trigsAccel rfl
  refine ⟨x, x', x'', hx_init, hv_init, hsol,
    antitoneOn_trigsGlobalEnergy hf.contDiff hε hδ.le hsol,
    integrableOn_sqrt_eps_mul_norm_sq hf hε hδ hsol, ?_⟩
  intro y y' y'' hy₀ hy'₀ hysol t ht
  exact trigsSol_unique hf.contDiff hLip hε hδ.le hysol hsol
    (hy₀.trans hx_init.symm) (hy'₀.trans hv_init.symm) ht

end WellPosedness

/-! ### 3. Concrete real witness -/

section ConcreteWitness

/-- Explicit well-posedness witness on `ℝ`: for `f(x) = (x - 1) ^ 2 / 2`, `ε(t) = 1 / t`,
`δ = 1`, `t₀ = 1`, and initial state `(0, 0)`, there exists a unique global `(TRIGS)` trajectory
on `[1, +∞)` with nonincreasing global energy and integrable viscous dissipation. -/
theorem exists_trigsSol_half_sq_sub_one_real :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
    let ε : ℝ → ℝ := fun t ↦ 1 / t
    ∃ x x' x'' : ℝ → ℝ,
      x 1 = 0 ∧ x' 1 = 0 ∧ IsTrigsSol f ε 1 x x' x'' 1 ∧
      AntitoneOn (trigsGlobalEnergy f ε x x') (Set.Ici 1) ∧
      IntegrableOn (fun t ↦ Real.sqrt (ε t) * ‖x' t‖ ^ 2) (Set.Ici 1) volume ∧
      (∀ y y' y'' : ℝ → ℝ, y 1 = 0 → y' 1 = 0 → IsTrigsSol f ε 1 y y' y'' 1 →
        ∀ t ≥ 1, y t = x t ∧ y' t = x' t ∧ y'' t = x'' t) := by
  have hf_eq : (fun x : ℝ ↦ (x - 1) ^ 2 / 2) = fun x : ℝ ↦ 1 / 2 * (x - 1) ^ 2 := by
    ext x
    ring
  have hε_eq : (fun t : ℝ ↦ 1 / t) = fun t : ℝ ↦ t ^ (-(1 : ℝ)) := by
    ext t
    rw [one_div, Real.rpow_neg_one]
  have hf : IsConvexC1Min (fun x : ℝ ↦ (x - 1) ^ 2 / 2) := by
    rw [hf_eq]
    exact isConvexC1Min_half_sq_sub_one_real
  have hLip : IsLipschitzOnBounded (gradient (fun x : ℝ ↦ (x - 1) ^ 2 / 2)) := by
    rw [hf_eq]
    exact isLipschitzOnBounded_grad_half_sq_sub_one_real
  have hε : IsTikhonovSchedule (fun t : ℝ ↦ 1 / t) 1 := by
    rw [hε_eq]
    exact isTikhonovSchedule_rpow_neg zero_lt_one zero_lt_one
  exact existsUnique_trigsSol hf hLip hε zero_lt_one 0 0

end ConcreteWitness

end Papers.arxiv_2108_00203

end
