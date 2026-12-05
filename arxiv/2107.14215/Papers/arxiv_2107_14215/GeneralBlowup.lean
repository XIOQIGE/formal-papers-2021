module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Pan Shi, Julian Adamek,
   Martin Kunz, Peter Wittwer, "A new nonlinear instability for scalar fields", arXiv:2107.14215
   (v2), https://arxiv.org/abs/2107.14215, DOI: https://doi.org/10.1103/PhysRevD.105.L021304.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14215.BlowupAndAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General-Initial-Data Blow-Up, Separatrix Dichotomy, and Signed-Coupling Extrema

This module completes the characterization of general initial data for the curvature ODE
$\kappa''(\tau) = 4 \kappa(\tau)^2$ (`Blowup-PRL/main.tex:276`), proves the $-1/3$ power-law scaling
of `` (`Blowup-PRL/main.tex:307`), verifies exact cancellation of the $O(r^2)$
and $O(r^4)$ PDE residuals in the repaired higher-order radial expansion
(`Blowup-PRL/main.tex:313-321`), and instantiates finite-time blow-up at local minima ($\alpha > 0$)
versus local maxima ($\alpha < 0$) in $(3+1)$ dimensions (`Blowup-PRL/main.tex:256-262`).

## Main declarations

* `Papers.arxiv_2107_14215.cosmologicalBlowupTime_mul_const`: exact $\kappa'(0)^{-1/3}$ scaling
  law for `` (`Blowup-PRL/main.tex:307`).
* `Papers.arxiv_2107_14215.quarticRadialExpansion_repaired_residual`: exact cancellation of the
  $O(r^2)$ and $O(r^4)$ residuals for the repaired radial expansion
  (`Blowup-PRL/main.tex:313-321`, `README.md` `## Formalization Notes`).
* `Papers.arxiv_2107_14215.not_exists_global_solution_curvatureODE_of_ne_zero` and
  `Papers.arxiv_2107_14215.not_exists_forward_global_solution_curvatureODE`: non-existence of
  global-in-time $C^2$ solutions on $\mathbb{R}$ for all $(\kappa(0), \kappa'(0)) \ne (0, 0)$, and
  on $[0, \infty)$ away from the exact escape separatrix (`Blowup-PRL/main.tex:276`).
* `Papers.arxiv_2107_14215.separatrix_blowupCurvatureProfile`: verification that
  $\kappa(\tau) = \frac{3}{2(\tau + T_0)^2}$ ($T_0 > 0$) realizes the unique forward-global escape
  separatrix $\kappa'(0) = -\sqrt{\frac{8}{3} \kappa(0)^3}$ with $\kappa(\tau) \to 0$ as
  $\tau \to +\infty$ (`Blowup-PRL/main.tex:276, 299-302`).
* `Papers.arxiv_2107_14215.exists_threeDim_sphericallySymmetric_blowup_solution_of_alpha_ne_zero`:
  $(3+1)$-dimensional blow-up for arbitrary $\alpha \ne 0$ at a strict local minimum ($\alpha > 0$)
  versus strict local maximum ($\alpha < 0$) (`Blowup-PRL/main.tex:256-262`).
* `Papers.arxiv_2107_14215.sphericallySymmetric_blowup_critical_point_persistence`: joint
  non-vacuity instantiation of `spatialGradient_eq_zero_of_initial_critical_point` and
  `eq_zero_at_initial_critical_point` on the non-degenerate finite-time blow-up profile
  $\Pi(\tau, x) = \frac{3}{2\alpha(\tau - \tau_b)^2} \|x - x_*\|^2$ on $(-\infty, \tau_b) \times
  \mathbb{R}^d$ (`Blowup-PRL/main.tex:251-252, 306`, Footnote 2).

## Source correspondence

* Section "Mathematical results" (``, `Blowup-PRL/main.tex:256-325`):
  * Critical-point persistence on finite-time blow-up (``,
    `Blowup-PRL/main.tex:251-252, 306`, Footnote 2) ->
    `sphericallySymmetric_blowup_critical_point_persistence`
  * Local minima vs. local maxima for $\alpha > 0$ vs. $\alpha < 0$
    (`Blowup-PRL/main.tex:256-262`) ->
    `exists_threeDim_sphericallySymmetric_blowup_solution_of_alpha_ne_zero`
  * General initial conditions on the potential $V(x) = -\frac{4}{3} x^3$
    (`Blowup-PRL/main.tex:276`) -> `not_exists_global_solution_curvatureODE_of_ne_zero`,
    `not_exists_forward_global_solution_curvatureODE`, `separatrix_blowupCurvatureProfile`
  * $\kappa'(0)^{-1/3}$ scaling (`Blowup-PRL/main.tex:307`) -> `cosmologicalBlowupTime_mul_const`
  * Repaired radial expansion residual (`Blowup-PRL/main.tex:313-321`) ->
    `quarticRadialExpansion_repaired_residual`
-/

public section

namespace Papers.arxiv_2107_14215

open MeasureTheory Set Filter
open scoped ContDiff Real Topology

/-! ### Power-Law Scaling and Higher-Order Residual Cancellation -/

/-- Exact power-law scaling $\tau_b(c \, \kappa'(0)) = c^{-1/3} \tau_b(\kappa'(0))$ for $c > 0$
and $\kappa'(0) > 0$ (``, `Blowup-PRL/main.tex:307`). -/
theorem cosmologicalBlowupTime_mul_const {c dκ0 : ℝ} (hc : 0 < c) (hd : 0 < dκ0) :
    cosmologicalBlowupTime (c * dκ0) = c ^ (-(1 / 3 : ℝ)) * cosmologicalBlowupTime dκ0 := by
  rw [cosmologicalBlowupTime_def, cosmologicalBlowupTime_def]
  have h1 : 1 / (c * dκ0) = (1 / c) * (1 / dκ0) := by
    rw [one_div, mul_inv, ← one_div, ← one_div]
  rw [h1, Real.mul_rpow (by positivity) (by positivity),
    show (1 / c) ^ (1 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ)) by
      rw [one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]]
  ring

/-- **Exact $O(r^2)$ and $O(r^4)$ cancellation (`Blowup-PRL/main.tex:313-321`,
`README.md` `## Formalization Notes`)**:
plugging the repaired profiles $b(\tau) = \frac{3}{(\tau - \tau_b)^2}$ and
$d(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta + 2}}$ into the quartic radial expansion
$\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!}$ eliminates the $O(r^2)$ and
$O(r^4)$ PDE residuals identically on $(-\infty, \tau_b)$, leaving purely
$\partial_\tau^2 \pi(\tau, r) - (\partial_r \pi(\tau, r))^2 = -\frac{1}{36} d(\tau)^2 r^6$. -/
theorem quarticRadialExpansion_repaired_residual (c4 τb : ℝ) {τ : ℝ} (hτ : τ < τb) (r : ℝ) :
    secondTimeDeriv
          (quarticRadialExpansion (leadingQuadraticCoeff τb) (quarticCoeffProfile c4 τb)) τ r -
        radialDeriv
          (quarticRadialExpansion (leadingQuadraticCoeff τb) (quarticCoeffProfile c4 τb)) τ r ^ 2 =
      -(1 / 36 : ℝ) * quarticCoeffProfile c4 τb τ ^ 2 * r ^ 6 := by
  let b := leadingQuadraticCoeff τb
  let d := quarticCoeffProfile c4 τb
  let p : ℝ := 2 * criticalExponentBeta + 2
  have hb1 : DifferentiableOn ℝ b (Iio τb) := by
    intro t (ht : t < τb)
    have hfun : b = fun s : ℝ ↦ 3 / (s - τb) ^ 2 := funext (leadingQuadraticCoeff_apply τb)
    rw [hfun]
    have hsub : t - τb ≠ 0 := sub_ne_zero.mpr ht.ne
    exact ((differentiableAt_const (3 : ℝ)).div ((differentiableAt_id.sub_const τb).pow 2)
      (pow_ne_zero 2 hsub)).differentiableWithinAt
  have hb2 : DifferentiableOn ℝ (deriv b) (Iio τb) := by
    intro t (ht : t < τb)
    have hbe : deriv b =ᶠ[𝓝 t] fun s : ℝ ↦ -6 / (s - τb) ^ 3 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < τb)
      have hsub : s - τb ≠ 0 := sub_ne_zero.mpr hs.ne
      have hfun : b = fun u : ℝ ↦ 3 / (u - τb) ^ 2 := funext (leadingQuadraticCoeff_apply τb)
      rw [hfun]
      have h1 : HasDerivAt (fun u : ℝ ↦ u - τb) 1 s := (hasDerivAt_id s).sub_const τb
      have h2 : HasDerivAt (fun u : ℝ ↦ (u - τb) ^ 2) (2 * (s - τb) ^ (2 - 1) * 1) s := h1.pow 2
      have h3 : HasDerivAt (fun u : ℝ ↦ 3 / (u - τb) ^ 2)
          ((0 * (s - τb) ^ 2 - 3 * (2 * (s - τb) ^ (2 - 1) * 1)) / ((s - τb) ^ 2) ^ 2) s :=
        (hasDerivAt_const s (3 : ℝ)).div h2 (pow_ne_zero 2 hsub)
      rw [h3.deriv]
      field_simp [hsub]
      ring
    have hsub : t - τb ≠ 0 := sub_ne_zero.mpr ht.ne
    have hd : DifferentiableAt ℝ (fun s : ℝ ↦ -6 / (s - τb) ^ 3) t :=
      (differentiableAt_const (-6 : ℝ)).div ((differentiableAt_id.sub_const τb).pow 3)
        (pow_ne_zero 3 hsub)
    exact (hd.congr_of_eventuallyEq hbe).differentiableWithinAt
  have hd1 : DifferentiableOn ℝ d (Iio τb) := by
    intro t (ht : t < τb)
    have hfun : d = fun s : ℝ ↦ c4 / (τb - s) ^ p := funext (quarticCoeffProfile_apply c4 τb)
    rw [hfun]
    have hpos : 0 < τb - t := sub_pos.mpr ht
    have hd_at : DifferentiableAt ℝ (fun s : ℝ ↦ (τb - s) ^ p) t :=
      ((differentiableAt_const _).sub differentiableAt_id).rpow_const (Or.inl hpos.ne')
    exact ((differentiableAt_const _).div hd_at
      (Real.rpow_pos_of_pos hpos p).ne').differentiableWithinAt
  have hd2 : DifferentiableOn ℝ (deriv d) (Iio τb) := by
    intro t (ht : t < τb)
    have hde : deriv d =ᶠ[𝓝 t] fun s : ℝ ↦ p * c4 * (τb - s) ^ (-p - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < τb)
      have hpos : 0 < τb - s := sub_pos.mpr hs
      have hfun : d =ᶠ[𝓝 s] fun u : ℝ ↦ c4 * (τb - u) ^ (-p) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with u (hu : u < τb)
        dsimp [d]
        rw [quarticCoeffProfile_apply, Real.rpow_neg (sub_pos.mpr hu).le, div_eq_mul_inv]
      have hsub : HasDerivAt (fun u : ℝ ↦ τb - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub τb
      have hrp := (hsub.rpow_const (p := -p) (Or.inl hpos.ne')).const_mul c4
      have hrp' : HasDerivAt d (p * c4 * (τb - s) ^ (-p - 1)) s :=
        (hrp.congr_of_eventuallyEq hfun).congr_deriv (by ring)
      exact hrp'.deriv
    have hpos : 0 < τb - t := sub_pos.mpr ht
    have hd_at : DifferentiableAt ℝ (fun s : ℝ ↦ p * c4 * (τb - s) ^ (-p - 1)) t :=
      (((differentiableAt_const _).sub differentiableAt_id).rpow_const
        (Or.inl hpos.ne')).const_mul (p * c4)
    exact (hd_at.congr_of_eventuallyEq hde).differentiableWithinAt
  have hres := quarticRadialExpansion_pde_residual isOpen_Iio hb1 hb2 hd1 hd2 hτ r
  have hbo : iteratedDeriv 2 b τ - 2 * b τ ^ 2 = 0 :=
    sub_eq_zero.mpr (leadingQuadraticCoeff_satisfies_ode hτ.ne)
  have hdo : iteratedDeriv 2 d τ - 8 * b τ * d τ = 0 :=
    sub_eq_zero.mpr (quarticCoeffProfile_satisfies_ode c4 τb hτ)
  rw [hres, hbo, hdo]
  ring

/-! ### Blow-Up for General Initial Data (`Blowup-PRL/main.tex:276`) and Escape Separatrix -/

/-- Conservation of mechanical energy on $[a, \infty)$ for any $C^2$ solution of
$\kappa'' = 4 \kappa^2$ on $[a, \infty)$. -/
private lemma curvature_energy_const_on_Ici {κ : ℝ → ℝ} {a t : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ici a ⊆ U) (hODE : SatisfiesCurvatureODEOn κ (Ici a))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (ht : a ≤ t) :
    curvatureMechanicalEnergy κ t = curvatureMechanicalEnergy κ a := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · have hEcont : ContinuousOn (curvatureMechanicalEnergy κ) (Ici a) := by
      have hfun : curvatureMechanicalEnergy κ =
          fun s : ℝ ↦ 1 / 2 * deriv κ s ^ 2 - 4 / 3 * κ s ^ 3 :=
        funext (curvatureMechanicalEnergy_apply κ)
      rw [hfun]
      exact (continuousOn_const.mul ((hdiff2.mono hsub).continuousOn.pow 2)).sub
        (continuousOn_const.mul ((hdiff1.mono hsub).continuousOn.pow 3))
    have hconst : ∀ ε : ℝ, a < ε → ε ≤ t →
        curvatureMechanicalEnergy κ t = curvatureMechanicalEnergy κ ε := by
      intro ε hε htε
      have hODE_open : SatisfiesCurvatureODEOn κ (Ioi a) :=
        (satisfiesCurvatureODEOn_iff _ _).mpr fun s (hs : a < s) ↦
          (satisfiesCurvatureODEOn_iff _ _).mp hODE s hs.le
      have hsub_ioi : Ioi a ⊆ U := Ioi_subset_Ici_self.trans hsub
      have hEdiff : DifferentiableOn ℝ (curvatureMechanicalEnergy κ) (Ioi a) := by
        have hfun : curvatureMechanicalEnergy κ =
            fun s : ℝ ↦ 1 / 2 * deriv κ s ^ 2 - 4 / 3 * κ s ^ 3 :=
          funext (curvatureMechanicalEnergy_apply κ)
        rw [hfun]
        intro s hs
        have h1 : DifferentiableAt ℝ κ s := hdiff1.differentiableAt (hU.mem_nhds (hsub_ioi hs))
        have h2 : DifferentiableAt ℝ (deriv κ) s :=
          hdiff2.differentiableAt (hU.mem_nhds (hsub_ioi hs))
        exact (((h2.pow 2).const_mul (1 / 2 : ℝ)).sub
          ((h1.pow 3).const_mul (4 / 3 : ℝ))).differentiableWithinAt
      exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected hEdiff
        (fun s hs ↦ deriv_curvatureMechanicalEnergy_eq_zero isOpen_Ioi hODE_open
          (hdiff1.mono hsub_ioi) (hdiff2.mono hsub_ioi) hs)
        hlt hε
    have htend1 : Tendsto (fun _ : ℝ ↦ curvatureMechanicalEnergy κ t) (𝓝[Ioo a t] a)
        (𝓝 (curvatureMechanicalEnergy κ t)) := tendsto_const_nhds
    have htend2 : Tendsto (curvatureMechanicalEnergy κ) (𝓝[Ioo a t] a)
        (𝓝 (curvatureMechanicalEnergy κ a)) :=
      (hEcont a le_rfl).tendsto.mono_left (nhdsWithin_mono a fun _ h ↦ h.1.le)
    have hEv : (fun _ : ℝ ↦ curvatureMechanicalEnergy κ t) =ᶠ[𝓝[Ioo a t] a]
        curvatureMechanicalEnergy κ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hconst ε hε.1 hε.2.le
    have hne : (𝓝[Ioo a t] a).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hlt]
      infer_instance
    exact tendsto_nhds_unique (htend1.congr' hEv) htend2

/-- **Forward blow-up from any positive state**: no $C^2$ solution of $\kappa'' = 4 \kappa^2$
on $[a, \infty)$ (regular on an open neighborhood $U \supseteq [a, \infty)$) can satisfy
$\kappa(a) > 0$ and $\kappa'(a) > 0$ (regardless of the sign of the energy constant $C$). -/
theorem not_exists_forward_global_solution_of_pos {κ : ℝ → ℝ} {a : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ici a ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ (Ici a))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (ha : 0 < κ a) (hda : 0 < deriv κ a) : False := by
  have hdmono : MonotoneOn (deriv κ) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (hdiff2.mono hsub).continuousOn
      (hdiff2.mono (interior_subset.trans hsub)) fun t ht ↦ ?_
    have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE t (interior_subset ht : a ≤ t)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    positivity
  have hda_le : ∀ t ≥ a, deriv κ a ≤ deriv κ t := fun t ht ↦ hdmono le_rfl ht ht
  have hlin : ∀ t ≥ a, κ a + deriv κ a * (t - a) ≤ κ t := by
    intro t ht
    have hmvt := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
      (hdiff1.mono hsub).continuousOn (hdiff1.mono (interior_subset.trans hsub))
      (fun s hs ↦ hda_le s (interior_subset hs : a ≤ s)) a le_rfl t ht ht
    linarith
  let t1 : ℝ := a + κ a / deriv κ a
  have hat1 : a ≤ t1 := by dsimp [t1]; linarith [div_pos ha hda]
  have hκ_lower : ∀ t ≥ t1, 2 * κ a ≤ κ t := by
    intro t ht
    have h1 := hlin t (hat1.trans ht)
    have h2 : deriv κ a * (κ a / deriv κ a) = κ a := mul_div_cancel₀ _ hda.ne'
    have h3 : deriv κ a * (t1 - a) ≤ deriv κ a * (t - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hda.le
    dsimp [t1] at h3
    linarith [show deriv κ a * (a + κ a / deriv κ a - a) = κ a by
      simpa [add_sub_cancel_left] using h2]
  have hdiff1_at : ∀ t ≥ a, DifferentiableAt ℝ κ t := fun t ht ↦
    hdiff1.differentiableAt (hU.mem_nhds (hsub ht))
  let h : ℝ → ℝ := fun t ↦ κ t ^ (-(1 / 2 : ℝ))
  let c : ℝ := 1 / 2 * Real.sqrt (7 / 3)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hh_diff : DifferentiableOn ℝ h (Ici t1) := fun t (ht : t1 ≤ t) ↦
    ((hdiff1_at t (hat1.trans ht)).rpow_const
      (Or.inl (by linarith [hκ_lower t ht] : κ t ≠ 0))).differentiableWithinAt
  have hh_deriv : ∀ t ∈ interior (Ici t1), deriv h t ≤ -c := by
    intro t ht
    have htt1 : t1 ≤ t := interior_subset ht
    have hκt : 0 < κ t := by linarith [hκ_lower t htt1]
    have hdκt : 0 < deriv κ t := lt_of_lt_of_le hda (hda_le t (hat1.trans htt1))
    have hE := curvature_energy_const_on_Ici hU hsub hODE hdiff1 hdiff2 (hat1.trans htt1)
    simp only [curvatureMechanicalEnergy_apply] at hE
    have hcube : κ a ^ 3 ≤ 1 / 8 * κ t ^ 3 := by
      have hle : κ a ≤ κ t / 2 := by linarith [hκ_lower t htt1]
      have hpow : κ a ^ 3 ≤ (κ t / 2) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      linarith [show (κ t / 2) ^ 3 = 1 / 8 * κ t ^ 3 by ring]
    have hsq : 7 / 3 * κ t ^ 3 ≤ deriv κ t ^ 2 := by linarith [sq_nonneg (deriv κ a)]
    have hsqrt_le : Real.sqrt (7 / 3) * κ t ^ (3 / 2 : ℝ) ≤ deriv κ t := by
      have hr : Real.sqrt (7 / 3 * κ t ^ 3) ≤ deriv κ t :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hdκt.le)
      have hpow : Real.sqrt (κ t ^ 3) = κ t ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (κ t) 3, ← Real.rpow_mul hκt.le]
        norm_num
      rwa [Real.sqrt_mul (by norm_num), hpow] at hr
    have hhas : HasDerivAt h (-(1 / 2 : ℝ) * κ t ^ (-(3 / 2 : ℝ)) * deriv κ t) t := by
      have h0 := (hdiff1_at t (hat1.trans htt1)).hasDerivAt.rpow_const
        (p := -(1 / 2 : ℝ)) (Or.inl hκt.ne')
      refine h0.congr_deriv ?_
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring]
      ring
    rw [hhas.deriv]
    have hcancel : κ t ^ (-(3 / 2 : ℝ)) * κ t ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hκt]
      norm_num
    have hprod : Real.sqrt (7 / 3) ≤ κ t ^ (-(3 / 2 : ℝ)) * deriv κ t := by
      calc
        Real.sqrt (7 / 3) = κ t ^ (-(3 / 2 : ℝ)) * (Real.sqrt (7 / 3) * κ t ^ (3 / 2 : ℝ)) := by
          rw [mul_left_comm, hcancel, mul_one]
        _ ≤ κ t ^ (-(3 / 2 : ℝ)) * deriv κ t :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hκt.le _)
    dsimp [c]
    linarith
  let t2 : ℝ := t1 + (h t1 + 1) / c
  have ht12 : t1 ≤ t2 := by
    have hht1 : 0 < h t1 := Real.rpow_pos_of_pos (by linarith [hκ_lower t1 le_rfl]) _
    dsimp [t2]
    linarith [div_pos (by linarith : 0 < h t1 + 1) hc_pos]
  have hmvt := (convex_Ici t1).image_sub_le_mul_sub_of_deriv_le hh_diff.continuousOn
    (hh_diff.mono interior_subset) hh_deriv t1 le_rfl t2 ht12 ht12
  have hht2_pos : 0 < h t2 := Real.rpow_pos_of_pos (by linarith [hκ_lower t2 ht12]) _
  have hmul : (-c) * (t2 - t1) = -(h t1 + 1) := by
    dsimp [t2]
    rw [add_sub_cancel_left]
    field_simp [hc_pos.ne']
  linarith

/-- **Global non-existence on $\mathbb{R}$ for all nontrivial initial conditions
(`Blowup-PRL/main.tex:276`)**:
no $C^2$ function $\kappa : \mathbb{R} \to \mathbb{R}$ with $(\kappa(0), \kappa'(0)) \ne (0, 0)$ can
satisfy $\kappa''(\tau) = 4 \kappa(\tau)^2$ on all of $\mathbb{R}$. -/
theorem not_exists_global_solution_curvatureODE_of_ne_zero {κ : ℝ → ℝ}
    (hODE : SatisfiesCurvatureODE κ)
    (hdiff1 : Differentiable ℝ κ) (hdiff2 : Differentiable ℝ (deriv κ))
    (hne : κ 0 ≠ 0 ∨ deriv κ 0 ≠ 0) : False := by
  have hnonneg : ∀ (f : ℝ → ℝ), SatisfiesCurvatureODE f →
      Differentiable ℝ f → Differentiable ℝ (deriv f) →
      (f 0 ≠ 0 ∨ deriv f 0 ≠ 0) → 0 ≤ deriv f 0 → False := by
    intro f hfODE hf1 hf2 hfne hfd0
    have hderiv_pos : ∃ t1 ≥ (0 : ℝ), 0 < deriv f t1 := by
      rcases eq_or_lt_of_le hfd0 with hd0 | hd0
      · have hf0 : f 0 ≠ 0 := hfne.elim id fun h ↦ absurd hd0.symm h
        have hdd0 : 0 < deriv (deriv f) 0 := by
          have h0 := (satisfiesCurvatureODE_iff f).mp hfODE 0
          rw [iteratedDeriv_succ, iteratedDeriv_one] at h0
          rw [h0]
          positivity
        have htend := (hf2 0).hasDerivAt.tendsto_slope_zero_right
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (deriv f t - deriv f 0) := by
          simpa [smul_eq_mul, zero_add] using htend.eventually (Ioi_mem_nhds hdd0)
        obtain ⟨t1, ht1_val, ht1_pos⟩ := (hev.and self_mem_nhdsWithin).exists
        have ht1_pos' : 0 < t1 := ht1_pos
        rw [← hd0, sub_zero] at ht1_val
        exact ⟨t1, ht1_pos'.le, (mul_pos_iff_of_pos_left (inv_pos.mpr ht1_pos')).mp ht1_val⟩
      · exact ⟨0, le_rfl, hd0⟩
    obtain ⟨t1, _, ht1⟩ := hderiv_pos
    have hmono : Monotone (deriv f) := by
      refine monotone_of_deriv_nonneg hf2 fun t ↦ ?_
      have ht := (satisfiesCurvatureODE_iff f).mp hfODE t
      rw [iteratedDeriv_succ, iteratedDeriv_one] at ht
      rw [ht]
      positivity
    have hlin : ∀ t ≥ t1, f t1 + deriv f t1 * (t - t1) ≤ f t := fun t ht ↦ by
      have hmvt := (convex_Ici t1).mul_sub_le_image_sub_of_le_deriv
        hf1.continuous.continuousOn (hf1.differentiableOn.mono interior_subset)
        (fun s hs ↦ hmono (interior_subset hs : t1 ≤ s)) t1 le_rfl t ht ht
      linarith
    let t2 : ℝ := max t1 (t1 + (1 - f t1) / deriv f t1)
    have ht12 : t1 ≤ t2 := le_max_left _ _
    have hf2_pos : 0 < f t2 := by
      have h1 := hlin t2 ht12
      have h2 : (1 - f t1) / deriv f t1 ≤ t2 - t1 := by
        have := le_max_right t1 (t1 + (1 - f t1) / deriv f t1)
        linarith
      have h3 : 1 - f t1 ≤ deriv f t1 * (t2 - t1) := by
        calc
          1 - f t1 = deriv f t1 * ((1 - f t1) / deriv f t1) :=
            (mul_div_cancel₀ _ ht1.ne').symm
          _ ≤ deriv f t1 * (t2 - t1) := mul_le_mul_of_nonneg_left h2 ht1.le
      linarith
    have hdf2_pos : 0 < deriv f t2 := lt_of_lt_of_le ht1 (hmono ht12)
    have hfODE_on : SatisfiesCurvatureODEOn f (Ici t2) :=
      (satisfiesCurvatureODEOn_iff _ _).mpr fun s _ ↦ (satisfiesCurvatureODE_iff f).mp hfODE s
    exact not_exists_forward_global_solution_of_pos isOpen_univ (subset_univ _) hfODE_on
      hf1.differentiableOn hf2.differentiableOn hf2_pos hdf2_pos
  by_cases hd0 : 0 ≤ deriv κ 0
  · exact hnonneg κ hODE hdiff1 hdiff2 hne hd0
  · have hd0_lt : deriv κ 0 < 0 := lt_of_not_ge hd0
    let κr : ℝ → ℝ := fun t ↦ κ (-t)
    have hκr1 : Differentiable ℝ κr := hdiff1.comp differentiable_neg
    have hdκr : deriv κr = fun t ↦ -(deriv κ (-t)) := by
      ext t
      have h0 : HasDerivAt κr (-deriv κ (-t)) t :=
        ((hdiff1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      exact h0.deriv
    have hκr2 : Differentiable ℝ (deriv κr) := by
      rw [hdκr]
      exact (hdiff2.comp differentiable_neg).neg
    have hκrODE : SatisfiesCurvatureODE κr := by
      rw [satisfiesCurvatureODE_iff]
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdκr]
      have hd2 : HasDerivAt (fun s : ℝ ↦ -(deriv κ (-s))) (deriv (deriv κ) (-t)) t := by
        have h0 : HasDerivAt (fun s : ℝ ↦ -(deriv κ (-s))) (-(deriv (deriv κ) (-t) * (-1))) t :=
          ((hdiff2 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
        exact h0.congr_deriv (by ring)
      have ht := (satisfiesCurvatureODE_iff κ).mp hODE (-t)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at ht
      rw [hd2.deriv, ht]
    have hne_r : κr 0 ≠ 0 ∨ deriv κr 0 ≠ 0 := by
      right
      rw [hdκr]
      dsimp only
      rw [neg_zero]
      linarith
    have hd0_r : 0 ≤ deriv κr 0 := by
      rw [hdκr]
      dsimp only
      rw [neg_zero]
      linarith
    exact hnonneg κr hκrODE hκr1 hκr2 hne_r hd0_r

/-- Helper ruling out a $C^2$ solution of $\kappa'' = 4 \kappa^2$ on $[0, \infty)$ with
$\kappa'(\tau) \le 0$ for all $\tau \ge 0$ and $\kappa'(0) < 0$, unless $C = 0$ (the separatrix). -/
private lemma not_exists_forward_global_of_deriv_nonpos_pos_energy {κ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ici 0 ⊆ U) (hODE : SatisfiesCurvatureODEOn κ (Ici 0))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (hpos : ∀ t ≥ (0 : ℝ), deriv κ t ≤ 0)
    (hC_gt : 0 < curvatureEnergyConstant (κ 0) (deriv κ 0)) : False := by
  let C : ℝ := curvatureEnergyConstant (κ 0) (deriv κ 0)
  have hE : ∀ t ≥ (0 : ℝ), deriv κ t ^ 2 = C + 8 / 3 * κ t ^ 3 := fun t ht ↦ by
    have he := curvature_energy_const_on_Ici hU hsub hODE hdiff1 hdiff2 ht
    simp only [curvatureMechanicalEnergy_apply] at he
    dsimp [C]
    rw [curvatureEnergyConstant_apply]
    linarith
  have hκ_ant : AntitoneOn κ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (hdiff1.mono hsub).continuousOn
      (hdiff1.mono (interior_subset.trans hsub)) fun t ht ↦ hpos t (interior_subset ht : 0 ≤ t)
  have hκ_lb : ∀ t ≥ (0 : ℝ), -(3 / 8 * C) ^ (1 / 3 : ℝ) ≤ κ t := by
    intro t ht
    have hcube : -(3 / 8 * C) ≤ κ t ^ 3 := by linarith [hE t ht, sq_nonneg (deriv κ t)]
    by_cases hκt : 0 ≤ κ t
    · have hC0 : 0 ≤ 3 / 8 * C := by dsimp [C] at hC_gt ⊢; linarith
      have : -(3 / 8 * C) ^ (1 / 3 : ℝ) ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg hC0 _)
      linarith
    · have hneg : 0 < -κ t := by linarith
      have hcube' : (-κ t) ^ 3 ≤ 3 / 8 * C := by
        linarith [show (-κ t) ^ 3 = -(κ t ^ 3) by ring]
      have h1 : -κ t ≤ (3 / 8 * C) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff hneg.le (by dsimp [C] at hC_gt ⊢; positivity)
            (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul (by dsimp [C] at hC_gt ⊢; positivity)]
        simpa [Real.rpow_natCast] using hcube'
      linarith
  let δ : ℝ := (3 / 16 * C) ^ (1 / 3 : ℝ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by dsimp [C] at hC_gt ⊢; linarith) _
  have hδ_cube : δ ^ 3 = 3 / 16 * C := by
    dsimp [δ]
    rw [← Real.rpow_natCast ((3 / 16 * C) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by dsimp [C] at hC_gt ⊢; positivity)]
    norm_num
  let s0 : ℝ := Real.sqrt (C / 2)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by dsimp [C] at hC_gt ⊢; linarith)
  let T1 : ℝ := max 0 ((κ 0 + (3 / 8 * C) ^ (1 / 3 : ℝ) + 1) / s0)
  have hT1_nonneg : 0 ≤ T1 := le_max_left _ _
  have hκT1_lt : κ T1 < -δ := by
    by_contra hge
    have hge' : -δ ≤ κ T1 := not_lt.mp hge
    have hIcc_sub : Icc 0 T1 ⊆ Ici 0 := fun s hs ↦ hs.1
    have hmvt := (convex_Icc 0 T1).image_sub_le_mul_sub_of_deriv_le (C := -s0)
      (hdiff1.mono (hIcc_sub.trans hsub)).continuousOn
      (hdiff1.mono ((interior_subset.trans hIcc_sub).trans hsub))
      (fun t ht ↦ ?_) 0 ⟨le_rfl, hT1_nonneg⟩ T1 ⟨hT1_nonneg, le_rfl⟩ hT1_nonneg
    · have hlb := hκ_lb T1 hT1_nonneg
      have hT1_ge : (κ 0 + (3 / 8 * C) ^ (1 / 3 : ℝ) + 1) / s0 ≤ T1 := le_max_right _ _
      have hmul : κ 0 + (3 / 8 * C) ^ (1 / 3 : ℝ) + 1 ≤ s0 * T1 := by
        calc
          κ 0 + (3 / 8 * C) ^ (1 / 3 : ℝ) + 1 =
              s0 * ((κ 0 + (3 / 8 * C) ^ (1 / 3 : ℝ) + 1) / s0) :=
            (mul_div_cancel₀ _ hs0_pos.ne').symm
          _ ≤ s0 * T1 := mul_le_mul_of_nonneg_left hT1_ge hs0_pos.le
      linarith
    · have htIcc : t ∈ Icc 0 T1 := interior_subset ht
      have hκt_ge : -δ ≤ κ t := hge'.trans (hκ_ant htIcc.1 hT1_nonneg htIcc.2)
      have hcube : -δ ^ 3 ≤ κ t ^ 3 := by
        have h1 : (-δ) ^ 3 ≤ κ t ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr hκt_ge
        linarith [show (-δ) ^ 3 = -δ ^ 3 by ring]
      have hsq : C / 2 ≤ deriv κ t ^ 2 := by
        rw [hE t htIcc.1]
        linarith [hδ_cube]
      have hsqrt : s0 ≤ |deriv κ t| := by
        simpa [s0, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      rw [abs_of_nonpos (hpos t htIcc.1)] at hsqrt
      linarith
  have hdd_lb : ∀ t ≥ T1, 4 * δ ^ 2 ≤ deriv (deriv κ) t := by
    intro t ht
    have ht0 : 0 ≤ t := hT1_nonneg.trans ht
    have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE t ht0
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    have hle : δ ≤ -κ t := by linarith [hκT1_lt.le, hκ_ant hT1_nonneg ht0 ht]
    have hsq : δ ^ 2 ≤ (-κ t) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
    linarith [show (-κ t) ^ 2 = κ t ^ 2 by ring]
  let T2 : ℝ := T1 + (-deriv κ T1 + 1) / (4 * δ ^ 2)
  have hT12 : T1 ≤ T2 := by
    have hnd : 0 ≤ -deriv κ T1 := by linarith [hpos T1 hT1_nonneg]
    dsimp [T2]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  have hsubT1 : Ici T1 ⊆ U := fun s (hs : T1 ≤ s) ↦ hsub (hT1_nonneg.trans hs)
  have hmvt := (convex_Ici T1).mul_sub_le_image_sub_of_le_deriv
    (hdiff2.mono hsubT1).continuousOn (hdiff2.mono (interior_subset.trans hsubT1))
    (fun s hs ↦ hdd_lb s (interior_subset hs : T1 ≤ s)) T1 le_rfl T2 hT12 hT12
  have hcalc : 4 * δ ^ 2 * (T2 - T1) = -deriv κ T1 + 1 := by
    dsimp [T2]
    rw [add_sub_cancel_left]
    field_simp [hδ_pos.ne']
  have hpos2 : 0 < deriv κ T2 := by linarith
  exact absurd hpos2 (not_lt.mpr (hpos T2 (hT1_nonneg.trans hT12)))

/-- **Exact forward-time blow-up dichotomy on $[0, \infty)$ (`Blowup-PRL/main.tex:276`)**:
every $C^2$ solution $\kappa$ of $\kappa'' = 4 \kappa^2$ on $[0, \infty)$ (regular on an open
neighborhood $U \supseteq [0, \infty)$) with $(\kappa(0), \kappa'(0)) \ne (0, 0)$ blows up in finite
forward time, except on the unique zero-energy escape separatrix
$\kappa(0) > 0, \kappa'(0) = -\sqrt{\frac{8}{3} \kappa(0)^3}$. -/
theorem not_exists_forward_global_solution_curvatureODE {κ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ici 0 ⊆ U)
    (hODE : SatisfiesCurvatureODEOn κ (Ici 0))
    (hdiff1 : DifferentiableOn ℝ κ U) (hdiff2 : DifferentiableOn ℝ (deriv κ) U)
    (hne : κ 0 ≠ 0 ∨ deriv κ 0 ≠ 0)
    (hnot_sep : ¬ (0 < κ 0 ∧ deriv κ 0 = -Real.sqrt (8 / 3 * κ 0 ^ 3))) : False := by
  have hdmono : MonotoneOn (deriv κ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hdiff2.mono hsub).continuousOn
      (hdiff2.mono (interior_subset.trans hsub)) fun t ht ↦ ?_
    have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE t (interior_subset ht : 0 ≤ t)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
    rw [heq]
    positivity
  by_cases hpos : ∃ t1 ≥ (0 : ℝ), 0 < deriv κ t1
  · obtain ⟨t1, ht1_0, ht1⟩ := hpos
    have hsub1 : Ici t1 ⊆ U := fun s (hs : t1 ≤ s) ↦ hsub (ht1_0.trans hs)
    have hlin : ∀ t ≥ t1, κ t1 + deriv κ t1 * (t - t1) ≤ κ t := fun t ht ↦ by
      have hmvt := (convex_Ici t1).mul_sub_le_image_sub_of_le_deriv
        (hdiff1.mono hsub1).continuousOn (hdiff1.mono (interior_subset.trans hsub1))
        (fun s hs ↦ hdmono ht1_0 (ht1_0.trans (interior_subset hs : t1 ≤ s))
          (interior_subset hs : t1 ≤ s)) t1 le_rfl t ht ht
      linarith
    let t2 : ℝ := max t1 (t1 + (1 - κ t1) / deriv κ t1)
    have ht12 : t1 ≤ t2 := le_max_left _ _
    have hκ2 : 0 < κ t2 := by
      have h1 := hlin t2 ht12
      have h2 : (1 - κ t1) / deriv κ t1 ≤ t2 - t1 := by
        have := le_max_right t1 (t1 + (1 - κ t1) / deriv κ t1)
        linarith
      have h3 : 1 - κ t1 ≤ deriv κ t1 * (t2 - t1) := by
        calc
          1 - κ t1 = deriv κ t1 * ((1 - κ t1) / deriv κ t1) :=
            (mul_div_cancel₀ _ ht1.ne').symm
          _ ≤ deriv κ t1 * (t2 - t1) := mul_le_mul_of_nonneg_left h2 ht1.le
      linarith
    have hdκ2 : 0 < deriv κ t2 := lt_of_lt_of_le ht1 (hdmono ht1_0 (ht1_0.trans ht12) ht12)
    have hODE2 : SatisfiesCurvatureODEOn κ (Ici t2) :=
      (satisfiesCurvatureODEOn_iff _ _).mpr fun s (hs : t2 ≤ s) ↦
        (satisfiesCurvatureODEOn_iff _ _).mp hODE s (ht1_0.trans (ht12.trans hs))
    exact not_exists_forward_global_solution_of_pos hU
      (fun s (hs : t2 ≤ s) ↦ hsub (ht1_0.trans (ht12.trans hs))) hODE2 hdiff1 hdiff2 hκ2 hdκ2
  · push Not at hpos
    have hd0_neg : deriv κ 0 < 0 := by
      rcases eq_or_lt_of_le (hpos 0 le_rfl) with hd0 | hd0
      · have hκ0 : κ 0 ≠ 0 := hne.elim id fun h ↦ absurd hd0 h
        have hdd0 : 0 < deriv (deriv κ) 0 := by
          have h0 := (satisfiesCurvatureODEOn_iff _ _).mp hODE 0 le_rfl
          rw [iteratedDeriv_succ, iteratedDeriv_one] at h0
          rw [h0]
          positivity
        have hdiff2_0 : DifferentiableAt ℝ (deriv κ) 0 :=
          hdiff2.differentiableAt (hU.mem_nhds (hsub le_rfl))
        have htend := hdiff2_0.hasDerivAt.tendsto_slope_zero_right
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (deriv κ t - deriv κ 0) := by
          simpa [smul_eq_mul, zero_add] using htend.eventually (Ioi_mem_nhds hdd0)
        obtain ⟨t1, ht1_val, ht1_pos⟩ := (hev.and self_mem_nhdsWithin).exists
        have ht1_pos' : 0 < t1 := ht1_pos
        rw [hd0, sub_zero] at ht1_val
        exact absurd ((mul_pos_iff_of_pos_left (inv_pos.mpr ht1_pos')).mp ht1_val)
          (not_lt.mpr (hpos t1 ht1_pos'.le))
      · exact hd0
    let C : ℝ := curvatureEnergyConstant (κ 0) (deriv κ 0)
    have hE : ∀ t ≥ (0 : ℝ), deriv κ t ^ 2 = C + 8 / 3 * κ t ^ 3 := fun t ht ↦ by
      have he := curvature_energy_const_on_Ici hU hsub hODE hdiff1 hdiff2 ht
      simp only [curvatureMechanicalEnergy_apply] at he
      dsimp [C]
      rw [curvatureEnergyConstant_apply]
      linarith
    rcases lt_trichotomy C 0 with hC_lt | hC_eq | hC_gt
    · have hκ_lb : ∀ t ≥ (0 : ℝ), (-3 * C / 8) ^ (1 / 3 : ℝ) ≤ κ t := by
        intro t ht
        have h1 : -3 * C / 8 ≤ κ t ^ 3 := by linarith [hE t ht, sq_nonneg (deriv κ t)]
        have hpos_rhs : 0 < -3 * C / 8 := by linarith
        have hκt_pos : 0 < κ t := by
          have : 0 < κ t ^ 3 := lt_of_lt_of_le hpos_rhs h1
          by_contra hle
          have : κ t ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (not_lt.mp hle)
          linarith
        rw [← Real.rpow_le_rpow_iff (by positivity) hκt_pos.le (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul (by positivity)]
        simpa [Real.rpow_natCast] using h1
      let a0 : ℝ := (-3 * C / 8) ^ (1 / 3 : ℝ)
      have ha0_pos : 0 < a0 := Real.rpow_pos_of_pos (by linarith) _
      have hdd_lb : ∀ t ≥ (0 : ℝ), 4 * a0 ^ 2 ≤ deriv (deriv κ) t := by
        intro t ht
        have heq := (satisfiesCurvatureODEOn_iff _ _).mp hODE t ht
        rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
        rw [heq]
        have hsq : a0 ^ 2 ≤ κ t ^ 2 := pow_le_pow_left₀ ha0_pos.le (hκ_lb t ht) 2
        linarith
      let t1 : ℝ := 1 + (-deriv κ 0) / (4 * a0 ^ 2)
      have ht1_0 : 0 ≤ t1 := by
        dsimp [t1]
        exact add_nonneg zero_le_one (div_nonneg (by linarith) (by positivity))
      have hmvt := (convex_Ici 0).mul_sub_le_image_sub_of_le_deriv
        (hdiff2.mono hsub).continuousOn (hdiff2.mono (interior_subset.trans hsub))
        (fun s hs ↦ hdd_lb s (interior_subset hs : 0 ≤ s)) 0 le_rfl t1 ht1_0 ht1_0
      have hcalc : (4 * a0 ^ 2) * (t1 - 0) = 4 * a0 ^ 2 - deriv κ 0 := by
        dsimp [t1]
        rw [sub_zero, mul_add]
        field_simp [ha0_pos.ne']
        ring
      have hpos1 : 0 < deriv κ t1 := by linarith [sq_pos_of_pos ha0_pos]
      exact absurd hpos1 (not_lt.mpr (hpos t1 ht1_0))
    · have hκ0_cube : 8 / 3 * κ 0 ^ 3 = deriv κ 0 ^ 2 := by
        dsimp [C] at hC_eq
        rw [curvatureEnergyConstant_apply] at hC_eq
        linarith
      have hκ0_pos : 0 < κ 0 := by
        have h1 : 0 < 8 / 3 * κ 0 ^ 3 := by rw [hκ0_cube]; exact sq_pos_of_neg hd0_neg
        by_contra hle
        have : κ 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (not_lt.mp hle)
        linarith
      have hsep_eq : deriv κ 0 = -Real.sqrt (8 / 3 * κ 0 ^ 3) := by
        rw [hκ0_cube, Real.sqrt_sq_eq_abs, abs_of_neg hd0_neg, neg_neg]
      exact hnot_sep ⟨hκ0_pos, hsep_eq⟩
    · exact not_exists_forward_global_of_deriv_nonpos_pos_energy
        hU hsub hODE hdiff1 hdiff2 hpos hC_gt

/-- **Forward-global escape separatrix (`Blowup-PRL/main.tex:276, 299-302`)**:
for any $T_0 > 0$, setting $\tau_b = -T_0 < 0$ produces the explicit $C^2$ solution
$\kappa(\tau) = \frac{3}{2(\tau + T_0)^2}$ on $(-T_0, \infty) \supseteq [0, \infty)$, which
satisfies $\kappa'' = 4\kappa^2$ on $[0, \infty)$ with $\kappa(0) > 0$,
$\kappa'(0) = -\sqrt{\frac{8}{3} \kappa(0)^3}$, and $\kappa(\tau) \to 0$ as $\tau \to +\infty$
(showing the exact sharpness of `not_exists_forward_global_solution_curvatureODE`). -/
theorem separatrix_blowupCurvatureProfile {T0 : ℝ} (hT0 : 0 < T0) :
    let κ := blowupCurvatureProfile (-T0)
    SatisfiesCurvatureODEOn κ (Ici 0) ∧
      DifferentiableOn ℝ κ (Ioi (-T0)) ∧
      DifferentiableOn ℝ (deriv κ) (Ioi (-T0)) ∧
      0 < κ 0 ∧
      deriv κ 0 = -Real.sqrt (8 / 3 * κ 0 ^ 3) ∧
      Tendsto κ atTop (𝓝 0) := by
  intro κ
  have hne : ∀ τ ∈ Ici (0 : ℝ), τ ≠ -T0 := fun τ (hτ : 0 ≤ τ) ↦ by linarith
  have hODE : SatisfiesCurvatureODEOn κ (Ici 0) :=
    (satisfiesCurvatureODEOn_iff _ _).mpr fun τ hτ ↦
      (satisfiesCurvatureODEOn_iff _ _).mp
        (blowupCurvatureProfile_satisfiesCurvatureODEOn (-T0)).1 τ (hne τ hτ)
  have hdiff1 : DifferentiableOn ℝ κ (Ioi (-T0)) := by
    intro τ (hτ : -T0 < τ)
    have hfun : κ = fun t : ℝ ↦ 3 / (2 * (t + T0) ^ 2) := by
      ext t
      change blowupCurvatureProfile (-T0) t = _
      rw [blowupCurvatureProfile_apply, sub_neg_eq_add]
    rw [hfun]
    have hpos : 0 < τ + T0 := by linarith
    exact ((differentiableAt_const (3 : ℝ)).div
      (((differentiableAt_id.add_const T0).pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne'))).differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv κ) (Ioi (-T0)) := by
    intro τ (hτ : -T0 < τ)
    have hev : deriv κ =ᶠ[𝓝 τ] fun s : ℝ ↦ -3 / (s + T0) ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with s (hs : -T0 < s)
      change deriv (blowupCurvatureProfile (-T0)) s = -3 / (s + T0) ^ 3
      rw [deriv_blowupCurvatureProfile (by linarith), sub_neg_eq_add]
    have hpos : 0 < τ + T0 := by linarith
    have hd : DifferentiableAt ℝ (fun s : ℝ ↦ -3 / (s + T0) ^ 3) τ :=
      (differentiableAt_const (-3 : ℝ)).div ((differentiableAt_id.add_const T0).pow 3)
        (pow_ne_zero 3 hpos.ne')
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hκ0 : 0 < κ 0 := by
    change 0 < blowupCurvatureProfile (-T0) 0
    rw [blowupCurvatureProfile_apply, sub_neg_eq_add, zero_add]
    positivity
  have hd0 : deriv κ 0 = -Real.sqrt (8 / 3 * κ 0 ^ 3) := by
    have hE := (blowupCurvatureProfile_satisfiesCurvatureODEOn (-T0)).2 0 (by linarith)
    rw [curvatureEnergyConstant_apply] at hE
    have hsq : deriv κ 0 ^ 2 = 8 / 3 * κ 0 ^ 3 := by linarith
    have hd_neg : deriv κ 0 < 0 := by
      change deriv (blowupCurvatureProfile (-T0)) 0 < 0
      rw [deriv_blowupCurvatureProfile (by linarith), sub_neg_eq_add, zero_add]
      have hpos : 0 < T0 ^ 3 := by positivity
      exact div_neg_of_neg_of_pos (by norm_num) hpos
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hd_neg, neg_neg]
  have htend : Tendsto κ atTop (𝓝 0) := by
    have hfun : κ = fun τ : ℝ ↦ 3 / (2 * (τ + T0) ^ 2) := by
      ext τ
      change blowupCurvatureProfile (-T0) τ = _
      rw [blowupCurvatureProfile_apply, sub_neg_eq_add]
    rw [hfun]
    have hden : Tendsto (fun τ : ℝ ↦ 2 * (τ + T0) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun τ : ℝ ↦ τ + T0) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun τ : ℝ ↦ (τ + T0) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h2
    simpa using tendsto_const_nhds.div_atTop hden
  exact ⟨hODE, hdiff1, hdiff2, hκ0, hd0, htend⟩

/-! ### Signed-Coupling $(3+1)$-D Blow-Up at Minima ($\alpha > 0$) vs. Maxima ($\alpha < 0$) -/

/-- **Instability independent of the sign of $\alpha$ (`Blowup-PRL/main.tex:256-262`)**:
for any nonzero coupling $\alpha \ne 0$, blow-up time $\tau_b > 0$, and center
$x_* \in \mathbb{R}^3$, the rescaled spherically symmetric scalar field
$$\Pi_\alpha(\tau, x) = \frac{1}{\alpha} \kappa(\tau) \|x - x_*\|^2, \qquad
  \kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2},$$
solves the $(3+1)$-dimensional PDE
$\partial_\tau^2 \Pi_\alpha = \alpha \|\vec{\nabla}\Pi_\alpha\|^2$ on
$(-\infty, \tau_b) \times \mathbb{R}^3$; when $\alpha > 0$, $x_*$ is a strict global spatial
minimum ($\Pi_\alpha(\tau, x) > 0 = \Pi_\alpha(\tau, x_*)$ for $x \ne x_*$) and
$\Pi_\alpha(\tau, x) \to +\infty$ as $\tau \to \tau_b$, whereas when $\alpha < 0$, $x_*$ is a
strict global spatial maximum ($\Pi_\alpha(\tau, x) < 0 = \Pi_\alpha(\tau, x_*)$ for $x \ne x_*$)
and $\Pi_\alpha(\tau, x) \to -\infty$ as $\tau \to \tau_b$. -/
theorem exists_threeDim_sphericallySymmetric_blowup_solution_of_alpha_ne_zero {α : ℝ} (hα : α ≠ 0)
    (τb : ℝ) (xStar : EuclideanSpace ℝ (Fin 3)) :
    let κ := fun τ : ℝ ↦ blowupCurvatureProfile τb τ / α
    let Pi := sphericallySymmetricField xStar (quadraticRadialAnsatz κ)
    (∀ τ < τb, ∀ x : EuclideanSpace ℝ (Fin 3),
      secondTimeDeriv Pi τ x = α * ‖spatialGradient Pi τ x‖ ^ 2) ∧
    (0 < α →
      (∀ τ < τb, ∀ x ≠ xStar, Pi (τ, xStar) < Pi (τ, x)) ∧
      (∀ x ≠ xStar, Tendsto (fun τ : ℝ ↦ Pi (τ, x)) (𝓝[≠] τb) atTop)) ∧
    (α < 0 →
      (∀ τ < τb, ∀ x ≠ xStar, Pi (τ, x) < Pi (τ, xStar)) ∧
      (∀ x ≠ xStar, Tendsto (fun τ : ℝ ↦ Pi (τ, x)) (𝓝[≠] τb) atBot)) := by
  intro κ Pi
  let κ0 := blowupCurvatureProfile τb
  let pi := quadraticRadialAnsatz κ
  have hpi_diff : ∀ τ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r := by
    intro τ r
    have hfun : (fun s : ℝ ↦ pi (τ, s)) = fun s : ℝ ↦ κ τ * s ^ 2 :=
      funext (quadraticRadialAnsatz_apply κ τ)
    rw [hfun]
    fun_prop
  have hdr0 : ∀ τ : ℝ, radialDeriv pi τ 0 = 0 := fun τ ↦ by simp [pi]
  have hODE_pt :=
    (satisfiesCurvatureODEOn_iff _ _).mp (blowupCurvatureProfile_satisfiesCurvatureODEOn τb).1
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ x
    rw [norm_spatialGradient_sq_sphericallySymmetricField xStar pi hpi_diff hdr0 τ x]
    have h2 : secondTimeDeriv Pi τ x = secondTimeDeriv pi τ ‖x - xStar‖ := by
      simp only [secondTimeDeriv_apply]
      congr 1
      ext t
      exact sphericallySymmetricField_apply xStar pi t x
    have hκ_ode : iteratedDeriv 2 κ τ = 4 * α * κ τ ^ 2 := by
      have hfun : κ = fun t : ℝ ↦ α⁻¹ * κ0 t := by
        ext t
        dsimp [κ]
        rw [div_eq_inv_mul]
      rw [hfun, iteratedDeriv_const_mul_field, hODE_pt τ hτ.ne]
      dsimp [κ0]
      field_simp [hα]
    rw [h2, secondTimeDeriv_quadraticRadialAnsatz, radialDeriv_quadraticRadialAnsatz, hκ_ode]
    ring
  · intro hα_pos
    refine ⟨fun τ hτ x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hκ0_pos : 0 < κ0 τ := by
        dsimp [κ0]
        rw [blowupCurvatureProfile_apply]
        have hsq : 0 < (τ - τb) ^ 2 := sq_pos_of_neg (sub_neg.mpr hτ)
        positivity
      have hnorm : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hval : Pi (τ, xStar) = 0 := by simp [Pi]
      have hpos : 0 < Pi (τ, x) := by
        simp only [Pi, sphericallySymmetricField_apply, quadraticRadialAnsatz_apply, κ]
        positivity
      linarith
    · have hc : 0 < ‖x - xStar‖ ^ 2 / α := by
        have hnorm : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        positivity
      have htend := (blowupCurvatureProfile_critical_exponent_limit τb).2
      have hmul := Tendsto.const_mul_atTop hc htend
      refine hmul.congr fun τ ↦ ?_
      simp only [Pi, sphericallySymmetricField_apply, quadraticRadialAnsatz_apply, κ]
      ring
  · intro hα_neg
    refine ⟨fun τ hτ x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hκ0_pos : 0 < κ0 τ := by
        dsimp [κ0]
        rw [blowupCurvatureProfile_apply]
        have hsq : 0 < (τ - τb) ^ 2 := sq_pos_of_neg (sub_neg.mpr hτ)
        positivity
      have hnorm : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hval : Pi (τ, xStar) = 0 := by simp [Pi]
      have hneg : Pi (τ, x) < 0 := by
        simp only [Pi, sphericallySymmetricField_apply, quadraticRadialAnsatz_apply, κ]
        exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hκ0_pos hα_neg) (pow_pos hnorm 2)
      linarith
    · have hc : 0 < -(‖x - xStar‖ ^ 2 / α) := by
        have hnorm : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        exact neg_pos.mpr (div_neg_of_pos_of_neg (pow_pos hnorm 2) hα_neg)
      have htend := (blowupCurvatureProfile_critical_exponent_limit τb).2
      have hmul := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc htend)
      refine hmul.congr fun τ ↦ ?_
      simp only [Function.comp_apply, Pi, sphericallySymmetricField_apply,
        quadraticRadialAnsatz_apply, κ]
      ring

/-- **Joint non-vacuity of finite-time critical-point persistence (`Blowup-PRL/main.tex:251-252,
306`, Footnote 2)**: for any spatial dimension $d \ge 1$, nonzero coupling $\alpha \ne 0$, center
$x_* \in \mathbb{R}^d$, and initial time $\tau_0 < \tau_b$, the finite-time blow-up profile
$\Pi(\tau, x) = \frac{3}{2\alpha(\tau - \tau_b)^2} \|x - x_*\|^2$ satisfies
`SatisfiesQuadraticGradientPDEOn α Pi (Iio τb) univ` and `ContDiffOn ℝ 3 Pi (Iio τb ×ˢ univ)`,
has nonzero initial radial curvature $\partial_r^2 \pi(\tau_0, 0) \ne 0$, vanishes to first
spatial order at $(\tau_0, x_*)$, and therefore preserves $\vec{\nabla}_x \Pi(\tau, x_*) = 0$ and
$\Pi(\tau, x_*) = 0$ for every $\tau < \tau_b$ by direct application of
`spatialGradient_eq_zero_of_initial_critical_point` and `eq_zero_at_initial_critical_point`. -/
theorem sphericallySymmetric_blowup_critical_point_persistence
    {d : ℕ} [Nonempty (Fin d)] {α : ℝ} (hα : α ≠ 0) {τ0 τb : ℝ} (hτ0 : τ0 < τb)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    let κ := fun τ : ℝ ↦ blowupCurvatureProfile τb τ / α
    let Pi := sphericallySymmetricField xStar (quadraticRadialAnsatz κ)
    SatisfiesQuadraticGradientPDEOn α Pi (Iio τb) univ ∧
      ContDiffOn ℝ 3 Pi (Iio τb ×ˢ univ) ∧
      secondRadialDeriv (quadraticRadialAnsatz κ) τ0 0 ≠ 0 ∧
      Pi (τ0, xStar) = 0 ∧
      timeDeriv Pi τ0 xStar = 0 ∧
      spatialGradient Pi τ0 xStar = 0 ∧
      spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ0 xStar = 0 ∧
      (∀ τ < τb, spatialGradient Pi τ xStar = 0 ∧ Pi (τ, xStar) = 0) := by
  intro κ Pi
  let κ0 := blowupCurvatureProfile τb
  let pi := quadraticRadialAnsatz κ
  have hpi_diff : ∀ τ ∈ Iio τb, ∀ r : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ pi (τ, s)) r := by
    intro τ _ r
    have hfun : (fun s : ℝ ↦ pi (τ, s)) = fun s : ℝ ↦ κ τ * s ^ 2 :=
      funext (quadraticRadialAnsatz_apply κ τ)
    rw [hfun]
    fun_prop
  have hdr0 : ∀ τ ∈ Iio τb, radialDeriv pi τ 0 = 0 := by
    intro τ _
    rw [radialDeriv_quadraticRadialAnsatz]
    ring
  have hrescale : (fun p : ℝ × ℝ ↦ α * pi p) = quadraticRadialAnsatz κ0 := by
    ext ⟨t, r⟩
    simp only [pi, κ, κ0, quadraticRadialAnsatz_apply]
    have h1 : α * (blowupCurvatureProfile τb t / α * r ^ 2) =
        (α * (blowupCurvatureProfile τb t / α)) * r ^ 2 := by ring
    rw [h1, mul_div_cancel₀ _ hα]
  have hODE_on : SatisfiesCurvatureODEOn κ0 (Iio τb) :=
    (satisfiesCurvatureODEOn_iff _ _).mpr fun t (ht : t < τb) ↦
      (satisfiesCurvatureODEOn_iff _ _).mp
        (blowupCurvatureProfile_satisfiesCurvatureODEOn τb).1 t ht.ne
  have hPDE : SatisfiesQuadraticGradientPDEOn α Pi (Iio τb) univ := by
    rw [satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff xStar pi (Iio τb)
        hpi_diff hdr0,
      satisfiesRadialQuadraticPDEOn_rescale_iff hα pi (Iio τb) (Ici 0), hrescale,
      quadraticRadialAnsatz_satisfiesRadialQuadraticPDEOn_iff]
    exact hODE_on
  have hC3 : ContDiffOn ℝ 3 Pi (Iio τb ×ˢ univ) := by
    have hPi_eq : Pi = fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (3 / (2 * α * (p.1 - τb) ^ 2)) * inner ℝ (p.2 - xStar) (p.2 - xStar) := by
      ext ⟨t, x⟩
      simp only [Pi, sphericallySymmetricField_apply, quadraticRadialAnsatz_apply, κ,
        blowupCurvatureProfile_apply, real_inner_self_eq_norm_sq, div_div]
      rw [mul_right_comm 2 ((t - τb) ^ 2) α]
    have hden_ne : ∀ p ∈ Iio τb ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))),
        2 * α * (p.1 - τb) ^ 2 ≠ 0 := fun p hp ↦
      mul_ne_zero (mul_ne_zero two_ne_zero hα) (pow_ne_zero 2 (sub_ne_zero.mpr hp.1.ne))
    have hden_smooth :
        ContDiffOn ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 2 * α * (p.1 - τb) ^ 2)
          (Iio τb ×ˢ univ) :=
      (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2) : ContDiff ℝ 3 _).contDiffOn
    have hcoeff_smooth :
        ContDiffOn ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 3 / (2 * α * (p.1 - τb) ^ 2))
          (Iio τb ×ˢ univ) :=
      contDiffOn_const.div hden_smooth hden_ne
    have hnorm_smooth :
        ContDiffOn ℝ 3
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ inner ℝ (p.2 - xStar) (p.2 - xStar))
          (Iio τb ×ˢ univ) :=
      ((contDiff_snd.sub contDiff_const).inner ℝ (contDiff_snd.sub contDiff_const)).contDiffOn
    rw [hPi_eq]
    exact hcoeff_smooth.mul hnorm_smooth
  have hcurv_ne : secondRadialDeriv (quadraticRadialAnsatz κ) τ0 0 ≠ 0 := by
    rw [secondRadialDeriv_quadraticRadialAnsatz]
    dsimp [κ]
    rw [blowupCurvatureProfile_apply]
    have hsub : τ0 - τb ≠ 0 := sub_ne_zero.mpr hτ0.ne
    exact mul_ne_zero two_ne_zero
      (div_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsub))) hα)
  have hPi0 : Pi (τ0, xStar) = 0 := by simp [Pi]
  have htd0 : timeDeriv Pi τ0 xStar = 0 := by
    have hline : (fun s : ℝ ↦ Pi (s, xStar)) = 0 := by
      ext s
      simp [Pi]
    rw [timeDeriv_apply, hline]
    simp
  have hgrad0 : spatialGradient Pi τ0 xStar = 0 :=
    spatialGradient_sphericallySymmetricField_center xStar pi τ0 (hpi_diff τ0 hτ0 0)
      (hdr0 τ0 hτ0)
  have hdgrad0 : spatialGradient (fun p ↦ timeDeriv Pi p.1 p.2) τ0 xStar = 0 := by
    have htd_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ timeDeriv Pi τ0 x) =
        fun x ↦ sphericallySymmetricField xStar (quadraticRadialAnsatz (deriv κ)) (τ0, x) := by
      ext x
      rw [timeDeriv_apply, sphericallySymmetricField_apply, quadraticRadialAnsatz_apply]
      have hfun : (fun s : ℝ ↦ Pi (s, x)) = fun s : ℝ ↦ ‖x - xStar‖ ^ 2 * κ s := by
        ext s
        simp [Pi, mul_comm]
      rw [hfun, deriv_const_mul_field]
      ring
    have hdr_dκ : ∀ r : ℝ,
        DifferentiableAt ℝ (fun s : ℝ ↦ quadraticRadialAnsatz (deriv κ) (τ0, s)) r := by
      intro r
      have hfun : (fun s : ℝ ↦ quadraticRadialAnsatz (deriv κ) (τ0, s)) =
          fun s : ℝ ↦ deriv κ τ0 * s ^ 2 :=
        funext (quadraticRadialAnsatz_apply (deriv κ) τ0)
      rw [hfun]
      fun_prop
    have hdr0_dκ : radialDeriv (quadraticRadialAnsatz (deriv κ)) τ0 0 = 0 := by
      rw [radialDeriv_quadraticRadialAnsatz]
      ring
    rw [spatialGradient_apply, htd_eq, ← spatialGradient_apply]
    exact spatialGradient_sphericallySymmetricField_center xStar
      (quadraticRadialAnsatz (deriv κ)) τ0 (hdr_dκ 0) hdr0_dκ
  refine ⟨hPDE, hC3, hcurv_ne, hPi0, htd0, hgrad0, hdgrad0, fun τ (hτ : τ < τb) ↦ ?_⟩
  exact ⟨spatialGradient_eq_zero_of_initial_critical_point isOpen_Iio (convex_Iio τb) isOpen_univ
      hPDE hC3 (mem_univ xStar) hτ0 hgrad0 hdgrad0 hτ,
    eq_zero_at_initial_critical_point isOpen_Iio (convex_Iio τb) isOpen_univ
      hPDE hC3 (mem_univ xStar) hτ0 hPi0 htd0 hgrad0 hdgrad0 hτ⟩

end Papers.arxiv_2107_14215
