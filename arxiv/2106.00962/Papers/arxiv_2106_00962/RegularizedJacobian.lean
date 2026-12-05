module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00962.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Regularized Error Dynamics, Jacobian, Demidovich Matrix, and Energy Dissipation

Formalization of Section 3, Equations (7)–(13), Remark 4, and
Figure 3 of Michael Ruderman, *"Convergent dynamics of optimal nonlinear damping
control"* (`arXiv:2106.00962v1`), proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2106_00962

/-! ### Error dynamics and `C¹` reference reduction -/

/-- The regularized denominator `|e₁| + μ` is bounded below by `μ`. -/
theorem le_regularizedDampingDenom (μ e₁ : ℝ) : μ ≤ regularizedDampingDenom μ e₁ := by
  rw [regularizedDampingDenom_apply]; linarith [abs_nonneg e₁]

/-- For `μ > 0`, the regularized denominator `|e₁| + μ` is strictly positive everywhere. -/
theorem regularizedDampingDenom_pos {μ : ℝ} (hμ : 0 < μ) (e₁ : ℝ) :
    0 < regularizedDampingDenom μ e₁ :=
  lt_of_lt_of_le hμ (le_regularizedDampingDenom μ e₁)

/-- For `μ > 0`, the regularized denominator `|e₁| + μ` is nonzero everywhere. -/
theorem regularizedDampingDenom_ne_zero {μ : ℝ} (hμ : 0 < μ) (e₁ : ℝ) :
    regularizedDampingDenom μ e₁ ≠ 0 :=
  ne_of_gt (regularizedDampingDenom_pos hμ e₁)

/-- The regularized acceleration vanishes at the origin `(0, 0)`. -/
theorem regularizedNonlinearDampingAccel_zero_zero (k μ : ℝ) :
    regularizedNonlinearDampingAccel k μ 0 0 = 0 := by
  simp [regularizedNonlinearDampingAccel_apply]

private theorem abs_mul_self_eq_sq_mul_sign (u : ℝ) : |u| * u = u ^ 2 * Real.sign u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
  · simp
  · rw [abs_of_pos h, Real.sign_of_pos h]; ring

/-- Setting `μ = 0` recovers the unregularized optimal nonlinear damping acceleration. -/
theorem regularizedNonlinearDampingAccel_zero_mu (k e₁ e₂ : ℝ) :
    regularizedNonlinearDampingAccel k 0 e₁ e₂ = optimalNonlinearDampingAccel k e₁ e₂ := by
  rw [regularizedNonlinearDampingAccel_apply, optimalNonlinearDampingAccel_apply, add_zero,
    abs_mul_self_eq_sq_mul_sign, div_eq_mul_inv]
  ring

/-- Away from `e₁ = 0`, the regularized acceleration converges to the unregularized law as
`μ → 0`. -/
theorem tendsto_regularizedNonlinearDampingAccel_nhds_zero_mu (k : ℝ) {e₁ : ℝ} (he₁ : e₁ ≠ 0)
    (e₂ : ℝ) :
    Tendsto (fun μ ↦ regularizedNonlinearDampingAccel k μ e₁ e₂) (𝓝 0)
      (𝓝 (optimalNonlinearDampingAccel k e₁ e₂)) := by
  rw [← regularizedNonlinearDampingAccel_zero_mu k e₁ e₂]
  have hcont : ContinuousAt (fun μ ↦ regularizedNonlinearDampingAccel k μ e₁ e₂) 0 := by
    simp_rw [regularizedNonlinearDampingAccel_apply]
    exact continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.add continuousAt_id) (by simp [abs_ne_zero.mpr he₁]))
  exact hcont.tendsto

/-- The origin `(0, 0)` is an equilibrium of the regularized planar vector field. -/
@[simp]
theorem regularizedNonlinearDampingField_zero (k μ : ℝ) :
    regularizedNonlinearDampingField k μ (0, 0) = (0, 0) := by
  simp [regularizedNonlinearDampingField_def]

/-- For `μ > 0`, the regularized planar vector field is globally continuous on `ℝ × ℝ`. -/
theorem continuous_regularizedNonlinearDampingField (k : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (regularizedNonlinearDampingField k μ) := by
  have hfun : regularizedNonlinearDampingField k μ =
      fun e : ℝ × ℝ ↦ (e.2, -k * e.1 - (|e.2| * e.2) / (|e.1| + μ)) := by
    funext e; rw [regularizedNonlinearDampingField_def, regularizedNonlinearDampingAccel_apply]
  rw [hfun]
  exact continuous_snd.prodMk ((continuous_const.mul continuous_fst).sub
    (((continuous_abs.comp continuous_snd).mul continuous_snd).div
      ((continuous_abs.comp continuous_fst).add continuous_const)
      fun e ↦ regularizedDampingDenom_ne_zero hμ e.1))

/-- The origin `0 : Fin 2 → ℝ` is an equilibrium of the regularized `Fin 2 → ℝ` vector field. -/
@[simp]
theorem regularizedNonlinearDampingVecField_zero (k μ t : ℝ) :
    regularizedNonlinearDampingVecField k μ 0 t = 0 := by
  ext i; fin_cases i <;> simp

/-- Pointwise reduction of closed-loop tracking to the regularized error ODE when `r̈(t) = 0`. -/
theorem hasDerivAt_trackingErrorState_of_steadyReference {k μ t : ℝ} {x₁ x₂ r r_dot : ℝ → ℝ}
    (hx₁ : HasDerivAt x₁ (x₂ t) t)
    (hx₂ : HasDerivAt x₂
      (regularizedNonlinearDampingAccel k μ (x₁ t - r t) (x₂ t - r_dot t)) t)
    (hr : HasDerivAt r (r_dot t) t) (hr_dot : HasDerivAt r_dot 0 t) :
    HasDerivAt (trackingErrorState x₁ x₂ r r_dot)
      (regularizedNonlinearDampingField k μ (trackingErrorState x₁ x₂ r r_dot t)) t := by
  rw [regularizedNonlinearDampingField_def, trackingErrorState_fst, trackingErrorState_snd]
  have hfun : trackingErrorState x₁ x₂ r r_dot = fun s ↦ ((x₁ - r) s, (x₂ - r_dot) s) := by
    funext s; simp [trackingErrorState_def]
  rw [hfun]
  have h2 := hx₂.sub hr_dot
  rw [sub_zero] at h2
  exact (hx₁.sub hr).prodMk h2

/-- Reduction of closed-loop tracking for a `C¹` reference `r` with transient `t ≤ τ` and steady
velocity `r_dot t = v_ref` for `t > τ`: for all `t > max t₀ τ`, the error solves the autonomous
regularized ODE. -/
theorem hasDerivAt_trackingErrorState_of_eventually_steady {k μ t₀ τ v_ref : ℝ}
    {x₁ x₂ r r_dot : ℝ → ℝ}
    (hx₁ : ∀ t ≥ t₀, HasDerivAt x₁ (x₂ t) t)
    (hx₂ : ∀ t ≥ t₀, HasDerivAt x₂
      (regularizedNonlinearDampingAccel k μ (x₁ t - r t) (x₂ t - r_dot t)) t)
    (hr : ∀ t ≥ t₀, HasDerivAt r (r_dot t) t) (hsteady : ∀ t > τ, r_dot t = v_ref) :
    ∀ t > max t₀ τ, HasDerivAt (trackingErrorState x₁ x₂ r r_dot)
      (regularizedNonlinearDampingField k μ (trackingErrorState x₁ x₂ r r_dot t)) t := by
  intro t ht
  have ht₀ : t ≥ t₀ := le_of_lt (lt_of_le_of_lt (le_max_left t₀ τ) ht)
  have hτ : t > τ := lt_of_le_of_lt (le_max_right t₀ τ) ht
  have hr_dot : HasDerivAt r_dot 0 t :=
    (hasDerivAt_const t v_ref).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hτ] with s hs; exact hsteady s hs)
  exact hasDerivAt_trackingErrorState_of_steadyReference
    (hx₁ t ht₀) (hx₂ t ht₀) (hr t ht₀) hr_dot

/-! ### Jacobian, partial derivatives, and Fréchet differentiability -/

/-- The signed square `x ↦ |x| * x` is everywhere differentiable with derivative `2 * |u|`. -/
theorem hasDerivAt_abs_mul_self (u : ℝ) : HasDerivAt (fun x : ℝ ↦ |x| * x) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · refine (by convert (hasDerivAt_pow 2 u).neg using 1; rw [abs_of_neg h]; ring :
      HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (2 * |u|) u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx; rw [abs_of_neg hx]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| * (0 + t) - |0| * 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := mem_compl_singleton_iff.mp ht
      simp only [zero_add, abs_zero, zero_mul, sub_zero, smul_eq_mul]; field_simp [ht']
    have hlim : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 (2 * |(0 : ℝ)|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hlim.congr' hslope.symm
  · refine (by convert hasDerivAt_pow 2 u using 1; rw [abs_of_pos h]; ring :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * |u|) u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx; rw [abs_of_pos hx]; ring

/-- Away from `0`, `abs` is differentiable with derivative `Real.sign u`. -/
theorem hasDerivAt_abs_of_ne_zero {u : ℝ} (hu : u ≠ 0) : HasDerivAt abs (Real.sign u) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Real.sign_of_neg h]
    exact (hasDerivAt_id u).neg.congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds h] with x hx; exact abs_of_neg hx)
  · rw [Real.sign_of_pos h]
    exact (hasDerivAt_id u).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds h] with x hx; exact abs_of_pos hx)

/-- Partial derivative of the regularized acceleration with respect to `e₁` away from `e₁ = 0`. -/
theorem hasDerivAt_regularizedNonlinearDampingAccel_e1 (k : ℝ) {μ e₁ : ℝ} (hμ : 0 < μ)
    (he₁ : e₁ ≠ 0) (e₂ : ℝ) :
    HasDerivAt (fun x ↦ regularizedNonlinearDampingAccel k μ x e₂)
      (-k + |e₂| * e₂ * Real.sign e₁ / (|e₁| + μ) ^ 2) e₁ := by
  have hfun : (fun x ↦ regularizedNonlinearDampingAccel k μ x e₂) =
      fun x ↦ -k * x - (|e₂| * e₂) / (|x| + μ) := by
    funext x; exact regularizedNonlinearDampingAccel_apply k μ x e₂
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) e₁ := by
    simpa using (hasDerivAt_id e₁).const_mul (-k)
  have h2 : HasDerivAt (fun x : ℝ ↦ (|e₂| * e₂) / (|x| + μ))
      (-(|e₂| * e₂ * Real.sign e₁) / (|e₁| + μ) ^ 2) e₁ := by
    convert (hasDerivAt_const e₁ (|e₂| * e₂)).div
      ((hasDerivAt_abs_of_ne_zero he₁).add_const μ) (regularizedDampingDenom_ne_zero hμ e₁) using 1
    ring
  convert h1.sub h2 using 1; ring

/-- Partial derivative of the regularized acceleration with respect to `e₂` everywhere. -/
theorem hasDerivAt_regularizedNonlinearDampingAccel_e2 (k μ e₁ e₂ : ℝ) :
    HasDerivAt (fun y ↦ regularizedNonlinearDampingAccel k μ e₁ y)
      (-2 * |e₂| / (|e₁| + μ)) e₂ := by
  have hfun : (fun y ↦ regularizedNonlinearDampingAccel k μ e₁ y) =
      fun y ↦ -k * e₁ - (|y| * y) / (|e₁| + μ) := by
    funext y; exact regularizedNonlinearDampingAccel_apply k μ e₁ y
  rw [hfun]
  convert (hasDerivAt_const e₂ (-k * e₁)).sub
    ((hasDerivAt_abs_mul_self e₂).div_const (|e₁| + μ)) using 1
  ring

/-- Fréchet derivative of the regularized `Fin 2 → ℝ` vector field at `e 0 ≠ 0`. -/
theorem hasFDerivAt_regularizedNonlinearDampingVecField (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {e : Fin 2 → ℝ} (he : e 0 ≠ 0) (t : ℝ) :
    HasFDerivAt (fun x ↦ regularizedNonlinearDampingVecField k μ x t)
      (Matrix.toLin' (regularizedNonlinearDampingJacobian k μ (e 0) (e 1))).toContinuousLinearMap
      e := by
  set L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (regularizedNonlinearDampingJacobian k μ (e 0) (e 1))).toContinuousLinearMap
  set p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  set p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp₀ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p₀ e := by
    have h : (⇑p₀ : (Fin 2 → ℝ) → ℝ) = fun x ↦ x 0 := rfl
    simpa only [h] using p₀.hasFDerivAt (x := e)
  have hp₁ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p₁ e := by
    have h : (⇑p₁ : (Fin 2 → ℝ) → ℝ) = fun x ↦ x 1 := rfl
    simpa only [h] using p₁.hasFDerivAt (x := e)
  rw [hasFDerivAt_pi']
  intro i; fin_cases i
  · change HasFDerivAt (fun x ↦ regularizedNonlinearDampingVecField k μ x t 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp L) e
    have hproj : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp L = p₁ := by
      ext v; simp [L, p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hproj]; simpa [regularizedNonlinearDampingVecField_apply_zero] using hp₁
  · change HasFDerivAt (fun x ↦ regularizedNonlinearDampingVecField k μ x t 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp L) e
    have hfun : (fun x : Fin 2 → ℝ ↦ regularizedNonlinearDampingVecField k μ x t 1) =
        fun x ↦ -k * x 0 - (|x 1| * x 1) * (|x 0| + μ)⁻¹ := by
      funext x
      rw [regularizedNonlinearDampingVecField_apply_one, regularizedNonlinearDampingAccel_apply,
        div_eq_mul_inv]
    rw [hfun]
    have hden_ne : |e 0| + μ ≠ 0 := regularizedDampingDenom_ne_zero hμ (e 0)
    have hnum : HasFDerivAt (fun x : Fin 2 → ℝ ↦ |x 1| * x 1) ((2 * |e 1|) • p₁) e := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_mul_self (e 1)).comp_hasFDerivAt e hp₁
    have habs : HasFDerivAt (fun x : Fin 2 → ℝ ↦ |x 0|) ((Real.sign (e 0)) • p₀) e := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_of_ne_zero he).comp_hasFDerivAt e hp₀
    have hinv : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (|x 0| + μ)⁻¹)
        (-(((|e 0| + μ) ^ 2)⁻¹) • ((Real.sign (e 0)) • p₀)) e := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv hden_ne).comp_hasFDerivAt e (habs.add_const μ)
    have hL1 : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp L =
        (-k) • p₀ -
          ((|e 1| * e 1) • (-(((|e 0| + μ) ^ 2)⁻¹) • (Real.sign (e 0) • p₀)) +
            (|e 0| + μ)⁻¹ • ((2 * |e 1|) • p₁)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_apply,
        add_apply, smul_apply, smul_eq_mul, L, p₀, p₁, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        regularizedNonlinearDampingJacobian_one_zero, regularizedNonlinearDampingJacobian_one_one]
      field_simp [hden_ne]; ring
    rw [hL1]; exact (hp₀.const_mul (-k)).sub (hnum.mul hinv)

/-- When `μ > 0` and `e₂ ≠ 0`, `e₁ ↦ regularizedNonlinearDampingAccel k μ e₁ e₂` has distinct
one-sided derivatives `-k ± |e₂| * e₂ / μ ^ 2` at `e₁ = 0` and is not differentiable there. -/
theorem not_differentiableAt_regularizedNonlinearDampingAccel_e1_zero (k : ℝ) {μ e₂ : ℝ}
    (hμ : 0 < μ) (he₂ : e₂ ≠ 0) :
    ¬ DifferentiableAt ℝ (fun x ↦ regularizedNonlinearDampingAccel k μ x e₂) 0 := by
  intro hd
  set f : ℝ → ℝ := fun x ↦ regularizedNonlinearDampingAccel k μ x e₂
  have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-k)
  have hpos_full : HasDerivAt (fun x : ℝ ↦ -k * x - (|e₂| * e₂) / (x + μ))
      (-k + |e₂| * e₂ / μ ^ 2) 0 := by
    have h2 : HasDerivAt (fun x : ℝ ↦ (|e₂| * e₂) / (x + μ)) (-(|e₂| * e₂) / μ ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (|e₂| * e₂)).div
        ((hasDerivAt_id' (0 : ℝ)).add_const μ) (by simpa using ne_of_gt hμ) using 1
      ring
    convert h1.sub h2 using 1; ring
  have hneg_full : HasDerivAt (fun x : ℝ ↦ -k * x - (|e₂| * e₂) / (-x + μ))
      (-k - |e₂| * e₂ / μ ^ 2) 0 := by
    have h2 : HasDerivAt (fun x : ℝ ↦ (|e₂| * e₂) / (-x + μ)) ((|e₂| * e₂) / μ ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (|e₂| * e₂)).div
        ((hasDerivAt_id' (0 : ℝ)).neg.add_const μ) (by simpa using ne_of_gt hμ) using 1
      simp only [Pi.neg_apply, neg_zero]; ring
    convert h1.sub h2 using 1
  have hright : HasDerivWithinAt f (-k + |e₂| * e₂ / μ ^ 2) (Ioi 0) 0 :=
    hpos_full.hasDerivWithinAt.congr
      (fun x hx ↦ by simp [f, regularizedNonlinearDampingAccel_apply, abs_of_pos (mem_Ioi.mp hx)])
      (by simp [f, regularizedNonlinearDampingAccel_apply])
  have hleft : HasDerivWithinAt f (-k - |e₂| * e₂ / μ ^ 2) (Iio 0) 0 :=
    hneg_full.hasDerivWithinAt.congr
      (fun x hx ↦ by simp [f, regularizedNonlinearDampingAccel_apply, abs_of_neg (mem_Iio.mp hx)])
      (by simp [f, regularizedNonlinearDampingAccel_apply])
  have hEqR := (uniqueDiffWithinAt_Ioi 0).eq_deriv (Ioi 0) hd.hasDerivAt.hasDerivWithinAt hright
  have hEqL := (uniqueDiffWithinAt_Iio 0).eq_deriv (Iio 0) hd.hasDerivAt.hasDerivWithinAt hleft
  have hzero : |e₂| * e₂ / μ ^ 2 = 0 := by linarith
  exact (div_ne_zero (mul_ne_zero (abs_ne_zero.mpr he₂) he₂) (pow_ne_zero 2 (ne_of_gt hμ))) hzero

/-! ### Positive-definite `P`, Demidovich `J(x, t)`, and repaired Equation (11) -/

/-- The diagonal Lyapunov matrix `P = (1/2) diag(k, 1)` is symmetric. -/
theorem regularizedDampingMatrixP_isSymm (k : ℝ) : (regularizedDampingMatrixP k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `k > 0`, the Lyapunov matrix `P = (1/2) diag(k, 1)` is positive definite. -/
theorem regularizedDampingMatrixP_posDef {k : ℝ} (hk : 0 < k) :
    (regularizedDampingMatrixP k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨regularizedDampingMatrixP_isSymm k, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ regularizedDampingMatrixP k *ᵥ v =
      (1 / 2 : ℝ) * k * v 0 ^ 2 + (1 / 2 : ℝ) * v 1 ^ 2 := by
    simp [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hv (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · linarith [show 0 < (1 / 2 : ℝ) * k * v 0 ^ 2 by positivity,
      show 0 ≤ (1 / 2 : ℝ) * v 1 ^ 2 by positivity]
  · linarith [show 0 ≤ (1 / 2 : ℝ) * k * v 0 ^ 2 by positivity,
      show 0 < (1 / 2 : ℝ) * v 1 ^ 2 by positivity]

/-- Entry `(0, 0)` of Demidovich's symmetrized Jacobian `J(x, t)`. -/
@[simp]
theorem regularizedDampingDemidovichJ_zero_zero (k μ e₁ e₂ : ℝ) :
    regularizedDampingDemidovichJ k μ e₁ e₂ 0 0 = 0 := by
  rw [regularizedDampingDemidovichJ_def, demidovichMatrix_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entry `(0, 1)` of Demidovich's symmetrized Jacobian `J(x, t)`. -/
@[simp]
theorem regularizedDampingDemidovichJ_zero_one (k μ e₁ e₂ : ℝ) :
    regularizedDampingDemidovichJ k μ e₁ e₂ 0 1 =
      |e₂| * e₂ * Real.sign e₁ / (4 * (|e₁| + μ) ^ 2) := by
  rw [regularizedDampingDemidovichJ_def, demidovichMatrix_apply]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, div_eq_mul_inv]; ring

/-- Entry `(1, 0)` of Demidovich's symmetrized Jacobian `J(x, t)`. -/
@[simp]
theorem regularizedDampingDemidovichJ_one_zero (k μ e₁ e₂ : ℝ) :
    regularizedDampingDemidovichJ k μ e₁ e₂ 1 0 =
      |e₂| * e₂ * Real.sign e₁ / (4 * (|e₁| + μ) ^ 2) := by
  rw [regularizedDampingDemidovichJ_def, demidovichMatrix_apply]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, div_eq_mul_inv]; ring

/-- Entry `(1, 1)` of Demidovich's symmetrized Jacobian `J(x, t)`. -/
@[simp]
theorem regularizedDampingDemidovichJ_one_one (k μ e₁ e₂ : ℝ) :
    regularizedDampingDemidovichJ k μ e₁ e₂ 1 1 = -|e₂| / (|e₁| + μ) := by
  rw [regularizedDampingDemidovichJ_def, demidovichMatrix_apply]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring

/-- Demidovich's symmetrized Jacobian `J(x, t)` is symmetric. -/
theorem regularizedDampingDemidovichJ_isSymm (k μ e₁ e₂ : ℝ) :
    (regularizedDampingDemidovichJ k μ e₁ e₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `e₁ ≠ 0`, `(e₁ + μ * Real.sign e₁) ^ 2 = (|e₁| + μ) ^ 2`. -/
theorem sq_add_mul_realSign_eq_sq_abs_add (μ : ℝ) {e₁ : ℝ} (he₁ : e₁ ≠ 0) :
    (e₁ + μ * Real.sign e₁) ^ 2 = (|e₁| + μ) ^ 2 := by
  rcases lt_or_gt_of_ne he₁ with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private theorem mul_realSign_eq_abs (u : ℝ) : u * Real.sign u = |u| := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- Exact quadratic form `xᵀ J(x, t) x` along `x = ![e₁, e₂]`, repairing the printed `-3/4`
coefficient to `-1/2`. -/
theorem dotProduct_regularizedDampingDemidovichJ_self (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (e₁ e₂ : ℝ) :
    ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] =
      -(1 / 2 : ℝ) * (|e₂| * e₂ ^ 2 * (|e₁| + 2 * μ) / (|e₁| + μ) ^ 2) := by
  have hden : |e₁| + μ ≠ 0 := regularizedDampingDenom_ne_zero hμ e₁
  have hquad : ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] =
      |e₂| * e₂ ^ 2 * (e₁ * Real.sign e₁) / (2 * (|e₁| + μ) ^ 2) -
        |e₂| * e₂ ^ 2 / (|e₁| + μ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]; ring
  rw [hquad, mul_realSign_eq_abs]; field_simp [hden]; ring

/-- Repaired sign-denominator identity for `xᵀ J(x, t) x` away from `e₁ = 0` (`-1/2`). -/
theorem dotProduct_regularizedDampingDemidovichJ_self_eq_sign_denom (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {e₁ : ℝ} (he₁ : e₁ ≠ 0) (e₂ : ℝ) :
    ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] =
      -(1 / 2 : ℝ) * (|e₂| * e₂ ^ 2 * (|e₁| + 2 * μ) / (e₁ + μ * Real.sign e₁) ^ 2) := by
  rw [sq_add_mul_realSign_eq_sq_abs_add μ he₁]
  exact dotProduct_regularizedDampingDemidovichJ_self k hμ e₁ e₂

private theorem demidovich_factor_pos {μ : ℝ} (hμ : 0 < μ) (e₁ : ℝ) {e₂ : ℝ} (he₂ : e₂ ≠ 0) :
    0 < |e₂| * e₂ ^ 2 * (|e₁| + 2 * μ) / (|e₁| + μ) ^ 2 :=
  div_pos (mul_pos (mul_pos (abs_pos.mpr he₂) (sq_pos_of_ne_zero he₂))
    (by linarith [abs_nonneg e₁])) (sq_pos_of_pos (regularizedDampingDenom_pos hμ e₁))

/-- Along `x = ![e₁, e₂]`, `xᵀ J(x, t) x ≤ 0` everywhere for `μ > 0`. -/
theorem dotProduct_regularizedDampingDemidovichJ_self_nonpos (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (e₁ e₂ : ℝ) :
    ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] ≤ 0 := by
  rw [dotProduct_regularizedDampingDemidovichJ_self k hμ e₁ e₂]
  linarith [show 0 ≤ |e₂| * e₂ ^ 2 * (|e₁| + 2 * μ) / (|e₁| + μ) ^ 2 by positivity]

/-- Along `x = ![e₁, e₂]` with `e₂ ≠ 0`, `xᵀ J(x, t) x < 0` for `μ > 0`. -/
theorem dotProduct_regularizedDampingDemidovichJ_self_neg (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (e₁ : ℝ) {e₂ : ℝ} (he₂ : e₂ ≠ 0) :
    ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] < 0 := by
  rw [dotProduct_regularizedDampingDemidovichJ_self k hμ e₁ e₂]
  linarith [demidovich_factor_pos hμ e₁ he₂]

/-- Disproof of the printed `-3/4` coefficient for all `μ > 0`, `e₁ ≠ 0`, `e₂ ≠ 0`. -/
theorem dotProduct_regularizedDampingDemidovichJ_ne_three_fourths_formula (k : ℝ) {μ : ℝ}
    (hμ : 0 < μ) {e₁ e₂ : ℝ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    ![e₁, e₂] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![e₁, e₂] ≠
      -(3 / 4 : ℝ) * (|e₂| * e₂ ^ 2 * (|e₁| + 2 * μ) / (e₁ + μ * Real.sign e₁) ^ 2) := by
  rw [dotProduct_regularizedDampingDemidovichJ_self_eq_sign_denom k hμ he₁ e₂,
    sq_add_mul_realSign_eq_sq_abs_add μ he₁]
  linarith [demidovich_factor_pos hμ e₁ he₂]

/-- Indefiniteness of `J(x, t)`: for all `μ > 0`, `e₁ ≠ 0`, `e₂ ≠ 0`, there exists `v : Fin 2 → ℝ`
with `vᵀ J(x, t) v > 0`. -/
theorem exists_vec_dotProduct_regularizedDampingDemidovichJ_pos (k : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {e₁ e₂ : ℝ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    ∃ v : Fin 2 → ℝ, 0 < v ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ v := by
  set c : ℝ := |e₂| * e₂ * Real.sign e₁ / (4 * (|e₁| + μ) ^ 2)
  set d : ℝ := -|e₂| / (|e₁| + μ)
  refine ⟨![1 - d, 2 * c], ?_⟩
  have hquad : ![1 - d, 2 * c] ⬝ᵥ regularizedDampingDemidovichJ k μ e₁ e₂ *ᵥ ![1 - d, 2 * c] =
      4 * c ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, regularizedDampingDemidovichJ_zero_zero,
      regularizedDampingDemidovichJ_zero_one, regularizedDampingDemidovichJ_one_zero,
      regularizedDampingDemidovichJ_one_one]
    change (1 - d) * (0 * (1 - d) + c * (2 * c)) + (2 * c) * (c * (1 - d) + d * (2 * c)) =
      4 * c ^ 2
    ring
  rw [hquad]
  have hsgn : Real.sign e₁ ≠ 0 := by
    rcases lt_or_gt_of_ne he₁ with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr he₂) he₂) hsgn)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (regularizedDampingDenom_ne_zero hμ e₁)))
  linarith [sq_pos_of_ne_zero hc]

/-- Concrete non-vacuity witness at `k = 100`, `μ = 1 / 10000`, `e₁ = 1`, `e₂ = 1`. -/
theorem regularizedJacobian_standing_hypotheses_witness :
    (0 < (100 : ℝ)) ∧ (0 < (1 / 10000 : ℝ)) ∧ ((1 : ℝ) ≠ 0) ∧ ((1 : ℝ) ≠ 0) ∧
      (regularizedDampingMatrixP 100).PosDef ∧
      ![1, 1] ⬝ᵥ regularizedDampingDemidovichJ 100 (1 / 10000) 1 1 *ᵥ ![1, 1] < 0 ∧
      ![1, 1] ⬝ᵥ regularizedDampingDemidovichJ 100 (1 / 10000) 1 1 *ᵥ ![1, 1] ≠
        -(3 / 4 : ℝ) *
          (|(1 : ℝ)| * (1 : ℝ) ^ 2 * (|(1 : ℝ)| + 2 * (1 / 10000)) /
            ((1 : ℝ) + (1 / 10000) * Real.sign 1) ^ 2) ∧
      ∃ v : Fin 2 → ℝ,
        0 < v ⬝ᵥ regularizedDampingDemidovichJ 100 (1 / 10000) 1 1 *ᵥ v := by
  have hk : (0 : ℝ) < 100 := by norm_num
  have hμ : (0 : ℝ) < 1 / 10000 := by norm_num
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  exact ⟨hk, hμ, h1, h1, regularizedDampingMatrixP_posDef hk,
    dotProduct_regularizedDampingDemidovichJ_self_neg 100 hμ 1 h1,
    dotProduct_regularizedDampingDemidovichJ_ne_three_fourths_formula 100 hμ h1 h1,
    exists_vec_dotProduct_regularizedDampingDemidovichJ_pos 100 hμ h1 h1⟩

/-! ### Remark 4 and Figure 3: Quadratic energy and dissipation rate -/

/-- The quadratic Lyapunov energy vanishes at the origin `(0, 0)`. -/
theorem regularizedDampingEnergy_zero (k : ℝ) : regularizedDampingEnergy k (0, 0) = 0 := by
  simp [regularizedDampingEnergy_apply]

/-- For `k ≥ 0`, the quadratic Lyapunov energy is nonnegative. -/
theorem regularizedDampingEnergy_nonneg {k : ℝ} (hk : 0 ≤ k) (e : ℝ × ℝ) :
    0 ≤ regularizedDampingEnergy k e := by
  rw [regularizedDampingEnergy_apply]; positivity

/-- For `k > 0`, the quadratic Lyapunov energy vanishes if and only if `e = (0, 0)`. -/
theorem regularizedDampingEnergy_eq_zero_iff {k : ℝ} (hk : 0 < k) (e : ℝ × ℝ) :
    regularizedDampingEnergy k e = 0 ↔ e = (0, 0) := by
  rw [regularizedDampingEnergy_apply]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h1 : 0 ≤ (1 / 2 : ℝ) * k * e.1 ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * e.2 ^ 2 := by positivity
  exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith)) (sq_eq_zero_iff.mp (by nlinarith))

/-- The quadratic energy `V(e)` equals `xᵀ P x` for `x = ![e.1, e.2]`. -/
theorem regularizedDampingEnergy_eq_demidovichQuadraticForm (k : ℝ) (e : ℝ × ℝ) :
    regularizedDampingEnergy k e =
      demidovichQuadraticForm (regularizedDampingMatrixP k) ![e.1, e.2] := by
  rw [regularizedDampingEnergy_apply, demidovichQuadraticForm_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The quadratic Lyapunov energy `V` is continuous on `ℝ × ℝ`. -/
theorem continuous_regularizedDampingEnergy (k : ℝ) : Continuous (regularizedDampingEnergy k) := by
  have hfun : regularizedDampingEnergy k =
      fun e : ℝ × ℝ ↦ (1 / 2 : ℝ) * k * e.1 ^ 2 + (1 / 2 : ℝ) * e.2 ^ 2 := by
    funext e; exact regularizedDampingEnergy_apply k e
  rw [hfun]; fun_prop

/-- Cubic-numerator form of the Lyapunov energy dissipation rate: `-|e₂|³ / (|e₁| + μ)`. -/
theorem regularizedDampingEnergyRate_eq_neg_abs_cube (μ e₁ e₂ : ℝ) :
    regularizedDampingEnergyRate μ e₁ e₂ = -(|e₂| ^ 3) / (|e₁| + μ) := by
  rw [regularizedDampingEnergyRate_apply, ← sq_abs e₂]; ring

/-- For `μ > 0`, the Lyapunov energy dissipation rate is nonpositive everywhere. -/
theorem regularizedDampingEnergyRate_nonpos {μ : ℝ} (hμ : 0 < μ) (e₁ e₂ : ℝ) :
    regularizedDampingEnergyRate μ e₁ e₂ ≤ 0 := by
  rw [regularizedDampingEnergyRate_eq_neg_abs_cube]
  have hden : 0 < |e₁| + μ := regularizedDampingDenom_pos hμ e₁
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_lt hden)

/-- For `μ > 0`, the Lyapunov energy dissipation rate vanishes if and only if `e₂ = 0`. -/
theorem regularizedDampingEnergyRate_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) (e₁ e₂ : ℝ) :
    regularizedDampingEnergyRate μ e₁ e₂ = 0 ↔ e₂ = 0 := by
  rw [regularizedDampingEnergyRate_eq_neg_abs_cube, div_eq_zero_iff]
  have hden : |e₁| + μ ≠ 0 := regularizedDampingDenom_ne_zero hμ e₁
  simp [hden]

/-- Time derivative of the quadratic Lyapunov energy along any regularized error trajectory. -/
theorem hasDerivAt_regularizedDampingEnergy {k μ t : ℝ} {e : ℝ → ℝ × ℝ}
    (he : HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t) :
    HasDerivAt (fun s ↦ regularizedDampingEnergy k (e s))
      (regularizedDampingEnergyRate μ (e t).1 (e t).2) t := by
  have hfun : (fun s ↦ regularizedDampingEnergy k (e s)) =
      fun s ↦ (1 / 2 : ℝ) * k * (e s).1 ^ 2 + (1 / 2 : ℝ) * (e s).2 ^ 2 := by
    funext s; exact regularizedDampingEnergy_apply k (e s)
  rw [hfun]
  have he1 : HasDerivAt (fun s ↦ (e s).1) (e t).2 t := by
    simpa [Function.comp_def, regularizedNonlinearDampingField_fst] using
      hasFDerivAt_fst.comp_hasDerivAt t he
  have he2 : HasDerivAt (fun s ↦ (e s).2)
      (regularizedNonlinearDampingAccel k μ (e t).1 (e t).2) t := by
    simpa [Function.comp_def, regularizedNonlinearDampingField_snd] using
      hasFDerivAt_snd.comp_hasDerivAt t he
  have hd1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * k * (e s).1 ^ 2) (k * (e t).1 * (e t).2) t := by
    convert ((he1.pow 2).const_mul ((1 / 2 : ℝ) * k)) using 1; ring
  have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (e s).2 ^ 2)
      ((e t).2 * regularizedNonlinearDampingAccel k μ (e t).1 (e t).2) t := by
    convert ((he2.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
  convert hd1.add hd2 using 1
  rw [regularizedNonlinearDampingAccel_apply, regularizedDampingEnergyRate_apply]; ring

/-- Magnitude of the energy dissipation rate: `|V̇(e)| = |e₂|³ / (|e₁| + μ)`. -/
theorem abs_regularizedDampingEnergyRate {μ : ℝ} (hμ : 0 < μ) (e₁ e₂ : ℝ) :
    |regularizedDampingEnergyRate μ e₁ e₂| = |e₂| ^ 3 / (|e₁| + μ) := by
  have hden : 0 < |e₁| + μ := regularizedDampingDenom_pos hμ e₁
  rw [regularizedDampingEnergyRate_eq_neg_abs_cube, abs_div, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ |e₂| ^ 3), abs_of_pos hden]

/-- At `e₁ = 0` and `e₂ ≠ 0`, the peak energy dissipation magnitude is strictly positive. -/
theorem abs_regularizedDampingEnergyRate_zero_pos {μ : ℝ} (hμ : 0 < μ) {e₂ : ℝ} (he₂ : e₂ ≠ 0) :
    0 < |regularizedDampingEnergyRate μ 0 e₂| := by
  rw [abs_regularizedDampingEnergyRate hμ, abs_zero, zero_add]
  have h2 : 0 < |e₂| := abs_pos.mpr he₂
  positivity

/-- Regularization caps the energy dissipation magnitude uniformly by `|e₂|³ / μ`. -/
theorem abs_regularizedDampingEnergyRate_le {μ : ℝ} (hμ : 0 < μ) (e₁ e₂ : ℝ) :
    |regularizedDampingEnergyRate μ e₁ e₂| ≤ |e₂| ^ 3 / μ := by
  rw [abs_regularizedDampingEnergyRate hμ]
  exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ |e₂| ^ 3) hμ
    (le_regularizedDampingDenom μ e₁)

/-- For fixed `e₂ ≠ 0`, the energy dissipation magnitude decreases strictly as `|e₁|` increases. -/
theorem abs_regularizedDampingEnergyRate_strictAnti_abs_e1 {μ : ℝ} (hμ : 0 < μ) {e₂ : ℝ}
    (he₂ : e₂ ≠ 0) {a b : ℝ} (hab : |a| < |b|) :
    |regularizedDampingEnergyRate μ b e₂| < |regularizedDampingEnergyRate μ a e₂| := by
  rw [abs_regularizedDampingEnergyRate hμ, abs_regularizedDampingEnergyRate hμ]
  exact div_lt_div_of_pos_left (pow_pos (abs_pos.mpr he₂) 3)
    (regularizedDampingDenom_pos hμ a) (by linarith)

/-- For fixed `e₁`, the energy dissipation magnitude increases strictly as `|e₂|` increases. -/
theorem abs_regularizedDampingEnergyRate_strictMono_abs_e2 {μ : ℝ} (hμ : 0 < μ) (e₁ : ℝ)
    {a b : ℝ} (hab : |a| < |b|) :
    |regularizedDampingEnergyRate μ e₁ a| < |regularizedDampingEnergyRate μ e₁ b| := by
  rw [abs_regularizedDampingEnergyRate hμ, abs_regularizedDampingEnergyRate hμ]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hab (abs_nonneg a) (by norm_num))
    (regularizedDampingDenom_pos hμ e₁)

end Papers.arxiv_2106_00962
